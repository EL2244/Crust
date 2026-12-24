import Frm.EvLatInst
namespace Frm.Ev
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Std Lean.Grind
attribute [local instance] Ring.intCast
variable {Pt Pb In X O Out HX HY : Type}

section keys
variable (N : Gev X Pb In O Out HX HY) (who : Pb → Option (List Pt)) (o0 : O) (P : Pol Pt) (x0 : X) (mk : List Pt → Pb) {uY : List HY}
/-- Party i approves m and loads the key and one noise record; the value opened on m is the output. -/
def probe (i : Pt) (m : In) : Prog (SH Pt In HX ⊕ (EA Pt In Nat ⊕ (SA Pt ⊕ HX)))
    (SB Pb HY ⊕ (EC Pt Pb In O ⊕ ((Pb ⊕ Bool) ⊕ HY))) (Option O) :=
  .ask (.inl (.approve (i, m, none))) fun _ => .ask (.inr (.inr (.inl (.give i)))) fun _ =>
  .ask (.inr (.inr (.inl (.new 0 [i])))) fun _ => .ask (.inr (.inr (.inl (.hand 0 i)))) fun _ =>
  .ask (.inr (.inl (.hold i 0))) fun _ => .ask (.inr (.inl (.hold i 1))) fun _ => .ask (.inr (.inl (.bind 0 m))) fun _ =>
  .ask (.inr (.inl (.opn 0 m))) fun a => match a with | .inr (.inl (.val o)) => .ret o | _ => .ret none
theorem Gev.probe_run {k i m W} (hi : P.cor i = false) (hs : P.Signed true [(i, m, none)] m) (hw : who (mk [i]) = some W)
    (hg : N.guard (N.pub k) m = .ret true) (g : Option O → Rat) :
    ((probe i m).out (ideal (N.prg who o0) P x0 uY ((N.at k).src mk 1)).sys).E g = N.noise.E fun x => g (some (N.opn m k x)) := by
  simp [probe, Prog.out, ideal, Res.sys, Proto.on, Res.par, oracle, exec, wrap, Prog.run, Prog.map, Prog.bind, Gev.at, Gev.prg, Gev.src,
    stdSrc, inR, inL, HP.prog, read1, Prg.name, put, Cache.keep, Cache.val, Dist.map, ESt.Ready, pubs, hi, hs, hw, hg, hbind]
theorem res_same {F F' : Alg X Pb In Out HX HY} {k k'} (h : F.gen = .pure k) (h' : F'.gen = .pure k') (hp : F.pub k = F'.pub k')
    (he : ∀ m, F.eval k m = F'.eval k' m) (once : Bool) : Le 0 (F.res P once uY) (F'.res P once uY) := by
  let U := Table HX HY × List (Appr Pt In) × List Pt
  have key : ∀ (F : Alg X Pb In Out HX HY) (k : X) (s : U) (q) (G : _ × X × U → Rat), ((F.res P once uY).adv (k, s) q).E G =
      match q with
      | .hash x => (lazy uY s.1 x).E fun r => G (.y r.1, (k, r.2, s.2))
      | .appr => G (.appr s.2.1, (k, s))
      | .pub => G (.pub (F.pub k), (k, s))
      | .give i => G (.unit, (k, s.1, s.2.1, i :: s.2.2))
      | .eval m => if P.Signed once s.2.1 m then ((F.eval k m).run (lazy uY) s.1).E fun r => G (.out r.1, (k, r.2, s.2)) else 0 :=
    fun F k s q G => by cases q <;> simp only [Alg.res, E_map, E_pure]; split <;> simp only [E_map, E_zero_dist]
  have hon : ∀ (F : Alg X Pb In Out HX HY) (k : X) (s : U) (q) (G : _ × X × U → Rat), ((F.res P once uY).hon (k, s) q).E G =
      match q with
      | .hash x => (lazy uY s.1 x).E fun r => G (.y r.1, (k, r.2, s.2))
      | .approve a => G (.unit, (k, s.1, a :: s.2.1, s.2.2))
      | .key i => G (.key (if i ∈ s.2.2 then some (F.pub k) else none), (k, s)) :=
    fun F k s q G => by cases q <;> simp only [Alg.res, E_map, E_pure]
  have ini : ∀ (F : Alg X Pb In Out HX HY) k, F.gen = .pure k → ∀ G : X × U → Rat, (F.res P once uY).init.E G = G (k, [], [], []) :=
    fun F k e G => by simp only [Alg.res, e, E_map, E_pure]
  refine Le.of_sim (R := F.res P once uY) (R' := F'.res P once uY) (fun s s' => ∃ u : U, s = (k, u) ∧ s' = (k', u))
    (fun f f' z _ => ?_) (fun _ _ q ⟨u, a, b⟩ f f' z _ => ?_) fun _ _ q ⟨u, a, b⟩ f f' z _ => ?_
  · exact Rat.le_trans (le_of_eq' (ini F k h f)) (Rat.le_trans (z _ _ ⟨_, rfl, rfl⟩) (le_of_eq' (ini F' k' h' f').symm))
  · subst a b
    refine Rat.le_trans (le_of_eq' (hon F k u q f)) (Rat.le_trans ?_ (le_of_eq' (hon F' k' u q f').symm))
    rw [hp]
    cases q
    · exact E_mono _ fun r => z _ _ _ ⟨_, rfl, rfl⟩
    all_goals exact z _ _ _ ⟨_, rfl, rfl⟩
  · subst a b
    refine Rat.le_trans (le_of_eq' (key F k u q f)) (Rat.le_trans ?_ (le_of_eq' (key F' k' u q f').symm))
    rw [hp]
    cases q with
    | hash x => exact E_mono _ fun r => z _ _ _ ⟨_, rfl, rfl⟩
    | eval m =>
      dsimp only; rw [he]; split
      · exact E_mono _ fun r => z _ _ _ ⟨_, rfl, rfl⟩
      · exact Rat.le_refl
    | _ => exact z _ _ _ ⟨_, rfl, rfl⟩
/-- **One simulator, two keys.** If two keys give the same oracle, a simulator that serves both errs by at least half the
distance of the values opened on an accepted input. -/
theorem Gev.no_simulator {δ : Rat} {σ} {k k' i m W} (hi : P.cor i = false) (hs : P.Signed true [(i, m, none)] m)
    (hw : who (mk [i]) = some W) (hp : N.pub k = N.pub k') (he : ∀ m, N.alg.eval k m = N.alg.eval k' m)
    (hg : N.guard (N.pub k) m = .ret true) (hn : N.noise.mass = 1)
    (h : ∀ x ∈ [k, k'], Realizes δ (ideal (N.prg who o0) P x0 uY ((N.at x).src mk 1)) σ ((N.at x).alg.res P true uY))
    {g : O → Rat} (tg : Test g) : N.noise.E (fun x => g (N.opn m k x)) - N.noise.E (fun x => g (N.opn m k' x)) ≤ 2 * δ := by
  let G : Option O → Rat | some v => g v | none => 0
  have tG : Test G := fun r => by cases r; exact (by decide : (0 : Rat) ≤ 0 ∧ (0 : Rat) ≤ 1); exact tg _
  have a := h k (by simp) _ (probe i m) G tG
  have b := h k' (by simp) _ (probe i m) (fun r => 1 - G r) fun r => by have := tG r; grind
  have c := Le.simu σ (res_same P (F := (N.at k).alg) (F' := (N.at k').alg) (uY := uY) rfl rfl hp he true) _ (probe i m) G tG
  rw [N.probe_run who o0 P x0 mk hi hs hw hg] at a
  rw [N.probe_run who o0 P x0 mk hi hs hw (hp ▸ hg), E_sub, E_sub] at b
  have d := mass_le_one ((probe i m).out (σ.on ((N.at k').alg.res P true uY)).sys)
  unfold mass at d hn
  simp only [G] at a b c
  grind
end keys

section tight
variable (q t Δ B b : Nat) [NeZero q] [NeZero t]
/-- One coordinate modulo q, the keys b and −b, no public key, and the one ciphertext (1, 0), with error −b or b. -/
def edge (Pt HX HY : Type) : Lat (Fin q) (Fin q) (Fin q) (Fin t) Unit (List Pt) HX HY where
  bs := [1]
  lo := 0
  B := B
  b := b
  gen := unif [((b : Int) : Fin q), ((-b : Int) : Fin q)]
  pub _ := []
  app a s := a * s
  enc := scale q Δ
  dec := round t Δ
  guard _ c := .ret (decide (c.1 = 1 ∧ c.2.1 = 0))
variable {q t Δ B b}
theorem edge_dec (hq : t * Δ ≤ q) (hr : 2 * b < Δ) {z : Int} (hz : z.natAbs ≤ b) : round t Δ (0 + -1 * (1 * (z : Fin q))) = 0 := by
  have := round_scale hq hr (0 : Fin t) (z := -z) (by omega)
  rw [show scale q Δ (0 : Fin t) = 0 from Ring.intCast_zero, Ring.intCast_neg] at this
  rw [← this]; congr 1; grind
theorem count_top (B c n : Nat) : lsum (List.range n) (fun u => ind (decide (B ≤ u + c))) = ((n - (B - c) : Nat) : Rat) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, lsum_append, ih, lsum_cons, lsum_nil, Rat.add_zero]
    by_cases h : B ≤ n + c
    · rw [decide_eq_true h, ind_true, show n + 1 - (B - c) = n - (B - c) + 1 by omega, Rat.natCast_add]; rfl
    · rw [decide_eq_false h, ind_false, show n + 1 - (B - c) = n - (B - c) by omega, Rat.add_zero]
theorem edge_E (c : Nat) (hq : B + c ≤ q) {s : Fin q} (hs : -s + ((b : Int) : Fin q) = ((c : Int) : Fin q)) :
    ((edge q t Δ B b Pt HX HY).gev (Fin q)).noise.E (fun x => ind (decide (B ≤
      (((edge q t Δ B b Pt HX HY).gev (Fin q)).opn (1, 0, ()) (s, 0) x + ((b : Int) : Fin q)).val))) = (B : Rat)⁻¹ * (min c B : Nat) := by
  simp only [Lat.gev, edge, spread, E_map, E_bind, E_pure, E_ival]
  rw [show min c B = B - (B - c) by omega, ← count_top]
  refine congrArg _ (lsum_congr fun u hu => ?_)
  have := List.mem_range.1 hu
  have e : ((0 + u : Int) : Fin q) * 1 + 0 + -1 * (1 * s) + ((b : Int) : Fin q) = (((u + c : Nat) : Int) : Fin q) := by
    rw [Int.natCast_add, Ring.intCast_add u c, ← hs, Int.zero_add]; grind
  exact congrArg (fun x => ind (decide (B ≤ x))) ((congrArg Fin.val e).trans (val_cast (by omega)))
/-- **Flooding is needed, and b / B is tight.** A simulator that serves both keys errs by at least min(2b, B) / 2B on one
slot: 1/2 with no noise (B = 1, b ≥ 1), and b / B if 2b ≤ B. -/
theorem flood_needed (hq : t * Δ ≤ q) (hr : 2 * b < Δ) (hB : 0 < B) (hw : B + 2 * b ≤ q) (P : Pol Pt) {i : Pt}
    (hi : P.cor i = false) (hs : P.Signed true [(i, (((1 : Fin q), (0 : Fin q), ()), none))] (1, 0, ())) {uY : List HY} (o0 x0)
    {δ : Rat} {σ} : let N := (edge q t Δ B b Pt HX HY).gev (Fin q)
    (∀ s ∈ [((-b : Int) : Fin q), ((b : Int) : Fin q)], Realizes δ
      (ideal (N.prg some o0) P x0 uY ((N.at (s, 0)).src id 1)) σ ((N.at (s, 0)).alg.res P true uY)) →
    (min (2 * b) B : Nat) / (2 * B) ≤ δ := fun h => by
  have := fun h1 h2 => ((edge q t Δ B b Pt HX HY).gev (Fin q)).no_simulator some o0 P x0 id (uY := uY) (δ := δ) (σ := σ) (k := (((-b : Int) : Fin q), 0))
    (k' := (((b : Int) : Fin q), 0)) hi hs rfl rfl h1 (congrArg HP.ret (decide_eq_true ⟨rfl, rfl⟩))
    ((Unif.map_mass _ _).trans (spread_mass 0 hB _)) h2
    (test_ind fun v => decide (B ≤ (v + ((b : Int) : Fin q)).val))
  replace this := this ?_ ?_
  · rw [edge_E (2 * b) hw (by rw [Ring.intCast_neg, Nat.two_mul, Int.natCast_add, Ring.intCast_add]; grind),
      edge_E 0 (by omega) (by rw [Int.natCast_zero, Ring.intCast_zero]; grind)] at this
    rw [Rat.div_def, Rat.inv_mul_rev]
    simp only [Nat.zero_min, Rat.natCast_ofNat, Rat.mul_zero] at this
    grind
  · intro ⟨a, c, _⟩
    by_cases e : a = 1 ∧ c = 0
    · obtain ⟨rfl, rfl⟩ := e
      show Prog.ret (if _ then some (round t Δ (0 + -1 * (1 * _))) else none) = .ret (if _ then some (round t Δ (0 + -1 * (1 * _))) else none)
      rw [edge_dec hq hr (by omega), edge_dec hq hr (by omega)]
    · simp only [Gev.alg, Lat.gev, edge, HP.prog, Prog.map, Prog.bind, decide_eq_false e]; rfl
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h _ (by simp)
    · cases List.mem_singleton.1 hx; exact h _ (by simp)
end tight

end Frm.Ev
