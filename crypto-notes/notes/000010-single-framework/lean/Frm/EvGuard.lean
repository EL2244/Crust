import Frm.StdGuardTop
import Frm.EvJoin
namespace Frm.Ev
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Std
variable {Pt Pb In X O Out HX HY α : Type}

/-- Noisy evaluation behind a guard that may call H. opn is the opened value on key and noise, val the exact output, fake a
distribution that reads only the input and the output, and good k m says that the error of m under the key k is small. -/
structure Gev (X Pb In O Out HX HY : Type) where
  gen : Dist X
  noise : Dist X
  pub : X → Pb
  guard : Pb → In → HP HX HY Bool
  good : X → In → Prop
  opn : In → X → X → O
  val : In → X → Out
  fake : In → Out → Dist O
variable (N : Gev X Pb In O Out HX HY)
def Gev.Flood (ε : Rat) : Prop := ∀ k m, N.gen.Supp k → N.good k m → Close ε (N.noise.map (N.opn m k)) (N.fake m (N.val m k))
/-- Every input that can pass the guard is good. -/
def Gev.Sound : Prop := ∀ k m, N.gen.Supp k → All (fun b => b = true → N.good k m) (N.guard (N.pub k) m)
def Gev.alg : Alg X Pb In (Option Out) HX HY :=
  ⟨N.gen, N.pub, fun k m => (N.guard (N.pub k) m).prog.map fun b => if b then some (N.val m k) else none⟩
def Gev.prg (who : Pb → Option (List Pt)) (o0 : O) : Prg Pt Pb In Nat X O HX HY where
  once := true
  G a := [0, a + 1]
  W _ p := match p with | [_, q] => who q | _ => none
  next a p m vs := match vs, p with
    | [], q :: _ => hbind (N.guard q m) fun b => .ret (if b then some fun v => N.opn m (v 0) (v (a + 1)) else none)
    | _, _ => .ret none
  o0 := o0
def Gev.sim (_ : Nat) (_ : List Pb) (m : In) : Option Out → Prog HX HY (List O)
  | some y => .coin (N.fake m y) fun v => .ret [v]
  | none => .ret []

theorem E_le_add {β : Type} (d : Dist β) {f g : β → Rat} {ε : Rat} (hε : 0 ≤ ε) (h : ∀ x, d.Supp x → f x ≤ g x + ε) :
    d.E f ≤ d.E g + ε := by
  have a := E_mono_supp h
  rw [E_add] at a
  have := E_le_const d (f := fun _ => ε) hε fun _ _ => Rat.le_refl
  grind
theorem Gev.maps (who : Pb → Option (List Pt)) (o0 : O) (a p m vs) :
    All (fun o => ∀ φ, o = some φ → φ = fun v => N.opn m (v 0) (v (a + 1))) ((N.prg who o0).next a p m vs) := by
  rcases vs with _ | ⟨v, l⟩
  · rcases p with _ | ⟨q, p⟩
    · exact fun _ h => nomatch h
    · refine all_bind (all_true _) fun b _ φ h => ?_
      cases b
      · cases h
      · cases h; rfl
  · exact fun _ h => nomatch h
theorem Gev.shape (who : Pb → Option (List Pt)) (o0 : O) : Shape (N.prg who o0) some 1 where
  groups _ := rfl
  fresh _ _ h := ⟨rfl, fun _ h' => Option.some.inj (h'.trans h.symm)⟩
  depth _ p _ vs h := by cases vs with | nil => cases h | cons v l => rfl
  reads a p m vs := all_imp (fun o h φ e v v' z => by
    rw [h φ e]; show N.opn m _ _ = N.opn m _ _
    rw [z 0 (by simp [Gev.prg]), z (a + 1) (by simp [Gev.prg])]) (N.maps who o0 a p m vs)

theorem Gev.E_trace (who : Pb → Option (List Pt)) (o0 : O) (uY : List HY) (k a q m τ) (G : List O × Table HX HY → Rat) :
    (N.noise.bind fun x => (trace (N.prg who o0) a [N.pub k, q] m (two k x) 1 []).prog.run (lazy uY) τ).E G =
      ((N.guard (N.pub k) m).prog.run (lazy uY) τ).E fun r => N.noise.E fun x => G (if r.1 then [N.opn m k x] else [], r.2) := by
  rw [E_bind, ← E_comm]
  refine E_congr _ fun x => ?_
  simp only [trace, Gev.prg, prog_hbind, E_run_bind, HP.prog, E_ret]
  refine E_congr _ fun r => ?_
  rcases r with ⟨_ | _, τ'⟩ <;> exact E_ret _ _ _ _
theorem Gev.pass {ε : Rat} (h : N.Flood ε) {k m} (hk : N.gen.Supp k) (g : N.good k m) (uY : List HY) (a p τ)
    {G : List O × Table HX HY → Rat} (hG : Test G) :
    N.noise.E (fun x => G ([N.opn m k x], τ)) ≤ ((N.sim a p m (some (N.val m k))).run (lazy uY) τ).E G + ε := by
  simp only [Gev.sim, E_coin, E_ret]
  exact (E_map (N.opn m k) N.noise fun v => G ([v], τ)) ▸ h k m hk g (fun v => G ([v], τ)) fun _ => hG _
theorem Gev.refuse {ε : Rat} (hε : 0 ≤ ε) (uY : List HY) (a p m τ) {G : List O × Table HX HY → Rat} (hG : Test G) :
    N.noise.E (fun _ => G ([], τ)) ≤ ((N.sim a p m none).run (lazy uY) τ).E G + ε :=
  ar1 (E_le_const _ (E_nonneg _ fun _ => (hG _).1) fun _ _ => le_of_eq' (E_ret _ _ _ _).symm) hε

theorem Gev.outSim {ε : Rat} (hε : 0 ≤ ε) (h : N.Flood ε) (hs : N.Sound) (who : Pb → Option (List Pt)) (o0 : O)
    (mk : List Pt → Pb) (uY : List HY) : OutSim (N.prg who o0) N.alg (fun _ => N.noise) mk some 1 uY N.sim ε where
  key _ _ _ _ _ h := nomatch h
  slot k a g W m τ hk _ G hG := by
    refine Rat.le_trans (le_of_eq' (N.E_trace who o0 uY k a _ m τ G)) ?_
    simp only [Gev.alg, E_run_bind, E_run_map]
    refine E_le_add _ hε fun r hr => ?_
    have := ev_all (hs k m hk) (ev_supp _ hr)
    rcases r with ⟨_ | _, τ'⟩
    · exact N.refuse hε uY a _ m τ' hG
    · exact N.pass h hk (this rfl) uY a _ τ' hG
theorem Gev.outSimBut {ε : Rat} (hε : 0 ≤ ε) (h : N.Flood ε) {bad : X → In → Option Out → Prop}
    (hb : ∀ k m, ¬ N.good k m → bad k m (some (N.val m k))) (who : Pb → Option (List Pt)) (o0 : O) (mk : List Pt → Pb)
    (uY : List HY) : OutSimBut (N.prg who o0) N.alg bad (fun _ => N.noise) mk some 1 uY N.sim ε where
  key _ _ _ _ _ h := nomatch h
  slot k a g W m τ hk _ G hG := by
    refine Rat.le_trans (le_of_eq' (N.E_trace who o0 uY k a _ m τ G)) (Std.ar_g ?_)
    simp only [Gev.alg, Pr, E_run_bind, E_run_map]
    rw [← E_add]
    refine E_le_add _ hε fun r _ => ?_
    by_cases c : bad k m (if r.1 then some (N.val m k) else none)
    · rw [if_pos c, E_run_fail, decide_eq_true c, ind_true, Rat.zero_add]
      exact ar1 (E_test_le_one _ fun _ => hG _) hε
    · rw [if_neg c, decide_eq_false c, ind_false, Rat.add_zero]
      rcases r with ⟨_ | _, τ'⟩
      · exact N.refuse hε uY a _ m τ' hG
      · exact N.pass h hk (Classical.byContradiction fun z => c (hb k m z)) uY a _ τ' hG

variable (who : Pb → Option (List Pt)) (o0 : O) (P : Pol Pt) (mk : List Pt → Pb) (n : Nat) {uY : List HY} {ε δ : Rat}
/-- The standard source with n noise records. -/
noncomputable abbrev Gev.src := stdSrc N.gen N.pub (fun _ => N.noise) mk n
/-- **A sound guard, which may call H**: the ideal execution realizes the exact algorithm with error n ε. -/
theorem Gev.realizes (hε : 0 ≤ ε) (h : N.Flood ε) (hs : N.Sound) (x0 : X) (hY : uY ≠ []) :
    Realizes (n * ε) (ideal (N.prg who o0) P x0 uY (N.src mk n)) (simStd (N.prg who o0) P mk some n N.sim) (N.alg.res P true uY) :=
  sim_realizes (Γ := N.prg who o0) (F := N.alg) P x0 n hY hε (N.shape who o0) (N.outSim hε h hs who o0 mk uY)
section layer
variable (hε : 0 ≤ ε) (h : N.Flood ε) (hY : uY ≠ []) (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) {A C : Type}
  {R : Res (BH Pt (Lab Nat In) X O) (BB Pb O) A C} {σ} (hR : Realizes δ R σ ((box B).on (N.src mk n)))
include hε h hY hc hB hR
/-- **Any guard, on an MPC layer**: the probability that an input passes the guard and is not good, in the single-party game,
is added. -/
theorem Gev.guarded (T : Prog _ _ α) : let T' := inside (N.prg who o0) P B mk some n N.sim σ T
    Close (δ + n * ε + unsound N.alg uY (Passes N.good) (toAsk T')) (T.out (scheme (N.prg who o0) P uY R).sys)
      (T'.out (N.alg.res P true uY).sys) :=
  (engine_but (Γ := N.prg who o0) (F := N.alg) P B hc hB n hY hε hR (N.shape who o0)
    (N.outSimBut hε h (fun _ _ z => ⟨rfl, z⟩) who o0 mk uY) T).mono (Rat.add_le_add_left.2 (strays_le_unsound _ P _ uY _ _))
/-- **Approved inputs**: or the probability that an honest party approves an input that is not good. -/
theorem Gev.approved (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) (T : Prog _ _ α) :
    let T' := inside (N.prg who o0) P B mk some n N.sim σ T
    Close (δ + n * ε + offside N.alg P true uY N.good T') (T.out (scheme (N.prg who o0) P uY R).sys)
      (T'.out (N.alg.res P true uY).sys) :=
  (engine_but (Γ := N.prg who o0) (F := N.alg) P B hc hB n hY hε hR (N.shape who o0)
    (N.outSimBut hε h (fun _ _ z => z) who o0 mk uY) T).mono (Rat.add_le_add_left.2 (strays_le_offside _ P _ uY hP _ _))
end layer

theorem hit_le_one {Q A σ : Type} {st : Step σ Q A} {bad : σ → Q → A → Prop} (T : Prog Q A α) (s : σ) : hit st bad T s ≤ 1 := by
  induction T generalizing s with
  | ret x => show (0 : Rat) ≤ 1; decide
  | coin d k ih => exact E_le_const _ (by decide) fun b _ => ih b s
  | ask q k ih => exact E_le_const _ (by decide) fun r _ => by split; exact Rat.le_refl; exact ih _ _
theorem hit_le {Q A σ : Type} {st : Step σ Q A} {bad : σ → Q → A → Prop} (I : σ → Prop) {η : Rat} (hη : 0 ≤ η)
    (h : ∀ s q, I s → (st s q).E (fun r => if ¬ bad s q r.1 ∧ I r.2 then 0 else 1) ≤ η) (T : Prog Q A α) {n : Nat}
    (hT : Budget (fun _ => 1) T n) {s : σ} (i : I s) : hit st bad T s ≤ n * η := by
  induction T generalizing s n with
  | ret x => exact Rat.mul_nonneg Rat.natCast_nonneg hη
  | coin d k ih => exact E_le_const _ (Rat.mul_nonneg Rat.natCast_nonneg hη) fun b hb => ih b (hT b hb) i
  | ask q k ih =>
    have p : (0 : Rat) ≤ ((n - 1 : Nat) : Rat) * η := Rat.mul_nonneg Rat.natCast_nonneg hη
    refine Rat.le_trans (E_le_add _ p (g := fun r => if ¬ bad s q r.1 ∧ I r.2 then 0 else 1) fun r _ => ?_) ?_
    · by_cases e : ¬ bad s q r.1 ∧ I r.2
      · rw [if_pos e, if_neg e.1, Rat.zero_add]; exact ih r.1 (hT.2 r.1) e.2
      · rw [if_neg e]; refine ar1 ?_ p
        split
        · exact Rat.le_refl
        · exact hit_le_one _ _
    · have := h s q i
      have e : (n : Rat) = ((1 : Nat) : Rat) + ((n - 1 : Nat) : Rat) := by
        rw [← Rat.natCast_add]; congr 1; have : 1 ≤ n := hT.1; omega
      rw [e]; simp only [Rat.natCast_ofNat]; grind
/-- **A guard with soundness error η for each point of H**: the guard tests the value of H at pt, and at each point at most a
fraction η of the values pass for some input that is not good. Then q calls win the game of soundness with at most q η. -/
theorem Gev.unsound_le {pt : Pb → In → HX} {test : Pb → In → HY → Bool} {η : Rat} (hη : 0 ≤ η)
    (hg : ∀ p m, N.guard p m = .ask (pt p m) fun y => .ret (test p m y))
    (hs : ∀ k x, N.gen.Supp k →
      (unif uY).Pr (fun y => decide (∃ m, ¬ N.good k m ∧ pt (N.pub k) m = x ∧ test (N.pub k) m y = true)) ≤ η)
    {D : Pb → Prog _ _ α} {q : Nat} (hD : ∀ p, Budget (fun _ => 1) (D p) q) : unsound N.alg uY (Passes N.good) D ≤ q * η := by
  refine E_le_const _ (Rat.mul_nonneg Rat.natCast_nonneg hη) fun k hk => ?_
  let J (τ : Table HX HY) : Prop := ∀ m y, look τ (pt (N.pub k) m) = some y → test (N.pub k) m y = true → N.good k m
  have lz : ∀ τ x, J τ → (lazy uY τ x).E (fun r => if J r.2 then 0 else 1) ≤ η := fun τ x j => by
    cases e : look τ x with
    | some y => rw [E_lazy_some e, if_pos j]; exact hη
    | none =>
      rw [E_lazy_none e]
      refine Rat.le_trans (E_mono _ fun y => ?_) (hs k x hk)
      split
      · exact ind_nonneg _
      · next c =>
        refine le_of_eq' (ind_true.symm.trans (congrArg ind (decide_eq_true ?_).symm))
        refine Classical.byContradiction fun z => c fun m y' l t => Classical.byContradiction fun g => ?_
        simp only [look] at l
        split at l
        · next e' => cases l; exact z ⟨m, g, e'.symm, t⟩
        · exact g (j m y' l t)
  refine hit_le J hη (fun τ c j => ?_) _ (hD _) fun _ _ l => nomatch l
  cases c with
  | inl x => simpa [single] using lz τ x j
  | inr m =>
    simp only [single, E_map, Gev.alg, E_run_map, hg, HP.prog, E_ask, E_ret]
    refine Rat.le_trans (E_mono_supp fun r hr => ?_) (lz τ (pt (N.pub k) m) j)
    by_cases c : J r.2
    · rw [if_pos c, if_pos]; exact Rat.le_refl
      refine ⟨fun ⟨_, _, a, b, s, z⟩ => ?_, c⟩
      cases a; cases b
      cases t : test (N.pub k) m r.1
      · rw [t] at s; cases s
      · exact z (c m r.1 (Run.lazy_ext hr).1 t)
    · rw [if_neg c, if_neg fun z => c z.2]; exact Rat.le_refl

/-- The same scheme with the key k. -/
def Gev.at (k : X) : Gev X Pb In O Out HX HY := { N with gen := .pure k }

end Frm.Ev
