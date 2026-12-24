import Frm.RunMut
namespace Frm.Mut
open Skel Skel.Prog Skel.Dist Comp Classical Unif Arith
variable {Pt K N A C α : Type} [Lean.Grind.CommRing K] [FinT K] {δ : Rat}

/-- Record 1 holds the fixed value x and record 2 a uniform k. There is no record 0. -/
noncomputable def fixed (Pt : Type) (x : K) : Src Pt K K Empty Empty :=
  { probe Pt K with init := (unifT K).map fun k => (x, k, true) }
theorem fixed_init (x : K) (G : K × K × Bool → Rat) : (fixed Pt x).init.E G = (unifT K).E fun k => G (x, k, true) :=
  E_map (fun k => (x, k, true)) (unifT K) G
/-- Give the approvals l, let U guess at the adversary's interface, and compare the guess with x. -/
noncomputable def named (x : K) (l : List (Appr Pt K)) (U : Prog A C K) : Prog (SH Pt K Empty ⊕ A) (SB K Empty ⊕ C) Bool :=
  (approve l).bind fun _ => (inR U).map fun y => decide (x = y)
def skip : Prog (Qa Pt K) (Ca Pt K) α → Prog (Qa Pt K) (Ca Pt K) α
  | .ret y => .ret y
  | .coin d k => .coin d fun b => skip (k b)
  | .ask (.inl (.hold _ 0)) k => skip (k (.inl (.pub none)))
  | .ask q k => .ask q fun a => skip (k a)
section
variable (once : Bool) (W : List Pt) (f : K → List K → Option (K → K → K)) (P : Pol Pt)
theorem skip_run (x k : K) (g : α → Rat) (U : Prog (Qa Pt K) (Ca Pt K) α) : ∀ e : E0 Pt K,
    (U.run (adv once W f P) (e, ((x, k, true), []))).E (fun r => g r.1) =
      ((skip U).run (adv once W f P) (e, ((x, k, false), []))).E fun r => if r.2.2.1.2.2 = true then 0 else g r.1 := by
  induction U with
  | ret y => intro e; simp [skip, E_ret]
  | coin d c ih => intro e; simp only [skip, E_coin, ih]
  | ask q c ih =>
    intro e
    rcases q with (_ | ⟨i, _ | _ | j⟩ | ⟨⟨⟩, m⟩ | ⟨⟨⟩, m⟩) | (q | q)
    case inr.inl => exact q.elim
    case inr.inr => exact q.elim
    all_goals simp only [skip, E_ask, a_appr, a_hold, a_bind, a_opn]
    all_goals first | exact ih _ _ | (split <;> exact ih _ _)
/-- One simulator for all x does not guess x, under the premises of hidden. -/
theorem unnamed (σ : Simu A C (Qa Pt K) (Ca Pt K)) (l : List (Appr Pt K))
    (one : ∀ m m', P.Signed once l m → P.Signed once l m' → (prog once W f).name () m = (prog once W f).name () m')
    {Ok : List K → Prop} (later : ∀ m vs φ, Ok vs → f m vs = some φ → ∃ c, (∀ x k, φ x k = c) ∧ Ok (vs ++ [c]))
    (mask : ∀ x m φ, P.Signed once l m → f m [] = some φ →
      ∃ u u' : K → K, (∀ k, u' (u k) = k) ∧ (∀ k, u (u' k) = k) ∧ ∀ k, φ x k = φ 0 (u k) ∧ Ok [φ x k]) (U : Prog A C K) :
    ((unifT K).E fun x => ((named x l U).out (σ.on (ideal (prog once W f) P 0 [] (fixed Pt x))).sys).E ind) ≤ 1 / (card K : Nat) := by
  have e : ∀ x, ((named x l U).out (σ.on (ideal (prog once W f) P 0 [] (fixed Pt x))).sys).E ind = (unifT K).E fun k =>
      ((skip (U.via σ.step σ.t0)).run (adv once W f P) (mk { appr := l } x k)).E fun r =>
        if r.2.2.1.2.2 = true then 0 else ind (decide (x = r.1.1)) := fun x => by
    refine (E_out _ _ _).trans ((E_map _ _ _).trans ((on_init _ _ _).trans ((ora_init _ _ _).trans ((fixed_init x _).trans
      (E_congr _ fun k => ?_)))))
    exact (E_run_bind (top once W f P σ) _ _ _ _).trans ((top_appr ..).trans ((E_run_map _ _ _ _ _).trans ((top_adv ..).trans
      (skip_run once W f P x k (fun y : K × σ.τ => ind (decide (x = y.1))) (U.via σ.step σ.t0) { appr := l }))))
  simp only [e]
  refine Rat.le_trans (E_mono _ fun x => still once W f P (g := fun y => ind (decide (x = y.1))) one (fun r d => by simp [d])
    (fun y e k c => Rat.le_refl) (fun _ => ind_nonneg _) later (mask x) _ { appr := l } rfl rfl fun _ _ _ z => nomatch z) ?_
  have n : (0 : Rat) ≤ 1 / (card K : Nat) := div_nonneg' (by decide) Rat.natCast_nonneg
  rw [E_comm]; refine E_le_const _ n fun k _ => ?_
  rw [E_comm]; exact E_le_const _ n fun r _ => le_of_eq' (Comp.Mac.unif_point _)
end
theorem gap_key {D z once W f f'} {P P' : Pol Pt} {π : Proto (BH Pt (Lab Unit K) K K) (BB K K) N D (Pt × Nat) (Option (K × K))} {σ}
    (h : ∀ x, Realizes δ (scheme' z (prog once W f) P [] (π.on (fixed Pt x))) σ (ideal (prog once W f') P' 0 [] (fixed Pt x))) (l U)
    (r : ∀ x k, (((named x l U).run (scheme' z (prog once W f) P [] (π.on (probe Pt K))).sys.step
      (fun _ => {}, ((π.t0, (x, k, true)), []))).E fun r => ind r.1) = 1)
    (i : ((unifT K).E fun x => ((named x l U).out (σ.on (ideal (prog once W f') P' 0 [] (fixed Pt x))).sys).E ind) ≤ 1 / (card K : Nat)) :
    1 - 1 / (card K : Nat) ≤ δ := by
  have : Nonempty K := ⟨0⟩
  have a := E_mono (unifT K) fun x => leL (Eq.symm ((E_out _ _ _).trans ((on_init _ _ _).trans ((ora_init _ _ _).trans
    ((on_init _ _ _).trans ((fixed_init x _).trans ((E_congr _ (r x)).trans (unifT_mass K)))))))) (h x Bool (named x l U) ind (test_ind id))
  rw [E_add, E_const, E_const, unifT_mass] at a
  grind
variable {W : List Pt} {P : Pol Pt} {σ : Simu A C (Qa Pt K) (Ca Pt K)} {l : List (Appr Pt K)} {U : Prog A C K}
theorem unnamed_response : ((unifT K).E fun x =>
    ((named x l U).out (σ.on (ideal (prog true W response) P 0 [] (fixed Pt x))).sys).E ind) ≤ 1 / (card K : Nat) :=
  unnamed true W _ P σ l (fun _ _ _ _ => rfl) (Ok := (· ≠ [])) (fun _ vs _ o h => by cases vs; exact absurd rfl o; cases h)
    (fun x m _ _ h => by
      cases h; exact ⟨(· + m * x), (· - m * x), fun k => by grind, fun k => by grind, fun k => ⟨by grind, by simp⟩⟩) U
theorem unnamed_scaled : ((unifT K).E fun x =>
    ((named x l U).out (σ.on (ideal (prog true W scaled) P 0 [] (fixed Pt x))).sys).E ind) ≤ 1 / (card K : Nat) :=
  unnamed true W _ P σ l (fun _ _ _ _ => rfl) (Ok := fun vs => vs = [0] ∨ vs = [0, 0])
    (fun _ vs _ o h => by rcases o with rfl | rfl <;> cases h; exact ⟨0, fun x _ => by grind, .inr rfl⟩)
    (fun x m _ _ h => by cases h; exact ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, .inl rfl⟩⟩) U
theorem unnamed_plain (once : Bool) (h : ∀ m, ¬ P.Signed once l m) : ((unifT K).E fun x =>
    ((named x l U).out (σ.on (ideal (prog once W plain) P 0 [] (fixed Pt x))).sys).E ind) ≤ 1 / (card K : Nat) :=
  unnamed once W _ P σ l (fun m _ s => absurd s (h m)) (Ok := fun _ => False) (fun _ _ _ o => o.elim) (fun _ m _ s => absurd s (h m)) U
local macro "play" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [named, approve, script, start, step, lay, echo, diff, scheme', run', party', party, Res.sys, Proto.on, Res.par, oracle, run,
    box, hasty, unchecked, wrap, Prog.run, Prog.map, Prog.bind, probe, peek, prog, response, plain, scaled, reads, infos, opn, advance,
    inR, HP.prog, read1, readAll, Prg.name, put, Approved, Cache.keep, Cache.val, BSt.Asked, Dist.map, call, resp_reads, scal_reads,
    plain_reads, resp_diff, scal_one, $ts,*])

variable (P) (P' : Pol Pt) {i j c : Pt}
/-- **The echo is needed**, for each simulator that serves all values of x. -/
theorem echo_key (hW : P.ok W) (hi : i ∈ W) (hj : j ∈ W) (ci : P.cor i = false) (cj : P.cor j = false) (ne : i ≠ j) (σ)
    (h : ∀ x : K, Realizes δ (scheme' { echo := false } (prog true W response) P [] ((box (reads P.cor)).on (fixed Pt x))) σ
      (ideal (prog true W response) P' 0 [] (fixed Pt x))) : 1 - 1 / (card K : Nat) ≤ δ :=
  gap_key h [(i, 0, none), (j, 1, none)] (script .log (diff 1) [start i 0, start j 1])
    (fun x k => by play [hW, hi, hj, ci, cj, ne, ne.symm]) unnamed_response
/-- **Agreement in F_open is needed.** -/
theorem agreement_key (hW : P.ok W) (hi : i ∈ W) (hj : j ∈ W) (ci : P.cor i = false) (cj : P.cor j = false) (ne : i ≠ j) (σ)
    (h : ∀ x : K, Realizes δ (scheme (prog true W response) P [] ((hasty (reads P.cor)).on (fixed Pt x))) σ
      (ideal (prog true W response) P' 0 [] (fixed Pt x))) : 1 - 1 / (card K : Nat) ≤ δ :=
  gap_key (fun x => scheme'_on .. ▸ h x) [(i, 0, none), (j, 1, none)]
    (script .log (diff 1) [start i 0, start j 1, lay (echo i W 0), lay (echo j W 1), step i 0, step j 1])
    (fun x k => by play [hW, hi, hj, ci, cj, ne, ne.symm]) unnamed_response
variable (hW : P.ok [i, j, c]) (ci : P.cor i = false) (cj : P.cor j = false) (cc : P.cor c = true) (ne : i ≠ j)
include hW ci cj cc ne
/-- **The echo must name the input.** -/
theorem label_key (σ) (h : ∀ x : K,
    Realizes δ (scheme' { tag := fun _ : K => 0 } (prog true [i, j, c] response) P [] ((box (reads P.cor)).on (fixed Pt x))) σ
      (ideal (prog true [i, j, c] response) P' 0 [] (fixed Pt x))) : 1 - 1 / (card K : Nat) ≤ δ :=
  gap_key h [(i, 0, none), (j, 1, none)] (script .log (diff 1)
    [start i 0, start j 1, lay (echo i [i, j, c] 0), lay (echo j [i, j, c] 0), step i 0, step j 1])
    (fun x k => by play [hW, ci, cj, cc, ne, ne.symm]) unnamed_response
/-- **A party must begin a session once only.** -/
theorem fresh_key (σ) (h : ∀ x : K,
    Realizes δ (scheme' { fresh := false } (prog true [i, j, c] response) P [] ((box (reads P.cor)).on (fixed Pt x))) σ
      (ideal (prog true [i, j, c] response) P' 0 [] (fixed Pt x))) : 1 - 1 / (card K : Nat) ≤ δ :=
  gap_key h [(i, 0, none), (j, 0, none), (i, 1, none), (j, 1, none)] (script .log (diff 3)
    [start i 0, start j 0, lay (echo i [i, j, c] 0), step i 0, start i 1, start j 1, lay (echo i [i, j, c] 1), step i 1])
    (fun x k => by play [hW, ci, cj, cc, ne, ne.symm]) unnamed_response
/-- **The test of the approval is needed.** -/
theorem approval_key (once : Bool) (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) (σ) (h : ∀ x : K,
    Realizes δ (scheme' { approved := false } (prog once [i, j, c] plain) P [] ((box (reads P.cor)).on (fixed Pt x))) σ
      (ideal (prog once [i, j, c] plain) P 0 [] (fixed Pt x))) : 1 - 1 / (card K : Nat) ≤ δ :=
  gap_key h [] (script .log (·.headD 0) [start i 0, start j 0, lay (echo i [i, j, c] 0), step i 0])
    (fun x k => by cases once <;> play [hW, ci, cj, cc, ne, ne.symm]) (unnamed_plain once (Ev.not_signed P once hP))
/-- **Openings before the last must be checked.** -/
theorem check_key (σ) (h : ∀ x : K,
    Realizes δ (scheme (prog true [i, j, c] scaled) P [] ((unchecked (reads P.cor)).on (fixed Pt x))) σ
      (ideal (prog true [i, j, c] scaled) P' 0 [] (fixed Pt x))) : 1 - 1 / (card K : Nat) ≤ δ :=
  gap_key (fun x => scheme'_on .. ▸ h x) [(i, 0, none), (j, 0, none)] (script (.inl .log) (·.headD 0)
    [start i 0, start j 0, lay (.inl (echo i [i, j, c] 0)), lay (.inl (echo j [i, j, c] 0)), step i 0, step j 0, lay (.inr 1),
      lay (.inl (.allow i ⟨((), 0, 1), [i, j, c], [1, 2], fun _ => 0⟩)), step i 0])
    (fun x k => by play [hW, ci, cj, cc, ne, ne.symm]) unnamed_scaled

end Frm.Mut
