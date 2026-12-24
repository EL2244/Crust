import Frm.StdGuardMain
namespace Frm.Std
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Ev
variable {Pt Pb In X Out HX HY α : Type} (F : Alg X Pb In Out HX HY) (P : Pol Pt) (once : Bool) (uY : List HY)

theorem hits_res (b : FS X Pt In HX HY → TQ Pt In HX → TA Pt Pb In Out HY → Prop) (T : Prog (TQ Pt In HX) (TA Pt Pb In Out HY) α) :
    hits (F.res P once uY).sys b T = F.gen.E fun k => hit (sS F P once uY) b T (k, [], [], []) :=
  E_map (fun k => ((k, [], [], []) : FS X Pt In HX HY)) F.gen _

theorem ask_le (bad : X → In → Out → Prop) (k : X) (T : Prog (TQ Pt In HX) (TA Pt Pb In Out HY) α) (τ l gv) :
    hit (sS F P once uY) (badE bad) T (k, τ, l, gv) ≤ till (single F uY k) (fun _ q a => ∃ m o, q = .inr m ∧ a = .inr o ∧ bad k m o)
      (T.via (toImpl (F.pub k)) (l, gv)) τ fun _ => 0 := by
  induction T generalizing τ l gv with
  | ret x => exact Rat.le_refl
  | coin d c ih => exact E_mono _ fun b => ih b τ l gv
  | ask q c ih =>
    simp only [hit, via, till_bind]
    rcases q with (x | a | i) | (x | _ | _ | i | m)
    · rw [s_hashL]; simp only [toImpl, till_map, inL, call, till, single, E_map]
      exact E_mono _ fun r => by rw [if_neg (by simp [badE]), if_neg (by simp)]; exact ih _ _ _ _
    · rw [s_approve, if_neg (by simp [badE])]; exact ih _ _ _ _
    · rw [s_key, if_neg (c := badE _ _ _ _) (by simp [badE])]; exact ih _ _ _ _
    · rw [s_hashR]; simp only [toImpl, till_map, inL, call, till, single, E_map]
      exact E_mono _ fun r => by rw [if_neg (by simp [badE]), if_neg (by simp)]; exact ih _ _ _ _
    · rw [s_appr, if_neg (by simp [badE])]; exact ih _ _ _ _
    · rw [s_pub, if_neg (by simp [badE])]; exact ih _ _ _ _
    · rw [s_give, if_neg (by simp [badE])]; exact ih _ _ _ _
    · rw [s_eval]; simp only [toImpl, till_map, inR, call, till, single, E_map]
      split
      · refine E_mono _ fun r => ?_
        by_cases b : bad k m r.1
        · rw [if_pos ⟨_, _, rfl, rfl, b⟩, if_pos ⟨_, _, rfl, rfl, b⟩]; exact Rat.le_refl
        · rw [if_neg (by simpa [badE] using b), if_neg (by simpa using b)]; exact ih _ _ _ _
      · exact E_nonneg _ fun r => by split; decide; exact (till_test test_zero _ _).1
/-- A bad output of the oracle is a win in the single-party game of soundness. -/
theorem strays_le_unsound (bad : X → In → Out → Prop) (T : Prog (TQ Pt In HX) (TA Pt Pb In Out HY) α) :
    strays F P once uY bad T ≤ unsound F uY bad (toAsk T) := by
  refine Rat.le_trans (le_of_eq' (hits_res F P once uY (badE bad) T)) (E_mono _ fun k => ?_)
  rw [hit_eq (toAsk T _)]; unfold toAsk; rw [till_map]
  exact ask_le F P once uY bad k T [] [] []

def badA (P : Pol Pt) (V : X → In → Prop) (s : FS X Pt In HX HY) (q : TQ Pt In HX) (_ : TA Pt Pb In Out HY) : Prop :=
  ∃ a, q = .inl (.approve a) ∧ P.cor a.1 = false ∧ ¬ V s.1 a.2.1
theorem signed_honest (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) {l : List (Appr Pt In)} {m} (h : P.Signed once l m) :
    ∃ a ∈ l, P.cor a.1 = false ∧ a.2.1 = m := by
  obtain ⟨W, o, g⟩ := h
  have : ∃ i, P.cor i = false ∧ Approved l i W m := by
    cases once
    · obtain ⟨i, _, c, a⟩ := g; exact ⟨i, c, a⟩
    · obtain ⟨i, a, c⟩ := hP W o; exact ⟨i, c, g i a c⟩
  obtain ⟨i, c, a | a⟩ := this <;> exact ⟨_, a, c, rfl⟩
theorem appr_le (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) (V : X → In → Prop) (k : X)
    (T : Prog (TQ Pt In HX) (TA Pt Pb In Out HY) α) (τ l gv) (h : ∀ a ∈ l, P.cor a.1 = false → V k a.2.1) :
    hit (sS F P once uY) (badE fun k m _ => ¬ V k m) T (k, τ, l, gv) ≤ hit (sS F P once uY) (badA P V) T (k, τ, l, gv) := by
  induction T generalizing τ l gv with
  | ret x => exact Rat.le_refl
  | coin d c ih => exact E_mono _ fun b => ih b τ l gv h
  | ask q c ih =>
    simp only [hit]
    rcases q with (x | a | i) | (x | _ | _ | i | m)
    · rw [s_hashL, s_hashL]
      exact E_mono _ fun r => by rw [if_neg (by simp [badE]), if_neg (by simp [badA])]; exact ih _ _ _ _ h
    · rw [s_approve, s_approve, if_neg (by simp [badE])]
      split
      · exact hit_eq (st := sS F P once uY) _ _ ▸ (till_test test_zero _ _).2
      · next c =>
        exact ih _ _ _ _ fun b hb e => (List.mem_cons.1 hb).elim
          (fun q => byContradiction fun z => c ⟨b, q ▸ rfl, e, z⟩) fun q => h b q e
    · rw [s_key, s_key, if_neg (c := badE _ _ _ _) (by simp [badE]), if_neg (c := badA _ _ _ _ _) (by simp [badA])]; exact ih _ _ _ _ h
    · rw [s_hashR, s_hashR]
      exact E_mono _ fun r => by rw [if_neg (by simp [badE]), if_neg (by simp [badA])]; exact ih _ _ _ _ h
    · rw [s_appr, s_appr, if_neg (by simp [badE]), if_neg (by simp [badA])]; exact ih _ _ _ _ h
    · rw [s_pub, s_pub, if_neg (by simp [badE]), if_neg (by simp [badA])]; exact ih _ _ _ _ h
    · rw [s_give, s_give, if_neg (by simp [badE]), if_neg (by simp [badA])]; exact ih _ _ _ _ h
    · rw [s_eval, s_eval]
      split
      · next c =>
        obtain ⟨a, x, y, z⟩ := signed_honest P once hP c
        have v : V k m := z ▸ h a x y
        exact E_mono _ fun r => by rw [if_neg (by simpa [badE] using v), if_neg (by simp [badA])]; exact ih _ _ _ _ h
      · exact Rat.le_refl
/-- The chance the oracle evaluates an input outside V is at most the chance an honest party approves an input outside V. -/
theorem strays_le_offside (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) (V : X → In → Prop)
    (T : Prog (TQ Pt In HX) (TA Pt Pb In Out HY) α) : strays F P once uY (fun k m _ => ¬ V k m) T ≤ offside F P once uY V T :=
  Rat.le_trans (le_of_eq' (hits_res F P once uY (badE fun k m _ => ¬ V k m) T)) (Rat.le_trans
    (E_mono _ fun k => appr_le F P once uY hP V k T [] [] [] fun _ h => nomatch h) (le_of_eq' (hits_res F P once uY (badA P V) T).symm))

theorem hit_zero {Q A σ : Type} {st : Step σ Q A} {bad : σ → Q → A → Prop} {c : Q → Nat} (h : ∀ s q a, bad s q a → 0 < c q)
    {T : Prog Q A α} (hT : Budget c T 0) (s : σ) : hit st bad T s ≤ 0 := by
  induction T generalizing s with
  | ret x => exact Rat.le_refl
  | coin d k ih => exact E_le_const _ Rat.le_refl fun b hb => ih b (hT b hb) s
  | ask q k ih =>
    refine E_le_const _ Rat.le_refl fun r _ => ?_
    rw [if_neg fun b => by have := h _ _ _ b; have := hT.1; omega]
    exact ih _ ((hT.2 _).mono (Nat.sub_le _ _)) _

section game
variable {A C A' C' : Type} (S : Simu A' C' A C) (I : Res (SH Pt In HX) (SB Pb HY) A C)
  (bad : I.σ → SH Pt In HX ⊕ A → SB Pb HY ⊕ C → Prop) (vf : Pb → In → Out → Prog HX HY Bool)
def onlyH : SH Pt In HX ⊕ A → Nat | .inl (.hash _) => 0 | .inl (.key _) => 0 | _ => 1
theorem viaHash_only (U : Prog HX HY α) : Budget onlyH (viaHash U : Prog (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C) α) 0 := by
  induction U with
  | ret x => trivial
  | ask x k ih => simp only [viaHash]; exact ⟨Nat.le_refl _, fun a => by rcases a with (y | _ | _) | _ <;> first | exact ih _ | exact budget_fail _ _⟩
  | coin d k ih => exact fun b _ => ih b
theorem last_only (r) : Budget onlyH (last (A := A) (C := C) P once vf r) 0 :=
  ⟨Nat.le_refl _, fun a => by
    rcases a with (y | _ | _ | k) | _ <;> try trivial
    dsimp only; split; trivial; exact viaHash_only _⟩
theorem via_only {U : Prog (SH Pt In HX ⊕ A') (SB Pb HY ⊕ C') α} (hU : Budget onlyH U 0) (t : S.τ) :
    Budget (onlyH (A := A)) (U.via (stepOf S) t) 0 := by
  induction U generalizing t with
  | ret x => trivial
  | coin d k ih => exact fun b hb => ih b (hU b hb) t
  | ask q k ih =>
    have := hU.1
    rcases q with (x | _ | i) | _
    · simp only [via, stepOf, inL, call, Prog.map, Prog.bind]
      exact ⟨Nat.le_refl _, fun a => by
        cases a
        · simp only [inL, Prog.bind]; exact ih _ (hU.2 _) t
        · exact fun b _ => b.elim⟩
    · cases this
    · simp only [via, stepOf, inL, call, Prog.map, Prog.bind]
      exact ⟨Nat.le_refl _, fun a => by
        cases a
        · simp only [inL, Prog.bind]; exact ih _ (hU.2 _) t
        · exact fun b _ => b.elim⟩
    · cases this
theorem hit_game (hb : ∀ s q a, bad s q a → 0 < onlyH q) (T : Prog (SH Pt In HX ⊕ A') (SB Pb HY ⊕ C') (Pt × In × Out)) :
    hits I.sys bad (S.absorb (game P once vf T)) ≤ hits I.sys bad (S.absorb T) := by
  have key : ∀ (T : Prog (SH Pt In HX ⊕ A') (SB Pb HY ⊕ C') (Pt × In × Out)) l t s,
      till I.sys.step bad (((T.via note l).bind (last P once vf)).via (stepOf S) t) s (fun _ => 0) ≤
        till I.sys.step bad (T.via (stepOf S) t) s fun _ => 0 := fun T => by
    induction T with
    | ret x => exact fun l t s => hit_eq (st := I.sys.step) _ s ▸ hit_zero hb (via_only S (last_only P once vf _) t) s
    | coin d k ih => exact fun l t s => E_mono _ fun b => ih b l t s
    | ask q k ih =>
      intro l t s
      simp only [via, note, Prog.bind, till_bind]
      exact till_mono (fun r => ih _ _ _ _) _ _
  refine E_mono _ fun s => ?_
  rw [hit_eq, hit_eq, absorb_of, absorb_of, till_map, till_map, game_last]
  exact key T [] S.t0 s
end game

end Frm.Std
