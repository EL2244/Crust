import Coordinator.DFaceB
import Coordinator.DHolds2
/-! A call of free closes the phase at an active holder. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {b : Bat} {i : Place}

structure FaceD (o : Ops) (U : Setup) (s : Sheet) (V : Tru) (Lone : Option SP → Prop) : Prop where
  start : ∀ i, V.act i → Lone (some (V.st i 0))
  keeps : ∀ x i c, Lone x → c.head? = some 8 ∨ c = reqB s → Lone (serveS o U s x i c).2
  six : ∀ x i, Lone x → PhaseOver s (serveS o U s x i (11 :: phNo s.I :: 6 :: 0 :: zeros 45)).2
  key : ∀ i, V.act i → V.chalIx < 6 → ∀ bit : Bool,
    PhaseOver s (serveS o U s (some (V.st i 3)) i (11 :: phNo s.I :: V.chalIx :: bit.toNat :: encP (V.key i (V.chalIx / 2)))).2
/-- One place at most holds the number of the request, and none while its phase number is unused. -/
def LnOk (s : Sheet) (L : List (List Nat)) (un : List Nat) : Prop := (∀ J ∈ L, Shape J) ∧
  (∃ t0 : Nat, ∀ t J, L[t]? = some J → phNo J = phNo s.I → t = t0) ∧ (s.I.getLastD 0 ∈ un → ∀ J ∈ L, phNo J ≠ phNo s.I)
def LnSame (Q R : SP) : Prop := R.dead = Q.dead ∧ R.unused = Q.unused ∧ R.phases.map (·.I) = Q.phases.map (·.I)
theorem ln_at {Q : SP} {p : Nat} {x : RPhase × Nat} (h : phaseAt Q p = some x) : Q.phases[x.2]? = some x.1 ∧ phNo x.1.I = p :=
  ⟨List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some h), by have := List.find?_some h; exact (of_decide_eq_true this).1⟩
theorem ln_set {Q : SP} {φ ψ : RPhase} {t : Nat} (m : Q.phases[t]? = some φ) (e : ψ.I = φ.I) : LnSame Q { Q with phases := Q.phases.set t ψ } := by
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 m
  refine ⟨rfl, rfl, ?_⟩
  show (Q.phases.set t ψ).map _ = _
  rw [List.map_set, e, ← List.map_set (f := fun x : RPhase => x.I), List.set_getElem_self]
theorem ln_phase (Q : SP) (inp msg : Bytes) : LnSame Q (call o U Q .phase inp msg).2.1 := by
  have r : LnSame Q Q := ⟨rfl, rfl, rfl⟩
  unfold call
  dsimp only
  split
  · exact r
  split
  case h_2 => exact r
  next x _ _ _ e =>
  unfold steps
  dsimp only
  split
  · split
    · unfold opening; dsimp only; split <;> exact r
    · exact r
  split
  · split
    · unfold Spec.check; split <;> exact r
    · exact r
  split
  · exact r
  split
  case h_2 => exact r
  unfold Spec.online
  dsimp only
  repeat' split
  all_goals first | exact r | exact ln_set (ln_at e).1 rfl
theorem ln_begin (Q : SP) (c : Prop) [Decidable c] (inp msg : Bytes) : let R := (call o U Q (if c then .begin else .assist) inp msg).2.1
    let I := codesOf (inp.drop 32); R = Q ∨ (∀ t ∈ I, t ∈ Q.unused) ∧ R.dead = Q.dead ∧ R.unused = Q.unused.filter (· ∉ I) ∧
      R.phases.map (·.I) = Q.phases.map (·.I) ++ [I] := by
  have k : ∀ cs k own ms I M, let R := (begin o U Q cs k own ms I M).2.1
      R = Q ∨ (∀ t ∈ I, t ∈ Q.unused) ∧ R.dead = Q.dead ∧ R.unused = Q.unused.filter (· ∉ I) ∧ R.phases.map (·.I) = Q.phases.map (·.I) ++ [I] := by
    intro cs k own ms I M
    unfold begin
    split
    · exact .inl rfl
    · next z => exact .inr ⟨(Classical.not_not.1 z).2.2.2.2.2.1, rfl, rfl, List.map_append⟩
  split <;> unfold call <;> dsimp only <;> split
  all_goals first | exact .inl rfl | skip
  all_goals split
  all_goals first | exact .inl rfl | skip
  all_goals split
  all_goals first | exact .inl rfl | exact k ..
theorem ln_none (B : Base o U s hon P b) (h : (tru o U s hon P b).act i) : ∀ φ ∈ (proc P b i).phases, Shape φ.I ∧ phNo φ.I ≠ phNo s.I := fun φ m => by
  obtain ⟨sh, t⟩ := (fc_par B h).1.inv.spent φ m
  obtain ⟨⟨-, s2, -, s4, -⟩, -⟩ := fc_shape B
  refine ⟨sh, fun e => ?_⟩
  have t4 := sh.2.2.2.1
  have e' : φ.I.getLastD 0 = s.I.getLastD 0 := by unfold phNo at e; omega
  exact t _ (Hon.last_mem sh.2.1) (e' ▸ h.2.2.2.2.2.1 _ (Hon.last_mem s2))
theorem ln_six {Q : SP} (d : Q.dead = false) (k : LnOk s (Q.phases.map (·.I)) Q.unused) :
    ∀ φ ∈ (call o U Q .free (phNo s.I :: 6 :: 0 :: zeros 45) []).2.1.phases, phNo φ.I = phNo s.I → φ.over = true := by
  cases e : phaseAt Q (phNo s.I) with
  | none =>
    have z : call o U Q .free (phNo s.I :: 6 :: 0 :: zeros 45) [] = Spec.still Q := by
      unfold call; simp only [d, Bool.false_eq_true, if_false, List.headD_cons, e]
    rw [z]
    intro φ m a
    obtain ⟨t, m⟩ := List.getElem?_of_mem m
    exact Classical.byContradiction fun c => List.find?_eq_none.1 e (φ, t) (List.mem_zipIdx_iff_getElem?.2 m) (decide_eq_true ⟨a, c⟩)
  | some y =>
    obtain ⟨a1, a2⟩ := ln_at e
    have z := Hon.p2_call_free (o := o) (U := U) (g := 6) (z := List.replicate 10 0) false d e rfl
    have n : (nonces y.1.I).length ≤ 3 := by
      have := (k.1 _ (List.mem_map_of_mem (List.mem_of_getElem? a1))).2.2.1; simp [nonces]; omega
    unfold free at z
    dsimp only at z
    rw [if_pos (by omega), show encP (List.replicate 10 (0 : FP)) = zeros 45 from rfl] at z
    rw [show call o U Q .free (phNo s.I :: 6 :: 0 :: zeros 45) [] = _ from z]
    intro φ m a
    obtain ⟨t, m⟩ := List.getElem?_of_mem (show φ ∈ Q.phases.set y.2 { y.1 with over := true } from m)
    obtain ⟨t0, u⟩ := k.2.1
    by_cases c : y.2 = t
    · rw [← c, List.getElem?_set_self (List.getElem?_eq_some_iff.1 a1).1] at m
      cases m; rfl
    · rw [List.getElem?_set_ne c] at m
      exact absurd ((u _ _ (by rw [List.getElem?_map, a1]; rfl) a2).trans (u _ _ (by rw [List.getElem?_map, m]; rfl) a).symm) c
theorem faceD (B : Base o U s hon P b) : ∃ Lone, FaceD o U s (tru o U s hon P b) Lone := by
  refine ⟨fun x => ∀ Q, x = some Q → Q.dead = false ∧ LnOk s (Q.phases.map (·.I)) Q.unused, fun i h => ?_, fun x i c l e => ?_,
    fun x i l => ?_, fun i h c bit => ?_⟩
  · rintro _ ⟨⟩
    have z : ∀ J ∈ (proc P b i).phases.map (·.I), Shape J ∧ phNo J ≠ phNo s.I := List.forall_mem_map.2 (ln_none B h)
    exact ⟨h.2.2.2.1.1, fun J m => (z J m).1, ⟨0, fun _ J m a => absurd a (z J (List.mem_of_getElem? m)).2⟩, fun _ J m => (z J m).2⟩
  · cases x with
    | none => nofun
    | some Q =>
    obtain ⟨d, k⟩ := l Q rfl
    rintro _ ⟨⟩
    rcases e with e | rfl
    · have z := ln_phase (o := o) (U := U) Q c.tail (if c.head? = some 7 then s.M else [])
      rw [entryOf, if_pos e, z.1, z.2.1, z.2.2]
      exact ⟨d, k⟩
    obtain ⟨_, _, _, _, -, -, rd⟩ := B.sheet
    have z := ln_begin (o := o) (U := U) Q (i.val ∈ asked (s.ms ++ s.I.flatMap (le 2))) (s.ms ++ s.I.flatMap (le 2)) s.M
    rw [List.drop_left' rd.req.1, (Hon.codesOf_enc (fb_codes rd.req.2.2.1)).1] at z
    show (fun R : SP => R.dead = false ∧ LnOk s (R.phases.map (·.I)) R.unused)
      (call o U Q (if i.val ∈ asked (s.ms ++ s.I.flatMap (le 2)) then .begin else .assist) (s.ms ++ s.I.flatMap (le 2)) s.M).2.1
    rcases z with z | ⟨z0, z1, z2, z3⟩
    · rw [z]; exact ⟨d, k⟩
    have lm := Hon.last_mem rd.req.2.2.1.2.1
    show _ ∧ _
    rw [z1, z2, z3]
    refine ⟨d, fun J m => (List.mem_append.1 m).elim (k.1 J) fun y => List.mem_singleton.1 y ▸ rd.req.2.2.1,
      ⟨(Q.phases.map (·.I)).length, fun t J m a => ?_⟩, fun y => absurd lm (of_decide_eq_true (List.mem_filter.1 y).2)⟩
    have := (List.getElem?_eq_some_iff.1 m).1
    rw [List.length_append, List.length_singleton] at this
    refine Classical.byContradiction fun y => ?_
    rw [List.getElem?_append_left (by omega)] at m
    exact k.2.2 (z0 _ lm) J (List.mem_of_getElem? m) a
  · cases x with
    | none => nofun
    | some Q => rintro _ ⟨⟩; exact ln_six (l Q rfl).1 (l Q rfl).2
  · obtain ⟨-, -, -, -, -, -, -, -, pa, -⟩ := act_facts B h
    obtain ⟨g1, g2, -⟩ := fb_chalIx B h c
    let V := tru o U s hon P b
    let φ := b.phaseT o U s (proc P b i) 3
    have e := Hon.p2_call_free (o := o) (U := U) (Q := V.st i 3) (g := V.chalIx) (z := V.key i (V.chalIx / 2)) bit h.2.2.2.1.1 (pa φ rfl rfl _ _)
      (PB.Alg.tab_len _ _)
    unfold free at e
    dsimp only at e
    rw [if_neg (show ¬ 2 * (nonces φ.I).length ≤ V.chalIx from Nat.not_le.2 g1), if_neg (show ¬ φ.r ≠ 3 from fun z => z rfl),
      if_pos (show V.key i (V.chalIx / 2) = keyOf (V.st i 3).out (phNo φ.I) V.chalIx from g2)] at e
    show PhaseOver s (some (call o U (V.st i 3) .free (phNo s.I :: V.chalIx :: bit.toNat :: encP (V.key i (V.chalIx / 2))) []).2.1)
    rw [e]
    rintro _ ⟨⟩ ψ m a
    have m : ψ ∈ ((proc P b i).phases ++ [φ]).set (proc P b i).phases.length { φ with over := true } := m
    rw [Hon.p2_set_snoc] at m
    exact (List.mem_append.1 m).elim (fun y => absurd a (ln_none B h ψ y).2) fun y => by rw [List.mem_singleton.1 y]
end Threshold.Moulin.Out
