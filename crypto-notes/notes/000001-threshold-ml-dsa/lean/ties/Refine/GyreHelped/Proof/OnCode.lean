import Refine.GyreHelped.Proof.Sign
import Refine.GyreHelped.Proof.Finish
import Refine.GyreHelped.Proof.RunParts
/-! # The translated calls in sequence -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

open Aeneas.Std.WP
attribute [-simp] List.ofFn_succ

variable {O : Oracles} {P : Setting}

theorem Sent.small {v b} (h : Sent v b) (s : Small b) : Small v.val := by rwa [Small, ← bytes_length, (h : _ = _)]
theorem allOfCode_spec {f} {F : Signer P → Except Abort Bytes × Signer P}
    (step : ∀ x s, IsSigner O x s → f x ⦃ r x' => Gives Sent r (F s).1 ∧ IsSigner O x' (F s).2 ⦄)
    (small : ∀ x s b, IsSigner O x s → (F s).1 = .ok b → Small b) {s : Fin P.N → Signer P} :
    ∀ {S : List (Fin P.N)} {x}, S.Nodup → (∀ j ∈ S, IsSigner O (x j) (s j)) → allOfCode f S x ⦃ r x' =>
      Gives (fun v l => owned v = l ∧ v.length = S.length ∧ (∀ b ∈ v, Small b.val) ∧ (∀ j ∈ S, IsSigner O (x' j) (F (s j)).2) ∧
        ∀ j ∉ S, x' j = x j) r (allOf S F s).1 ⦄
  | [], x, _, _ => (spec_ok _).2 ⟨rfl, rfl, by simp, by simp, by simp⟩
  | j :: S, x, nd, h => by
    obtain ⟨new, nd⟩ := List.nodup_cons.1 nd
    have hj := h j List.mem_cons_self
    unfold allOfCode
    step with step (x j) (s j) hj as ⟨r, y, g, hy⟩
    simp only [allOf, List.mapM_cons]
    rcases e : (F (s j)).1 with err | b <;> rw [e] at g <;> rcases r with v | err' <;> simp only [Gives] at g
    · exact (spec_ok _).2 g
    have ih := allOfCode_spec step small (s := s) (x := Function.update x j y) nd fun i hi => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi new)]; exact h i (List.mem_cons_of_mem _ hi)
    dsimp only
    step with ih as ⟨r', x', g'⟩
    simp only [allOf] at g'
    rcases e' : S.mapM (fun j => (F (s j)).1) with err | l <;> rw [e'] at g' <;> rcases r' with u | err' <;> simp only [Gives] at g'
    · exact (spec_ok _).2 g'
    obtain ⟨g1, g2, g3, g4, g5⟩ := g'
    refine (spec_ok _).2 ⟨by rw [← g1, ← (g : _ = _)]; rfl, by simp [g2], ?_, ?_, fun i hi => ?_⟩
    · exact List.forall_mem_cons.2 ⟨Sent.small g (small _ _ b hj e), g3⟩
    · exact List.forall_mem_cons.2 ⟨by rwa [g5 j new, Function.update_self], g4⟩
    · rw [List.mem_cons, not_or] at hi
      rw [g5 i hi.2, Function.update_of_ne hi.1]

theorem small_wire {l : List Fq} (h : l.length < 2 ^ 20) : Small (wire l) := by rw [Small, wire_length]; omega
theorem small1 {s : Signer P} {msg b r} (h : (s.round1 O msg b).1 = .ok r) : Small r := by
  unfold Signer.round1 at h
  repeat' split at h
  all_goals cases h
  exact small_wire (by simp)
theorem small2 {s : Signer P} {b r} (h : (s.round2 O b).1 = .ok r) : Small r := by
  unfold Signer.round2 at h
  repeat' split at h
  all_goals cases h
  exact small_wire (by simp)
theorem small3 {x} {s : Signer P} {b r} (hs : IsSigner O x s) (h : (s.round3 O b).1 = .ok r) : Small r := by
  unfold Signer.round3 at h
  split at h
  · cases h
  split at h
  swap
  · cases h
  rename_i a _ _ held
  dsimp only at h
  split at h <;> cases h
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 held
  have := ((List.forall₂_iff_get.1 hs.held).2 _ (hs.held.length_eq ▸ lt) lt).share.formed.2.1
  rw [List.get_eq_getElem, e] at this
  have hN := P.signers
  exact small_wire (by rw [third_length, this]; omega)
theorem smallTwo {s : Session P} {l r} (h : (s.roundTwo O l).1 = .ok r) : Small r := by
  unfold Session.roundTwo at h
  split at h <;> cases h
  simp [Small, Session.claimOne, request2, Name.bytes_length, wire_length]
theorem smallThree {s : Session P} {l r} (h : (s.roundThree O l).1 = .ok r) : Small r := by
  unfold Session.roundThree Session.claimTwo at h
  split at h
  swap
  · cases h
  split at h
  · cases h
  simp only [Bind.bind, Except.bind] at h
  split at h <;> cases h
  simp [Small, request3, Name.bytes_length, wire_length]

theorem orStop_spec {α β γ δ : Type} {R : α → β → Prop} {R' : γ → δ → Prop} {r e} {k : α → Result (core.result.Result γ Abort)}
    {k' : β → Except Abort δ} (g : Gives R r e) (h : ∀ a b, R a b → e = .ok b → k a ⦃ x => Gives R' x (k' b) ⦄) :
    orStop r k ⦃ x => Gives R' x (e >>= k') ⦄ := by
  rcases r with a | err <;> rcases e with err' | b <;> simp only [Gives] at g
  · exact h a b g rfl
  · exact (spec_ok _).2 g
theorem sliceOf_spec {α : Type} (l : List α) (h : l.length ≤ 1024) : sliceOf l ⦃ s => s.val = l ⦄ := by
  have := usize_big
  rw [sliceOf, dif_pos (by omega)]; simp

theorem runsOnCode [Wide] : RunsOnCode := by
  intro X O P p x s f g msg first hX hp hx hf sm e
  have sg := fun x s h => ((signs O P p hX hp).2 x s h).2.2.2
  have ld := fun x s h => ((leads O P p hX hp).2 x s h).2.2.2.2.2.2
  obtain ⟨nd, hT, -⟩ := hx.share.formed
  have hN := P.signers
  unfold runCode run
  rw [← e]
  step with allOfCode_spec (fun x s h => (sg x s h first sm).2.1 msg) (fun _ _ _ _ => small1) nd hf as ⟨one, f1, g1⟩
  refine orStop_spec g1 fun v1 _ ⟨e1, n1, s1, h1, _⟩ _ => ?_
  subst e1
  step with sliceOf_spec v1 (by omega) as ⟨u1, hu1⟩
  step with (ld x s hx u1 (hu1 ▸ s1)).2.2.1 as ⟨second, x2, g2, hx2⟩
  rw [hu1] at g2 hx2
  refine orStop_spec g2 fun r2 _ e2 t2 => ?_
  have sm2 : Small r2.deref.val := by rw [deref_val]; exact Sent.small e2 (smallTwo t2)
  subst e2
  step with allOfCode_spec (s := (allOf s.a.S (·.round1 O (bytes msg.val) (bytes first.val)) g).2)
    (fun x s h => (sg x s h r2.deref sm2).2.2.1) (fun _ _ _ _ => small2) nd h1 as ⟨two, f2, g3⟩
  rw [deref_val] at g3
  refine orStop_spec g3 fun v2 _ ⟨e3, n2, s2, h2, _⟩ _ => ?_
  subst e3
  step with sliceOf_spec v2 (by omega) as ⟨u2, hu2⟩
  step with (ld x2 _ hx2 u2 (hu2 ▸ s2)).2.2.2.1 as ⟨third, x3, g4, hx3⟩
  rw [hu2] at g4 hx3
  refine orStop_spec g4 fun r3 _ e4 t4 => ?_
  have sm3 : Small r3.deref.val := by rw [deref_val]; exact Sent.small e4 (smallThree t4)
  subst e4
  step with allOfCode_spec (s := (allOf s.a.S (·.round2 O (bytes r2.val)) (allOf s.a.S (·.round1 O (bytes msg.val) (bytes first.val)) g).2).2)
    (fun x s h => (sg x s h r3.deref sm3).2.2.2) (fun _ _ _ => small3) nd h2 as ⟨three, f3, g5⟩
  rw [deref_val] at g5
  refine orStop_spec g5 fun v3 _ ⟨e5, n3, s3, _⟩ _ => ?_
  subst e5
  step with sliceOf_spec v3 (by omega) as ⟨u3, hu3⟩
  exact hu3 ▸ (ld x3 _ hx3 u3 (hu3 ▸ s3)).2.2.2.2.2.2
end Refine.GyreHelped
