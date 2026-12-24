import Refine.NilasRoot.Proof.Game.Rows
/-! # The reduction to the composition keeps a quantum adversary quantum -/
noncomputable section
namespace Refine.NilasRoot.Code
open Common Refine.Nilas.Code
open _root_.NilasRoot (Root sharedH)
variable {Y : Setting} {Z₀ : _root_.NilasRoot.Oracles} {root : Root (sharedH.sum Z₀)} {n : ℕ} {C : Calls Y}
  (F : Face Y root) (W : Tester C.toOutside)

theorem relay_pointwise (i : Input root) : Law.Pointwise Move.isOracle Sum.isLeft 1 (relay (n := n) F W i) := fun x t hx => by
  rcases x with z | x | _ | _ <;> try cases hx
  · exact ⟨send F (.inl (.inr (.inl z))), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
  · cases x <;> cases hx
    next z => cases z <;> refine ⟨_, ?_, rfl⟩ <;> exact ⟨rfl, Nat.one_pos, fun _ => trivial⟩

theorem caps_relayed {qI : ℕ} (hV : ∀ a k m σ, (W.V a k m σ).Calls (fun _ => true) qI) {S : Quantum.Regs} {α β : Type}
    (fin : α → β) {t : Quantum.Tree S (Move Y root) Move.Reply α} {q d h N : ℕ}
    (ht : t.Caps Move.isOracle (Law.Plain Move.isOracle · 1) q d h) (hn : t.Caps (fun x => !x.isOracle) (fun _ => True) q d N)
    (i : Input root) (s : Notes) :
    (t.serve (relay (n := n) F W i) (fun a _ => pure (fin a)) s).Caps Sum.isLeft (Law.Plain Sum.isLeft · 1) q d
      (h + (1 + 128 * qI) * N) := by
  induction t generalizing s q d h N with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (ht b hb) (hn b hb) s
  | ask x k ih =>
    have c := relay_oracle (n := n) F W hV i x s
    have h1 : (Move.isOracle x).toNat ≤ h := ht.1
    have h2 : (!Move.isOracle x).toNat ≤ N := hn.1
    have k1 := fun r => ht.2 r
    have k2 := fun r => hn.2 r
    cases ho : Move.isOracle x
    · simp only [ho, Bool.not_false, Bool.toNat_true, Bool.toNat_false, Bool.false_eq_true, if_false, Nat.sub_zero] at c h1 h2 k1 k2
      have tN : 1 + 128 * qI ≤ (1 + 128 * qI) * N := Nat.le_mul_of_pos_right _ h2
      have e : (1 + 128 * qI) * (N - 1) = (1 + 128 * qI) * N - (1 + 128 * qI) := Nat.mul_sub_one _ _
      refine Quantum.caps_after.2 (Law.spends_of_calls c.law (by omega) fun r m l =>
        (ih r.1 (k1 r.1) (k2 r.1) r.2).mono (fun _ e => e) le_rfl le_rfl ?_)
      omega
    · simp only [ho, Bool.not_true, Bool.toNat_true, Bool.toNat_false, if_true, Nat.sub_zero] at c h1 h2 k1 k2
      refine Quantum.caps_after.2 (Law.spends_of_calls c.law (by omega) fun r m l =>
        (ih r.1 (k1 r.1) (k2 r.1) r.2).mono (fun _ e => e) le_rfl le_rfl ?_)
      omega
  | act m op k ih => exact ⟨ht.1, fun o => ih o (ht.2 o) (hn.2 o) s⟩
  | layer l f k ih =>
    exact ⟨fun x => Quantum.plain_served (relay_pointwise F W i) (ht.1 x) s, ht.2.1, ht.2.2.1, ih ht.2.2.2 hn.2.2.2 s⟩

theorem staysQuantum : StaysQuantum := by
  intro Y Z₀ root F C W n qI hV
  refine ⟨fun O i x s h => match x, h with
    | .own z, _ => ⟨look (.inr z), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
    | .leaf (.point z), _ => ⟨look (.inl z), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩, relay_pointwise F W, fun mat A q d h N c hn => ⟨⟨c.1, fun i => caps_relayed F W hV _ (c.2 i) (hn i) i _⟩, fun i =>
    Quantum.shadow_serve (fun o _ => pure (Output.read (n := n) F W (mat i.2.1) i.2.1 o)) (c.2 i)
      (fun _ u => Quantum.stays_plain (relay_pointwise F W i) u) _ _⟩⟩
end Refine.NilasRoot.Code
