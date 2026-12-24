import Graupel.Adaptive.Whole.Proof.HopWait
import Graupel.Resets.Proof.HopTools
/-! # Graupel under copies: the code with waiting values over two pairs of routines on pads and coins -/
noncomputable section
namespace Graupel.Resets.Wide
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law)
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Graupel.Falls Judge
variable {Q Q' π π' τ τ' : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator}

/-- The two states agree on all but the routines' own parts. -/
def Waiting.Same (s : Waiting π τ) (s' : Waiting π' τ') : Prop :=
  s.seals = s'.seals ∧ s.body = s'.body ∧ s.stream = s'.stream ∧ s.gate = s'.gate ∧ s.kept = s'.kept
variable {j : Judge (Two R Table'.Ans) (Two R' Table'.Ans)} {P : Setting E} (κ : Dealt) {Low : ℕ → π × τ → π' × τ' → j.W → Prop} {o : ℕ}
  (less : ∀ k k' a a' w, k ≤ k' → Low k' a a' w → Low k a a' w)
  (cells : ∀ a a' (z : Table'), z.shared → j.Still (Low · a a') 0 (table z) (table z))
  {pad : (x : Pad.Call (pads P)) → π → Prog (Q ⊕ Table') (Two R Table'.Ans) (x.Reply × π)}
  {pad' : (x : Pad.Call (pads P)) → π' → Prog (Q' ⊕ Table') (Two R' Table'.Ans) (x.Reply × π')}
  (hp : ∀ x k p c p' c' w, Low k (p, c) (p', c') w → j.J w (pad x p) (pad' x p') fun a b w' => a.1 = b.1 ∧ Low k (a.2, c) (b.2, c') w')
  {toss : Toss.Call coins → τ → Prog (Q ⊕ Table') (Two R Table'.Ans) (Digest × τ)}
  {toss' : Toss.Call coins → τ' → Prog (Q' ⊕ Table') (Two R' Table'.Ans) (Digest × τ')}
  (ht : ∀ x k p c p' c' w, Low (k + if x.isAsk then o else 0) (p, c) (p', c') w →
    j.J w (toss x c) (toss' x c') fun a b w' => a.1 = b.1 ∧ Low k (p, a.2) (p', b.2) w')
include less cells hp ht in
theorem waiting_follows : Follows j (waiting P κ pad toss) (waiting P κ pad' toss')
    (fun k _ s s' w => s.Same s' ∧ Low k (s.pads, s.coins) (s'.pads, s'.coins) w) ⟨0, o, o, 0, 0, 0, 0, 0⟩ := by
  have ls (a a') : ∀ k k' w, k ≤ k' → Low k' a a' w → Low k a a' w := fun _ _ _ => less _ _ _ _ _
  have top (a a' z) := cells a a' (.top z) rfl
  have place (a a') := still_read fun z => cells a a' (.place z) rfl
  have own (a a' z) := cells a a' (.own z) rfl
  have gate (a a' x s) := still_late (ls a a') (fun z => cells a a' (.gate z) rfl) x s
  have cell (a a') (z : Commit.Cell (seals caps engine)) := Still.via (ls a a') (own a a') (Commit.factored _ z)
  have still {α : Type} {s : Waiting π τ} {s' : Waiting π' τ'} {p p'} (n : ℕ) (u : s.Same s' → j.Still (α := α) (Low · (s.pads, s.coins) (s'.pads, s'.coins)) 0 p p') :
      j.Still (fun k w => s.Same s' ∧ Low k (s.pads, s.coins) (s'.pads, s'.coins) w) n p p' := fun k w r =>
    j.mono (u r.1 k w (less _ _ _ _ _ (Nat.le_add_right ..) r.2)) fun _ _ _ e => ⟨e.1, r.1, e.2⟩
  refine {
    less := fun _ _ _ _ _ _ l r => ⟨r.1, less _ _ _ _ _ l r.2⟩, low := Nat.zero_le _, low' := le_rfl, low'' := Nat.zero_le _
    up := fun _ _ _ _ => still _ fun _ => top _ _ _
    commit := fun _ s s' _ _ => still _ fun e => by
      show j.Still _ 0 (s.seals.read _ _ _) (s'.seals.read _ _ _); rw [← e.1]; exact Still.read (ls _ _) _ (cell _ _) _ _
    gate := fun _ s s' _ _ _ _ => still _ fun e => by
      show j.Still _ 0 (_ <$> Shifted.lateHost _ _ s.gate) (_ <$> Shifted.lateHost _ _ s'.gate); rw [← e.2.2.2.1]; exact (gate _ _ _ _).map _
    grow := fun _ _ _ _ _ _ r => r, frees := rfl
    coin := fun m tid L pieces => ?_, lot := fun _ _ _ _ => ?_, fix := fun _ _ _ => ?_
    bare := fun _ _ _ _ => ?_, «unseal» := fun _ h u => ?_, test := fun _ _ _ _ => ?_, settle := fun m W a => ?_
    free := fun _ _ _ _ _ => ?_, emit := fun _ _ _ _ => ?_, tell := fun _ _ => ?_, close := fun _ _ _ _ => ?_ }
  all_goals rintro k ⟨s1, s2, s3, s4, s5, p, c⟩ ⟨_, _, _, _, _, p', c'⟩ w ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, r⟩
  all_goals have same {a b c d e} {p c' p' c''} : Waiting.Same (⟨a, b, c, d, e, p, c'⟩ : Waiting π τ) (⟨a, b, c, d, e, p', c''⟩ : Waiting π' τ') :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  · refine j.bind (still_due (ls _ _) P (fun z => own (p, c) (p', c') (.inr z)) s1 m s5 tid L pieces (k + o) w r) ?_
    rintro (_ | d | y) _ w ⟨rfl, r⟩
    · exact j.map (ht (.ask _ false) _ _ _ _ _ w r) fun _ _ _ e => ⟨e.1, same, e.2⟩
    · exact j.ret ⟨rfl, same, less _ _ _ _ _ (Nat.le_add_right ..) r⟩
    · exact j.map (ht (.ask _ true) _ _ _ _ _ w r) fun _ _ _ e => ⟨e.1, e.1 ▸ same, e.2⟩
  · exact j.map (Still.lot (ls _ _) s1 _ _ _ _ k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ same, e.2⟩
  · exact j.map (Still.lot (ls _ _) s1 _ _ _ _ k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ same, e.2⟩
  · refine j.bind (ht .draw k _ _ _ _ w r) ?_
    rintro ⟨u, c⟩ ⟨_, c'⟩ w ⟨rfl, r⟩
    exact j.draw _ fun x _ => j.map (Still.opens (ls _ _) s1 _ _ k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ same, e.2⟩
  · exact j.map (Still.opens (ls _ _) s1 _ _ k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ same, e.2⟩
  · exact j.map (Still.test (ls _ _) s1 (cell _ _) _ _ _ _ k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ same, e.2⟩
  · refine j.bind (hp _ k _ _ _ _ w r) ?_
    rintro ⟨x, p⟩ ⟨_, p'⟩ w ⟨rfl, r⟩
    refine j.bind (Still.each0 (ls _ _) (fun _ => .ite (.elim (.pure (ls _ _) _) fun _ =>
      (Still.nonce (ls _ _) P.toSetting (place _ _) _ _).map _) (.pure (ls _ _) _)) k w r) ?_
    rintro y _ w ⟨rfl, r⟩
    exact j.ret ⟨same, r⟩
  · exact j.map (gate _ _ _ _ k w r) fun _ _ _ e => ⟨e.1 ▸ same, e.2⟩
  · exact j.map (gate _ _ _ _ k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ same, e.2⟩
  · refine j.bind (Still.value P.toSetting (place _ _) _ _ k w r) ?_
    rintro y _ w ⟨rfl, r⟩
    exact j.map (hp _ k _ _ _ _ w r) fun _ _ _ e => ⟨e.1 ▸ rfl, same, e.2⟩
  · refine j.bind (Still.response (ls _ _) P.toSetting (place _ _) (top _ _) _ _ _ _ k w r) ?_
    rintro y _ w ⟨rfl, r⟩
    refine j.bind (hp _ k _ _ _ _ w r) ?_
    rintro ⟨x, p⟩ ⟨_, p'⟩ w ⟨rfl, r⟩
    refine j.bind (Still.lock (ls _ _) P.toSetting (place _ _) (top _ _) _ _ _ _ k w r) ?_
    rintro y _ w ⟨rfl, r⟩
    exact j.bind (hp _ k _ _ _ _ w r) fun _ _ _ e => j.ret ⟨by rw [e.1], same, e.2⟩
end Graupel.Resets.Wide
