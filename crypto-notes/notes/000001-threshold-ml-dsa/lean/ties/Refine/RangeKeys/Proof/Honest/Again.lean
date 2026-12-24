import Refine.RangeKeys.Proof.Honest.Answers
/-! # The three rounds of signing from a later state -/
noncomputable section
namespace Refine.RangeKeys.Honest
open Common Rust Spec Bridge Code Classical
variable {R : Run}

theorem staged_at {l : ℕ} {x : Signer} (n : R.Near l x) (st) :
    R.v < (R.staged st l x).nonces.length ∧ (R.staged st l x).nonces[R.v]! = (R.signing st l).nonces[R.v]! :=
  ⟨by rw [Run.staged, Signer.put, List.length_set]; exact n.2.2.2.2.2.1, by rw [Run.staged, put_get x n.2.2.2.2.2.1, if_pos rfl]⟩

theorem again (h : R.Deals) (G : R.Greets) (_I : R.Invites) (C : R.Checks) (L : R.Lays) (S : R.Gathers) : R.Again := by
  have hf := h.toFair
  have op := opened_at C L S
  refine ⟨fun l _ x n => ?_, fun l hl x n => ?_, fun l _ x n => ?_, fun l x n => by rw [(staged_at n _).2, (signing_at hf L _ l).2]⟩
  · obtain ⟨e1, e2, e3, -, -, a, b, -⟩ := n
    replace b := b.trans (nonce_at hf L l).2
    rw [echo_at (O := R.O) (g := R.g) (req := R.request) (M := R.M) (x := x) (e1 ▸ on_session l) (index_le L.nonces.2.2 _)
      (by rw [Run.request, List.length_append, le_length, padBytes_length]) a
      (by rw [request_drop, ← L.mark]; exact (congrArg Nonce.mark b).symm) hf.ctx (congrArg Nonce.stage b),
      Run.staged, (signing_at hf L _ l).2, e1, e2, e3, b]
    simp only [Run.requestDig, Run.mu, Run.session]
  · obtain ⟨a, b⟩ := staged_at n .Echoed
    replace b := b.trans (signing_at hf L _ l).2
    have s : (R.staged .Echoed l x).session = R.session l := n.1
    have hd : hold R.O R.g R.v (R.tags R.requestDig l) (R.staged .Echoed l x) = (.ok (), R.staged .Held l x) := by
      simp only [hold, Signer.stage, if_pos a, b, s, show (R.session l).links = R.links l from rfl, G.hold _ l hl]
      simp only [Run.staged, Signer.put, List.set_set, (signing_at hf L _ l).2]
    rw [open_eq, s, on_session, index_le L.nonces.2.2]
    simp only [List.drop_left' (le_length 4 R.v), hd, (staged_at n .Held).2, (signing_at hf L .Held l).2]
  · obtain ⟨a, b⟩ := staged_at n .Held
    replace b := b.trans (signing_at hf L _ l).2
    obtain ⟨o1, o2, -⟩ := S.ops _ L.nonce.1
    have s : (R.staged .Held l x).session = R.session l := n.1
    have y : (R.staged .Held l x).layout = R.layout := n.2.2.2.2.1
    have := answer_at (O := R.O) (g := R.g) (x := R.staged .Held l x) (w := R.w) (ds := R.places.flatMap fun e => (R.lot e.1 e.2).cm)
      (s ▸ on_session l) L.nonces.2.2 o1 a (by rw [b]) o2
      (fun j => by rw [Run.staged, unknown_put x n.2.2.2.2.2.1]; exact n.2.2.2.2.2.2.2 j)
      (by rw [b, s, y]; dsimp only; rw [request_drop, padFrom_pad]; exact op) (by rw [b, S.digests _ L.nonce.1])
    rw [this, congrArg Nonce.share b, congrArg Nonce.mu b, Run.response, Run.c,
      show (R.staged .Held l x).share = vec5 (R.share R.keyPlaces l) from n.2.2.2.1]

end Refine.RangeKeys.Honest
