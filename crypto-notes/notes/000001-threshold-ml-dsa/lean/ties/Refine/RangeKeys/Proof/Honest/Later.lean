import Refine.RangeKeys.Proof.Honest.Answers
/-! # What the calls of a signer keep -/
noncomputable section
namespace Refine.RangeKeys.Honest
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Code Classical

/-- The signer y has the fixed parts of x, and each nonce that is fresh in y is that of x. -/
def Retains (x y : Signer) : Prop := y.session = x.session ∧ y.plan = x.plan ∧ y.tr = x.tr ∧ y.share = x.share ∧
  y.layout = x.layout ∧ y.nonces.length = x.nonces.length ∧ ∀ u : ℕ, y.nonces[u]!.stage = .Fresh → y.nonces[u]! = x.nonces[u]!
theorem Retains.refl (x : Signer) : Retains x x := ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
theorem Retains.trans {x y z : Signer} (a : Retains x y) (b : Retains y z) : Retains x z :=
  let ⟨a1, a2, a3, a4, a5, a6, a7⟩ := a; let ⟨b1, b2, b3, b4, b5, b6, b7⟩ := b
  ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, fun u h => (b7 u h).trans (a7 u (b7 u h ▸ h))⟩
theorem retains_put (x : Signer) (v : ℕ) {e : Nonce} (he : e.stage ≠ .Fresh) : Retains x (x.put v e) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, List.length_set, fun u h => ?_⟩
  by_cases hv : v < x.nonces.length
  · rw [put_get x hv] at h ⊢
    split at h
    · exact absurd h he
    · rw [if_neg ‹_›]
  · rw [Signer.put, List.set_eq_of_length_le (not_lt.1 hv)]
variable {O : Oracles} {g : Group} (x : Signer)
theorem retains_echo (req u ctx M) : Retains x (echo O g req u ctx M x).2 := by
  unfold echo; dsimp only; split
  · exact .refl x
  · split_ifs
    exacts [retains_put x _ nofun, .refl x, .refl x]
theorem retains_hold (v tags) : Retains x (hold O g v tags x).2 := by
  unfold hold; split <;> try exact .refl x
  split
  exacts [.refl x, retains_put x _ nofun]
theorem retains_charge (v ops) : Retains x (charge O g v ops x).2 := by
  unfold charge; dsimp only; split_ifs <;> first | exact .refl x | exact retains_put x _ nofun
theorem retains_open (req) : Retains x («open» O g req x).2 := by
  rw [open_eq]; split <;> try exact .refl x
  have := retains_hold (O := O) (g := g) x ‹_› (req.drop 4)
  split <;> (rename_i e; rw [e] at this; exact this)
theorem retains_answer (req) : Retains x (answer O g req x).2 := by
  rw [answer_eq]; split <;> try exact .refl x
  dsimp only
  split
  · exact .refl x
  rename_i v _ _ _
  have h1 := retains_hold (O := O) (g := g) x v (req.drop (5 + 51 * (g.f + 1)))
  split <;> (rename_i y e; rw [e] at h1)
  · exact h1
  have h2 : Retains y (if y.nonces[v]!.stage = .Held then charge O g v (cut req 5 (5 + 51 * (g.f + 1) - 5)) y else (.ok (), y)).2 := by
    split
    exacts [retains_charge .., .refl y]
  split <;> (rename_i e; rw [e] at h2; exact h1.trans h2)
theorem retains_forget (v) : Retains x (x.forget v) := by
  unfold Signer.forget; split
  · next c => exact retains_put x _ (by rw [c.2]; nofun)
  · exact .refl x

variable {X : Ext} {grp : shape.Group} {u : Inputs} {l : ℕ}
theorem post_at {α : Type} {r : Result α} {p : α → Prop} {v : α} (h : r ⦃ x => p x ⦄) (e : r = ok v) : p v := by
  obtain ⟨w, e', hw⟩ := spec_imp_exists h
  obtain rfl : v = w := by simpa using e.symm.trans e'
  exact hw
theorem serves_retains (U : Under X O grp g) {x y : signer.Signer} (gx : SignerGood g x) (m : bytes x.session.group.val = g.mark)
    (s : @Serves X grp x y) : Retains (signerOf x) (signerOf y) ∧ SignerGood g y := by
  obtain ⟨q, ctx, M, v, r, hM, s⟩ := s
  have N := signing O g grp U x fun _ => gx
  have fin : Retains (signerOf x) (signerOf y) → Own g y.session.group (SignerGood g y) →
      Retains (signerOf x) (signerOf y) ∧ SignerGood g y := fun a b => ⟨a, b ((congrArg Session.group a.1).trans m)⟩
  rcases s with s | s | s | s
  · obtain ⟨-, a, b⟩ := post_at (N.1 q ctx M v hM) s; exact fin (a ▸ retains_echo ..) b
  · obtain ⟨-, a, b⟩ := post_at (N.2.1 q) s; exact fin (a ▸ retains_open ..) b
  · obtain ⟨-, a, b⟩ := post_at (N.2.2.1 q) s; exact fin (a ▸ retains_answer ..) b
  · obtain ⟨a, b⟩ := post_at (N.2.2.2.1 v) s; exact fin (a ▸ retains_forget ..) b

theorem ready_near {x y : signer.Signer} (U : Under X O grp g) (h : (runOf O g u).Fair) (L : (runOf O g u).Lays) (gx : SignerGood g x)
    (ex : signerOf x = (runOf O g u).signer l) (r : @Ready g X grp u x y) :
    (runOf O g u).Near l (signerOf y) ∧ SignerGood g y := by
  obtain ⟨calls, fresh, room⟩ := r
  have m : bytes x.session.group.val = g.mark := congrArg (·.session.group) ex
  have k : Retains (signerOf x) (signerOf y) ∧ SignerGood g y := by
    clear fresh room
    induction calls with
    | refl => exact ⟨.refl _, gx⟩
    | tail _ s ih =>
      obtain ⟨a, b⟩ := serves_retains U ih.2 ((congrArg Session.group ih.1.1).trans m) s
      exact ⟨ih.1.trans a, b⟩
  obtain ⟨⟨k1, k2, k3, k4, k5, k6, k7⟩, good⟩ := k
  rw [ex] at k1 k2 k3 k4 k5 k6 k7
  exact ⟨⟨k1, k2, k3, k4, k5, k6 ▸ (nonce_at h L l).1, k7 _ fresh, room⟩, good⟩
theorem ready_fresh {x : signer.Signer} (_U : Under X O grp g) (h : (runOf O g u).Fair) (L : (runOf O g u).Lays) (_gx : SignerGood g x)
    (ex : signerOf x = (runOf O g u).signer l) (room : (u.v.val + 1) * 2402 ≤ g.row.budget.val) : @Ready g X grp u x x := by
  refine ⟨.refl, ?_, fun j => ?_⟩
  · rw [ex]; exact congrArg Nonce.stage (nonce_at h L l).2
  · have := unknown_le (signerOf x) u.v.val
    rw [show (signerOf x).ledger j = 0 from congrArg (·.ledger j) ex]; omega

end Refine.RangeKeys.Honest
