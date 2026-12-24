import Rime.Estimates.Repair.Proof.MoveKemGiveStep
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
open Rime.Estimates.Repair.Still.Keygen (Cell Below Low)
variable {G : Setting} {T : Signer G} {α β : Type}
def sentOf (s₁ : Over G) (n : ℕ) (gid : Dig) (i q : Party G) (m k : ℕ) (ct : G.W.kem.CT) : Sent G :=
  (s₁.sent.find? (·.m = m)).getD ⟨m, k, gid, i, q, ct, n⟩
def sentAfter (s₁ : Over G) (n : ℕ) (gid : Dig) (i q : Party G) (m k : ℕ) (ct : G.W.kem.CT) : Over G :=
  if Honest q ∧ (s₁.sent.find? (·.m = m)).isNone then { s₁ with sent := s₁.sent ++ [sentOf s₁ n gid i q m k ct] } else s₁
def restF (s₁ : Over G) (n : ℕ) (gid : Dig) (i q : Party G) (m k : ℕ) (c : G.W.kem.CT × Key) : Mid T (Option (Parcel G) × Over G) :=
  do let x := (← below (.spare n none q)).getD []
     let y := hide x (← streamOf 2 (sentOf s₁ n gid i q m k c.1) i)
     pure (if y = x then none else some (c.1, y), sentAfter s₁ n gid i q m k c.1)
theorem give_two_honest (s₁ : Over G) (n : ℕ) (h : Home G) (gid : Dig) (i q : Party G) (ek : G.W.kem.EK) (m k : ℕ)
    (hq : Honest q) : give (T := T) 2 s₁ n h gid i q ek m k = if G.W.kem.valid ek then
      side (.mend h gid (.coin (number i) (number q) ek)) >>= fun v => restF s₁ n gid i q m k (G.W.kem.enc ek v) else pure (none, s₁) := by
  unfold give restF sentOf sentAfter
  simp only [Nat.not_ofNat_le_one, Nat.reduceLeDiff, false_and, if_false, le_refl, true_and, if_pos hq]
  rfl
theorem give_two_corrupt (s₁ : Over G) (n : ℕ) (h : Home G) (gid : Dig) (i q : Party G) (ek : G.W.kem.EK) (m k : ℕ)
    (hq : ¬ Honest q) : give (T := T) 2 s₁ n h gid i q ek m k = give 1 s₁ n h gid i q ek m k := by
  unfold give
  simp only [Nat.not_ofNat_le_one, Nat.reduceLeDiff, false_and, if_false, hq, and_false]
theorem streamOf_two (o : Sent G) (j : Party G) :
    streamOf (T := T) 2 o j = side (.key o.m) >>= fun key => plain key o.gid j o.q o.ct := by
  unfold streamOf; simp only [Nat.reduceLeDiff, false_and, if_false]; rfl
theorem spare_serve (n : ℕ) (o : Option ℕ) (q : Party G) (f : Option (List Key) → Mid T α) (t : Still.State T) :
    (below (.spare n o q) >>= f).serve down t = (f (t.spared True n o q)).serve down t := rfl
theorem restF_serve (s₁ : Over G) (n : ℕ) (gid : Dig) (i q : Party G) (m k : ℕ) (c : G.W.kem.CT × Key) (t : Still.State T)
    (hg : (sentOf s₁ n gid i q m k c.1).gid = gid) (hq : (sentOf s₁ n gid i q m k c.1).q = q)
    (hc : (sentOf s₁ n gid i q m k c.1).ct = c.1) :
    (restF s₁ n gid i q m k c).serve down t = (call (Sum.inl (Spot.key (sentOf s₁ n gid i q m k c.1).m)) : Prog (Z3 T) (V3 T) Key) >>=
      fun w => (restL s₁ n gid i q m k (c.1, w)).serve down t := by
  unfold restF
  rw [spare_serve, streamOf_two, hg, hq, hc]
  rfl
end Rime.Estimates.Repair.Moves.Kem
