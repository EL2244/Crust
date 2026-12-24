import Gyre.Records.Proof.Service
/-! # Controls for the three terms of the service -/
noncomputable section
namespace Gyre.Records.Witness.Terms
open Gyre.Keyed (Key Nil closed)
open Common Classical Finset
open scoped BigOperators ENNReal

/-- Toy primitives with one slot and one seat: each signature gets the verdict `v`, a ciphertext is its key, and decapsulation adds `d`. -/
def toy (v : Prop) (d : Key) : Primitives where
  sig := ⟨Unit, Unit, Unit, pure ((), ()), fun _ _ => pure (some ()), fun _ _ _ => pure v⟩
  kem := ⟨Unit, Unit, Key, pure ((), ()), fun _ => (fun k => (k, k)) <$> sample (unif Key), fun _ c => pure (c + d)⟩
  checks _ _ _ := v
  opens _ c := c + d
  wrap _ k := (k, k)
  verify_eq _ _ _ := rfl
  decaps_eq _ _ := rfl
  encaps_eq _ := rfl
  slots := 1
  seats := 1
instance {v d} : Inhabited (toy v d).sig.Sig := ⟨()⟩
/-- The first sender and the slot. -/
def t₀ {v d} : Tag (toy v d).seats := ⟨0, Nat.zero_lt_two⟩
def b₀ {v d} : Slot (toy v d) := ⟨0, Nat.zero_lt_one⟩
theorem toy_failure (v) : (toy v 0).failure = 0 := by
  simp [Keyed.Primitives.failure, pr_closed, toy, dist_map, dist_bind, mean_bind, mean_map, ind]
theorem toy_euf (d) (B) : (toy False d).sig.euf Env.closed B = 0 := by
  simp [SigScheme.euf, pr_closed, toy, dist_map, dist_bind, mean_bind, mean_map, ind]
/-- The three sums of `Provides` for one honest party. -/
def terms (π : Primitives) [Inhabited π.sig.Sig] (B : Client 1 π) : ℝ × ℝ × ℝ :=
  (∑ i ∈ ∅ᶜ, π.sig.euf Env.closed (forger ∅ B i), ∑ x : Tag π.seats × Slot π, π.kem.cca Env.closed (distinguisher ∅ B x.1 x.2),
    2 * π.seats * π.slots * π.failure)
theorem cca_zero {π : Primitives} (B : Client 1 π) (h : ∀ z, val ∅ True True B z = 0) :
    ∑ x : Tag π.seats × Slot π, π.kem.cca Env.closed (distinguisher ∅ B x.1 x.2) = 0 :=
  sum_eq_zero fun x _ => by rw [cca_eq]; simp [mixed, h]
theorem key_self {v d} (z : Seeds 1 (toy v d)) : uniformKey True z b₀ (z.link t₀ b₀).1 = some (z.uniform t₀ b₀) := by
  have e : List.finRange ((toy v d).seats * 2) = [t₀, ⟨1, Nat.one_lt_two⟩] := rfl
  simp [uniformKey, e]
theorem key_none {π : Primitives} (z : Seeds 1 π) (b c) : uniformKey False z b c = none := by simp [uniformKey]
theorem toy_link {v d} {z : Seeds 1 (toy v d)} (hz : z ∈ (dist (seeds (toy v d))).support) : (z.link t₀ b₀).1 = (z.link t₀ b₀).2 := by
  simp only [seeds, dist_bind, dist_each, PMF.mem_support_bind_iff, dist_pure, PMF.mem_support_pure_iff] at hz
  obtain ⟨_, -, _, -, link, h, _, -, rfl⟩ := hz
  have := Ladder.each_support (Ladder.each_support h t₀) b₀
  obtain ⟨k, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 (dist_map (fun k : Key => (k, k)) (sample (unif Key)) ▸ this)
  exact (congrArg Prod.fst e).symm.trans (congrArg Prod.snd e)
theorem mean_one {α : Type} (l : PMF α) {g : α → ℝ≥0∞} (h : ∀ a ∈ l.support, g a = 1) : mean l g = 1 :=
  (mean_congr _ h).trans (mean_const _ _)

/-- Control: with signatures that always pass, the bound fails without the term of unforgeability. -/
theorem needs_euf : ∃ B : Client 1 (toy True 0), ¬ chance ∅ False B ≤ chance ∅ True B + (terms _ B).2.1 + (terms _ B).2.2 := by
  refine ⟨fun _ => call (Service.verify 0 [] ()), ?_⟩
  have v (a b : Prop) (z : Seeds 1 _) : val (π := toy True 0) ∅ a b (fun _ => call (Service.verify 0 [] ())) z = ind (¬ a) := by
    simp [val, lawWith_call, hostOf, service, serveWith, toy, Book.empty]
  simp only [terms, cca_zero _ fun z => (v _ _ z).trans (ind_neg (by simp))]
  simp [toy_failure, chance_eq, funext (v _ _), ind]
/-- The client that compares the two ends of a link. -/
def ends : Client 1 (toy False 1) := fun _ => do
  let some e ← call (Service.link t₀ b₀) | pure False
  pure ((← call (Service.decaps b₀ e.1)) ≠ e.2)
/-- Control: with a KEM that always fails, the bound fails without the term of failures. -/
theorem needs_failure : ∃ B : Client 1 (toy False 1), ¬ chance ∅ False B ≤ chance ∅ True B + (terms _ B).1 + (terms _ B).2.1 := by
  have v (z) : val ∅ True True ends z = 0 := by
    simp [val, ends, lawWith_call_seq, lawWith_map, lawWith_call, hostOf, service, serveWith, key_self, ind, PMF.pure_map]
  have v' : mean (dist (seeds (toy False 1))) (val ∅ False False ends) = 1 := mean_one _ fun z hz => by
    have : (toy False 1).opens (z.kem b₀).2 (z.link t₀ b₀).1 ≠ (z.link t₀ b₀).2 := by
      rw [← toy_link hz]; exact fun e => absurd (congrFun (add_eq_left.1 e) 0) (by decide)
    simp [val, ends, lawWith_call_seq, lawWith_map, lawWith_call, hostOf, service, serveWith, key_none, ind, PMF.pure_map, this]
  refine ⟨ends, ?_⟩
  simp only [terms, cca_zero _ v]
  simp [toy_euf, chance_eq, funext v, v']
/-- The client that reads a key from its ciphertext. -/
def reads : Client 1 (toy False 0) := fun _ => (fun r => r.elim False fun e => @Eq Key e.2 e.1) <$> call (Service.link t₀ b₀)
theorem one_key (c : Key) : mean (unif Key) (fun u => ind (u = c)) ≤ 2⁻¹ := by
  rw [mean_ind_eq, unif_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin, ENNReal.inv_le_inv]; norm_num
/-- Control: with a KEM whose ciphertext shows the key, the bound fails without the term of IND-CCA security. -/
theorem needs_cca : ∃ B : Client 1 (toy False 0), ¬ chance ∅ False B ≤ chance ∅ True B + (terms _ B).1 + (terms _ B).2.2 := by
  have v' : mean (dist (seeds (toy False 0))) (val ∅ False False reads) = 1 := mean_one _ fun z hz => by
    simp [val, reads, lawWith_map, lawWith_call, hostOf, service, serveWith, key_none, ind, PMF.pure_map, (toy_link hz).symm]; rfl
  have v : mean (dist (seeds (toy False 0))) (val ∅ True True reads) ≤ 2⁻¹ := by
    have e (z) : val ∅ True True reads z = ind (@Eq Key (z.uniform t₀ b₀) (z.link t₀ b₀).1) := by
      simp [val, reads, lawWith_map, lawWith_call, hostOf, service, serveWith, key_self, PMF.pure_map]
    rw [funext e, seeds_key t₀ b₀, mean_comm]
    exact mean_le _ fun z _ => by simpa only [if_true] using one_key (z.link t₀ b₀).1
  refine ⟨reads, ?_⟩
  simp only [terms, toy_euf, toy_failure, chance_eq, v', sum_const_zero, mul_zero, add_zero, ENNReal.toReal_one, not_le]
  exact (ENNReal.toReal_mono (by simp) v).trans_lt (by norm_num)
end Gyre.Records.Witness.Terms
