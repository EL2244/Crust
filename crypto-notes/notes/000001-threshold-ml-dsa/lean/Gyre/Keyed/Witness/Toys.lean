import Gyre.Keyed.Statement.Simulator
import Gyre.Keyed.Proof.Service
/-! # Witnesses for the premises, and controls for the three terms of the service -/
noncomputable section
namespace Gyre.Keyed.Witness
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives}

instance : Countable (Header p) := Function.Injective.countable (f := fun h => (h.points, h.sigma, h.gamma, h.rows))
  fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ e => by simp_all
instance : Countable (Event p) := Function.Injective.countable
  (β := ℕ × Finset (Party p) × (Party p → Option (Header p)) × List Fq × Ext Fq × Bytes) (f := fun
    | .dealt D h => (0, D, h, [], 0, []) | .sums o => (1, ∅, fun _ => none, o, 0, []) | .coin r => (2, ∅, fun _ => none, [], r, [])
    | .echoed => (3, ∅, fun _ => none, [], 0, []) | .shown o => (4, ∅, fun _ => none, o, 0, [])
    | .told => (5, ∅, fun _ => none, [], 0, []) | .message m => (6, ∅, fun _ => none, [], 0, m))
  fun a b e => by cases a <;> cases b <;> simp_all
variable [Countable π.kem.EK] [Countable π.kem.CT]
instance : Countable (Wire p π) := Function.Injective.countable (f := fun w => (w.spare, w.ct, w.c, w.kappa, w.item))
  fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ e => by simp_all
instance : Countable (Head p π) := Function.Injective.countable (f := fun h => (h.wires, h.sigma, h.gamma))
  fun ⟨_, _, _⟩ ⟨_, _, _⟩ e => by simp_all
instance : Countable (Script p π) := Function.Injective.countable (f := fun h => (h.D, h.heads, h.rest))
  fun ⟨_, _, _⟩ ⟨_, _, _⟩ e => by simp_all
instance : Countable (Label p π) := Function.Injective.countable (f := fun h => (h.members, h.script, h.rho, h.t))
  fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ e => by simp_all
instance : Countable (Job p π) := Function.Injective.countable (β := Option (Label p π × ℕ × ℕ))
  (f := fun | .keygen => none | .sign a w B => some (a, w, B)) fun a b e => by cases a <;> cases b <;> simp_all
instance : Countable (Claim p π) := Function.Injective.countable (β := Option (Script p π × Option (List Fq)))
  (f := fun | .vote => none | .vouch V => some (V, none) | .shares V v => some (V, some v))
  fun a b e => by cases a <;> cases b <;> simp_all
instance : Countable (Text p π) := Function.Injective.countable
  (β := ((ℕ × Job p π × π.kem.EK) ⊕ (Batch p π × Head p π)) ⊕ Party p ⊕ (Batch p π × Claim p π)) (f := fun
    | .hello n j e => .inl (.inl (n, j, e)) | .head s h => .inl (.inr (s, h)) | .objection i => .inr (.inl i)
    | .claim s y => .inr (.inr (s, y))) fun a b e => by cases a <;> cases b <;> simp_all
/-- If keys and ciphertexts are countable, the signed texts have a one-to-one encoding. -/
theorem encodes : ∃ enc : Text p π → Bytes, Function.Injective enc := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Text p π)
  exact ⟨fun t => List.replicate (f t) 0, fun a b e => hf (by simpa using congrArg List.length e)⟩

/-- Toy primitives: each signature gets the verdict `v`, a ciphertext is its key, and decapsulation adds `d`. -/
def toy (v : Prop) (d : Key) : Primitives where
  sig := ⟨Unit, Unit, Unit, pure ((), ()), fun _ _ => pure (some ()), fun _ _ _ => pure v⟩
  kem := ⟨Unit, Unit, Key, pure ((), ()), fun _ => (fun k => (k, k)) <$> sample (unif Key), fun _ c => pure (c + d)⟩
  checks _ _ _ := v
  opens _ c := c + d
  wrap _ r := (r, r)
  verify_eq _ _ _ := rfl
  decaps_eq _ _ := rfl
  encaps_eq _ := rfl
instance {v d} : Inhabited (toy v d).sig.Sig := ⟨()⟩
theorem toy_failure (v) : (toy v 0).failure = 0 := by
  simp [Primitives.failure, pr_closed, toy, dist_map, mean_map, ind]
theorem toy_euf (d) (B) : (toy False d).sig.euf Env.closed B = 0 := by
  simp [SigScheme.euf, pr_closed, toy, dist_map, mean_map, ind]
/-- The three sums of `Provides` for one honest party. -/
def terms (π : Primitives) [Inhabited π.sig.Sig] (B : Client 1 π) : ℝ × ℝ × ℝ :=
  (∑ i ∈ ∅ᶜ, π.sig.euf Env.closed (forger ∅ B i), ∑ x ∈ ∅ᶜ ×ˢ ∅ᶜ, π.kem.cca Env.closed (distinguisher ∅ B x.1 x.2),
    #((∅ : Finset (Fin 1))ᶜ ×ˢ (∅ : Finset (Fin 1))ᶜ) * π.failure)
theorem cca_zero {π : Primitives} (B : Client 1 π) (h : ∀ z, val ∅ True True B z = 0) :
    ∑ x ∈ ∅ᶜ ×ˢ ∅ᶜ, π.kem.cca Env.closed (distinguisher ∅ B x.1 x.2) = 0 :=
  sum_eq_zero fun x _ => by rw [cca_eq _ B (by simp)]; simp [mixed, h]
theorem key_self {π : Primitives} (z : Seeds 1 π) : uniformKey ∅ True z 0 (z.link 0 0).1 = some (z.uniform 0 0) := by
  simp [uniformKey, List.finRange_succ]
theorem key_none {π : Primitives} (z : Seeds 1 π) (c) : uniformKey ∅ False z 0 c = none := by simp [uniformKey]
theorem toy_link {v d} {z : Seeds 1 (toy v d)} (hz : z ∈ (dist (seeds (toy v d))).support) : (z.link 0 0).1 = (z.link 0 0).2 := by
  simp only [seeds, dist_bind, dist_each, PMF.mem_support_bind_iff, dist_pure, PMF.mem_support_pure_iff] at hz
  obtain ⟨_, -, _, -, link, h, _, -, rfl⟩ := hz
  have := Ladder.each_support (Ladder.each_support h 0) 0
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
def ends (π : Primitives) : Client 1 π := fun _ => do
  let some e ← call (Service.link 0 0) | pure False
  pure ((← call (Service.decaps 0 e.1)) ≠ e.2)
/-- Control: with a KEM that always fails, the bound fails without the term of failures. -/
theorem needs_failure : ∃ B : Client 1 (toy False 1), ¬ chance ∅ False B ≤ chance ∅ True B + (terms _ B).1 + (terms _ B).2.1 := by
  have v (z) : val ∅ True True (ends (toy False 1)) z = 0 := by
    simp [val, ends, lawWith_call_seq, lawWith_map, lawWith_call, hostOf, service, serveWith, key_self, ind, PMF.pure_map]
  have v' : mean (dist (seeds (toy False 1))) (val ∅ False False (ends _)) = 1 := mean_one _ fun z hz => by
    have : (toy False 1).opens (z.kem 0).2 (z.link 0 0).1 ≠ (z.link 0 0).2 := by
      rw [← toy_link hz]; exact fun e => absurd (congrFun (add_eq_left.1 e) 0) (by decide)
    simp [val, ends, lawWith_call_seq, lawWith_map, lawWith_call, hostOf, service, serveWith, key_none, ind, PMF.pure_map, this]
  refine ⟨ends _, ?_⟩
  simp only [terms, cca_zero _ v]
  simp [toy_euf, chance_eq, funext v, v']
/-- The client that reads a key from its ciphertext. -/
def reads : Client 1 (toy False 0) := fun _ => (fun r => r.elim False fun e => @Eq Key e.2 e.1) <$> call (Service.link 0 0)
theorem one_key (c : Key) : mean (unif Key) (fun u => ind (u = c)) ≤ 2⁻¹ := by
  rw [mean_ind_eq, unif_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin, ENNReal.inv_le_inv]; norm_num
/-- Control: with a KEM whose ciphertext shows the key, the bound fails without the term of IND-CCA security. -/
theorem needs_cca : ∃ B : Client 1 (toy False 0), ¬ chance ∅ False B ≤ chance ∅ True B + (terms _ B).1 + (terms _ B).2.2 := by
  have v' : mean (dist (seeds (toy False 0))) (val ∅ False False reads) = 1 := mean_one _ fun z hz => by
    simp [val, reads, lawWith_map, lawWith_call, hostOf, service, serveWith, key_none, ind, PMF.pure_map, (toy_link hz).symm]; rfl
  have v : mean (dist (seeds (toy False 0))) (val ∅ True True reads) ≤ 2⁻¹ := by
    have e (z) : val ∅ True True reads z = ind (@Eq Key (z.uniform 0 0) (z.link 0 0).1) := by
      simp [val, reads, lawWith_map, lawWith_call, hostOf, service, serveWith, key_self, PMF.pure_map]
    rw [funext e, seeds_key 0 0, mean_comm]
    exact mean_le _ fun z _ => by simpa only [if_true] using one_key (z.link 0 0).1
  refine ⟨reads, ?_⟩
  simp only [terms, toy_euf, toy_failure, chance_eq, v', sum_const_zero, mul_zero, add_zero, ENNReal.toReal_one, not_le]
  exact (ENNReal.toReal_mono (by simp) v).trans_lt (by norm_num)
end Gyre.Keyed.Witness
