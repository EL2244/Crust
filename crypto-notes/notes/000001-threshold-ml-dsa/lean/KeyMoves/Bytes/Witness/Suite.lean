import KeyMoves.Bytes.Statement.Weight
import KeyMoves.Proof.Shares
import Common.Tools.Mean

/-! # Toy suites, and the premises of the claims in one place

* `toy_spread`, `toy_failure`, `toy_twice`: ciphertexts are spread at `2 ^ -256`, no decapsulation fails, and two keys are equal with chance `2 ^ -256`.
* `realizes_iff`: the claim, with its premises as one structure and the terms that are no advantages as one sum.

The toy schemes are not secure, since a public key is its secret key. They show that the premises can be met, and they say nothing of any advantage. -/
noncomputable section
namespace KeyMoves.Bytes.Witness
open Finset Function Common

/-- A string of 256 bits. -/
abbrev Long := Fin (2 ^ 256)
/-- The low 256 bits of a number, and the number with these bits. -/
def toKey (n : ℕ) : GyreHelped.Links.Key := fun i => cond (n.testBit i) 1 0
def ofBits (k : GyreHelped.Links.Key) (n : ℕ) : ℕ := n.rec 0 fun i r => r.add ((k (Fin.ofNat 256 i)).val.shiftLeft i)
theorem ofBits_eq (k : GyreHelped.Links.Key) : ofBits k 256 = finFunctionFinEquiv (m := 2) (n := 256) k := by
  have (n : ℕ) : ofBits k n = ∑ i ∈ range n, (k (Fin.ofNat 256 i)).val * 2 ^ i := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sum_range_succ, ← ih, ← Nat.shiftLeft_eq]; rfl
  rw [this, ← Fin.sum_univ_eq_sum_range fun i => (k (Fin.ofNat 256 i)).val * 2 ^ i]
  exact (sum_congr rfl fun i _ => by rw [Fin.ofNat_val_eq_self]; rfl).trans (finFunctionFinEquiv_apply (m := 2) (n := 256) k).symm
def keyBits : GyreHelped.Links.Key ↪ ℕ := ⟨(ofBits · 256), fun a b e => (finFunctionFinEquiv (m := 2) (n := 256)).injective (Fin.ext (by simpa only [ofBits_eq] using e))⟩
/-- A number as bytes, and back. -/
def digits (fuel : ℕ) : ℕ → Common.Bytes := fuel.rec (fun _ => []) fun _ r d => cond (d.beq 0) [] (Fin.ofNat 256 d :: r (d.div 256))
def number (m : Common.Bytes) : ℕ := m.foldr (fun b r => (r.mul 256).add b.val) 0
theorem number_digits (fuel d : ℕ) (h : d ≤ fuel) : number (digits fuel d) = d := by
  induction fuel generalizing d with
  | zero => exact (Nat.le_zero.1 h).symm
  | succ n ih =>
    rcases d with _ | d; · rfl
    show number (digits n ((d + 1) / 256)) * 256 + (d + 1) % 256 = d + 1
    rw [ih _ (by omega)]; omega
def message : ℕ ↪ Common.Bytes := ⟨fun d => digits d d, LeftInverse.injective (g := number) fun d => number_digits d d le_rfl⟩
/-- A uniform secret key, which is also the public key. -/
def pairs : PMF (ℕ × Long) := (unif Long).map fun x => (x.val, x)
/-- The signature under a key. It is never 0. -/
def stamp (vk : ℕ) (m : Common.Bytes) : ℕ := (vk.xor (number m)).succ
/-- The ciphertext is the coins, and the secret is their sum with the key. With `bare` the secret is the ciphertext, and with `lax` each signature passes. -/
def toy (bare lax : Bool) : Suite where
  DK := Long
  Coins := Long
  SK := Long
  keygen := pairs
  enc ek x := (x.val, toKey (cond bare x.val (ek.xor x.val)))
  dec dk c := toKey (cond bare c (dk.val.xor c))
  coinsBits := Fin.valEmbedding
  secretBits := keyBits
  linkgen := pairs
  sign sk m := .pure (stamp sk.val m)
  verify vk m σ := lax || σ.beq (stamp vk m)
  message := message

variable (bare lax : Bool)
theorem toy_spread : (toy bare lax).Spread (1 / 2 ^ 256) := fun ek c => by
  classical
  rw [share_eq]
  have : #(univ.filter fun x : Long => x.val = c) ≤ 1 := card_le_one.2 fun a ha b hb => Fin.ext ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
  have e : (Fintype.card (toy bare lax).Coins : ℝ) = 2 ^ 256 := by rw [show Fintype.card (toy bare lax).Coins = 2 ^ 256 from Fintype.card_fin _]; norm_num
  rw [e]; exact div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity)
theorem mem_pairs {y} : y ∈ pairs.support ↔ y.1 = y.2.val := by
  rw [pairs, PMF.mem_support_map_iff]
  exact ⟨fun ⟨_, _, e⟩ => e ▸ rfl, fun e => ⟨y.2, PMF.mem_support_uniformOfFintype _, Prod.ext e.symm rfl⟩⟩
theorem toy_failure : (toy bare lax).capsule.failure = 0 := by
  rw [Channels.Capsule.failure, ← mean_ind_true]
  simp only [mean_bind', mean_pure']
  refine (ENNReal.toReal_eq_zero_iff _).2 (.inl (le_zero_iff.1 (mean_le _ fun k hk => mean_le _ fun c hc => (ind_neg (not_not.2 ?_)).le)))
  obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hc
  exact congrArg (fun e : ℕ => toKey (cond bare x.val (e.xor x.val))) (mem_pairs.1 hk).symm
theorem twice_pairs : twice pairs ≤ 1 / 2 ^ 256 := by
  rw [twice, ← mean_ind_true]
  simp only [mean_bind', mean_pure', pairs, mean_map]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (mean_le _ fun a _ => ?_)
  refine ((mean_ind_mono _ fun b _ e => (Fin.ext e.symm : b ∈ ({a} : Set Long))).trans (mean_unif_set {a} 1 (Set.encard_singleton a).le)).trans_eq ?_
  rw [Fintype.card_fin, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), Nat.cast_pow]; simp
theorem toy_twice : twice (toy bare lax).keygen + twice (toy bare lax).linkgen ≤ 2 / 2 ^ 256 := by
  have := twice_pairs; show twice pairs + twice pairs ≤ _; linarith

variable {T : Sorts} {F : Frame T}
/-- The terms that are no advantages. -/
def rest (F : Frame T) (γ : ℝ) (calls made held : ℕ) : ℝ := 2 * Fintype.card F.Slot * F.suite.capsule.failure +
  F.n ^ 2 * (twice F.suite.keygen + twice F.suite.linkgen) + 4 * (made + Fintype.card F.Slot) * (calls + held + Fintype.card F.Slot) * γ +
  16 * (calls + held : ℝ) ^ 2 / 2 ^ F.bits + 4 * (calls + held) / 2 ^ 256
/-- The advantages against the KEM, and against the signatures. -/
def ccas (code : Public → Prog (Call F) Call.Ans Prop) : ℝ :=
  ∑ x, F.suite.capsule.kem.cca Env.closed (GyreHelped.Links.Kem.opener Frame.Slot.host (client code true fun _ => none) x)
def eufs (code : Public → Prog (Call F) Call.Ans Prop) : ℝ := ∑ p, F.suite.scheme.euf Env.closed (forger code p)
theorem terms_eq (code : Public → Prog (Call F) Call.Ans Prop) (γ calls made held) :
    terms code γ calls made held = ccas code + eufs code + rest F γ calls made held := by unfold terms ccas eufs rest; ring
/-- The premises of `Realizes`. -/
structure Premises (F : Frame T) (C : Public → Picks (On T)) (A : @Network T Prop) (e₁ e₂ e₃ γ : ℝ) (calls made held q₁ q₂ q₃ : ℕ) : Prop where
  prof : Countable T.Prof
  spread : F.suite.Spread γ
  rings : ∀ π, (F.rings π).Ok e₁ e₂ e₃
  picks : ∀ P, PicksOk F P (C P)
  real : Counted (realCode (F := F) C A) calls made
  ideal : Counted (idealCode (F := F) C A) calls made
  moves : ∀ P, Weighs Move.weight (A P) held ∧ (A P).Calls (Move.marks Act.opensCoin) q₁ ∧ (A P).Calls Move.weighs q₂ ∧ (A P).Calls (Move.marks Act.tests) q₃
theorem realizes_iff : Realizes ↔ ∀ (T : Sorts) (F : Frame T) C A e₁ e₂ e₃ γ calls made held q₁ q₂ q₃, Premises F C A e₁ e₂ e₃ γ calls made held q₁ q₂ q₃ →
    realChance (realCode (F := F) C A) ≤ idealChance (idealCode (F := F) C A) + (ccas (realCode (F := F) C A) + eufs (realCode (F := F) C A) +
      rest F γ calls made held) + (q₁ * 128 ^ 2 * e₁ + q₂ * e₂ + q₃ * e₃) := by
  simp only [← terms_eq]
  exact ⟨fun h _ _ _ _ _ _ _ _ _ _ _ _ _ _ p => h _ _ _ _ _ _ _ _ _ _ _ _ _ _ p.1 p.2 p.3 p.4 p.5 p.6 p.7,
    fun h _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d e f g => h _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨a, b, c, d, e, f, g⟩⟩

end KeyMoves.Bytes.Witness
