import OutsideTables.Proof.Honest.Memory
import MoulinTables.Proof.Honest.Reach
import MoulinTables.Proof.Shifts
import MoulinTables.Proof.Coin.Tail
import MoulinTables.Proof.Known
import MoulinTables.Proof.Verdict

/-! # The draws of the point at which all tests pass are possible -/
noncomputable section
namespace OutsideTables.Honest
open Common Common.KeyOnly Common.Gauss Finset Function Classical
open MoulinCores (commitment)
open MoulinTables (Name Fp Short Kit Nonce statistic index offset)
open MoulinTables.Honest (calm nonce_reaches kit_reaches mem_indep dev_ne honest_member)
variable {p : Profile} {H : Bytes → Out} {key : Key} {C : Finset p.Helper} {Cs : Finset p.Holder} {Q₀ i : ℕ} {v : Choices p} {msg msg' : Bytes} {V : Vault p}

/-! ## What a draw changes -/
theorem nonce_mem {a known z} (h : z ∈ (Vault.answer key (.nonce a known) V).support) :
    ∃ n, z.2 = { V with items := { V.items with nonces := update V.items.nonces a n } } := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  simp only [MoulinTables.Vault.answer, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hy
  obtain ⟨_, -, _, -, _, -, rfl⟩ := hy
  exact ⟨_, rfl⟩
theorem kit_mem {κ known z} (h : z ∈ (Vault.answer key (.kit κ known) V).support) :
    ∃ k, z.2 = { V with items := { V.items with kits := update V.items.kits κ k } } := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  simp only [MoulinTables.Vault.answer, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hy
  obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := hy
  exact ⟨_, rfl⟩

/-! ## Shifts, nonces and kits -/
/-- All drawn shifts are zero. -/
def Still (V : Vault p) : Prop := ∀ z y, V.shifts z = some y → y = fun _ => 4
theorem plus_still (h : Still V) (e l n) : ∃ z ∈ (Vault.answer key (.plus e l n) V).support, Still z.2 :=
  ⟨(fun _ => 4, { V with shifts := update V.shifts (e, l, n) (some fun _ => 4) }), plus_mem.2 ⟨fun y hy => (h _ y hy).symm, rfl⟩, fun z y hy => by
    by_cases c : z = (e, l, n)
    · subst c; simpa [eq_comm] using hy
    · exact h z y (by simpa [c] using hy)⟩
theorem nonce_calm (a known) : ∃ z ∈ (Vault.answer key (.nonce a known) V).support, z.2.items.nonces a = calm (p := p.helpers) key known :=
  ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨_, nonce_reaches (p := p.helpers) key a known V.items, rfl⟩, update_self ..⟩
variable (H key v msg msg' i) in
/-- The kit with the index `n` refuses or passes as the point asks. -/
def Wanted (n : ℕ) (k : Kit p.seeds) : Prop := let c := sampleInBall (H (commitment H key.pub.pk (if n ≤ i then msg else msg') 0))
  (k.Passes .three (index p.seeds (statistic key.2 (calm (p := p.helpers) key (v.cover (if n ≤ i then n else i + 1))) c + k.mask)) ↔ i ≤ n)
theorem kit_wanted (h : Stands C Cs Q₀ v key) (t : Tame v H key msg msg') (i n : ℕ) (κ known) :
    ∃ z ∈ (Vault.answer key (.kit κ known) V).support, Wanted H key i v msg msg' n (z.2.items.kits κ) := by
  obtain ⟨-, -, -, h1, h2, hc⟩ := t
  have fit := MoulinTables.fit_sampleInBall _ (hc (if n ≤ i then msg else msg') (by split_ifs <;> simp))
  obtain ⟨e, k, a, b⟩ := kit_reaches (MoulinTables.verdict MoulinTables.coinTail MoulinTables.knownErrors) MoulinTables.knownErrors h.1.base key fit
    (MoulinTables.shifts _ _ h1 h2 h.2.2.2.2.2.2.2 fit) (calm key (v.cover (if n ≤ i then n else i + 1))) rfl rfl κ known V.items (i ≤ n)
  exact ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨_, a, rfl⟩, by simpa only [Wanted, update_self] using b⟩
theorem quiet_of {noise} (hi : i + 1 < v.stock) (s : Still V) (y : ∀ n < v.stock, noise (nameOf 0 n) = (-offset 0, 0))
    (a : ∀ n < v.stock, V.items.nonces (nameOf 0 n) = calm (p := p.helpers) key (v.cover n))
    (k : ∀ n < 2 * v.stock, Wanted H key i v msg msg' n (V.items.kits (nameOf 0 n))) : Quiet H key v msg msg' i V noise :=
  ⟨s, y, fun n hn => by
    have := k n hn
    rw [Wanted, ← a _ (by split_ifs <;> omega)] at this
    exact this⟩

/-! ## Noise -/
/-- The noise is zero off the honest makers. -/
def Within (C : Finset p.Helper) (n : Name) (a : p.Helper) (y : Pair) : Prop := (a ∉ p.wide n \ C → y.1 = 0) ∧ (a ∉ p.narrow n \ C → y.2 = 0)
/-- Each total is a sum of such noises. -/
theorem exists_within (ok : p.Ok) (hC : #C ≤ p.h) (n : Name) (y : Pair) : ∃ z : p.Helper → Pair, ∑ a, z a = y ∧ ∀ a, Within C n a (z a) := by
  obtain ⟨g, hg⟩ := honest_member (p := p.helpers) (S := p.wide n) (((ok.base.panels n).1 0).symm ▸ ok.base.sizes.2.2.1) hC
  obtain ⟨g', hg'⟩ := honest_member (p := p.helpers) (S := p.narrow n) (((ok.base.panels n).2 0).symm ▸ ok.base.sizes.2.2.2) hC
  refine ⟨fun a => (if a = g then y.1 else 0, if a = g' then y.2 else 0), Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum]), fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact if_neg (by rintro rfl; exact h (mem_sdiff.2 hg))
  · exact if_neg (by rintro rfl; exact h (mem_sdiff.2 hg'))
/-- An honest maker may draw each such noise, at any centres. -/
theorem mem_noise (ok : p.Ok) {n : Name} {a : p.Helper} (ha : a ∉ C) {y : Pair} (h : Within C n a y) (c₁ : Vec 5 ℝ) (c₂ : Vec 6 ℝ) :
    y ∈ (indep₂ (fun i => if a ∈ p.wide n then gauss p.dev.1 (c₁ i) else pure 0) fun i => if a ∈ p.narrow n then gauss p.dev.2 (c₂ i) else pure 0).support := by
  refine mem_indep (fun i => ?_) fun i => ?_ <;> split_ifs with m
  · exact mem_support_gauss (dev_ne ok.base).1 _ _
  · rw [h.1 fun x => m (mem_sdiff.1 x).1]; exact (PMF.mem_support_pure_iff _ _).2 rfl
  · exact mem_support_gauss (dev_ne ok.base).2 _ _
  · rw [h.2 fun x => m (mem_sdiff.1 x).1]; exact (PMF.mem_support_pure_iff _ _).2 rfl
variable (C v) in
/-- The total noise of the honest makers at the point. With the noise of the corrupt makers it is `(-o₀, 0)`. -/
def target (n : Name) : Pair := (centred (-offset 0) - (v.helped C n).1, -(v.helped C n).2)
theorem target_add (n : Name) : modq (target C v n + v.helped C n).1 = -offset 0 ∧ modq (target C v n + v.helped C n).2 = 0 := by
  simp only [target, Prod.fst_add, Prod.snd_add, sub_add_cancel, neg_add_cancel, modq_centred, true_and]
  funext i; simp [modq]
theorem commit_reaches (ok : p.Ok) (hC : #C ≤ p.h) (n : Name) (s : MoulinTables.Split p.helpers) (y : Pair) :
    (Common.image key.1.2 y, { V with noise := update V.noise n (modq y.1) }) ∈ (Vault.answer key (.commit n C s) V).support := by
  obtain ⟨z, rfl, hz⟩ := exists_within ok hC n y
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨z, LowBits.mem_support_each.2 fun a => ?_, (PMF.mem_support_pure_iff _ _).2 rfl⟩
  split_ifs with h
  · exact (PMF.mem_support_pure_iff _ _).2 (Prod.ext ((hz a).1 fun x => (mem_sdiff.1 x).2 h) ((hz a).2 fun x => (mem_sdiff.1 x).2 h))
  · exact mem_noise ok h (hz a) _ _

end OutsideTables.Honest
