import LowerBounds.Aggregate.Uncapped.Statement
import LowerBounds.Aggregate.Proof.Lensed
/-! # Proof of the size bound for a signer that goes on past a cap

Where all signers sign within the cap, the rule past the cap plays no part. So a run in which all sign within the cap fails
only as often as the run with the rule. A skipped point in such a run frames its signer, while the other signers stay inside
the cap, and there the framing party wins against the signer with the rule too. That a signer passes the cap joins the rare
events of this signer, so keys with no proved pass rate are paid for once. The count is that of `Size65`. -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset LowerBounds.Oracle

namespace Scheme
variable {K P Y W C S M D F : Type} {N L : ℕ} (G : Signer K P Y W C S) (A : Scheme K W C S M D N) (pick : F → M)

/-- All signers sign within the cap. -/
def AllSign (z : Coins A.Ω (D × W) C A.R Y F N L) : Prop := ∀ i, (A.sigs G z i).isSome
/-- All signers but `j` sign within the cap. -/
def AllBut (j : Fin N) (z : Coins A.Ω (D × W) C A.R Y F N L) : Prop := ∀ i, i ≠ j → (A.sigs G z i).isSome

theorem succeedsOn_sigs (T Q QV len : ℕ) (z : Coins A.Ω (D × W) C A.R Y F N L) :
    A.SucceedsOn T Q QV len (A.sigs G z) z ↔ A.Succeeds G T Q QV len z := Iff.rfl

theorem framedOn_sigs (j : Fin N) (z : Coins A.Ω (D × W) C A.R Y F N L) :
    A.FramedOn G pick j (A.sigOn G z j (A.digest z.ω j (pick z.f))) (A.sigs G z) z ↔ A.Framed G pick j z := Iff.rfl

/-- The swap leaves the other signers' signatures as they were. -/
theorem sigs_swapped (z : Coins A.Ω (D × W) C A.R Y F N L) {Q : ℕ} {j : Fin N} (hI : Injective (A.mu z.ω))
    (hS : ¬ A.Stale G pick z Q j) (l : Fin N) (hl : l ≠ j) :
    A.sigs G (A.swapped G pick z j) l = A.sigs G z l := by
  have hne : A.mu z.ω l ≠ A.star pick z j := fun e => hS (Or.inr ⟨l, e⟩)
  refine G.sign_congr _ _ fun i => ?_
  show z.H (A.swapPt G pick z j (A.mu z.ω l, _)) = z.H (A.mu z.ω l, _)
  rw [swapPt]
  split_ifs
  · rw [Equiv.swap_apply_of_ne_of_ne (fun e => hl (hI e)) hne]
  · rfl

variable [Fintype Y] [Fintype W] [Fintype C] [Fintype D] [Fintype F]

/-- A skipped point in a run where all sign within the cap frames its signer, while the others stay inside the cap. -/
theorem Pr_miss_all (T Q QV len : ℕ) (j : Fin N) :
    (Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => (A.Succeeds G T Q QV len z ∧ A.AllSign G z) ∧
      Injective (A.mu z.ω) ∧ (∀ i, ¬ A.Guessed G z Q j i) ∧ ¬ A.Stale G pick z Q j ∧ A.Miss G z j) ≤
    Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => A.Framed G pick j z ∧ A.AllBut G j z :=
  Pr_le_of_inj (A.swapped_invol G pick j).injective fun z h =>
    ⟨A.framed_of_miss G pick z h.1.1.2.1 h.1.1.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2,
      fun l hl => by rw [A.sigs_swapped G pick z h.2.1 h.2.2.2.1 l hl]; exact h.1.2 l⟩

variable [Nonempty Y] [Nonempty C] [Nonempty F]

/-- `core` with the two games read as: all sign within the cap and the run fails, and the party frames while the others stay
inside the cap. The term `β'` also pays for a signer that passes the cap. -/
theorem core_unless {T Q QV len : ℕ} {δ ε κ ν m β b β' : ℝ} (hT : 0 < T) (hm : 0 ≤ m) (hb : 0 ≤ b)
    (hC : (Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => A.AllSign G z ∧ ¬ A.Succeeds G T Q QV len z) ≤ δ)
    (hF : ∀ j, (Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => A.Framed G pick j z ∧ A.AllBut G j z) ≤ ε)
    (hD : A.Digests pick κ ν) (hE : A.Spread G m β)
    (Fine : K → (W → C) → W → Prop) (hret : ∀ k g (V : Finset W), (Pr fun ys : Fin L → Y => ∃ s, G.sign k g ys = some s ∧
      G.point (G.pub k) s ∈ V ∧ Fine k g (G.point (G.pub k) s)) ≤ V.card * b)
    (hfine : ∀ j, (Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => ¬ (A.sigs G z j).isSome ∨
      ∃ s, A.sigs G z j = some s ∧
        ¬ Fine (A.key z.ω j) (fun w => z.H (A.mu z.ω j, w)) (G.point (G.pub (A.key z.ω j)) s)) ≤ β') :
    1 - δ - κ - N * (ε + (L * β + β' + L * (Q : ℝ) * m + (Q + N : ℝ) * ν)) ≤
      (strings len).card * if T ≤ QV then (b * (QV / T)) ^ T else 0 := by
  have hFd := A.Pr_found G (F := F) (L := L) T Q QV len hT Fine hb hret
  have hCl := A.Pr_clash (Y := Y) (L := L) pick hD
  let Bad : Fin N → Coins A.Ω (D × W) C A.R Y F N L → Prop := fun j z =>
    ((A.Succeeds G T Q QV len z ∧ A.AllSign G z) ∧ Injective (A.mu z.ω) ∧ (∀ i, ¬ A.Guessed G z Q j i) ∧
      ¬ A.Stale G pick z Q j ∧ A.Miss G z j) ∨
    (∃ i, m < G.mass (A.key z.ω j) (A.xs G z j i)) ∨
    (¬ (A.sigs G z j).isSome ∨ ∃ s, A.sigs G z j = some s ∧
        ¬ Fine (A.key z.ω j) (fun w => z.H (A.mu z.ω j, w)) (G.point (G.pub (A.key z.ω j)) s)) ∨
    (∃ i, G.mass (A.key z.ω j) (A.xs G z j i) ≤ m ∧ A.Guessed G z Q j i) ∨ A.Stale G pick z Q j
  have hB : ∀ j, Pr (Bad j) ≤ ε + (L * β + β' + L * (Q : ℝ) * m + (Q + N : ℝ) * ν) := fun j => by
    have h1 := (A.Pr_miss_all G pick T Q QV len j).trans (hF j)
    have h2 := A.Pr_heavy G (F := F) (L := L) hE j
    have h3 := A.Pr_guessed G (F := F) (L := L) Q hm j
    have h4 := A.Pr_stale G pick (L := L) Q hD j
    have h5 := hfine j
    refine (Pr_or _ _).trans (add_le_add h1 ((Pr_or _ _).trans ?_))
    refine (add_le_add h2 ((Pr_or _ _).trans (add_le_add h5 ((Pr_or _ _).trans (add_le_add h3 h4))))).trans ?_
    linarith
  have hall := (Pr_exists_fin Bad).trans (sum_le_sum fun j _ => hB j)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hall
  have key := (Pr_mono (E := fun _ : Coins A.Ω (D × W) C A.R Y F N L => True) fun z _ => ?_).trans
    ((Pr_or _ _).trans (add_le_add hC ((Pr_or _ _).trans (add_le_add hFd ((Pr_or _ _).trans (add_le_add hCl hall))))))
  · rw [Pr_true] at key; linarith
  by_cases hb : ∃ j, Bad j z
  · exact .inr (.inr (.inr hb))
  have hj : ∀ j, ¬ Bad j z := fun j e => hb ⟨j, e⟩
  simp only [Bad, not_or] at hj
  have ha : A.AllSign G z := fun j => not_not.1 (hj j).2.2.1.1
  by_cases hz : A.Succeeds G T Q QV len z
  swap
  · exact .inl ⟨ha, hz⟩
  by_cases hI : Injective (A.mu z.ω)
  swap
  · exact .inr (.inr (.inl hI))
  refine .inr (.inl ⟨hz, hI, fun j hn => ?_⟩)
  obtain ⟨h1, h2, h3, h4, h5⟩ := hj j
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (ha j)
  have hl : ∀ i, G.mass (A.key z.ω j) (A.xs G z j i) ≤ m := fun i => not_lt.1 fun e => h2 ⟨i, e⟩
  exact ⟨s, hs, by_contra fun e => h1 ⟨⟨hz, ha⟩, hI, fun i g => h4 ⟨i, hl i, g⟩, h5, hn, s, hs, e⟩,
    by_contra fun e => h3.2 ⟨s, hs, e⟩⟩

/-- `size_of_returns` with the two games read as in `core_unless`. -/
theorem long_unless {T Q QV len : ℕ} {δ ε κ ν m β b β' : ℝ} (hT : 0 < T) (hm : 0 ≤ m) (hb : 0 < b)
    (hC : (Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => A.AllSign G z ∧ ¬ A.Succeeds G T Q QV len z) ≤ δ)
    (hF : ∀ j, (Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => A.Framed G pick j z ∧ A.AllBut G j z) ≤ ε)
    (hD : A.Digests pick κ ν) (hE : A.Spread G m β)
    (hR : ∀ j, (Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => ¬ (A.sigs G z j).isSome ∨ ∃ s, A.sigs G z j = some s ∧
      b < G.returns L (A.key z.ω j) (fun w => z.H (A.mu z.ω j, w)) (G.point (G.pub (A.key z.ω j)) s)) ≤ β')
    (hp : 0 < 1 - δ - κ - N * (ε + (L * β + β' + L * (Q : ℝ) * m + (Q + N : ℝ) * ν))) :
    Long T QV len (Real.logb 2 (1 / b)) (1 - δ - κ - N * (ε + (L * β + β' + L * (Q : ℝ) * m + (Q + N : ℝ) * ν))) := by
  refine long_of_count hT hb hp (A.core_unless G pick hT hm hb.le hC hF hD hE
    (fun k g x => G.returns L k g x ≤ b) (fun k g V => ?_) fun j => by simpa only [not_le] using hR j)
  calc _ ≤ Pr fun ys : Fin L → Y => ∃ x ∈ V.filter (fun x => G.returns L k g x ≤ b),
        ∃ s, G.sign k g ys = some s ∧ G.point (G.pub k) s = x :=
        Pr_mono fun ys ⟨s, h1, h2, h3⟩ => ⟨_, mem_filter.2 ⟨h2, h3⟩, s, h1, rfl⟩
    _ ≤ _ := Pr_exists _ _
    _ ≤ ∑ _x ∈ V.filter (fun x => G.returns L k g x ≤ b), b := sum_le_sum fun x hx => (mem_filter.1 hx).2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) hb.le

omit [Fintype Y] [Fintype W] [Fintype C] [Fintype D] [Fintype F] [Nonempty Y] [Nonempty C] [Nonempty F] in
/-- Where all sign within the cap, a run on signatures that go on past the cap is the capped run. -/
theorem succeeds_of_or {T Q QV len : ℕ} (z : Coins A.Ω (D × W) C A.R Y F N L) (x : Fin N → Option S) (ha : A.AllSign G z)
    (h : A.SucceedsOn T Q QV len (fun j => (A.sigs G z j).or (x j)) z) : A.Succeeds G T Q QV len z := by
  have e : (fun j => (A.sigs G z j).or (x j)) = A.sigs G z := funext fun j => Option.or_of_isSome (ha j)
  rwa [e] at h

omit [Fintype Y] [Fintype W] [Fintype C] [Fintype D] [Fintype F] [Nonempty Y] [Nonempty C] [Nonempty F] in
/-- Where the others sign within the cap, a win of the framing party stays a win if signers go on past the cap. -/
theorem framedOn_or (z : Coins A.Ω (D × W) C A.R Y F N L) (j : Fin N) (x₀ : Option S) {σ : Fin N → Option S}
    (hσ : ∀ i, i ≠ j → (A.sigs G z i).isSome → σ i = A.sigs G z i) (h : A.Framed G pick j z) (hb : A.AllBut G j z) :
    A.FramedOn G pick j ((A.sigOn G z j (A.digest z.ω j (pick z.f))).or x₀) σ z := by
  obtain ⟨s, h1, h2, h3⟩ := h
  have e : update σ j (some s) = update (A.sigs G z) j (some s) := by
    funext i
    by_cases hi : i = j
    · subst hi; simp only [update_self]
    · rw [update_of_ne hi, update_of_ne hi, hσ i hi (hb i hi)]
  exact ⟨s, by rw [h1, Option.some_or], h2, by rw [e]; exact h3⟩
end Scheme

namespace Hedged
variable {K P Y W C S M D F Ks Rn B : Type} {N L : ℕ} [Fintype Y] [Fintype D] [Fintype Ks] [Fintype Rn] [Fintype B]
  [Nonempty Y] [Nonempty B] (G : Signer K P Y W C S) (A : Hedged K Y W C S M D Ks Rn B N L) (pick : F → M)

variable [Fintype W] [Fintype C] [Fintype F] [Nonempty Rn] [Nonempty C] [Nonempty F]

/-- A run that fails with all inside the cap, carried from hedged to private nonces. -/
theorem complete_all (R T Q QV len : ℕ) (hR : A.Reads R) :
    (Pr fun z : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L =>
      A.scheme.AllSign G z ∧ ¬ A.scheme.Succeeds G T Q QV len z) ≤
    (Pr fun p : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L × (Fin N → Rn) =>
      A.scheme.AllSign G (A.derive p.1 p.2 (A.scheme.mu p.1.ω)) ∧
        ¬ A.scheme.Succeeds G T Q QV len (A.derive p.1 p.2 (A.scheme.mu p.1.ω))) +
      N * (N + R) * (1 / Fintype.card Rn + 1 / Fintype.card B) :=
  A.transfer (F := F) (fun z => A.scheme.mu z.ω) (fun _ _ _ => rfl)
    (fun z => A.scheme.AllSign G z ∧ ¬ A.scheme.Succeeds G T Q QV len z)
    (fun z => A.allReads z.ω.1 z.ω.2 z.H z.H z.r (A.scheme.sigs G z)) (fun _ => hR ..)
    fun z T hT hz => ⟨hz.1, fun hz' => hz.2 (A.succeeds_congr G z T hT hz')⟩

/-- The framing party with the others inside the cap, carried from hedged to private nonces. -/
theorem framed_all (R : ℕ) (hR : A.Reads R) (j : Fin N) :
    (Pr fun z : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L =>
      A.scheme.Framed G pick j z ∧ A.scheme.AllBut G j z) ≤
    (Pr fun p : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L × (Fin N → Rn) =>
      A.scheme.Framed G pick j (A.derive p.1 p.2 (update (A.scheme.mu p.1.ω) j (A.digest p.1.ω.1 j (pick p.1.f)))) ∧
      A.scheme.AllBut G j (A.derive p.1 p.2 (update (A.scheme.mu p.1.ω) j (A.digest p.1.ω.1 j (pick p.1.f))))) +
      N * (N + R) * (1 / Fintype.card Rn + 1 / Fintype.card B) := by
  let Hs := fun (z : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L) (s : S) =>
    update z.H (A.scheme.mu z.ω j, G.point (G.pub (A.key z.ω.1 j)) s) (G.hash s)
  have fr : ∀ z : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L, A.scheme.Framed G pick j z ↔
      ∃ s, A.scheme.sigOn G z j (A.digest z.ω.1 j (pick z.f)) = some s ∧ pick z.f ≠ A.msg z.ω.1 j ∧
        (fun v : Bool × Finset (Fin N) => v.1 = true ∧ j ∈ v.2)
          (A.verdict z.ω.1 z.ω.2 z.H (Hs z s) z.r (update (A.scheme.sigs G z) j (some s))) := fun z => by
    simp only [Scheme.Framed, Hedged.verdict, Hedged.scheme, Alg3.run_fix, id, Hs]
  exact A.transfer (fun z => update (A.scheme.mu z.ω) j (A.digest z.ω.1 j (pick z.f))) (fun _ _ _ => rfl)
    (fun z => A.scheme.Framed G pick j z ∧ A.scheme.AllBut G j z)
    (fun z => (A.scheme.sigOn G z j (A.digest z.ω.1 j (pick z.f))).elim [] fun s =>
      A.allReads z.ω.1 z.ω.2 z.H (Hs z s) z.r (update (A.scheme.sigs G z) j (some s)))
    (Q := R) (fun z => by
      cases A.scheme.sigOn G z j (A.digest z.ω.1 j (pick z.f)) with
      | none => simp
      | some s => exact hR ..)
    fun z T hT hz => by
      obtain ⟨s, h1, h2, h3⟩ := (fr z).1 hz.1
      simp only [h1, Option.elim] at hT
      exact ⟨(fr _).2 ⟨s, h1, h2, (congrArg (fun v : Bool × Finset (Fin N) => v.1 = true ∧ j ∈ v.2)
        (A.verdict_congr hT)).mpr h3⟩, hz.2⟩
end Hedged

namespace MLDSA
open Common
set_option exponentiation.threshold 7000

/-- The last steps with a rule past the cap, for any scheme with private nonces whose coins hold a world. -/
theorem Holds.past_cap {M : Type} [Fintype M] {N L : ℕ} {A : Scheme Key W1 Seed Signature M Dig N}
    {w : Lens A.Ω (World N M)} (h : Holds A w) {pick : Rho → M} (hp : Injective pick) {T Q QV R len : ℕ} {δ ε p : ℝ}
    (hT : 0 < T) (hL : L ≤ 13107)
    (hC : (Pr fun z : Coins A.Ω (Dig × W1) Seed A.R Nonce Rho N L => A.AllSign signer z ∧ ¬ A.Succeeds signer T Q QV len z) ≤
      δ + N * (N + R) * (1 / 2 ^ 256 + 1 / 2 ^ 512))
    (hF : ∀ j, (Pr fun z : Coins A.Ω (Dig × W1) Seed A.R Nonce Rho N L => A.Framed signer pick j z ∧ A.AllBut signer j z) ≤
      ε + N * (N + R) * (1 / 2 ^ 256 + 1 / 2 ^ 512))
    (e : p = 1 - δ - N * (81 / 82) ^ L - N * (ε + 1 / 2 ^ 54) - N * (N + 3) * (N + Q + R) / 2 ^ 255) (hp0 : 0 < p) :
    Long T QV len 6140 p ∧ (1 / 8 ≤ p → (QV = T → 8 * 767 * T ≤ len) ∧ (QV ≤ 2 ^ 64 * T → 8 * 759 * T ≤ len)) := by
  refine finish (N := N) (L := L) (δ := δ + N * (81 / 82) ^ L) (ε := ε) (Q := Q) (R := R) hT hL (by rw [e]; ring) hp0
    fun p' e' hp' => ?_
  have key := A.long_unless signer pick (L := L) hT (m := 1 / 2 ^ 6000) (b := 1 / 2 ^ 6140) (by positivity) (by positivity)
    hC hF (h.digests hp) h.spread h.late_or_heavy
  generalize ((81 : ℝ) / 82) ^ L = x at *
  generalize (1 : ℝ) / 2 ^ 6000 = m at *
  generalize (1 : ℝ) / 2 ^ 55 + 1 / 2 ^ 56 + 1 / 2 ^ 290 = b at *
  generalize (1 : ℝ) / 2 ^ 256 + 1 / 2 ^ 512 = c at *
  have e2 : p' = 1 - (δ + N * (N + R) * c) - N * N / 2 ^ 255 - N * (ε + N * (N + R) * c +
    (L * (1 / 2 ^ 295) + (b + x) + L * Q * m + (Q + N) * (1 / 2 ^ 255))) := by rw [e']; ring
  rw [e2] at hp' ⊢
  exact key hp'

theorem Stock.holds {M Ω₀ : Type} {N L : ℕ} {A : Design M N L} {e : A.Ω ≃ World N M × Ω₀} (h : Stock A e) :
    Holds A.scheme (world A e) := ⟨fun ω => h.key ω.1, fun ω => h.digest ω.1, fun ω ω' => h.msg ω.1 ω'.1⟩

theorem size65_uncapped_holds : Size65Uncapped := by
  intro M Ω₀ _ _ N L A e pick more T Q QV R len δ ε hT hL hp hS hR hSound p hp0
  have c1 := hSound.complete
  rw [sub_le_comm, ← Pr_not] at c1
  have c2 := A.complete_all signer (F := Rho) R T Q QV len hR
  have f2 := fun j => A.framed_all signer pick R hR j
  simp only [card_Rho, card_Dig] at c2 f2
  exact hS.holds.past_cap hp hT hL
    (c2.trans (add_le_add_left ((Pr_mono fun q hq h => hq.2 (A.scheme.succeeds_of_or signer _ _ hq.1 h)).trans c1) _))
    (fun j => (f2 j).trans (add_le_add_left ((Pr_mono fun q hq => A.scheme.framedOn_or signer pick _ j _
      (fun i hi h => by simp only [Hedged.signU, update_of_ne hi]; exact Option.or_of_isSome h) hq.1 hq.2).trans
        (hSound.unframed j)) _)) rfl hp0

set_option exponentiation.threshold 14000 in
theorem capTerm_holds : CapTerm := by
  constructor <;> rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  · exact_mod_cast (by decide +kernel : 81 ^ 814 * 2 ^ 14 ≤ 82 ^ 814)
  · exact_mod_cast (by decide +kernel : 81 ^ 13107 * 2 ^ 232 ≤ 82 ^ 13107)
end MLDSA
end LowerBounds.Aggregate
