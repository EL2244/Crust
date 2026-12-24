import Refine.MoulinSealedBound.Chosen.Witness.Stores
import MoulinMajority.Sealed.OnBytes.Chosen.Witness.Beside.StoresRun
/-! # A run on the code that stores beside a chosen key -/
noncomputable section
namespace Refine.MoulinSealedBound.Chosen.Near
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.Chosen MoulinMajority.Sealed.OnBytes.Chosen.Making
open MoulinMajority.Sealed.OnBytes.Chosen.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open MeasureTheory
open scoped ENNReal
variable {G : Setup} {α : Type}
open MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen (site)
open MoulinMajority.ByteMove.Run (zeros)
open MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen.Beside MoulinMajority.Beside.ByteMove.Run
theorem pieces : ∀ n < 27, (F n).length ≤ 8 ∧ ∀ f ∈ F n, (f.senders tK).length ≤ 3 ∧ Form.size (f.piece tK).1 ≤ 2 ^ 30 ∧ ¬ (f matches .packed _) := by
  have d : ∀ b, Form.size (dealForm tK b) ≤ 2 ^ 30 := by
    have w : tK.width = 2 := by rw [Task.width, dealers, kind.f]; rfl
    simp only [dealForm, w]; decide +kernel
  intro n hn
  interval_cases n <;> simp [F, MoulinMajority.Beside.ByteMove.Run.at', Task.rounds, checkRounds, Field.senders, Field.piece, olds, dealers, Seen.Beside.groups, shaped.news] <;>
    first | exact ⟨d _, d _⟩ | simp [Form.size, width]
theorem private_short (b i) {n} (hn : n < 27) : (privateOf tK (F n) b (fun _ _ => zeros 1568) i).length < 2 ^ 40 := by
  obtain ⟨a, h⟩ := pieces n hn
  have flat {β : Type} (l : List β) (u : β → Bytes) (k m : ℕ) (hl : l.length ≤ k) (hu : ∀ x ∈ l, (u x).length ≤ m) : (l.flatMap u).length ≤ k * m := by
    rw [List.length_flatMap]
    exact (List.sum_le_card_nsmul _ m fun y my => by obtain ⟨x, mx, rfl⟩ := List.mem_map.1 my; exact hu x mx).trans (by
      rw [List.length_map, smul_eq_mul]; exact Nat.mul_le_mul_right _ hl)
  refine (flat _ _ 8 (3 * 2 ^ 31) a fun f m => ?_).trans_lt (by norm_num)
  obtain ⟨s, p, k⟩ := h f m
  refine flat _ _ 3 _ (by cases f <;> first | exact (k rfl).elim | exact (List.length_filter_le ..).trans s) fun j _ => ?_
  cases f <;> first | exact (k rfl).elim | (simp only [zeros, List.length_append, List.length_replicate, Byte.pack_length _, List.length_nil, Field.piece] at p ⊢; omega)
theorem about_short : about.length < 2 ^ 60 := by
  rw [about, MoulinMajority.Witness.Beside.trio_on_zero, show (univ : Finset Sit).sort (· ≤ ·) = List.finRange 3 from Fin.sort_univ 3]; decide +kernel
theorem bid_short (S n j) (hn : n < 28) : Brief (G := Tri) (.inr (bid S n j)) := by
  unfold bid; split_ifs with c
  · exact ⟨by rw [parts_eq]; decide +kernel, about_short⟩
  · show (replyTo ..).length < _
    have a := short (S.B (n - 1)) (fun _ => zeros 64) (fun _ => List.length_replicate) (n := n - 1) (by omega)
    have p := private_short (S.B (n - 1)) j (n := n - 1) (by omega)
    have z : (if n - 1 ≤ 1 then [] else zeros 48).length ≤ 48 := by split_ifs <;> simp [zeros]
    simp only [replyTo, List.length_append, show ∀ x, (le 4 x).length = 4 from fun _ => by simp [le], show (zeros 192).length = 192 from List.length_replicate]
    omega
theorem run : ∃ g f l key, (∀ x ∈ l, Brief (G := Tri) (.inr x.2)) ∧ (∀ x ∈ l, ∀ p t n s z, x.2 = .open p t n s z → z = about) ∧ Ends key (Seen.Beside.after (tableAt g f 0) l start) := by
  obtain ⟨S, ok⟩ := plot
  obtain ⟨f, tb⟩ := tablePart S.g S.T ok.plain
  obtain ⟨a, q, -, st⟩ := tb 0
  obtain ⟨l, s, same, h⟩ := all_rounds (N := 28)
    (X := fun n D => ∃ l : List (Sit × Bid), (∀ x ∈ l, Brief (G := Tri) (.inr x.2)) ∧ (∀ x ∈ l, ∀ p t n s z, x.2 = .open p t n s z → z = about) ∧
      Seen.Beside.Stands S n D (Seen.Beside.after (tableAt S.g f 0) l start))
    (fun n hn D j hj ⟨l, s, same, h⟩ => if g : j = bad then ⟨l, s, same, g ▸ h.skip⟩ else ⟨l ++ [(j, bid S n j)],
      fun x m => (List.mem_append.1 m).elim (s x) fun m => by rw [List.mem_singleton.1 m]; exact bid_short S n j hn, fun x v p t k s z e => by
      rcases List.mem_append.1 v with v | v
      · exact same x v p t k s z e
      · rw [List.mem_singleton.1 v] at e
        unfold bid at e; split_ifs at e <;> cases e; rfl, by
      rw [after_snoc]
      generalize Seen.Beside.after (tableAt S.g f 0) l start = c at h ⊢
      obtain ⟨u, e, cl⟩ := st c j (bid S n j) g h.clear (by unfold bid; split_ifs; exacts [.inl rfl, .inr ⟨_, rfl⟩])
      have dk := h.desk j g; rw [lvl_out hj] at dk
      obtain ⟨d₁, d₂, d₃⟩ := steps ok formPart (q j) hn dk
      dsimp only
      rw [e]
      exact h.step hj cl d₁ d₂ d₃⟩)
    (fun n _ ⟨l, s, same, h⟩ => ⟨l, s, same, h.clear, fun j g => lvl_next n j ▸ h.desk j g, h.marks, fun j => lvl_next n j ▸ h.line j, fun ⟨j, g, v⟩ => h.stored ⟨j, g, lvl_next n j ▸ v⟩⟩)
    ⟨[], nofun, nofun, stands_start S⟩ 28 le_rfl
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := h.ends
  exact ⟨S.g, f, l, S.key, s, same, e₁, e₂, e₃, e₄, fun i hi => e₅ i fun e => hi (by rw [corrupt_eq, e]; exact mem_singleton_self _)⟩
theorem tri_laid : Laid Tri := ⟨MoulinMajority.Witness.Beside.trio_ok 1, fun ρ => by
  by_cases h : ρ = 0
  · rw [h, MoulinMajority.Witness.Beside.trio_on_zero]; decide
  · rw [show Tri.members ρ = ∅ from eq_empty_of_forall_notMem fun j m => h ((mem_filter.1 m).2.symm.trans (Nat.div_eq_of_lt j.2))]; simp⟩
theorem beside_holds : Chosen.Beside := fun wide => by
  obtain ⟨g, f, l, key, s, onY, h⟩ := run
  have len (x : Dig) : (Seen.Beside.kem.gen x).1.length = 1568 := (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate])
  have suits : Suits site Tri Seen.Beside.kem := ⟨tri_laid, ⟨len, fun k m _ => by
    unfold Seen.Beside.kem; dsimp only; split
    exacts [List.length_replicate, (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate])], fun _ => Iff.rfl⟩, len, wide⟩
  refine ⟨Tri, site, Seen.Beside.kem, l, key, about, bad, suits, MoulinMajority.Witness.Beside.trio_on_zero, rfl, corrupt_eq, fun u e => by
    have := listed_bad; rw [← about_key, e, even] at this; exact absurd this (by decide), fun m m' => by rw [about_key, enc_odd listed_bad, enc_odd listed_bad], onY, fun r => ?_⟩
  let e : (z : Spare Tri) → Spare.Ans Tri z := fun | .inl x => tableAt g f 0 (.inl (.inr (.inr x))) | .inr x => tableAt g f 0 (.inr x)
  let d₀ : Refine.Moulin.Drawn := fun | .inl z => g z | .inr x => f x
  let q := ((fun y => Ends key y.2) <$> ((asking l).via (passed site Seen.Beside.kem)).serve rule.answer start).via (drawn e)
  have eq (d) : fixed d q = .pure (Ends key (nexts site (tablesOf Seen.Beside.kem r d) e seed 0 0 l (first site (tablesOf Seen.Beside.kem r d) seed 0 0))) := by
    rw [fixed_drawn Seen.Beside.kem r d, Hop.fixed_map]
    have : start = first site (tablesOf Seen.Beside.kem r d) seed 0 0 := rfl
    rw [this]
    exact (congrArg (PMF.map _) (fixed_asking (X := tablesOf Seen.Beside.kem r d) l first_base)).trans (PMF.pure_map ..)
  have low {β γ : Type} (p : PMF β) (f : β → PMF γ) (b a) : p b * f b a ≤ p.bind f a := by rw [PMF.bind_apply]; exact ENNReal.le_tsum (f := fun b => p b * f b a) b
  refine upper_above _ (unif (Sit → Dig) 0 * unif (Sit → Dig) seed) (mul_ne_zero ((PMF.mem_support_iff _ _).1 (PMF.mem_support_uniformOfFintype _))
    ((PMF.mem_support_iff _ _).1 (PMF.mem_support_uniformOfFintype _))) q d₀ ?_ (fun d => ?_) fun d => PMF.coe_le_one _ _
  · rw [eq, PMF.mem_support_pure_iff]
    refine (eq_true ?_).symm
    have t : tab (tablesOf Seen.Beside.kem r d₀) e = tableAt g f 0 := funext fun z => by rcases z with (z | z | z) | z <;> rfl
    have same (l : List (Sit × Bid)) (s : ∀ x ∈ l, Brief (G := Tri) (.inr x.2)) (c) (b : Base site (tablesOf Seen.Beside.kem r d₀) seed 0 0 c) :
        nexts site (tablesOf Seen.Beside.kem r d₀) e seed 0 0 l c = Seen.Beside.after (tableAt g f 0) l c := by
      induction l generalizing c with
      | nil => rfl
      | cons x l ih =>
        refine (ih (fun y m => s y (by simp [m])) _ (next_base (e := e) wishes b (bidding x)).1).trans (Eq.trans ?_ (after_cons _ x l c).symm)
        exact congrArg (Seen.Beside.after _ l) ((next_eq b x (s x (by simp))).trans (by rw [t]; rfl))
    rw [same l s _ first_base, show first site (tablesOf Seen.Beside.kem r d₀) seed 0 0 = start from rfl]
    exact h
  · rw [eq, mul_assoc]
    refine le_trans (mul_le_mul' le_rfl ?_) (low _ _ 0 True)
    refine le_trans (mul_le_mul' le_rfl ?_) (low _ (fun seed => .pure (Chosen.Kept (ends site (tablesOf Seen.Beside.kem r d) l seed 0) key)) seed True)
    by_cases c : Ends key (nexts site (tablesOf Seen.Beside.kem r d) e seed 0 0 l (first site (tablesOf Seen.Beside.kem r d) seed 0 0))
    · rw [eq_true c, eq_true (kept (X := tablesOf Seen.Beside.kem r d) suits l key c)]
    · rw [eq_false c, PMF.pure_apply_of_ne _ _ (by simp)]; exact zero_le
end Refine.MoulinSealedBound.Chosen.Near
