import Aggregate.Unregistered.Proof.Inner.BoolWit
import Aggregate.Unregistered.Proof.Inner.Pinned
import Aggregate.Unregistered.Proof.Key.FillSlot
import Aggregate.Unregistered.Proof.Key.UseTopWit
import Aggregate.Unregistered.Proof.KeyTable.Ok
import Aggregate.Unregistered.Statement.Key.Fill
open Aggregate.Circuit.Unregistered Aggregate.Circuit.Unregistered.KOk Aggregate.Iop.Decode Aggregate.Iop.Fields

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ
open Aggregate.Circuit.Unregistered (fullCirc AllHold Holds rowOf slotWord)
open Aggregate.Circuit.Unregistered.KOk (IsExpandA VK unpackK blockL ownRows SixRows)
open Aggregate.Circuit.Unregistered.Use (Lean Blank)
open Aggregate.Iop.Inner.Any.UseWit (tab slots_tab words_tab numbers cols_sub)

namespace Aggregate.Iop.Inner.Any.Fill

open Aggregate.Iop.Fields (K)

structure Honest (eA : List Octet → Fin 6 → Fin 5 → Ring.V) (l : KInner) (σ : ℕ → List Octet) (T : ℕ → ℕ → W) : Prop where
  lean : ∀ j, Lean (T j)
  active : ∀ j < l.s, fullCirc.check (T j)
  idle : ∀ j, l.s ≤ j → T j = fun _ => 0
  ring : RingRows l T
  digested : Digest l T
  blank : ∀ j < 16, Blank (T j) ∧ ∀ u < 256, ∀ k < 6, yv (blockL (T j)) k u = 8380416
  unsent : ∀ k, 11 ≤ k → k < 16 → ∀ x, x / 16 ∈ Icc 20 24 → blockL (T k) x = 0
  row : ∀ j ∈ Ico 16 l.s, Holds (rowOf (l.pk j) (l.mu j)) (T j)
  votes : Carries eA l σ T

theorem exists_honest {eA} (hA : IsExpandA eA) {l : KInner} {σ} (hV : ∀ j ∈ Ico 16 l.s, VK eA (l.pk j) (l.mu j) (σ j)) :
    ∃ T, Honest eA l σ T := by
  have : ∀ j, ∃ z, Lean z ∧ (j ∈ Ico 16 l.s → fullCirc.check z ∧ SixRows (ownRows z) (blockL z) ∧
      Holds (rowOf (l.pk j) (l.mu j)) z ∧ unpackK eA (l.pk j) (l.mu j) (ofParts (digit (blockL z))) = σ j) :=
    fun j => by
      by_cases hj : j ∈ Ico 16 l.s
      · exact (Fill.vote_slot hA (hV j hj)).imp fun _ h => ⟨h.1, fun _ => h.2⟩
      · exact ⟨fun _ => 0, fun _ _ => rfl, fun h => absurd h hj⟩
  choose z h0 h1 using this
  obtain ⟨T0, hT, hS⟩ := Decode.exists_digest l.view l.a l.b (fun j => z j ∘ sigWord)
    fun π _ i _ t ht u _ => ⟨KOk.rows_a l π i t u ht, KOk.rows_b l π i t u⟩
  let L (k x : ℕ) : W := if 11 ≤ k ∧ 320 ≤ x then 0 else blk (T0 k) x
  choose sp p0 p1 p2 p3 p4 using fun k => Fill.spare_keeps (L k)
  have pl : ∀ k π, π < 80 ∨ (k < 11 ∧ π < 100) → ∀ u < 256,
      plane (blockL (sp k)) π u = plane (blk (T0 k)) π u := fun k π h u hu => by
    rw [plane, plane, p4 k _ (by omega)]
    simp only [L]
    rw [if_neg (by omega)]
  have hs : 16 ≤ l.s := Nat.le_add_right _ _
  let T : ℕ → ℕ → W := fun j => if j < 16 then sp j else if j < l.s then z j else fun _ => 0
  have lo : ∀ k < 16, T k = sp k := fun k hk => if_pos hk
  have hi : ∀ j ∈ Ico 16 l.s, T j = z j := fun j hj => by
    have := mem_Ico.1 hj
    simp only [T, if_neg (show ¬ j < 16 by omega), if_pos this.2]
  have top : ∀ j, l.s ≤ j → T j = fun _ => 0 := fun j hj => by
    simp only [T, if_neg (show ¬ j < 16 by omega), if_neg (show ¬ j < l.s by omega)]
  have back : ∀ π u o k, ∑ j ∈ Ico 16 l.s, ∑ i ∈ range 11, mulX 256 (turn (l.rows π j) o k i)
      (digit (blockL (T j)) i) u = ∑ j ∈ l.view.bm, ∑ i ∈ range 11, mulX 256 (turn (l.view.R π j) o k i)
      (digit (blk (T0 (l.view.slot j))) i) u := fun π u o k => sum_congr rfl fun j hj => by
    rw [KOk.view_slot l hj, hT j (mem_Ico.1 hj).1, hi j hj]; rfl
  refine ⟨T, fun j => ?_, fun j hj => ?_, top, fun j hj => ?_, fun π hπ u hu => ⟨fun k hk => ?_, fun k hk => ?_⟩,
    fun j hj => ?_, fun k a b x hx => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · simp only [T]
    split_ifs
    exacts [p0 j, h0 j, fun _ _ => rfl]
  · by_cases h : j < 16
    · rw [lo j h]; exact p1 j
    · have := mem_Ico.2 ⟨not_lt.1 h, hj⟩
      rw [hi j this]; exact (h1 j this).1
  · rw [hi j hj]; exact (h1 j hj).2.1
  · have e : Decode.c1 (blockL (sp k)) u = Decode.c1 (blk (T0 k)) u := by
      simp only [Decode.c1, loD, Z]
      rw [Use.bits_same (π := 20 * 0) fun e he => pl k _ (by omega) u hu,
        Use.bits_same (π := 20 * 1) fun e he => pl k _ (by omega) u hu,
        Use.bits_same (π := 20 * 2) fun e he => pl k _ (by omega) u hu, pl k (20 * 0 + 19) (by omega) u hu,
        pl k (20 * 1 + 19) (by omega) u hu, pl k (20 * 2 + 19) (by omega) u hu]
    rw [lo k hk, e, back]; exact (hS π hπ u hu).1 k hk
  · rw [lo k (by omega), (Use.c_same fun π h => pl k π (.inr ⟨hk, h⟩) u hu).2, back]
    exact (hS π hπ u hu).2 k hk
  · rw [lo j hj]; exact ⟨p2 j, p3 j⟩
  · have := mem_Icc.1 hx
    rw [lo k b, p4 k x (by omega)]
    exact if_pos ⟨a, by omega⟩
  · rw [hi j hj]; exact (h1 j hj).2.2.1
  · rw [hi j hj]; exact (h1 j hj).2.2.2

def sentOf (T : ℕ → ℕ → W) (k x : ℕ) : W :=
  if (k < 16 ∧ x / 16 ∈ Icc 7 14) ∨ (k < 11 ∧ x / 16 ∈ Icc 20 24) then blockL (T k) x else 0

theorem fill : FillStmt := by
  intro eA hA c hc l σ ⟨hl, hV⟩
  obtain ⟨n1, n2, -, -, n3⟩ := numbers hc
  obtain ⟨T, h⟩ := exists_honest hA hV
  have h16 : 16 ≤ l.s := Nat.le_add_right _ _
  have hs : l.s ≤ 2 ^ c.1.n := by have := hl.2; unfold KInner.s; omega
  refine ⟨sentOf T, tab c.1.n T, ?_⟩
  intro S
  obtain ⟨T', hT', e⟩ : ∃ T', S.slotsOf (tab c.1.n T) = T' ∧ ∀ j < 2 ^ c.1.n, T' j = T j := ⟨_, rfl, fun j hj => by
    show slots Fields.β c.1.n c.1.lr0 _ j = _
    rw [n1, slots_tab h.lean j hj]⟩
  have e' : ∀ j ∈ Ico 16 l.s, T' j = T j := fun j hj => e j (lt_of_lt_of_le (mem_Ico.1 hj).2 hs)
  refine ⟨fun k x g => if_neg g, fun x k hk => if_neg fun h' => ?_, fun h0 => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hk with hk | hk
    · exact hk h'.1
    · exact absurd h'.2 (not_lt.2 (n2 ▸ hk))
  · have h1 := slots_tab (n := c.1.n) h.lean 0 (by positivity)
    have h2 : slots Fields.β c.1.n 10 (0 : Tab K) 0 = fun _ => 0 := funext fun j => by
      show BitVec.ofNat 64 (wordNat Fields.β 0) = 0
      rw [FrontProof.wordNat_zero]; rfl
    refine BoolK.Wit.zero_fails ?_
    rw [← h2, ← h0, h1]
    exact h.active 0 (by omega)
  · show Circuit Fields.β c.1.n c.1.lr0 l.s _
    rw [n1]
    intro j hj
    rw [words_tab h.lean j hj]
    by_cases g : j < l.s
    · rw [BoolK.inSlot_full g]; exact h.active j g
    · rw [h.idle j (by omega)]; exact BoolK.idle_slot (by omega)
  · show RingRows l (S.slotsOf _) ∧ Digest l (S.slotsOf _)
    rw [hT']
    refine ⟨fun j hj => by rw [e' j hj]; exact h.ring j hj, fun π hπ u hu => ⟨fun k hk => ?_, fun k hk => ?_⟩⟩
    · rw [e k (by omega), sum_congr rfl fun j hj => by rw [e' j hj]]; exact (h.digested π hπ u hu).1 k hk
    · rw [e k (by omega), sum_congr rfl fun j hj => by rw [e' j hj]]; exact (h.digested π hπ u hu).2 k hk
  · show ∀ k < 16, Shows (blockL (S.slotsOf _ k)) (sentOf T k)
    rw [hT']
    intro k hk x hx
    rw [e k (by omega), sentOf]
    split_ifs with g
    · rfl
    · have hx' : x / 16 ∈ Icc 20 24 := (mem_union.1 hx).resolve_left fun a => g (.inl ⟨hk, a⟩)
      exact h.unsent k (not_lt.1 fun a => g (.inr ⟨a, hx'⟩)) hk x hx'
  · show AllHold c.1.n (rowsOf l) (S.slotsOf _)
    rw [hT']
    intro j hj
    rw [e j hj]
    by_cases h1 : j < 16
    · exact ⟨fun a ha => by rw [(h.blank j h1).1.1 a ha, slotWord, if_neg (by omega)], (h.blank j h1).1.2⟩
    by_cases h2 : j < l.s
    · have hr := h.row j (mem_Ico.2 ⟨by omega, h2⟩)
      have hi : j - 16 < l.list.length := by unfold KInner.s at h2; omega
      refine ⟨fun a ha => ?_, hr.2⟩
      rw [hr.1 a ha, slotWord, if_pos (by omega), rowsOf, List.getElem?_map, List.getElem?_eq_getElem hi, KInner.pk,
        KInner.mu, List.getD_eq_getElem _ _ hi]
      rfl
    · rw [h.idle j (by omega)]
      refine ⟨fun a _ => ?_, fun _ _ => rfl⟩
      rw [slotWord, if_pos (by omega), List.getElem?_eq_none (by
        rw [rowsOf, List.length_map]; unfold KInner.s at h2; omega)]
      rfl
  · rw [hT']
    intro k hk u hu
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [e j (by omega), (h.blank j hj).2 u hu k hk]
      decide
    · have p : ∀ π x, plane (fun _ => 0) π x = 0 := fun π x => by simp [plane]
      have b : ∀ π m x, bits (fun _ => 0) π m x = 0 := fun π m x => sum_eq_zero fun e _ => by rw [p, mul_zero]
      have z : ∀ f g : ℕ → ℤ, (∀ x, g x = 0) → mulX 256 f g u = 0 := fun f g hg => by simp [mulX, hg]
      rw [e j (mem_Ico.1 hj).2, h.idle j (mem_Ico.1 hj).1, show blockL (fun _ => 0) = fun _ => 0 from rfl,
        sum_eq_zero fun m _ => z _ _ fun x => by rw [Z, b, p, mul_zero, add_zero],
        z _ _ fun x => by rw [p, p, mul_zero, add_zero]]
      simp only [yv, p, b]
      rfl
  · rw [hT']
    intro j hj
    rw [e' j hj]; exact h.votes j hj

theorem fill_ext : FillExtStmt := by
  intro eA hA c hc l σ hV
  obtain ⟨clear, a, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := fill eA hA c hc l σ hV
  have fits := (pinned_tables.2.2 c hc cols₁ { l with clear := clear } hV.1 cols_sub).1
  have com : Commits cm c.1.g₀ cols₁ a (UseWit.wordOf c.1.g₀ a) := fun _ _ _ _ => rfl
  exact ⟨clear, a, h1, h9, (base_ext _ a _ fits h2 com).2 h5 h6 h7 h4, ⟨_, com⟩, fun f₁ hf =>
    ⟨(base_ext _ a f₁ fits h2 hf).1, pinned_live c hc _ _ a f₁ hV.1 cols_sub h2 h3 hf h4 h5 h6 h7 h8⟩⟩

end Aggregate.Iop.Inner.Any.Fill
