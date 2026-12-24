import ExactSeeds.Proof.BatchHandsSlot
import ExactSeeds.Proof.BatchGate
/-! # The wires of a batch are those of the functionality -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset ExactSeeds.Lines ExactSeeds.Batch
open Common hiding shown
open ExactSeeds.Sorter (Layout Row)
open scoped BigOperators

variable {N : ℕ} {G : Program N} {x : Run G}

theorem value_spot (y : Row) : Sorter.value y = spot y := by
  unfold Sorter.value spot num
  push_cast
  simp only [mul_comm]

/-- A new part of a nonce that is filled. -/
theorem nonce_part (hG : G.Sound) (h : ∀ F, x.True F) {P : Part} (hP : P ≠ .low) {i n : ℕ}
    (hn : P.width * P.height = n * 256) (hf : x.opened.Fills G x.r P i) :
    x.Slots P i (spotsY fun t : Fin (n * 256) => x.part x.value P i t) ∧ ∀ t : Fin (n * 256),
      x.part x.wire P i t = (x.part x.value P i t : ℤ) ∧ -524287 ≤ x.part x.value P i t ∧ x.part x.value P i t ≤ 524288 := by
  have hflag : x.flag P i = x.part (fun l => agree (x.digits l) 9 19) P i := by cases P <;> first | rfl | exact absurd rfl hP
  have hpay : x.pay P i = x.part (fun l => noncePay (x.digits l)) P i := by cases P <;> first | rfl | exact absurd rfl hP
  have line (t : Fin (n * 256)) : ∃ l, (∀ {α : Type} [Zero α] (v : ℕ → α), x.part v P i t = v l) ∧
      x.value l = nonceOf G.k (x.ξ.nonce l) ∧ l < G.lines x.r ∧ x.top l ≠ 0 := by
    obtain ⟨l, e⟩ := Option.ne_none_iff_exists'.1 (hf.2.2 hP t (by rw [hn]; exact t.2))
    obtain ⟨-, -, hl, ht⟩ := lineAt_some e
    exact ⟨l, fun v => congrArg (Option.elim · 0 v) e, ((fits hG (h _) hl).2 ht).2.1.symm, hl, ht⟩
  refine ⟨slots_of hG (h _) (h _) _ hn hf.1 hf.2.1 (fun t => ?_) (fun t ht => ?_) fun t ht => ?_,
    fun t => ⟨wire_eq hG (h _) .., ?_⟩⟩
  · obtain ⟨l, e, ev, hl, ht⟩ := line t
    simp only [spotsY, hflag, e, ev]
    exact ((fits hG (h _) hl).2 ht).2.2.2.2.2.1
  · rw [hflag, Run.part, lineAt, if_neg (by omega)]
    rfl
  · obtain ⟨l, e, ev, hl, hl'⟩ := line t
    simp only [spotsY, hpay, e, ev, if_neg hP] at ht ⊢
    have hs := ((fits hG (h _) hl).2 hl').2.2.2.2.2.2 ht
    exact ⟨kinds.2 _ _ ht ((value_spot _).trans hs) rfl, hs, fun _ => rfl⟩
  · obtain ⟨l, e, ev, hl, ht⟩ := line t
    rw [e, ev]
    exact ⟨((fits hG (h _) hl).2 ht).2.2.2.1, ((fits hG (h _) hl).2 ht).2.2.2.2.1⟩

/-- The low part of an attempt. -/
theorem low_part (hG : G.Sound) (h : ∀ F, x.True F) {a : ℕ} (hf : x.opened.Fills G x.r .low a) :
    x.Slots .low a (spotsW (x.A.app (modq (x.nonce a)))) ∧ x.w1 a = tops (x.A.app (modq (x.nonce a))) := by
  have fit := mid_fits hG (h _) (h _) hf.1
  refine ⟨slots_of hG (h _) (h _) _ rfl hf.1 hf.2.1 (fun t => ?_) (fun t ht => dif_neg (by omega)) fun t ht => ?_,
    funext fun k => (fit k).1⟩
  · rw [show x.flag .low a t = (x.mid a t).flag from dif_pos t.2]
    simp only [spotsW]
    exact (fit t).2.1
  · have e : x.pay .low a t = (x.mid a t).pay (x.mid a t).z := by
      show (if h : t.val < 6 * 256 then (x.mid a ⟨t, h⟩).pay (x.mid a ⟨t, h⟩).z else 0) = _
      rw [dif_pos t.2]
    simp only [spotsW, if_true] at ht ⊢
    rw [e]
    obtain ⟨hs, hb, hl⟩ := (fit t).2.2 ht
    exact ⟨kinds.1 _ _ ht ((value_spot _).trans hs) hb hl, hs, fun c => absurd rfl c⟩
end ExactSeeds.Proof.Batch

namespace ExactSeeds.Proof
open ExactSeeds.Batch Batch
theorem hands : Hands := fun _ _ x hG h =>
  ⟨fun _ g => nonce_part hG h (by decide) rfl g.1, fun _ g => nonce_part hG h (by decide) rfl g.1,
    fun a g => ⟨(low_part hG h g.1).1, wires_eq hG (h _) a, (low_part hG h g.1).2⟩,
    fun _ hg k => ⟨gate_eq x hg k, named_range ..⟩⟩
end ExactSeeds.Proof
