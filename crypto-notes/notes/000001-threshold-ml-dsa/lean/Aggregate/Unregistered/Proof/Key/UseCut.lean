import Aggregate.Unregistered.Proof.Key.UseRanges
import Aggregate.Unregistered.Proof.Key.WideAddr
import Aggregate.Unregistered.Proof.Key.WideSplit

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.Use

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot
open Aggregate.Circuit.Rounds.Circ.Slot.Each (remap)
open Aggregate.Circuit.Unregistered.KOk (blockL)
open Aggregate.Iop.Inner.Any (cols₁ inSlot linkBase linkLen)

theorem mem_cols (c : ℕ) : c ∈ cols₁ ↔ c < 100 ∨ c = 103 ∨ c = 107 ∨ (111 ≤ c ∧ c < 128) := by
  simp only [cols₁, Finset.mem_union, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico,
    or_assoc]

theorem committed_iff (j : ℕ) :
    Committed j ↔ j / 1024 < 100 ∨ j / 1024 = 103 ∨ j / 1024 = 107 ∨ (111 ≤ j / 1024 ∧ j / 1024 < 128) :=
  mem_cols _

theorem block_committed {b j : ℕ} (hb : b < 30) (h : BlockUsed j) : Committed (blockWord b j) := by
  rw [committed_iff]
  unfold BlockUsed word at h
  unfold blockWord
  omega

theorem sig_committed {j : ℕ} (h : SigUsed j) : Committed (sigWord j) := by
  rw [committed_iff]
  unfold SigUsed at h
  unfold sigWord
  omega

theorem high_committed {j : ℕ} (h1 : 114688 ≤ j) (h2 : j < 131072) : Committed j := by
  rw [committed_iff]; omega

theorem gen_default {P : ℕ → Prop} : GenOn P default := by
  show GenOn P ⟨kc 0, kc 0, kc 0, kc 0, kc 0, kc 0⟩
  simp only [GenOn, List.forall_mem_cons]
  exact ⟨on_kc _, on_kc _, on_kc _, on_kc _, on_kc _, on_kc _, by simp⟩

theorem gen_filled {P : ℕ → Prop} {n : ℕ} {rows : List GenRow} (h : ∀ g ∈ rows, GenOn P g) :
    ∀ g ∈ filled n rows, GenOn P g := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · exact h g hg
  · rw [List.eq_of_mem_replicate hg]; exact gen_default

theorem full_reads : ∀ j, Reads fullCirc j → Committed j := by
  have hb := fun b (h : b < 30) => (reads_iff (P := fun j => Committed (blockWord b j)) blockCirc).1
    fun j g => block_committed h (block_reads j g)
  have hs := (reads_iff (P := fun j => Committed (sigWord j)) sigCirc).1 fun j g => sig_committed (sig_reads j g).1
  rw [reads_iff, Wide.full_rows, Wide.full_units, Wide.forall_flat, Wide.forall_flat]
  refine ⟨⟨fun b h => gen_filled ?_, gen_filled ?_⟩, fun b h => ?_, ?_⟩
  · exact List.forall_mem_map.2 fun g hg => (gen_ren _).2 ((hb b h).1 g hg)
  · exact List.forall_mem_map.2 fun g hg => (gen_ren _).2 (hs.1 g hg)
  · exact List.forall_mem_map.2 fun u hu l => (on_ren _).2 ((hb b h).2 u hu l)
  · exact List.forall_mem_map.2 fun u hu l => (on_ren _).2 (hs.2 u hu l)

theorem full_writes (j : ℕ) (h : Writes fullCirc j) : j < 102400 := by
  obtain ⟨u, hu, r, hr, l, hl, rfl⟩ := h
  have key : ∀ u ∈ fullCirc.units, u.t0 + u.rc.length ≤ 4096 := by
    rw [Wide.full_units, Wide.forall_flat]
    refine ⟨fun b h => List.forall_mem_map.2 fun u hu => ?_, List.forall_mem_map.2 fun u hu => ?_⟩
    · have := Wide.block_unit u hu
      simp only [renU]; omega
    · have := Wide.sig_unit u hu
      simp only [renU]; omega
  have := key u hu
  rw [Wide.full_tl]
  omega

theorem full_uses (j : ℕ) (h : Uses fullCirc j) : Committed j :=
  h.elim (full_reads j) fun g => by have := full_writes j g; rw [committed_iff]; omega

theorem addr_lt (a : ℕ) (h : a ∈ pubAt ++ copies.map (·.1) ++ copies.map (·.2)) : a < 8192 := by
  simp only [List.mem_append, List.mem_map] at h
  rcases h with (h | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
  · rcases (Wide.mem_pubAt a).1 h with ⟨b, hb, t, ht, rfl⟩ | ⟨k, hk, y, hy, t, ht, rfl⟩ | ⟨i, hi, rfl⟩
    · omega
    · unfold lane31; omega
    · unfold muAt lane31; omega
  · obtain ⟨k, hk, y, hy, e, he, rfl⟩ := (Wide.mem_copies p).1 hp
    simp only [lane31]; omega
  · obtain ⟨k, hk, y, hy, e, he, rfl⟩ := (Wide.mem_copies p).1 hp
    simp only [lane31]; omega

theorem addr_committed {a : ℕ} (h : a < 8192) : Committed (wordAt a) :=
  high_committed (by unfold wordAt; omega) (by unfold wordAt; omega)

theorem committed : CommittedStmt := by
  refine ⟨full_uses, fun x hx => sig_committed (by unfold SigUsed; omega), fun a ha => addr_committed (addr_lt a ha),
    fun q j hj => ?_⟩
  fin_cases q <;> simp only [linkLen, linkBase] at hj ⊢ <;> refine high_committed ?_ ?_ <;> simp at hj ⊢ <;> omega

section
variable {z z' : ℕ → W}

theorem terms_congr : ∀ {l : List Term}, (∀ t ∈ l, z (wordOf t) = z' (wordOf t)) → evalTerms z l = evalTerms z' l
  | [], _ => rfl
  | t :: l, h => by
    have h1 := h t (by simp)
    rw [evalTerms, evalTerms, terms_congr fun u hu => h u (by simp [hu])]
    cases t <;> simp only [wordOf] at h1 <;> simp only [Term.eval, h1]

theorem eval_congr {e : WordExpr} (h : On (fun j => z j = z' j) e) : e.eval z = e.eval z' := by
  rw [WordExpr.eval, WordExpr.eval, terms_congr h]

theorem check_congr {c : CCirc} (h : ∀ j, Uses c j → z j = z' j) (hc : c.check z) : c.check z' := by
  obtain ⟨hg, hu⟩ := (reads_iff (P := fun j => z j = z' j) c).1 fun j g => h j (Or.inl g)
  refine ⟨fun u hm r hr => ?_, fun g hm => ?_⟩
  · have hs : ∀ r < u.rc.length, state c.tl z (u.t0 + r) = state c.tl z' (u.t0 + r) := fun r hr => by
      funext x y s
      have hx := x.isLt
      have hy := y.isLt
      simp only [state]
      rw [h _ (Or.inr ⟨u, hm, r, hr, x + 5 * y, by omega, rfl⟩)]
    have hp : u.prev c.tl z r = u.prev c.tl z' r := by
      unfold Call.prev
      split_ifs with h0
      · funext x y s
        simp only [Call.inp]
        rw [eval_congr (hu u hm _)]
      · rw [show u.t0 + r - 1 = u.t0 + (r - 1) by omega]
        exact hs _ (by omega)
    rw [← hs r hr, ← hp]
    exact hc.1 u hm r hr
  · have k := hg g hm
    simp only [GenOn, List.forall_mem_cons] at k
    obtain ⟨k1, k2, k3, k4, k5, k6, -⟩ := k
    have := hc.2 g hm
    unfold GenRow.Ok at this ⊢
    rwa [← eval_congr k1, ← eval_congr k2, ← eval_congr k3, ← eval_congr k4, ← eval_congr k5, ← eval_congr k6]

end

theorem uses_remap {c : CCirc} {f : ℕ × ℕ → W → W} {g : W → W} {j : ℕ} (h : Uses (remap c f g) j) : Uses c j := by
  rcases h with h | ⟨u, hu, r, hr, l, hl, rfl⟩
  · refine Or.inl ((reads_iff (P := Reads c) _).2 ?_ j h)
    obtain ⟨h1, h2⟩ := (reads_iff (P := Reads c) c).1 fun _ => id
    refine ⟨fun x hx => ?_, fun u hu l => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hx
      have := h1 _ (List.getElem_mem hi)
      simp only [GenOn, List.forall_mem_cons] at this ⊢
      exact this
    · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hu
      exact h2 _ (List.getElem_mem hi) l
  · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hu
    exact Or.inr ⟨_, List.getElem_mem hi, r, by simpa using hr, l, hl, rfl⟩

theorem cut_eq (z : ℕ → W) {j : ℕ} (h : Committed j) : cut z j = z j := if_pos h

theorem check_cut {c : CCirc} (h : ∀ j, Uses c j → Committed j) (z : ℕ → W) : c.check (cut z) ↔ c.check z :=
  ⟨check_congr fun j g => cut_eq z (h j g), check_congr fun j g => (cut_eq z (h j g)).symm⟩

theorem planes_cut (z : ℕ → W) (n : ℕ) (f : ℕ → ℕ) (u : ℕ) (h : ∀ e < n, f e < 8192) :
    planes (cut z) n f u = planes z n f u :=
  Finset.sum_congr rfl fun e he => by rw [cut_eq z (addr_committed (h e (Finset.mem_range.1 he)))]

attribute [local irreducible] fullCirc pubAt copies in
theorem cut_ok : CutStmt := by
  intro z
  have ha : ∀ a ∈ pubAt ++ copies.map (·.1) ++ copies.map (·.2), cut z (wordAt a) = z (wordAt a) :=
    fun a h => cut_eq z (addr_committed (addr_lt a h))
  refine ⟨check_cut full_uses z, fun s i => check_cut (fun j h => full_uses j (uses_remap h)) z, fun row => ?_,
    fun x hx => ?_, fun k hk u hu => ⟨fun p hp => ?_, ?_⟩⟩
  · refine and_congr (forall₂_congr fun a h => ?_) (forall₂_congr fun p h => ?_)
    · rw [ha a (List.mem_append_left _ (List.mem_append_left _ h))]
    · rw [ha p.1 (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h))),
        ha p.2 (List.mem_append_right _ (List.mem_map_of_mem h))]
  · unfold blockL Iop.Decode.blk
    rw [Function.comp_apply, Function.comp_apply, cut_eq z (committed.2.1 x hx)]
  · refine planes_cut z _ _ _ fun e he => ?_
    split_ifs <;> (unfold lane31; omega)
  · refine planes_cut z _ _ _ fun e he => ?_
    unfold t1At lane31
    split_ifs <;> omega

end Aggregate.Circuit.Unregistered.Use
