import Moulin.Proof.Majority.Roster.FlatSpare
import MoulinUnaided.Whole.Parts.OneLine
open MoulinUnaided.Whole.Committees MoulinUnaided.Whole.Committees.OneWorld
noncomputable section
namespace MoulinUnaided.Whole.Lines
open Classical Finset MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.Parts.Shapes (Shape Shaped)
open MoulinUnaided.Whole.Committees.OneWorld (spot)
variable {G : Setup} {ρ : ℕ}

theorem lead_least (h : (G.on ρ \ G.C).Nonempty) :
    ∃ i, lead (G.on ρ) = some i ∧ i ∈ G.on ρ \ G.C ∧ ∀ j ∈ G.on ρ \ G.C, i ≤ j := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (List.isSome_head?.2 (List.ne_nil_of_mem ((mem_sort (· ≤ ·)).2 hj)))
  refine ⟨i, hi, (mem_sort _).1 (List.mem_of_mem_head? hi), fun j hj => ?_⟩
  have p := (G.on ρ \ G.C).pairwise_sort (· ≤ ·)
  have m := (mem_sort (· ≤ ·)).2 hj
  obtain ⟨t, e⟩ := List.head?_eq_some_iff.1 hi
  rw [e] at p m
  rcases List.mem_cons.1 m with rfl | m
  exacts [le_rfl, List.rel_of_pairwise_cons p m]
theorem spot_val (ok : G.Ok) {i} (h : lead (G.on ρ) = some i) : (OneWorld.spot G ρ).val = G.point i - 1 := by
  have := ok.1 i
  rw [OneWorld.spot, h]
  show (G.point i - 1) % 128 = _
  omega
theorem seat_at {s : Shape} (h : Shaped G ρ s) {n} (a : 1 ≤ n) (b : n ≤ s.size) : ∃ j ∈ G.on ρ, G.point j = n :=
  mem_image.1 (h.2.2.1 ▸ mem_Icc.2 ⟨a, b⟩)
theorem served : Serves := fun G l ρ s ok hs hc hn => by
  obtain ⟨i, hi, m, least⟩ := lead_least hn
  have size := (mem_Icc.1 (hs.2.2.1 ▸ mem_image_of_mem G.point (mem_sdiff.1 m).1)).2
  have sub : range (G.point i - 1) ⊆ s.C := fun n hn => by
    have := mem_range.1 hn
    obtain ⟨j, hj, e⟩ := seat_at hs (n := n + 1) (by omega) (by omega)
    have c : j ∈ G.C := by_contra fun c => by
      have := (ok.2 ρ).1.monotoneOn (mem_coe.2 (mem_sdiff.1 m).1) (mem_coe.2 hj) (least j (mem_sdiff.2 ⟨hj, c⟩))
      omega
    have := (hs.2.2.2 j hj).1 c
    rwa [e] at this
  have := card_le_card sub
  rw [card_range] at this
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rw [spot_val ok hi]
  omega
theorem idle_at (ok : G.Ok) (k : Kit G) (hk : k.Fine) (h0 : 0 < k.count) (x : Fin 128) (hx : x.val < 127) : ∃ i, Idle (G := G) x i := by
  have f : Fit ⟨128, 128, .c128, range x⟩ :=
    ⟨show 2 ≤ 128 by decide, le_rfl, le_rfl, le_rfl, range_subset_range.2 x.2.le, (card_range _).trans_lt x.2⟩
  have s := hk.2.2.1.1 0 h0 _ f
  generalize k.number 0 _ = ρ at s
  obtain ⟨a, ha, ea⟩ := seat_at s (n := x + 1) (by omega) (show _ ≤ 128 by omega)
  obtain ⟨b, hb, eb⟩ := seat_at s (n := x + 2) (by omega) (show _ ≤ 128 by omega)
  have clean {j} (hj : j ∈ G.on ρ) : j ∈ G.C ↔ G.point j - 1 < x := (s.2.2.2 j hj).trans mem_range
  have ma : a ∈ G.on ρ \ G.C := mem_sdiff.2 ⟨ha, fun c => by have := (clean ha).1 c; omega⟩
  obtain ⟨i, hi, m, least⟩ := lead_least ⟨a, ma⟩
  have up := (ok.2 ρ).1.monotoneOn (mem_coe.2 (mem_sdiff.1 m).1) (mem_coe.2 ha) (least a ma)
  have down := mt (clean (mem_sdiff.1 m).1).2 (mem_sdiff.1 m).2
  refine ⟨(b, ⟨.make ρ⟩), ⟨fun r e => ?_, trivial⟩, ρ, rfl, Fin.ext (by rw [spot_val ok hi]; omega),
    mem_sdiff.2 ⟨hb, fun c => by have := (clean hb).1 c; omega⟩, fun e => ?_⟩
  · cases e; exact s.1.le.trans (Marking.size_le s)
  · have : i = b := Option.some.inj (hi.symm.trans e)
    subst this
    omega
theorem spare : Spare := fun G k ok hk h0 => by
  obtain ⟨i₀, -⟩ := idle_at ok k hk h0 0 (by decide)
  refine ⟨fun x => if h : x.val < 127 then (idle_at ok k hk h0 x h).choose else i₀, fun l x hx => ?_⟩
  have h : x.val < 127 := l.low x hx
  simp only [dif_pos h]
  exact (idle_at ok k hk h0 x h).choose_spec
end MoulinUnaided.Whole.Lines
