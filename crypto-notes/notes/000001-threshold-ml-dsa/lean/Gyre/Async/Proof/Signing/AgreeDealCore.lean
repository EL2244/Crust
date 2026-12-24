import Gyre.Async.Statement.Game.Binding
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical Gyre.Async.Dealing Gyre.Async.Hiding
variable {L : Type} [Field L] [Algebra Fq L] {p : Setup L} {c : Ctx Fq (V L) ℕ} {s : Sid ℕ (V L)}

def Setup.corner (p : Setup L) (s : Sid ℕ (V L)) : List ℕ :=
  (s.positions.filter fun h => (s.party h).any p.cor) ++
    List.range' (s.n + 1) (s.f - (s.positions.filter fun h => (s.party h).any p.cor).length)
theorem party_of_position {j : ℕ} (hj : j ∈ s.positions) : ∃ q, s.party j = some q := by
  obtain ⟨h1, h2⟩ := mem_positions.1 hj
  have : j - 1 < s.committee.ps.length := by change j ≤ s.committee.ps.length at h2; omega
  exact ⟨s.committee.ps[j - 1], by simp [Sid.party, Committee.party, show j ≠ 0 by omega, this]⟩
theorem corner_positions (hI : c.I = nodes) (hc : c.cor = p.cor) (hr : c.committeeOk s.committee = true) :
    Positions nodes.N (p.corner s) ∧ (p.corner s).length = s.f := by
  obtain ⟨hf1, hft, htn, hnN⟩ := sized hr
  rw [hI] at hnN
  have hc : (s.positions.filter fun h => (s.party h).any p.cor).length ≤ s.f :=
    corrupt_le hr (positions_nodup.filter _) (fun x hx => (List.mem_filter.1 hx).1) fun x hx => by
      obtain ⟨q, hq⟩ := party_of_position (List.mem_filter.1 hx).1
      have := (List.mem_filter.1 hx).2
      simp only [hq, Option.any_some] at this
      simp [Ctx.honest, hq, hc, this]
  refine ⟨⟨List.nodup_append.2 ⟨positions_nodup.filter _, List.nodup_range' .., ?_⟩, fun j hj => ?_, fun j hj => ?_⟩, ?_⟩
  · intro a ha b hb
    have h1 := (mem_positions.1 (List.mem_filter.1 ha).1).2
    have h2 := (List.mem_range'_1.1 hb).1
    omega
  · rcases List.mem_append.1 hj with h | h
    · exact (mem_positions.1 (List.mem_filter.1 h).1).1
    · have := (List.mem_range'_1.1 h).1; omega
  · rcases List.mem_append.1 hj with h | h
    · have := (mem_positions.1 (List.mem_filter.1 h).1).2; omega
    · have := (List.mem_range'_1.1 h).2; omega
  · simp only [Setup.corner, List.length_append, List.length_range']; omega
theorem lag_poly (hI : c.I = nodes) (hc : c.cor = p.cor) (hr : c.committeeOk s.committee = true) (v : V L) :
    IsPoly Fq s.f fun x => p.lag s x • v :=
  lag_isPoly nodes (corner_positions hI hc hr).1 (corner_positions hI hc hr).2.le v
theorem lag_at_zero (hI : c.I = nodes) (hc : c.cor = p.cor) (hr : c.committeeOk s.committee = true) : p.lag s 0 = 1 :=
  lag_zero nodes (corner_positions hI hc hr).1
theorem lag_corrupt (hI : c.I = nodes) (hc : c.cor = p.cor) (hr : c.committeeOk s.committee = true) {l : ℕ} (hl : l ∈ s.positions)
    (hh : ¬ c.honest s l) : p.lag s l = 0 := by
  refine lag_mem nodes (corner_positions hI hc hr).1 (List.mem_append_left _ (List.mem_filter.2 ⟨hl, ?_⟩))
  obtain ⟨q, hq⟩ := party_of_position hl
  simpa [Ctx.honest, hq, hc] using hh

theorem bound_of_root (hr : c.committeeOk s.committee = true) (hm : s.t ≤ s.m) {i : ℕ} {H : Header ℕ (V L)}
    {l : ℕ} {key item : List (V L)} (hkey : key.length = s.f + 1)
    (hitem : item.length = (c.itemVals s i H.prev H.N l).length)
    (hroot : Ctx.rootOf H l = c.mkRoot s i H.prev H.N l key item) :
    c.boundKey s H l = key ∧ c.itemFrom s i H l (Ctx.headLeaves s H l) = item := by
  have hsz := sized hr
  have hhl : Ctx.headLeaves s H l = (s.members.take (s.f + 1)).map (c.mkLeaf s i H.prev H.N l key item) := by
    rw [Ctx.headLeaves, hroot, Ctx.mkRoot, List.map_take,
      List.take_append_of_le_length (by rw [List.length_map]; change s.f + 1 ≤ s.m; omega)]
  refine rebuild_of_leaves hr hkey hitem ?_ (fun lf hlf => ?_) ?_ fun lf hlf => ?_
  · rw [hhl, List.map_map]
    exact (List.map_id'' (fun _ => rfl) _).symm ▸ members_nodup.sublist (List.take_sublist _ _)
  · rw [hhl] at hlf
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hlf
    exact List.mem_of_mem_take hh
  · rw [hhl, List.length_map, List.length_take]
    exact min_eq_left (by change s.f + 1 ≤ s.m; omega)
  · rw [hhl] at hlf
    obtain ⟨h, _, rfl⟩ := List.mem_map.1 hlf
    exact ⟨rfl, rfl⟩

abbrev Streams (L : Type) := Sid ℕ (V L) → ℕ → ℕ → ℕ → V L → Use → V L
abbrev onS (c : Ctx Fq (V L) ℕ) (S : Streams L) : Ctx Fq (V L) ℕ := { c with strm := S }

theorem strm_off {v : Val} (hv : v ≠ .mask 60) (b i l : ℕ) (key : List (V L)) :
    (p.excused c).stream s b i l key (.point v) = c.stream s b i l key (.point v) := by
  simp [Ctx.stream, Setup.excused, hv]
theorem ptFrom_off {v : Val} (hv : v ≠ .mask 60) (i : ℕ) (H : Header ℕ (V L)) (l : ℕ) (key item : List (V L)) :
    (p.excused c).ptFrom s i H l key item v = c.ptFrom s i H l key item v := by
  unfold Ctx.ptFrom
  rw [strm_off (p := p) (c := c) (s := s) hv H.b i l key]
  rfl

end Gyre.Async.Base
