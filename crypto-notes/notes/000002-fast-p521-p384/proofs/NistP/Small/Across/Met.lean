import NistP.Small.Across.Foreign
import NistP.Small.Aeneas.Join.Witness
/-! # Foreign can hold -/
namespace NistP.Small.Across
open Classical Isa Isa.Core Isa.X86 Isa.Sym Isa.Abi Aeneas Aeneas.Join _root_.Aeneas.Std

variable (p : Program) (A : Abi) (entry stack : ℕ)

/-- The byte o places behind v, if there is one. -/
def byteAt (m : Edge.Mem) (v : Edge.Val) (o : ℕ) : Isa.Core.Byte :=
  match v with
  | .ptr q => match m.cell q.blk (q.off + o) with | .byte b => b.toBitVec | _ => 0
  | _ => 0

def blank : State := stateAt p A entry stack [] (List.replicate 7704 0#u64) [] [] [] []

/-- The machine's memory holds all that lies behind the arguments. -/
def start (control : W) (m : Edge.Mem) (args : List Edge.Val) : State where
  reg l := if l ∈ A.control then control else (blank p A entry stack).reg l
  mem a := let k := a.toNat / 2 ^ 33 - 1
    if k ≤ p.data.length then (blank p A entry stack).mem a else byteAt m (args.getD (k - p.data.length - 1) .unset) (a.toNat - (spot p A stack k).toNat)
  rip := (blank p A entry stack).rip

def off : Edge.Val → ℕ | .ptr q => q.off | _ => 0

/-- The memory, and the bytes of the output that changed, come back. -/
noncomputable def back (m : Edge.Mem) (w o : Edge.Val) (μ μ' : Mem) : Edge.Mem :=
  let β := spot p A stack
  let cell (b i : ℕ) (c : Edge.Cell) : Edge.Cell :=
    if Inside w (8 * memoryWords) b i then .byte ⟨μ' (addr β (p.data.length + 2) (i - off w))⟩
    else if Inside o most b i ∧ μ' (addr β (p.data.length + 6) (i - off o)) ≠ μ (addr β (p.data.length + 6) (i - off o)) then .byte ⟨μ' (addr β (p.data.length + 6) (i - off o))⟩ else c
  m.mapIdx fun b x => { x with cells := x.cells.mapIdx (cell b) }

def free (A : Abi) : Bool := A.control.all fun l => !(A.sp :: A.args ++ A.fixed.map (·.1) ++ A.link.toList).contains l

variable {p A entry stack}

theorem has_at {m v k l o} (h : Has m v k l) (ho : o < k) : byteAt m v o = byteOf l o := by
  rcases h with rfl | ⟨q, rfl, -, h⟩
  · omega
  · simp only [byteAt, h o ho]

theorem start_at {control m args k o} (hk : k < 2 ^ 30) (ho : o < 2 ^ 32) : (start p A entry stack control m args).mem (addr (spot p A stack) k o) =
    if k ≤ p.data.length then (blank p A entry stack).mem (addr (spot p A stack) k o) else byteAt m (args.getD (k - p.data.length - 1) .unset) o := by
  obtain ⟨r, _, e, -⟩ := spot_toNat (p := p) (A := A) (stack := stack) k hk
  have a1 : (addr (spot p A stack) k o).toNat = (spot p A stack k).toNat + o := Join.addr_toNat (by omega)
  have a2 : (addr (spot p A stack) k o).toNat / 2 ^ 33 - 1 = k := by omega
  simp only [start, a2]; rw [a1, Nat.add_sub_cancel_left]

theorem lies (μ : Mem) (β b n) : ∃ l, Lies μ β b n l := by
  obtain ⟨l, a, h⟩ := (reads μ β b n).1
  exact ⟨wl l, fun o ho => h o (by omega)⟩

theorem back_shape (m w o μ μ' b) : Edge.Sym.shape (back p A stack m w o μ μ') b = Edge.Sym.shape m b := by
  simp only [Edge.Sym.shape, back, Array.getElem?_mapIdx, Option.map_map]; congr 1; funext x; simp

theorem ok_shape {m m' : Edge.Mem} {q n} (e : Edge.Sym.shape m' q.blk = Edge.Sym.shape m q.blk) (h : m.ok q n 1 = true) : m'.ok q n 1 = true := by
  simp only [Edge.Sym.shape, Edge.Mem.ok] at *
  cases a : m[q.blk]? <;> cases a' : m'[q.blk]? <;> simp_all [Edge.Block.aligned]

theorem back_cell {m : Edge.Mem} {w o μ μ' b i} (x) (hx : m[b]? = some x) (hi : i < x.cells.size) : (back p A stack m w o μ μ').cell b i =
    let β := spot p A stack
    if Inside w (8 * memoryWords) b i then .byte ⟨μ' (addr β (p.data.length + 2) (i - off w))⟩
    else if Inside o most b i ∧ μ' (addr β (p.data.length + 6) (i - off o)) ≠ μ (addr β (p.data.length + 6) (i - off o)) then .byte ⟨μ' (addr β (p.data.length + 6) (i - off o))⟩ else m.cell b i := by
  simp [Edge.Mem.cell, back, Array.getElem?_mapIdx, hx, hi]

theorem back_none {m : Edge.Mem} {w o μ μ' b i} (h : ∀ x, m[b]? = some x → x.cells.size ≤ i) : (back p A stack m w o μ μ').cell b i = m.cell b i := by
  cases e : m[b]? with
  | none => simp [Edge.Mem.cell, back, Array.getElem?_mapIdx, e]
  | some x => have := h x e; simp [Edge.Mem.cell, back, Array.getElem?_mapIdx, e, this]

theorem ok_block {m : Edge.Mem} {q : Edge.Ptr} {n} (h : m.ok q n 1 = true) : ∃ x, m[q.blk]? = some x ∧ q.off + n ≤ x.cells.size := by
  simp only [Edge.Mem.ok, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨x, a, b⟩ := h
  exact ⟨x, a, by omega⟩

theorem entered (h : moderate p A stack) (hc : free A) {control} {x : Handed} {m pr w t a b o} (i : x.In m pr w t a b o) (more) :
    Entered (envAt p A stack) p entry stack ⟨A, spot p A stack, home, A.saved.map (start p A entry stack control #[] []).reg⟩ control x (start p A entry stack control m ([pr, w, t, a, b, o] ++ more)) := by
  obtain ⟨l0, l1, l2, l3, l4, l5⟩ := i.sizes
  have k := Join.called_at (entry := entry) h (prog := []) (m := List.replicate 7704 0#u64) (t := []) (a := []) (b := []) (out := []) (by simp) List.length_replicate (by simp) (by simp) (by simp) (by simp)
  have k' := (Join.called_at (entry := entry) h (prog := .replicate x.prog.length 0#u64) (m := List.replicate 7704 0#u64) (t := .replicate x.tables.length 0#u64) (a := .replicate x.n0 0#u8) (b := .replicate x.n1 0#u8)
    (out := .replicate x.n 0#u8) (by simpa) List.length_replicate (by simpa) (by simpa) (by simpa) (by simpa)).layout
  have dead : (envAt p A stack).code home = none := by
    simp only [moderate, Bool.and_eq_true, decide_eq_true_eq] at h; simp [envAt, home]; omega
  have r := return_at (entry := entry) h [] (List.replicate 7704 0#u64) [] [] [] []
  simp only [moderate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨-, hd⟩, hD⟩, hs⟩, -⟩ := h
  have other (l) (hl : l ∈ A.sp :: A.args ++ A.fixed.map (·.1) ++ A.link.toList) : (start p A entry stack control m ([pr, w, t, a, b, o] ++ more)).reg l = (blank p A entry stack).reg l :=
    if_neg fun q => by simp only [free, Option.mem_def.1 q, Option.all_some, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc; exact hc hl
  have sp := other A.sp (by simp)
  have at' (j v k l) (e : ([pr, w, t, a, b, o] ++ more).getD j .unset = v) (hj : j < 6) (hk : k ≤ 2 ^ 30) (g : Has m v k l) :
      Lies (start p A entry stack control m ([pr, w, t, a, b, o] ++ more)).mem (spot p A stack) (p.data.length + (j + 1)) k l := fun o ho => by
    rw [start_at (by omega) (by omega), if_neg (by omega), show p.data.length + (j + 1) - p.data.length - 1 = j by omega, e, has_at g ho]
  unfold most at *
  refine ⟨fun l _ => layout_mono k' rfl fun r hr => ⟨r, ?_, rfl, rfl, rfl, le_rfl⟩, k.rip, dead, fun j d e o ho => ?_, sp.trans k.sp, fun e he => (other _ ?_).trans (k.args e he),
    fun e he => (other _ ?_).trans (k.fixed e he), ⟨?_, rfl, fun l hl => if_pos hl⟩,
    ⟨at' 0 _ _ _ rfl (by omega) (by omega) i.words.1, at' 1 _ _ _ rfl (by omega) (by decide) i.words.2.1, at' 2 _ _ _ rfl (by omega) (by omega) i.words.2.2⟩,
    at' 3 _ _ _ rfl (by omega) (by omega) i.bytes.1, at' 4 _ _ _ rfl (by omega) (by omega) i.bytes.2.1, at' 5 _ _ _ rfl (by omega) (by omega) i.bytes.2.2⟩
  · simpa only [Handed.call, Call.regions, nl, List.length_map, List.length_replicate] using (List.mem_filter.1 hr).1
  · have := (List.getElem?_eq_some_iff.1 e).1
    have := (hD d (List.mem_of_getElem? e)).2
    rw [start_at (by omega) (by omega), if_pos (by omega)]; exact k.data j d e o ho
  · have := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 he); simp [this]
  · have := List.mem_map_of_mem (f := (·.1)) he; simp only [List.mem_append, this, or_true, true_or]
  · rw [← r]; unfold returnAddress; dsimp only
    split <;> rename_i l
    · exact other _ (by simp [l])
    · rw [sp]
      refine eq_of_bytes _ _ fun j hj => ?_
      have e : (blank p A entry stack).reg A.sp = spot p A stack p.data.length + .ofNat 64 stack := k.sp
      rw [← word_byte _ _ 8 0 j hj (by omega), ← word_byte _ _ 8 0 j hj (by omega)]
      show _ = (blank p A entry stack).mem _
      rw [show (stateAt p A entry stack [] (List.replicate 7704 0#u64) [] [] [] []).reg A.sp = _ from e, e, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (start_at (k := p.data.length) (by omega) (by omega)).trans (if_pos le_rfl)

/-- STATUS: `Loaded` and `Foreign` are consistent, for code of moderate size: at one place for all calls. -/
theorem foreign_met (h : moderate p A stack) (hc : free A) :
    ∃ env, Loaded env p ∧ ∀ entry symbol control, ∃ z Y, ∀ more, Foreign env p entry stack [A] symbol more control (fun _ => z) Y := by
  have hm := h
  simp only [moderate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hm
  obtain ⟨⟨⟨⟨hp, hd⟩, -⟩, hs⟩, -⟩ := hm
  refine ⟨envAt p A stack, fun i ins hi => ?_, fun entry symbol control => ?_⟩
  · have : i < p.code.length := (List.getElem?_eq_some_iff.1 hi).1
    simp [envAt, Nat.mod_eq_of_lt (show i < 18446744073709551616 by omega), hi, BitVec.ofNat_add]
  let Ends (s s' : State) := ∃ n e, Isa.Core.run (envAt p A stack) n (fun _ _ => 0) s = some (s', e) ∧ s'.rip = home
  refine ⟨(A, spot p A stack), fun _ args m =>
    if h : ∃ s', Ends (start p A entry stack control m args) s' then
      some (.int ((h.choose.reg A.status).toNat % 2 ^ 32), back p A stack m (args.getD 1 .unset) (args.getD 5 .unset) (start p A entry stack control m args).mem h.choose.mem) else none,
    fun more x m pr w t a b o i => ⟨List.mem_singleton_self _, _, _, _, fun _ _ => 0, entered h hc i more, fun n s' e hr ret _ _ => ?_⟩⟩
  dsimp only at ret ⊢
  have en := entered (entry := entry) (control := control) h hc i more
  generalize hs0 : start p A entry stack control m ([pr, w, t, a, b, o] ++ more) = s at *
  have ex : ∃ s', Ends s s' := ⟨s', n, e, hr, ret.rip.trans en.kept.1⟩
  have dead : (envAt p A stack).code home = none := by simp [envAt, home]; omega
  obtain ⟨n', e', h1, h2⟩ := ex.choose_spec
  have same : ex.choose = s' := by
    rcases Nat.le_total n n' with le | le <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    · exact stuck hr h1 (by rw [ret.rip, en.kept.1, dead])
    · exact (stuck h1 hr (by rw [h2, dead])).symm
  obtain ⟨mem, hmem⟩ := lies s'.mem (spot p A stack) (p.data.length + 2) (8 * memoryWords)
  obtain ⟨out, hout⟩ := lies s'.mem (spot p A stack) (p.data.length + 6) x.n
  have l5 := i.sizes.2.2.2.2.2
  have few (j) (hj : j < most) (ne : s'.mem (addr (spot p A stack) (p.data.length + 6) j) ≠ s.mem (addr (spot p A stack) (p.data.length + 6) j)) : j < x.n := by
    obtain ⟨y, hy, j', lt, q⟩ := (ret.rest _).resolve_left ne
    have q := congrArg BitVec.toNat q
    unfold most at *
    obtain ⟨_, _, b6, -⟩ := spot_toNat (p := p) (A := A) (stack := stack) (p.data.length + 6) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> dsimp only [memoryWords] at q lt
    · obtain ⟨_, _, b0, -⟩ := spot_toNat (p := p) (A := A) (stack := stack) (p.data.length + 0) (by omega)
      rw [Join.addr_toNat (by omega), Join.addr_toNat (by omega)] at q; omega
    · obtain ⟨_, _, b0, -⟩ := spot_toNat (p := p) (A := A) (stack := stack) (p.data.length + 2) (by omega)
      rw [Join.addr_toNat (by omega), Join.addr_toNat (by omega)] at q; omega
    · rw [Join.addr_toNat (by omega), Join.addr_toNat (by omega)] at q; omega
  refine ⟨back p A stack m w o s.mem s'.mem, mem, out, by simp only [hs0, dif_pos ex, same]; rfl, by simp [back], fun k _ => ⟨back_shape .., fun j out => ?_⟩, ?_, ?_, hmem, hout⟩
  · by_cases c : ∀ y, m[k]? = some y → y.cells.size ≤ j
    · exact back_none c
    push Not at c
    obtain ⟨y, hy, lt⟩ := c
    rw [back_cell y hy lt, if_neg fun q => out (.inl q), if_neg]
    rintro ⟨⟨q, rfl, c1, c2, c3⟩, ne⟩
    have := few _ (by simp only [off]; omega) ne
    exact out (.inr ⟨q, rfl, c1, c2, by simp only [off] at this; omega⟩)
  · rcases i.words.2.1 with z | ⟨q, rfl, ok, -⟩
    · exact .inl z
    obtain ⟨y, hy, le⟩ := ok_block ok
    exact .inr ⟨q, rfl, ok_shape (back_shape ..) ok, fun j hj => by
      rw [back_cell y hy (by omega), if_pos ⟨q, rfl, rfl, by omega, by omega⟩]; simp only [off]; rw [Nat.add_sub_cancel_left, hmem j hj]⟩
  · rcases i.bytes.2.2 with z | ⟨q, rfl, ok, was⟩
    · exact .inl z
    obtain ⟨y, hy, le⟩ := ok_block ok
    refine .inr ⟨q, rfl, ok_shape (back_shape ..) ok, fun j hj => ?_⟩
    rw [back_cell y hy (by omega), if_neg]
    · rw [show q.off + j - off (.ptr q) = j by simp [off]]
      split
      · rw [hout j hj]
      · rename_i c
        have : s'.mem _ = s.mem _ := by_contra fun ne => c ⟨⟨q, rfl, rfl, by omega, by omega⟩, ne⟩
        rw [was j hj, ← hout j hj, this, en.bytes.2.2 j hj]
    · rintro ⟨q', rfl, c1, c2, c3⟩
      rcases i.memory (.ptr q, x.n) (by simp) with z | z | ⟨_, _, e1, e2, z⟩
      · simp [memoryWords] at z
      · dsimp only at z; omega
      · cases e1; cases e2
        simp only [Edge.Ptr.apart, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at z; omega

end NistP.Small.Across
