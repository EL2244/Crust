import NistP.Small.Settle
import NistP.Small.Check.Settle
import NistP.Small.X86.Main
import Mathlib.Data.Nat.ModEq
import Isa.AbiSound
/-! # The premises of a call can be met: instruction i lies at address i, base b at 2^33 (b + 1) -/
namespace NistP.Small.X86.Met
open Isa Isa.Core Isa.X86 Isa.Sym

variable (p : Program) (g : Call) (x : List W)

def spot (b : ℕ) : W := .ofNat 64 (2 ^ 33 * (b + 1))
def envAt : Env := ⟨fun a => (p.code[a.toNat]?).map (·, a + 1), fun | .code i => .ofNat 64 i | .data j => spot j⟩

/-- What word k of base p.data.length + b holds -/
def held (b k : ℕ) : Val := match b with
  | 0 => .inp g.nArg | 1 => .c (.ofNat 64 (g.prog.getD k 0)) | 2 => (g.known.get k).getD (.inp (g.atControl + 1 + k))
  | 3 => .inp (g.tableAt + k) | 4 => .inp (g.in0At + k) | 5 => .inp (g.in1At + k) | _ => .inp (g.atControl + 1 + memoryWords + k)

def content (b o : ℕ) : Byte :=
  if b < p.data.length then byteOf (p.data.getD b default).words o else byteOf [word (envAt p) spot x [] (held g (b - p.data.length) (o / 8))] (o % 8)

/-- Registers that the call does not name hold those of r. -/
def stateAt (r : Loc → W) : State where
  reg l := match l with
    | 4 => spot p.data.length + .ofNat 64 g.stack
    | 7 => spot (p.data.length + 1 + 0) + 0 | 6 => spot (p.data.length + 1 + 1) + 0 | 2 => spot (p.data.length + 1 + 2) + 0
    | 1 => spot (p.data.length + 1 + 3) + 0 | 8 => spot (p.data.length + 1 + 4) + 0 | 9 => spot (p.data.length + 1 + 5) + 0
    | 20 => x.getD g.atControl 0
    | 3 => x.getD (g.nArg + 1 + 0) 0 | 5 => x.getD (g.nArg + 1 + 1) 0 | 12 => x.getD (g.nArg + 1 + 2) 0
    | 13 => x.getD (g.nArg + 1 + 3) 0 | 14 => x.getD (g.nArg + 1 + 4) 0 | 15 => x.getD (g.nArg + 1 + 5) 0
    | l => r l
  mem a := content p g x (a.toNat / 2 ^ 33 - 1) (a.toNat % 2 ^ 33)
  rip := .ofNat 64 g.entry

def moderate : Bool :=
  p.code.length < 2 ^ 32 && p.data.length < 2 ^ 20 && p.data.all (fun d => 2 ^ 33 % d.align == 0 && d.size ≤ 2 ^ 32) &&
    g.stack < 2 ^ 30 && g.stack % 16 == 8 && [8 * g.prog.length, 8 * g.tables, g.in0, g.in1, g.out].all (· ≤ 2 ^ 32)

variable {p g x}

theorem spot_toNat {b} (hb : b < 2 ^ 30) : (spot b).toNat = 2 ^ 33 * (b + 1) := by rw [spot, BitVec.toNat_ofNat]; omega

theorem mem_at (r) {b o} (hb : b < 2 ^ 30) (ho : o < 2 ^ 32) : (stateAt p g x r).mem (addr spot b o) = content p g x b o := by
  have : (addr spot b o).toNat = 2 ^ 33 * (b + 1) + o := by rw [addr, BitVec.toNat_add, spot_toNat hb, BitVec.toNat_ofNat]; omega
  show content p g x ((addr spot b o).toNat / 2 ^ 33 - 1) ((addr spot b o).toNat % 2 ^ 33) = _
  rw [this, show (2 ^ 33 * (b + 1) + o) / 2 ^ 33 - 1 = b by omega, show (2 ^ 33 * (b + 1) + o) % 2 ^ 33 = o by omega]

theorem is_word (env β y) (v : Val) : v.Is env β x y (word env β x y v) := by cases v <;> first | rfl | trivial

theorem loaded (h : moderate p g) : Loaded (envAt p) p := fun i ins hi => by
  simp only [moderate, Bool.and_eq_true, decide_eq_true_eq] at h
  have : i < p.code.length := (List.getElem?_eq_some_iff.1 hi).1
  simp [envAt, Nat.mod_eq_of_lt (show i < 18446744073709551616 by omega), hi, BitVec.ofNat_add]

theorem small (h : moderate p g) {c : Contract} (e : ∀ r ∈ c.regions, r ∈ g.regions sysV p.data.length) {r} (hr : r ∈ c.all p) : r.base < 2 ^ 30 ∧ r.hi ≤ 2 ^ 32 := by
  simp only [moderate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq, List.forall_mem_cons] at h
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨i, d, e, rfl⟩ := dataRegions_mem hr
    exact ⟨by have := (List.getElem?_eq_some_iff.1 e).1; dsimp only; omega, (h.1.1.1.2 d (List.mem_of_getElem? e)).2⟩
  · have hr := e r hr
    simp only [Call.regions, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, memoryWords, show Call.above sysV = 8 from rfl] at hr
    rcases hr.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

theorem layout (h : moderate p g) {c : Contract} (e : ∀ r ∈ c.regions, r ∈ g.regions sysV p.data.length) (a : c.aligns = g.aligns sysV p.data.length) : Layout (envAt p) p c spot := by
  have sm := @small p g h c e
  simp only [moderate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  refine ⟨fun j d e => ⟨rfl, ?_⟩, fun r hr => ?_, fun z hz => ?_, fun r hr q hq _ ne => ?_⟩
  · have := (List.getElem?_eq_some_iff.1 e).1
    rw [spot_toNat (by omega)]
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero (h.1.1.1.2 d (List.mem_of_getElem? e)).1).mul_right _)
  · have := sm hr; rw [spot_toNat this.1]; omega
  · simp only [a, Call.aligns, List.mem_cons, List.not_mem_nil, or_false, show Call.above sysV = 8 from rfl] at hz
    rcases hz with rfl | rfl <;> dsimp only <;> rw [spot_toNat (by omega)] <;> omega
  · have a := sm hr; have b := sm hq; rw [spot_toNat a.1, spot_toNat b.1]; omega

theorem pre (h : moderate p g) {c : Contract} (o : g.opens sysV p.data.length c) (x r) : c.Pre (envAt p) p spot x (stateAt p g x r) := by
  simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at o
  obtain ⟨⟨⟨⟨o1, o2⟩, -⟩, o4⟩, -⟩ := o
  have sm := @small p g h c (fun r hr => o2 ▸ hr)
  simp only [moderate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  have cell (b k) : Place.Is (envAt p) spot (c.all p) x [] (stateAt p g x r) (.cell (p.data.length + b) k, held g b k) := ⟨_, is_word .., fun q hq j hj has => by
    have := sm hq
    obtain ⟨h1, -, h3⟩ := has
    rw [mem_at r (by omega) (by omega), content, ite_eq_right (by omega), Nat.add_sub_cancel_left, show (8 * k + j) / 8 = k by omega, show (8 * k + j) % 8 = j by omega]⟩
  refine ⟨by rw [o1]; rfl, fun j d e o ho => ?_, fun e he => ?_⟩
  · have := (List.getElem?_eq_some_iff.1 e).1
    have := (h.1.1.1.2 d (List.mem_of_getElem? e)).2
    rw [mem_at r (by omega) (by omega), content, ite_eq_left ‹_›, List.getD_eq_getElem?_getD (l := p.data), e]; rfl
  rw [o4] at he
  simp only [Call.pre, Call.cells, List.mem_append, List.mem_cons, List.mem_map] at he
  rcases he with ((((((((((rfl | ⟨a, m, rfl⟩) | ⟨a, m, rfl⟩) | ⟨a, m, rfl⟩) | rfl | ⟨a, m, rfl⟩) | ⟨a, m, rfl⟩) | ⟨k, -, rfl⟩) | ⟨k, -, rfl⟩) | ⟨k, -, rfl⟩) | ⟨k, -, rfl⟩) | ⟨k, -, rfl⟩)
  · rfl
  · simp only [sysV, List.zipIdx, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · cases m
  · cases List.mem_singleton.1 m; rfl
  · exact cell 0 _
  · simp only [sysV, List.zipIdx, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have := cell 1 a.2
    rwa [held, List.getD_eq_getElem?_getD, List.mem_zipIdx_iff_getElem?.1 m] at this
  exacts [cell 2 k, cell 3 k, cell 4 k, cell 5 k, cell 6 k]

/-- STATUS: witness: for all words x and all values of the other registers, a state meets the premises of the call, with and without the bases that may overlap. -/
theorem premises (h : moderate p g) {c : Contract} (o : g.opens sysV p.data.length c) (x r) :
    Loaded (envAt p) p ∧ (∀ l, Layout (envAt p) p { c with regions := apartFrom l c.regions } spot) ∧ Layout (envAt p) p c spot ∧ c.Pre (envAt p) p spot x (stateAt p g x r) := by
  have o' := o
  simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at o'
  exact ⟨loaded h, fun l => layout h (fun r hr => o'.1.1.1.2 ▸ (List.mem_filter.1 hr).1) o'.1.1.2, layout h (fun r hr => o'.1.1.1.2 ▸ hr) o'.1.1.2, pre h o x r⟩

theorem known_val {k v} (h : g.known.get k = some v) : (∃ i, v = .inp i) ∨ ∃ c, v = .c c := by
  have fold {α} (key : α → ℕ) (val : α → Val) : ∀ (l : List α) (t : Trie Val), (l.foldl (fun t e => t.set (key e) (val e)) t).get k = some v → t.get k = some v ∨ ∃ e, val e = v := by
    intro l; induction l with
    | nil => exact fun _ h => .inl h
    | cons a l ih =>
      intro t h
      rcases ih _ h with h | h
      · rw [Trie.get_set] at h; split at h
        · exact .inr ⟨a, by simpa using h⟩
        · exact .inl h
      · exact .inr h
  rcases fold _ _ _ _ h with h | ⟨e, rfl⟩
  · rcases fold _ _ _ _ h with h | ⟨e, rfl⟩
    · simp at h
    · exact .inr ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩

attribute [local irreducible] spot stateAt content

/-- The addresses with out where in0 lies -/
def onto (nD b : ℕ) : W := spot (if b = nD + 6 then nD + 4 else b)

theorem layout_onto (h : moderate p g) {c : Contract} (e : ∀ r ∈ c.regions, r ∈ g.regions sysV p.data.length) (a : c.aligns = g.aligns sysV p.data.length)
    (k : (∀ r ∈ c.regions, r.base ≠ p.data.length + 6) ∨ ∀ r ∈ c.regions, r.base ≠ p.data.length + 4) : Layout (envAt p) p c (onto p.data.length) := by
  have sm := @small p g h c e
  have L := layout h e a
  have nD : p.data.length < 2 ^ 20 := by simp only [moderate, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1.2
  have at' {b} (hb : b < 2 ^ 30) : (onto p.data.length b).toNat = 2 ^ 33 * ((if b = p.data.length + 6 then p.data.length + 4 else b) + 1) := spot_toNat (by split <;> omega)
  have k : (∀ r ∈ c.all p, r.base ≠ p.data.length + 6) ∨ ∀ r ∈ c.all p, r.base ≠ p.data.length + 4 := by
    have d {j} (q : ∀ r ∈ c.regions, r.base ≠ p.data.length + j) : ∀ r ∈ c.all p, r.base ≠ p.data.length + j := fun r hr => by
      rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨i, d, e, rfl⟩ := dataRegions_mem hr
        have := (List.getElem?_eq_some_iff.1 e).1; dsimp only; omega
      · exact q r hr
    exact k.imp d d
  refine ⟨fun j d e => ?_, fun r hr => ?_, fun z hz => ?_, fun r hr q hq _ ne => ?_⟩
  · have := (List.getElem?_eq_some_iff.1 e).1
    rw [onto, ite_eq_right (by omega)]; exact L.data j d e
  · have := sm hr; rw [at' this.1]; split <;> omega
  · have := L.align z hz
    simp only [a, Call.aligns, List.mem_cons, List.not_mem_nil, or_false] at hz
    rw [onto, ite_eq_right (by rcases hz with rfl | rfl <;> dsimp only <;> omega)]; exact this
  · have a := sm hr; have b := sm hq; rw [at' a.1, at' b.1]
    rcases k with k | k <;> have := k r hr <;> have := k q hq <;> split_ifs <;> omega

def stateOn (p : Program) (g : Call) (x : List W) (r : Loc → W) : State :=
  { stateAt p g x r with reg := fun l => if l = 9 then spot (p.data.length + 4) + 0 else (stateAt p g x r).reg l }

theorem mem_on (r) : (stateOn p g x r).mem = (stateAt p g x r).mem := rfl
theorem addr_on {nD b b' o} (e : onto nD b = spot b') : addr (onto nD) b o = addr spot b' o := congrArg (· + BitVec.ofNat 64 o) e

theorem pre_move {env β β' s s'} {c : Contract} (o4 : c.pre = g.pre sysV p.data.length) (P : c.Pre env p β x s) (ne : ∀ b, b ≠ p.data.length + 6 → β' b = β b) (m : s'.mem = s.mem) (ip : s'.rip = s.rip)
    (reg : ∀ l, l ≠ 9 → s'.reg l = s.reg l) (r9 : s'.reg 9 = β' (p.data.length + 6) + 0)
    (out : ∀ k < cellsOf g.out, CellIs β' (c.all p) s'.mem (p.data.length + 6) k (x.getD (g.atControl + 1 + memoryWords + k) 0)) : c.Pre env p β' x s' := by
  refine ⟨ip.trans P.rip, fun j d e o ho => ?_, fun e he => ?_⟩
  · have := (List.getElem?_eq_some_iff.1 e).1
    rw [m, addr, ne j (by omega)]; exact P.data j d e o ho
  have old := P.places e he
  have ptr {l b o} (hl : l ≠ 9) (hb : b ≠ p.data.length + 6) (old : Place.Is env β (c.all p) x [] s (.reg l, .ptr b o)) : Place.Is env β' (c.all p) x [] s' (.reg l, .ptr b o) :=
    (reg l hl).trans (Eq.trans old (congrArg (· + o) (ne b hb).symm))
  have cell {b k v} (hb : b ≠ p.data.length + 6) (hv : ∀ w, v.Is env β x [] w → v.Is env β' x [] w) (old : Place.Is env β (c.all p) x [] s (.cell b k, v)) : Place.Is env β' (c.all p) x [] s' (.cell b k, v) :=
    let ⟨w, a, q⟩ := old
    ⟨w, hv w a, fun z hz j hj has => by rw [m, addr, ne b hb]; exact q z hz j hj has⟩
  rw [o4] at he
  simp only [Call.pre, Call.cells, List.mem_append, List.mem_cons, List.mem_map] at he
  rcases he with ((((((((((rfl | ⟨a, m, rfl⟩) | ⟨a, m, rfl⟩) | ⟨a, m, rfl⟩) | rfl | ⟨a, m, rfl⟩) | ⟨a, m, rfl⟩) | ⟨k, -, rfl⟩) | ⟨k, -, rfl⟩) | ⟨k, -, rfl⟩) | ⟨k, -, rfl⟩) | ⟨k, hk, rfl⟩)
  · exact ptr (by decide) (by omega) old
  · simp only [sysV, List.zipIdx, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl
    iterate 5 exact ptr (by decide) (by omega) old
    exact r9
  · cases m
  · cases List.mem_singleton.1 m; exact (reg _ (by decide)).trans old
  · exact cell (b := p.data.length) (by omega) (fun _ => id) old
  · simp only [sysV, List.zipIdx, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (reg _ (by decide)).trans old
  · exact cell (by omega) (fun _ => id) old
  · refine cell (by omega) (fun w => ?_) old
    cases kn : g.known.get k with
    | none => exact id
    | some v => rcases known_val kn with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact id
  iterate 3 exact cell (by omega) (fun _ => id) old
  exact ⟨_, rfl, out k (List.mem_range.1 hk)⟩

theorem onto_out {nD} : onto nD (nD + 6) = spot (nD + 4) := congrArg spot (ite_eq_left rfl)

/-- STATUS: witness: the premises are also met with out at the address of in0, if the old words of out are those that lie there. -/
theorem premises_onto (h : moderate p g) {c : Contract} (o : g.opens sysV p.data.length c) (x r) (same : ∀ k, k < cellsOf g.out → x.getD (g.atControl + 1 + memoryWords + k) 0 = x.getD (g.in0At + k) 0) :
    Layout (envAt p) p { c with regions := apartFrom [p.data.length + 6] c.regions } (onto p.data.length) ∧
    Layout (envAt p) p { c with regions := apartFrom [p.data.length + 4, p.data.length + 5] c.regions } (onto p.data.length) ∧ c.Pre (envAt p) p (onto p.data.length) x (stateOn p g x r) := by
  have P := pre h o x r
  simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at o
  obtain ⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, -⟩ := o
  have sm := @small p g h c (fun r hr => o2 ▸ hr)
  have nD : p.data.length < 2 ^ 20 := by simp only [moderate, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1.2
  refine ⟨layout_onto h (fun r hr => o2 ▸ (List.mem_filter.1 hr).1) o3 (.inl fun r hr => by simpa using (List.mem_filter.1 hr).2),
    layout_onto h (fun r hr => o2 ▸ (List.mem_filter.1 hr).1) o3 (.inr fun r hr => by have := (List.mem_filter.1 hr).2; simp at this; exact this.1),
    pre_move o4 P (fun b hb => congrArg spot (ite_eq_right hb)) (mem_on r) rfl (fun l hl => ite_eq_right hl) (by rw [onto_out]; simp only [stateOn, ite_true]) fun k hk q hq j hj has => ?_⟩
  have := sm hq
  obtain ⟨h1, -, h3⟩ := has
  rw [same k hk, mem_on, addr_on onto_out, mem_at r (by omega) (by omega), content, ite_eq_right (by omega), Nat.add_sub_cancel_left, show (8 * k + j) / 8 = k by omega, show (8 * k + j) % 8 = j by omega]
  simp only [held, word]

/-! ## What the clauses on clearing say of two calls -/

theorem placeTrie_some : ∀ {l : List Place} {k pl}, (placeTrie l).get k = some pl → pl ∈ l
  | [], _, _, h => by simp [placeTrie] at h
  | a :: l, k, pl, h => by
    simp only [placeTrie, Trie.get_set] at h
    split at h
    · cases h; exact .head _
    · exact .tail _ (placeTrie_some h)

theorem zero_mem {A nD m c} (w : g.wipes A nD m c) {pl} (h : pl ∈ (List.range fieldAt ++ g.memIn).map (Place.cell (nD + 2)) ++ (List.range (m / 8)).map (Place.cell nD)) : (pl, Val.c 0) ∈ c.post := by
  simp only [Call.wipes, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at w
  obtain ⟨e, he, z⟩ := List.mem_filterMap.1 (placeTrie_some (w.2 pl h))
  split at z
  · cases z; rename_i q; exact q ▸ he
  · cases z

theorem known_spec {k v} (h : g.known.get k = some v) : k ∈ g.memIn ∨ k ∈ g.consts.map (·.1) := by
  have fold {α} (key : α → ℕ) (val : α → Val) : ∀ (l : List α) (t : Trie Val), (l.foldl (fun t e => t.set (key e) (val e)) t).get k = some v → t.get k = some v ∨ ∃ e ∈ l, key e = k := by
    intro l; induction l with
    | nil => exact fun _ h => .inl h
    | cons a l ih =>
      intro t h
      rcases ih _ h with h | ⟨e, he, h⟩
      · rw [Trie.get_set] at h; split at h
        · exact .inr ⟨a, by simp, by omega⟩
        · exact .inl h
      · exact .inr ⟨e, by simp [he], h⟩
  rcases fold _ _ _ _ h with h | ⟨e, he, rfl⟩
  · rcases fold _ _ _ _ h with h | ⟨e, he, rfl⟩
    · simp at h
    · exact .inr (List.mem_map_of_mem he)
  · exact .inl (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 he))

theorem lookup_mem {α β} [BEq α] [LawfulBEq α] {l : List (α × β)} {a b} (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨a, _, m, -⟩ := List.lookup_eq_some_iff.1 h
  exact m ▸ List.mem_append_right _ (.head _)

/-- STATUS: what SecretOver says on states.  Two calls at the same addresses and from the same registers, whatever lies in tables, inputs and memory, return, keep to their regions, give results
of which spec holds and show the same trace; they end with the same registers but rax; each byte outside out is the same after both or was changed by neither; slots, given cells and
the margin of the stack are zero. -/
theorem _root_.NistP.Small.SecretOver.two {env margin spec wide} (h : SecretOver env p sysV g margin spec wide) (none : g.memOut = []) (low : ∀ k ∈ g.consts.map (·.1), k < fieldAt) :
    ∃ c, g.opens sysV p.data.length c ∧
    ∀ β x y s t u v, Layout env p { c with regions := apartFrom [p.data.length + 6] c.regions } β → Layout env p { c with regions := apartFrom [p.data.length + 4, p.data.length + 5] c.regions } β →
      c.Pre env p β x s → c.Pre env p β y t → s.reg = t.reg →
      g.pubs.map (x.getD · 0) = g.pubs.map (y.getD · 0) → (∀ i, g.nArg ≤ i ∨ i = g.atControl → x.getD i 0 = y.getD i 0) →
      ∃ n s' t' tr, Isa.Core.run env n u s = some (s', tr) ∧ Isa.Core.run env n v t = some (t', tr) ∧ s'.rip = x.getD g.nArg 0 ∧ (∀ e ∈ tr, Event.Safe β (c.all p) e) ∧
        (∀ e ∈ sysV.saved.zipIdx, s'.reg e.1 = x.getD (g.nArg + 1 + e.2) 0) ∧
        (∃ z, spec x z ∧ ∀ e ∈ (g.outs sysV p.data.length).zipIdx, Place.Is env β (c.all p) x z s' (e.1, .out e.2)) ∧ (∀ l, l ≠ 0 → s'.reg l = t'.reg l) ∧
        (∀ a, s'.mem a = t'.mem a ∨ s'.mem a = s.mem a ∧ t'.mem a = t.mem a ∨ ∃ o, o / 8 < cellsOf g.out ∧ a = addr β (p.data.length + 6) o) ∧
        ∀ pl ∈ (List.range fieldAt ++ g.memIn).map (Place.cell (p.data.length + 2)) ++ (List.range (margin / 8)).map (Place.cell p.data.length), Place.Is env β (c.all p) x [] s' (pl, .c 0) := by
  obtain ⟨c, f, ⟨T, V⟩, o, r, w, -, -, sp⟩ := h
  refine ⟨c, o, fun β x y s t u v L L' P Q e pub same => ?_⟩
  obtain ⟨n, s', r1, p1, safe⟩ := V β x s u L L' P
  obtain ⟨k, t', r2, p2, -⟩ := V β y t v L L' Q
  simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at o
  simp only [Call.returns, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at r
  rw [o.2, ← pub] at r2
  rw [o.2] at r1 safe
  obtain rfl : n = k := by rw [← Abi.run_length r1, ← Abi.run_length r2]
  have tidy := List.all_eq_true.1 (Bool.and_eq_true_iff.1 w).1
  refine ⟨n, s', t', _, r1, r2, ?_, safe, fun e m => p1.places _ (lookup_mem (r.1.1.2 e m)), ⟨_, sp x, fun e m => p1.places _ (lookup_mem (r.2 e m))⟩, fun l hl => ?_, fun a => ?_, fun pl m => ?_⟩
  · have := p1.rip
    rwa [r.1.1.1.1.2] at this
  · by_cases m : ∃ v, (Place.reg l, v) ∈ c.post
    · obtain ⟨v, m⟩ := m
      have a := p1.places _ m
      have b := p2.places _ m
      have z := tidy _ m
      cases v with
      | c _ | ptr _ _ | code _ => exact Eq.trans a (Eq.symm b)
      | any => cases z
      | inp i => exact Eq.trans a ((same i (by simpa using z)).trans (Eq.symm b))
      | low i hi => exact Eq.trans a ((congrArg (lowWith · hi) (same i (.inr (by simpa using z)))).trans (Eq.symm b))
      | out j =>
        simp only [beq_iff_eq, List.getElem?_toArray] at z
        have := List.mem_of_getElem? z
        simp [Call.outs, sysV, hl] at this
    · rw [p1.regs l fun v q => m ⟨v, q⟩, p2.regs l fun v q => m ⟨v, q⟩, e]
  · have listed {q : Region} (hq : q ∈ c.regions) {j v} (has : q.Has q.base j) (ea : a = addr β q.base j) (m : (Place.cell q.base (j / 8), v) ∈ c.post) :
        s'.mem a = t'.mem a ∨ s'.mem a = s.mem a ∧ t'.mem a = t.mem a ∨ ∃ o, o / 8 < cellsOf g.out ∧ a = addr β (p.data.length + 6) o := by
      have byte {μ w} (h : CellIs β (c.all p) μ q.base (j / 8) w) : μ a = byteOf [w] (j % 8) := by
        have := h q (List.mem_append_right _ hq) (j % 8) (Nat.mod_lt _ (by decide)) (by rwa [Nat.div_add_mod])
        rwa [Nat.div_add_mod, ← ea] at this
      have both {v} (m : (Place.cell q.base (j / 8), v) ∈ c.post) (k : ∀ w w', v.Is env β x (f x) w → v.Is env β y (f y) w' → w = w') : s'.mem a = t'.mem a := by
        obtain ⟨w, a1, a2⟩ := p1.places _ m
        obtain ⟨w', b1, b2⟩ := p2.places _ m
        rw [byte a2, byte b2, k w w' a1 b1]
      have z := tidy _ m
      cases v with
      | c _ | ptr _ _ | code _ => exact .inl (both m fun _ _ a b => Eq.trans a (Eq.symm b))
      | any => cases z
      | low i hi => exact .inl (both m fun _ _ a b => Eq.trans a ((congrArg (lowWith · hi) (same i (.inr (by simpa using z)))).trans (Eq.symm b)))
      | out i =>
        simp only [beq_iff_eq, List.getElem?_toArray] at z
        have := List.mem_of_getElem? z
        simp only [Call.outs, none, List.map_nil, List.append_nil, List.mem_cons, reduceCtorEq, false_or, List.mem_map, List.mem_range, Place.cell.injEq] at this
        obtain ⟨k, lt, eb, rfl⟩ := this
        exact .inr (.inr ⟨j, lt, eb ▸ ea⟩)
      | inp i =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Place.cell.injEq] at z
        rcases z with (z | z) | ⟨⟨z1, eb, ek⟩, z2⟩
        · exact .inl (both m fun _ _ a b => Eq.trans a ((same i (.inl z.1)).trans (Eq.symm b)))
        · exact .inl (both m fun _ _ a b => Eq.trans a ((same i (.inr z)).trans (Eq.symm b)))
        cases kn : g.known.get (j / 8) with
        | some v =>
          refine .inl (both (v := .c 0) (zero_mem w (List.mem_append_left _ (eb ▸ List.mem_map_of_mem ?_))) fun _ _ a b => Eq.trans a (Eq.symm b))
          exact List.mem_append.2 ((known_spec kn).symm.imp (fun q => List.mem_range.2 (low _ q)) id)
        | none =>
          have was : (Place.cell q.base (j / 8), Val.inp i) ∈ c.pre := by
            rw [o.1.2]; unfold Call.pre; iterate 4 apply List.mem_append_left
            exact List.mem_append_right _ (List.mem_map.2 ⟨j / 8, List.mem_range.2 (ek ▸ z2), by rw [kn, eb, show g.atControl + 1 + j / 8 = i by omega]; rfl⟩)
          obtain ⟨_, rfl, a1⟩ := p1.places _ m
          obtain ⟨_, rfl, a2⟩ := p2.places _ m
          obtain ⟨_, rfl, b1⟩ := P.places _ was
          obtain ⟨_, rfl, b2⟩ := Q.places _ was
          exact .inr (.inl ⟨(byte a1).trans (byte b1).symm, (byte a2).trans (byte b2).symm⟩)
    rcases p1.mem a with q1 | ⟨q, hq, -, j, has, ea, v, m⟩
    · rcases p2.mem a with q2 | ⟨q, hq, -, j, has, ea, v, m⟩
      · exact .inr (.inl ⟨q1, q2⟩)
      · exact listed hq has ea m
    · exact listed hq has ea m
  · have := p1.places _ (zero_mem w m)
    cases pl <;> exact this

end NistP.Small.X86.Met
