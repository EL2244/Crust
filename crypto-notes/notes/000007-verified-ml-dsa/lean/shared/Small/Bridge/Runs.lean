import Small.Bridge.Step
/-! What the simulation of runs needs beside single instructions: states of the small machine made from states of the model and back, the
return from a function outside the code, what shows of registers, and the state at which the next such function is entered. -/
namespace Small.Bridge.Sim
open Isa Isa.Core

/-! ### The next state that is not plain -/
section
variable {S : Type} (plain : S → Option S)
inductive Reach : S → S → Prop
  | refl (a) : Reach a a
  | step {a b c} : plain a = some b → Reach b c → Reach a c
theorem Reach.snoc {plain : S → Option S} {a b c} (h : Reach plain a b) (e : plain b = some c) : Reach plain a c := by
  induction h with
  | refl => exact .step e (.refl _)
  | step x _ ih => exact .step x (ih e)
open Classical in
/-- The state at which plain steps from a stop. -/
noncomputable def first (a : S) : S := if h : ∃ b, Reach plain a b ∧ plain b = none then choose h else a
theorem Reach.first {plain : S → Option S} {a b} (h : Reach plain a b) (e : plain b = none) : first plain a = b := by
  have u : ∀ {a b}, Reach plain a b → plain b = none → ∀ c, Reach plain a c → plain c = none → c = b := fun h e => by
    induction h with
    | refl => intro c k n; cases k with
      | refl => rfl
      | step x => rw [e] at x; cases x
    | step x _ ih => intro c k n; cases k with
      | refl => rw [n] at x; cases x
      | step y k => rw [x] at y; cases y; exact ih e c k n
  have w : ∃ b, Reach plain a b ∧ plain b = none := ⟨b, h, e⟩
  rw [Sim.first, dif_pos w]
  exact u h e _ (Classical.choose_spec w).1 (Classical.choose_spec w).2
end

/-! ### Registers -/
/-- The register of the small machine that holds the location l, and the part of its value. -/
def idx (l : Nat) : Nat :=
  if l < 16 then l else if (l - 32) % 8 = 7 then (l - 32) / 8 else if (l - 32) % 8 = 5 then 31 else 32 + (l - 32) / 8
def high (l : Nat) : Bool := 32 ≤ l ∧ (l - 32) % 8 = 1
def cut (l x : Nat) : Nat := if high l then x / 2 ^ 64 else x % 2 ^ 64
/-- The registers of the small machine. -/
def regs (V : View) (ρ : Loc → W) : Array Nat := .ofFn fun r : Fin 64 => V.reg ρ r
/-- What shows of flags and registers, after a comparison of u with v and with the registers r. -/
def seen (V : View) (u v : Nat) (r : List Nat) : List Nat :=
  V.T.seen.map fun l => if l ∈ V.marks then (compared V.borrow u v l).toNat else cut l (r.getD (idx l) 0)
/-- A state of the small machine with n bytes of memory. -/
def abs (V : View) (n : Nat) (σ : Core.State) (done : Nat) (ghost : Core.State) : State :=
  ⟨regs V σ.reg, none, σ.rip.toNat, .ofFn fun a : Fin n => (σ.mem (.ofNat 64 a)).toNat, done, ghost⟩
/-- Registers and a state of the model. -/
def locs (r : Array Nat) : Loc → W := fun l => .ofNat 64 (cut l (rd r (idx l)))
def conc (s : State) : Core.State := ⟨locs s.r, fun a => .ofNat 8 (rd s.mem a.toNat), .ofNat 64 s.ip⟩
/-- What the model shows for the leakage l of the small machine, with the code at the address code and its operations op: l is that of an
instruction (up to 4 words), of a call out (67) or of the return (more); that of an oracle stays. -/
def lifted (V : View) (op : Nat → Option Mop) (code : Nat) (l : List Nat) : List Nat :=
  if l.length > 67 then seen V (l.getD 0 0) (l.getD 1 0) (l.drop 2) ++ l.drop 66
  else if l.length = 67 then l.getD 0 0 :: seen V (l.getD 1 0) (l.getD 2 0) (l.drop 3)
  else if l.length > 4 then l else match l with
    | [] => []
    | ip :: l => ((op (ip - code)).getD (.jump none 0)).shows ip l

/-- The locations on which a register depends. -/
def parts (V : View) (r : Nat) : List Loc := V.T.seen.filter fun l => l ∉ V.marks ∧ idx l = r
/-- How the lists of registers of the two targets fit. -/
structure Fits (T : Target) (V : View) : Prop where
  sp : V.sp = T.sp ∧ T.sp < 32 ∧ ∀ ρ, V.reg ρ T.sp = (ρ V.T.sp).toNat
  fp : T.fp < 32 ∧ ∀ ρ, V.reg ρ T.fp = (ρ V.T.fp).toNat
  res : ∀ (ρ : Loc → W) x, ∀ r < 64, V.reg (fun l => if l = V.T.res then x else ρ l) r = if r = 0 then x.toNat else V.reg ρ r
  up : ∀ (ρ : Loc → W) x, ∀ r < 64, V.reg (fun l => if l = V.T.sp then x else ρ l) r = if r = T.sp then x.toNat else V.reg ρ r
  args : (∀ r ∈ T.args, r < 32) ∧ ∀ ρ, T.args.map (V.reg ρ) = V.T.args.map fun l => (ρ l).toNat
  link : T.pushes = true ∧ V.T.link = none ∧ V.align = 1 ∨
    T.pushes = false ∧ V.align = 16 ∧ ∃ l, V.T.link = some l ∧ idx l = 30 ∧ l ∈ V.T.free ∧ ∀ ρ, V.reg ρ 30 = (ρ l).toNat
  small : ∀ ρ r, V.reg ρ r < 2 ^ (if r < 32 then 64 else 128)
  cuts : ∀ l ∈ V.T.seen, l ∉ V.marks → idx l < 64 ∧ ∀ ρ, cut l (V.reg ρ (idx l)) = (ρ l).toNat
  congr : ∀ ρ ρ' : Loc → W, ∀ r < 64, (∀ l ∈ parts V r, ρ l = ρ' l) → V.reg ρ r = V.reg ρ' r
  held : ∀ r < 64, ∀ l ∈ parts V r, (l ∈ V.T.held ↔ r ∉ T.free) ∧ (l ∈ V.T.sp :: V.T.fp :: V.T.kept ↔ r ∉ T.free ++ T.own) ∧
    (r ∈ 30 :: T.args → l ∈ V.T.link.toList ++ V.T.args)
  back : ∀ l ∈ V.T.held ++ V.T.link.toList ++ V.T.args, l ∈ V.T.seen ∧ l ∉ V.marks ∧ (idx l ∉ T.free ∨ idx l ∈ 30 :: T.args) ∧
    (idx l < 32 ∨ l ∈ V.T.kept)
  tail : ∀ l ∈ V.T.held.tail, idx l ∉ T.sp :: T.free
  zero : ∀ l ∈ V.T.seen, if l ∈ V.marks then l ∈ V.T.free ∧ V.T.link ≠ some l ∧ (compared V.borrow 0 0 l).toNat = if l ∈ V.T.equal then 1 else 0
    else l ∉ V.T.equal ∧ (idx l = T.sp ↔ l = V.T.sp) ∧ (l ∈ V.T.free ↔ idx l ∈ T.free) ∧ (idx l = 30 ↔ V.T.link = some l)
  span : 0 < T.span ∧ T.sp ∉ T.free ++ T.own ∧ V.T.sp ∉ V.T.free

set_option synthInstance.maxSize 999
theorem wide_lt (ρ v) : wide ρ v < 2 ^ 128 := by
  have := (ρ (.v v 0)).isLt; have := (ρ (.v v 1)).isLt; unfold wide; omega
theorem all64 {p : Nat → Prop} (h : ∀ r ∈ List.range 64, p r) : ∀ r < 64, p r := fun r k => h r (List.mem_range.2 k)
theorem cut_lo (l x y : Nat) (hx : x < 2 ^ 64) (h : high l = false) : cut l (x + 2 ^ 64 * y) = x := by simp only [cut, h, Bool.false_eq_true, if_false]; omega
theorem cut_hi (l x y : Nat) (hx : x < 2 ^ 64) (h : high l = true) : cut l (x + 2 ^ 64 * y) = y := by unfold cut; rw [if_pos h]; omega
theorem fitsX : Fits X64.target X64.full := by
  refine ⟨⟨rfl, by decide, fun _ => rfl⟩, ⟨by decide, fun _ => rfl⟩, ?_, ?_, ⟨by decide, fun _ => rfl⟩, ?_, ?_, ?_, ?_, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro ρ x; apply all64; simp only [List.range, List.range.loop, List.forall_mem_cons]; and_intros <;> first | rfl | nofun
  · intro ρ x; apply all64; simp only [List.range, List.range.loop, List.forall_mem_cons]; and_intros <;> first | rfl | nofun
  · exact .inl ⟨rfl, rfl, rfl⟩
  · intro ρ (r : Nat); have := (ρ r).isLt; have := wide_lt ρ (r - 32); simp only [X64.full, X64.view]; (repeat' split) <;> omega
  · have c : ∀ l ∈ X64.full.T.seen, l ∉ X64.full.marks → (∃ v < 16, idx l = v ∧ l = v ∧ high l = false) ∨
      ∃ v < 16, idx l = 32 + v ∧ (l = Loc.v v 0 ∧ high l = false ∨ l = Loc.v v 1 ∧ high l = true) := by decide +kernel
    intro l m k
    rcases c l m k with ⟨v, h, e, z, y⟩ | ⟨v, h, e, ⟨z, y⟩ | ⟨z, y⟩⟩ <;> rw [e] <;> refine ⟨by omega, fun ρ => ?_⟩ <;> simp only [X64.full, X64.view]
    · rw [if_pos h, ← z]; exact cut_lo l _ 0 (ρ l).isLt y
    · rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, wide, ← z]; exact cut_lo _ _ _ (ρ _).isLt y
    · rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, wide, ← z]; exact cut_hi _ _ _ (ρ _).isLt y
  · have c : ∀ r < 64, (r < 16 → r ∈ parts X64.full r) ∧ (32 ≤ r ∧ r < 48 → Loc.v (r - 32) 0 ∈ parts X64.full r ∧ Loc.v (r - 32) 1 ∈ parts X64.full r) := by
      decide +kernel
    intro ρ ρ' r k h
    simp only [X64.full, X64.view, wide]
    split
    · next z => rw [h _ ((c r k).1 z)]
    · split
      · next z => rw [h _ ((c r k).2 z).1, h _ ((c r k).2 z).2]
      · rfl
open Isa.A64 (xLoc spLoc) in
theorem fitsA : Fits A64.target A64.view := by
  refine ⟨⟨rfl, by decide, fun _ => rfl⟩, ⟨by decide, fun _ => rfl⟩, ?_, ?_, ⟨by decide, fun _ => rfl⟩, ?_, ?_, ?_, ?_, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro ρ x; apply all64; simp only [List.range, List.range.loop, List.forall_mem_cons]; and_intros <;> first | rfl | nofun
  · intro ρ x; apply all64; simp only [List.range, List.range.loop, List.forall_mem_cons]; and_intros <;> first | rfl | nofun
  · exact .inr ⟨rfl, rfl, xLoc 30, rfl, by decide, by decide +kernel, fun _ => rfl⟩
  · intro ρ r; have := (ρ (xLoc r)).isLt; have := (ρ spLoc).isLt; have := (ρ (.v (r - 32) 0)).isLt; have := wide_lt ρ (r - 32)
    simp only [A64.view]; (repeat' split) <;> omega
  · have c : ∀ l ∈ A64.view.T.seen, l ∉ A64.view.marks → l = spLoc ∨ (∃ v < 31, idx l = v ∧ v ≠ 18 ∧ l = xLoc v ∧ high l = false) ∨
      ∃ v < 32, idx l = 32 + v ∧ (l = Loc.v v 0 ∧ high l = false ∨ v / 8 ≠ 1 ∧ l = Loc.v v 1 ∧ high l = true) := by decide +kernel
    intro l m k
    rcases c l m k with rfl | ⟨v, h, e, h', z, y⟩ | ⟨v, h, e, ⟨z, y⟩ | ⟨h', z, y⟩⟩
    · exact ⟨by decide, fun ρ => cut_lo _ _ 0 (ρ _).isLt (by decide)⟩
    all_goals rw [e]; refine ⟨by omega, fun ρ => ?_⟩; simp only [A64.view]
    · rw [if_neg h', if_pos h, ← z]; exact cut_lo _ _ 0 (ρ _).isLt y
    all_goals rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left, wide, ← z]
    · split
      · exact cut_lo _ _ 0 (ρ _).isLt y
      · exact cut_lo _ _ _ (ρ _).isLt y
    · rw [if_neg h']; exact cut_hi _ _ _ (ρ _).isLt y
  · have c : ∀ r < 64, (r ≠ 18 → r < 31 → xLoc r ∈ parts A64.view r) ∧ (r = 31 → spLoc ∈ parts A64.view r) ∧
        (32 ≤ r → Loc.v (r - 32) 0 ∈ parts A64.view r ∧ ((r - 32) / 8 ≠ 1 → Loc.v (r - 32) 1 ∈ parts A64.view r)) := by decide +kernel
    intro ρ ρ' r k h
    obtain ⟨c1, c2, c3⟩ := c r k
    simp only [A64.view, wide]
    split; · rfl
    split; · next y z => rw [h _ (c1 y z)]
    split; · next z => rw [h _ (c2 z)]
    split
    · rw [h _ (c3 (by omega)).1]
    · next z => rw [h _ (c3 (by omega)).1, h _ ((c3 (by omega)).2 z)]
theorem _root_.Small.Bridge.Pair.fits {T V} (h : Pair T V) : Fits T V := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact fitsX
  · exact fitsA

/-! ### Related states -/
variable {T : Target} {V : View} {s t : State} {σ : Core.State} {a n : Nat}
theorem rd_ofFn {k : Nat} (f : Fin k → Nat) (i : Nat) : rd (Array.ofFn f) i = if h : i < k then f ⟨i, h⟩ else 0 := by
  unfold rd; by_cases h : i < k <;> simp [Array.getD, h]
theorem rd_regs (ρ) {r} (h : r < 64) : rd (regs V ρ) r = V.reg ρ r := by rw [regs, rd_ofFn, dif_pos h]
theorem rel_abs (hn : n < 2 ^ 64) (al : V.sp < 64 ∧ V.reg σ.reg V.sp % V.align = 0) (d g) : Rel V (abs V n σ d g) σ :=
  ⟨⟨by simp [abs, regs], by simpa [abs] using hn⟩, fun r h => rd_regs _ h, fun a h => by
    have h : a < n := by simpa [abs] using h
    show rd (Array.ofFn _) a % 256 = _
    rw [rd_ofFn, dif_pos h]; exact Nat.mod_eq_of_lt (σ.mem _).isLt, nofun, by
    show rd (regs V _) _ % _ = 0
    rw [rd_regs _ al.1]; exact al.2⟩
theorem load_eq (h : Rel V s σ) (k : a + n ≤ s.mem.size) : load s.mem a n = Machine.load σ.mem a n := by
  unfold Machine.load
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [load, Mem.readNat, h.mem a (by omega), ih (by omega), BitVec.ofNat_add]; rfl
theorem bytes_eq (h : Rel V s σ) (k : a + n ≤ s.mem.size) :
    ((List.range n).map fun j => rd s.mem (a + j) % 256) = Machine.bytes σ.mem a n :=
  List.map_congr_left fun j m => h.mem _ (by have := List.mem_range.1 m; omega)
theorem inside_le {R : Rights} (w : Within R n) {l} (hl : ∀ r ∈ l, r ∈ R.stack :: R.read ++ R.write) {k} (i : inside l a k = true) :
    a + k ≤ n := by
  obtain ⟨r, m, z⟩ := List.any_eq_true.1 i
  have := w r (hl r m)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at z
  omega
theorem seen_eq (f : Fits T V) (h : Rel V s σ) {u v} (e : s.flag = some (u, v)) {x : List Nat} :
    seen V u v (s.r.toList ++ x) = V.T.seen.map (Machine.val σ) := by
  refine List.map_congr_left fun l m => ?_
  split
  · next k => rw [Machine.val, (h.flag u v e).2.2 l k]
  · next k =>
    obtain ⟨p, q⟩ := f.cuts l m k
    have : (s.r.toList ++ x).getD (idx l) 0 = s.reg (idx l) := by
      have z : idx l < s.r.size := h.size.1 ▸ p
      simp [State.reg, rd, Array.getD, z, List.getD_eq_getElem?_getD, List.getElem?_append_left]
    rw [this, h.reg _ p, q]; rfl
theorem rd_mapIdx (x : Array Nat) (f : Nat → Nat → Nat) {i} (h : i < x.size) : rd (x.mapIdx f) i = f i (rd x i) := by
  simp [rd, Array.getD, h]
/-- Registers and memory are taken from the state j of the model, in both machines. -/
theorem junk_rel (f : Fits T V) (h : Rel V s σ) (j : Core.State) (d g) {l : List Nat} {keep : List Loc}
    (hk : ∀ r < 64, ∀ x ∈ parts V r, x ∈ keep ↔ r ∉ l) (hs : T.sp ∉ l) (p : Nat → Prop) [DecidablePred p] (ip : W) :
    let J := abs V s.mem.size j d g
    Rel V { s with r := s.r.mapIdx fun i v => if i ∈ l then rd J.r i % 2 ^ (if i < 32 then 64 else 128) else v,
                   mem := s.mem.mapIdx fun a v => if p a then rd J.mem a else v, flag := J.flag, ghost := J.ghost }
      ⟨fun x => if x ∈ keep then σ.reg x else j.reg x, fun a => if p a.toNat then j.mem a else σ.mem a, ip⟩ := by
  intro J
  have one : ∀ r < 64, rd (s.r.mapIdx fun i v => if i ∈ l then rd J.r i % 2 ^ (if i < 32 then 64 else 128) else v) r =
      if r ∈ l then V.reg j.reg r else s.reg r := fun r k => by
    rw [rd_mapIdx _ _ (h.size.1 ▸ k)]
    split
    · rw [show J.r = regs V j.reg from rfl, rd_regs _ k]; exact Nat.mod_eq_of_lt (f.small ..)
    · rfl
  refine ⟨by simpa using h.size, fun r k => ?_, fun a k => ?_, nofun, ?_⟩
  · refine (one r k).trans ?_
    split
    · next m => exact f.congr _ _ r k fun x y => (if_neg fun z => (hk r k x y).1 z m).symm
    · next m => exact (h.reg r k).trans (f.congr _ _ r k fun x y => (if_pos ((hk r k x y).2 m)).symm)
  · have k : a < s.mem.size := by simpa using k
    have e : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans k h.size.2)
    show rd (s.mem.mapIdx _) a % 256 = BitVec.toNat (if _ then _ else _)
    rw [rd_mapIdx _ _ k, e]
    split
    · show rd (Array.ofFn _) a % 256 = _
      rw [rd_ofFn, dif_pos k]; exact Nat.mod_eq_of_lt (j.mem _).isLt
    · exact h.mem a k
  · have k := f.sp
    refine Eq.trans (congrArg (· % V.align) ((one _ (by omega)).trans (if_neg (k.1 ▸ hs)))) h.align
theorem rd_wr (x : Array Nat) (i v j : Nat) : rd (wr x i v) j = if j = i ∧ i < x.size then v else rd x j := by
  unfold rd wr
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h; by_cases k : i < x.size <;> simp [k]
  · rw [if_neg h, if_neg fun e => h e.1.symm]
/-- The register r, which is the location l, takes the value x. -/
theorem set_rel (h : Rel V s σ) {r l} {x : W} (hr : r < 64) (hl : l ∉ V.marks)
    (e : ∀ q < 64, V.reg (fun y => if y = l then x else σ.reg y) q = if q = r then x.toNat else V.reg σ.reg q)
    (al : V.sp < 64 ∧ (V.sp = r → x.toNat % V.align = 0)) (ip : Nat) (rip : W) :
    Rel V { s.set r x.toNat with ip := ip } ⟨fun y => if y = l then x else σ.reg y, σ.mem, rip⟩ := by
  have one : ∀ q, rd (wr s.r r x.toNat) q = if q = r then x.toNat else s.reg q := fun q => by
    rw [rd_wr, h.size.1]; simp only [hr, and_true]; rfl
  refine ⟨⟨by simpa [State.set, wr] using h.size.1, h.size.2⟩, fun q k => ?_, h.mem, fun a b z => ?_, ?_⟩
  · refine (one q).trans ?_
    rw [e q k, h.reg q k]
  · obtain ⟨p, q, w⟩ := h.flag a b z
    exact ⟨p, q, fun y m => (if_neg fun (c : y = l) => hl (c ▸ m)).trans (w y m)⟩
  · refine (congrArg (· % V.align) (one _)).trans ?_
    split
    · next c => exact al.2 c
    · exact h.align
/-- The bytes y are written from address a on. -/
theorem splice_rel (h : Rel V s σ) {m : Array Nat} {y : List Nat} (sz : m.size = s.mem.size)
    (e : ∀ i < m.size, rd m i = if a ≤ i ∧ i < a + y.length then y.getD (i - a) 0 else rd s.mem i) :
    Rel V { s with mem := m } { σ with mem := Machine.splice σ.mem a y } := by
  refine ⟨⟨h.size.1, sz ▸ h.size.2⟩, h.reg, fun i k => ?_, h.flag, h.align⟩
  have k : i < m.size := k
  have z : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans k (sz ▸ h.size.2))
  show rd m i % 256 = BitVec.toNat (Machine.splice _ _ _ _)
  rw [e i k, Machine.splice, z]
  split
  · rw [BitVec.toNat_ofNat]
  · exact h.mem i (sz ▸ k)

/-! ### What a step leaves alone -/
theorem run_frame {R : Rights} {m : Mop} {f l} (e : m.run R s f = some (t, l)) :
    t.mem.size = s.mem.size ∧ t.ghost = s.ghost ∧ t.done = s.done ∧ l.length ≤ 3 := by
  have st : ∀ (m : Array Nat) a v n, (store m a v n).size = m.size := fun m a v n => by
    induction n generalizing m a v with
    | zero => rfl
    | succ n ih => rw [store, ih]; simp [wr]
  have val : ∀ {b : Src} {s n x}, b.val R s n = some x → x.2.length ≤ 1 := fun {b s n x} h => by
    cases b <;> simp only [Src.val] at h
    · cases h; simp
    · cases h; simp
    · split at h <;> cases h; simp
  have pu : ∀ {s sp k v n x}, pushed R s sp k v n = some x → x.1.mem.size = s.mem.size ∧ x.1.ghost = s.ghost ∧ x.1.done = s.done ∧ x.2.length = 2 :=
    fun h => by simp only [pushed] at h; split at h <;> cases h; exact ⟨st .., rfl, rfl, rfl⟩
  have po : ∀ {s sp k x}, popped R s sp k = some x → x.2.1.mem = s.mem ∧ x.2.1.ghost = s.ghost ∧ x.2.1.done = s.done ∧ x.2.2.length = 1 :=
    fun h => by simp only [popped] at h; split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  have lk : ∀ (op : Alu) w x y, (op.leak w x y).length ≤ 2 := fun op w x y => by cases op <;> simp only [Alu.leak] <;> (try split) <;> simp
  cases m with
  | alu op w d a b =>
    obtain ⟨x, h, e⟩ := Option.bind_eq_some_iff.1 e
    dsimp only at e
    split at e <;> cases e
    have := val h; have := lk op w (s.reg a % 2 ^ w) x.1
    exact ⟨rfl, rfl, rfl, by rw [List.length_append]; omega⟩
  | get | cmp =>
    obtain ⟨x, h, e⟩ := Option.bind_eq_some_iff.1 e
    cases e; have := val h; exact ⟨rfl, rfl, rfl, by omega⟩
  | put => simp only [Mop.run] at e; split at e <;> cases e; exact ⟨st .., rfl, rfl, by simp⟩
  | div2 => simp only [Mop.run] at e; split at e <;> cases e; exact ⟨rfl, rfl, rfl, by simp⟩
  | lea | near | mul2 | movk | dup => cases e; exact ⟨rfl, rfl, rfl, by simp⟩
  | pick =>
    obtain ⟨x, h, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, h', e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨z, -, e⟩ := Option.bind_eq_some_iff.1 e
    cases e; have := val h; have := val h'
    exact ⟨rfl, rfl, rfl, by rw [List.length_append]; omega⟩
  | setb => obtain ⟨z, -, e⟩ := Option.bind_eq_some_iff.1 e; cases e; exact ⟨rfl, rfl, rfl, by simp⟩
  | vec _ _ _ _ b => cases b <;> cases e <;> exact ⟨rfl, rfl, rfl, by simp⟩
  | jump c =>
    cases c
    · cases e; exact ⟨rfl, rfl, rfl, by simp⟩
    · obtain ⟨z, -, e⟩ := Option.bind_eq_some_iff.1 e
      cases e; split <;> exact ⟨rfl, rfl, rfl, by simp⟩
  | push => have := pu e; exact ⟨this.1, this.2.1, this.2.2.1, Nat.le_trans (Nat.le_of_eq this.2.2.2) (by decide)⟩
  | pop =>
    obtain ⟨z, h, e⟩ := Option.bind_eq_some_iff.1 e
    cases e; have := po h; exact ⟨congrArg _ this.1, this.2.1, this.2.2.1, Nat.le_trans (Nat.le_of_eq this.2.2.2) (by decide)⟩
  | call sp b =>
    obtain ⟨x, h, e⟩ := Option.bind_eq_some_iff.1 e
    have := val h
    cases sp
    · cases e; exact ⟨rfl, rfl, rfl, by rw [List.length_append]; simp; omega⟩
    · obtain ⟨y, h', e⟩ := Option.bind_eq_some_iff.1 e
      cases e; have := pu h'; exact ⟨this.1, this.2.1, this.2.2.1, by rw [List.length_append]; omega⟩
  | ret sp =>
    cases sp
    · cases e; exact ⟨rfl, rfl, rfl, by simp⟩
    · obtain ⟨z, h, e⟩ := Option.bind_eq_some_iff.1 e
      cases e; have := po h; exact ⟨congrArg _ this.1, this.2.1, this.2.2.1, Nat.le_trans (Nat.le_of_eq this.2.2.2) (by decide)⟩
/-- No range that is written holds the address i. -/
def Fixed (R : Rights) (i : Nat) : Prop := ∀ r ∈ R.stack :: R.write, i < r.1 ∨ r.1 + r.2 ≤ i
theorem Fixed.out {R : Rights} {i k l} (h : Fixed R i) (hl : ∀ r ∈ l, r ∈ R.stack :: R.write) (e : inside l a k = true) : i < a ∨ a + k ≤ i := by
  obtain ⟨r, m, z⟩ := List.any_eq_true.1 e
  have := h r (hl r m)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at z
  omega
theorem step_mem {U : Machine.Target} {R : Rights} {code u w τ} (e : U.step R code u σ = some (w, τ)) (hw : Within R n) (hn : n < 2 ^ 64)
    {x : W} (h : Fixed R x.toNat) : τ.mem x = σ.mem x := by
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨τ', ev⟩, z, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨_, g, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  show τ'.mem x = _
  have g : R.allow (Machine.val σ U.sp) (Machine.val τ' U.sp) ev = true := by
    unfold guard at g; split at g
    · next c => exact c.2.2.1
    · cases g
  have key : ev.isStore = true → ¬ (x - ev.addr).toNat < ev.size := fun st => by
    have o : ev.size = 0 ∨ ev.addr.toNat + ev.size ≤ n ∧ (x.toNat < ev.addr.toNat ∨ ev.addr.toNat + ev.size ≤ x.toNat) := by
      simp only [Machine.Rights.allow, st] at g
      split at g <;> simp only [decide_eq_true_eq, if_true, true_and] at g
      · have := h.out (by simp) g.2.2
        have := inside_le hw (by simp) g.2.2
        omega
      · exact g.2.imp id fun i => ⟨inside_le hw (fun r m => by simp [m]) i, h.out (fun r m => by simp [m]) i⟩
    rw [BitVec.toNat_sub]; have := x.isLt; have := ev.addr.isLt; omega
  unfold stepM Core.step at z
  split at z; · cases z
  split at z; · cases z
  rename_i μ _
  unfold Micro.step at z
  obtain ⟨-, z⟩ := Option.ite_none_right_eq_some.1 z
  cases z
  cases hμ : μ.acc with
  | none => rfl
  | some y =>
    simp only [hμ] at key ⊢
    split
    · rfl
    · next c => exact if_neg (key (by simpa using c))

end Small.Bridge.Sim
