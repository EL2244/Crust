import NistP.Small.Step.Prims
/-! # fromBytes in one step -/
namespace NistP.Small.Step
open NistP.Edge NistP.Small.Taint
variable {P : Program} {X : Outside} {E : Env}

/-- The state in which the body of F begins. -/
def entered (F : Func) (f : String) (l : List Val) (x : State) : State := ⟨l.toArray ++ Array.replicate (F.vars - F.params) .unset, x.mem, .call f [] :: x.seen⟩
theorem call_eq {f F l} {x : State} (e : P.funcs.lookup f = some F) (h : l.length = F.params ∧ F.params ≤ F.vars) : means.call P X f l x =
    Edge.closing x.mem.size (fun _ => x.vars) (tryCatch (do let _ ← means P X F.body; pure .unset) fun | .ret v => pure v | _ => stuck) (entered F f l x) := by
  rw [means.call]
  simp [e, bind_run, see, need, act_run, h, entered]; rfl

def t64 : Ty := ⟨64, false, true⟩
def gather : Code := .seq (.ite (.bin .lt t64 (.get 2) (.get 1)) .unset .brk) (.set 3 (.bin .or t64 (.get 3) (.bin .shl t64 (.load 1 (.step 1 t64 (.get 0) (.get 2))) (.bin .mul t64 (.get 2) (.num 8)))))
def more : Code := .set 2 (.bin .add t64 (.get 2) (.num 1))
def traces (p : Ptr) : ℕ → ℕ → List Event → List Event
  | 0, _, s => .turn false :: .word 0 :: s
  | k + 1, i, s => traces p k (i + 1) (.word (i * 8) :: .touch p.blk (p.off + i) 1 :: .turn true :: .word 1 :: s)

theorem fit64 {r : ℕ} (h : r < 2 ^ 64) : t64.fit r = some r := by rw [Ty.fit, if_pos (.inl rfl), pat_nat, Nat.mod_eq_of_lt (b := 2 ^ t64.bits) h]
theorem gather_last {p n a m s} : means P X gather ⟨#[.ptr p, .int n, .int n, .int a], m, s⟩ = some (.error .brk, ⟨#[.ptr p, .int n, .int n, .int a], m, .turn false :: .word 0 :: s⟩) := by
  simp [gather, means.eq_def, -bind_pure_comp, bind_run, act_run, pure_run, throw_run, must, see, Option.filter, Val.nat, Val.truth, Op.eval, Op.shows, t64, Ty.val]
theorem more_four {p n i a m s} (h : i + 1 < 2 ^ 64) : means P X more ⟨#[.ptr p, .int n, .int i, .int a], m, s⟩ = some (.ok (.int (i + 1)), ⟨#[.ptr p, .int n, .int (i + 1), .int a], m, s⟩) := by
  have : t64.fit (t64.val i + t64.val 1) = some (i + 1) := by rw [val_plain (.inl rfl), val_plain (.inl rfl)]; exact fit64 h
  simp [more, means.eq_def, -bind_pure_comp, bind_run, act_run, pure_run, must, see, Option.filter, Val.nat, Op.eval, Op.shows, Edge.assign, this]
theorem gather_eq {p : Ptr} {n i a m s} (h : i < n) (h8 : n ≤ 8) (b : p.lo ≤ p.off ∧ p.off + n ≤ p.hi) : means P X gather ⟨#[.ptr p, .int n, .int i, .int a], m, s⟩ =
    if m.ok { p with off := p.off + i } 1 1 = true then match m.cell p.blk (p.off + i) with
      | .byte c => some (.ok (.int (a ||| c.toNat <<< (i * 8))), ⟨#[.ptr p, .int n, .int i, .int (a ||| c.toNat <<< (i * 8))], m, .word (i * 8) :: .touch p.blk (p.off + i) 1 :: .turn true :: .word 1 :: s⟩)
      | _ => none else none := by
  have e1 : ((p.off : Int) + i).toNat = p.off + i := by omega
  have f1 : t64.fit ((i : Int) * 8) = some (i * 8) := fit64 (r := i * 8) (by omega)
  have f3 (c : UInt8) : t64.fit ((c.toNat : Int) * 2 ^ (i * 8)) = some (c.toNat <<< (i * 8)) := by
    have : c.toNat <<< (i * 8) < 2 ^ 64 := by
      rw [Nat.shiftLeft_eq]; have := c.toNat_lt
      calc c.toNat * 2 ^ (i * 8) < 2 ^ 8 * 2 ^ (i * 8) := Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos _)
        _ ≤ 2 ^ 64 := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [← fit64 this, Nat.shiftLeft_eq]; norm_cast
  have v (z : ℕ) : t64.val z = z := val_plain (.inl rfl)
  by_cases o : m.ok { p with off := p.off + i } 1 1 = true <;> cases c : m.cell p.blk (p.off + i) <;>
    simp [gather, means.eq_def, -bind_pure_comp, bind_run, act_run, pure_run, must, see, need, look, fetch, Edge.assign, Option.filter, Val.nat, Val.place, Val.truth,
      Op.eval, Op.shows, v, e1, f1, f3, h, show (p.lo : Int) ≤ p.off + i ∧ (p.off : Int) + i ≤ p.hi by omega, show i * 8 < t64.bits from (by omega : i * 8 < 64), show t64.wraps = true from rfl,
      o, Mem.read, c, decode, number, List.range_succ]

theorem gathers {p : Ptr} {n m} (h8 : n ≤ 8) (b : p.lo ≤ p.off ∧ p.off + n ≤ p.hi) : ∀ k i a s, i + k = n → means P X (.loop gather more) ⟨#[.ptr p, .int n, .int i, .int a], m, s⟩ =
    if ∀ j < k, m.ok { p with off := p.off + (i + j) } 1 1 = true then
      (number (m.read { p with off := p.off + i } k)).map fun z => (.ok .unset, ⟨#[.ptr p, .int n, .int n, .int (a ||| z <<< (i * 8))], m, traces p k i s⟩) else none
  | 0, i, a, s, e => by
    obtain rfl : i = n := e
    rw [means]
    simp [catching, -bind_pure_comp, bind_run, tryCatch_run, pure_run, throw_run, gather_last, Mem.read, number, traces]
  | k + 1, i, a, s, e => by
    have rd : m.read { p with off := p.off + i } (k + 1) = m.cell p.blk (p.off + i) :: m.read { p with off := p.off + (i + 1) } k := by
      simp [Mem.read, List.range_succ_eq_map, Nat.add_assoc, Nat.add_comm 1]
    have all : (∀ j < k + 1, m.ok { p with off := p.off + (i + j) } 1 1 = true) ↔ m.ok { p with off := p.off + i } 1 1 = true ∧ ∀ j < k, m.ok { p with off := p.off + (i + 1 + j) } 1 1 = true :=
      ⟨fun h => ⟨h 0 (by omega), fun j hj => by simpa [Nat.add_assoc, Nat.add_comm 1] using h (j + 1) (by omega)⟩, fun h j hj => by
        cases j <;> [exact h.1; simpa [Nat.add_assoc, Nat.add_comm 1] using h.2 _ (Nat.lt_of_succ_lt_succ hj)]⟩
    rw [means, rd]
    simp only [all, catching, bind_run, tryCatch_run, gather_eq (show i < n by omega) h8 b]
    by_cases o : m.ok { p with off := p.off + i } 1 1 = true <;> simp only [o, if_true, true_and, Bool.false_eq_true, false_and, if_false]
    cases m.cell p.blk (p.off + i) <;> simp only [number, Option.map_none, ite_self]
    rename_i c
    simp only [more_four (show i + 1 < 2 ^ 64 by omega), pure_run, if_true, gathers h8 b k (i + 1) _ _ (by omega), Option.map_map, traces]
    congr 2; funext z
    have : (c.toNat + 256 * z) <<< (i * 8) = c.toNat <<< (i * 8) ||| z <<< ((i + 1) * 8) := by
      rw [Nat.add_comm, show 256 * z = 2 ^ 8 * z from rfl, Nat.two_pow_add_eq_or_of_lt c.toNat_lt, Nat.shiftLeft_or_distrib, Nat.or_comm, Nat.mul_comm (2 ^ 8), ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add]
      congr 2; omega
    simp [this, Nat.or_assoc]

theorem bytes_run {f} {x : State} {p : Ptr} {n} (l : P.funcs.lookup f = some fromBytes) (h8 : n ≤ 8) (b : p.lo ≤ p.off ∧ p.off + n ≤ p.hi) : means.call P X f [.ptr p, .int n] x =
    if ∀ j < n, x.mem.ok { p with off := p.off + j } 1 1 = true then (number (x.mem.read p n)).map fun z => (.ok (.int z), { x with seen := traces p n 0 (.call f [] :: x.seen) }) else none := by
  rw [call_eq l ⟨rfl, by decide⟩]
  have := gathers (P := P) (X := X) (m := x.mem) h8 b n 0 0 (.call f [] :: x.seen) (by omega)
  show Edge.closing _ _ (tryCatch (means P X (.seq (.set 3 (.num 0)) (.seq (.seq (.set 2 (.num 0)) (.loop gather more)) (.ret (.get 3)))) >>= _) _) _ = _
  generalize Code.loop gather more = c at this ⊢
  rw [means, means, means, means, means, means, means, means]
  simp only [Nat.zero_add, Nat.add_zero] at this
  simp [Edge.closing, -bind_pure_comp, bind_run, tryCatch_run, pure_run, act_run, Edge.assign, entered, fromBytes, show Array.replicate 2 Val.unset = #[.unset, .unset] from rfl, this]
  by_cases h : ∀ j < n, x.mem.ok { p with off := p.off + j } 1 1 = true
  · rw [if_pos h, if_pos h]; cases number (x.mem.read p n) <;> simp [means.eq_def, act_run, Option.filter, throw_run, pure_run, Val.outlive, Val.before]
  · rw [if_neg h, if_neg h]; rfl

theorem bytesOf_number : ∀ {l x y z}, Lists .unset l x y → bytesOf l = some z → number x = some z ∧ number y = some z
  | [], [], [], _, _, e => ⟨e, e⟩
  | .known (.byte c) :: l, a :: x, b :: y, z, L, e => by
    simp only [bytesOf, Option.map_eq_some_iff] at e
    obtain ⟨w, e, rfl⟩ := e
    obtain ⟨rfl, rfl⟩ : a = .byte c ∧ b = .byte c := L.2.2 0
    have := bytesOf_number (l := l) (x := x) (y := y) ⟨by simpa using L.1, by simpa using L.2.1, fun i => L.2.2 (i + 1)⟩ e
    simp [number, this]

theorem bytes_ends {f s x y go z} {p : Ptr} {n} (l : P.funcs.lookup f = some fromBytes) (R : Rel E.strict E.nD s x y)
    (e : (bif Nat.blt p.blk s.heap.top && Nat.ble n 8 then bif ((getter p.blk).run s.heap.t).ok p n 1 then sure E (((getter p.blk).run s.heap.t).number p.off n) s go else none else none) = some z) :
    Ends E.strict (After E.strict E.nD go z) (means.call P X f [.ptr p, .int n] x) (means.call P X f [.ptr p, .int n] y) := by
  plainly at e
  split at e <;> [rename_i c; cases e]
  split at e <;> [rename_i o; cases e]
  change sure E ((s.heap.t.get p.blk).number p.off n) s go = _ at e
  have o : (s.heap.t.get p.blk).ok p n 1 = true := o
  have k := ok_iff o
  obtain ⟨r, e1, e2, e⟩ := sure_some e
  have L := R.mem.read c.1 n
  have N : (∀ v, r.toA = .known v → ∃ z, v = .int z ∧ number (x.mem.read p n) = some z ∧ number (y.mem.read p n) = some z) ∧ (r.open = true → x.mem.read p n = y.mem.read p n) := by
    unfold Blk.number at e1; plainly at e1
    split at e1
    · have at' (i) (hi : i < n) : (s.heap.t.get p.blk).cell (p.off + i) = ((s.heap.t.get p.blk).t.get (p.off / 8)).cell (p.off % 8 + i) := by
        rw [Blk.cell_eq, if_pos (by omega), show (p.off + i) / 8 = p.off / 8 by omega, show (p.off + i) % 8 = p.off % 8 + i by omega]
      have same {a : A Cell} (h : ∀ i < n, ((s.heap.t.get p.blk).cell (p.off + i)).open = true) : x.mem.read p n = y.mem.read p n := List.map_congr_left fun j hj => (R.mem.cells _ c.1 _).eq (h j (List.mem_range.1 hj))
      split at e1 <;> rename_i w <;> cases e1
      · rename_i v
        have rd (m : Mem) (h : ∀ i < n, m.cell p.blk (p.off + i) = .byte (UInt8.ofNat (v >>> (8 * (p.off % 8 + i))))) : number (m.read p n) = some (v >>> (8 * (p.off % 8)) % 256 ^ n) := by
          rw [← unle_le, ← number_bytes]; congr 1
          simp only [Mem.read, bytes, le, List.map_map]
          exact List.map_congr_left fun j hj => by rw [h j (List.mem_range.1 hj), Nat.mul_add, Nat.shiftRight_add]; rfl
        have cl (i) (hi : i < n) := R.mem.cells _ c.1 (p.off + i)
        exact ⟨fun _ h => by cases h; exact ⟨_, rfl, rd _ fun i hi => (by have := cl i hi; rw [at' i hi, w] at this; exact this.1), rd _ fun i hi => (by have := cl i hi; rw [at' i hi, w] at this; exact this.2)⟩,
          fun _ => same (a := .pub) fun i hi => by rw [at' i hi, w]; rfl⟩
      · exact ⟨nofun, fun _ => same (a := .pub) fun i hi => by rw [at' i hi, w]; rfl⟩
      · exact ⟨nofun, nofun⟩
    · split at e1 <;> cases e1
      · have := bytesOf_number L ‹_›
        exact ⟨fun _ h => by cases h; exact ⟨_, rfl, this⟩, fun _ => lists_open L (List.all_eq_true.2 fun a ha => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
          have := bytesOf_cell ‹_› i hi
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this; rw [this]; rfl)⟩
      · split <;> [exact ⟨nofun, fun _ => lists_open L ‹_›⟩; exact ⟨nofun, nofun⟩]
  rw [bytes_run l c.2 ⟨k.1, k.2.1⟩, bytes_run l c.2 ⟨k.1, k.2.1⟩]
  have oks (h : E.strict = true) (j) (hj : j < n) := R.mem.ok (p := { p with off := p.off + j }) (n := 1) (al := 1) c.1
    (by unfold Blk.ok; plainly; exact ⟨⟨⟨⟨by omega, by omega⟩, k.2.2.1⟩, Nat.mod_one _⟩, Nat.mod_one _⟩) h
  split <;> [split; exact .inl ⟨by cases h : E.strict <;> [rfl; exact absurd (fun j hj => (oks h j hj).1) ‹_›], .inl rfl⟩] <;>
    [skip; exact .inl ⟨by cases h : E.strict <;> [rfl; exact absurd (fun j hj => (oks h j hj).2) ‹_›], .inr rfl⟩]
  have kn (h : E.strict = true) : (number (x.mem.read p n)).isSome ∧ (number (y.mem.read p n)).isSome := by obtain ⟨v, a⟩ := e2 h; obtain ⟨_, -, b, c⟩ := N.1 v a; simp [b, c]
  rcases a : number (x.mem.read p n) with _ | u
  · exact .inl ⟨by cases h : E.strict <;> simp_all, .inl rfl⟩
  rcases b : number (y.mem.read p n) with _ | w
  · exact .inl ⟨by cases h : E.strict <;> simp_all, .inr rfl⟩
  refine .ok ⟨r, s, e, ?_, R.vars, R.mem, by simp [R.seen]⟩
  cases r
  case pub => rw [N.2 rfl, b] at a; cases a; rfl
  case sec => trivial
  all_goals obtain ⟨_, h, c, d⟩ := N.1 _ rfl; rw [a] at c; rw [b] at d; cases c; cases d; cases h; try exact ⟨rfl, rfl⟩

end NistP.Small.Step
