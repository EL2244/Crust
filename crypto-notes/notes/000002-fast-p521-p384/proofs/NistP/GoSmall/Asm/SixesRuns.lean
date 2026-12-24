import NistP.GoSmall.Asm.SixesFrame
import NistP.GoSmall.Asm.SixesField
/-! # mulWords, sqrWords, addWords and subWords -/
namespace NistP.GoSmall.Asm.Arm.Six
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word Trace
set_option maxRecDepth 10000

def wds (c : ℕ → W) (i : ℕ) : List W := (List.range 6).map fun k => c (i + k)
theorem wds_congr {c c' : ℕ → W} {i} (h : ∀ j, i ≤ j → j < i + 6 → c' j = c j) : wds c' i = wds c i :=
  List.map_congr_left fun k hk => h _ (by omega) (by have := List.mem_range.1 hk; omega)

def Shown.d (g : Shown) := g.ptrs.getD 0 0
def Shown.a (g : Shown) := g.ptrs.getD 1 0
def Shown.b (g : Shown) := g.ptrs.getD 2 0
def Shown.n (g : Shown) := g.nums.getD 0 0
def Shown.per (g : Shown) := g.nums.getD 1 g.n
def Shown.cell (g : Shown) (i : ℕ) : W := g.w + .ofNat 64 (8 * i)

structure Run (w : Way) (fn : ℕ) (g : Shown) (t : Task) : Prop where
  args : g.args = match w with
    | .one => [g.cell g.d, g.cell g.a, .ofNat 64 g.n] | .two => [g.cell g.d, g.cell g.a, g.cell g.b, .ofNat 64 g.n]
    | .round => [g.cell g.d, g.cell g.a, g.cell g.b, .ofNat 64 g.n, .ofNat 64 g.per]
  pos : 0 < g.ptrs.length
  per : 1 ≤ g.per ∧ g.per ≤ g.n ∧ (w ≠ .round → g.per = g.n)
  onA : g.d = g.a ∨ g.d + 6 * g.n ≤ g.a ∨ g.a + 6 * g.n ≤ g.d
  onB : w ≠ .one → g.per = g.n ∧ g.d = g.b ∨ g.d + 6 * g.n ≤ g.b ∨ g.b + 6 * g.per ≤ g.d
  written : ∀ i, i ∈ t.written ↔ g.d ≤ i ∧ i < g.d + 6 * g.n
  lanes : ∀ y ∈ t.lanes, ∀ i ∈ y.1.cells, i ∈ t.written
  srcA : ∀ i, g.a ≤ i → i < g.a + 6 * g.n → i ∈ t.sources
  srcB : w ≠ .one → ∀ i, g.b ≤ i → i < g.b + 6 * g.per → i ∈ t.sources
  made : ∀ c c', (∀ i < g.n, ∀ u v, Residue params384.p (wds c (g.a + 6 * i)) u → (w ≠ .one → Residue params384.p (wds c (g.b + 6 * (i % g.per))) v) →
    Residue params384.p (wds c' (g.d + 6 * i)) (ops fn (u :: if w = Way.one then [] else [v]))) → t.Made params384.p c c'

variable {env : Env} {p : Program} {unit : String} {w : Way} {fn : ℕ} {a : At}

def Shown.regs (g : Shown) (w : Way) (d a b n : W) : List W := match w with
  | .one => [d, a, n] | .two => [d, a, b, n] | .round => [d, a, b, n, g.cell g.b, g.cell (g.b + 6 * g.per)]

/-- At instruction i, with the pointers at element t and k elements done. -/
structure Turn (env : Env) (p : Program) (unit : String) (w : Way) (fn : ℕ) (a : At) (i t k : ℕ) (g : Shown) (x : State × Task) (s : State) : Prop where
  called : Called env p unit a.entry g x
  mid : Mid env p g x (fun i => g.d ≤ i ∧ i < g.d + 6 * k) s
  rip : s.rip = env.sym (.code i)
  regs : w.regs.map ((g.at id).get s) = g.regs w (g.cell (g.d + 6 * t)) (g.cell (g.a + 6 * t)) (g.cell (g.b + 6 * (t % g.per))) (.ofNat 64 (g.n - t))
  done : ∀ i < k, wds (word s.mem g.w) (g.d + 6 * i) = (List.range 6).map (((meaning sixTable).fn fn (wds (word x.1.mem g.w) (g.a + 6 * i) ++
    if w = Way.one then [] else wds (word x.1.mem g.w) (g.b + 6 * (i % g.per)))).getD · 0)

theorem cell_add (g : Shown) (i : ℕ) : Op.eval .add (g.cell i) 48 0 = g.cell (i + 6) := by
  show g.w + _ + .ofNat 64 48 = _; rw [plus]; rfl

theorem turn_ends {F z s s' onA onB} (A : (w.turn a fn onA onB).After env F z s s') (ha : onA → z.o 1 = z.o 0) (hb : onB → z.o 2 = z.o 0) :
    wds (word s'.mem z.w) (z.o 0) = (List.range 6).map ((F.fn fn (wds (word s.mem z.w) (z.o 1) ++ if w = Way.one then [] else wds (word s.mem z.w) (z.o 2))).getD · 0) := by
  have := A.ends (by simp [Way.turn, cells])
  have ins : (w.turn a fn onA onB).ins = (([0, if onA then 0 else 1] ++ if w = Way.one then [] else [if onB then 0 else 2]).eraseDups).flatMap (cells · 0) :=
    (show _ = (w.turn ⟨0, 0, 0⟩ 0 onA onB).ins from rfl).trans (by cases onA <;> cases onB <;> cases w <;> decide +kernel)
  have pr : ∃ l, (w.turn a fn onA onB).program = Seg.calling (w.turn a fn onA onB).ins.length fn l 6 ∧ l.all (· < (w.turn a fn onA onB).ins.length) ∧
      l.map ((w.turn a fn onA onB).ins.getD · (x 0)) = cells (if onA then 0 else 1) 0 ++ if w = Way.one then [] else cells (if onB then 0 else 2) 0 := by
    rw [ins]
    refine ⟨((w.turn ⟨0, 0, 0⟩ 0 onA onB).program.body.flatMap (·.atoms)).map fun | .n i => i | _ => 0, ?_, ?_⟩
    · cases onA <;> cases onB <;> cases w <;> rfl
    · cases onA <;> cases onB <;> cases w <;> decide +kernel
  obtain ⟨l, p1, p2, p3⟩ := pr
  have p2 : ∀ i ∈ l, i < (w.turn a fn onA onB).ins.length := by simpa using p2
  rw [p1, Seg.calling_eval _ _ _ _ _ _ p2, List.map_congr_left (l := l) (g := fun i => z.get s ((w.turn a fn onA onB).ins.getD i (x 0))) fun i hi => by simp [List.getD_eq_getElem?_getD, p2 i hi],
    ← Function.comp_def (z.get s), ← List.map_map, p3] at this
  have c (s : State) (b) : (cells b 0).map (z.get s) = wds (word s.mem z.w) (z.o b) := by simp [cells, wds, Nat.add_comm 2, Where.get]
  rw [show (w.turn a fn onA onB).ends = cells 0 0 from rfl, c, List.map_append, c, apply_ite (List.map _), c] at this
  rw [this]
  cases onA <;> cases onB <;> simp only [if_true, if_false, Bool.false_eq_true, forall_const, List.map_nil, false_imp_iff] at ha hb ⊢ <;> simp only [ha, hb]

def Points (w : Way) (z : Where) (s : State) : Prop :=
  s.reg (A64.xLoc 0) = z.w + .ofNat 64 (8 * z.o 0) ∧ s.reg (A64.xLoc 1) = z.w + .ofNat 64 (8 * z.o 1) ∧ (w ≠ .one → s.reg (A64.xLoc 2) = z.w + .ofNat 64 (8 * z.o 2))
theorem is_ptr (b) {z : Where} {l v} : z.Is env l (.ptr (b + 2) 0#64) v ↔ v = z.w + .ofNat 64 (8 * z.o b) := iff_of_eq (congrArg (v = ·) (BitVec.add_zero _))
theorem turn_given {z : Where} {s l} {onA onB : Bool} (ha : onA → z.o 1 = z.o 0) (hb : onB → z.o 2 = z.o 0) : (∀ e ∈ (w.turn a fn onA onB).given, z.Is env l e.2 (z.get s e.1)) ↔ Points w z s := by
  cases onA <;> cases onB <;> cases w <;> simp only [forall_const, Bool.false_eq_true, false_imp_iff] at ha hb <;> unfold Points <;> (try rw [ha]) <;> (try rw [hb]) <;> simp [Way.turn, is_ptr 0, is_ptr 1, is_ptr 2, Where.get, x]
theorem turn_sees {o : ℕ → ℕ} {onA onB st i} (c : (w.turn a fn onA onB).Sees o st i) : o 0 ≤ i ∧ i < o 0 + 6 ∨ st = false ∧ (o 1 ≤ i ∧ i < o 1 + 6 ∨ w ≠ .one ∧ o 2 ≤ i ∧ i < o 2 + 6) := by
  revert c; cases onA <;> cases onB <;> cases w <;> cases st <;> simp [Seg.Sees, Way.turn, line, List.eraseDups_cons] <;> omega
theorem turn_lies {o : ℕ → ℕ} {onA onB size} (h : o 0 + 6 ≤ size ∧ o 1 + 6 ≤ size ∧ (w ≠ .one → o 2 + 6 ≤ size)) (ha : onA = false → o 0 + 6 ≤ o 1 ∨ o 1 + 6 ≤ o 0)
    (hb : w ≠ .one → onB = false → o 0 + 6 ≤ o 2 ∨ o 2 + 6 ≤ o 0) : (w.turn a fn onA onB).Lies o size := by
  cases onA <;> cases onB <;> cases w <;> simp [Seg.Lies, Way.turn, line, List.eraseDups_cons] at h ha hb ⊢ <;> omega
theorem regs_iff {g : Shown} {o s d a b n} : w.regs.map ((g.at o).get s) = g.regs w d a b n ↔ (s.reg (A64.xLoc 0) = d ∧ s.reg (A64.xLoc 1) = a ∧ (w ≠ .one → s.reg (A64.xLoc 2) = b)) ∧
    s.reg (A64.xLoc 3) = n ∧ (w = .round → s.reg (Loc.v 0 0) = g.cell g.b ∧ s.reg (Loc.v 1 0) = g.cell (g.b + 6 * g.per)) := by
  cases w <;> simp [Way.regs, Shown.regs, Where.get, x, fv, and_assoc]

abbrev gone (n : W) : W := Op.eval .ltu (Op.eval .eqz (Op.eval .sub n 1 0) 0 0) 1 0
theorem again_one (d b n : W) : (total (Way.one.again a).control).fn 0 [d, b, n] = [Op.eval .add d 48 0, Op.eval .add b 48 0, Op.eval .sub n 1 0] ++ [gone n] := by
  simp [total, Way.again, less, op, Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, List.range_succ, gone]
theorem again_two (d b c n : W) : (total (Way.two.again a).control).fn 0 [d, b, c, n] = [Op.eval .add d 48 0, Op.eval .add b 48 0, Op.eval .add c 48 0, Op.eval .sub n 1 0] ++ [gone n] := by
  simp [total, Way.again, less, op, Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, List.range_succ, gone]
theorem again_round (d b c n u v : W) : (total (Way.round.again a).control).fn 0 [d, b, c, n, u, v] = [Op.eval .add d 48 0, Op.eval .add b 48 0,
    Op.eval .mux (Op.eval .sub (Op.eval .add c 48 0) v 0) (Op.eval .add c 48 0) u, Op.eval .sub n 1 0, u, v] ++ [gone n] := by
  simp [total, Way.again, less, op, Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, List.range_succ, gone]
theorem mux_sub (a b c : W) : Op.eval .mux (Op.eval .sub a b 0) a c = if a = b then c else a := by
  simp [Op.eval, BitVec.sub_eq_iff_eq_add]
theorem cell_inj {g : Shown} {i j} (hi : 8 * i < 2 ^ 64) (hj : 8 * j < 2 ^ 64) (e : g.cell i = g.cell j) : i = j := by
  have := congrArg BitVec.toNat ((BitVec.add_right_inj _).1 e)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this; omega

section
variable (hl : Loaded env p) (R : ∀ g x, Called env p unit a.entry g x → Run w fn g x.2)
include R
theorem sz {g x} (C : Called env p unit a.entry g x) : g.d + 6 * g.n ≤ g.size ∧ g.a + 6 * g.n ≤ g.size ∧ (w ≠ .one → g.b + 6 * g.per ≤ g.size) ∧ 8 * g.size < 2 ^ 64 := by
  have r := R g x C; have := r.per; have := C.entry.nowrap; have := C.entry.apart; unfold Apart at this
  have := reach_lt (.inl ((r.written (g.d + 6 * g.n - 1)).2 (by omega))); have := reach_lt (.inr (r.srcA (g.a + 6 * g.n - 1) (by omega) (by omega)))
  rw [C.size] at *
  exact ⟨by omega, by omega, fun c => by have := reach_lt (.inr (r.srcB c (g.b + 6 * g.per - 1) (by omega) (by omega))); omega, by omega⟩

include hl
theorem turn (k : ∀ onA onB, ∃ k, passes p sixTable (w.turn a fn onA onB) k = true) {ι : Type} (γ : ι → Shown) (t : ι → ℕ) : Walk env (fun g => Seen env p (γ g)) (fun g x s => t g < (γ g).n ∧ Turn env p unit w fn a a.turn (t g) (t g) (γ g) x s)
    fun g x s => t g < (γ g).n ∧ Turn env p unit w fn a a.tail (t g) (t g + 1) (γ g) x s := by
  refine Walk.cases (fun g => (decide ((γ g).d = (γ g).a), decide ((γ g).d = (γ g).b ∧ (γ g).per = (γ g).n))) fun (onA, onB) => ?_
  let o (g : ι) (i : ℕ) := if i = 0 then (γ g).d + 6 * t g else if i = 1 then (γ g).a + 6 * t g else (γ g).b + 6 * (t g % (γ g).per)
  have on {g} (e : (decide ((γ g).d = (γ g).a), decide ((γ g).d = (γ g).b ∧ (γ g).per = (γ g).n)) = (onA, onB)) (lt : t g < (γ g).n) : (onA → o g 1 = o g 0) ∧ (onB → o g 2 = o g 0) := by
    cases e; exact ⟨fun c => by simp [o, of_decide_eq_true c], fun c => by have := of_decide_eq_true c; simp [o, this.1, this.2, Nat.mod_eq_of_lt lt]⟩
  refine step hl (k onA onB) inlines (fun g => (γ g).at (o g)) (fun _ => []) ?_ ?_
  · rintro g x s ⟨e, lt, T⟩
    have r := R _ _ T.called; have z := sz R T.called; have := r.per; have := r.onA; have b := r.onB; have := Nat.mod_lt (t g) (show 0 < (γ g).per by omega)
    have md : (γ g).per = (γ g).n → t g % (γ g).per = t g := fun c => Nat.mod_eq_of_lt (c ▸ lt)
    refine ⟨⟨T.mid.ok, T.mid.aligned, rfl, Nat.le_add_left ..⟩, turn_lies ?_ ?_ ?_, T.rip, (turn_given (a := a) (fn := fn) (z := (γ g).at (o g)) (on e lt).1 (on e lt).2).2 (regs_iff.1 T.regs).1, rfl, nofun, fun e c => touches c r.pos fun st i c => ?_⟩
    · exact ⟨by simp only [Shown.at, o]; simp; omega, by simp only [Shown.at, o]; simp; omega, fun c => by have := z.2.2.1 c; simp only [Shown.at, o]; simp; omega⟩
    · rintro rfl; have := of_decide_eq_false (Prod.mk.inj e).1; simp only [Shown.at, o]; simp; omega
    · rintro c rfl; have := of_decide_eq_false (Prod.mk.inj e).2; have := b c; simp only [Shown.at, o]; simp; omega
    · rcases turn_sees c with c | ⟨-, c | c⟩ <;> simp only [o, if_true, if_false, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at c
      exacts [.inl ((r.written i).2 (by omega)), .inr (.inl (r.srcA i (by omega) (by omega))), .inr (.inl (r.srcB c.1 i (by omega) (by omega)))]
  · rintro g x s s' ⟨e, lt, T⟩ A
    have r := R _ _ T.called; have z := sz R T.called; have := r.per; have := r.onA; have b := r.onB; have := Nat.mod_lt (t g) (show 0 < (γ g).per by omega)
    have md : (γ g).per = (γ g).n → t g % (γ g).per = t g := fun c => Nat.mod_eq_of_lt (c ▸ lt)
    have wr (i) (c : (w.turn a fn onA onB).Sees (o g) true i) : (γ g).d + 6 * t g ≤ i ∧ i < (γ g).d + 6 * t g + 6 := (turn_sees c).resolve_right (by simp)
    have en := turn_ends A (on e lt).1 (on e lt).2
    have old {i} (hi : i + 6 ≤ (γ g).size) (c : i + 6 ≤ (γ g).d ∨ (γ g).d + 6 * t g ≤ i) : wds (word s.mem (γ g).w) i = wds (word x.1.mem (γ g).w) i :=
      wds_congr fun j _ _ => T.mid.mem.word T.mid.first (fun _ _ => by show _ < (γ g).size; omega) (by show _ < (γ g).size; omega) (by omega)
    refine ⟨lt, T.called, T.mid.next A rfl (fun l hl => .tail _ (.tail _ (.tail _ hl))) (fun i c => by have := wr i c; omega) fun i c => by omega, A.rip, ?_, fun i hi => ?_⟩
    · have q := (regs_iff.1 T.regs).2
      exact regs_iff.2 ⟨(turn_given (a := a) (fn := fn) (z := (γ g).at (o g)) (on e lt).1 (on e lt).2).1 A.left, (A.kept _ (.head _)).trans q.1,
        fun c => ⟨(A.kept _ (.tail _ (.head _))).trans (q.2 c).1, (A.kept _ (.tail _ (.tail _ (.head _)))).trans (q.2 c).2⟩⟩
    · by_cases c : i < t g
      · rw [← T.done i c]
        exact wds_congr fun j _ _ => A.mem.word T.mid.ok (fun i c => by have := wr i c; show _ < (γ g).size; omega) (by show _ < (γ g).size; omega) fun c => by have := wr j c; omega
      · obtain rfl : i = t g := by omega
        simp only [Shown.at, o, if_true, if_false, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at en
        rw [en, old (by omega) (by omega)]
        split
        · rfl
        · have := z.2.2.1 ‹_›; have := b ‹_›; rw [old (by omega) (by omega)]

theorem again (h1 : ∃ k, passes p sixTable (w.again a) k = true) : Walk env (fun g : Shown × ℕ => Seen env p g.1) (fun g x s => g.2 + 1 < g.1.n ∧ Turn env p unit w fn a a.tail g.2 (g.2 + 1) g.1 x s)
    fun g x s => Turn env p unit w fn a a.turn (g.2 + 1) (g.2 + 1) g.1 x s := by
  have f := fun size => bare (S := w.again a) (o := id) ⟨rfl, rfl⟩ size
  have ev (g : Shown) (t x) (C : Called env p unit a.entry g x) (lt : t + 1 < g.n) : ∃ y ≠ 0, (total (w.again a).control).fn 0 (g.regs w (g.cell (g.d + 6 * t)) (g.cell (g.a + 6 * t)) (g.cell (g.b + 6 * (t % g.per))) (.ofNat 64 (g.n - t))) =
      g.regs w (g.cell (g.d + 6 * (t + 1))) (g.cell (g.a + 6 * (t + 1))) (g.cell (g.b + 6 * ((t + 1) % g.per))) (.ofNat 64 (g.n - (t + 1))) ++ [y] := by
    have z := sz R C; have r := (R _ _ C).per
    obtain ⟨e1, e2⟩ := less_eval (n := g.n - t) (by omega) (by omega)
    refine ⟨_, e2, ?_⟩
    rw [Nat.mul_succ, ← Nat.add_assoc, ← Nat.add_assoc, ← cell_add, ← cell_add, ← Nat.sub_sub, ← e1]
    cases w
    · exact again_one ..
    · rw [r.2.2 nofun, Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt (by omega : t < g.n), Nat.mul_succ, ← Nat.add_assoc, ← cell_add]; exact again_two ..
    · have : g.cell (g.b + 6 * ((t + 1) % g.per)) = Op.eval .mux (Op.eval .sub (Op.eval .add (g.cell (g.b + 6 * (t % g.per))) 48 0) (g.cell (g.b + 6 * g.per)) 0)
          (Op.eval .add (g.cell (g.b + 6 * (t % g.per))) 48 0) (g.cell g.b) := by
        have lt := Nat.mod_lt t (show 0 < g.per by omega)
        have zb := z.2.2.1 nofun
        rw [cell_add, mux_sub, ← Nat.mod_add_mod]
        by_cases c : t % g.per + 1 = g.per
        · rw [if_pos (congrArg _ (by omega)), c, Nat.mod_self]; rfl
        · rw [if_neg fun e => c (by have := cell_inj (by omega) (by omega) e; omega), Nat.mod_eq_of_lt (by omega)]; rfl
      rw [this]; exact again_round ..
  have ln (g : Shown) (d a' b n) : (g.regs w d a' b n).length = (w.again a).outs.length := by cases w <;> rfl
  refine step hl h1 inlines (fun g => g.1.at id) (fun g => g.1.regs w (g.1.cell (g.1.d + 6 * g.2)) (g.1.cell (g.1.a + 6 * g.2)) (g.1.cell (g.1.b + 6 * (g.2 % g.1.per))) (.ofNat 64 (g.1.n - g.2))) ?_ ?_
  · rintro g x s ⟨lt, T⟩
    obtain ⟨y, y0, e⟩ := ev _ _ _ T.called lt
    exact ⟨⟨T.mid.ok, T.mid.aligned, rfl, Nat.le_add_left ..⟩, (f _).1, T.rip, nofun, T.regs, by rw [e, List.drop_left' (ln ..)]; simpa using y0,
      fun e c => touches c (R _ _ T.called).pos fun _ _ c => ((f 0).2 _ _ c).elim⟩
  · rintro g x s s' ⟨lt, T⟩ A
    obtain ⟨y, y0, e⟩ := ev _ _ _ T.called lt
    have z := sz R T.called
    have o := A.outs
    rw [show (w.again a).nums.map _ = _ from T.regs, e, List.take_left' (ln ..)] at o
    refine ⟨T.called, T.mid.next A rfl (fun l hl => hl) (fun i c => ((f 0).2 _ _ c).elim) fun _ c => c, A.rip, o, fun i hi => ?_⟩
    rw [← T.done i hi]
    exact wds_congr fun j _ _ => A.mem.word T.mid.ok (fun i c => ((f 0).2 _ _ c).elim) (by show _ < g.1.size; omega) ((f 0).2 _ _)

theorem start (h0 : ∃ k, passes p sixTable (w.enter a) k = true) : Walk env (Seen env p) (fun g x s => s = x.1 ∧ Called env p unit a.entry g x) (Turn env p unit w fn a a.turn 0 0) := by
  have len (g x) (C : Called env p unit a.entry g x) : g.args.length = (match w with | .one => 3 | .two => 4 | .round => 5) ∧ 0 < g.ptrs.length := ⟨by rw [(R g x C).args]; cases w <;> rfl, (R g x C).pos⟩
  cases w <;> refine (head hl inlines h0 rfl len).mono (fun _ _ _ h => h) fun g x s ⟨C, M, r, o⟩ => ⟨C, ⟨M.first, M.ok, M.aligned, M.mem.mono nofun, M.sp, M.fp, M.lr, M.regs⟩, r, o.trans ?_, nofun⟩ <;>
    rw [(R g x C).args] <;> simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_mod, Nat.sub_zero]
  · simp [Shown.regs, total, Fn.eval, Fn.nodes, Atom.eval, List.range_succ]
  · simp [Shown.regs, total, Fn.eval, Fn.nodes, Atom.eval, List.range_succ]
  · have : g.cell (g.b + 6 * g.per) = Op.eval .add (g.cell g.b) (Op.eval .mul (.ofNat 64 g.per) 48 0) 0 := by
      show _ = g.w + _ + BitVec.ofNat 64 _ * .ofNat 64 48; rw [← BitVec.ofNat_mul, plus]; unfold Shown.cell; congr 2; omega
    rw [Shown.regs, this]; simp [total, op, Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, List.range_succ]
end

theorem runs (hl : Loaded env p) (h : ∀ S ∈ w.segs fn a, ∃ k, passes p sixTable S k = true) (f5 : fn < 5 ∧ arity fn = if w = Way.one then 1 else 2)
    (R : ∀ g x, Called env p unit a.entry g x → Run w fn g x.2) : Walk env (Seen env p) (fun g x s => s = x.1 ∧ Called env p unit a.entry g x) (Ends params384.p) := by
  simp only [Way.segs, List.forall_mem_cons] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, -⟩ := h
  have k (onA onB) : ∃ k, passes p sixTable (w.turn a fn onA onB) k = true := by cases onA <;> cases onB; exacts [h3, h4, h5, h6]
  have w1 : Walk env (fun g : Shown × ℕ => Seen env p g.1) (fun g x s => g.2 < g.1.n - 1 ∧ Turn env p unit w fn a a.turn g.2 g.2 g.1 x s) fun g => Turn env p unit w fn a a.turn (g.2 + 1) (g.2 + 1) g.1 :=
    ((keep (turn hl R k (fun g : Shown × ℕ => g.1) (·.2)) fun g _ => g.2 + 1 < g.1.n).mono (fun _ _ _ h => ⟨Nat.lt_sub_iff_add_lt.1 h.1, Nat.lt_of_lt_of_le h.1 (Nat.sub_le ..), h.2⟩) fun _ _ _ h => ⟨h.1, h.2.2⟩).trans (again hl R h1)
  have w2 := Walk.loop (I := fun t => Turn env p unit w fn a a.turn t t) (fun g => g.n - 1) w1
  have w3 := (turn hl R k (fun g => g) fun g => g.n - 1).mono (P' := fun g => Turn env p unit w fn a a.turn (g.n - 1) (g.n - 1) g) (fun g x _ h => ⟨by have := (R g x h.called).per; omega, h⟩) fun _ _ _ h => h
  refine (((start hl R h0).trans w2).trans w3).trans ((back (unit := unit) (entry := a.entry) (c := A64.xLoc 3) hl inlines h2).mono ?_ fun _ _ _ h => h)
  · rintro g x s ⟨-, T⟩
    have r := R _ _ T.called; have z := sz R T.called; have := r.per; have M := T.mid; have q := T.regs
    rw [show g.n - 1 + 1 = g.n by omega] at M
    refine ⟨T.called, r.pos, ⟨M.first, M.ok, M.aligned, M.mem.mono fun i => (r.written i).2, M.sp, M.fp, M.lr, M.regs⟩, T.rip, ?_, r.made _ _ fun i hi u v hu hv => ?_, fun y hy i hi => by have := (r.written i).1 (r.lanes y hy i hi); omega⟩
    · rw [show g.n - (g.n - 1) = 1 by omega] at q
      exact (regs_iff.1 q).2.1
    · rw [T.done i (by omega)]
      have := ops_ok (xs := wds (word x.1.mem g.w) (g.a + 6 * i) :: if w = Way.one then [] else [wds (word x.1.mem g.w) (g.b + 6 * (i % g.per))]) (vs := u :: if w = Way.one then [] else [v]) f5.1
        (by rw [f5.2]; split <;> rfl) (.cons hu (by split; exacts [.nil, .cons (hv ‹_›) .nil]))
      rwa [List.flatten_cons, apply_ite List.flatten, List.flatten_nil, List.flatten_singleton] at this

end NistP.GoSmall.Asm.Arm.Six
