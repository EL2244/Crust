import NistP.GoSmall.Asm.Parts
import NistP.GoSmall.Check.VectorTrios
/-! # scan384 and scan521: the walk -/
namespace NistP.GoSmall.Asm.Arm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Trace
set_option maxHeartbeats 800000
variable {env : Env} {p : Program} {X : Scanning}

/-- The stack pointer, the space, the half of the table, the digits; the first element, the number of groups, and whether to negate. -/
structure Ask where
  (sp w τ δ : W)
  (d G neg : Nat)

namespace Ask
variable (g : Ask)
def room : Room := ⟨g.sp, 0, 80, g.w, 192 + 9 * 680⟩
def pos (L t : Nat) : Nat → Nat ⊕ W
  | 0 => .inl (192 + g.d) | 1 => .inr (g.τ + .ofNat 64 (8 * (4 * L * t))) | _ => .inr g.δ
def target (L i : Nat) : Prop := ∃ k < L, 192 + g.d + 680 * k ≤ i ∧ i < 192 + g.d + 680 * k + 4
def Sees (env : Env) (p : Program) (L : Nat) (e : Event) : Prop :=
  g.room.Sees env p (g.target L) (fun e => e.isStore = false ∧ (Within g.τ (8 * (4 * L * g.G)) e ∨ Within g.δ 8 e)) e

structure Start (env : Env) (p : Program) (L : Nat) (s : State) : Prop where
  ok : g.room.Ok env p s.mem
  sp : s.reg A64.spLoc = g.sp
  al : g.sp.toNat % 16 = 0
  args : [1, 2, 3, 4, 6, 9].map (word s.mem g.sp) = [g.w, .ofNat 64 g.d, g.τ, .ofNat 64 (4 * L * g.G), g.δ, .ofNat 64 g.neg]
  small : (g.d + 4 ≤ 676 ∧ g.neg ≤ 1) ∧ (1 ≤ g.G ∧ g.G ≤ 64) ∧ 1 ≤ L ∧ L ≤ 9
  table : g.τ.toNat + 8 * (4 * L * g.G) ≤ 2 ^ 64 ∧ (g.τ.toNat + 8 * (4 * L * g.G) ≤ g.sp.toNat ∨ g.sp.toNat ≤ g.τ.toNat)
  digits : g.δ.toNat + 8 ≤ 2 ^ 64 ∧ (g.δ.toNat + 8 ≤ g.sp.toNat ∨ g.sp.toNat ≤ g.δ.toNat)

/-- The index of digit j. -/
def index (m : Mem) (j : Nat) : Nat := (word m g.δ 0).toNat >>> (16 * j + 1) % 2 ^ 8
def found (L : Nat) (m : Mem) (t i : Nat) : W := if g.index m (i % 4) / 4 < t then word m g.τ (4 * L * (g.index m (i % 4) / 4) + (4 * (i / 4) + g.index m (i % 4) % 4)) else 0

structure Base (env : Env) (p : Program) (L : Nat) (s0 s : State) (i : Nat) : Prop where
  start : g.Start env p L s0
  rip : s.rip = env.sym (.code i)
  mem : s.mem = s0.mem
  frame : ∀ l ∈ frame, s.reg l = s0.reg l
  x0 : s.reg (A64.xLoc 0) = g.w + .ofNat 64 (8 * (192 + g.d))

/-- With t groups counted, u added, and the pointer at group v. -/
structure Loop (L : Nat) (m : Mem) (t u v : Nat) (s : State) : Prop where
  x2 : s.reg (A64.xLoc 2) = g.τ + .ofNat 64 (8 * (4 * L * v))
  x3 : s.reg (A64.xLoc 3) = g.τ + .ofNat 64 (8 * (4 * L * g.G))
  x5 : s.reg (A64.xLoc 5) = .ofNat 64 g.neg
  one : s.reg (Loc.v 28 0) = bytes 1 ∧ s.reg (Loc.v 28 1) = bytes 1
  word : s.reg (Loc.v 19 0) = word m g.δ 0
  count : (four 24).map s.reg = (List.range 4).map fun j => bytes ((g.index m j / 4 + 256 - t) % 256)
  place : (four 26).map s.reg = (List.range 4).map fun j => wanted (g.index m j % 4)
  sums : (sums L).map s.reg = (List.range (4 * L)).map (g.found L m u)

variable {g} {L t : Nat}
theorem β0 : g.room.bases env p (g.pos L t) (p.data.length + 0) = g.sp := Room.b_low
theorem β1 : g.room.bases env p (g.pos L t) (p.data.length + 1) = g.w + .ofNat 64 (8 * (192 + g.d)) := Room.b_space (i := 0) rfl
theorem β2 : g.room.bases env p (g.pos L t) (p.data.length + 2) = g.τ + .ofNat 64 (8 * (4 * L * t)) := Room.b_other (i := 1) rfl
theorem β3 : g.room.bases env p (g.pos L t) (p.data.length + 3) = g.δ := Room.b_other (i := 2) rfl
end Ask

theorem unwritten {S : Part} {g : Ask} {pos y s s'} (A : S.After env p g.room pos y s s') (n : ∀ r ∈ S.regions, r.w = false) : s'.mem = s.mem := funext fun a => by
  rcases A.mem a with e | ⟨o, ho, -⟩ | ⟨i, ⟨r, hr, w, -⟩, -⟩
  · exact e
  · cases ho
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
    exact absurd (w rfl) (by simp [n q hq])
theorem held {S : Part} {R pos y s s'} (A : S.After env p R pos y s s') {l : List Loc} (h : ∀ a ∈ l, a ∈ S.kept) : l.map s'.reg = l.map s.reg := List.map_congr_left fun a ha => A.kept a (h a ha)
theorem Ask.Base.next {S : Part} {g : Ask} {L s0 s s' i k pos y} (B : g.Base env p L s0 s i) (A : S.After env p g.room pos y s s') (n : ∀ r ∈ S.regions, r.w = false) (e : S.exit = .code k)
    (h : ∀ a ∈ A64.xLoc 0 :: Arm.frame, a ∈ S.kept) : g.Base env p L s0 s' k :=
  ⟨B.start, by have := A.rip; rwa [e] at this, (unwritten A n).trans B.mem, fun l hl => (A.kept l (h l (.tail _ hl))).trans (B.frame l hl), (A.kept _ (h _ (.head _))).trans B.x0⟩
theorem no_memory {S : Part} {g : Ask} {L s0 s i pos} (B : g.Base env p L s0 s i) (n : S.regions = []) :
    (g.room.Ok env p s.mem ∧ g.room.low.toNat % 16 = 0 ∧ (∀ r ∈ S.placed p.data.length, g.room.Fits p.data.length pos r) ∧ g.room.Sep p.data.length pos (S.placed p.data.length)) ∧
      ∀ e, S.Touch env p g.room pos e → g.Sees env p L e := by
  unfold Part.Touch Part.placed; rw [n]
  exact ⟨⟨B.mem ▸ B.start.ok, B.start.al, nofun, nofun⟩, fun e h => h.mono (fun _ ⟨_, h, _⟩ => nomatch h) fun ⟨_, _, h, _⟩ => nomatch h⟩
theorem peek_regs (nD β s) (l : List Loc) : (l.map Place.reg).map (peek nD β s) = l.map s.reg := List.map_map ..
theorem four_of {α} {l : List α} {f : Nat → α} (z : α) (n : l.length = 4) (h : ∀ j < 4, l.getD j z = f j) : l = (List.range 4).map f :=
  List.ext_getElem (by simp [n]) fun j a b => by simpa [List.getD_eq_getElem?_getD, a] using h j (n ▸ a)
theorem at_four {α} (f g : Nat → α) (r : List α) (z : α) {j} (h : j < 4) :
    ((List.range 4).map f ++ (List.range 4).map g ++ r).getD j z = f j ∧ ((List.range 4).map f ++ (List.range 4).map g ++ r).getD (4 + j) z = g j := by
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals exact ⟨rfl, rfl⟩
theorem halves {α} {a b r y : List α} (z : α) (h : a ++ b ++ r = y) (la : a.length = 4) (lb : b.length = 4) {j} (hj : j < 4) : a.getD j z = y.getD j z ∧ b.getD j z = y.getD (4 + j) z := by
  subst h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append, la, lb, hj]

abbrev Legs (env : Env) (p : Program) (L : Nat) := Walk (ι := Ask) (σ := State) env fun g _ => g.Sees env p L
abbrev Turns (env : Env) (p : Program) (L : Nat) := Walk (ι := Ask × Nat) (σ := State) env fun g _ => g.1.Sees env p L

variable (hl : Loaded env p)
include hl

theorem scanHead (h : X.headOk p = true) : Legs env p X.L (fun g s0 s => s = s0 ∧ g.Start env p X.L s0 ∧ s0.rip = env.sym (.code X.entry)) fun g s0 s =>
    g.Base env p X.L s0 s (X.entry + 7) ∧ [2, 3, 4, 5].map (fun i => s.reg (A64.xLoc i)) = [g.τ, g.τ + .ofNat 64 (8 * (4 * X.L * g.G)), g.δ, .ofNat 64 g.neg] := by
  obtain ⟨f, q, -, -, w⟩ := Part.walk hl h (total default)
  rw [Bool.and_eq_true] at q
  refine w Ask.room (·.pos X.L 0) (fun g => [g.w, .ofNat 64 g.d, g.τ, .ofNat 64 (4 * X.L * g.G), g.δ, .ofNat 64 g.neg]) ?_
  clear w
  rintro g _ s ⟨rfl, S, rip⟩ β y
  have e : y = _ := (show y = [1, 2, 3, 4, 6, 9].map (word s.mem g.sp) by simp only [y, β, Scanning.head, List.map, peek, Ask.β0]).trans S.args
  refine ⟨⟨S.ok, S.al, List.forall_mem_singleton.2 (.inl ⟨rfl, .inr ⟨rfl, le_rfl, le_rfl⟩⟩), ?_⟩, rip, List.forall_mem_singleton.2 ?_, by rw [e]; rfl, noAsserts_pre q.1 _ _, fun e h => h.mono ?_ ?_, fun s' A => ?_⟩
  · rintro _ (_ | ⟨_, ⟨⟩⟩) ⟨⟩
  · exact S.sp.trans (by simp only [β, Ask.β0]; exact (BitVec.add_zero _).symm)
  · rintro i ⟨_, _ | ⟨_, ⟨⟩⟩, -, b, k, e, -⟩; dsimp only at e; omega
  · rintro ⟨-, _, _ | ⟨_, ⟨⟩⟩, b, k, e, -⟩; dsimp only at e; omega
  · have o := A.outs
    rw [sameFn_sound (Inlines.nil _) q.2, e, head_eval] at o
    simp only [Scanning.head, List.map, peek, x, List.cons.injEq, and_true] at o
    exact ⟨⟨S, A.rip, unwritten A (by simp [Scanning.head]), A.kept, o.1⟩, by simp [o]⟩

theorem start (h : X.startOk p = true) : Legs env p X.L (fun g s0 s => g.Base env p X.L s0 s (X.entry + 7) ∧
      [2, 3, 4, 5].map (fun i => s.reg (A64.xLoc i)) = [g.τ, g.τ + .ofNat 64 (8 * (4 * X.L * g.G)), g.δ, .ofNat 64 g.neg]) fun g s0 s => g.Base env p X.L s0 s X.loop ∧ g.Loop X.L s0.mem 0 0 0 s := by
  obtain ⟨f, q, wf, len, w⟩ := Part.walk hl h (total default)
  simp only [Bool.and_eq_true, beq_iff_eq] at q
  refine w Ask.room (·.pos X.L 0) (fun _ => []) ?_
  clear w
  rintro g s0 s ⟨B, r⟩ β y
  simp only [List.map, List.cons.injEq, and_true] at r
  have e : y = [word s0.mem g.δ 0] := by simp only [y, β, Scanning.start, List.map, peek, Ask.β3, B.mem]
  have D := B.start.digits
  refine ⟨⟨B.mem ▸ B.start.ok, B.start.al, List.forall_mem_singleton.2 (.inr ⟨2, rfl, .inr ⟨_, rfl, rfl, D.1, D.2⟩⟩), ?_⟩, B.rip, List.forall_mem_singleton.2 ?_, rfl, noAsserts_pre q.1.1.1 _ _, fun e h => h.mono ?_ ?_, fun s' A => ?_⟩
  · rintro _ (_ | ⟨_, ⟨⟩⟩) ⟨⟩
  · exact r.2.2.1.trans (by simp only [β, Ask.β3]; exact (BitVec.add_zero _).symm)
  · rintro i ⟨_, _ | ⟨_, ⟨⟩⟩, -, b, k, e, c, -⟩
    obtain rfl : b = 2 := by dsimp only at e; omega
    cases c
  · rintro ⟨n, _, _ | ⟨_, ⟨⟩⟩, b, k, e, c, o, -, l, a⟩
    obtain rfl : b = 2 := by dsimp only at e; omega
    cases c; exact ⟨n, .inr ⟨o, l, a⟩⟩
  · have o := A.outs
    rw [Scanning.start, List.map_append, peek_regs, List.map_append] at o
    have t (j) (hj : j < 4) := tells_sound (x := y) (total default) wf (show Window.Holds ⟨0, 16 * j + 1, 8, g.index s0.mem j⟩ _ by rw [e]; rfl) (by simp)
      (allBelow_spec (allBelow_spec q.2 j hj) (g.index s0.mem j) (Nat.mod_lt _ (by decide)))
    have k := A.kept
    have lt (j) : g.index s0.mem j < 256 := Nat.mod_lt _ (by decide)
    refine ⟨B.next A (by simp [Scanning.start]) rfl (by simp +contextual [Scanning.start, xs]), (k _ (by simp [Scanning.start, xs])).trans (by simpa using r.1), (k _ (by simp [Scanning.start, xs])).trans r.2.1,
      (k _ (by simp [Scanning.start, xs])).trans r.2.2.2, ⟨A.left _ (.head _), A.left _ (.tail _ (.head _))⟩, ?_, four_of 0 rfl fun j hj => ?_, four_of 0 rfl fun j hj => ?_, ?_⟩
    · have := congrArg (·.getD 8 0) o
      refine Eq.trans this ?_
      have a := q.1.2
      simp only [Fn.eval, List.getD_eq_getElem?_getD, List.getElem?_map] at a ⊢
      cases c : f.outs[8]? <;> rw [c] at a <;> cases a
      exact (f.nodes_in _ y 0 (by omega)).trans (by rw [e]; rfl)
    · rw [(halves 0 o rfl rfl hj).1, show (g.index s0.mem j / 4 + 256 - 0) % 256 = g.index s0.mem j / 4 by have := lt j; omega]; exact t j hj (j, _) (.head _)
    · rw [(halves 0 o rfl rfl hj).2]; exact t j hj (4 + j, _) (.tail _ (.head _))
    · rw [sums, List.map_map]
      exact List.map_congr_left fun i hi => A.left (.reg _, .c 0) (List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem hi)))

theorem index (h : X.indexOk p = true) : Turns env p X.L (fun g s0 s => g.2 < g.1.G ∧ g.1.Base env p X.L s0 s X.loop ∧ g.1.Loop X.L s0.mem g.2 g.2 g.2 s) fun g s0 s =>
    g.2 < g.1.G ∧ g.1.Base env p X.L s0 s (X.loop + 6) ∧ g.1.Loop X.L s0.mem (g.2 + 1) g.2 g.2 s ∧
      (four 30).map s.reg = (List.range 4).map fun j => if g.1.index s0.mem j / 4 = g.2 then wanted (g.1.index s0.mem j % 4) else -1 := by
  obtain ⟨f, q, wf, len, w⟩ := Part.walk hl h (total default)
  simp only [Bool.and_eq_true, beq_iff_eq] at q
  refine w (·.1.room) (·.1.pos X.L 0) (fun _ => []) ?_
  clear w
  rintro ⟨g, n⟩ s0 s ⟨lt, B, I⟩ β y
  dsimp only at *
  have e : y = (List.range 4).map (fun j => bytes ((g.index s0.mem j / 4 + 256 - n) % 256)) ++ (List.range 4).map (fun j => wanted (g.index s0.mem j % 4)) ++ [] := by rw [List.append_nil, ← I.count, ← I.place, ← List.map_append]; exact peek_regs ..
  have G := B.start.small
  refine ⟨(no_memory B rfl).1, B.rip, List.forall_mem_cons.2 ⟨I.one.1, List.forall_mem_singleton.2 I.one.2⟩, rfl, noAsserts_pre q.1.1 _ _, (no_memory B rfl).2, fun s' A => ?_⟩
  have o := A.outs
  rw [Scanning.index, peek_regs, List.map_append, ← List.append_nil (_ ++ _)] at o
  have b (j) : g.index s0.mem j < 256 := Nat.mod_lt _ (by decide)
  have t (j) (hj : j < 4) := tells_sound (x := y) (total default) wf (plain_window _) (fun i k h => by
      have a := at_four (fun j => bytes ((g.index s0.mem j / 4 + 256 - n) % 256)) (fun j => wanted (g.index s0.mem j % 4)) [] 0 hj
      have := b j
      rw [Trie.get_set, Trie.get_set] at h
      split at h
      · cases h; subst_vars; exact ⟨by omega, by rw [e, a.2]; exact congrArg wanted (by omega)⟩
      split at h
      · cases h; subst_vars; exact ⟨by omega, by rw [e, a.1]; exact congrArg bytes (by omega)⟩
      · simp at h) (allBelow_spec (allBelow_spec q.2 j hj) (4 * ((g.index s0.mem j / 4 + 256 - n) % 256) + g.index s0.mem j % 4) (by omega))
  have k := A.kept
  refine ⟨lt, B.next A nofun rfl (by simp +contextual [Scanning.index, xs]), ⟨(k _ (by simp [Scanning.index, xs])).trans I.x2, (k _ (by simp [Scanning.index, xs])).trans I.x3, (k _ (by simp [Scanning.index, xs])).trans I.x5,
    ⟨(k _ (by simp [Scanning.index])).trans I.one.1, (k _ (by simp [Scanning.index])).trans I.one.2⟩, (k _ (by simp [Scanning.index])).trans I.word, four_of 0 rfl fun j hj => ?_,
    (held A (by simp +contextual [Scanning.index])).trans I.place, (held A (by simp +contextual [Scanning.index])).trans I.sums⟩, four_of 0 rfl fun j hj => ?_⟩ <;> have := b j
  · rw [(halves 0 o rfl rfl hj).2]; exact (t j hj (4 + j, _) (.tail _ (.head _))).trans (congrArg bytes (by omega))
  · rw [(halves 0 o rfl rfl hj).1]
    exact (t j hj (j, _) (.head _)).trans (if_congr (by omega) (congrArg wanted (by omega)) rfl)

theorem group (h : X.groupOk p = true) : Turns env p X.L (fun g s0 s => g.2 < g.1.G ∧ g.1.Base env p X.L s0 s (X.loop + 6) ∧ g.1.Loop X.L s0.mem (g.2 + 1) g.2 g.2 s ∧
      (four 30).map s.reg = (List.range 4).map fun j => if g.1.index s0.mem j / 4 = g.2 then wanted (g.1.index s0.mem j % 4) else -1) fun g s0 s =>
    g.2 < g.1.G ∧ g.1.Base env p X.L s0 s (X.loop + 6 + 5 * X.L) ∧ g.1.Loop X.L s0.mem (g.2 + 1) (g.2 + 1) (g.2 + 1) s := by
  rw [Scanning.groupOk, Bool.and_eq_true] at h
  obtain ⟨f, q, -, -, w⟩ := Part.walk hl h.2 (total default)
  have na : noAsserts X.pick = true := by have := h.1; simp only [pickOk, Bool.and_eq_true] at this; exact this.1.1.1.1
  refine w (·.1.room) (fun g => g.1.pos X.L g.2) (fun _ => []) ?_
  clear w
  rintro ⟨g, n⟩ s0 s ⟨lt, B, I, J⟩ β y
  dsimp only at *
  have T := B.start.table; have G := B.start.small
  have m : 4 * X.L * n + 4 * X.L ≤ 4 * X.L * g.G := Seg.plane_lt lt
  have nat : (g.τ + .ofNat 64 (8 * (4 * X.L * n))).toNat = g.τ.toNat + 8 * (4 * X.L * n) := toNat_plus (by omega)
  have e : y = (List.range (4 * X.L)).map (g.found X.L s0.mem n) ++ (List.range 4).map (fun j => if g.index s0.mem j / 4 = n then wanted (g.index s0.mem j % 4) else -1) ++
      (List.range (4 * X.L)).map fun i => word s0.mem g.τ (4 * X.L * n + i) := by
    simp only [y, Scanning.group, List.map_append, peek_regs, I.sums, J, List.map_map, Function.comp_def, peek, β, Ask.β2, word_plus, B.mem]
  refine ⟨⟨B.mem ▸ B.start.ok, B.start.al, List.forall_mem_singleton.2 (.inr ⟨1, rfl, .inr ⟨_, rfl, rfl, by dsimp only; omega, by simp only [Ask.room]; omega⟩⟩), ?_⟩, B.rip, List.forall_mem_singleton.2 ?_, rfl,
    (applied_eval na q _ _).1, fun e h => h.mono ?_ ?_, fun s' A => ?_⟩
  · rintro _ (_ | ⟨_, ⟨⟩⟩) ⟨⟩
  · exact I.x2.trans (by simp only [β, Ask.β2]; exact (BitVec.add_zero _).symm)
  · rintro i ⟨_, _ | ⟨_, ⟨⟩⟩, -, b, k, e, c, -⟩
    obtain rfl : b = 1 := by dsimp only at e; omega
    cases c
  · rintro ⟨n, _, _ | ⟨_, ⟨⟩⟩, b, k, e, c, o, -, l, a⟩
    obtain rfl : b = 1 := by dsimp only at e; omega
    cases c; exact ⟨n, .inl ⟨_, by dsimp only at l; omega, a.trans (plus ..)⟩⟩
  have k := A.kept
  refine ⟨lt, B.next A (by simp [Scanning.group]) rfl (by simp +contextual [Scanning.group, xs]), ?_, (k _ (by simp [Scanning.group, xs])).trans I.x3, (k _ (by simp [Scanning.group, xs])).trans I.x5,
    ⟨(k _ (by simp [Scanning.group])).trans I.one.1, (k _ (by simp [Scanning.group])).trans I.one.2⟩, (k _ (by simp [Scanning.group])).trans I.word,
    (held A (by simp +contextual [Scanning.group])).trans I.count, (held A (by simp +contextual [Scanning.group])).trans I.place, ?_⟩
  · refine (A.left _ (.head _)).trans ?_
    rw [Ask.β2, plus]; congr 2; rw [Nat.mul_succ]; omega
  · refine (peek_regs ..).symm.trans (A.outs.trans ((applied_eval na q _ _).2.trans ?_))
    rw [picks, List.map_map]
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    have j4 : i % 4 < 4 := Nat.mod_lt _ (by decide)
    have : (i :: (4 * X.L + i % 4) :: (List.range 4).map (4 * X.L + 4 + 4 * (i / 4) + ·)).map (y.getD · 0) = g.found X.L s0.mem n i ::
        (if g.index s0.mem (i % 4) / 4 = n then wanted (g.index s0.mem (i % 4) % 4) else -1) :: (List.range 4).map fun r => word s0.mem g.τ (4 * X.L * n + (4 * (i / 4) + r)) := by
      simp only [List.map_cons, List.map_map, e, List.getD_eq_getElem?_getD, List.append_assoc]
      congr 1
      · simp [List.getElem?_append_left, hi]
      congr 1
      · rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simpa using j4)]; simp [j4]
      · refine List.map_congr_left fun r hr => ?_
        have := List.mem_range.1 hr
        rw [Function.comp, List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
        simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range, Option.getD_some]
        congr 2; omega
    rw [Function.comp, this]
    unfold Ask.found
    by_cases c : g.index s0.mem (i % 4) / 4 = n
    · rw [if_pos c, (pick_sound h.1 _ _).2 _ (Nat.mod_lt _ (by decide)), if_neg (by omega), if_pos (by omega), c]; simp
    · rw [if_neg c, (pick_sound h.1 _ _).1]; exact if_congr (by omega) rfl rfl

theorem jump {b} (h : X.jumpOk p b = true) : Turns env p X.L (fun g s0 s => decide (g.2 + 1 < g.1.G) = b ∧ g.2 < g.1.G ∧ g.1.Base env p X.L s0 s (X.loop + 6 + 5 * X.L) ∧ g.1.Loop X.L s0.mem (g.2 + 1) (g.2 + 1) (g.2 + 1) s)
    fun g s0 s => g.1.Base env p X.L s0 s (if g.2 + 1 < g.1.G then X.loop else X.loop + 8 + 5 * X.L) ∧ g.1.Loop X.L s0.mem (g.2 + 1) (g.2 + 1) (g.2 + 1) s := by
  obtain ⟨f, q, -, -, w⟩ := Part.walk hl h (total default)
  rw [Bool.and_eq_true] at q
  refine w (·.1.room) (·.1.pos X.L 0) (fun g => [g.1.τ + .ofNat 64 (8 * (4 * X.L * (g.2 + 1))), g.1.τ + .ofNat 64 (8 * (4 * X.L * g.1.G))]) ?_
  clear w
  rintro ⟨g, n⟩ s0 s ⟨hb, lt, B, I⟩ β y
  dsimp only at hb lt B I
  have e : y = [g.τ + .ofNat 64 (8 * (4 * X.L * (n + 1))), g.τ + .ofNat 64 (8 * (4 * X.L * g.G))] := by rw [← I.x2, ← I.x3]; rfl
  refine ⟨(no_memory B rfl).1, B.rip, nofun, by rw [e]; rfl, fun a ha => ?_, (no_memory B rfl).2, fun s' A => ?_⟩
  · cases a <;> try trivial
    rename_i a
    have o := sameFn_sound (Inlines.nil (total default)) q.2 y
    rw [Fn.eval, Seg.nodes_opened, e, differ_eval, ← e] at o
    have m : a.eval (f.nodes (total default).fn y) ∈ (Seg.opened f (Seg.asserts f)).outs.map (·.eval (f.nodes (total default).fn y)) := List.mem_map_of_mem (List.mem_filterMap.2 ⟨_, ha, rfl⟩)
    rw [o] at m
    have G := B.start.small
    have : g.τ + .ofNat 64 (8 * (4 * X.L * (n + 1))) = g.τ + .ofNat 64 (8 * (4 * X.L * g.G)) ↔ ¬ n + 1 < g.G := by
      rw [BitVec.add_right_inj, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have a : 4 * X.L * g.G ≤ 36 * 64 := Nat.mul_le_mul (by omega) G.2.1.2
      have b : 4 * X.L * (n + 1) ≤ 4 * X.L * g.G := Nat.mul_le_mul_left _ lt
      refine ⟨fun h l => ?_, fun h => by rw [show n + 1 = g.G by omega]⟩
      have : 4 * X.L * (n + 1) + 4 * X.L ≤ 4 * X.L * g.G := Seg.plane_lt l
      omega
    rw [Stmt.Ok, List.mem_singleton.1 m]
    rw [← hb]
    by_cases c : n + 1 < g.G <;> simp [c, this]
  · have k := A.kept
    exact ⟨B.next A nofun (by simp [Scanning.jump, ← hb]) (by simp +contextual [Scanning.jump, xs]), (k _ (by simp [Scanning.jump, xs])).trans I.x2, (k _ (by simp [Scanning.jump, xs])).trans I.x3, (k _ (by simp [Scanning.jump, xs])).trans I.x5,
      ⟨(k _ (by simp [Scanning.jump])).trans I.one.1, (k _ (by simp [Scanning.jump])).trans I.one.2⟩, (k _ (by simp [Scanning.jump])).trans I.word,
      (held A (by simp +contextual [Scanning.jump])).trans I.count, (held A (by simp +contextual [Scanning.jump])).trans I.place, (held A (by simp +contextual [Scanning.jump])).trans I.sums⟩

omit hl in
def Ask.odd (g : Ask) (m : Mem) (j : Nat) : Prop := g.neg = 1 ∧ (word m g.δ 0).toNat >>> (16 * j) % 2 ^ 1 = 1
omit hl in
instance (g : Ask) (m j) : Decidable (g.odd m j) := by unfold Ask.odd; infer_instance

theorem masks {n} (h : X.masksOk p n = true) : Legs env p X.L (fun g s0 s => g.neg = n ∧ g.Base env p X.L s0 s (X.loop + 8 + 5 * X.L) ∧ g.Loop X.L s0.mem g.G g.G g.G s) fun g s0 s =>
    g.Base env p X.L s0 s (X.loop + 14 + 5 * X.L) ∧ (sums X.L).map s.reg = (List.range (4 * X.L)).map (g.found X.L s0.mem g.G) ∧ (four 20).map s.reg = (List.range 4).map fun j => if g.odd s0.mem j then -1 else 0 := by
  obtain ⟨f, q, wf, len, w⟩ := Part.walk hl h (total default)
  simp only [Bool.and_eq_true, beq_iff_eq] at q
  refine w Ask.room (·.pos X.L 0) (fun _ => []) ?_
  clear w
  rintro g s0 s ⟨rfl, B, I⟩ β y
  have e : y = [word s0.mem g.δ 0] := by rw [← I.word]; rfl
  refine ⟨(no_memory B rfl).1, B.rip, List.forall_mem_singleton.2 I.x5, rfl, noAsserts_pre q.1.1 _ _, (no_memory B rfl).2, fun s' A => ⟨B.next A nofun rfl (by simp +contextual [Scanning.masks, xs]),
    (held A (by simp +contextual [Scanning.masks])).trans I.sums, four_of 0 rfl fun j hj => ?_⟩⟩
  rw [(peek_regs ..).symm.trans A.outs]
  exact tells_sound (x := y) (total default) wf (show Window.Holds ⟨0, 16 * j, 1, (word s0.mem g.δ 0).toNat >>> (16 * j) % 2 ^ 1⟩ _ by rw [e]; rfl) (by simp)
    (allBelow_spec (allBelow_spec q.2 j hj) _ (Nat.mod_lt _ (by decide))) (j, _) (.head _)

theorem store (h : X.storeOk p = true) : Legs env p X.L (fun g s0 s => g.Base env p X.L s0 s (X.loop + 14 + 5 * X.L) ∧ (sums X.L).map s.reg = (List.range (4 * X.L)).map (g.found X.L s0.mem g.G) ∧
      (four 20).map s.reg = (List.range 4).map fun j => if g.odd s0.mem j then -1 else 0) fun g s0 s =>
    (s.rip = s0.reg (A64.xLoc 30) ∧ ∀ l ∈ frame, s.reg l = s0.reg l) ∧ g.room.Changed (g.target X.L) s0.mem s.mem ∧
      ∀ k < X.L, ∀ j < 4, word s.mem g.w (192 + 680 * k + (g.d + j)) = if g.odd s0.mem j then -g.found X.L s0.mem g.G (4 * k + j) else g.found X.L s0.mem g.G (4 * k + j) := by
  obtain ⟨f, q, -, -, w⟩ := Part.walk hl h (total default)
  refine w Ask.room (·.pos X.L 0) (fun _ => []) ?_
  clear w
  rintro g s0 s ⟨B, I, J⟩ β y
  have G := B.start.small
  have e : y = (List.range (4 * X.L)).map (g.found X.L s0.mem g.G) ++ (List.range 4).map (fun j => if g.odd s0.mem j then -1 else 0) ++ [s0.reg (A64.xLoc 30)] := by
    rw [← I, ← J, ← B.frame _ (by simp [frame]), ← List.map_append]; exact (peek_regs ..).trans (List.map_append ..)
  have R {r} (h : r ∈ X.store.placed p.data.length) : ∃ k < X.L, r = ⟨p.data.length + 1, 8 * (680 * k), 8 * (680 * k + 4), true⟩ := by
    simpa [Part.placed, Scanning.store, eq_comm (a := r)] using h
  have C {b i} (h : Covers p.data.length (g.pos X.L 0) (X.store.placed p.data.length) b i) : g.target X.L i := by
    obtain ⟨r, hr, -, b, a, e1, e2, e3, e4⟩ := h
    obtain ⟨k, hk, rfl⟩ := R hr
    obtain rfl : b = 0 := by dsimp only at e1; omega
    cases e2; exact ⟨k, hk, by dsimp only at e3; omega, by dsimp only at e4; omega⟩
  refine ⟨⟨B.mem ▸ B.start.ok, B.start.al, fun r hr => ?_, fun r hr _ r' hr' i i' _ b b' ne => ?_⟩, B.rip, List.forall_mem_singleton.2 ?_, rfl, (applied_eval rfl q _ _).1, fun e h => h.mono (fun _ => C) ?_, fun s' A => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := R hr
    exact .inr ⟨0, rfl, .inl ⟨_, rfl, by simp, by simp, by dsimp only; omega, by simp only [Ask.room]; omega⟩⟩
  · obtain ⟨k, hk, rfl⟩ := R hr; obtain ⟨k, hk, rfl⟩ := R hr'
    dsimp only at b b'; omega
  · exact B.x0.trans (by simp only [β, Ask.β1]; exact (BitVec.add_zero _).symm)
  · rintro ⟨-, r, hr, b, a, e1, e2, -⟩
    obtain ⟨k, hk, rfl⟩ := R hr
    obtain rfl : b = 0 := by dsimp only at e1; omega
    cases e2
  refine ⟨⟨A.rip.trans ?_, fun l hl => (A.kept l hl).trans (B.frame l hl)⟩, B.mem ▸ A.mem.mono fun _ => C, fun k hk j hj => ?_⟩
  · show y.getD _ 0 = _
    rw [e, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]; simp
  · have o := congrArg (·[4 * k + j]?) (A.outs.trans (applied_eval rfl q _ _).2)
    have lt : 4 * k + j < 4 * X.L := by omega
    simp only [Scanning.store, signs, List.getElem?_map, List.getElem?_range lt, Option.map_some, Option.some.injEq, peek, Ask.β1, word_plus, List.map, sign_eval,
      show (4 * k + j) / 4 = k by omega, show (4 * k + j) % 4 = j by omega] at o
    rw [show 192 + 680 * k + (g.d + j) = 192 + g.d + (680 * k + j) by omega, o]
    show (y.getD _ 0 ^^^ y.getD _ 0) - y.getD _ 0 = _
    have a : y.getD (4 * k + j) 0 = g.found X.L s0.mem g.G (4 * k + j) := by simp [e, List.getD_eq_getElem?_getD, List.getElem?_append_left, lt]
    have b : y.getD (4 * X.L + j) 0 = if g.odd s0.mem j then -1 else 0 := by
      rw [e, List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right (by simp), List.getElem?_append_left (by simpa using hj)]; simp [hj]
    rw [a, b]
    split
    · show (_ ^^^ -1#64) - -1#64 = _
      rw [BitVec.sub_eq_add_neg, BitVec.neg_neg, BitVec.neg_one_eq_allOnes, BitVec.xor_allOnes, BitVec.neg_eq_not_add]
    · simp

theorem whole (a : X.small p = true) (b : X.indexOk p = true) (c : X.groupOk p = true) : Legs env p X.L (fun g s0 s => s = s0 ∧ g.Start env p X.L s0 ∧ s0.rip = env.sym (.code X.entry)) fun g s0 s =>
    (s.rip = s0.reg (A64.xLoc 30) ∧ ∀ l ∈ frame, s.reg l = s0.reg l) ∧ g.room.Changed (g.target X.L) s0.mem s.mem ∧
      ∀ k < X.L, ∀ j < 4, word s.mem g.w (192 + 680 * k + (g.d + j)) = if g.odd s0.mem j then -g.found X.L s0.mem g.G (4 * k + j) else g.found X.L s0.mem g.G (4 * k + j) := by
  simp only [Scanning.small, Bool.and_eq_true] at a
  obtain ⟨⟨⟨⟨a1, a2⟩, a3, a4⟩, a5, a6⟩, a7⟩ := a
  have turn := Walk.loop (env := env) (A := fun (g : Ask) (_ : State) => g.Sees env p X.L) (I := fun t g s0 s => g.Base env p X.L s0 s (if t < g.G then X.loop else X.loop + 8 + 5 * X.L) ∧ g.Loop X.L s0.mem t t t s) (·.G)
    ((((index hl b).trans (group hl c)).trans (Walk.cases (fun g => decide (g.2 + 1 < g.1.G)) fun j => match j with | false => jump hl a3 | true => jump hl a4)).mono
      (fun _ _ _ h => ⟨h.1, by simpa [h.1] using h.2.1, h.2.2⟩) fun _ _ _ h => h)
  refine (((scanHead hl a1).trans (start hl a2)).trans (turn.mono (fun g _ _ h => ⟨by rw [if_pos (show 0 < g.G from h.1.start.small.2.1.1)]; exact h.1, h.2⟩) fun _ _ _ h => h)).trans
    ((Walk.cases (·.neg) fun n => ?_).trans (store hl a7))
  match n with
  | 0 => exact (masks hl a5).mono (fun _ _ _ h => ⟨h.1, by simpa using h.2.1, h.2.2⟩) fun _ _ _ h => h
  | 1 => exact (masks hl a6).mono (fun _ _ _ h => ⟨h.1, by simpa using h.2.1, h.2.2⟩) fun _ _ _ h => h
  | n + 2 => exact .never fun g _ _ h => by have := h.2.1.start.small.1.2; have := h.1; omega

end NistP.GoSmall.Asm.Arm
