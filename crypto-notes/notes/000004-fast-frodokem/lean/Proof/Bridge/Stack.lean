import Proof.Bridge.Walk
import Spec.Stack

/-! # A code whose rows pass holds its frame -/

namespace FrodoAsm.Bridge

open Isa Isa.Core

variable {A : Arch} {mc : List Byte} {k : Nat} {At : Nat → Phase → Prop} {pc : W}

theorem runM_succ {f o n u s s' es} (h : runM f o (n + 1) u s = some (s', es)) :
    ∃ t e fs, stepM f o (u 0) s = some (t, e) ∧ runM f o n (fun i => u (i + 1)) t = some (s', fs) ∧
      es = e :: fs := by
  simp only [runM] at h
  split at h; · cases h
  split at h <;> cases h
  exact ⟨_, _, _, ‹_›, ‹_›, rfl⟩

/-- The state is at a place of the set in the phase `p`, for a call with the stack pointer `sp`. -/
def Stands (A : Arch) (mc : List Byte) (k : Nat) (At : Nat → Phase → Prop) (pc sp : W) (p : Phase)
    (t : State) : Prop :=
  t.mem.bytes pc mc.length = mc ∧ t.reg A.c.sp + p.depth k = sp ∧
    ∃ o, At o p ∧ t.rip = pc + BitVec.ofNat 64 o

variable (F : Fetches A) (C : Closed A mc k [] At) (hp : pc.toNat % A.c.align = 0)
include F C hp

theorem Stands.step {sp p t u t' e} (h : Stands A mc k At pc sp p t)
    (hs : stepM A.c.fetch watched u t = some (t', e))
    (last : t.rip ≠ pc + BitVec.ofNat 64 (mc.length - A.ret.length)) :
    e.rip = t.rip ∧ (p ≠ .framed → e.size = 0 ∧ e.leaks = []) ∧
      ((e.isStore = true → no_overlap (pc, mc.length) (e.addr, e.size)) →
        ∃ q, Stands A mc k At pc sp q t' ∧ (q = .before → p = .before) ∧ (p = .after → q = .after)) := by
  obtain ⟨hc, hsp, o, a, hi⟩ := h
  obtain ⟨m, i, μ, -, -, -, -, r1, r2, r⟩ := at_row (pc := pc) F C a
  obtain ⟨e1, g⟩ := r t hc hp hi u
  have D := does (e1 ▸ hs)
  have G := (g t' e D).2
  have lt := (C o p a).1
  generalize hh : (hop μ pc (o + m) t'.rip).2 = x at G
  cases x with
  | none =>
    have : A.ret <+: mc.drop o := r1.2 fun dst => by
      revert hh
      unfold hop
      repeat' split
      all_goals simp
    have := congrArg List.length (r2 this).1
    rw [List.length_drop] at this
    exact absurd (hi.trans (by rw [← this]; congr 2; omega)) last
  | some o' =>
    obtain ⟨hi', q, a', s, z, b⟩ := G
    exact ⟨D.rip, z, fun st => ⟨q, ⟨D.code st hc, s.trans hsp, o', a', hi'⟩, b⟩⟩

theorem Stands.run {sp n p t u t' es} (h : Stands A mc k At pc sp p t)
    (hr : runM A.c.fetch watched n u t = some (t', es))
    (hi : before_last (pc, mc.length) (pc + BitVec.ofNat 64 (mc.length - A.ret.length)) es) :
    ∃ q, Stands A mc k At pc sp q t' ∧ (q = .before → p = .before ∧ quiet es) ∧
      (p = .after → q = .after ∧ quiet es) := by
  induction n generalizing p t u es with
  | zero => cases hr; exact ⟨p, h, fun h => ⟨h, nofun⟩, fun h => ⟨h, nofun⟩⟩
  | succ n ih =>
    obtain ⟨s, e, fs, a, b, rfl⟩ := runM_succ hr
    have here := hi e List.mem_cons_self
    by_cases last : t.rip = pc + BitVec.ofNat 64 (mc.length - A.ret.length)
    · obtain ⟨hc, -, o, x, hx⟩ := h
      obtain ⟨_, _, _, -, -, -, -, -, -, r⟩ := at_row (pc := pc) F C x
      exact absurd ((does ((r t hc hp hx _).1 ▸ a)).rip.trans last) here.1
    obtain ⟨-, z, g⟩ := h.step F C hp a last
    obtain ⟨q, hq, q1, q2⟩ := g here.2
    obtain ⟨r, hr, r1, r2⟩ := ih hq b fun e he => hi e (List.mem_cons_of_mem _ he)
    refine ⟨r, hr, fun c => ?_, fun c => ?_⟩
    · have := q1 (r1 c).1
      exact ⟨this, List.forall_mem_cons.2 ⟨z (by simp [this]), (r1 c).2⟩⟩
    · exact ⟨(r2 (q2 c)).1, List.forall_mem_cons.2 ⟨z (by simp [c]), (r2 (q2 c)).2⟩⟩

omit C hp in
theorem stack_held_of_passes (h : passes A mc k = true) (hr : A.ret <:+ mc) :
    frame_held A.c A.ret mc k := by
  obtain ⟨len, At, a, C⟩ := closed_of_passes h
  refine ⟨hr, ?_⟩
  rintro s _ rfl hc hp n u t es run ins
  have first : (first k).depth k = 0 := by
    unfold first
    split
    next z => subst z; rfl
    next => rfl
  obtain ⟨q, hq, q1, -⟩ := Stands.run (sp := s.reg A.c.sp) F C hp
    ⟨hc, by rw [first]; simp, 0, a, by simp⟩ run ins
  refine ⟨fun last => ?_, fun v t' e last st => ?_⟩
  · obtain ⟨-, hsp, o, x, hx⟩ := hq
    obtain ⟨_, _, _, -, -, -, -, -, r, -⟩ := at_row (pc := s.rip) F C x
    have lt := (C o q x).1
    have : o = mc.length - A.ret.length := by
      have := hx.symm.trans last
      bv_omega
    rw [(r (this ▸ List.suffix_iff_eq_drop.1 hr ▸ List.prefix_refl _)).2] at hsp
    simpa using hsp
  · have z := (hq.step F C hp st last).2.1
    have hsp := hq.2.1
    cases q with
    | framed => exact .inl (by simp only [Phase.depth] at hsp; bv_omega)
    | before =>
      exact .inr ⟨by simpa [Phase.depth] using hsp, .inl
        (List.forall_mem_append.2 ⟨(q1 rfl).2, List.forall_mem_singleton.2 (z nofun)⟩)⟩
    | after =>
      exact .inr ⟨by simpa [Phase.depth] using hsp, .inr fun m w t'' fs r i =>
        let ⟨_, _, _, g⟩ := hq.run F C hp r i; (g rfl).2⟩

end FrodoAsm.Bridge
