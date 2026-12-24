import NistP.Small.Aeneas.Portable.Arms
/-! # words::run does the operations of the unrolled program -/
namespace NistP.Small.Aeneas.Port
open _root_.Aeneas _root_.Aeneas.Std WP fastp

variable {E : Type} {L : Usize} {inst : words.Element E L} {prog tables : Slice U64} {in0 in1 : Slice U8} {P : machine.Memory × Slice U8 × U64 × Usize → Prop}

/-- The loop of steps, from this state on, ends with P. -/
def Ends (inst : words.Element E L) (prog tables : Slice U64) (in0 in1 : Slice U8) (P : machine.Memory × Slice U8 × U64 × Usize → Prop) (pc start turns : Usize) (s : St) : Prop :=
  words.steps_loop0 inst prog s.m tables in0 in1 s.out pc start turns s.ok ⦃ y => P y ⦄

def After (inst : words.Element E L) (prog tables : Slice U64) (in0 in1 : Slice U8) (P : machine.Memory × Slice U8 × U64 × Usize → Prop) : Turn → Prop
  | .done y => P y
  | .cont (m, out, pc, start, turns, ok) => Ends inst prog tables in0 in1 P pc start turns ⟨m, out, ok⟩

local notation "ends" => Ends inst prog tables in0 in1 P
local notation "does" => wps inst tables in0 in1

theorem turn {pc start turns s} (h : words.steps_loop0.body inst prog tables in0 in1 s.m s.out pc start turns s.ok ⦃ r => After inst prog tables in0 in1 P r ⦄) :
    ends pc start turns s := by
  unfold Ends words.steps_loop0
  rw [loop]
  refine spec_bind h fun r hr => ?_
  cases r with
  | done y => exact (spec_ok _).2 hr
  | cont x => exact hr

theorem head {l : List ℕ} {w pc} (p : w :: l <+: (nl prog.val).drop pc) : (∃ op : U64, prog.val[pc]? = some op ∧ op.val = w) ∧ l <+: (nl prog.val).drop (pc + 1) := by
  obtain ⟨t, e⟩ := p
  have a : (nl prog.val)[pc]? = some w := by rw [← List.head?_drop, ← e]; rfl
  refine ⟨by simpa [nl] using a, t, ?_⟩
  rw [← List.tail_drop, ← e]; rfl

theorem wps_mono {Q R : St → Prop} (h : ∀ s, Q s → R s) : ∀ l s, does Q l s → does R l s
  | [], s, w => h s w
  | o :: l, s, w => by
    have k := wps_mono h l
    have to' {s d z} (t : To s d z (does Q l)) : To s d z (does R l) := ⟨t.1, fun m e => k _ (t.2 m e)⟩
    cases o <;> simp only [wps, wp] at w ⊢
    · exact w.mono fun x w => w.mono fun y w => spec_mono w fun _ => k _
    · exact ⟨w.1, fun x e => spec_mono (w.2 x e) fun _ => to'⟩
    · exact ⟨w.1, w.2.mono fun x w o e => spec_mono (w o e) fun _ w => ⟨w.1, fun u e => k _ (w.2 u e)⟩⟩
    · exact w.mono fun x w => w.mono fun y w => spec_mono w fun _ => to'
    · exact w.mono fun x w => w.mono fun y w => spec_mono w fun _ => to'
    · exact w.mono fun x w => w.mono fun y w => ⟨w.1, fun t e n f => spec_mono (w.2 t e n f) fun _ => to'⟩
    · exact w.mono fun x w => ⟨w.1, fun t e n f c g => spec_mono (w.2 t e n f c g) fun _ => to'⟩
    · exact w.mono fun x w a e b f c g d h => spec_mono (w a e b f c g d h) fun _ => k _
    · exact ⟨w.1, w.2.mono fun x w => spec_mono w fun _ => to'⟩
    · exact w.mono fun x w => spec_mono w fun _ => to'
    · exact w.mono fun x w => w.mono fun y w => spec_mono w fun _ => to'
    · exact w.mono fun x w => spec_mono w fun _ => to'
    · exact w.mono fun x w => w.mono fun y w => spec_mono w fun _ => to'
    · exact w.mono fun x w => w.mono fun y w => spec_mono w fun _ => to'
    · exact w.mono fun x => to'
    · exact ⟨w.1, w.2.1, fun g t u a b c => spec_mono (w.2.2 g t u a b c) fun _ w => ⟨w.1, fun m e => spec_mono (w.2 m e) fun _ w => spec_mono w fun _ => to'⟩⟩
    · exact w.mono fun x w => w.mono fun y w => w.mono fun z w => w.mono fun v w => spec_mono w fun _ => to'

theorem plain_code {L t w ops} (e : plain L t w = some ops) : w % 256 ∉ [0, 18, 19, 20] := by
  unfold plain at e
  dsimp only at e
  split at e <;> first | (simp only [*]; decide) | cases e

variable (hL : L.val ≤ 9)
include hL

theorem one {pc start turns : Usize} {s w l ops} (ht : turns.val < 256) (p : w :: l <+: (nl prog.val).drop pc.val) (e : plain L.val turns.val w = some ops)
    (h : does (fun t => U (pc.val + 1) fun q => ends q start turns t) ops s) : ends pc start turns s := by
  obtain ⟨⟨op, eo, rfl⟩, -⟩ := head p
  have c := plain_code e
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at c
  exact turn (body_spec hL ht eo (absurd · c.1) (absurd · c.2.1) (absurd · c.2.2.1) (absurd · c.2.2.2) fun _ => ⟨ops, e, h⟩)

theorem many {start turns : Usize} (ht : turns.val < 256) : ∀ (b : List ℕ) {pc : Usize} {s ops}, b <+: (nl prog.val).drop pc.val → plains L.val turns.val b = some ops →
    does (fun t => U (pc.val + b.length) fun q => ends q start turns t) ops s → ends pc start turns s
  | [], pc, s, _, _, e, h => by cases e; exact h pc rfl
  | w :: b, pc, s, _, p, e, h => by
    simp only [plains, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨x, ex, y, ey, rfl⟩ := e
    rw [wps_append] at h
    refine one hL ht p ex (wps_mono (fun t k q eq => many ht b (eq ▸ (head p).2) ey ?_) _ _ h)
    rwa [eq, add_assoc, add_comm 1]

/-- The turns t down to 0 of a loop whose body begins at start. -/
theorem round {start : Usize} {b w} (c : w % 256 = 20) (p : b ++ [w] <+: (nl prog.val).drop start.val) : ∀ (t : ℕ) {k : Usize} {s ops}, k.val = t → t < 256 →
    Port.turns L.val b (t + 1) = some ops → does (fun u => U (start.val + b.length + 1) fun q => U 0 fun z => ends q start z u) ops s → ends start start k s := by
  have last : w :: [] <+: (nl prog.val).drop (start.val + b.length) := by
    obtain ⟨r, e⟩ := p
    exact ⟨r, by rw [← List.drop_drop, ← e, List.append_assoc, List.drop_left]⟩
  obtain ⟨⟨op, eo, rfl⟩, -⟩ := head last
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro k s ops ek lt e h
    simp only [Port.turns, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨x, ex, y, ey, rfl⟩ := e
    rw [wps_append] at h
    refine many hL (by omega) b ((List.prefix_append ..).trans p) (ek ▸ ex) (wps_mono (fun u hu q eq => ?_) _ _ h)
    refine turn (body_spec hL (by omega) (eq ▸ eo) (by omega) (by omega) (by omega) (fun _ => ?_) (by simp [c]))
    split <;> rename_i z
    · obtain rfl : t = 0 := by omega
      cases ey
      exact fun r er => hu r (by omega) k z
    · obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
      exact fun r er => ih j (by omega) (by omega) (by omega) ey hu

theorem toEnd {Q : St → Prop} {clear} (fin : ∀ s (n : Usize), Q s → (n.val == 1) = clear → P (s.m, s.out, s.ok, n)) : ∀ (l : List ℕ) (mode : Option (ℕ × List ℕ)) {ops},
    unroll L.val mode l = some (ops, clear) → ∀ s, does Q ops s → match mode with
      | none => ∀ pc start z : Usize, z.val = 0 → l <+: (nl prog.val).drop pc.val → ends pc start z s
      | some (n, b) => ∀ start k : Usize, k.val + 1 = n → n < 256 → b.reverse ++ l <+: (nl prog.val).drop start.val → ends start start k s
  | [], mode, _, e, _, _ => by cases mode <;> cases e
  | w :: r, some (n, b), ops, e, s, h => by
    intro start k ek lt p
    rw [unroll] at e
    split at e <;> rename_i c
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨x, ex, y, ey, rfl, rfl⟩ := e
      rw [wps_append] at h
      refine round hL c (.trans ⟨r, by simp⟩ p) _ rfl (by omega) (ek ▸ ex) (wps_mono (fun u hu q eq z ez => toEnd fin r none ey u hu q start z ez ?_) _ _ h)
      obtain ⟨t, e⟩ := p
      exact ⟨t, by rw [eq, add_assoc, ← List.drop_drop, ← e, List.append_assoc, List.length_reverse, ← List.drop_drop, List.drop_left' List.length_reverse]; rfl⟩
    · exact toEnd fin r (some (n, w :: b)) e s h start k ek lt (by simpa using p)
  | w :: r, none, ops, e, s, h => by
    intro pc start z ez p
    obtain ⟨⟨op, eo, rfl⟩, p'⟩ := head p
    unfold unroll at e
    split at e <;> rename_i c0
    · cases e
      exact turn (body_spec hL (by omega) eo (fun _ n en => fin s n h (by rw [en])) (by omega) (by omega) (by omega) (by simp [c0]))
    split at e <;> rename_i c19
    · split at e
      · cases e
      refine turn (body_spec hL (by omega) eo (by omega) (by omega) (fun _ => ⟨by omega, fun q eq t et => ?_⟩) (by omega) (by simp [c19]))
      exact toEnd fin r _ e s h q t (by omega) (by omega) (by simpa [eq] using p')
    split at e <;> rename_i c18
    · obtain ⟨v, r', hr⟩ : ∃ v r', r = v :: r' := by cases r <;> [cases e; exact ⟨_, _, rfl⟩]
      have : r'.length < r.length := by simp [hr]
      rw [hr] at e p'
      dsimp only at e
      split at e
      · cases e
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨y, ey, rfl, rfl⟩ := e
      obtain ⟨⟨v, ev, rfl⟩, p''⟩ := head p'
      rw [wps_append] at h
      refine turn (body_spec hL (by omega) eo (by omega) (fun _ => ⟨v, ev, by omega, wps_mono (fun u hu q eq => ?_) _ _ h⟩) (by omega) (by omega) (by simp [c18]))
      exact toEnd fin r' none ey u hu q start z ez (eq ▸ p'')
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨x, ex, y, ey, rfl, rfl⟩ := e
      rw [wps_append] at h
      refine one hL (by omega) p (ez ▸ ex) (wps_mono (fun u hu q eq => ?_) _ _ h)
      exact toEnd fin r none ey u hu q start z ez (eq ▸ p')
termination_by l => l.length

omit hL

@[step] theorem burn_spec : system.burn ⦃ _ => True ⦄ := by unfold system.burn; step*

theorem run_spec (hL : 0 < L.val ∧ L.val ≤ 9) {prog tables : Slice U64} {m : machine.Memory} {in0 in1 out : Slice U8} {l ops clear} {Q : St → Prop}
    (p : l <+: nl prog.val) (u : unroll L.val none l = some (ops, clear)) (w : ∀ o : U64, o.val = ones → wps inst tables in0 in1 Q ops ⟨m, out, o⟩) :
    words.run inst prog m tables (in0, in1) out ⦃ y => ∃ s, Q s ∧ y.1 = decide (s.ok.val % 2 = 1) ∧ y.2.2 = s.out ∧ (clear = false → y.2.1 = s.m) ⦄ := by
  have steps : words.steps inst prog m tables (in0, in1) out ⦃ y => ∃ s, Q s ∧ y = ((decide (s.ok.val % 2 = 1), clear), s.m, s.out) ⦄ := by
    unfold words.steps
    simp only [lift, bind_tc_ok]
    refine andThen (toEnd (P := fun y => ∃ s, Q s ∧ y.1 = s.m ∧ y.2.1 = s.out ∧ y.2.2.1 = s.ok ∧ (y.2.2.2.val == 1) = clear) hL.2
      (fun s n q c => ⟨s, q, rfl, rfl, rfl, c⟩) l none u ⟨m, out, _⟩ (w _ (by decide)) 0#usize 0#usize 0#usize rfl p) ?_
    rintro ⟨_, _, _, n⟩ ⟨s, q, rfl, rfl, rfl, rfl⟩
    refine (spec_ok _).2 ⟨s, q, ?_⟩
    have : (~~~s.ok &&& 1#u64 = 0#u64) ↔ s.ok.val % 2 = 1 := by
      have : s.ok.val < 2 ^ 64 := s.ok.hBounds
      rw [UScalar.eq_equiv, mask _ _ 1 rfl]
      show (~~~s.ok.bv).toNat % 2 = 0 ↔ s.ok.bv.toNat % 2 = 1
      rw [BitVec.toNat_not]
      show (2 ^ 64 - 1 - s.ok.val) % 2 = 0 ↔ s.ok.val % 2 = 1
      omega
    simp only [this, UScalar.eq_equiv]; rfl
  have cpu : machine.CPU ⦃ i => i.val = 109 ⦄ := by simp only [machine.CPU, machine.ONE, machine.SLOT]; step*
  have at' : machine.FIELD_AT ⦃ i => i.val = 504 ⦄ := by simp only [machine.FIELD_AT, machine.DIGITS_AT, machine.SLOT, machine.SLOTS]; step*
  unfold words.run arch.enter arch.leave arch.clear_registers
  refine andThen cpu fun i ei => ?_
  step
  refine andThen steps ?_
  rintro _ ⟨s, q, rfl⟩
  cases clear
  · simpa using ⟨s, q, .rfl, rfl, rfl⟩
  · refine andThen (P := fun _ => True) ?_ fun m' _ => (spec_ok _).2 ⟨s, q, rfl, rfl, nofun⟩
    rw [if_pos rfl]
    step
    refine andThen at' fun j ej => ?_
    step*

end NistP.Small.Aeneas.Port
