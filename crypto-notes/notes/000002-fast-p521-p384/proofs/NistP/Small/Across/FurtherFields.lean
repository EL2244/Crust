import NistP.Small.Across.Further
import NistP.Small.Across.Cuts
import NistP.Small.Across.Places
import NistP.Small.Extra.Arm
/-! # The further runs on x86-64 and AArch64 -/
namespace NistP.Small.Across
variable [Routines]
open Isa Isa.Core Isa.X86
variable {env : Env} {p : Program} {As : List Abi} {entry stack : ℕ} {call : Run → Call} {C : Curve} {D : Dump} {R : C.S} {X : Format C.p} {free l : List ℕ} {h : ∀ i ∈ l, i < 100}

/-- The runs S are on secrets, those of P and O are not; those of P have no output. -/
def sorts (S P O : List ℕ) (D : Dump) : Bool :=
  S.all (fun i => (D.run i).secret && (D.run i).memOut.isEmpty && !(D.run i).memIn.contains 119) && P.all (fun i => (D.run i).out == 0) && (P ++ O).all (fun i => !(D.run i).secret) &&
    (S ++ P ++ O).all fun i => paired (D.run i) == false && i != 98
/-- None of the runs l has the other entry. -/
def unopened (l : List ℕ) (D : Dump) : Bool := l.all fun i => !(D.run i).opens

omit [Routines] in
theorem call86_shut {f l} (k : unopened l D) (v) {i} (hi : i ∈ l) : call86 f ((D.paced v).run i) = X86.call X86.machine (X86.field f) ((D.paced v).run i) :=
  if_neg (by rw [Dump.run_paced]; simpa [Run.opens] using List.all_eq_true.1 k i hi)

theorem sorts_with {S P O} (k : sorts S P O D) (l) : sorts S P O { D with constants := l } := by simpa only [sorts, paired, Text.run_with D l] using k

omit [Routines] in
theorem paired_with (h : paired (D.run 98) = false) (l) : paired (Dump.run { D with constants := l } 98) = false := by simpa only [paired, Text.run_with D l] using h

theorem eight86 {f v} (k : unopened [98] D) (h : let call := X86.call X86.machine (X86.field f); Reads8 env X86.machine sysV call C X (D.paced v) ∧ Serves8 env X86.machine sysV call C (D.paced v) R X)
    (s : ∃ y, Settled env X86.machine sysV (X86.call X86.machine (X86.field f) ((D.paced v).run 98)) y) : let g := call86 f ((D.paced v).run 98)
    Serves8 env X86.machine sysV (call86 f) C (D.paced v) R X ∧ Kept env X86.machine sysV g ∧ ∃ y, Settled env X86.machine sysV g y := by
  simp only [Serves8, call86_shut k v (List.mem_singleton_self _)]
  exact let ⟨_, _, w, _, o, r, _⟩ := h.1; ⟨h.2, .sysV (.of_valid w o rfl) o r, s⟩

section
variable {S P O : List ℕ} {h : ∀ i ∈ S ++ P ++ O ++ [], i < 100} {f : String} (k : sorts S P O D) (c : unopened (S ++ P ++ O) D)
include k c

theorem further86 (M : Assembly env X86.machine [sysV] entry stack (call86 f) C D R X free) (s : @sound (.beside (S ++ P ++ O ++ []) h) D) {R' d} (hl : Loaded env X86.machine) (U : X86.Planned env X86.machine C R' X (X86.field f) d) (e : R = R')
    (secret : ((X86.field f).each S).all (X86.caseOk X86.machine (X86.field f) X.le d D)) (left : ∀ v < 16, ∀ i ∈ P, X86.Leaves env X86.machine C R X (X86.field f) (D.paced v) i) (out : ∀ v < 16, ∀ i ∈ O, X86.Hands env X86.machine C R X (X86.field f) (D.paced v) i) :
    @Assembly _ (.beside (S ++ P ++ O ++ []) h) env X86.machine [sysV] entry stack (call86 f) C D R X free := by
  subst e
  simp only [sorts, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne] at k
  refine Assembly.further (l₀ := []) (h₀ := nofun) M s (List.forall_mem_singleton.2 fun v i hi hv => ?_)
  replace hv := low_lt (k.2 i hi).1 hv
  have ne := (k.2 i hi).2
  have lt := h i (List.mem_append_left _ hi)
  rw [call86_shut c v hi]
  rcases List.mem_append.1 hi with m | m
  rcases List.mem_append.1 m with m | m
  · obtain ⟨vs, a, b⟩ := X86.Field.each_elim secret hv m
    obtain ⟨y, c, d⟩ := X86.caseOk_serves hl U b a lt
    rw [Dump.runOf, if_pos lt] at c
    exact ⟨secret_told hl U b a (by rw [Dump.run_paced]; exact (k.1.1.1 i m).1.1), y, c, d, fun z => nomatch (z.resolve_left ne).1.symm.trans (k.1.1.1 i m).1.1⟩
  · obtain ⟨z, f, a, b⟩ := left v hv i m
    exact ⟨.of_settled86 a (by rw [Dump.run_paced]; exact k.1.1.2 i m), f, a.performs z lt, fun x => (b x).2, fun z => absurd (k.1.1.2 i m) (z.resolve_left ne).2⟩
  · obtain ⟨f, a, b⟩ := out v hv i m
    have ⟨c, w, o, r, _⟩ := a
    exact ⟨.of_over a (.sysV (.of_over w) o r), f, ⟨c, .inl w, o, r, by omega⟩, fun x => (b x).2, fun _ => ⟨c, .of_over w, o, r, by omega⟩⟩

theorem hushed86 (Q : Silent env X86.machine [sysV] (call86 f) D) (secret : ∀ v < 16, ∀ i ∈ S, X86.Keeps env X86.machine C X (X86.field f) (D.paced v) i) : @Silent (.beside (S ++ P ++ O ++ []) h) env X86.machine [sysV] (call86 f) D := by
  simp only [sorts, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_iff] at k
  have mem {i} (hi : i ∈ S ++ P ++ O ++ []) (s : (D.run i).secret) : i ∈ S := (List.mem_append.1 (show i ∈ S ++ (P ++ O) by simpa only [List.append_nil, List.append_assoc] using hi)).resolve_right fun m => nomatch (k.1.2 i m).symm.trans s
  refine Q.further (fun i hi => ⟨(k.2 i (by simpa only [List.append_nil] using hi)).1, fun s => ⟨(k.1.1.1 i (mem hi s)).1.2, by simpa using (k.1.1.1 i (mem hi s)).2⟩⟩) (List.forall_mem_singleton.2 fun v hv i hi s => ?_)
  rw [call86_shut c v (by simpa only [List.append_nil] using hi)]
  have := secret v hv i (mem hi s)
  rw [X86.Keeps, if_pos (by rw [Dump.run_paced]; exact s)] at this
  obtain ⟨c, y, a, o, r, w, -⟩ := this
  exact ⟨c, y, _, .of_over a, o, r, w⟩
end

section
open Small.A64
/-- What the check of run i gives in the mode m: all, if it is on secrets; if it has no output, that x18, FPCR and DIT stay. -/
def Said (env : Env) (p : Program) (F : A64.Field) (E : Dump) (dit : W) (i : ℕ) : Prop :=
  ((E.run i).secret → Told env p (aapcs dit) (A64.call p F (E.run i))) ∧ ((E.run i).out = 0 → Kept env p (aapcs dit) (A64.call p F (E.run i)))

omit [Routines] in
theorem Said.base {F E dit i} (h : Said (onlyEnv A64.plain env) base F E dit i) : Said env machine F E dit i := ⟨fun a => (h.1 a).base, fun a => (h.2 a).base⟩

theorem Said.of {R : C.S} {U : Setup} {d m i} {groups : List (List A64.Mode)} (hl : Loaded env p) (P : Planned (onlyEnv (offered 0) env) (A64.only (offered 0) p) C R X d)
    (h : groups.all fun ms => programPasses p (A64.only early p) (A64.only steady p) (A64.only (offered 0) p) (A64.only (offered 8) p) (A64.only (offered 16) p) U d D ms i) (hm : m ∈ groups.flatten) (cpu pace : ℕ) :
    Said env p U.F (inMode D m.1 cpu pace) m.2 i := by
  obtain ⟨ms, b, a⟩ := List.mem_flatten.1 hm
  obtain ⟨f, e⟩ := foundOk_elim (List.all_eq_true.1 h ms b)
  replace e := (Bool.and_eq_true_iff.1 e).1
  obtain ⟨F, -, r⟩ := runPasses_sound hl P e
  obtain ⟨f, r, cut⟩ : let g := A64.call p U.F ((inMode D m.1 cpu pace).run i); ∃ f, Runs env p (kind D i) g m f ∧ ∀ x, f x = f (words x (List.range g.nArg)) := by
    rw [call_run]; exact ⟨_, r m a, cut_of (run_cut e m a)⟩
  refine ⟨fun s => ?_, fun z => ?_⟩
  · have s : (D.run i).secret := by simpa only [inMode, A64.run_with] using s
    rw [kind, if_pos s] at r
    obtain ⟨c, v, o, t, sp, w, -⟩ := Runs.ends r nofun
    exact .of_tidy v o t cut (w rfl) ⟨c, f, v, o, t, sp⟩
  · obtain ⟨c, v, o, t, sp, -⟩ := Runs.ends r fun _ => z
    exact ⟨c, f, v, o, t, sp⟩

/-- A run on public data, with its output anywhere on its inputs -/
def Yielded (env : Env) (p : Program) (C : Curve) (R : C.S) (X : Format C.p) (F : A64.Field) (E : Dump) (dit : W) (i : ℕ) : Prop := let g := A64.call p F (E.run i)
  Kept env p (aapcs dit) g ∧ (∃ f, SettledOver env p (aapcs dit) g f) ∧ ∃ f c, ValidOver env p c (p.data.length + 6) [p.data.length + 4, p.data.length + 5] f ∧
    g.opens (aapcs dit) p.data.length c ∧ g.returns (aapcs dit) p.data.length c ∧ ∀ x, Computes C E R X i x (f x)

theorem Yielded.of {F E k m i f} (o : k.over = true) (r : Runs env p k (A64.call p F (E.run i)) m f) (c : ∀ x, Computes C E R X i x (f x)) (s : ∃ f, SettledOver env p (aapcs m.2) (A64.call p F (E.run i)) f) :
    Yielded env p C R X F E m.2 i :=
  let ⟨⟨z, v, a, b, kp, _⟩, _⟩ := r
  have v := (if_pos o).mp v
  ⟨⟨z, f, .of_over v, a, b, spares kp⟩, s, f, z, v, a, b, c⟩

theorem Yielded.hands {R : ℕ} {F E m i} (h : A64.Hands env p C R X F E m i) : Yielded env p C R X F E m.2 i := let ⟨⟨_, r, c, _⟩, s⟩ := h; .of rfl r (fun x => (c x).2) s

theorem eight64 {R : ℕ} {F E m} (h : A64.Reads env p C R X F E m) (s : ∃ f, Settled env p (aapcs m.2) (A64.call p F (E.run 98)) f) :
    Serves8 env p (aapcs m.2) (A64.call p F) C E R X ∧ Kept env p (aapcs m.2) (A64.call p F (E.run 98)) ∧ ∃ f, Settled env p (aapcs m.2) (A64.call p F (E.run 98)) f :=
  let ⟨⟨c, f, v, _, o, r, k, _⟩, _, a, _⟩ := h; ⟨a, ⟨c, f, .of_valid v o rfl, o, r, spares k⟩, s⟩

theorem eights64 {R : ℕ} {F} (cpu n : ℕ) (h : ∀ m ∈ modes, ∀ v, A64.Reads env p C R X F (inMode (D.strided n) m.1 cpu v) m) (s : ∀ m ∈ modes, ∀ v, ∃ f, Settled env p (aapcs m.2) (A64.call p F ((inMode (D.strided n) m.1 cpu v).run 98)) f) :
    ∀ A ∈ abis, ∀ v < 16, let E := (Dump.strided { D with constants := (D.constants.set 129 (cpu &&& 280)).set 109 cpu } n).paced v; let g := A64.call p F (E.run 98)
      Serves8 env p A (A64.call p F) C E R X ∧ Kept env p A g ∧ ∃ f, Settled env p A g f := both fun dit d v _ => by
  rw [show Dump.paced _ v = inMode (D.strided n) (cpu &&& 280) cpu v from rfl]
  exact eight64 (m := (cpu &&& 280, dit)) (h _ (mode_mem cpu d) v) (s _ (mode_mem cpu d) v)

theorem Yielded.base {F E dit i} (h : Yielded (onlyEnv A64.plain env) base C R X F E dit i) : Yielded env machine C R X F E dit i := by
  obtain ⟨a, ⟨f, c, v, b⟩, g, c', v', b'⟩ := h
  rw [base_call, ← base_eq] at b b'
  rw [← base_eq] at v v'
  exact ⟨a.base, ⟨f, c, only_over v, b⟩, g, c', only_over v', b'⟩

variable {S P O : List ℕ} {h : ∀ i ∈ S ++ P ++ O ++ [], i < 100} {F : A64.Field} {cpu : ℕ} (k : sorts S P O D)
include k

theorem further64 (M : Assembly env machine abis entry stack (A64.call machine F) C { D with constants := (D.constants.set 129 (cpu &&& 280)).set 109 cpu } R X free) (s : @sound (.beside (S ++ P ++ O ++ []) h) D)
    (serves : ∀ dit ∈ [(0 : W), 1], ∀ v, ∀ i ∈ S ++ P, Serves env machine (aapcs dit) (A64.call machine F) C (forCpu D cpu v) R X i)
    (said : ∀ m ∈ modes, ∀ v, ∀ i ∈ S ++ P, Said env machine F (inMode D m.1 cpu v) m.2 i)
    (left : ∀ m ∈ modes, ∀ v, ∀ i ∈ P, ∃ f, Settled env machine (aapcs m.2) (A64.call machine F ((inMode D m.1 cpu v).run i)) f)
    (out : ∀ m ∈ modes, ∀ v, ∀ i ∈ O, Yielded env machine C R X F (inMode D m.1 cpu v) m.2 i) :
    @Assembly _ (.beside (S ++ P ++ O ++ []) h) env machine abis entry stack (A64.call machine F) C { D with constants := (D.constants.set 129 (cpu &&& 280)).set 109 cpu } R X free := by
  replace k := sorts_with k ((D.constants.set 129 (cpu &&& 280)).set 109 cpu)
  simp only [sorts, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne] at k
  refine Assembly.further (l₀ := []) (h₀ := nofun) M (@sound_with _ (.beside _ h) s _ (by simp)) (both fun dit hd v i hi _ => ?_)
  have ne := (k.2 i hi).2
  have lt := h i (List.mem_append_left _ hi)
  have md := mode_mem cpu hd
  rcases List.mem_append.1 hi with m | m
  · obtain ⟨f, c, d⟩ := serves dit hd v i m
    rw [Dump.runOf, if_pos lt] at c
    rcases List.mem_append.1 m with q | q
    · exact ⟨(said _ md v i m).1 (by have := (k.1.1.1 i q).1.1; rw [Text.run_with] at this; simpa only [inMode, A64.run_with] using this), f, c, d, fun z => nomatch (z.resolve_left ne).1.symm.trans (k.1.1.1 i q).1.1⟩
    · obtain ⟨y, a⟩ := left _ md v i q
      have z : ((inMode D (cpu &&& 280) cpu v).run i).out = 0 := by have := k.1.1.2 i q; rw [Text.run_with] at this; simpa only [inMode, A64.run_with] using this
      exact ⟨.of_settled a z ((said _ md v i m).2 z), f, c, d, fun z => absurd (k.1.1.2 i q) (z.resolve_left ne).2⟩
  · obtain ⟨kp, ⟨_, a⟩, f, c, w, o, r, b⟩ := out _ md v i m
    exact ⟨.of_over a kp, f, ⟨c, .inl w, o, r, by omega⟩, b, fun _ => ⟨c, .of_over w, o, r, by omega⟩⟩

theorem hushed64 (Q : Silent env machine abis (A64.call machine F) { D with constants := (D.constants.set 129 (cpu &&& 280)).set 109 cpu }) {spec : A64.Mode → ℕ → ℕ → List W → List W → Prop}
    (runs : ∀ m ∈ modes, ∀ v, ∀ i ∈ S, A64.Keeps env machine m.2 (A64.call machine F ((inMode D m.1 cpu v).run i)) (spec m v i)) :
    @Silent (.beside (S ++ P ++ O ++ []) h) env machine abis (A64.call machine F) { D with constants := (D.constants.set 129 (cpu &&& 280)).set 109 cpu } := by
  replace k := sorts_with k ((D.constants.set 129 (cpu &&& 280)).set 109 cpu)
  simp only [sorts, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_iff] at k
  have mem {i} (hi : i ∈ S ++ P ++ O ++ []) (s : (Dump.run { D with constants := (D.constants.set 129 (cpu &&& 280)).set 109 cpu } i).secret = true) : i ∈ S := (List.mem_append.1 (show i ∈ S ++ (P ++ O) by simpa only [List.append_nil, List.append_assoc] using hi)).resolve_right fun m => nomatch (k.1.2 i m).symm.trans s
  refine Q.further (fun i hi => ⟨(k.2 i (by simpa only [List.append_nil] using hi)).1, fun s => ⟨(k.1.1.1 i (mem hi s)).1.2, by simpa using (k.1.1.1 i (mem hi s)).2⟩⟩) (both fun dit hd v _ i hi s => ?_)
  obtain ⟨c, y, a, o, r, -⟩ := runs _ (mode_mem cpu hd) v i (mem hi s)
  rw [if_pos (by rw [Text.run_with] at s; show ((inMode D _ cpu v).run i).secret = true; rw [show inMode D _ cpu v = { D with constants := _ } from rfl, Text.run_with]; exact s)] at a
  exact ⟨c, y, _, .of_over a.1, o, r, a.2.1⟩
end

end NistP.Small.Across
