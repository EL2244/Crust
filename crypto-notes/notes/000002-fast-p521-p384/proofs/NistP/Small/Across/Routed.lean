import NistP.Small.Across.Room
import NistP.Small.Across.Chosen
import NistP.Small.Across.QuietFields
import NistP.Small.Routine.Serves
import NistP.Small.RoutineA64.Sound
/-! # The crossing for curves that have routines -/
namespace NistP.Small.Across
open Isa Isa.Core Isa.X86 Aeneas.Join
set_option maxRecDepth 100000
set_option exponentiation.threshold 700
variable {env : Isa.Core.Env} {C : Curve} {R : C.S} {X : Format C.p} {D : Dump} {c : ℕ}

def agree (D : Dump) (paces : ℕ → List ℕ) : Bool := (99 :: D.numbers).all fun i => ((Paces.routed D paces).of (if i = 99 then wipeRun D else D.runOf i)).all (paces i).contains

theorem agree_elim {paces} (h : agree D paces) : (∀ v ∈ (Paces.routed D paces).of (wipeRun D), v ∈ paces 99) ∧ ∀ i ∈ D.numbers, ∀ v ∈ (Paces.routed D paces).of (D.runOf i), v ∈ paces i := by
  simp only [agree, List.all_eq_true, List.contains_iff_mem] at h
  refine ⟨h 99 (.head _), fun i hi => ?_⟩
  have := h i (.tail _ hi)
  rwa [if_neg (by rintro rfl; simp [Dump.numbers] at hi)] at this

theorem choice_of {l : List ℕ} (e : l[169]? = some c) (q : ℕ × ℕ → Bool) (h : ∀ a b, q (169, a) = q (169, b)) : (((l.zipIdx.map (·.swap)).filter q).lookup 169).getD 0 = if q (169, 0) then c else 0 := by
  have m : (169, c) ∈ l.zipIdx.map (·.swap) := List.mem_map.2 ⟨(c, 169), List.mem_zipIdx_iff_getElem?.2 e, rfl⟩
  cases z : ((l.zipIdx.map (·.swap)).filter q).lookup 169 with
  | none => rw [if_neg fun k => by simpa using List.lookup_eq_none_iff.1 z _ (List.mem_filter.2 ⟨m, (h _ _).trans k⟩)]; rfl
  | some v =>
    obtain ⟨a, b⟩ := List.mem_filter.1 (lookup_mem z)
    obtain ⟨⟨v, j⟩, a', ⟨⟩⟩ := List.mem_map.1 a
    rw [if_pos ((h _ _).trans b)]
    exact Option.some.inj ((List.mem_zipIdx_iff_getElem?.1 a').symm.trans e)

/-- Programs on secrets give no cell as a result and do not read PACE; those that the set leaves alone have the values of PACE of the field. -/
def hushed (D E : Dump) (paces : ℕ → List ℕ) : Bool := E.numbers.all fun i => let r := E.runOf i
  !(r.secret && i < 100) || r.memOut.isEmpty && !r.memIn.contains 119 && (E.own.contains i || (D.runOf i).secret && !(X86.routed (D.runOf i)) && !(D.runOf i).asksChoice && (paces i).all (Paces.low.of (D.runOf i)).contains)

theorem hushed_elim {E paces i} (b : hushed D E paces) (hi : i ∈ E.numbers) (s : ((E.runOf i).secret && i < 100) = true) : ((E.runOf i).memOut = [] ∧ 119 ∉ (E.runOf i).memIn) ∧
    (i ∈ E.own ∨ (((D.runOf i).secret = true ∧ X86.routed (D.runOf i) = false) ∧ (D.runOf i).asksChoice = false) ∧ ∀ v ∈ paces i, v ∈ Paces.low.of (D.runOf i)) := by
  have := List.all_eq_true.1 b i hi
  simpa only [s, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, Bool.not_eq_true', List.contains_iff_mem, List.all_eq_true, List.contains_eq_mem, decide_eq_false_iff_not, decide_eq_true_eq] using this

section
open Small.X86 Small.X86.Routine
variable {f free wide mask v S}

def depth86 (c : ℕ) (l : List ℕ) (out : ℕ) : ℕ := let r : Run := { prog := l, consts := [], secret := out != 0 }; if r.opens then stack86 else depth { r with consts := [(169, if routed r then c else 0)] } + 120

theorem routed86 {T : Routines} [Routines] {R' n} (M : @Assembly T Paces.low env machine [sysV] (entry86 f) S (call86 f) C D R' X free) (cl : closed D) (cl' : closed (D.chosen c)) (len : 169 < D.constants.length)
    (p0 : D.has 2 = false ∧ D.has 3 = false ∧ D.has 6 = false) (s : @sound (.routed (D.chosen c) (below n (pacesAt (D.chosen c) mask v))) (D.chosen c)) (a : agree (D.chosen c) (below n (pacesAt (D.chosen c) mask v)))
    (k : (99 :: D.numbers).all fun i => (D.chosen c).own.contains i || !routed (D.runOf i) && (below n (pacesAt (D.chosen c) mask v) i).all fun u => (pacesOf i).contains u || D.divides && (above i).contains u)
    (lows : D.numbers.all fun i => (pacesOf i).all (Paces.low.of (D.runOf i)).contains)
    (served : (∀ u ∈ pacesAt (D.chosen c) mask v 99, Cleans env machine sysV (call machine (field f) (wipeRun ((D.chosen c).paced u))) wide) ∧
      ∀ i ∈ (D.chosen c).numbers, ∀ u ∈ pacesAt (D.chosen c) mask v i, Serves env machine sysV (call machine (field f)) C ((D.chosen c).paced u) R X i)
    (own : ∀ i ∈ (D.chosen c).own, ∀ u ∈ pacesAt (D.chosen c) mask v i, Told env machine sysV (call machine (field f) (((D.chosen c).paced u).runOf i)))
    (high : D.divides → ∀ i ∈ D.numbers, ∀ u ∈ above i, Told env machine sysV (call machine (field f) ((D.paced u).runOf i))) :
    @AssemblyBy _ (.routed (D.chosen c) (below n (pacesAt (D.chosen c) mask v))) env machine [sysV] (entry86 f) (depth86 c) (call86 f) C (D.chosen c) R X free :=
  letI := Paces.routed (D.chosen c) (below n (pacesAt (D.chosen c) mask v))
  { some := by simp
    form := @AssemblyAt.form T Paces.low _ _ _ _ _ _ _ _ _ _ _ M
    deep := fun r u e s => by
      have z := choice_of (l := ((D.chosen c).paced u).constants) (c := c) (by simp [Dump.paced, Dump.chosen, len]) (fun e => e.1 != 109 && e.1 != 129 && ((field f).ifma || e.1 != 119) && (routed r || e.1 != 169)) fun _ _ => rfl
      rw [← e] at z
      replace s : level r.prog r.secret r.out = true := s
      have q (x y) : routed { prog := r.prog, consts := x, secret := y } = routed r := rfl
      simp only [level, q, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at s
      unfold call86 depth86; dsimp only
      have o (x y) : Run.opens { prog := r.prog, consts := x, secret := y } = r.opens := rfl
      have o' (x) : Run.opens { r with consts := x } = r.opens := rfl
      cases op : r.opens <;> simp only [o, op, if_true, if_false, Bool.false_eq_true]
      simp only [call, depth, z, q, o, o', op, List.lookup_cons_self, Option.getD_some]
      rcases s with s | ⟨⟨s, -⟩, n⟩
      · simp [s]
      · simp only [s, n, if_true]; simp [margin]
    sound := s
    serves := List.forall_mem_singleton.2 fun u i hi hv => by
      rw [Serves, call86_run cl' u hi, ← Serves]; exact served.2 i hi u (List.mem_filter.1 ((agree_elim a).2 i hi u hv)).1
    told := List.forall_mem_singleton.2 fun u i hi hv => by
      replace hv := (agree_elim a).2 i hi u hv
      rw [call86_run cl' u hi]
      by_cases o : i ∈ (D.chosen c).own; · exact own i o u (List.mem_filter.1 hv).1
      simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at k lows
      obtain ⟨x, y⟩ := (k i (.tail _ hi)).resolve_left o
      rw [paced_chosen, run_chosen (D := D.paced u) p0 o, run_paced, call_chosen (D := D.paced u) x c, ← run_paced]
      exact (y u hv).elim (fun q => call86_run cl u hi ▸ @AssemblyAt.told T Paces.low _ _ _ _ _ _ _ _ _ _ _ M _ (.head _) u i hi (lows i hi u q)) fun q => high q.1 i hi u q.2
    cleans := List.forall_mem_singleton.2 fun u hv => let w := served.1 u (List.mem_filter.1 ((agree_elim a).1 u hv)).1; call86_wipe ▸ ⟨⟨_, w⟩, let ⟨_, _, _, a, o, r, _⟩ := w; .sysV (.of_valid a o rfl) o r⟩ }

theorem own_told86 [Routines] {R : ℕ} {E : Dump} {d F one paces l} {l' : List ℕ} (hl : Loaded env machine) (P : Planned env machine C R X F d) (a : (each one paces 0 l).all (caseOk machine F X.le d E))
    (b : ∀ i ∈ l', ∀ u ∈ paces i, X86.Leaves env machine C R X F (E.paced u) i) (k : E.own.all fun i => i < 100 && (l.contains i && (E.run i).secret || l'.contains i && (E.run i).out == 0)) :
    ∀ i ∈ E.own, ∀ u ∈ paces i, Told env machine sysV (call machine F ((E.paced u).runOf i)) := fun i hi u hu => by
  have := List.all_eq_true.1 k i hi
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem, beq_iff_eq] at this
  rw [Dump.runOf, if_pos this.1]
  rcases this.2 with ⟨m, s⟩ | ⟨m, s⟩
  · obtain ⟨_, x, y⟩ := each_elim a m (by rwa [Nat.zero_add])
    exact secret_told hl P y x (by rw [Dump.run_paced]; exact s)
  · obtain ⟨-, y, a, -⟩ := b i m u hu
    exact .of_settled86 a (by rw [Dump.run_paced]; exact s)

theorem high_told86 [Routines] {R : ℕ} {d F} {l : List ℕ} (hl : Loaded env machine) (P : Planned env machine C R X F d) (b : ∀ i ∈ l, ∀ u ∈ higher i, X86.Leaves env machine C R X F (D.paced u) i)
    (g : (each [] higher 100 (List.range (D.form.size + 1))).all (digestOk machine F X.le d D)) (z : D.numbers.all fun i => 100 ≤ i || higher i == [] || l.contains i && (D.run i).out == 0) :
    ∀ i ∈ D.numbers, ∀ u ∈ higher i, Told env machine sysV (call machine F ((D.paced u).runOf i)) := fun i hi u hu => by
  by_cases lt : i < 100
  · have := List.all_eq_true.1 z i hi
    simp only [Nat.not_le.2 lt, List.ne_nil_of_mem hu, decide_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq, false_or, Bool.and_eq_true, List.contains_iff_mem] at this
    obtain ⟨-, y, a, -⟩ := b i this.1 u hu
    rw [Dump.runOf, if_pos lt]
    exact .of_settled86 a (by rw [Dump.run_paced]; exact this.2)
  · obtain ⟨n, hn, rfl⟩ := digest_of hi lt
    obtain ⟨vs, a, b⟩ := each_elim g (List.mem_range.2 (Nat.lt_succ_of_le hn)) hu
    simp only [Dump.runOf, show ¬ 100 + n < 100 by omega, if_false, Nat.add_sub_cancel_left]
    exact digest_told hl P b a

theorem above_told86 [Routines] {R : ℕ} {F} (a : ∀ i ∈ D.numbers, ∀ u ∈ higher i, Told env machine sysV (call machine F ((D.paced u).runOf i)))
    (b : ∀ i ∈ [15], ∀ u ∈ above i, X86.Leaves env machine C R X F (D.paced u) i) (z : (D.run 15).out = 0) : ∀ i ∈ D.numbers, ∀ u ∈ above i, Told env machine sysV (call machine F ((D.paced u).runOf i)) := fun i hi u hu =>
  if e : i = 15 then by
    subst e
    obtain ⟨-, y, k, -⟩ := b 15 (.head _) u hu
    rw [Dump.runOf, if_pos (by decide)]
    exact .of_settled86 k (by rw [Dump.run_paced]; exact z)
  else a i hi u (by simpa [above, e] using hu)

theorem silent_routed86 [Routines] {paces} (Z : @Silent Paces.low env machine [sysV] (call86 f) D) (cl : closed D) (cl' : closed (D.chosen c)) (p0 : D.has 2 = false ∧ D.has 3 = false ∧ D.has 6 = false) (a : agree (D.chosen c) paces) (b : hushed D (D.chosen c) paces)
    (own : ∀ i ∈ (D.chosen c).own, ∀ u ∈ paces i, Keeps env machine C X (field f) ((D.chosen c).paced u) i) : @Silent (.routed (D.chosen c) paces) env machine [sysV] (call86 f) (D.chosen c) :=
  letI := Paces.routed (D.chosen c) paces
  { wipes := List.forall_mem_singleton.2 fun u i hi hv s => by
      replace hv := (agree_elim a).2 i hi u hv
      have lt : i < 100 := of_decide_eq_true (Bool.and_eq_true_iff.1 s).2
      rw [call86_run cl' u hi]
      by_cases o : i ∈ (D.chosen c).own
      · have := own i o u hv
        rw [Dump.runOf, if_pos lt] at s ⊢
        rw [Keeps, if_pos (by rw [Dump.run_paced]; exact (Bool.and_eq_true_iff.1 s).1)] at this
        obtain ⟨c, y, a, o, r, w, -⟩ := this
        exact ⟨c, y, _, .of_over a, o, r, w⟩
      obtain ⟨⟨⟨x, y⟩, -⟩, z⟩ := (hushed_elim b hi s).2.resolve_left o
      rw [paced_chosen, run_chosen (D := D.paced u) p0 o, run_paced, call_chosen (D := D.paced u) y c, ← run_paced, ← call86_run cl u hi]
      exact @Silent.wipes Paces.low _ _ _ _ _ Z _ (.head _) u i hi (z u hv) (by simp [x, lt])
    bare := fun i hi s => (hushed_elim b hi s).1 }
end

section
open Small.A64 Small.A64.Routed
variable {F S free}

def depth64 (c : ℕ) (l : List ℕ) (_ : ℕ) : ℕ := let r : Run := { prog := l, consts := [] }; deep { r with consts := [(169, if r.asksChoice then c else 0)] } + 16 + A64.frame machine

theorem rest64 (p0 : D.has 2 = false ∧ D.has 3 = false ∧ D.has 6 = false) {i u} (o : i ∉ (D.chosen c).own) (x : (D.runOf i).asksChoice = false) :
    call machine F (((D.chosen c).paced u).runOf i) = call machine F ((D.paced u).runOf i) := by
  rw [X86.Routine.paced_chosen, run_chosen (D := D.paced u) p0 o, call_chosen (D := D.paced u) (by rw [run_paced]; exact x) (consts_runOf ..)]

theorem routed64 {T : Routines} [Routines] {R'} (M : @Assembly T Paces.low env machine abis (entry64 F) S (call machine F) C D R' X free) (len : 169 < D.constants.length)
    (p0 : D.has 2 = false ∧ D.has 3 = false ∧ D.has 6 = false) (s : @sound (.routed (D.chosen c) pacesOf) (D.chosen c)) (a : agree (D.chosen c) pacesOf)
    (k : D.numbers.all fun i => (D.chosen c).own.contains i || !(D.runOf i).asksChoice && (pacesOf i).all (Paces.low.of (D.runOf i)).contains)
    (serves : ∀ dit ∈ [(0 : W), 1], ∀ u, ∀ i ∈ D.numbers, Serves env machine (aapcs dit) (call machine F) C ((D.chosen c).paced u) R X i)
    (cleans : ∀ dit ∈ [(0 : W), 1], ∀ u, Cleans env machine (aapcs dit) (call machine F (wipeRun ((D.chosen c).paced u))))
    (own : ∀ dit ∈ [(0 : W), 1], ∀ u, ∀ i ∈ (D.chosen c).own, Told env machine (aapcs dit) (call machine F (((D.chosen c).paced u).runOf i))) :
    @AssemblyBy _ (.routed (D.chosen c) pacesOf) env machine abis (entry64 F) (depth64 c) (call machine F) C (D.chosen c) R X free :=
  letI := Paces.routed (D.chosen c) pacesOf
  { some := by simp [abis]
    form := @AssemblyAt.form T Paces.low _ _ _ _ _ _ _ _ _ _ _ M
    deep := fun r u e _ => by
      have z := choice_of (l := ((D.chosen c).paced u).constants) (c := c) (by simp [Dump.paced, Dump.chosen, len]) (!(unasked r).contains ·.1) fun _ _ => rfl
      rw [← e] at z
      have q (x) : Run.asksChoice { prog := r.prog, consts := x } = r.asksChoice := rfl
      simp only [call, depth64, deep, z, q, List.lookup_cons_self, Option.getD_some]
      cases h : r.asksChoice <;> simp [unasked, h]
    sound := s
    serves := both fun dit hd u i hi _ => serves dit hd u i hi
    told := both fun dit hd u i hi hv => by
      by_cases o : i ∈ (D.chosen c).own; · exact own dit hd u i o
      simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at k
      obtain ⟨x, y⟩ := (k i hi).resolve_left o
      rw [rest64 p0 o x]
      exact @AssemblyAt.told T Paces.low _ _ _ _ _ _ _ _ _ _ _ M _ (by simp [abis] at hd ⊢; rcases hd with rfl | rfl <;> simp) u i hi (y u ((agree_elim a).2 i hi u hv))
    cleans := both fun dit hd u hv => ⟨⟨_, cleans dit hd u⟩, by
      rw [X86.Routine.paced_chosen, show call machine F (wipeRun ((D.paced u).chosen c)) = call machine F (wipeRun (D.paced u)) from
        call_chosen (r := wipeRun (D.paced u)) (by simp [wipeRun, Run.asksChoice, decodeAll, decode]) rfl]
      exact (@AssemblyAt.cleans T Paces.low _ _ _ _ _ _ _ _ _ _ _ M _ (by simp [abis] at hd ⊢; rcases hd with rfl | rfl <;> simp) u ((agree_elim a).1 u hv)).2⟩ }

theorem own_told64 [Routines] {R : ℕ} {p d} {U : Setup} {groups : List (List A64.Mode)} (hl : Loaded env p) (P : Planned (onlyEnv (offered 0) env) (A64.only (offered 0) p) C R X d)
    (h : groups.all fun ms => D.own.all (programPasses p (A64.only early p) (A64.only steady p) (A64.only (offered 0) p) (A64.only (offered 8) p) (A64.only (offered 16) p) U d D ms))
    (left : ∀ m ∈ groups.flatten, ∀ cpu pace, ∀ i ∈ D.own.filter publics.contains, ∃ f, Settled env p (aapcs m.2) (call p U.F ((inMode D m.1 cpu pace).run i)) f)
    (k : D.own.all fun i => (D.run i).secret || publics.contains i && (D.run i).out == 0) :
    ∀ m ∈ groups.flatten, ∀ cpu pace, ∀ i ∈ D.own, Told env p (aapcs m.2) (call p U.F ((inMode D m.1 cpu pace).run i)) := fun m hm cpu pace i hi => by
  obtain ⟨ms, a, b⟩ := of_groups h hm hi
  unfold programPasses at b
  obtain ⟨f, e⟩ := foundOk_elim b
  replace e := (Bool.and_eq_true_iff.1 e).1
  obtain ⟨G, -, r⟩ := runPasses_sound hl P e
  have cut := cut_of (F := G) (run_cut e m a)
  replace r := r m a
  rw [← call_run (a := cpu) (b := pace)] at r cut
  have := List.all_eq_true.1 k i hi
  by_cases s : (D.run i).secret
  · rw [kind, if_pos s] at r
    obtain ⟨c, v, o, t, sp, w, -⟩ := Runs.ends r nofun
    exact .of_tidy v o t cut (w rfl) ⟨c, _, v, o, t, sp⟩
  · simp only [s, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
    have z : (call p U.F ((inMode D m.1 cpu pace).run i)).out = 0 := by simpa only [call, inMode, A64.run_with] using this.2
    obtain ⟨c, v, o, t, sp, -⟩ := Runs.ends r fun _ => z
    obtain ⟨y, a⟩ := left m hm cpu pace i (List.mem_filter.2 ⟨hi, this.1⟩)
    exact .of_settled a z ⟨c, _, v, o, t, sp⟩

theorem silent_routed64 (Z : @Silent Paces.low env machine abis (call machine F) D) (p0 : D.has 2 = false ∧ D.has 3 = false ∧ D.has 6 = false) (a : agree (D.chosen c) pacesOf) (b : hushed D (D.chosen c) pacesOf)
    (own : ∀ dit ∈ [(0 : W), 1], ∀ u, ∀ i ∈ (D.chosen c).own, ∃ spec, Keeps env machine dit (call machine F (((D.chosen c).paced u).run i)) spec) : @Silent (.routed (D.chosen c) pacesOf) env machine abis (call machine F) (D.chosen c) :=
  letI := Paces.routed (D.chosen c) pacesOf
  { wipes := both fun dit hd u i hi hv s => by
      replace hv := (agree_elim a).2 i hi u hv
      have lt : i < 100 := of_decide_eq_true (Bool.and_eq_true_iff.1 s).2
      by_cases o : i ∈ (D.chosen c).own
      · obtain ⟨_, c, y, a, o, r, -⟩ := own dit hd u i o
        rw [Dump.runOf, if_pos lt] at s ⊢
        rw [if_pos (by show (Dump.run _ i).secret = true; rw [Dump.run_paced]; exact (Bool.and_eq_true_iff.1 s).1)] at a
        exact ⟨c, y, _, .of_over a.1, o, r, a.2.1⟩
      obtain ⟨⟨⟨x, -⟩, y⟩, z⟩ := (hushed_elim b hi s).2.resolve_left o
      rw [rest64 p0 o (by simpa using y)]
      exact @Silent.wipes Paces.low _ _ _ _ _ Z _ (by simp [abis] at hd ⊢; rcases hd with rfl | rfl <;> simp) u i hi (z u hv) (by simp [x, lt])
    bare := fun i hi s => (hushed_elim b hi s).1 }
end

theorem chosen_for (D : Dump) (c cpu v : ℕ) : (Dump.chosen { D with constants := (D.constants.set 129 (cpu &&& 280)).set 109 cpu } c).paced v = A64.inMode (D.chosen c) (cpu &&& 280) cpu v := by
  rw [X86.Routine.paced_chosen, A64.Routed.mode_chosen]; rfl
theorem own_run {E : Dump} {i} (h : i ∈ D.own) : E.run i = E.runOf i := (if_pos (by unfold Dump.own at h; split_ifs at h <;> simp at h <;> omega)).symm

/-- Room on the stack for the routines that c names -/
def room86 (c : ℕ) : ℕ := 4096 * max (c % 256) (c / 256 % 256) + 256 + 120
def room64 (c : ℕ) : ℕ := 4096 * max (c % 256) (c / 256 % 256) + 16 + A64.frame A64.machine

variable [Paces] {fr entry S symbol} {more : ℕ → List Edge.Val} {j}
theorem met86 (t : told D) (m : moderate X86.machine sysV S) (hj : j < 2) : ∃ env, Loaded env X86.machine ∧ ∀ skew control, ∃ place Y, ForeignOn (Asked D fr) env X86.machine entry S [sysV] symbol (more skew) control place Y ∧
    ∀ x, x.Shares j → (place x).2 (X86.machine.data.length + 4 + j) = (place x).2 (X86.machine.data.length + 6) :=
  (aliased_met m (by decide) (by decide) (asked_tells t) hj).imp fun _ h => ⟨h.1, fun _ c => let ⟨pl, Y, a, b⟩ := h.2 entry c; ⟨pl, Y, a _ _, b⟩⟩
theorem met64 (t : told D) (m : moderate A64.machine (A64.aapcs 0) S) (hj : j < 2) : ∃ env, Loaded env A64.machine ∧ ∀ skew control, ∃ place Y, ForeignOn (Asked D fr) env A64.machine entry S abis symbol (more skew) control place Y ∧
    ∀ x, x.Shares j → (place x).2 (A64.machine.data.length + 4 + j) = (place x).2 (A64.machine.data.length + 6) :=
  (aliased_met m rfl rfl (asked_tells t) hj).imp fun _ h => ⟨h.1, fun _ c => let ⟨pl, Y, a, b⟩ := h.2 entry c
    ⟨pl, Y, fun x μ pr w t a' b' o q i => (a _ _ x μ pr w t a' b' o q i).imp_left fun z => by rw [List.mem_singleton.1 z]; exact .head _, b⟩⟩
theorem blind86 (m : moderate X86.machine sysV S) : ∃ env, Loaded env X86.machine ∧ ∀ skew control, ∃ place Y, Blind D place ∧ ForeignOn (Asked D fr) env X86.machine entry S [sysV] symbol (more skew) control place Y :=
  (foreign_met m (by decide)).imp fun _ h => ⟨h.1, fun _ c => let ⟨_, Y, a⟩ := h.2 entry symbol c; ⟨_, Y, fun _ _ _ _ _ _ _ _ _ => rfl, (a _).picked⟩⟩
theorem blind64 (m : moderate A64.machine (A64.aapcs 0) S) : ∃ env, Loaded env A64.machine ∧ ∀ skew control, ∃ place Y, Blind D place ∧ ForeignOn (Asked D fr) env A64.machine entry S abis symbol (more skew) control place Y :=
  (foreign_met m rfl).imp fun _ h => ⟨h.1, fun _ c => let ⟨_, Y, a⟩ := h.2 entry symbol c; ⟨_, Y, fun _ _ _ _ _ _ _ _ _ => rfl, ((a _).mono (by simp [abis])).picked⟩⟩

end NistP.Small.Across
