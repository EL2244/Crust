import NistP.Small.Routine.Sound
import NistP.Small.RoutineA64.Parts
import NistP.Small.RoutineA64.CutArith
import NistP.Small.A64.Writers
import NistP.Small.A64.Returned
import NistP.Small.Served.Chosen
import NistP.Small.A64.Settled
import NistP.Small.Extra.AnyBound
import NistP.Entries.Provides
/-! # The programs that call routines keep their promises on AArch64 -/
namespace NistP.Small.A64.Routed
open Classical Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word Isa.A64 NistP.SmallBase NistP.Small.Inv NistP.Shell
open NistP.Small.X86 (Routine Parts Limbs limbs384 limbs521)
open NistP.Small.X86.Routine NistP.Small.X86.Tuned
set_option exponentiation.threshold 700
set_option maxHeartbeats 400000

/-- The routine meets the contract of a function on words by the procedure call standard, for a function that multiplies. -/
def Provided {C : Curve} (r : Routine) (L : Limbs C) (env : Env) (p : Program) : Prop := ∃ f, r.Multiplies L f ∧ ∀ F : Calls, F.fn 0 = f → (Routed.use r p).Valid env p F

theorem scalar_ok {k : List W} (l : k.length = 9) : cut.scalar.eval none' (-1 :: k) = k := by
  let F : Calls := ⟨fun _ => cut.scalar.eval none', fun _ _ => True⟩
  have i : Inlines F (Trie.nil.set 1 cut.scalar) := fun i g e x => by
    simp only [Trie.get_set] at e
    split at e; · cases e; exact (eval_congr (by decide +kernel : callsBelow 0 cut.scalar.body = true) (fun _ c => absurd c (Nat.not_lt_zero _)) x).1
    simp at e
  have e := sameFn_sound (f := ⟨9, [.app 1 (.c (-1) :: nodes 0 9) 9], nodes 9 9⟩) (g := ⟨9, [], nodes 0 9⟩) (d := 2) i (by decide +kernel) k
  obtain ⟨σ, s, a, z⟩ := opened (F := F) ⟨9, [.app 1 (.c (-1) :: nodes 0 9) 9], nodes 9 9⟩ k (by decide) l
  obtain ⟨τ, -, b, y⟩ := opened (F := F) ⟨9, [], nodes 0 9⟩ k (by decide) l
  rw [z, y] at e
  simp only [Sat, Stmt.Sat, List.map_cons, nodes_eval, evC, F] at s a b e
  rw [← b, ← seg_of s.1 rfl, ← a] at e
  exact e

theorem words_ok {r : List W} (l : r.length = 9) (h : P521.Cls 8 r) : Small.number (cut.words.eval none' r) < 2 * NistP.P521.p ∧ (Small.number (cut.words.eval none' r) : NistP.P521.F) = P521.fe r := by
  have w : wsum at58 r = P521.lv r := by simpa [l, at58] using val_wsum 58 r 0
  obtain ⟨n, t, e⟩ := through1 (CutArith.words.refines none') (gs := [.limbs (List.range 9) at58 (P521.bound (8 * (2 ^ 58 + 2 ^ 16)) (8 * (2 ^ 57 + 2 ^ 16))) none]) (o := .result (List.range 9) (some (2 * params521.p))) (k := 9) (c := 1)
    (by decide +kernel) (by decide +kernel) (x := r) (ns := [P521.lv r]) (.cons ⟨by rw [words_all l]; exact ⟨l, below_zip.1 h, nofun⟩, by rw [words_all l, w]⟩ .nil)
  have m : (cut.words.eval none' r).length = 9 := rfl
  rw [Cert.Inv.range_map_getD m] at t
  have t := result_holds t
  rw [words_all m] at t
  obtain ⟨_, a, b⟩ := CutArith.words.steps ((P521.lv r : ℕ) : ZMod params521.p)
  refine ⟨t.1 ▸ t.2 _ rfl, ?_⟩
  rw [t.1]
  show ((n : ℕ) : ZMod params521.p) = (P521.lv r : ℕ)
  simpa [b, a] using e

theorem conv521 : Converts limbs521 Routed.parts521 :=
  ⟨by decide +kernel, ⟨rfl, rfl, rfl⟩, fun k l _ => (congrArg wv (Routed.scalar_ok l)).trans (val_number k), fun _ l h => ⟨(limbs_ok l h).1, congrArg Nat.cast (limbs_ok l h).2⟩, fun _ => Routed.words_ok⟩
theorem conv384 : Converts limbs384 Routed.parts384 :=
  ⟨by decide +kernel, ⟨rfl, rfl, rfl⟩, fun k l h => by
    rw [← six l (h.trans (NistP.P384.n_lt_p.trans (by decide +kernel))), ← congrArg (List.take 6) (Routed.scalar_ok l)]; exact congrArg wv (List.map_take ..),
    X86.Routine.conv384.limbs, X86.Routine.conv384.words⟩

variable {C : Curve} {R : C.S} {X : Format C.p} {L : Limbs C} {l : Parts} {r : Routine} {f : List W → List W} {env : Env} {p : Program}

theorem handler_ready [Routines] (hl : Loaded env p) (c : Converts L l) (w : r.w = L.w ∧ r.w ≤ 9) (wf : wfBody r.fn.nIn r.fn.body) (e : Routines.fn r.label = values' r l f)
    (hc : ∀ F : Calls, F.fn 0 = f → (Routed.use r p).Valid env p F) {F u x} (h : Routed.handlerOk r p F u l x) : (r.wideReady x).Ok X (ideal C R) env p := by
  unfold Routed.handlerOk at h
  generalize Routed.job r p F u x.1 x.2.1 = j at h
  generalize Routed.use r p = v at h hc
  obtain ⟨_, ⟨_, g⟩, s, k⟩ := Inv.along_some h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at k
  obtain ⟨⟨⟨⟨q, a⟩, n⟩, -⟩, k⟩ := k
  have v := check_sound (F := Routine.calls l f) hl s fun _ hu => (List.mem_singleton.1 hu).symm ▸ hc _ rfl
  rw [q] at v
  refine ⟨g.eval (Routine.calls l f), v.mono (fun x _ s hs => ?_) fun x _ => ?_, fun y M hM fx vs hv pre o ho => ?_⟩
  · exact Entries.pre_of_all (F := Routine.calls l f) (fun _ _ => trivial) a x s hs
  · exact congrArg (g.outs.map <| Atom.eval ·) (by have := nodes_take (Routine.calls l f) g x; rwa [n] at this)
  have := lane_means (X := X) (R := R) c w wf e y M hM fx vs hv pre o ho
  obtain rfl := List.mem_singleton.1 hM
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ho
  replace hj := List.mem_range.1 hj
  have m : ∀ i ∈ List.range' (9 * j) 9, i < 27 := by simp only [List.mem_range'_1]; omega
  replace this : _ = [Small.number _] := this
  show _ = [Small.number _]
  rw [words_range m, ← sameFn_sound (Routine.inlines c f) k, pick_eval, words_range m] at this
  rw [words_range (k := (r.wideReady x).nOut) fun i hi => (m i hi).trans_le (Nat.le_add_right ..)]
  exact this

theorem bound_eval {F : Calls} (x : List W) : boundRef.eval F x = checkAny.eval F x := by
  have last (c : Bool) (o k : W) : Op.eval .mux (Op.eval .ltu (Op.eval .mux (W.ofBool c) (Op.eval .eqz o 0 0) 1) 1 0) k 0 = Op.eval .and k (Op.eval .mux o (Op.eval .sbb 0 0 (W.ofBool c)) 0) 0 := by
    by_cases h : o = 0#64 <;> cases c <;> simp [Op.eval, W.ofBool, h]
    exact BitVec.and_allOnes.symm
  have s := boundRef.nodes_sat F x rfl
  have i := boundRef.nodes_in F x
  have t := checkAny.nodes_sat F x rfl
  have j := checkAny.nodes_in F x
  unfold Fn.eval
  generalize Fn.nodes _ boundRef _ = σ at s i
  generalize Fn.nodes _ _ _ = τ at t j
  simp only [boundRef, checkAny, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map, Sat, Stmt.Sat, Stmt.width, Atom.eval,
    Nat.reduceAdd, Nat.reduceEqDiff, if_true, if_false, List.append_nil] at s i t j ⊢
  simp only [s, t, i 0 (by omega), i 1 (by omega), i 2 (by omega), i 3 (by omega), i 4 (by omega), i 5 (by omega), i 6 (by omega), i 7 (by omega), i 8 (by omega), i 9 (by omega), i 10 (by omega), i 11 (by omega), i 12 (by omega), i 13 (by omega), i 14 (by omega), i 15 (by omega), i 16 (by omega), i 17 (by omega), i 18 (by omega),
    j 0 (by omega), j 1 (by omega), j 2 (by omega), j 3 (by omega), j 4 (by omega), j 5 (by omega), j 6 (by omega), j 7 (by omega), j 8 (by omega), j 9 (by omega), j 10 (by omega), j 11 (by omega), j 12 (by omega), j 13 (by omega), j 14 (by omega), j 15 (by omega), j 16 (by omega), j 17 (by omega), j 18 (by omega)]
  refine congrArg ([·]) ((last _ _ _).trans ?_)
  simp only [Op.eval]
  ac_rfl

theorem bound_ready [Routines] (hl : Loaded env p) {l : List (ℕ × Contract)} (h : l.all (boundOk p)) : ∀ z ∈ l.map boundReady, z.Ok X (ideal C R) env p := List.forall_mem_map.2 fun y m => by
  obtain ⟨_, ⟨_, g⟩, s, k⟩ := Inv.along_some (List.all_eq_true.1 h y m)
  simp only [Bool.and_eq_true, beq_iff_eq] at k
  obtain ⟨⟨⟨q, a⟩, n⟩, k⟩ := k
  let G : Calls := ⟨fun _ _ => [], fun _ _ => True⟩
  refine ⟨checkAny.eval G, show Isa.Valid env p y.2 (fun x => checkAny.eval G (x.take 19)) _ from q ▸ (check_sound (F := G) hl s nofun).mono (fun x _ s hs => ?_) fun x _ => ?_, fun x L hL => List.mem_singleton.1 hL ▸ bound_lane (F := G) true x⟩
  · cases s <;> first | trivial | simpa using List.all_eq_true.1 a _ hs
  · rw [sameFn_sound (Inlines.nil _) k, bound_eval]
    exact congrArg (checkAny.outs.map <| Atom.eval ·) (nodes_take G checkAny x)

/-- The routines for BASE and TIMES give a meaning to these instructions, under which the handlers are units. -/
theorem handled (hl : Loaded env p) (c : Converts L l) {b t : Routine} {D : Dump} (hb : D.has 2 → Routed.Provided b L env p) (ht : D.has 3 → Routed.Provided t L env p) (sm : C.p < 2 ^ 576)
    (k : ((b.w = L.w ∧ b.w ≤ 9) ∧ t.w = L.w ∧ t.w ≤ 9) ∧ (b.point = false ∧ t.point = true) ∧ (wfBody b.fn.nIn b.fn.body ∧ wfBody t.fn.nIn t.fn.body) ∧ b.form = .jac ∧ t.form = .jac ∧ D.consts.hom = false ∧ D.consts.opens = false ∧ b.pub = false ∧ t.pub = false)
    {F u x y} (hx : List.all x (Routed.handlerOk b p F u l)) (hy : List.all y (Routed.handlerOk t p F u l)) (e : (D.has 2 ∨ x = []) ∧ (D.has 3 ∨ y = [])) :
    ∃ _ : Routines, Wholes C D.consts ∧ ∀ (X : Format C.p) R, ∀ z ∈ x.map b.wideReady ++ y.map t.wideReady, z.Ok X (ideal C R) env p := by
  choose! f hf uf using hb
  choose! g hg ug using ht
  letI T : Routines := ⟨fun n => if n = "base" then values' b l f else values' t l g⟩
  have eb : Routines.fn b.label = values' b l f := by rw [label, k.2.1.1, k.2.2.2.2.2.2.2.1]; rfl
  have et : Routines.fn t.label = values' t l g := by rw [label, k.2.1.2, k.2.2.2.2.2.2.2.2]; rfl
  refine ⟨T, ⟨fun h => (gives_of c k.1.1.1 sm (hf h) eb).whole ⟨k.2.1.1.symm, iff_of_true (by simp [Expect.onBase, k]) k.2.2.2.1⟩ k.2.2.2.2.2.2.2.1,
    fun h => (gives_of c k.1.2.1 sm (hg h) et).whole ⟨k.2.1.2.symm, iff_of_true rfl k.2.2.2.2.1⟩ k.2.2.2.2.2.2.2.2, fun h => absurd (k.2.2.2.2.2.2.1.symm.trans h) nofun⟩, fun X R => List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun z hz => ?_, List.forall_mem_map.2 fun z hz => ?_⟩⟩
  · exact Routed.handler_ready hl c k.1.1 k.2.2.1.1 eb (uf (e.1.resolve_right (List.ne_nil_of_mem hz))) (List.all_eq_true.1 hx z hz)
  · exact Routed.handler_ready hl c k.1.2 k.2.2.1.2 et (ug (e.2.resolve_right (List.ne_nil_of_mem hz))) (List.all_eq_true.1 hy z hz)

theorem reducing_means [Routines] {U : Setup} {F : Calls} (h : ∀ i, Means X (ideal C R) (F.fn i) (U.width i) (U.base i))
    (w : U.width 3 = 9 ∧ (reducing U).base 3 = one "reduce" [.const U.F.p, .data 0 (nine 0)] 9) (k : Means X (ideal C R) (F.fn (baseOf "reduceP")) 9 (one "reduce" [.const U.F.p, .data 0 (nine 0)] 9)) (i : ℕ) : Means X (ideal C R) (F.fn i) ((reducing U).width i) ((reducing U).base i) := by
  by_cases e : bases.getD i "" = "reduceP"
  · obtain rfl : i = 3 := by
      by_cases l : i < bases.length
      · exact (by decide +kernel : ∀ i < bases.length, bases.getD i "" = "reduceP" → i = 3) i l e
      · rw [List.getD_eq_default _ _ (by omega)] at e; exact absurd e (by decide)
    rw [show (reducing U).width 3 = 9 from w.1, w.2]; exact k
  · have := h i
    simp only [Setup.base, reducing, if_neg e] at this ⊢
    exact this

section
variable [Routines] {R : ℕ} {U : Setup} {d : Done} {D : Dump} {groups : List (List Mode)} {c : ℕ}

/-- What holds of run i in the mode m -/
def Kept (env : Env) (p : Program) (C : Curve) (R : C.S) (X : Format C.p) (F : Field) (E : Dump) (m : Mode) (i : ℕ) : Prop :=
  let g := call p F (E.run i)
  Keeps env p m.2 g (Promise C E X i) ∧ (g.secret → m.1.testBit 3 → UnderDit env p (aapcs m.2) g true) ∧ Offered env p g m ∧ Serves env p (aapcs m.2) (call p F) C E R X i

theorem own_kept (hl : Loaded env p) (P : Planned (onlyEnv (offered 0) env) (only (offered 0) p) C R X d) (le : U.le = X.le) (ok : D.Ok C R)
    (h : groups.all fun ms => D.own.all (programPasses p (only early p) (only steady p) (only (offered 0) p) (only (offered 8) p) (only (offered 16) p) U d D ms)) :
    ∀ m ∈ groups.flatten, ∀ cpu pace, ∀ i ∈ D.own, Kept env p C R X U.F (inMode D m.1 cpu pace) m i := fun m hm cpu pace i hi => by
  obtain ⟨_, a, b⟩ := of_groups h hm hi
  have lt : i < 100 := by unfold Dump.own at hi; split_ifs at hi <;> simp at hi <;> omega
  obtain ⟨k, u, z⟩ := programPasses_sound hl P b le ok m a cpu pace
  obtain ⟨f, r, s⟩ := z lt
  exact ⟨k, u, r.2.2, Runs.serves lt r s⟩

omit [Routines] in
theorem mode_chosen (D : Dump) (c m a b : ℕ) : inMode (D.chosen c) m a b = (inMode D m a b).chosen c := by
  simp only [inMode, Dump.chosen, List.set_comm (i := 169) _ _ (show 169 ≠ 129 by decide), List.set_comm (i := 169) _ _ (show 169 ≠ 109 by decide), List.set_comm (i := 169) _ _ (show 169 ≠ 119 by decide)]

omit [Routines] in
/-- A call without routines does not ask for CHOICE. -/
theorem call_chosen {F} {r : Run} (h : r.asksChoice = false) (e : r.consts = D.constants.zipIdx.map (·.swap)) : call p F { r with consts := (D.chosen c).constants.zipIdx.map (·.swap) } = call p F r := by
  have : ((D.chosen c).constants.zipIdx.map (·.swap)).filter (!(unasked r).contains ·.1) = r.consts.filter (!(unasked r).contains ·.1) :=
    e ▸ filter_set (q := (!(unasked r).contains ·)) _ 0 169 (by simp [unasked, h])
  simp only [call, show ∀ l, unasked { r with consts := l } = unasked r from fun _ => rfl, this]

omit [Routines] in
theorem wipe_chosen {F m a b} : call p F (wipeRun (inMode D m a b)) = call p F (wipeRun (inMode (D.chosen c) m a b)) := by
  rw [mode_chosen]; exact (call_chosen (r := wipeRun (inMode D m a b)) (by simp [wipeRun, Run.asksChoice, decodeAll, decode]) rfl).symm

/-- STATUS: with the routines that c names, all runs compute their programs. -/
theorem serves_chosen {F m cpu pace} {A : Abi} (p0 : D.has 2 = false ∧ D.has 3 = false ∧ D.has 6 = false) (q : D.numbers.all fun i => i ∈ (D.chosen c).own || !(D.runOf i).asksChoice)
    (own : ∀ i ∈ (D.chosen c).own, Serves env p A (call p F) C (inMode (D.chosen c) m cpu pace) R X i) (rest : ∀ i ∈ D.numbers, Serves env p A (call p F) C (inMode D m cpu pace) R X i) :
    ∀ i ∈ D.numbers, Serves env p A (call p F) C (inMode (D.chosen c) m cpu pace) R X i := fun i hi => by
  by_cases h : i ∈ (D.chosen c).own
  · exact own i h
  have r : (inMode D m cpu pace).runOf i = { D.runOf i with consts := (inMode D m cpu pace).constants.zipIdx.map (·.swap) } := by unfold Dump.runOf; split; exacts [run_with .., by unfold digestRun; dsimp only [inMode]]
  rw [mode_chosen]
  exact (rest i hi).chosen p0 h (call_chosen (by rw [r]; show (D.runOf i).asksChoice = false; simpa [h] using List.all_eq_true.1 q i hi) (by rw [r]))

/-- What the runs on public data leave -/
theorem own_left (hl : Loaded env p) {R} (P : Planned env p C R X d) (h : groups.all fun ms => (D.own.filter publics.contains).all fun i => leftPasses p U d D ms (·.run i)) :
    ∀ m ∈ groups.flatten, ∀ cpu pace, ∀ i ∈ D.own.filter publics.contains, ∃ f, Settled env p (aapcs m.2) (call p U.F ((inMode D m.1 cpu pace).run i)) f := fun m hm cpu pace i hi => by
  obtain ⟨_, a, b⟩ := of_groups (q := fun ms i => leftPasses p U d D ms (·.run i)) h hm hi
  rw [call_run]; exact leftPasses_sound hl P b m a

/-- The way to autiasp -/
theorem own_arrive (hl : Loaded env (cutAt p)) {R pq} (e : only (offered 0) (cutAt p) = pq) (P : Planned (onlyEnv (offered 0) env) pq C R X d)
    (h : groups.all fun ms => D.own.all fun i => arrivePasses p pq (cutAt p) U d D ms (kind D i) (·.run i)) :
    ∀ m ∈ groups.flatten, ∀ cpu pace, ∀ i ∈ D.own, let r := (inMode D m.1 cpu pace).run i; Arrives env (cutAt p) (authAt p) (call p U.F r) m.2 r.secret := fun m hm cpu pace i hi => by
  obtain ⟨_, a, b⟩ := of_groups (q := fun ms i => arrivePasses p pq (cutAt p) U d D ms (kind D i) (·.run i)) h hm hi
  obtain ⟨_, _, _, x, y, z, -⟩ := arrivePasses_elim hl e P b m a
  intro r
  rw [call_run, show r.secret = (kind D i).over by simp only [r, inMode, run_with, kind]; split <;> simp [*, secret, public']]
  exact arrives_sound hl x y z
end

end NistP.Small.A64.Routed
