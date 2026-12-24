import NistP.Small.Check.ExtraA64
import NistP.Small.Extra.Quiet
import NistP.Small.Extra.Over
import NistP.Small.A64.Writers
import NistP.Small.A64.Settled
/-! # The programs of fastp_extend on AArch64 -/
namespace NistP.Small.A64
variable [Routines]
open Isa Isa.Core Isa.X86 Isa.Sym
variable {env : Env} {p : Program} {C : Curve} {R : ℕ} {X : Format C.p} {U : Setup} {d : Done} {D : Dump} {groups : List (List Mode)} {l : List ℕ}

omit [Routines] in
theorem checkAny_eval {F : Calls} (x : List W) : checkAny.eval F x = Small.checkAny.eval F x := by
  have last (c : Bool) (o k : W) : Op.eval .mux (Op.eval .ltu (Op.eval .mux (W.ofBool c) (Op.eval .eqz o 0 0) 1) 1 0) k 0 = Op.eval .and k (Op.eval .mux o (Op.eval .sbb 0 0 (W.ofBool c)) 0) 0 := by
    by_cases h : o = 0#64 <;> cases c <;> simp [Op.eval, W.ofBool, h]
    exact BitVec.and_allOnes.symm
  have s := checkAny.nodes_sat F x rfl
  have i := checkAny.nodes_in F x
  have t := Small.checkAny.nodes_sat F x rfl
  have j := Small.checkAny.nodes_in F x
  unfold Fn.eval
  generalize Fn.nodes _ checkAny _ = σ at s i
  generalize Fn.nodes _ _ _ = τ at t j
  simp only [checkAny, Small.checkAny, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map, Sat, Stmt.Sat, Stmt.width, Atom.eval,
    Nat.reduceAdd, Nat.reduceEqDiff, if_true, if_false, List.append_nil] at s i t j ⊢
  simp only [s, t, i 0 (by omega), i 1 (by omega), i 2 (by omega), i 3 (by omega), i 4 (by omega), i 5 (by omega), i 6 (by omega), i 7 (by omega), i 8 (by omega), i 9 (by omega), i 10 (by omega), i 11 (by omega), i 12 (by omega), i 13 (by omega), i 14 (by omega), i 15 (by omega), i 16 (by omega), i 17 (by omega), i 18 (by omega),
    j 0 (by omega), j 1 (by omega), j 2 (by omega), j 3 (by omega), j 4 (by omega), j 5 (by omega), j 6 (by omega), j 7 (by omega), j 8 (by omega), j 9 (by omega), j 10 (by omega), j 11 (by omega), j 12 (by omega), j 13 (by omega), j 14 (by omega), j 15 (by omega), j 16 (by omega), j 17 (by omega), j 18 (by omega)]
  refine congrArg ([·]) ((last _ _ _).trans ?_)
  simp only [Op.eval]
  ac_rfl

theorem planned_bounds (hl : Loaded env p) {R : C.S} {rs l l' e} (h : U.plan p rs l = some d) (k : d.units (orBound U) p l' = some e) (ok : e.ok) (s : Sound C R X U)
    (z : ∀ c < 9, X.rep c (.replicate U.F.limbs 0) 0) (hr : ∀ r ∈ rs, r.Ok X (ideal C R) env p) : Planned env p C R X e :=
  plan_sound hl (Done.units_append ((Done.units_map (test := U.test) Sum.inl fun _ _ _ => rfl).trans h) k) ok hr fun F G j t f r ht e => by
    rcases j with j | k
    · exact test_sound s z F G j t f r ht e
    simp only [orBound, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at e
    obtain ⟨⟨l, a⟩, rfl⟩ := e
    refine ⟨fun x L hL => ?_, fun _ => rfl⟩
    have same : (if k then checkAny else reduceAny).eval F x = (boundFn k).eval F x := by
      cases k
      · rw [if_neg Bool.false_ne_true, boundFn, if_neg Bool.false_ne_true]
      · rw [if_pos rfl, boundFn, if_pos rfl, checkAny_eval]
    rw [List.mem_singleton.1 hL, l, alike_sound ht a, same]
    exact bound_lane k x

/-- Run i keeps its promise, on secrets under DIT where MODE has the bit; it computes its program, and uses DIT and sb only where MODE offers them. -/
def Extra (env : Env) (p : Program) (C : Curve) (R : ℕ) (X : Format C.p) (F : Field) (E : Dump) (m : Mode) (i : ℕ) : Prop :=
  let g := call p F (E.run i)
  Keeps env p m.2 g (Promise C E X i) ∧ (g.secret → m.1.testBit 3 → UnderDit env p (aapcs m.2) g true) ∧ Serves env p (aapcs m.2) (call p F) C E R X i ∧ Offered env p g m

theorem extra (hl : Loaded env p) (P : Planned (onlyEnv (offered 0) env) (only (offered 0) p) C R X d) (le : U.le = X.le) (ok : D.Ok C R) (lt : ∀ i ∈ l, i < 100)
    (h : ∀ i ∈ l, groups.all fun ms => programPasses p (only early p) (only steady p) (only (offered 0) p) (only (offered 8) p) (only (offered 16) p) U d D ms i) :
    ∀ m ∈ groups.flatten, ∀ cpu pace, ∀ i ∈ l, Extra env p C R X U.F (inMode D m.1 cpu pace) m i := fun m hm cpu pace i hi => by
  obtain ⟨ms, s, a⟩ := List.mem_flatten.1 hm
  have r := programPasses_sound hl P (List.all_eq_true.1 (h i hi) ms s) le ok m a cpu pace
  obtain ⟨f, ⟨⟨c, v, o, t, -⟩, -, k⟩, s⟩ := r.2.2 (lt i hi)
  refine ⟨r.1, r.2.1, ?_, k⟩
  simp only [Serves, Dump.runOf, if_pos (lt i hi)]
  refine ⟨f, ⟨c, ?_, o, t, by have := lt i hi; omega⟩, s⟩
  have e : (call p U.F ((inMode D m.1 cpu pace).run i)).secret = (D.run i).secret := by simp only [call, inMode, run_with]
  unfold kind at v
  cases z : (D.run i).secret <;> simp only [z, secret, public', if_true, if_false, Bool.false_eq_true] at v
  exacts [.inr ⟨v, by simp [e, z]⟩, .inl v]

theorem extra_left (hl : Loaded env p) {R : C.S} (P : Planned env p C R X d) (a : groups.all fun ms => l.all fun i => leftPasses p U d D ms (·.run i)) :
    ∀ m ∈ groups.flatten, ∀ cpu pace, ∀ i ∈ l, ∃ f, Settled env p (aapcs m.2) (call p U.F ((inMode D m.1 cpu pace).run i)) f := fun m hm cpu pace i hi => by
  obtain ⟨ms, s, hs⟩ := List.mem_flatten.1 hm
  rw [call_run]; exact leftPasses_sound hl P (List.all_eq_true.1 (List.all_eq_true.1 a ms s) i hi) m hs

/-- The run that reads eight digests shows addresses only, under DIT where MODE has the bit, writes T2 and its results alone, and keeps its promise. -/
def Reads (env : Env) (p : Program) (C : Curve) (R : ℕ) (X : Format C.p) (F : Field) (E : Dump) (m : Mode) : Prop := let g := call p F (E.run 98)
  (∃ c f, Isa.Valid env p c f (fun _ => True) ∧ g.secret ∧ g.opens (aapcs m.2) p.data.length c ∧ g.returns (aapcs m.2) p.data.length c ∧ keeps m.2 c ∧ confined p.data.length c g.memOut ∧
    ∀ x, Promise C E X 98 x (f x)) ∧ (m.1.testBit 3 → UnderDit env p (aapcs m.2) g false) ∧ Serves8 env p (aapcs m.2) (call p F) C E R X ∧ Offered env p g m

theorem unwritten_eight {g : Call} {nD c} (h : confined nD c g.memOut) (a : ∀ k ∈ g.memOut, fieldAt ≤ k) (b : ∀ k ∈ g.keeps ++ g.consts.map (·.1), k < slot 19) : g.unwritten nD c := by
  refine List.all_eq_true.2 fun k hk => Option.isNone_iff_eq_none.2 (Option.eq_none_iff_forall_ne_some.2 fun pl e => ?_)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (placeTrie_mem e)
  have t := List.all_eq_true.1 h x hx
  have b := b k hk
  rw [placeTrie_key e] at t
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, List.contains_iff_mem] at t
  rcases t with t | t
  · simp only [Place.key, slot] at t b; omega
  · have := a _ t
    simp only [Place.key, slot, fieldAt] at this b; omega

omit [Routines] in
theorem all_both {α β} {g : List α} {a b : List β} {q : α → β → Bool} (x : g.all fun m => a.all (q m)) (y : g.all fun m => b.all (q m)) : g.all fun m => (a ++ b).all (q m) := by
  simp only [List.all_eq_true, List.mem_append] at *
  exact fun m hm i h => h.elim (x m hm i) (y m hm i)

theorem ok_strided (h : D.Ok C R) (n : ℕ) : (D.strided n).Ok C R := by
  have c (x) : (D.strided n).consts x = { D.consts x with stride := n } := rfl
  have e : (D.strided n).cells = D.cells := by funext x; cases x <;> rfl
  have l (l k) : (D.strided n).places k l = D.places k l := by induction l generalizing k <;> simp only [Dump.places, *] <;> rfl
  have m : (D.strided n).make = D.make := by funext i a b j x y z s; simp only [Dump.make, e, l]; rfl
  have r (i) (hi : i ∈ [0, 1, 2, 12]) : ((D.strided n).run i).want = (D.run i).want := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp only [Dump.run, Dump.plain, m] <;> rfl
  unfold Dump.Ok Dump.Fine at *
  simp only [c, r 0 (by decide), r 1 (by decide), r 2 (by decide), r 12 (by decide)]; exact h

theorem reads (hl : Loaded env p) (P : Planned (onlyEnv (offered 0) env) (only (offered 0) p) C R X d) (le : U.le = X.le) (ok : D.Ok C R)
    (h : groups.all fun ms => l.all (eightPasses p (only early p) (only steady p) (only (offered 0) p) (only (offered 8) p) (only (offered 16) p) U d D ms)) :
    ∀ m ∈ groups.flatten, ∀ cpu pace, ∀ n ∈ l, Reads env p C R X U.F (inMode (D.strided n) m.1 cpu pace) m := fun m hm cpu pace n hn => by
  obtain ⟨ms, a, h⟩ := of_groups h hm hn
  unfold eightPasses at h
  obtain ⟨h, e⟩ := foundOk_elim h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at e
  obtain ⟨⟨⟨short, high⟩, e⟩, j⟩ := e
  obtain ⟨F, M, r⟩ := runPasses_sound hl P e
  have r := r m a
  rw [← call_run (a := cpu) (b := pace)] at r
  have j : (inMode (D.strided n) m.1 cpu pace).judged 98 X.le d.means h true := (judged_in ..).trans (le ▸ j)
  have out : (call p U.F ((inMode (D.strided n) m.1 cpu pace).run 98)).memOut = ((D.strided n).run 98).memOut := by simp only [call, inMode, run_with]
  obtain ⟨⟨c, v, o, t, k, -, un, -⟩, dit, off⟩ := r
  replace un : confined p.data.length c (call p U.F ((inMode (D.strided n) m.1 cpu pace).run 98)).memOut := by rw [out]; exact un rfl
  refine ⟨⟨c, _, v, rfl, o, t, k, un, judged_sound (ok_in (ok_strided ok n) ..) j M⟩, dit rfl, ⟨_, ⟨c, .inr ⟨v, by omega⟩, o, t, fun _ => unwritten_eight un (out ▸ high) fun k hk => ?_⟩, judged_computes (by decide) j M⟩, off⟩
  simp only [call, inMode, run_with, List.mem_append, List.mem_map, List.mem_filter] at hk
  rcases hk with (h | h) | ⟨_, ⟨⟨y, hy, rfl⟩, -⟩, rfl⟩
  · unfold unasked at h; split at h <;> simp at h <;> unfold slot <;> omega
  · exact (show k < slot 17 by simpa [Dump.run, Dump.plain, Dump.make] using h).trans (by decide)
  · exact (List.snd_lt_of_mem_zipIdx hy).trans_le (by simpa [Dump.strided] using short)

/-- The run computes its program also where the output lies on the input, and leaves nothing but words that are made of what it was given. -/
def Hands (env : Env) (p : Program) (C : Curve) (R : ℕ) (X : Format C.p) (F : Field) (E : Dump) (m : Mode) (i : ℕ) : Prop := let g := call p F (E.run i)
  (∃ f, Runs env p handing g m f ∧ (∀ x, Promise C E X i x (f x) ∧ Computes C E R X i x (f x)) ∧ ∀ x, f x = f (words x (List.range g.nArg))) ∧ ∃ f, SettledOver env p (aapcs m.2) g f

theorem hands (hl : Loaded env p) (P : Planned (onlyEnv (offered 0) env) (only (offered 0) p) C R X d) (le : U.le = X.le) (ok : D.Ok C R) {S : C.S} {e} (Q : Planned env p C S X e)
    (h : groups.all fun ms => lifts.all (handPasses p (only early p) (only steady p) (only (offered 0) p) (only (offered 8) p) (only (offered 16) p) U d D ms))
    (k : groups.all fun ms => lifts.all (overPasses p U e D ms)) : ∀ m ∈ groups.flatten, ∀ cpu pace, ∀ i ∈ lifts, Hands env p C R X U.F (inMode D m.1 cpu pace) m i := fun m hm cpu pace i hi => by
  obtain ⟨ms, s, a⟩ := List.mem_flatten.1 hm
  constructor
  · obtain ⟨h, t⟩ := foundOk_elim (List.all_eq_true.1 (List.all_eq_true.1 h ms s) i hi)
    simp only [Bool.and_eq_true, beq_iff_eq] at t
    obtain ⟨F, M, r⟩ := runPasses_sound hl P t.1.2
    have n : h.nIn = (call p U.F ((inMode D m.1 cpu pace).run i)).nArg := t.1.1.trans (by simp only [inMode, run_with]; rfl)
    have j : (inMode D m.1 cpu pace).judged i X.le d.means h true := (judged_in ..).trans (le ▸ t.2)
    exact ⟨_, call_run ▸ r m a, fun x => ⟨judged_sound (ok_in ok ..) j M x, judged_computes ((by decide : ∀ i ∈ lifts, i < 100) i hi) j M x⟩, fun x => n ▸ Inv.eval_cut _ x⟩
  obtain ⟨F, hp, G⟩ := Q
  obtain ⟨x, t⟩ := foundOk_elim (List.all_eq_true.1 (List.all_eq_true.1 k ms s) i hi)
  obtain ⟨r, q, t⟩ := Option.any_eq_true .. |>.1 t
  simp only [Bool.and_eq_true, List.all_eq_true (l := ms)] at t
  obtain ⟨⟨⟨⟨a', b⟩, c⟩, u⟩, t⟩ := t
  obtain ⟨F', hp', G', -⟩ := extend_good hl hp G q a' b c u
  replace t := t m a
  unfold overRuns at t
  obtain ⟨n, t⟩ := foundOk_elim t
  obtain ⟨⟨c, f⟩, w, t⟩ := Option.any_eq_true .. |>.1 t
  simp only [Bool.and_eq_true, beq_iff_eq] at t
  obtain ⟨⟨⟨calls, ret⟩, nIn⟩, st⟩ := t
  have v := check2_sound hl w (fun u hu => G'.uses u (List.mem_reverse.1 hu)) (calls_pre hp' calls)
  simp only [check2, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at w
  obtain ⟨_, -, _, -, _, -, _, -, _, ef, -, rfl⟩ := w
  obtain ⟨p1, p2, o⟩ := opens_full (n := 0) (uses := (extend e r).uses.reverse) (shape ef)
  rw [call_run]
  exact ⟨_, _, over_full p1 p2 v, o, ret, st, fun x => nIn ▸ Inv.eval_cut _ x⟩

omit [Routines] in
theorem others {k l : List ℕ} {q : ℕ → Prop} (a : ∀ i ∈ k ++ l, q i) (b : ∀ i ∈ lifts, q i) : ∀ i ∈ k ++ (l ++ lifts), q i := fun i h =>
  (List.mem_append.1 (List.append_assoc .. ▸ h)).elim (a i) (b i)
theorem Hands.serves {F E m i} (h : Hands env p C R X F E m i) (lt : i < 100) : Serves env p (aapcs m.2) (call p F) C E R X i := by
  obtain ⟨⟨f, ⟨⟨c, v, o, t, -⟩, -⟩, s, -⟩, -⟩ := h
  simp only [Serves, Dump.runOf, if_pos lt]
  exact ⟨f, ⟨c, .inl v, o, t, by omega⟩, fun x => (s x).2⟩

end NistP.Small.A64
