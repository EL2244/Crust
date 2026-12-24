import Graupel.Adaptive.Quantum.Proof.Strong.SplitBase
import Graupel.Adaptive.Quantum.Witness.Claims
import Graupel.Adaptive.Quantum.Witness.StrongSpec
/-! # The strong forms under adaptive corruption: quantum programs, solvers and sizes -/
noncomputable section
namespace Graupel.Adaptive.Strong.Control
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Adaptive.Control Graupel.KeySeed Graupel.Proof
open Graupel.Adaptive.Steady (small_query small_cell small_place)
open Graupel.Key (leaves_run leaves_served)
open Graupel.OneMore (marked unpack)
open Graupel.Release.Marks (Points)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α β : Type}
theorem covers : Covers := fun E F T N => by
  refine ⟨fun α A qH b => ⟨funext fun y => (Quantum.shadow_after ..).trans (bind_pure (A y)), ?_, fun y => ?_⟩, fun x s u => ?_⟩
  · show ∑ z : (Fin 0 → Unit) × (Fin 0 → Unit) × Unit, ‖(1 : ℂ)‖ ^ 2 = 1
    simp
  · exact Quantum.caps_after.2 (Law.spends_of_calls (b y) le_rfl fun _ _ _ => trivial)
  · rcases x with z | _ | _ | _ <;> cases u
    exact ⟨call z, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
set_option exponentiation.threshold 500 in
theorem codes {P : Layer (Given E) (Moves F T N) α (Given E) (Moves F T N) (Forgery types)} (p : KeySeed.Small P.V) : Codes F T N P := by
  have central : KeySeed.Small (Steady.Solver.central F T N).V := (small_nothing.comp ((KeySeed.Small.const Key).two small_cell)).comp small_place
  have tableless : KeySeed.Small (Steady.Solver.tableless F T N).V := central.comp small_fixed
  have fresh : KeySeed.Small (Steady.Solver.freshBlocks F T N).V := tableless.comp small_label
  have top := (small_inner.two small_label).two small_fixed
  have f : KeySeed.Small (Solver.forger F T N P).V := ((p.comp fresh).comp small_nothing).comp small_inner
  have g : KeySeed.Small (Solver.generator F T N P).V := (p.comp tableless).comp (small_inner.two small_label)
  exact ⟨Coded.none.two (p.comp small_query), Coded.none.two ((p.comp central).comp top), Coded.none.two ((p.comp central).comp top),
    Coded.none.two g, fun _ => Coded.none.two (((p.comp fresh).comp small_nothing).comp small_inner), Coded.two (KeySeed.Small.const Out) f,
    Coded.two (KeySeed.Small.const Out) (f.comp small_nothing), Coded.two (KeySeed.Small.const Out) (f.comp small_nothing),
    fun _ => Coded.none.two (g.comp small_nothing)⟩
theorem coded : Control.Coded := fun _ F T N _ => ⟨codes F T N (small_nothing.comp small_nothing), codes F T N (small_nothing.comp small_nothing),
  KeySeed.Coded.none.two (small_nothing.comp small_query), KeySeed.Coded.none.two (small_nothing.comp small_query)⟩
set_option exponentiation.threshold 600 in
theorem clashSize : Clash := by
  refine ⟨by norm_num [clash, calls], by norm_num [clash, calls], by norm_num [clash, calls], fun q d h M u => ?_⟩
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have h0 : (0 : ℝ) ≤ h := h.cast_nonneg
  have M0 : (0 : ℝ) ≤ M := M.cast_nonneg
  have a0 : (0 : ℝ) ≤ d * q := by positivity
  have n : 2 * (q + h : ℝ) ≤ calls (q + (h + 7)) M := by unfold calls; push_cast; linarith [show (0 : ℝ) ≤ 2 ^ 68 by positivity]
  unfold clash
  generalize calls (q + (h + 7)) M = n' at n
  rw [le_div_iff₀ (by positivity), one_mul]
  rcases u with u | u
  · have : (2 : ℝ) ^ 378 ≤ d * q ^ 2 := by exact_mod_cast u
    nlinarith [mul_le_mul_of_nonneg_left (show 2 * (q : ℝ) ≤ n' by linarith) a0, mul_self_nonneg n']
  · have : (2 : ℝ) ^ 189 ≤ h := by exact_mod_cast u
    have m : (2 : ℝ) ^ 190 ≤ n' := by linarith
    nlinarith [mul_le_mul m m (by positivity) (by linarith), mul_nonneg a0 (show 0 ≤ n' by linarith)]

/-! ## An empty list gives no solver an advantage -/
def Void (o : Option (Bytes × Sig)) : Prop := ∀ f ∈ o, f.2.ct = []
section
variable {Q : Type} {R : Q → Type} (n : Points) (hash : Bytes → Prog Q R Out) (pk : PK) {o} (h : Void o)
include h
theorem none_chosen : Leaves (· = none) (n.choose hash pk o) := by
  cases o with
  | none => exact (rfl : none = none)
  | some f => exact Hop.leaves_map _ fun mu => by rw [h f rfl, Sign.Low.unpack_nil]; rfl
theorem not_beaten : Leaves (· = false) (n.beaten hash pk o) := (none_chosen n hash pk h).bind fun _ e => by subst e; exact (rfl : false = false)
end
section
variable {B : Signer.Caller} (c : ∀ i, Leaves Void (B i))
include c
theorem fresh_void : (∀ i, Leaves Void (Signer.tableless B i)) ∧ ∀ i, Leaves Void (Signer.freshBlocks B i) := by
  have t : ∀ i, Leaves Void (Signer.tableless B i) := leaves_run (Signer.toCore caps engine) c fun a s h => (show Void a from h)
  exact ⟨t, leaves_run (Signer.toInner caps) t fun a s h => (show Void a from h)⟩
set_option exponentiation.threshold 600 in
theorem no_machinery : machinery B = 0 := by
  obtain ⟨t, f⟩ := fresh_void c
  have a1 : advantage openingLwe (toOpening.run B ()) = 0 :=
    no_advantage openingLwe (fun _ _ _ => rfl) (leaves_run toOpening c (fun a s h => not_beaten _ _ _ h) ())
  have a2 : advantage circular (toCircular.run B ()) = 0 :=
    no_advantage circular (fun _ _ _ => rfl) (leaves_run toCircular c (fun a s h => not_beaten _ _ _ h) ())
  have a3 : advantage generator (toBlocks.run (Signer.tableless B) ()) = 0 :=
    no_advantage generator (fun _ _ _ => rfl) (leaves_run toBlocks t (fun a s h => not_beaten _ _ _ h) ())
  have l : ∀ i, Leaves (· = false) (toLock.run (Signer.freshBlocks B) i) := leaves_run toLock f fun a s h => not_beaten _ _ _ h
  have a4 : ∑ m, advantage lockLwe ((Centre.reduction (Sign.setup caps engine) m).run (toLock.run (Signer.freshBlocks B)) ()) = 0 :=
    sum_eq_zero fun m _ => no_advantage lockLwe (fun _ _ _ => rfl)
      (leaves_run (Centre.reduction (Sign.setup caps engine) m) l (fun a s h => (show a = false from h)) ())
  rw [machinery, a1, a2, a3, a4]; simp
theorem no_key : advForgery B = 0 := by
  obtain ⟨-, f⟩ := fresh_void c
  have l : ∀ i, Leaves Void ((Signer.late caps engine).run (Signer.freshBlocks B) i) :=
    leaves_run (Signer.late caps engine) f fun a s h => (show Void a from h)
  have o : ∀ i, Leaves (fun x : Bytes × Sig => Long x.2 ∨ x.2.ct = [])
      ((Release.Marks.toForger caps engine).run ((Signer.late caps engine).run (Signer.freshBlocks B)) i) :=
    leaves_run (Release.Marks.toForger caps engine) l fun a s h => Commit.leaves_then (none_chosen _ _ _ h) fun _ e => .inr (e ▸ rfl)
  unfold advForgery
  generalize (Release.Marks.toForger caps engine).run _ = X at o ⊢
  refine pr_false _ ((top _).bind fun k _ => (o k.1).bind fun x hx => ?_)
  obtain ⟨m, s⟩ := x
  exact Leaves.bind (P := Not) (refused _ _ _ hx) fun a h e => h e.1
end

/-! ## The first layers as programs -/
/-- A call of the hash as a move. -/
abbrev hashing (y : Bytes) : Adaptive.Control.Player F T N Out := call (Move.oracle (S := scheme F T N) (.inl (.H y)))
theorem run_ending {last} (q : PK → α → Prog Bytes (fun _ => Out) β) (e : ∀ hash pk a, last hash pk a = (q pk a).via hash)
    (A : Given E → Adaptive.Control.Player F T N α) (i) :
    (ending F T N last).run A i = A i >>= fun a => (q i.1.pk a).via (hashing F T N) := by
  have tail (p : Prog Bytes (fun _ => Out) β) (U) : Prod.fst <$> (p.via fun y => call (R := Two (Moves F T N) Nothing)
      (Sum.inl (.oracle (.inl (.H y))))).serve (keeps fun e : Empty => e.elim) U = p.via (hashing F T N) := by
    induction p with
    | ret a => rfl
    | draw p k ih => exact congrArg _ (funext ih)
    | ask y k ih => exact congrArg (Prog.ask _) (funext ih)
  show Prod.fst <$> ((A i).serve (ending F T N last).host i.1.pk >>= fun r => (ending F T N last).last r.1 r.2).serve _ _ = _
  induction A i with
  | ret a => exact (congrArg (fun p => Prod.fst <$> Prog.serve _ p _) (e ..)).trans (tail ..)
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem mute_hash (p : Prog Bytes (fun _ => Out) β) : Mute F T N (p.via (hashing F T N)) := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw q k ih => exact fun g b => ih b g
  | ask y k ih => exact (mute_call F T N (.oracle (.inl (.H y))) fun _ _ _ e => nomatch e).bind ih
theorem mute_thief (S msg y) : Mute F T N (thief F T N S msg y) := by
  have fall (l) : Mute F T N (Adaptive.Control.falls F T N l) := by
    induction l with
    | nil => exact fun _ => rfl
    | cons j l ih => exact (mute_call F T N (.corrupt j) fun _ _ _ e => nomatch e).bind fun _ => ih.bind fun _ _ => rfl
  have ask (p : Prog Oracle Oracle.Ans Sig) : Mute F T N (Adaptive.Control.lifted F T N (Graupel.Control.asks F T N p)) := by
    induction p with
    | ret a => exact fun _ => rfl
    | draw q k ih => exact fun g b => ih b g
    | ask z k ih => exact (mute_call F T N (.oracle (.inl z)) fun _ _ _ e => nomatch e).bind ih
  exact (fall _).bind fun _ => (ask _).bind fun _ _ => rfl
/-- The thief, followed by code on the hash that gives the empty string for a signature with a long response. -/
theorem limit_thief {S : Finset Party} {msg} (one : 1 ≤ T) (size : #S = T) {A : Adversary F T N} (q : PK → Forgery types → Prog Bytes (fun _ => Out) (Forgery types))
    (e : ∀ i, A i = thief F T N S msg i >>= fun f => (q i.1.pk f).via (hashing F T N))
    (void : ∀ pk f, Long f.sig → Leaves (·.sig.ct = []) (q pk f)) (D ε) : limit F T N A D ε = Steady.bound D ε 0 0 0 := by
  have a (i) : Leaves Void ((front F T N).run A i) := by
    unfold Layer.run aside
    refine Leaves.bind (P := fun r => Void r.1) (leaves_served (P := Void) _ ?_ _) fun r h => (show Void r.1 from h)
    refine Leaves.bind (P := fun y : Falls.Given E × Falls.Holding F T N => y.2.log.events = [])
      ((top _).bind fun _ _ => (top _).bind fun _ _ => (top _).bind fun _ _ => rfl) fun y h => ?_
    refine Leaves.bind (P := fun r : Forgery types × Falls.Holding F T N => r.1.sig.ct = []) ?_ fun r l => ?_
    · rw [show A y.1 = _ from e y.1]
      refine (congrArg _ (Law.serve_bind ..)).mpr (Leaves.bind (P := fun r : Forgery types × Falls.Holding F T N => Long r.1.sig) ?_
        fun r l => leaves_served (P := fun f : Forgery types => f.sig.ct = []) _ (Release.via_leaves _ (void _ _ l)) _)
      show Leaves _ (((Adaptive.Control.falls F T N S.toList).bind _).serve (fronting F T N) y.2)
      rw [Law.serve_bind]
      refine (falls_front F T N _ y.2 ?_).bind fun r u => ?_
      · rw [eq_empty_of_forall_notMem (s := fallen _) fun j m => by
          have := mem_fallen.1 m; rw [Log.Corrupt, h] at this; exact List.not_mem_nil this]
        exact one
      · rw [if_neg fun all => (size.ge.trans (card_le_card fun j m => u.2.2 j (all j m))).not_gt u.1]
        exact fun u => absurd ((le_sup (f := fun i => (centred Reuse.void.z i).natAbs) (mem_univ 0)).trans_lt u) (by decide +kernel)
    · show Void (if Common.weight r.1.sig.h ≤ 55 then some (r.1.msg, r.1.sig) else none)
      split_ifs
      exacts [by rintro _ ⟨rfl⟩; exact l, nofun]
  have b : ∀ i, Leaves Void ((Wide.Steady.imitate F T N).run ((front F T N).run A) i) :=
    leaves_run (Wide.Steady.imitate F T N) a fun a s h => (show Void a from h)
  have c : ∀ i, Leaves Void (Steady.central F T N A i) := leaves_run (Sums.Steady.toSign E T) b fun a s h => (show Void a from h)
  have z : machinery (Steady.central F T N A) = 0 ∧ advForgery (Steady.central F T N A) = 0 := by
    generalize Steady.central F T N A = B at c ⊢
    exact ⟨no_machinery c, no_key c⟩
  have m := Steady.no_collision_of F T N A fun x => e x ▸ (mute_thief F T N S msg x).bind fun _ => mute_hash F T N _
  rw [limit, z.1, z.2, m, mul_zero]
/-- A list whose signatures have one response gives no solution of MSIS. -/
theorem no_msis (n) {A : Given E → Adaptive.Control.Player F T N Many} (same : ∀ i, Leaves (fun a => ∃ z, ∀ s ∈ a.2.2, s.z = z) (A i)) :
    World.rom.msis65 ((toMsis F T N n).run A) = 0 := by
  have all {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (pk m) (l : List Sig) : Leaves (fun y => ∀ e ∈ y, e.2.2 ∈ l)
      (l.mapM fun s => do pure (← accepts hash 55 pk m s, (← recompute hash pk m s).2.1, s)) := by
    induction l with
    | nil => exact (nofun : ∀ e ∈ ([] : List (Prop × OneMore.High × Sig)), _)
    | cons s l ih =>
      rw [List.mapM_cons]
      exact Leaves.bind (P := fun e : Prop × OneMore.High × Sig => e.2.2 = s) ((top _).bind fun _ _ => (top _).bind fun _ _ => (rfl : s = s)) fun a e => ih.bind fun y u x m =>
        (List.mem_cons.1 m).elim (fun v => v ▸ e ▸ .head _) fun v => .tail _ (u x v)
  have zero : ∀ i, Leaves (· = (0, 0)) ((toMsis F T N n).run A i) := leaves_run (toMsis F T N n) same fun a s ⟨z, h⟩ =>
    (all ..).bind fun m u => by
      have none : (m ×ˢ m).find? (fun e => decide (e.1.2.1 = e.2.2.1 ∧ e.1.2.2.z ≠ e.2.2.2.z)) = none := List.find?_eq_none.2 fun e v w => by
        obtain ⟨a₁, a₂⟩ := List.mem_product.1 (show (e.1, e.2) ∈ _ from v)
        exact (of_decide_eq_true w).2 ((h _ (List.mem_of_mem_take (u _ a₁))).trans (h _ (List.mem_of_mem_take (u _ a₂))).symm)
      show (_, _) = _
      rw [none, Option.elim_none, Ladder.app_zero, neg_zero]
  exact pr_false _ ((top _).bind fun k _ => (zero k).bind fun x e => by subst e; exact fun u => u.1 rfl)
theorem small : Control.Small := fun E F T N S msg D ε n one size => by
  intro A
  let sift (pk : PK) (a : Many) : Prog Bytes (fun _ => Out) Many := (fun m => ((a.1, a.2.1, ((m.filter fun e => decide e.1).map (·.2)).dedup) : Many)) <$>
    (a.2.2.take n).mapM fun s => (·, s) <$> accepts call 55 pk a.2.1 s
  let box (k) (pk : PK) (a : Many) : Prog Bytes (fun _ => Out) (Forgery types) := OneMore.Up.boxed a <$> marked k call pk a
  have sifted (B) (i) : (sifting F T N n).run B i = B i >>= fun a => (sift i.1.pk a).via (hashing F T N) := by
    refine run_ending F T N sift (fun hash pk a => ?_) B i
    rw [Hop.via_map]
    congr 1
    induction a.2.2.take n with
    | nil => rfl
    | cons s l ih => 
      rw [List.mapM_cons, List.mapM_cons, Hop.via_bind, ih]
      simp only [Hop.via_bind, Hop.via_map, Hop.via_pure, accepts, verify, recompute, digest, via_call]
  have packed (k) (B) (i) : (packing F T N k).run B i = B i >>= fun a => (box k i.1.pk a).via (hashing F T N) :=
    run_ending F T N (box k) (fun hash pk a => by rw [Hop.via_map, OneMore.Up.via_marked]; simp only [via_call]; rfl) B i
  have listed (f : Forgery types × Sig → Many) (B) (i) : (ending F T N fun _ _ y => pure (f y)).run B i = B i >>= fun y => pure (f y) :=
    run_ending F T N (fun _ y => pure (f y)) (fun _ _ _ => rfl) B i
  have refuse (pk m) {s : Sig} (l : Long s) : Leaves Not (accepts (call : Bytes → Prog Bytes (fun _ => Out) Out) 55 pk m s) :=
    Leaves.bind (P := Not) (refused _ _ _ (.inl l)) fun _ h e => h e.1
  have kept (pk) (f : Forgery types) : Leaves (fun a => (∀ s ∈ a.2.2, s = f.sig) ∧ (Long f.sig → a.2.2 = [])) (sift pk (f.origin, f.msg, [f.sig])) := by
    have all (L : List Sig) : Leaves (fun m => ∀ e ∈ m, e.2 ∈ L ∧ (Long e.2 → ¬ e.1))
        (L.mapM fun s => (·, s) <$> accepts (call : Bytes → Prog Bytes (fun _ => Out) Out) 55 pk f.msg s) := by
      induction L with
      | nil => exact (nofun : ∀ e ∈ ([] : List (Prop × Sig)), _)
      | cons s L ih =>
        rw [List.mapM_cons]
        refine Leaves.bind (P := fun e : Prop × Sig => e.2 = s ∧ (Long s → ¬ e.1)) ?_ fun a e => ih.bind fun y u x m =>
          (List.mem_cons.1 m).elim (fun v => v ▸ ⟨e.1 ▸ .head _, e.1 ▸ e.2⟩) fun v => (u x v).imp_left (.tail _)
        by_cases l : Long s
        exacts [(refuse pk _ l).bind fun _ u => ⟨rfl, fun _ => u⟩, (top _).bind fun _ _ => ⟨rfl, (absurd · l)⟩]
    refine (all _).bind fun m u => ?_
    have one s (v : s ∈ ((m.filter fun e => decide e.1).map (·.2)).dedup) : s = f.sig ∧ ¬ Long f.sig := by
      obtain ⟨e, w, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 v)
      obtain ⟨v, ok⟩ := List.mem_filter.1 w
      have same := List.mem_singleton.1 (List.mem_of_mem_take (u e v).1)
      exact ⟨same, fun l => (u e v).2 (same ▸ l) (of_decide_eq_true ok)⟩
    exact ⟨fun s v => (one s v).1, fun l => List.eq_nil_iff_forall_not_mem.2 fun s v => (one s v).2 l⟩
  refine ⟨(congrArg _ (Hop.composes ..)).trans (no_msis F T N n fun i => ?_), (congrArg _ (Hop.composes ..)).trans (no_msis F T N 2 fun i => ?_),
    limit_thief F T N (msg := msg) one size (fun pk f => sift pk (f.origin, f.msg, [f.sig]) >>= box n pk) (fun i => ?_) (fun pk f l => ?_) D ε,
    limit_thief F T N (msg := msg) one size (fun pk f => box 1 pk (f.origin, f.msg, [f.sig])) (fun i => ?_) (fun pk f l => ?_) D ε⟩
  · refine (congrArg (Leaves _) ((sifted _ i).trans (bind_map_left ..))).mpr ?_
    exact (top _).bind fun f _ => Release.via_leaves _ ((kept _ f).mono fun _ u => ⟨f.sig.z, fun s m => u.1 s m ▸ rfl⟩)
  · refine (congrArg (Leaves _) ((listed _ _ i).trans (bind_map_left ..))).mpr ?_
    exact (top _).bind fun f _ => ⟨f.sig.z, by simp⟩
  · refine (congrFun (Hop.composes ..) i).trans ((packed n _ i).trans ((congrArg (· >>= _) ((sifted _ i).trans (bind_map_left ..))).trans ?_))
    exact (LawfulMonad.bind_assoc ..).trans (bind_congr fun _ => (Hop.via_bind ..).symm)
  · refine (kept pk f).bind fun a u => ?_
    obtain ⟨o, m, L⟩ := a
    obtain rfl : L = [] := u.2 l
    show Leaves _ (_ <$> (List.take n []).mapM _)
    rw [List.take_nil]
    show (OneMore.Up.boxed (o, m, []) []).sig.ct = []
    simp only [OneMore.Up.boxed]
    split_ifs <;> rfl
  · refine (congrFun (Hop.composes ..) i).trans ((packed 1 _ i).trans ((congrArg (· >>= _) ((listed _ _ i).trans (bind_map_left ..))).trans ?_))
    exact LawfulMonad.bind_assoc ..
  · refine Commit.leaves_then (P := fun m : List (Prop × OneMore.High × Sig) => ∃ e ∈ m, ¬ e.1) ?_ fun m ⟨e, v, u⟩ => if_neg fun c => u (c.1 e v)
    exact Commit.leaves_bind (P := fun e : Prop × OneMore.High × Sig => ¬ e.1)
      ((refuse pk _ l).bind fun v u => (top _).bind fun _ _ => u) fun e u => ⟨e, .head _, u⟩
end Graupel.Adaptive.Strong.Control
