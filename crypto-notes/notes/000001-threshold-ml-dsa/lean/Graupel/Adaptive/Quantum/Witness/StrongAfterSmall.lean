import Graupel.Adaptive.Quantum.Proof.StrongAfter.Numbers
import Graupel.Adaptive.Quantum.Proof.StrongAfter.Split
import Graupel.Adaptive.Quantum.Witness.After
import Graupel.Adaptive.Quantum.Witness.StrongAfterSpec
import Graupel.Adaptive.Quantum.Witness.StrongSmall
/-! # The strong form after an altered dealer: quantum programs and solvers -/
noncomputable section
namespace Graupel.Adaptive.After.Strong.Control
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Adaptive.After.Control Graupel.KeySeed Graupel.Proof
open Graupel.Adaptive.Control (Long top pr_false no_advantage refused)
open Graupel.Adaptive.Steady (small_query)
open Graupel.Adaptive.Strong.Control (Void none_chosen not_beaten)
open Graupel.Key (leaves_run leaves_served)
open Graupel.OneMore (marked)
open Graupel.Tamper (leaves_late)
variable {S : Source} {E : Evaluator} (F : Primitives E) (T N : ℕ) {α β : Type}
theorem covers : Control.Covers := fun E F T N => by
  refine ⟨fun A qH b => ⟨funext fun y => (Quantum.shadow_after ..).trans (bind_pure (A y)), ?_, fun y => ?_⟩, fun clear α win x s u => ?_⟩
  · show ∑ z : (Fin 0 → Unit) × (Fin 0 → Unit) × Unit, ‖(1 : ℂ)‖ ^ 2 = 1
    simp
  · exact Quantum.caps_after.2 (Law.spends_of_calls (b y) le_rfl fun _ _ _ => trivial)
  · rcases x with z | _ | _ | _ <;> cases u
    exact ⟨call z, ⟨rfl, one_pos, fun _ => trivial⟩, by cases clear <;> rfl⟩
set_option exponentiation.threshold 500 in
theorem coded : Control.Coded := fun E F T N n => by
  have p : KeySeed.Small (sorted dealer F T N n).V := small_nothing.comp small_nothing
  have central := Steady.small_central (F := F) (T := T) (N := N) dealer
  have tableless : KeySeed.Small (Steady.Solver.tableless dealt F T N).V := central.comp small_fixed
  have fresh : KeySeed.Small (Steady.Solver.freshBlocks dealt F T N).V := tableless.comp small_label
  have top := (small_inner.two small_label).two small_fixed
  have f : KeySeed.Small (Solver.forger F T N n).V := ((p.comp fresh).comp small_nothing).comp small_inner
  have g : KeySeed.Small (Solver.generator F T N n).V := (p.comp tableless).comp (small_inner.two small_label)
  exact ⟨Coded.none.two (small_nothing.comp small_query), Coded.none.two (p.comp small_query), Coded.none.two ((p.comp central).comp top),
    Coded.none.two ((p.comp central).comp top), Coded.none.two g, fun _ => Coded.none.two (((p.comp fresh).comp small_nothing).comp small_inner),
    Coded.two (KeySeed.Small.const Out) f, Coded.two (KeySeed.Small.const Out) (f.comp small_nothing),
    Coded.two (KeySeed.Small.const Out) (f.comp small_nothing), fun _ => Coded.none.two (g.comp small_nothing)⟩

/-! ## An empty list gives no solver an advantage -/
theorem void_none : Void none := nofun
set_option exponentiation.threshold 600 in
attribute [local irreducible] Leaves in
theorem nested_void {A : Adversary dealer F T N} (mute : ∀ x, Mute F T N (A x)) (a : ∀ i, Leaves Void ((front dealer F T N).run A i)) (D ε) :
    nested A D ε = Adaptive.Steady.bound D ε 0 0 0 := by
  have c : ∀ i, Leaves Void (Steady.central F T N A i) :=
    leaves_through (fun _ h => h) void_none (leaves_through (fun _ h => h) void_none a)
  unfold nested
  dsimp only
  generalize Steady.central F T N A = B at c ⊢
  have t : ∀ i, Leaves Void (tableless dealt B i) := leaves_run (toCore dealt) c fun
    | _, .inl _, _ | _, .inr (false, _), _ => by with_unfolding_all exact void_none
    | a, .inr (true, _), h => by with_unfolding_all exact h
  have f : ∀ i, Leaves Void (freshBlocks dealt B i) :=
    leaves_run (toInner dealt) t (leaves_late (P := Void) (P' := Void) (fun a _ h => by with_unfolding_all exact h) void_none)
  have a1 : advantage openingLwe (toOpening.run B ()) = 0 := no_advantage openingLwe (fun _ _ _ => rfl)
    (leaves_run toOpening (P' := (· = false)) c (fun
      | _, .inl _, _ | _, .inr (false, _), _ => by with_unfolding_all rfl
      | _, .inr (true, _), h => not_beaten _ _ _ h) ())
  have a2 : advantage circular (toCircular.run B ()) = 0 := no_advantage circular (fun _ _ _ => rfl)
    (leaves_run toCircular (P' := (· = false)) c (fun
      | _, .inl _, _ | _, .inr (false, _), _ => by with_unfolding_all rfl
      | _, .inr (true, _), h => not_beaten _ _ _ h) ())
  have a3 : advantage generator ((toBlocks dealt).run (tableless dealt B) ()) = 0 := no_advantage generator (fun _ _ _ => rfl)
    (leaves_run (toBlocks dealt) t (leaves_late (L := Adaptive.Strong.toBlocks) (P' := (· = false)) (fun a s h => not_beaten _ _ _ h) rfl) ())
  have l (i) : Leaves (· = false) ((toLock dealt).run (freshBlocks dealt B) i) :=
    leaves_run (toLock dealt) f (leaves_late (L := Adaptive.Strong.toLock) (P' := (· = false)) (fun a s h => not_beaten _ _ _ h) rfl) i
  have a4 : ∑ m, advantage lockLwe ((Centre.reduction (Sign.setup caps engine) m).run ((toLock dealt).run (freshBlocks dealt B)) ()) = 0 :=
    sum_eq_zero fun m _ => no_advantage lockLwe (fun _ _ _ => rfl)
      (leaves_run (Centre.reduction (Sign.setup caps engine) m) l (fun a s h => by unfold Leaves; exact h) ())
  have s (i) : Leaves Void ((toStatic dealt).run (freshBlocks dealt B) i) :=
    leaves_run (toStatic dealt) f (leaves_late (P := Void) (P' := Void) (fun a _ h => by unfold Leaves; exact h) void_none) i
  have a5 : World.rom.nma65 true ((Tamper.Strong.toForger dealt.offset).run ((toStatic dealt).run (freshBlocks dealt B))) = 0 := by
    generalize (toStatic dealt).run (freshBlocks dealt B) = X at s
    have o (i) : Leaves (fun x : Bytes × Sig => Long x.2 ∨ x.2.ct = []) ((Tamper.Strong.toForger dealt.offset).run X i) :=
      leaves_run _ s (leaves_late (L := Release.Marks.toForger caps engine.toEngine) (P := Void) (P' := fun x : Bytes × Sig => Long x.2 ∨ x.2.ct = [])
        (fun a s h => Commit.leaves_then (none_chosen _ _ _ h) fun _ e => .inr (e ▸ rfl)) (.inr rfl)) i
    refine pr_false _ ((top _).bind fun k _ => (o k.1).bind fun x hx => ?_)
    obtain ⟨m, s⟩ := x
    refine Leaves.bind (P := Not) (refused _ _ _ hx) fun a h => ?_
    with_unfolding_all exact fun e => h e.1
  rw [Steady.Probe.no_collision_of F T N A mute, a1, a2, a3, a4, a5]
  simp only [add_zero, mul_zero]

/-! ## The thief as a list -/
theorem mute_hash (p : Prog Bytes (fun _ => Out) β) : Mute F T N (p.via (hash S F T N)) := by
  induction p with
  | ret a => exact fun _ e => e
  | draw q k ih => exact fun s e b => ih b s e
  | ask y k ih => exact (mute_call F T N (.inl (.inl (.oracle (.inl (.H y))))) fun _ _ _ e => nomatch e).bind ih
variable {C C' : Finset Party} (c : S.Choice) (d : Change) (msg : Bytes)
theorem mute_thief (y) : Mute F T N (thief S F T N C C' c d msg y) := by
  have fall (l) {β : Type} {k : _ → Adaptive.Control.Player F T N β} (h : ∀ r, Mute F T N (moves S F T N (k r))) :
      Mute F T N (moves S F T N (After.Control.falls F T N l >>= k)) := by
    induction l generalizing k with
    | nil => exact h _
    | cons j l ih =>
      refine (mute_call F T N (.inl (.inl (.corrupt j))) fun _ _ _ e => nomatch e).bind fun y => ?_
      exact (congrArg (fun p => Mute F T N (moves S F T N p)) (Law.bind_assoc (After.Control.falls F T N l) _ k)).mpr (ih fun r => h _)
  have ask (p : Prog Oracle Oracle.Ans Sig) (f : Sig → Forgery types) :
      Mute F T N (moves S F T N (f <$> After.Control.lifted F T N (Graupel.Control.asks F T N p))) := by
    induction p with
    | ret a => exact fun _ e => e
    | draw q k ih => exact fun s e b => ih b s e
    | ask z k ih => exact (mute_call F T N (.inl (.inl (.oracle (.inl z)))) fun _ _ _ e => nomatch e).bind ih
  have early : Mute F T N (moves S F T N (After.Control.falls F T N C.toList)) := by
    simpa only [bind_pure] using fall C.toList (k := pure) fun _ _ e => e
  exact early.bind fun _ => (mute_call F T N (.inr c) fun _ _ _ e => nomatch e).bind fun _ =>
    (mute_call F T N (.inl (.inr d)) fun _ _ _ e => nomatch e).bind fun _ => fall _ fun _ => ask _ _
/-- Over the layer front, the thief ends with a long response. -/
theorem thief_long (apart : Disjoint C C') (one : 1 ≤ T) (size : #C + #C' = T) (y s) (h : counted F T N s = ∅) :
    Leaves (fun r => Long r.1.sig) ((thief S F T N C C' c d msg y).serve (front S F T N).host s) := by
  refine leaves_then (falls_front F T N _ s (by rw [h]; exact one)) fun r u => ?_
  refine (named_front F T N (.inr c) r.2 nofun).bind fun r₁ e₁ => (named_front F T N (.inl (.inr d)) r₁.2 nofun).bind fun r₂ e₂ => ?_
  refine (congrArg (fun p => Leaves _ (Prog.serve _ p r₂.2)) (Hop.via_bind ..)).mpr ?_
  refine leaves_then (falls_front F T N _ r₂.2 (by rw [e₂, e₁]; exact u.1)) fun r' u' => ?_
  rw [if_neg fun all => (card_le_card (s := C ∪ C') fun j m => (mem_union.1 m).elim
    (fun m => u'.2.1 (e₂ ▸ e₁ ▸ u.2.2 j (all.1 j m))) fun m => u'.2.2 j (all.2 j m)).not_gt
    (by rw [card_union_of_disjoint apart, size]; exact u'.1)]
  exact void_long
/-- A list whose signatures have one response gives no solution of MSIS. -/
theorem no_msis (n) {A : Given E → Player S F T N Many} (same : ∀ i, Leaves (fun a => ∃ z, ∀ s ∈ a.2.2, s.z = z) (A i)) :
    World.rom.msis65 ((toMsis S F T N n).run A) = 0 := by
  have all {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (pk m) (l : List Sig) : Leaves (fun y => ∀ e ∈ y, e.2.2 ∈ l)
      (l.mapM fun s => do pure (← accepts hash 55 pk m s, (← recompute hash pk m s).2.1, s)) := by
    induction l with
    | nil => exact (nofun : ∀ e ∈ ([] : List (Prop × OneMore.High × Sig)), _)
    | cons s l ih =>
      rw [List.mapM_cons]
      exact Leaves.bind (P := fun e : Prop × OneMore.High × Sig => e.2.2 = s) ((top _).bind fun _ _ => (top _).bind fun _ _ => (rfl : s = s))
        fun a e => ih.bind fun y u x m => (List.mem_cons.1 m).elim (fun v => v ▸ e ▸ .head _) fun v => .tail _ (u x v)
  have zero : ∀ i, Leaves (· = (0, 0)) ((toMsis S F T N n).run A i) := leaves_run (toMsis S F T N n) same fun a s ⟨z, h⟩ =>
    (all ..).bind fun m u => by
      have none : (m ×ˢ m).find? (fun e => decide (e.1.2.1 = e.2.2.1 ∧ e.1.2.2.z ≠ e.2.2.2.z)) = none := List.find?_eq_none.2 fun e v w => by
        obtain ⟨a₁, a₂⟩ := List.mem_product.1 (show (e.1, e.2) ∈ _ from v)
        exact (of_decide_eq_true w).2 ((h _ (List.mem_of_mem_take (u _ a₁))).trans (h _ (List.mem_of_mem_take (u _ a₂))).symm)
      show (_, _) = _
      rw [none, Option.elim_none, Ladder.app_zero, neg_zero]
  exact pr_false _ ((top _).bind fun k _ => (zero k).bind fun x e => by subst e; exact fun u => u.1 rfl)
theorem small : Control.Small := fun E F T N C C' d msg D ε n apart one size => by
  let sift (pk : PK) (a : Many) : Prog Bytes (fun _ => Out) Many := (fun m => ((a.1, a.2.1, ((m.filter fun e => decide e.1).map (·.2)).dedup) : Many)) <$>
    (a.2.2.take n).mapM fun s => (·, s) <$> accepts call 55 pk a.2.1 s
  let box (pk : PK) (a : Many) : Prog Bytes (fun _ => Out) (Forgery types) := OneMore.Up.boxed a <$> marked n call pk a
  have once (y) : Prog.via (hash dealer F T N) (call y) = hash dealer F T N y := rfl
  have sifted (B) (i) : (sifting dealer F T N n).run B i = B i >>= fun a => (sift i.1.pk a).via (hash dealer F T N) := by
    refine (Front.run_first F T N _ B i).trans (bind_congr fun a => ?_)
    rw [Hop.via_map]
    congr 1
    induction a.2.2.take n with
    | nil => rfl
    | cons s l ih =>
      rw [List.mapM_cons, List.mapM_cons, Hop.via_bind, ih]
      simp only [Hop.via_bind, Hop.via_map, Hop.via_pure, accepts, verify, recompute, digest, once]
  have packed (B) (i) : (packing dealer F T N n).run B i = B i >>= fun a => (box i.1.pk a).via (hash dealer F T N) :=
    (Front.run_first F T N _ B i).trans (bind_congr fun a => by rw [Hop.via_map, OneMore.Up.via_marked]; simp only [once]; rfl)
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
  let q (pk : PK) (f : Forgery types) := sift pk (f.origin, f.msg, [f.sig]) >>= box pk
  have void (pk f) (l : Long f.sig) : Leaves (·.sig.ct = []) (q pk f) := by
    refine (kept pk f).bind fun a u => ?_
    obtain ⟨o, m, L⟩ := a
    obtain rfl : L = [] := u.2 l
    show Leaves _ (_ <$> (List.take n []).mapM _)
    rw [List.take_nil]
    show (OneMore.Up.boxed (o, m, []) []).sig.ct = []
    simp only [OneMore.Up.boxed]
    split_ifs <;> rfl
  have e (i) : (sorted dealer F T N n).run (copies F T N 1 (thief dealer F T N C C' () d msg)) i =
      thief dealer F T N C C' () d msg i >>= fun f => (q i.1.pk f).via (hash dealer F T N) := by
    refine (congrFun (Hop.composes ..) i).trans ((packed _ i).trans ((congrArg (· >>= _) ((sifted _ i).trans (bind_map_left ..))).trans ?_))
    exact (LawfulMonad.bind_assoc ..).trans (bind_congr fun _ => (Hop.via_bind ..).symm)
  rw [limit_eq, no_msis F T N n fun i => ?_, zero_add]
  swap
  · refine (congrArg (Leaves _) ((sifted _ i).trans (bind_map_left ..))).mpr ?_
    exact (top _).bind fun f _ => Release.via_leaves _ ((kept _ f).mono fun _ u => ⟨f.sig.z, fun s m => u.1 s m ▸ rfl⟩)
  generalize (sorted dealer F T N n).run _ = A at e
  refine nested_void F T N (fun x => e x ▸ (mute_thief (S := dealer) F T N () d msg x).bind fun _ => mute_hash F T N _) (fun i => ?_) D ε
  unfold Layer.run aside
  refine Leaves.bind (P := fun r => Void r.1) (leaves_served (P := Void) _ ?_ _) fun r h => (show Void r.1 from h)
  refine Leaves.bind (P := fun y : Given E × (Bool × Log (scheme F T N) ⊕ Bool × Falls.Holding F T N) => counted F T N y.2 = ∅)
    (Leaves.map _ (leaves_via' _ (Leaves.map _ ((top _).bind fun _ _ => (top _).bind fun _ _ => (top _).bind fun _ _ =>
      eq_empty_of_forall_notMem fun j m => List.not_mem_nil (Adaptive.Control.mem_fallen.1 m))))) fun y h => ?_
  refine Leaves.bind (P := fun r : Forgery types × (Bool × Log (scheme F T N) ⊕ Bool × Falls.Holding F T N) => r.1.sig.ct = []) ?_ fun r l => ?_
  · rw [e y.1]
    exact leaves_then (thief_long (S := dealer) F T N () d msg apart one size y.1 y.2 h) fun r l =>
      leaves_served (P := fun f : Forgery types => f.sig.ct = []) _ (Release.via_leaves _ (void _ _ l)) _
  · obtain ⟨f, _ | ⟨_ | _, _⟩⟩ := r
    · exact void_none
    · exact void_none
    show Void (if Common.weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none)
    split_ifs
    exacts [by rintro _ ⟨rfl⟩; exact l, nofun]
end Graupel.Adaptive.After.Strong.Control
