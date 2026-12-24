import Graupel.Adaptive.Keys.Proof.Counts
import Graupel.Adaptive.Keys.Witness.MoreSpec
import Graupel.Adaptive.Whole.Witness.Limit
import Graupel.Proof.Tamper.Counts
/-! # After influenced keys: the limits are small for the thief, proved -/
noncomputable section
namespace Graupel.Adaptive.After.Control
open Classical Finset Function Common Common.Threshold Graupel.Falls
open Graupel.Adaptive.Control (Long Bad top fixed_false pr_false no_advantage refused no_forgery fallen mem_fallen corrupt_fall count_fall)
open Graupel.Key (leaves_run leaves_served)
open Graupel.Tamper (leaves_late)
variable {S : Source}

theorem leaves_then {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {p : Prog Q R α}
    {f : α → Prog Q R β} {s P P'} (u : Leaves P (p.serve h s)) (v : ∀ r, P r → Leaves P' ((f r.1).serve h r.2)) :
    Leaves P' ((p >>= f).serve h s) := (congrArg (Leaves P') (Law.serve_bind ..)).mpr (u.bind v)

/-! ## A signature with a long response gives no solver an advantage -/
section
variable {B : Caller S} (D : Drift S) (c : ∀ i, Leaves Bad (B i))
theorem bad_none : Bad none := nofun
theorem void_long : Long Reuse.void :=
  fun u => absurd ((le_sup (f := fun i => (centred Reuse.void.z i).natAbs) (mem_univ 0)).trans_lt u) (by decide +kernel)
include c
theorem fresh_bad : (∀ i, Leaves Bad (tableless D B i)) ∧ ∀ i, Leaves Bad (freshBlocks D B i) := by
  have t : ∀ i, Leaves Bad (tableless D B i) := leaves_run (toCore D) c fun
    | _, .inl _, _ | _, .inr (false, _), _ => bad_none
    | a, .inr (true, _), h => (show Bad a from h)
  exact ⟨t, leaves_run (toInner D) t (leaves_late (P := Bad) (fun a _ h => (show Bad a from h)) bad_none)⟩
set_option exponentiation.threshold 600 in
attribute [local irreducible] Leaves in
theorem no_lower (rel) : advGenerator rel D B = 0 ∧ advLock rel D B = 0 := by
  obtain ⟨t, f⟩ := fresh_bad D c
  have l (i) : Leaves (· = false) ((toLock rel D).run (freshBlocks D B) i) := by
    refine leaves_run (toLock rel D) f (leaves_late (L := Signer.toLock caps engine rel) (P' := (· = false)) (fun a s h => ?_) rfl) i
    exact no_forgery _ _ h _
  have b : Leaves (· = false) ((toBlocks rel D).run (tableless D B) ()) := by
    refine leaves_run (toBlocks rel D) t (leaves_late (L := Signer.toBlocks caps engine rel) (P' := (· = false)) (fun a s h => ?_) rfl) ()
    exact no_forgery _ _ h _
  refine ⟨no_advantage generator (fun _ _ _ => rfl) b, sum_eq_zero fun m _ => no_advantage lockLwe (fun _ _ _ => rfl) ?_⟩
  refine leaves_run (Centre.reduction (Proof.Sign.setup caps engine) m) l (fun a s h => ?_) ()
  unfold Leaves; exact h
attribute [local irreducible] Leaves in
theorem no_key (rel) : advForgery rel D B = 0 := by
  have l (i) : Leaves Bad ((toStatic D).run (freshBlocks D B) i) := by
    refine leaves_run (toStatic D) (fresh_bad D c).2 (leaves_late (P := Bad) (P' := Bad) (fun a _ h => ?_) bad_none) i
    unfold Leaves; exact h
  unfold advForgery
  generalize (toStatic D).run (freshBlocks D B) = X at l
  have o (i) : Leaves (fun x : Bytes × Sig => Long x.2 ∨ x.2.ct = []) ((toForger rel D).run X i) := by
    have lost : (fun x : Bytes × Sig => Long x.2 ∨ x.2.ct = []) ([], ⟨[], 0, fun _ => false⟩) := .inr rfl
    unfold toForger
    split_ifs <;> refine leaves_run _ l (leaves_late (P := Bad) (P' := fun x : Bytes × Sig => Long x.2 ∨ x.2.ct = [])
      (fun a s h => ?_) lost) i <;> cases a <;> with_unfolding_all show _ ∨ _
    exacts [.inr rfl, .inl (h _ rfl), .inr rfl, .inl (h _ rfl)]
  refine pr_false _ ((top _).bind fun k _ => (o k.1).bind fun x hx => ?_)
  obtain ⟨m, s⟩ := x
  refine Leaves.bind (P := Not) (refused _ _ _ hx) fun a h => ?_
  with_unfolding_all exact fun e => h e.1
end
theorem no_dealt (rel) {B : Caller dealer} (c : ∀ i, Leaves Bad (B i)) : Dealt.table rel B = 0 := by
  have a : advantage openingLwe ((Dealt.toOpening rel).run B ()) = 0 := no_advantage openingLwe (fun _ _ _ => rfl)
    (leaves_run (Dealt.toOpening rel) (P' := (· = false)) c (fun
      | _, .inl _, _ | _, .inr (false, _), _ => (rfl : false = false)
      | _, .inr (true, _), h => no_forgery _ _ h _) ())
  have b : advantage circular ((Dealt.toCircular rel).run B ()) = 0 := no_advantage circular (fun _ _ _ => rfl)
    (leaves_run (Dealt.toCircular rel) (P' := (· = false)) c (fun
      | _, .inl _, _ | _, .inr (false, _), _ => (rfl : false = false)
      | _, .inr (true, _), h => no_forgery _ _ h _) ())
  rw [Dealt.table, a, b, add_zero]
theorem no_ideal (rel) {B : Caller ideal} (c : ∀ i, Leaves Bad (B i)) : Ideal.table rel B = 0 := by
  have a : advantage IdealKeygen.openingLwe ((Ideal.toOpening rel).run B ()) = 0 := no_advantage IdealKeygen.openingLwe (fun _ _ _ => rfl)
    (leaves_run (Ideal.toOpening rel) (P' := (· = false)) c (fun
      | _, .inl _, _ | _, .inr (false, _), _ => (rfl : false = false)
      | _, .inr (true, _), h => no_forgery _ _ h _) ())
  have b : advantage IdealKeygen.circular ((Ideal.toCircular rel).run B ()) = 0 := no_advantage IdealKeygen.circular (fun _ _ _ => rfl)
    (leaves_run (Ideal.toCircular rel) (P' := (· = false)) c (fun
      | _, .inl _, _ | _, .inr (false, _), _ => (rfl : false = false)
      | _, .inr (true, _), h => no_forgery _ _ h _) ())
  rw [Ideal.table, a, b, add_zero]

/-! ## The thief -/
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α β : Type}
/-- The parties that the layer front counts as corrupted. -/
def counted : Bool × Log (scheme F T N) ⊕ Bool × Holding F T N → Finset Party | .inl s => fallen s.2 | .inr s => fallen s.2.log
theorem fall_front (j : Party) (s) : Leaves (fun r => (counted F T N r.2 = counted F T N s ∧ r.1 = none) ∨
    (#(counted F T N s) + 1 < T ∧ #(counted F T N r.2) ≤ #(counted F T N s) + 1 ∧ insert j (counted F T N s) ⊆ counted F T N r.2))
    ((front S F T N).host (.inl (.inl (.corrupt j))) s) := by
  have grow (w : Log (scheme F T N)) : insert j (fallen w) ⊆ fallen (w.add (.corrupt j)) := fun i m =>
    mem_fallen.2 (corrupt_fall.2 ((mem_insert.1 m).imp_right mem_fallen.1))
  rcases s with ⟨b, w⟩ | ⟨b, w⟩ <;> refine Leaves.map _ (leaves_via' _ ?_)
  · show Leaves _ (ite _ _ _)
    split_ifs with c
    exacts [(top _).bind fun _ _ => Or.inr ⟨c.1, count_fall, grow _⟩, Or.inl ⟨rfl, rfl⟩]
  · show Leaves _ (ite _ _ _)
    split_ifs with c
    exacts [(top _).bind fun _ _ => Or.inr ⟨c.1, count_fall, grow _⟩, Or.inl ⟨rfl, rfl⟩]
theorem falls_front : ∀ (l : List Party) (s), #(counted F T N s) < T → Leaves
    (fun r => #(counted F T N r.2) < T ∧ counted F T N s ⊆ counted F T N r.2 ∧ ∀ j, (r.1 j).isSome → j ∈ counted F T N r.2)
    ((moves S F T N (falls F T N l)).serve (front S F T N).host s)
  | [], _, h => ⟨h, Subset.rfl, nofun⟩
  | j :: l, s, h => by
    have tail (y) (s') (h' : #(counted F T N s') < T) (sub : counted F T N s ⊆ counted F T N s') (hy : Option.isSome y → j ∈ counted F T N s') :
        Leaves (fun r => #(counted F T N r.2) < T ∧ counted F T N s ⊆ counted F T N r.2 ∧ ∀ i, (r.1 i).isSome → i ∈ counted F T N r.2)
          ((moves S F T N (falls F T N l >>= fun r => pure (update r j y))).serve (front S F T N).host s') := by
      refine (congrArg (fun p => Leaves _ (Prog.serve _ p s')) (Hop.via_bind ..)).mpr ?_
      refine leaves_then (falls_front l s' h') fun r u => ⟨u.1, sub.trans u.2.1, fun i m => ?_⟩
      by_cases e : i = j
      · subst e
        have m : (update r.1 i y i).isSome := m
        rw [update_self] at m; exact u.2.1 (hy m)
      · exact u.2.2 i ((congrArg Option.isSome (update_of_ne e ..)).symm.trans m)
    refine (fall_front F T N j s).bind fun r u => ?_
    rcases u with ⟨e, e'⟩ | ⟨c, few, sub⟩
    · exact tail r.1 r.2 (e ▸ h) (e ▸ Subset.rfl) (by rw [e']; nofun)
    · exact tail r.1 r.2 (few.trans_lt c) ((subset_insert ..).trans sub) fun _ => sub (mem_insert_self ..)
theorem named_front (x) (s) (h : ∀ m, x ≠ .inl (.inl m)) : Leaves (fun r => counted F T N r.2 = counted F T N s) ((front S F T N).host x s) := by
  rcases x with (m | d) | c
  · exact (h m rfl).elim
  · rcases s with ⟨_ | _, w⟩ | s
    exacts [rfl, fun _ => rfl, rfl]
  · rcases s with ⟨_ | _, w⟩ | s
    exacts [fun _ => rfl, rfl, rfl]
variable {C C' : Finset Party} (c : S.Choice) (d : Change) (msg : Bytes)
theorem thief_front (apart : Disjoint C C') (one : 1 ≤ T) (size : #C + #C' = T) (i) :
    Leaves Bad ((front S F T N).run (thief S F T N C C' c d msg) i) := by
  unfold Layer.run aside
  refine Leaves.bind (P := fun r => Bad r.1) (leaves_served (P := Bad) _ ?_ _) fun r h => (show Bad r.1 from h)
  refine Leaves.bind (P := fun y : Given E × (Bool × Log (scheme F T N) ⊕ Bool × Holding F T N) => counted F T N y.2 = ∅)
    (Leaves.map _ (leaves_via' _ (Leaves.map _ ((top _).bind fun _ _ => (top _).bind fun _ _ => (top _).bind fun _ _ =>
      eq_empty_of_forall_notMem fun j m => List.not_mem_nil (mem_fallen.1 m))))) fun y h => ?_
  refine Leaves.bind (P := fun r : Forgery types × (Bool × Log (scheme F T N) ⊕ Bool × Holding F T N) => Long r.1.sig) ?_ fun r l => ?_
  · refine leaves_then (falls_front F T N _ y.2 (by rw [h]; exact one)) fun r u => ?_
    refine (named_front F T N (.inr c) r.2 nofun).bind fun r₁ e₁ => (named_front F T N (.inl (.inr d)) r₁.2 nofun).bind fun r₂ e₂ => ?_
    refine (congrArg (fun p => Leaves _ (Prog.serve _ p r₂.2)) (Hop.via_bind ..)).mpr ?_
    refine leaves_then (falls_front F T N _ r₂.2 (by rw [e₂, e₁]; exact u.1)) fun r' u' => ?_
    rw [if_neg fun all => (card_le_card (s := C ∪ C') fun j m => (mem_union.1 m).elim
      (fun m => u'.2.1 (e₂ ▸ e₁ ▸ u.2.2 j (all.1 j m))) fun m => u'.2.2 j (all.2 j m)).not_gt
      (by rw [card_union_of_disjoint apart, size]; exact u'.1)]
    exact void_long
  · obtain ⟨f, _ | ⟨_ | _, _⟩⟩ := r
    · exact bad_none
    · exact bad_none
    show Bad (if Common.weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none)
    split_ifs
    exacts [by rintro _ ⟨rfl⟩; exact l, nofun]
/-- The list of hashed inputs is empty. -/
def Empty : (toCollision S F T N).σ → Prop | .inl _ => True | .inr s => s.2.2 = []
/-- While p is served, no party hashes anything. -/
def Mute (p : Player S F T N α) : Prop := ∀ s, Empty F T N s → Leaves (fun r => Empty F T N r.2) (p.serve (toCollision S F T N).host s)
variable {F T N} in
theorem Mute.bind {p : Player S F T N α} {k : α → Player S F T N β} (h : Mute F T N p) (h' : ∀ a, Mute F T N (k a)) : Mute F T N (p.bind k) :=
  fun s e => leaves_then (h s e) fun r e => h' r.1 r.2 e
theorem mute_call (x : Call S F T N) (h : ∀ i run y, x ≠ .inl (.inl (.step i run y))) : Mute F T N (call x) := fun s e => by
  refine Leaves.bind (P := fun r : Reply S F T N x × (toCollision S F T N).σ => Empty F T N r.2) ?_ fun _ e => e
  rcases x with (x | d) | c
  · rcases s with s | ⟨b, g, l⟩
    · exact Leaves.map _ (.of_forall (fun _ => trivial) _)
    refine Leaves.map _ (Graupel.Release.via_leaves _ ?_)
    cases x with
    | step => exact (h _ _ _ rfl).elim
    | _ => exact Leaves.map _ (.of_forall (fun _ => e) _)
  · rcases s with ⟨_ | _, w⟩ | s
    exacts [trivial, rfl, e]
  · rcases s with ⟨_ | _, w⟩ | s
    exacts [fun _ => trivial, trivial, e]
theorem no_collision : advCollision F T N (thief S F T N C C' c d msg) = 0 := by
  have fall (l) {β : Type} {k : _ → Adaptive.Control.Player F T N β} (h : ∀ r, Mute F T N (moves S F T N (k r))) :
      Mute F T N (moves S F T N (falls F T N l >>= k)) := by
    induction l generalizing k with
    | nil => exact h _
    | cons j l ih =>
      refine (mute_call F T N (.inl (.inl (.corrupt j))) fun _ _ _ e => nomatch e).bind fun y => ?_
      exact (congrArg (fun p => Mute F T N (moves S F T N p)) (Law.bind_assoc (falls F T N l) _ k)).mpr (ih fun r => h _)
  have ask (p : Prog Oracle Oracle.Ans Sig) (f : Sig → Forgery types) :
      Mute F T N (moves S F T N (f <$> lifted F T N (Graupel.Control.asks F T N p))) := by
    induction p with
    | ret a => exact fun _ e => e
    | draw q k ih => exact fun s e b => ih b s e
    | ask z k ih => exact (mute_call F T N (.inl (.inl (.oracle (.inl z)))) fun _ _ _ e => nomatch e).bind ih
  unfold advCollision Graupel.collision odds
  rw [fixed_false]; · rfl
  refine Leaves.bind (P := (· = none)) ?_ fun o h => by subst h; show decide _ = false; simp
  unfold Layer.run aside
  refine Leaves.bind (P := fun r => r.1 = none) (leaves_served (P := (· = none)) _ ?_ _) fun r h => (show r.1 = none from h)
  refine Leaves.bind (P := fun y : Given E × (toCollision S F T N).σ => Empty F T N y.2)
    (Leaves.map _ (.of_forall (fun _ => trivial) _)) fun y h => ?_
  have early : Mute F T N (moves S F T N (falls F T N C.toList)) := by
    simpa only [bind_pure] using fall C.toList (k := pure) fun _ _ e => e
  have mute : Mute F T N (thief S F T N C C' c d msg y.1) := early.bind fun _ =>
    (mute_call F T N (.inr c) fun _ _ _ e => nomatch e).bind fun _ => (mute_call F T N (.inl (.inr d)) fun _ _ _ e => nomatch e).bind fun _ =>
      fall _ fun _ => ask _ _
  refine (mute y.2 h).bind fun r e => ?_
  obtain ⟨_, _ | ⟨_ | _, g, l⟩⟩ := r
  any_goals rfl
  show (l ×ˢ l).find? _ = none
  rw [show l = [] from e]; rfl
attribute [local irreducible] Leaves in
theorem central_bad (apart : Disjoint C C') (one : 1 ≤ T) (size : #C + #C' = T) (i) :
    Leaves Bad (central F T N (thief S F T N C C' c d msg) i) :=
  leaves_through (fun _ h => h) bad_none (leaves_through (fun _ h => h) bad_none (thief_front F T N c d msg apart one size)) i
attribute [local irreducible] Leaves Dealt.table Ideal.table in
theorem small : Small := fun E F T N C C' d msg rel ε q M apart one size => by
  have all {S : Source} (D : Drift S) (table : Bool → Caller S → ℝ) (c) (zero : ∀ B, (∀ i, Leaves Bad (B i)) → table rel B = 0) :
      limit F T N (thief S F T N C C' c d msg) D table rel ε q M = Sizes.size q M ε 0 := by
    have b := central_bad F T N c d msg apart one size
    unfold limit Sizes.size
    dsimp only
    generalize central F T N (thief S F T N C C' c d msg) = B at b ⊢
    rw [no_collision, zero B b, (no_lower D b rel).1, (no_lower D b rel).2, no_key D b rel, add_zero, add_zero, mul_zero]
  exact ⟨all dealt Dealt.table () fun _ => no_dealt rel, fun c => all drawn Ideal.table c fun _ => no_ideal rel⟩
end Graupel.Adaptive.After.Control
