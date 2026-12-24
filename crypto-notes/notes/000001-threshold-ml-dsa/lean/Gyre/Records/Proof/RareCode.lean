import Gyre.Records.Proof.Seats
import Gyre.Records.Proof.CountCode
import Gyre.Records.Proof.Mimic
/-! # The dealings that an input names, and the hashed keys that a move asks for -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key closed Digest Long spread start inlay closed_calls calls_bind0 calls_bindL calls_each0 calls_elim calls_foldlM calls_mapM)
variable {p : Setup} {π : Primitives} {α β : Type}

abbrev Dealing (p : Setup) (π : Primitives) := Batch p π × Party p × Wires p π
def Script.dealt (V : Script p π) (sid : Batch p π) : Set (Dealing p π) := {d | ∃ i, ∃ h ∈ V.heads i, d = (sid, i, h.wires)}
/-- The dealings along a name, if it is short enough to translate. -/
def Label.dealt : Label p π → Set (Dealing p π)
  | .born R r M V .. => V.dealt (.keygen R r, M)
  | .moved old R r M V => if π.slots ≤ old.depth then ∅ else old.dealt ∪ V.dealt (.reshare old R r, M)
def Job.dealt (x : Job p π) : Set (Dealing p π) := x.name.elim ∅ Label.dealt
def In.dealt : In p π → Set (Dealing p π)
  | .pad _ sid V .. | .coin sid V => sid.1.dealt ∪ V.dealt sid
  | .deal sid i w => sid.1.dealt ∪ {(sid, i, w)}
  | _ => ∅
theorem Script.dealt_card (V : Script p π) (sid) : (V.dealt sid).encard ≤ p.N := by
  have : V.dealt sid ⊆ (fun i => (sid, i, ((V.heads i).map (·.wires)).getD fun _ => none)) '' Set.univ := by
    rintro _ ⟨i, h, e, rfl⟩; exact ⟨i, trivial, by simp [Option.mem_def.1 e]⟩
  exact (Set.encard_le_encard this).trans ((Set.encard_image_le _ _).trans (by simp))
theorem card_union {A B : Set α} {a b : ℕ} (h : A.encard ≤ a) (h' : B.encard ≤ b) : (A ∪ B).encard ≤ (a + b : ℕ) :=
  (Set.encard_union_le _ _).trans ((add_le_add h h').trans (by push_cast; rfl))
theorem Label.dealt_depth (a : Label p π) : a.dealt.encard ≤ (p.N * a.depth : ℕ) := by
  induction a with
  | born => simpa [Label.dealt, Label.depth] using Script.dealt_card ..
  | moved old R r M V ih =>
    simp only [Label.dealt, Label.depth]; split
    · simp
    · exact card_union ih (Script.dealt_card ..)
theorem Label.dealt_card (a : Label p π) : a.dealt.encard ≤ (p.N * (π.slots + 1) : ℕ) := by
  cases a with
  | born => exact (Script.dealt_card ..).trans (by exact_mod_cast Nat.le_mul_of_pos_right _ (by omega))
  | moved old R r M V =>
    by_cases h : π.slots ≤ old.depth
    · simp [Label.dealt, h]
    · exact (Label.dealt_depth _).trans (by exact_mod_cast Nat.mul_le_mul_left _ (by simp only [Label.depth]; omega))
theorem Job.dealt_card (a : Job p π) : a.dealt.encard ≤ (p.N * (π.slots + 1) : ℕ) := by
  unfold Job.dealt; cases a.name
  · simp
  · exact Label.dealt_card _
theorem In.dealt_card (x : In p π) : x.dealt.encard ≤ (p.N * (π.slots + 1) + p.N : ℕ) := by
  cases x <;> simp only [In.dealt]
  case pad => exact card_union (Job.dealt_card _) (Script.dealt_card ..)
  case coin => exact card_union (Job.dealt_card _) (Script.dealt_card ..)
  case deal _ i _ => exact card_union (Job.dealt_card _) (by simpa using Nat.succ_le_of_lt i.pos)
  all_goals simp
/-- The digest in a dealer's wire to the next member. -/
def Dealing.own (d : Dealing p π) : Digest := ((d.2.2 (anchor d.1.1.com d.1.2 d.2.1)).map (·.kappa)).getD 0
theorem Script.names_sub (V : Script p π) (sid : Batch p π) : V.names sid ⊆ Dealing.own '' V.dealt sid := by
  rintro _ ⟨i, h, e, a, e', rfl⟩; exact ⟨_, ⟨i, h, e, rfl⟩, by simp [Dealing.own, Option.mem_def.1 e']⟩
theorem Label.names_sub (a : Label p π) : a.names ⊆ Dealing.own '' a.dealt := by
  induction a with
  | born => exact Script.names_sub ..
  | moved old R r M V ih =>
    simp only [Label.names, Label.dealt]; split
    · simp
    · rw [Set.image_union]; exact Set.union_subset_union ih (Script.names_sub ..)
theorem In.names_sub (x : In p π) : x.names ⊆ Dealing.own '' x.dealt := by
  have job (a : Job p π) : a.names ⊆ Dealing.own '' a.dealt := by
    unfold Job.names Job.dealt; cases a.name
    · simp
    · exact Label.names_sub _
  cases x <;> simp only [In.names, In.dealt, Set.image_union, Set.empty_subset]
  case pad => exact Set.union_subset_union (job _) (Script.names_sub _ _)
  case coin => exact Set.union_subset_union (job _) (Script.names_sub _ _)
  case deal =>
    refine Set.union_subset_union (job _) ?_
    rintro _ ⟨a, e, rfl⟩; exact ⟨_, rfl, by simp [Dealing.own, Option.mem_def.1 e]⟩

/-- A mark on calls that spares the service, masks, halves, tags, streams and gifts, and weighs `k` at most on a hashed key. -/
structure Mark (o : Service p.N π ⊕ In p π → Bool) (k : ℕ) : Prop where
  use : ∀ x, o (.inl x) = false
  mask : ∀ b K c s i l κ, o (.inr (.mask b K c s i l κ)) = false
  half : ∀ K s i l, o (.inr (.half K s i l)) = false
  tagKey : ∀ K s i l, o (.inr (.tagKey K s i l)) = false
  tag : ∀ K s i l y, o (.inr (.tag K s i l y)) = false
  stream : ∀ K s i l, o (.inr (.stream K s i l)) = false
  give : ∀ K c s V i l, o (.inr (.give K c s V i l)) = false
  kappa : ∀ K s i l, (o (.inr (.kappa K s i l))).toNat ≤ k
namespace Mark
variable {o : Service p.N π ⊕ In p π → Bool} {k : ℕ} (h : Mark o k) (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
include h
theorem use0 (x : Service p.N π) (n) : (Records.use x).Calls o n := Prog.Calls.call_zero (h.use _) _
theorem signedBy0 (i m s n) : (signedBy enc i m s).Calls o n := calls_elim _ trivial fun _ => h.use0 _ _
theorem tagsOn0 (x : Proc p π) (sid y n) : (tagsOn x sid y).Calls o n :=
  calls_each0 fun _ => calls_elim _ trivial fun _ => calls_bind0 (.call_zero (h.tagKey ..) _) fun _ => .map (.call_zero (h.tag ..) _)
theorem valid0 (x : Proc p π) (sid y τ n) : (valid enc x sid y τ).Calls o n := .map <| calls_each0 fun _ => by
  split
  · exact calls_bind0 (.call_zero (h.tagKey ..) _) fun _ => .map (.call_zero (h.tag ..) _)
  · exact h.signedBy0 ..
  · trivial
theorem part0 (x : Proc p π) (sid V G v a) (pad : ∀ K G v i l, o (.inr (.pad K sid V G v i l)) = false) :
    (part x sid V G v a).Calls o 0 := calls_foldlM (fun _ _ =>
  calls_bind0 (.call_zero (h.half ..) _) fun _ => calls_bind0 (.call_zero (h.half ..) _) fun _ =>
    calls_bind0 (.call_zero (pad ..) _) fun _ => .pure _ _) _ _
theorem masked0 (b) (c : π.kem.CT × Key) (sid : Batch p π) (i l κ K n) : (masked b c sid i l κ K).Calls o n :=
  .map (.call_zero (h.mask ..) _)
theorem linkTo0 (σ : Drawn p π) (a i u ek n) : (linkTo σ a i u ek).Calls o n :=
  linkTo_ind (P := (·.Calls o n)) (.pure _ _) (fun _ _ => h.use0 ..) (fun _ _ => h.use0 ..) ..
theorem checkRecord0 (u) (R : Record p π) (links n) : (checkRecord enc u R links).Calls o n :=
  .map (calls_each0 fun _ => h.signedBy0 ..)
theorem reach0 (σ) (x : Proc p π) (R n) : (reach σ x R).Calls o n :=
  .map (calls_each0 fun _ => .ite (h.linkTo0 ..) (.pure _ _))
theorem hand0 (x : Proc p π) (sid V links share n) : (hand enc x sid V links share).Calls o n :=
  calls_bind0 (calls_each0 fun _ => calls_elim _ (.pure _ _) fun _ => .map (.call_zero (h.give ..) _)) fun _ =>
    calls_bind0 (h.use0 ..) fun _ => .pure _ _
theorem gather0 (b j) (sid : Batch p π) (V gifts n) : (gather enc b j sid V gifts).Calls o n := calls_each0 fun _ => by
  split; swap; · exact .pure _ _
  refine calls_bind0 (h.signedBy0 ..) fun _ => ?_
  split; swap; · exact .pure _ _
  exact calls_bind0 (h.use0 ..) fun _ => calls_bind0 (.call_zero (h.give ..) _) fun _ => .pure _ _
theorem arrive0 (σ j) (sid : Batch p π) (V links gifts n) : (arrive enc σ j sid V links gifts).Calls o n := by
  unfold arrive
  split; swap; · exact .pure _ _
  dsimp only
  split; swap; · exact .pure _ _
  exact calls_bind0 (h.checkRecord0 ..) fun _ => .ite (.map (h.gather0 ..)) (.pure _ _)
theorem admit0 (σ n) (x : Proc p π) (M e a b c) : (checkList enc σ n x M e a b c).Calls o 0 :=
  calls_bind0 (calls_each0 fun _ => calls_elim _ trivial fun _ => h.signedBy0 ..) fun _ =>
  calls_bind0 (calls_each0 fun _ => h.signedBy0 ..) fun _ =>
  calls_bind0 (calls_each0 fun _ => .ite (.pure _ _) (.ite (h.linkTo0 ..) (.pure _ _))) fun _ => trivial
theorem publish0 (x : Proc p π) (M e links K coins mine κ item γ sigma) :
    (publish enc x M e links K coins mine κ item (fun _ => pure γ) sigma).Calls o 0 :=
  calls_bind0 (calls_each0 fun _ => calls_elim _ trivial fun _ => .map (h.masked0 ..)) fun _ =>
  calls_bind0 (.pure _ _) fun _ => calls_bind0 (h.use0 ..) fun _ => trivial
theorem unmask1 (x : Proc p π) (sid i w a) : (unmask x sid i w a).Calls o k := by
  have tail (b K c s i l κ) {f : Key → Key} {g : Key → Digest → Option Key} : (do
      let m : Key ← ask (.mask b K c s i l κ); let d : Digest ← ask (.kappa (f m) s i l); pure (g m d) : Code p π _).Calls o k :=
    calls_bind0 (.call_zero (h.mask ..) _) fun _ => calls_bindL ((Prog.Calls.call _).mono (h.kappa ..)) fun _ => .pure _ _
  unfold unmask; dsimp only
  split <;> split <;> first | exact calls_bind0 (.pure _ _) fun _ => tail .. | exact calls_bind0 (h.use0 ..) fun _ => tail ..
theorem testN (x : Proc p π) (sid D hd s a) (deal : ∀ i, ∀ y ∈ hd i, o (.inr (.deal sid i y.wires)) = false) :
    (test enc x sid D hd s a).Calls o (p.N * k) := by
  unfold test
  refine calls_bind0 (calls_each0 fun _ => calls_elim _ (.pure _ _) fun _ => h.signedBy0 ..) fun _ => ?_
  split; · exact .pure _ _
  refine calls_bind0 (calls_each0 fun i => ?_) fun _ => ?_
  · cases e : hd i with
    | none => exact .pure _ _
    | some y => exact .map (.call_zero (deal i y e) _)
  split; · exact .pure _ _
  refine .ite (.pure _ _) ?_
  refine calls_bindL (.each fun _ => calls_elim _ (.pure _ _) fun _ => h.unmask1 ..) fun _ => ?_
  refine .ite ?_ ?_
  · exact calls_bind0 (calls_each0 fun _ => .ite (h.use0 ..) (.pure _ _)) fun _ => .pure _ _
  · refine calls_bind0 (calls_each0 fun _ => ?_) fun _ => .pure _ _
    split
    · exact .map (.call_zero (h.stream ..) _)
    · exact .pure _ _
theorem stepN (n) (x : Proc p π) (sid e mv s)
    (pad : ∀ V ∈ x.script, (∀ K G v i l, o (.inr (.pad K sid V G v i l)) = false) ∧ o (.inr (.coin sid V)) = false)
    (deal : ∀ n D hd a b, mv = .test n D hd a b → ∀ i, ∀ y ∈ hd i, o (.inr (.deal sid i y.wires)) = false) :
    (step enc Γ H E n x sid e mv s).Calls o (p.N * k) := by
  have parts (f : ℕ → Code p π (List Fq)) (l : List ℕ) (h : ∀ a, (f a).Calls o 0) : (l.mapM f).Calls o (p.N * k) :=
    (calls_mapM h l).mono (by omega)
  have coin (V) (e : x.script = some V) : (ask (.coin sid V)).Calls o (p.N * k) := .call_zero (pad V e).2 _
  have part (V G v a) (e : x.script = some V) : (part x sid V G v a).Calls o 0 := h.part0 _ _ _ _ _ _ (pad V e).1
  unfold step; dsimp only
  repeat' first
    | with_reducible first
      | exact Prog.Calls.pure _ _ | exact closed_calls _ _ | exact part _ _ _ _ ‹_› | exact h.tagsOn0 .. | exact h.valid0 ..
      | exact h.testN enc _ _ _ _ _ _ (deal _ _ _ _ _ rfl) | exact h.masked0 .. | exact h.signedBy0 .. | exact h.use0 ..
      | exact coin _ ‹_› | exact h.reach0 .. | exact h.hand0 .. | apply parts | apply Prog.Calls.map | apply calls_bind0 | apply calls_elim | intro _
    | split
theorem driveN (mv) (s : State p π) (hm : ∀ n M e a b, mv = .deal n M e a b → s.procs[n]? = none)
    (pad : ∀ x ∈ s.procs[mv.proc]?, ∀ M ∈ x.members, ∀ V ∈ x.script,
      (∀ K G v i l, o (.inr (.pad K (x.job, M.1) V G v i l)) = false) ∧ o (.inr (.coin (x.job, M.1) V)) = false)
    (deal : ∀ x ∈ s.procs[mv.proc]?, ∀ M ∈ x.members, ∀ n D hd a b, mv = .test n D hd a b → ∀ i, ∀ y ∈ hd i,
      o (.inr (.deal (x.job, M.1) i y.wires)) = false) : (drive enc Γ H E mv s).Calls o (p.N * k) := by
  unfold drive
  split
  · exact .map (h.use0 ..)
  · split
    · exact calls_bind0 (h.use0 ..) fun _ => calls_bind0 (h.use0 ..) fun _ => .pure _ _
    · exact .pure _ _
  · split; swap; · exact .pure _ _
    exact calls_bind0 (calls_elim _ (.pure _ _) fun _ => h.checkRecord0 ..) fun _ =>
      .ite (calls_bind0 (closed_calls ..) fun _ => calls_bind0 (h.use0 ..) fun _ => .pure _ _) (.pure _ _)
  · refine calls_bind0 (h.arrive0 ..) fun _ => ?_
    split <;> exact .pure _ _
  · next e => exact absurd ((hm _ _ _ _ _ rfl).symm.trans e) (by simp)
  · exact .pure _ _
  · rename_i x _ _ _ _ _ _ hx
    cases hM : x.members with
    | none => exact .pure _ _
    | some M => exact h.stepN enc Γ H E _ _ _ _ _ _ (pad x hx M hM) (deal x hx M hM)
  · exact .pure _ _
end Mark
def isK : Service p.N π ⊕ In p π → Bool | .inr (.kappa ..) => true | _ => false
def outside (U : Set (Dealing p π)) : Service p.N π ⊕ In p π → Bool | .inr x => ¬ x.dealt ⊆ U | _ => false
theorem mark_isK : Mark (isK (p := p) (π := π)) 1 := ⟨fun _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
  fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => le_rfl⟩
theorem mark_outside (U : Set (Dealing p π)) : Mark (outside U) 0 := by constructor <;> simp [outside, In.dealt]
end Gyre.Records
