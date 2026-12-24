import Gyre.Keyed.Proof.CountCode
import Gyre.Keyed.Proof.Mimic
/-! # The dealings that an input names, and the hashed keys that a move asks for -/
noncomputable section
namespace Gyre.Keyed
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {p : Setup} {π : Primitives} {α β : Type}

abbrev Dealing (p : Setup) (π : Primitives) := Batch p π × Party p × Wires p π
def Script.dealt (V : Script p π) (sid : Batch p π) : Set (Dealing p π) := {d | ∃ i, ∃ h ∈ V.heads i, d = (sid, i, h.wires)}
def Job.dealt : Job p π → Set (Dealing p π) | .keygen => ∅ | .sign a .. => a.script.dealt (.keygen, a.members)
def In.dealt : In p π → Set (Dealing p π)
  | .pad _ sid V .. | .coin sid V => sid.1.dealt ∪ V.dealt sid
  | .deal sid i w => sid.1.dealt ∪ {(sid, i, w)}
  | _ => ∅
theorem Script.dealt_card (V : Script p π) (sid) : (V.dealt sid).encard ≤ p.N := by
  have : V.dealt sid ⊆ (fun i => (sid, i, ((V.heads i).map (·.wires)).getD fun _ => none)) '' Set.univ := by
    rintro _ ⟨i, h, e, rfl⟩; exact ⟨i, trivial, by simp [Option.mem_def.1 e]⟩
  exact (Set.encard_le_encard this).trans ((Set.encard_image_le _ _).trans (by simp))
theorem Job.dealt_card (a : Job p π) : a.dealt.encard ≤ p.N := by
  cases a
  · simp [Job.dealt]
  · exact Script.dealt_card ..
theorem In.dealt_card (hN : 1 ≤ p.N) (x : In p π) : x.dealt.encard ≤ (2 * p.N : ℕ) := by
  have two {A B : Set (Dealing p π)} (a : A.encard ≤ p.N) (b : B.encard ≤ p.N) : (A ∪ B).encard ≤ (2 * p.N : ℕ) :=
    (Set.encard_union_le _ _).trans ((add_le_add a b).trans (by push_cast; rw [two_mul]))
  cases x <;> simp only [In.dealt]
  case pad => exact two (Job.dealt_card _) (Script.dealt_card ..)
  case coin => exact two (Job.dealt_card _) (Script.dealt_card ..)
  case deal => exact two (Job.dealt_card _) (by simpa using hN)
  all_goals simp
/-- The digest in a dealer's wire to the next member. -/
def Dealing.own (d : Dealing p π) : Digest := ((d.2.2 (anchor d.1.2 d.2.1)).map (·.kappa)).getD 0
theorem Script.names_sub (V : Script p π) (sid : Batch p π) : V.names sid.2 ⊆ Dealing.own '' V.dealt sid := by
  rintro _ ⟨i, h, e, a, e', rfl⟩; exact ⟨_, ⟨i, h, e, rfl⟩, by simp [Dealing.own, Option.mem_def.1 e']⟩
theorem In.names_sub (x : In p π) : x.names ⊆ Dealing.own '' x.dealt := by
  have job (a : Job p π) : a.names ⊆ Dealing.own '' a.dealt := by
    cases a
    · simp [Job.names]
    · exact Script.names_sub _ (.keygen, _)
  cases x <;> simp only [In.names, In.dealt, Set.image_union, Set.empty_subset]
  case pad => exact Set.union_subset_union (job _) (Script.names_sub _ _)
  case coin => exact Set.union_subset_union (job _) (Script.names_sub _ _)
  case deal =>
    refine Set.union_subset_union (job _) ?_
    rintro _ ⟨a, e, rfl⟩; exact ⟨_, rfl, by simp [Dealing.own, Option.mem_def.1 e]⟩

/-- A mark on calls that spares the service, masks, halves, tags and streams, and weighs `k` at most on a hashed key. -/
structure Mark (o : Service p.N π ⊕ In p π → Bool) (k : ℕ) : Prop where
  use : ∀ x, o (.inl x) = false
  mask : ∀ b K c s i l κ, o (.inr (.mask b K c s i l κ)) = false
  half : ∀ K s i l, o (.inr (.half K s i l)) = false
  tagKey : ∀ K s i l, o (.inr (.tagKey K s i l)) = false
  tag : ∀ K s i l y, o (.inr (.tag K s i l y)) = false
  stream : ∀ K s i l, o (.inr (.stream K s i l)) = false
  kappa : ∀ K s i l, (o (.inr (.kappa K s i l))).toNat ≤ k
namespace Mark
variable {o : Service p.N π ⊕ In p π → Bool} {k : ℕ} (h : Mark o k) (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
include h
theorem use0 (x : Service p.N π) (n) : (Keyed.use x).Calls o n := Prog.Calls.call_zero (h.use _) _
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
theorem admit0 (n) (x : Proc p π) (M e a b c) : (checkList enc n x M e a b c).Calls o 0 :=
  calls_bind0 (calls_each0 fun _ => calls_elim _ trivial fun _ => h.signedBy0 ..) fun _ =>
  calls_bind0 (calls_each0 fun _ => h.signedBy0 ..) fun _ =>
  calls_bind0 (calls_each0 fun _ => .ite (.pure _ _) (h.use0 ..)) fun _ => trivial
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
      | exact coin _ ‹_› | apply parts | apply Prog.Calls.map | apply calls_bind0 | apply calls_elim | intro _
    | split
theorem driveN (mv) (s : State p π) (hm : ∀ n M e a b, mv = .deal n M e a b → s.procs[n]? = none)
    (pad : ∀ x ∈ s.procs[mv.proc]?, ∀ M ∈ x.members, ∀ V ∈ x.script,
      (∀ K G v i l, o (.inr (.pad K (x.job, M.1) V G v i l)) = false) ∧ o (.inr (.coin (x.job, M.1) V)) = false)
    (deal : ∀ x ∈ s.procs[mv.proc]?, ∀ M ∈ x.members, ∀ n D hd a b, mv = .test n D hd a b → ∀ i, ∀ y ∈ hd i,
      o (.inr (.deal (x.job, M.1) i y.wires)) = false) : (drive enc Γ H E mv s).Calls o (p.N * k) := by
  unfold drive
  split
  · exact .map (h.use0 ..)
  · exact .ite (calls_bind0 (closed_calls ..) fun _ => calls_bind0 (h.use0 ..) fun _ => .pure _ _) (.pure _ _)
  · next e => exact absurd ((hm _ _ _ _ _ rfl).symm.trans e) (by simp)
  · exact .pure _ _
  · rename_i x _ _ _ _ hx
    cases hM : x.members with
    | none => exact .pure _ _
    | some M => exact h.stepN enc Γ H E _ _ _ _ _ _ (pad x hx M hM) (deal x hx M hM)
  · exact .pure _ _
end Mark
def isK : Service p.N π ⊕ In p π → Bool | .inr (.kappa ..) => true | _ => false
def outside (U : Set (Dealing p π)) : Service p.N π ⊕ In p π → Bool | .inr x => ¬ x.dealt ⊆ U | _ => false
theorem mark_isK : Mark (isK (p := p) (π := π)) 1 := ⟨fun _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
  fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => le_rfl⟩
theorem mark_outside (U : Set (Dealing p π)) : Mark (outside U) 0 := by constructor <;> simp [outside, In.dealt]
end Gyre.Keyed
