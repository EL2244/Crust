import Flurry.Proof.DealLogic
import Flurry.Proof.BaseFrame
import Common.Basic
import Common.MLDSA
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # Dealing: the code that keeps copies of the streams, and what the parts of the codes leave unchanged -/
noncomputable section
open Common
namespace Flurry.Deal
open Classical Finset Function
variable {G : Setting} {α : Type}

/-- The points at which an honest pair's function gives a stream. -/
def IsDeal (z : Bytes ⊕ Own G) : Prop := ∃ a b grp i j d, z = .inr (.hidden a b (.deal grp i j d))
abbrev Oracle (G : Setting) := (z : Bytes ⊕ Own G) → Plain G z
def cellAt (g : Oracle G) (a b : Party G) (grp : Bytes) (i j : Party G) (d : Dig) : Share :=
  g (.inr (.hidden a b (.deal grp i j d)))
/-- The stream u_ij of an honest pair. -/
def cell (g : Oracle G) (grp : Bytes) (i j : Party G) (d : Dig) : Share := cellAt g (min i j) (max i j) grp i j d
/-- dealing, but an offer with a new digest reads its streams, and keeps them less L s1. -/
def copying (A : Mat) : MidCode G := { dealing A with
  offer := fun m grp i => do
    let x ← up (sample G.piece); let K ← get; let sent ← shut m (.piece grp i) x (ofPlain (image A x))
    let u ← each G.N fun j =>
      if j ∈ G.C ∨ sent.1 ∉ K.fresh then byPair m i j (.deal grp i j sent.1) else up (sample (unif Share))
    modify fun K => { K with points := update K.points m.next fun j => u j - line G.C j • modq x.1 }
    pure (sent, padded G.T i (modq x.1) u) }

/-! ## Digests only join the list, and secrets change only at the next number -/
def Grown (K0 : Mid G) (n : ℕ) (K : Mid G) : Prop := K0.fresh <:+ K.fresh ∧ ∀ o ≠ n, K.x o = K0.x o
theorem Grown.refl (K : Mid G) (n : ℕ) : Grown K n K := ⟨List.suffix_refl _, fun _ _ => rfl⟩
section Parts
variable {J : Mid G → Prop} {m : Mem G}
def NoDeal (z : Bytes ⊕ Own G) : Prop := ¬ IsDeal z
theorem walks_h (x : GIn G) : Walks (R := Plain G) NoDeal (fun _ => True) (own (.g x)) :=
  ⟨(by rintro ⟨_, _, _, _, _, _, h⟩; cases h), fun _ => trivial⟩
theorem walks_f (y : Bytes) : Walks (R := Plain G) NoDeal (fun _ => True) (fipsCall y) :=
  ⟨(by rintro ⟨_, _, _, _, _, _, h⟩; cases h), fun _ => trivial⟩
theorem holds_draw (p : PMF α) {ok} : Holds ok J (up (sample p) : MidAct G α) := .up (walks_sample p)
theorem holds_byPair {i j : Party G} {x : Paired G} (h : j ∈ G.C ∨ ∀ grp a b d, x ≠ .deal grp a b d) :
    Holds NoDeal J (byPair m i j x : MidAct G x.Ans) := by
  refine .up ?_
  split_ifs with hj
  · exact walks_h (.pair _ x)
  · refine ⟨?_, fun _ => trivial⟩
    rintro ⟨_, _, _, _, _, _, e⟩; cases e; exact (h.resolve_left hj) _ _ _ _ rfl
theorem holds_any {i j : Party G} {x : Paired G} : Holds (fun _ => True) J (byPair m i j x : MidAct G x.Ans) := by
  refine .up ?_
  split_ifs <;> exact ⟨trivial, fun _ => trivial⟩
theorem holds_baseOf (k w sum) : Holds NoDeal J (baseOf m k w sum : MidAct G Share) :=
  .bind (.each fun _ => .ite _ (fun h => holds_byPair (.inl (mem_inter.1 h).2)) fun _ => .pure _) fun _ => .pure _
theorem holds_turnsOf (k : Key G) : Holds NoDeal J (turnsOf k : MidAct G _) := .map (.up (walks_h _)) _
theorem holds_masks (k S β) : Holds NoDeal J (masksBy byPair m k S β) :=
  .each fun _ => .ite _ (fun _ => holds_byPair (.inr (by simp))) fun _ => .pure _
variable {K0 : Mid G}
theorem holds_shut (st x v) : Holds NoDeal (Grown K0 m.next) (shut m st x v) :=
  .bind (holds_draw _) fun _ => .bind (.up (walks_h _)) fun _ => .bind (.modify fun _ h =>
    ⟨h.1.trans (List.suffix_cons ..), fun o ho => (update_of_ne ho ..).trans (h.2 o ho)⟩) fun _ => .pure _
theorem graded_holds {Q σ : Type} {R : Q → Type} (ok : Q → Prop) (J : σ → Prop) :
    Graded (R := R) fun _ _ p => Holds ok J p := ⟨fun _ => .need, fun _ _ _ _ _ _ => .bind, fun _ _ _ _ h _ => h⟩
abbrev free : Costs := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
variable (A : Mat) (K0 m)
theorem parts_dealing : Parts (fun _ _ p => Holds NoDeal (Grown K0 m.next) p) (dealing A) free m where
  h x := ⟨⟨fun s hs => (walks_h x).map fun v _ => by cases mark x v <;> exact ⟨hs.1, hs.2⟩⟩,
    ⟨fun s hs => by rw [act_act_run, Functor.map_map]; exact (walks_h x).map fun _ _ => hs⟩⟩
  f y := ⟨⟨fun s hs => by rw [lift_run, Code.callH, Functor.map_map]; exact (walks_f y).map fun _ _ => ⟨hs.1, hs.2⟩⟩,
    ⟨fun s hs => by rw [act_act_run, Functor.map_map]; exact (walks_f y).map fun _ _ => hs⟩⟩
  offer grp i := .bind (holds_draw _) fun _ => .bind (holds_shut ..) fun _ =>
    .bind (.bind (.each fun _ => .ite _ (fun h => holds_byPair (.inl h)) fun _ => holds_draw _) fun _ =>
      .bind (.modify fun _ h => ⟨h.1, h.2⟩) fun _ => .pure _) fun _ => .pure _
  «open» o k := .bind (.modify fun _ h => ⟨h.1, h.2⟩) fun _ => .bind .get fun _ => .pure _
  keep κ k r w sum := .bind (holds_baseOf ..) fun _ => .bind (.modify fun _ h => ⟨h.1, h.2⟩) fun _ => holds_byPair (.inr (by simp))
  enter κ k r w sum v := .bind (holds_baseOf ..) fun _ => .bind .get fun _ => .bind (holds_byPair (.inr (by simp))) fun _ =>
    .bind (.test _) fun _ => .bind (.modify fun _ h => ⟨h.1, h.2⟩) fun _ => holds_draw _
  commit k := .bind (holds_draw _) fun _ => holds_shut ..
  reveal τ k a ct := .bind .get fun _ => .pure _
  answer τ k a ct w e β := .bind (holds_masks ..) fun _ => .bind (holds_turnsOf _) fun _ => .bind .get fun _ => .pure _
  give k j x := holds_byPair (.inr (by simp))
  take k j x tag := .bind (holds_byPair (.inr (by simp))) fun _ => .pure _
theorem parts_based : Parts (fun _ _ p => Holds (fun _ => True) (Grown K0 m.next) p) (based A True) free m :=
  have h := parts_dealing m K0 A
  have w {α} {p : MidAct G α} (h : Holds NoDeal (Grown K0 m.next) p) := h.imp (ok' := fun _ => True) fun _ _ => trivial
  { h := fun x => ⟨w ⟨fun s hs => (walks_h x).map fun v _ => by cases mark x v <;> exact ⟨hs.1, hs.2⟩⟩,
      w ⟨fun s hs => by rw [act_act_run, Functor.map_map]; exact (walks_h x).map fun _ _ => hs⟩⟩
    f := fun y => ⟨w ⟨fun s hs => by
        rw [lift_run, Code.callH, Functor.map_map]; exact (walks_f y).map fun _ _ => ⟨hs.1, hs.2⟩⟩,
      w ⟨fun s hs => by rw [act_act_run, Functor.map_map]; exact (walks_f y).map fun _ _ => hs⟩⟩
    offer := fun _ _ => .bind (holds_draw _) fun _ => .bind (w (holds_shut ..)) fun _ =>
      .bind (.each fun _ => holds_any) fun _ => .pure _
    «open» := fun _ _ => .bind .get fun _ => .pure _
    keep := fun κ k r v sum => w (h.keep κ k r v sum)
    enter := fun κ k r v sum e => w (h.enter κ k r v sum e)
    commit := fun k => w (h.commit k)
    reveal := fun τ k a ct => w (h.reveal τ k a ct)
    answer := fun _ _ _ _ _ _ _ => .bind (w (holds_masks ..)) fun _ => .bind (w (holds_turnsOf _)) fun _ =>
      .bind (.each fun _ => .ite _ (fun _ => holds_any) fun _ => .pure _) fun _ => .bind .get fun _ => .pure _
    give := fun k j x => w (h.give k j x)
    take := fun k j x tag => w (h.take k j x tag) }
end Parts
/-- A step of a guarded code whose parts have the property has it too. -/
theorem step_walks {c : MidCode G} {ok} {J : Mid G → Prop} {m : Mem G} (hc : Parts (fun _ _ p => Holds ok J p) c free m)
    (rho A x) (K : Mid G) (hK : J K) : Walks ok (fun r => J r.2.2) ((step (guard c) rho A x).run (m, K)) := by
  rw [step_run]
  exact (((graded_holds ok J).inner (hc.guard (graded_holds ok J)) rho A x).run K hK).map fun _ h => h

/-! ## The parts that both codes share ignore points and pieces -/
/-- The state with other points and pieces. -/
def reset (P : ℕ → Party G → Share) (Q : Dig → Party G → (Party G → Share) × Pair) (K : Mid G) : Mid G :=
  { K with points := P, pieces := Q }
section Follows
variable {g : Oracle G} {P : ℕ → Party G → Share} {Q : Dig → Party G → (Party G → Share) × Pair} {m : Mem G} (A : Mat)
theorem follows_byPair (i j : Party G) (x : Paired G) :
    Follows g (reset P Q) (byPair m i j x : MidAct G x.Ans) (byPair m i j x) := .up _
theorem follows_baseOf (k w sum) : Follows g (reset P Q) (baseOf m k w sum : MidAct G Share) (baseOf m k w sum) :=
  .bind (.each fun _ => .ite _ (follows_byPair ..) (.pure _)) fun _ => .pure _
theorem follows_turnsOf (k : Key G) : Follows g (reset P Q) (turnsOf k : MidAct G _) (turnsOf k) := .map (.up _) _
theorem follows_masks (k S β) : Follows g (reset P Q) (masksBy byPair m k S β) (masksBy byPair m k S β) :=
  .each fun _ => .ite _ (follows_byPair ..) (.pure _)
theorem follows_shut (st x v) : Follows g (reset P Q) (shut m st x v) (shut m st x v) :=
  .bind (.up _) fun _ => .bind (.up _) fun _ => .bind (.modify fun _ => rfl) fun _ => .pure _
theorem follows_keep (κ k r w sum) :
    Follows g (reset P Q) ((guard (based A True)).keep m κ k r w sum) ((guard (copying A)).keep m κ k r w sum) :=
  .bind (follows_baseOf ..) fun _ => .bind (.modify fun _ => rfl) fun _ => follows_byPair ..
theorem follows_enter (κ k r w sum v) :
    Follows g (reset P Q) ((guard (based A True)).enter m κ k r w sum v) ((guard (copying A)).enter m κ k r w sum v) :=
  .bind (.test _) fun _ => .bind (.bind (follows_baseOf ..) fun _ => .get fun _ => .bind (follows_byPair ..) fun _ =>
    .bind (.test _) fun _ => .bind (.modify fun _ => rfl) fun _ => .up _) fun _ => .bind (.test _) fun _ => .pure _
theorem follows_commit (k) : Follows g (reset P Q) ((guard (based A True)).commit m k) ((guard (copying A)).commit m k) :=
  .bind (.up _) fun _ => follows_shut ..
theorem follows_reveal (τ k a ct) :
    Follows g (reset P Q) ((guard (based A True)).reveal m τ k a ct) ((guard (copying A)).reveal m τ k a ct) :=
  .bind (.test _) fun _ => .get fun _ => .pure _
theorem follows_give (k j x) :
    Follows g (reset P Q) ((guard (based A True)).give m k j x) ((guard (copying A)).give m k j x) := follows_byPair ..
theorem follows_takes (k nu J γ tag) :
    Follows g (reset P Q) ((guard (based A True)).takes m k nu J γ tag) ((guard (copying A)).takes m k nu J γ tag) :=
  .each fun _ => .ite _ (.bind (.bind (follows_byPair ..) fun _ => .pure _) fun _ => .pure _) (.pure _)
theorem follows_checks (k tag) :
    Follows g (reset P Q) ((guard (based A True)).checks m k tag) ((guard (copying A)).checks m k tag) :=
  .each fun _ => .ite _ (.bind (.bind (follows_byPair ..) fun _ => .pure _) fun _ => .pure _) (.pure _)
end Follows
end Flurry.Deal
