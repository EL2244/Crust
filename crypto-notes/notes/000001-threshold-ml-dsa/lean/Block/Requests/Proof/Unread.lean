import Block.Proof.Second.Top
import Block.Proof.CheapToCore
import Common.Threshold.Proof.Simulate
/-! # The core signs only what the adversary has read -/
noncomputable section
namespace Block.Requests
open Common Common.Threshold Common.Channels Moulin Classical Function Prog.Calls
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row)
set_option linter.unusedSectionVars false
variable [kit : Kit]
open _root_.Block.Core (Public Secrets)
variable {Q : Caps} {α : Type}

abbrev Opened := Set (ℕ × Slot × Bytes)
/-- The attempts whose sums the move reads. -/
def reads : Move (scheme Q) → Opened
  | .ideal _ (.inr (.inr (.sum a))) => {y | a.1.sid = y.1 ∧ a.1.attempt = some y.2}
  | _ => ∅
/-- Each result names all attempts whose sums were read on the way. -/
def Declares (P : α → Opened) : Prog (Move (scheme Q)) Move.Reply α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Declares P (k b)
  | .ask x k => ∀ r, Leaves (reads x ⊆ P ·) (k r) ∧ Declares P (k r)
def Signed (T : Opened) (p : Public) : Prop := ∀ msg ∈ p.signed, ∃ sid k, (sid, k, msg) ∈ T ∧ p.tries sid k ≠ .fresh
def outside (T : Opened) : Core.Call → Bool | .commit sid a msg => decide ((sid, a, msg) ∉ T) | _ => false
variable {T : Opened} {p : Public}
theorem Signed.setTry (h : Signed T p) {sid a x} (n : x ≠ .fresh) : Signed T (p.setTry sid a x) := fun msg m => by
  obtain ⟨s, k, t, f⟩ := h msg m
  refine ⟨s, k, t, ?_⟩
  by_cases e : s = sid
  · subst e
    by_cases e : k = a
    · subst e; simpa [Public.setTry] using n
    · simpa [Public.setTry, e] using f
  · simpa [Public.setTry, e] using f
theorem leaves_then {Z β : Type} {R : Z → Type} {P : β → Prop} {q : Prog Z R α} {k : α → Prog Z R β} (h : ∀ a, Leaves P (k a)) :
    Leaves P (q >>= k) := (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) q).bind fun a _ => h a
attribute [local irreducible] Core.pickOn in
theorem core_step (h : Signed T p) (u) (y : Core.Call) (o : outside T y = false) : Leaves (Signed T ·.2.1) (Core.answer Q y (p, u)) := by
  cases y <;> simp only [Core.answer]
  case oracle => exact fun _ => h
  case keying => split; exacts [fun _ => h, h]
  case seed => split; exacts [by split_ifs; exacts [fun _ _ => h, h], h]
  case opened => split; exacts [fun _ _ => by show Signed T (Public.finish ..); unfold Public.finish; split_ifs <;> exact h, h]
  case coin => split_ifs; exacts [fun _ => h, h]
  case batch => split_ifs; exacts [fun _ _ => h, h]
  case loaded => show Signed T _; split <;> exact h
  case commit sid a msg =>
    show Signed T _; split
    · split_ifs
      · intro m hm
        rcases List.mem_cons.1 hm with rfl | hm
        exacts [⟨sid, a, by simpa [outside] using o, by simp [Public.setTry]⟩, h.setTry (x := .opened msg) nofun m hm]
      · exact h
    · exact h
  case test =>
    split
    · refine leaves_then fun r => ?_
      split <;> exact h.setTry nofun
    · exact h
  case mask => show Signed T _; split; exacts [h.setTry nofun, h]
  case respond => show Signed T _; split; exacts [h.setTry nofun, h]
theorem core_run {q : Cored α} (c : q.Calls (outside T) 0) {σ} (h : Signed T σ.1) : Leaves (Signed T ·.2.1) (q.serve (Core.answer Q) σ) := by
  induction q generalizing σ with
  | ret => exact h
  | draw d k ih => exact fun b => ih b (c b) h
  | ask y k ih =>
    have o : outside T y = false := by cases e : outside T y; exacts [rfl, absurd c.1 (by simp [e])]
    exact (core_step h σ.2 y o).bind fun r hr => ih r.1 (by simpa [o] using c.2 r.1) hr
theorem quiet (y : Core.Call) (o : outside T y = false) : (call y : Cored _).Calls (outside T) 0 := call_zero o 0
section
variable (bad : ℕ → Prop) (b : Prep) (B : Board rounds)
theorem online_inside {sid t s msg} (h : (sid, s, msg) ∈ T) (L : List In) (n) : (Memo.online bad b B sid t s msg L n).Calls (outside T) 0 := by
  have once {β : Type} (o : Option Val) (f : Val → β) {q : Cored β} (h : q.Calls (outside T) 0) :
      (o.elim q fun x => Pure.pure (f x)).Calls (outside T) 0 := by cases o; exacts [h, trivial]
  induction L generalizing n with
  | nil => rw [Memo.online]; trivial
  | cons x L ih =>
    by_cases e : L = []
    · subst e; rw [Memo.online]; exact once _ _ (quiet _ (by simp [outside, h])).map
    rw [Memo.online]
    swap; · exact e
    refine bind_le (ih n) (fun r => ?_) (b := 0) le_rfl
    dsimp only
    split
    iterate 3 exact once _ _ (quiet _ rfl).map
    trivial
theorem checks_inside (x n) : (Memo.checks bad b B x n).Calls (outside T) 0 := by
  unfold Memo.checks
  split
  · refine Prog.Calls.ite (Prog.Calls.map ?_) trivial
    unfold Memo.checkAt
    cases n.check (x.1.sid, x.1.view.length) with
    | some _ => trivial
    | none =>
      simp only [Option.elim]
      split
      · exact bind (quiet _ rfl) fun _ => pure _ 0
      · exact bind (quiet _ rfl) fun _ => bind (quiet _ rfl) fun _ => pure _ 0
      · exact bind (quiet _ rfl).map fun _ => pure _ 0
      · trivial
  · trivial
theorem ideal_inside (caller x s) (h : ∀ a, x = .inl (.inr (.inr (.sum a))) → ∀ y, a.1.attempt = some y → (a.1.sid, y) ∈ T) :
    ((shadow Q).ideal bad caller x s).Calls (outside T) 0 := by
  obtain ⟨⟨b, n⟩, B⟩ := s
  rcases x with ((_ | ⟨sid, t, new⟩ | sid | sid) | y | y) | y
  · cases caller <;> trivial
  · cases caller with
    | none => trivial
    | some i =>
      refine Prog.Calls.map ?_
      simp only [Prep.answer]
      cases b.may bad i sid t new; · trivial
      cases b.drawn sid; swap; · trivial
      refine bind_le (sample_bind fun _ => ?_) (fun _ => pure _ 0) (a := 0) le_rfl
      dsimp only; split
      · exact bind (quiet _ rfl) fun _ => bind (quiet _ rfl) fun _ => pure _ 0
      · exact bind (quiet _ rfl).map fun _ => pure _ 0
  · cases caller <;> trivial
  · have e : (Memo.toss sid).Calls (outside T) 0 := (quiet (.coin sid) rfl).map
    refine Prog.Calls.map ?_
    cases caller <;> simp only [Prep.answer] <;> exact Prog.Calls.ite e.map trivial
  · cases y
    case passes => exact Prog.Calls.ite trivial (bind (checks_inside ..) fun _ => pure _ 0)
    all_goals trivial
  · cases y
    case sum a =>
      refine Prog.Calls.map ?_
      unfold Memo.sum
      split
      · refine Prog.Calls.ite (Prog.Calls.map ?_) trivial
        unfold Memo.message
        split
        · rename_i e; exact Prog.Calls.ite (online_inside _ _ _ (h a rfl _ e) _ _) trivial
        all_goals trivial
      · trivial
    case check => exact (checks_inside ..).map
    all_goals trivial
  · trivial
end
theorem host_inside (x : Move (scheme Q)) (h : reads x ⊆ T) (g) : (coreHost Q x g).Calls (outside T) 0 := by
  cases x <;> simp only [coreHost, toShadow, serve_call, Model.answer]
  · exact (quiet _ rfl).map
  · rename_i i n x
    let look : Oracle ⊕ (scheme Q).Ask → Bool := fun | .inr (.inr (.inr _)) => true | _ => false
    let look' : Core.Call ⊕ (shadow Q).Ask → Bool := fun | .inl (.oracle _) | .inr (.inl (.inl _)) | .inr (.inl (.inr (.inl _))) | .inr (.inr _) => false | _ => true
    have h₁ : ((scheme Q).step i n x () (g.state i)).Calls look (0 * 0) :=
      Prog.Calls.via (fun y => by rcases y with (y | y) | y <;> exact ⟨le_rfl, fun _ => trivial⟩) (Prog.Calls.none _ 0)
    have h₂ : ((shadow Q).step i n x () (g.state i)).Calls look' 0 := by
      refine bind_le (Prog.Calls.via (k := 1) (fun y => by rcases y with y | y | y | y <;> exact ⟨le_rfl, fun _ => trivial⟩) h₁)
        (fun r => ?_) (b := 0) le_rfl
      dsimp only; split
      exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    refine Prog.Calls.ite (sample_bind fun _ => bind_le (Prog.Calls.serve (k := 4) (fun y s => ?_) h₂ _) (fun _ => pure _ 0) le_rfl) trivial
    rcases y with y | (y | y | y) | y
    · refine (Prog.Calls.call y).map.mono ?_
      cases y <;> first | exact Nat.zero_le _ | exact (Bool.toNat_le _).trans (show 1 ≤ 4 by decide)
    · exact ideal_inside _ _ _ _ nofun
    · exact ideal_inside _ _ _ _ nofun
    · exact calls_ideal (a := 0) (b := 1) (fun _ => le_rfl) (fun _ _ => Bool.toNat_le _) _ Q _ _ s
    · exact ideal_inside _ _ _ _ nofun
  · trivial
  · exact Prog.Calls.ite (ideal_inside _ _ _ _ fun a e y hy => h (by cases e; exact ⟨rfl, hy⟩)).map trivial
theorem Signed.mono {T'} (h : Signed T p) (s : T ⊆ T') : Signed T' p := fun m hm => let ⟨a, b, c, d⟩ := h m hm; ⟨a, b, s c, d⟩
theorem leaves_serve {Z Z' σ : Type} {R : Z → Type} {R' : Z' → Type} {P : α → Prop} {q : Prog Z R α} (l : Leaves P q)
    (h : (x : Z) → σ → Prog Z' R' (R x × σ)) (s) : Leaves (P ·.1) (q.serve h s) := by
  induction q generalizing s with
  | ret => exact l
  | draw d k ih => exact fun b => ih b (l b) s
  | ask x k ih => exact (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _).bind fun r _ => ih r.1 (l _) r.2
theorem signed_run {P : α → Opened} {q : Prog (Move (scheme Q)) Move.Reply α} (d : Declares P q) {g σ} (h : Signed T σ.1) :
    Leaves (fun r => Signed (T ∪ P r.1.1) r.2.1) ((q.serve (coreHost Q) g).serve (Core.answer Q) σ) := by
  induction q generalizing T g σ with
  | ret => exact h.mono Set.subset_union_left
  | draw e k ih => exact fun b => ih b (d b) h
  | ask x k ih =>
    show Leaves _ (Prog.serve _ (coreHost Q x g >>= _) σ)
    rw [serve_seq]
    refine (core_run (host_inside x Set.subset_union_right g) (h.mono Set.subset_union_left)).bind fun r hr => ?_
    refine ((ih r.1.1 (d _).2 hr).and (leaves_serve (leaves_serve (d _).1 _ _) _ _)).mono fun z ⟨a, b⟩ => a.mono ?_
    exact Set.union_subset (Set.union_subset_union_right _ b) Set.subset_union_right
end Block.Requests
