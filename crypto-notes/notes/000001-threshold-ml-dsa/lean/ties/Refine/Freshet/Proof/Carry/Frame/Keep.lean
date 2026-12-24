import Refine.Freshet.Proof.Carry.Frame.Ask
/-! # What a call leaves as it was -/
noncomputable section
namespace Refine.Freshet.Whole.Frame
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
variable [Lock] {Y : Setting}

variable {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {κ : Fin Y.U} {l : Party Y} {c : Ask} {g : Group} {grp : prepare.shape.Group}
  {s s' : State Y} {t t' : Kept Y} {m m' m'' : Dealing.State Y.G} {R R' : Fresh Y} {p p' : Proc} {r : Told}

/-- An update at (κ, l) leaves the other places. -/
theorem update_away {α : Type} (f : Fin Y.U → Party Y → α) (v : α) {κ' j} (h : (κ', j) ≠ (κ, l)) :
    update f κ (update (f κ) l v) κ' j = f κ' j := by
  by_cases e : κ' = κ
  · subst e; rw [update_self, update_of_ne fun e => h (by rw [e])]
  · rw [update_of_ne e]
theorem update_at {α : Type} (f : Fin Y.U → Party Y → α) (v : α) : update f κ (update (f κ) l v) κ l = v := by rw [update_self, update_self]
theorem hall_put {α : Type} (H : Hall Y α) (q : α) : (H.put κ l q).proc κ l = q := update_at ..
theorem closed_sound (h : (closed g T a s κ l c R p p' r).2.sound) : s.sound ∧ Genuine g (s.notes κ) l p.read c ∧
    Apart (update (s.notes κ) l (noted g T a s κ l c R p.read p'.read r)) ∧ Alone s κ l c := by
  unfold closed at h; dsimp only at h
  split at h <;> first | exact h | exact h.1
theorem closed_same : let s' := (closed g T a s κ l c R p p' r).2
    s'.group = s.group ∧ s'.hall = s.hall.leave Proc.read .gone κ l p' c ∧ s'.broke = s.broke ∧
    s'.notes = update s.notes κ (update (s.notes κ) l (noted g T a s κ l c R p.read p'.read r)) ∧ s.finals ⊆ s'.finals ∧
    ∀ κ' j, (κ', j) ≠ (κ, l) → s'.streams κ' j = s.streams κ' j ∧ s'.pads κ' j = s.pads κ' j := by
  unfold closed; dsimp only
  split <;> refine ⟨rfl, rfl, rfl, rfl, ?_, fun κ' j h => ?_⟩ <;>
    first | exact fun _ h => h | exact fun _ h => List.mem_cons_of_mem _ h | exact ⟨rfl, rfl⟩ | exact ⟨update_away _ _ h, rfl⟩ |
      exact ⟨rfl, update_away _ _ h⟩
variable (κ l) in
/-- Party l has no new vote in session κ. -/
def NoNew (s s' : State Y) : Prop := (∀ b M, (κ, l, b, M) ∈ s'.votes → (κ, l, b, M) ∈ s.votes) ∧ ∀ b p, (κ, l, b, p) ∈ s'.plains → (κ, l, b, p) ∈ s.plains
theorem closed_votes : let s' := (closed g T a s κ l c R p p' r).2
    s.votes ⊆ s'.votes ∧ ∀ κ' j, (κ', j) ≠ (κ, l) → NoNew κ' j s s' := by
  unfold closed; dsimp only
  split <;> refine ⟨?_, fun κ' j h => ⟨fun b M e => ?_, fun b u e => ?_⟩⟩ <;>
    first | exact fun _ h => h | exact fun _ h => List.mem_cons_of_mem _ h | exact e |
      exact (List.mem_cons.1 e).resolve_left fun q => h (by cases q; rfl) |
      exact (List.mem_append.1 e).resolve_left fun q => by obtain ⟨_, -, q⟩ := List.mem_map.1 q; cases q; exact h rfl
/-- A call that is no vote, or that gives no reply, notes no vote. -/
theorem closed_calm (h : Calm c ∨ ∀ y, r ≠ some (.ok y)) : let s' := (closed g T a s κ l c R p p' r).2
    s'.votes = s.votes ∧ s'.plains = s.plains ∧ s'.fooled = s.fooled := by
  unfold closed; dsimp only
  split <;> first | exact ⟨rfl, rfl, rfl⟩ | exact (h.elim False.elim (· _ rfl)).elim
theorem noNew_of (h : s'.votes = s.votes ∧ s'.plains = s.plains ∧ s'.fooled = s.fooled) : NoNew κ l s s' := by
  rw [NoNew, h.1, h.2.1]; exact ⟨fun _ _ => id, fun _ _ => id⟩
/-- The mark of a false key is set by a dealing alone. -/
theorem closed_fair (h : ¬ s.misled) (keys : ∀ x req y, p.read = .joined x → c = .deal req → p'.read = .dealt y →
    TrueKeys g (s.notes κ) l x (bytes req.val)) : ¬ (closed g T a s κ l c R p p' r).2.misled := by
  unfold closed; dsimp only
  split
  · next e e' => exact fun d => d.elim h fun d => d (keys _ _ _ e rfl e')
  all_goals exact h
theorem closed_unmet {x req y} (e : p.read = .joined x) (e' : p'.read = .dealt y) (h : (closed g T a s κ l (.deal req) R p p' r).2.sound) :
    Unmet g s.notes l x (bytes req.val) := by
  unfold closed at h; rw [e, e'] at h; exact h.2.1
theorem relayed_notes (x v) : (relayed g κ l R t x c v).notes κ l = (t.notes κ l).after g l R v.2.2.2.1 x c v.1 (replyOf v.2.1) := by
  simp only [relayed, update_self]
theorem relayed_notes_ne (x v) {j} (h : j ≠ l) : (relayed g κ l R t x c v).notes κ j = t.notes κ j := by
  simp only [relayed, update_self, update_of_ne h]
variable (κ l) in
/-- The further records of the reduction change at most at party l of session κ. -/
structure KeptAt (t t' : Kept Y) : Prop where
  (members : t'.members = t.members) (running : ¬ t'.Stopped) (vouched : t.vouched ⊆ t'.vouched)
  (out : (t.out κ l).isSome → (t'.out κ l).isSome)
  (away : ∀ κ' j, (κ', j) ≠ (κ, l) → t'.out κ' j = t.out κ' j ∧ t'.filled κ' j = t.filled κ' j ∧ t'.pads κ' j = t.pads κ' j ∧
    t'.parts κ' j = t.parts κ' j ∧ t'.keys κ' j = t.keys κ' j ∧ t'.rows κ' j = t.rows κ' j ∧ t'.sent κ' j = t.sent κ' j)
theorem KeptAt.refl (h : ¬ t.Stopped) : KeptAt κ l t t := ⟨rfl, h, fun _ h => h, id, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
variable (κ l) in
/-- The model's state changes at most at party l of session κ and in the columns from l, and what l has decided stays. -/
structure ModelAt (m m' : Dealing.State Y.G) : Prop where
  (away : ∀ κ' j, (κ', j) ≠ (κ, l) → m'.dealt κ' j = m.dealt κ' j ∧ m'.proc κ' j = { m.proc κ' j with inbox := (m'.proc κ' j).inbox } ∧
    ∀ i, (m'.proc κ' i).inbox j = (m.proc κ' i).inbox j)
  (dealt : m.dealt κ l → m'.dealt κ l) (deal : ∀ d, (m.proc κ l).deal = some d → (m'.proc κ l).deal = some d)
  (plan : ∀ π, (m.proc κ l).plan = some π → (m'.proc κ l).plan = some π)
  (v1 : ∀ v u, (m.proc κ l).v1 v = some u → (m'.proc κ l).v1 v = some u) (vouched : m.vouched ⊆ m'.vouched)
theorem ModelAt.refl : ModelAt κ l m m := ⟨fun _ _ _ => ⟨rfl, rfl, fun _ => rfl⟩, id, fun _ => id, fun _ => id, fun _ _ => id, fun _ h => h⟩
theorem ModelAt.trans (h : ModelAt κ l m m') (h' : ModelAt κ l m' m'') : ModelAt κ l m m'' :=
  ⟨fun κ' j e => let ⟨h1, h2, h3⟩ := h.away κ' j e; let ⟨h4, h5, h6⟩ := h'.away κ' j e
    ⟨h4.trans h1, h5.trans (by rw [h2]), fun i => (h6 i).trans (h3 i)⟩, fun e => h'.dealt (h.dealt e), fun d e => h'.deal d (h.deal d e),
    fun d e => h'.plan d (h.plan d e), fun v u e => h'.v1 v u (h.v1 v u e), fun _ e => h'.vouched (h.vouched e)⟩
theorem put_at (q : Dealing.Process Y.G) : (m.put κ l q).proc κ l = q := update_at ..
theorem put_away (q : Dealing.Process Y.G) {κ' j} (h : (κ', j) ≠ (κ, l)) : (m.put κ l q).proc κ' j = m.proc κ' j := update_away _ _ h
/-- A new process of l. -/
theorem ModelAt.put {q : Dealing.Process Y.G} (inbox : q.inbox = (m.proc κ l).inbox) (deal : ∀ d, (m.proc κ l).deal = some d → q.deal = some d)
    (plan : ∀ π, (m.proc κ l).plan = some π → q.plan = some π) (v1 : ∀ v u, (m.proc κ l).v1 v = some u → q.v1 v = some u) :
    ModelAt κ l m (m.put κ l q) := by
  refine ⟨fun κ' j e => ⟨rfl, by rw [put_away _ e], fun i => ?_⟩, id, ?_, ?_, ?_, fun _ h => h⟩
  · by_cases c : (κ', i) = (κ, l)
    · cases c; rw [put_at, inbox]
    · rw [put_away _ c]
  all_goals rwa [put_at]
/-- A column from l reaches party j. -/
theorem ModelAt.box (j : Party Y) (w) : ModelAt κ l m (m.put κ j { m.proc κ j with inbox := update (m.proc κ j).inbox l w }) := by
  have same κ' i : (m.put κ j { m.proc κ j with inbox := update (m.proc κ j).inbox l w }).proc κ' i =
      { m.proc κ' i with inbox := if (κ', i) = (κ, j) then update (m.proc κ j).inbox l w else (m.proc κ' i).inbox } := by
    split
    · next c => cases c; rw [put_at]
    · next c => rw [put_away _ c]
  refine ⟨fun κ' i e => ⟨rfl, by rw [same], fun u => ?_⟩, id, ?_, ?_, ?_, fun _ h => h⟩ <;> rw [same]
  · dsimp only; split
    · next c => cases c; exact update_of_ne (fun c => e (by rw [c])) ..
    · rfl
  exacts [fun _ => id, fun _ => id, fun _ _ => id]
/-- Each outcome of the program meets P. -/
def Ends {α : Type} (T : Y.Table) (p : Dealing.O Y.G α) (P : α → Prop) : Prop := ∀ v ∈ (Common.fixed T p).support, P v
theorem ends_pure {α : Type} {v : α} {P : α → Prop} (h : P v) : Ends T (pure v) P := fun _ e => by
  rwa [(PMF.mem_support_pure_iff ..).1 e]
theorem ends_bind {α β : Type} {p : Dealing.O Y.G β} {f : β → Dealing.O Y.G α} {P : α → Prop} (h : ∀ x, Ends T (f x) P) : Ends T (p >>= f) P :=
  fun v e => by
  rw [Fix.bind, PMF.mem_support_bind_iff] at e
  obtain ⟨x, -, e⟩ := e
  exact h x v e
theorem ends_ite {α : Type} {b : Prop} [Decidable b] {p q : Dealing.O Y.G α} {P : α → Prop} (h : b → Ends T p P) (h' : ¬ b → Ends T q P) :
    Ends T (if b then p else q) P := by split; exacts [h ‹_›, h' ‹_›]
/-- Each step of l in the model. -/
theorem ModelAt.act (x : Dealing.Ask Y.G) : ∀ v ∈ (Common.fixed T (Dealing.act m κ l a x)).support, ModelAt κ l m v.2 := by
  show Ends T (Dealing.act m κ l a x) fun v => ModelAt κ l m v.2
  have same (q : Dealing.Process Y.G) (e : q.inbox = (m.proc κ l).inbox ∧ q.deal = (m.proc κ l).deal ∧ q.plan = (m.proc κ l).plan ∧ q.v1 = (m.proc κ l).v1) :
      ModelAt κ l m (m.put κ l q) := .put e.1 (by rw [e.2.1]; exact fun _ => id) (by rw [e.2.2.1]; exact fun _ => id) (by rw [e.2.2.2]; exact fun _ _ => id)
  cases x <;> rw [Dealing.act] <;> (try dsimp only) <;>
    (repeat' first | (with_reducible refine ends_bind fun _ => ?_) | (with_reducible refine ends_ite (fun _ => ?_) fun _ => ?_) | split |
      (with_reducible apply ends_pure)) <;>
    (try with_reducible exact .refl) <;> try exact same _ ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨fun _ _ e => ⟨update_away _ _ e, rfl, fun _ => rfl⟩, fun _ => by simp only [update_self], fun _ => id, fun _ => id, fun _ _ => id,
      fun _ h => h⟩
  · next h => exact .put rfl (fun _ e => by rw [h.1] at e; cases e) (fun _ => id) fun _ _ => id
  · next h => exact .put rfl (fun _ => id) (fun _ e => by rw [h.1] at e; cases e) fun _ _ => id
  · exact ⟨fun _ _ _ => ⟨rfl, rfl, fun _ => rfl⟩, id, fun _ => id, fun _ => id, fun _ _ => id, fun _ h => List.mem_cons_of_mem _ h⟩
  · exact .box ..
  · refine .put rfl (fun _ => id) (fun _ => id) fun v u e => ?_
    dsimp only
    rw [update_of_ne, e]
    rintro rfl
    rename_i h _
    rw [h.2.2.2] at e; cases e
theorem ModelAt.decided (h : ModelAt κ l m m') (κ' j) : (∀ d, (m.proc κ' j).deal = some d → (m'.proc κ' j).deal = some d) ∧
    (∀ π, (m.proc κ' j).plan = some π → (m'.proc κ' j).plan = some π) ∧ ∀ v u, (m.proc κ' j).v1 v = some u → (m'.proc κ' j).v1 v = some u := by
  by_cases c : (κ', j) = (κ, l)
  · cases c; exact ⟨h.deal, h.plan, h.v1⟩
  · rw [(h.away κ' j c).2.1]; exact ⟨fun _ => id, fun _ => id, fun _ _ => id⟩
theorem quorum_mono {P Q : Party Y → Prop} (h : ∀ j, P j → Q j) (hp : Dealing.Quorum (G := Y.G) P) : Dealing.Quorum (G := Y.G) Q :=
  le_trans hp (Nat.add_le_add_right (Finset.card_le_card fun j => by
    simp only [Finset.mem_filter]; exact fun e => ⟨e.1, e.2.1, h j e.2.2⟩) _)
theorem ModelAt.holdsDeal (h : ModelAt κ l m m') {κ' j d} (hd : m.HoldsDeal κ' j d) : m'.HoldsDeal κ' j d :=
  ⟨(h.decided κ' j).1 d hd.1, quorum_mono (fun i => (h.decided κ' i).1 d) hd.2⟩
theorem ModelAt.holdsPlan (h : ModelAt κ l m m') {κ' j π} (hd : m.HoldsPlan κ' j π) : m'.HoldsPlan κ' j π :=
  ⟨(h.decided κ' j).2.1 π hd.1, quorum_mono (fun i => (h.decided κ' i).2.1 π) hd.2⟩
theorem held_keep {j : Party Y} {N N' : Party Y → Notes Y} {q q' : Dealing.Process Y.G} {z x : Held} (h : HeldRel T a g κ j N q z x) (n : N' j = N j)
    (links : ∀ i e, (N i).links j = some e → (N' i).links j = some e) (got : q'.got = q.got) : HeldRel T a g κ j N' q' z x :=
  { h with
    none := by rw [n, got]; exact h.none
    some := by
      rw [n, got]
      intro i y hy
      obtain ⟨u, w, h1, h2, h3, h4, h5, h6, h7⟩ := h.some i y hy
      refine ⟨u, w, h1, h2, h3, h4, h5, h6, ?_⟩
      split at h7
      · next c => rwa [if_pos c]
      · next c =>
        obtain ⟨e1, e2, e3, e4, e5, e, he, r⟩ := h7
        rw [if_neg c]; exact ⟨e1, e2, e3, e4, e5, e, links _ _ he, r⟩
    out := by rw [n]; exact h.out
    linked := by rw [n]; exact h.linked
    sieved := by rw [n]; exact h.sieved }
/-- The tie of a process stays while its own records stay and what it relies on grows. -/
theorem lifts_keep {j : Party Y} {z x : Local} (h : Lifts T a g κ j t m z x) (notes : t'.notes κ j = t.notes κ j)
    (links : ∀ i e, (t.notes κ i).links j = some e → (t'.notes κ i).links j = some e)
    (kept : t'.filled κ j = t.filled κ j ∧ t'.keys κ j = t.keys κ j ∧ t'.rows κ j = t.rows κ j ∧ t'.sent κ j = t.sent κ j)
    (vouched : t.vouched ⊆ t'.vouched) (out : ∀ i, (t.out κ i).isSome → (t'.out κ i).isSome) (dealt : m'.dealt κ j = m.dealt κ j)
    (proc : m'.proc κ j = { m.proc κ j with inbox := (m'.proc κ j).inbox })
    (deal : ∀ d, m.HoldsDeal κ j d → m'.HoldsDeal κ j d) (plan : ∀ π, m.HoldsPlan κ j π → m'.HoldsPlan κ j π) :
    Lifts T a g κ j t' m' z x := by
  obtain ⟨k1, k2, k3, k4⟩ := kept
  have got : (m'.proc κ j).got = (m.proc κ j).got := by rw [proc]
  have echoed {z x} (h : EchoedRel T a g κ j (t.notes κ) (m.proc κ j) z x) : EchoedRel T a g κ j (t'.notes κ) (m'.proc κ j) z x :=
    { h with
      session := by rw [notes]; exact h.session
      held := held_keep h.held notes links got
      deal := by rw [notes, proc]; exact h.deal }
  have spared {z x} (h : SparedRel T a g κ j t m z x) : SparedRel T a g κ j t' m' z x :=
    { h with
      earlier := echoed h.earlier
      holds := by rw [notes]; exact fun d e => deal d (h.holds d e)
      filled := by rw [k1]; exact h.filled }
  have before {u w} (h : Before (m.proc κ j) u w) : Before (m'.proc κ j) u w := by rw [proc]; exact h
  cases z <;> cases x <;> try exact h
  · simp only [Lifts, notes, dealt, got] at h ⊢; exact ⟨h.1, h.2.1, before h.2.2.1, h.2.2.2⟩
  · simp only [Lifts, notes, dealt, got] at h ⊢; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, before h.2.2.2.2.2⟩
  · simp only [Lifts, notes] at h ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨h1, h2, h3, held_keep h4 notes links got, h5, before h6, h7⟩
  · simp only [Lifts, notes] at h ⊢; exact ⟨h.1, h.2.1, held_keep h.2.2.1 notes links got, before h.2.2.2⟩
  · exact ⟨echoed h.1, before h.2⟩
  · exact ⟨spared h.1, before h.2⟩
  · exact ⟨spared h.1, h.2.1, h.2.2.1, by rw [notes, proc]; exact h.2.2.2.1, before h.2.2.2.2⟩
  · replace h : OpenedRel T g κ j t m _ _ := h
    exact ({ h with
      session := by rw [notes]; exact h.session
      plan := by
        obtain ⟨π, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h.plan
        refine ⟨π, by rwa [notes], plan π h2, deal _ h3, h4, h5, ?_⟩
        rw [proc]
        exact ⟨h6, h7, h8, h9, h10, h11, fun b => ⟨(h12 b).1, (h12 b).2.1, fun u w => ⟨((h12 b).2.2 u w).1, out b ((h12 b).2.2 u w).2⟩⟩, h13⟩
      back := by rw [notes]; exact fun i hi e => let ⟨y, hy, r⟩ := h.back i hi e; ⟨y, links _ _ hy, r⟩
      linked := by rw [notes]; exact h.linked } : OpenedRel T g κ j t' m' _ _)
  · obtain ⟨e, h⟩ := h
    exact ⟨e, { h with
      table := by rw [k2]; exact ⟨h.table.1, h.table.2.1, h.table.2.2.1, h.table.2.2.2.1, vouched h.table.2.2.2.2⟩
      plan := by
        obtain ⟨π, r, h1, h2⟩ := h.plan
        refine ⟨π, r, deal _ h1, ?_⟩
        rw [proc, k2, k3]; exact h2
      first := by rw [proc, k4, notes]; exact h.first
      second := by rw [proc, k4, notes]; exact h.second }⟩
/-- The tie of l after a call that leaves notes, records and model as they were. -/
theorem lifts_relayed {z x y : Local} {v : Served Y} (h : Lifts T a g κ l t m z x) (hv : v.2.2.2.2 = t)
    (notes : (relayed g κ l R t y c v).notes κ l = t.notes κ l) : Lifts T a g κ l (relayed g κ l R t y c v) m z x := by
  subst hv
  refine lifts_keep h notes (fun i e he => ?_) ⟨rfl, rfl, rfl, rfl⟩ (fun _ h => h) (fun _ h => h) rfl rfl (fun _ => id) fun _ => id
  by_cases c : i = l
  · subst c; rwa [notes]
  · rwa [relayed_notes_ne _ _ c]


end Refine.Freshet.Whole.Frame
