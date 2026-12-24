import KeyMoves.Bytes.Proof.Access
import KeyMoves.Bytes.Proof.PlanKeeps
import KeyMoves.Bytes.Proof.TrBytes

/-! # A call of the adversary: look-ups first, then the call on bytes and the reads of the translator -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {α β : Type}
namespace Case
variable {X : Case F} {C : Picks (On T)} {i : Bool} {b b₀ : Book F} {s s' : State (On T)} {e : Desk F} {u : Store F} {k : ℕ → T.V} {tr : List (State (On T))}

variable (X C) in
/-- Before the call, with the desk `e` and the view `v`. -/
structure Before (k : ℕ → T.V) (u : Store F) (s s' : State (On T)) (tr : List (State (On T))) (v : View T) (e : Desk F) : Prop where
  base : X.Base C k u s s' tr
  mode : u.mode = {}
  view : v.state = s'.veil
  signed : v.signed = u.signed
  prompt : ∀ σ, u.book.Has σ → Prompt σ → e.book.Has σ
/-- The program leaves the state of the table game as it is. -/
structure Still (X : Case F) (C : Picks (On T)) (i : Bool) (p : Tr F α) : Prop where
  out : ∀ y, (X.reply C i p y).2.2.1.1 = y.2.1.1
theorem Still.pure (a : α) : X.Still C i (pure a) := ⟨fun _ => rfl⟩
theorem Still.bind {p : Tr F α} {f : α → Tr F β} (h : X.Still C i p) (g : ∀ a, X.Still C i (f a)) : X.Still C i (p >>= f) :=
  ⟨fun y => by rw [reply_bind, (g _).out, h.out]⟩
theorem Still.map {p : Tr F α} (f : α → β) (h : X.Still C i p) : X.Still C i (f <$> p) := by rw [← bind_pure_comp]; exact h.bind fun _ => .pure _
theorem Still.read (σ) : X.Still C i (Tr.read σ) := ⟨fun y => by rw [Tr.read, reply_call, inner_read]; split <;> rfl⟩
theorem Still.note (l l' g) : X.Still C i (Tr.note l l' g) := ⟨fun _ => rfl⟩
theorem Still.get (σ) : X.Still C i (Tr.get X.G σ) := (Still.read σ).map _
/-- The acts that only read. -/
def reading : Act (On T) → Bool | .look .. | .openSeal .. | .weights .. => true | _ => false
theorem mid_reading {x} (h : reading x = true) (z : Held T) : val X.t (midT (X.G.picks C) i X.G.D (x.handed z.2) x z.1) =
    (val X.t (KeyMoves.step X.G.D (X.G.picks C) 0 x z.1.1)).map fun r => (r.1, z.1) := by
  cases x <;> cases h
  all_goals cases i <;> simp [midT, KeyMoves.idealStep, KeyMoves.step, Option.map_bind]
theorem reply_reading {x} (h : reading x = true) (y : Desk F × Held T) : X.reply C i (Tr.act x) y =
    (((val X.t (KeyMoves.step X.G.D (X.G.picks C) 0 x y.2.1.1)).map fun r => (r.1, y.2.1.1.logs), y.2.1.1.veil), y) := by
  rw [reply_act x y.1 y.2, mid_reading h]
  cases val X.t _ <;> cases x <;> first | rfl | cases h
theorem Still.act {x} (h : reading x = true) : X.Still C i (Tr.act x) := ⟨fun y => by rw [reply_reading h]⟩
theorem Says.reading {x vals} (h : reading x = true) (e' : ∀ s₁, Over s s₁ → val X.t (KeyMoves.step X.G.D (X.G.picks C) 0 x s₁) = some (vals, s₁)) :
    X.Says C i b s e (Tr.act x) fun r _ => r.1.elim [] (·.1) = vals := fun y tr a o _ _ => by
  rw [reply_reading h, e' _ o]; exact ⟨tr, a, List.suffix_rfl, ⟨le_rfl, .refl _, rfl, rfl⟩, rfl⟩
/-- The view at the end is that of the state at the end. -/
def Views (X : Case F) (C : Picks (On T)) (i : Bool) (v : View T) (p : Tr F (α × View T)) : Prop := ∀ y, v.state = y.2.1.1.veil →
  (X.reply C i p y).1.2.state = (X.reply C i p y).2.2.1.1.veil ∧ (X.reply C i p y).1.2.signed = v.signed
theorem Views.still {v} {p : Tr F β} (h : X.Still C i p) (f : β → α) : X.Views C i v ((fun a => (f a, v)) <$> p) := fun y e => by
  rw [← bind_pure_comp, reply_bind]; exact ⟨e.trans (congrArg _ (h.out y).symm), rfl⟩
theorem Views.after {v} {p : Tr F β} {q : β → Tr F (α × View T)} (h : X.Still C i p) (g : ∀ a, X.Views C i v (q a)) : X.Views C i v (p >>= q) := fun y e => by
  rw [reply_bind]; exact g _ _ (e.trans (congrArg _ (h.out y).symm))

theorem Gives.sim' {S c a} {Q : Book F → Prop} (h : X.Gives S u c a Q) : X.Sim S u c (some a) fun w (x y : α) => x = y ∧ Q w.book := fun w g => by
  obtain ⟨w', gr, m⟩ := h w g
  refine ⟨w', gr, ?_⟩
  revert m; rcases (X.run c u).1 with _ | x <;> exact id
theorem told_call {m : @Move T} {c : Code F α} {ans : Option α → @Answer T} (hw : ∀ z, toldB X.G C i m z = lift ((fun r => (ans r, z)) <$> c.run)) (z u)
    (_ : u.mode = {}) : solve X.ω (onBytes X.G (toldB X.G C i) m (z, u)) = (ans (X.run c u).1, z, (X.run c u).2) := by
  simp only [onBytes, hw, lift, serve_via, serve_call, namer, serve_map, solve_map]; rfl
theorem moveOk_call {m : @Move T} {c : Code F α} {ans : Option α → @Answer T} {p : Tr F β} {q : View T → β → Tr F (@Answer T × View T)}
    (hw : ∀ z u, u.mode = {} → solve X.ω (onBytes X.G (toldB X.G C i) m (z, u)) = (ans (X.run c u).1, z, (X.run c u).2))
    (hm : ∀ v, Tr.move X.G m v = p >>= q v) (hp : X.Still C i p)
    (hq : ∀ v a, X.Views C i v (q v a)) (h : ∀ k u s s' tr v e, X.Before C k u s s' tr v e → ∃ Q : β → Desk F → Prop, X.Says C i u.book s' e p Q ∧
      ∀ a e₁, e.book ≤ e₁.book → X.Pub u.book e₁ s' → Q a e₁ → ∃ (S : Term T → Prop) (o : Option α) (R : Book F → Prop),
        (∀ σ, S σ → X.Sound s' tr σ ∧ ∀ k, σ ≠ .cap k) ∧ X.Sim S u c o (fun w x y => x = y ∧ R w.book) ∧ ∀ w, X.Next S u w → (o.isSome → R w.book) →
          X.Says C i w.book s' e₁ (q v a) fun r e' => r.1 = ans o ∧ ∀ σ, S σ → w.book.Has σ → Prompt σ → e'.book.Has σ) : X.MoveOk C i m := by
  rintro ⟨z, u⟩ ⟨v, y⟩ inv r r' notes good
  have er : r = (ans (X.run c u).1, z, (X.run c u).2) := hw z u inv.mode
  have er' : r' = let t := X.reply C i (p >>= q v) y; (t.1.1, t.1.2, t.2) := by simp only [r', onTable, hm, solve_map]; rfl
  rw [er] at good; rw [er'] at notes; rw [er, er']
  obtain ⟨tr, base⟩ := inv.base
  have b₀ := base _ fun _ _ => rfl
  obtain ⟨Q, first, rest⟩ := h _ u _ _ tr v y.1 ⟨b₀, inv.mode, inv.view, inv.signed, inv.prompt⟩
  have views := Views.after hp (hq v) y inv.view
  simp only [reply_bind] at notes views ⊢
  obtain ⟨tr₁, a₁, s₁, l₁, q₁⟩ := first y tr ⟨inv.pub, fun k e => (base k e).trace⟩ (.refl _) le_rfl (reply_notes _ _ notes)
  have same := hp.out y
  obtain ⟨S, o, R, fits, sim, last⟩ := rest _ _ l₁.le (same ▸ a₁.pub) q₁
  obtain ⟨w, gr, m⟩ := sim b₀.wf good
  have ends : (X.run c u).1 = o ∧ (X.run c u).2.signed = u.signed ∧ (o.isSome → R (X.run c u).2.book) := by
    revert m; rcases (X.run c u).1 with _ | a <;> rcases o with _ | a' <;> intro m
    exacts [⟨rfl, m, nofun⟩, m.elim, m.elim, ⟨congrArg _ m.2.1, m.1, fun _ => m.2.2⟩]
  have f : X.Fine (X.run c u).2.book := ⟨good, w.fit⟩
  obtain ⟨tr₂, a₂, s₂, l₂, q₂⟩ := last _ ⟨gr, w, f, ends.2.1⟩ ends.2.2 _ tr₁ ⟨a₁.pub.up gr.le, a₁.trace⟩ l₁.shows le_rfl notes
  have more := l₁.shows.trans l₂.shows
  refine ⟨by rw [ends.1, q₂.1], ⟨tr₂, fun k e => ?_⟩, gr.mode.trans inv.mode, ?_, (l₂.keys.trans l₁.keys).trans inv.keys, a₂.pub, fun σ m pr => ?_, notes,
    views.1, views.2.trans (inv.signed.trans ends.2.1.symm)⟩
  · have g := (base k (by rw [more.1, l₂.keys, l₁.keys] at e; exact e)).grow gr w f ends.2.1 fits (.inl (by rw [inv.mode]))
    have t := a₂.trace k e
    have later := t.before ((s₁.trans s₂).subset List.mem_cons_self)
    exact ⟨g.wf, g.good, g.zero, more.1 ▸ g.rel.logs _, by rw [more.1]; exact g.sealed, by rw [more.1]; exact g.sigs,
      fun σ m => (g.sound σ m).later t (s₁.trans s₂), g.linked.later g.sound later (S := fun _ => False) .refl fun _ => id, t⟩
  · rw [l₂.named, l₁.named]; exact inv.named.up f gr.le
  · exact (gr.new σ m).elim (fun m => ((inv.prompt σ m pr).up l₁.le).up l₂.le) fun c => q₂.2 σ c m pr
theorem moveOk_none {m : @Move T} (hw : ∀ z u, u.mode = {} → solve X.ω (onBytes X.G (toldB X.G C i) m (z, u)) = (none, z, u))
    (hm : ∀ v, Tr.move X.G m v = pure (none, v)) : X.MoveOk C i m :=
  moveOk_call (c := (failure : Code F Unit)) (ans := fun _ => none) (p := pure ()) (q := fun v _ => pure (none, v)) hw hm (.pure _) (fun _ _ _ e => ⟨e, rfl⟩)
    fun _ _ _ _ _ _ _ _ => ⟨fun _ _ => True, .pure fun _ _ => trivial, fun _ _ _ _ _ => ⟨fun _ => False, none, fun _ => True, nofun, Ends.failure,
      fun _ _ _ => .pure fun _ _ => ⟨rfl, nofun⟩⟩⟩
end Case

end KeyMoves.Bytes
