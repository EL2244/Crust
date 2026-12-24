import RobustTables.Proof.Blame.OrdersBase

/-! # Blame with accounts as messages: items are made and named alike -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Ordering
variable {C' : Finset p.Party} {Q : ℕ} {ε : ℝ} {key : Key} {g : Fns Y C} {u u' u'' : Sim Y C} {v : Ideal X} {α β γ δ : Type} {D : ℤ}
  {Z : Y.Cheats C} {b : Keys Y} {N : Y.Net Z.σ} {N' : X.Net (cheats C' Z (extras g) b).σ}

theorem coupled_pure {R : α → β → Prop} {μ : PMF α} {y : β} (h : ∀ a ∈ μ.support, R a y) : Coupled R 1 0 μ (.pure y) := fun F F' _ hF => by
  rw [one_mul, add_zero, mean_pure]
  exact mean_le μ fun a ha => hF a y (h a ha)
theorem note_made {F : X.Front} {y m n} {M M' : Set Item} (h : ∀ z ∈ y, z ∈ M) (h' : ∀ z ∈ y, z ∈ M') : F.note M (.name y m n) = F.note M' (.name y m n) := by
  simp only [Front.note, eq_true h, eq_true h']
theorem note_names {F : X.Front} {y m n} {M : Set Item} (h : ∀ z ∈ y, z ∈ M) :
    (F.note M (.name y m n)).names y ≠ none ∧ ∀ z, (F.note M (.name y m n)).names z ≠ none → F.names z ≠ none ∨ z = y := by
  simp only [Front.note]
  split
  · refine ⟨by simp, fun z e => or_iff_not_imp_right.2 fun c => ?_⟩
    dsimp only at e
    rwa [update_of_ne c] at e
  · next c => exact ⟨fun e => c ⟨e, h⟩, fun z e => .inl e⟩
/-- The move that names points. -/
theorem name_move (k : Kit Y C C' ε) {y m n} (i : Upheld C' key g u) (near : Near D u v) (first : y = none → u.oath.fixed ≠ none) :
    Pair C' Q key g (Ledger.does (.move (.name y m n))) (Firm.play (.name y (trim m) n)) u v fun _ u' _ v' => Upheld C' key g u' ∧ Near D u' v' ∧ Grows u u' ∧
      heldOf u' = heldOf u ∧ u'.front = u.front.note u.state.2.1.desk.book.made (.name y (trim m) n) := by
  have e : lawWith (onMove C' Q key g) (Firm.play (.name y (trim m) n)) v =
      .pure ((), v.1 + (0, 0, 1), v.2.1.note v.2.2.1.desk.book.made (.name y (trim m) n), v.2.2) :=
    (lawWith_call (onMove C' Q key g) (.inr (.name y (trim m) n)) v).trans (PMF.pure_map ..)
  unfold Pair
  rw [e]
  refine coupled_pure fun ⟨r, u'⟩ hr => ?_
  have s := acts_does (mem_path.1 hr)
  obtain ⟨l, h⟩ := k.keeps p X Y C C' Q ε key g k.fine k.ok (.inr (.move (.name y m n))) u r u' trivial i (by cases y; exacts [first rfl, trivial]) s
  obtain ⟨-, a, a'⟩ := k.moves p X Y C C' Q ε key g k.fine k.ok u u' i
  obtain ⟨-, e₁, e₂⟩ := a' y m n r s
  have c : u'.count = u.count + (0, 0, 1) := (k.recorded p X Y C C' Q ε key g k.fine k.ok (.inr (.move (.name y m n))) u r u' s).1
  have most := k.ok.room.2.2.1
  refine h.imp_right fun i' => ⟨i', ⟨?_, ?_, ?_, ?_⟩, l, (a _ r s).1, e₂⟩
  · have f : u.state.1 = v.2.1 := congrArg (·.1) near.state
    have f' : u.state.2.1.desk.book.made = v.2.2.1.desk.book.made := congrArg (·.2.1.desk.book.made) near.state
    rw [e₁, f, f']
    exact Prod.ext rfl (congrArg (·.2) near.state)
  · rw [c]; exact near.hash
  · rw [c]; exact near.tries.trans (by simp)
  · have := near.others
    rw [c]; simp only [Prod.snd_add]; push_cast; nlinarith
/-- The cheaters name the points of `C⁺`. -/
theorem Mid.naming (k : Kit Y C C' ε) {y : Option Item} (made : ∀ z ∈ y, z ∈ u.state.2.1.desk.book.made) (first : y = none → u.oath.fixed ≠ none)
    (m : Mid key D N u N' v) : Pair C' Q key g (Ledger.naming Z y N) (Firm.naming (cheats C' Z (extras g) b) y N') u v fun a u' a' v' =>
      a.1 = a'.1 ∧ Mid key D a.2 u' a'.2 v' ∧ Grows u u' ∧ u'.front.names y ≠ none := by
  refine (m.clerk k (w := .name y) rfl (k.tells p X Y C Z (.word (.name y)) N u.state _)).bind k ?_
  rintro ⟨a, M⟩ u₁ ⟨a', M'⟩ v₁ ⟨⟨o, T, rfl⟩, rfl, e₂, e₃, i, n, l, f⟩
  have made₁ : ∀ z ∈ y, z ∈ u₁.state.2.1.desk.book.made := fun z hz => l.later.made (made z hz)
  refine (name_move k i n fun e => ?_).bind k ?_
  · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (first e)
    simp [l.fixed w hw]
  rintro _ u₂ _ v₂ ⟨i₂, n₂, l₂, h₂, f₂⟩
  have names := note_names (F := u₁.front) (m := trim a.1) (n := a.2) made₁
  rw [← f₂] at names
  refine .pure ⟨rfl, ⟨i₂, n₂, h₂ ▸ e₂, congrArg (· ∪ _) (e₃.trans m.fixed), ?_, fun z hz => ?_, m.off⟩, grows_trans l l₂, names.1⟩
  · rw [f₂, f, ← m.front]
    exact note_made (fun _ _ => trivial) made₁
  · exact (names.2 _ hz).imp (fun e => m.named z (f ▸ e)) Eq.symm
/-- A call of `Signers`. -/
theorem Mid.signers (k : Kit Y C C' ε) (x : Call p) (m : Mid key D N u N' v) :
    Pair C' Q key g (Ledger.signers x) (Firm.signers x) u v fun a u' a' v' => a = a'.1 ∧ Mid key D N u' N' v' ∧ Grows u u' ∧
      Plays C C' Q key (low g) (Firm.signers x) u.state a' u'.state := by
  rw [Ledger.signers, Firm.signers, passed_play]
  refine Pair.left ((m.move k (x := .late (.call x fun _ => {})) ⟨id, fun _ _ _ e => by cases e⟩).mono ?_)
  rintro _ u' a' v' ⟨rfl, m', l, s, -⟩
  exact ⟨rfl, m', l, (path_call (x := Sum.inr _) (R := Two (fun _ => Out) Firm.Move.Reply)).2 s⟩
/-- A call whose reply the cheaters hear. -/
theorem Mid.aloud (k : Kit Y C C' ε) {x : Call p} (hx : x ≠ .key) (m : Mid key D N u N' v) :
    Pair C' Q key g (Ledger.aloud Z x N) (Firm.aloud (cheats C' Z (extras g) b) x N') u v fun a u' a' v' => Mid key D a.2 u' a'.2 v' ∧ Grows u u' ∧
      ∃ r s, Plays C C' Q key (low g) (Firm.signers x) u.state r s ∧ Later s u'.state := by
  refine (m.signers k x).bind k ?_
  rintro _ u₁ r v₁ ⟨rfl, m₁, l₁, s⟩
  refine (m₁.tell k (w := .hear x r.1) (by cases x <;> first | rfl | exact (hx rfl).elim)).bind k fun a u₂ a' v₂ ⟨_, m₂, l₂⟩ => ?_
  exact .pure ⟨m₂, grows_trans l₁ l₂, r, _, s, l₂.later⟩
theorem keyed_later (h : u.state.2.1.desk.book.key ≠ none) (l : Grows u u') : u'.state.2.1.desk.book.key ≠ none := by
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 h
  simp [l.later.key w hw]
theorem Mid.making (k : Kit Y C C' ε) (y : Item) (keyed : u.state.2.1.desk.book.key ≠ none) (m : Mid key D N u N' v) :
    Pair C' Q key g (Ledger.making Z y N) (Firm.making (cheats C' Z (extras g) b) y N') u v fun a u' a' v' => Mid key D a u' a' v' ∧ Grows u u' ∧
      y ∈ u'.state.2.1.desk.book.made := by
  cases y with
  | attempt a =>
    refine (m.tell k (w := .cover a) rfl).bind k ?_
    rintro ⟨c, M⟩ u₁ ⟨_, M'⟩ v₁ ⟨rfl, m₁, l₁⟩
    exact .map ((m₁.aloud k (x := .nonce a c) nofun).mono fun _ _ _ _ ⟨m₂, l₂, _, _, s, l⟩ =>
      ⟨m₂, grows_trans l₁ l₂, l.made (Sound.Keep.made_by (.inl ⟨_, _, rfl, rfl⟩) (keyed_later keyed l₁) s)⟩)
  | kit a =>
    refine (m.tell k (w := .pool a) rfl).bind k ?_
    rintro ⟨c, M⟩ u₁ ⟨_, M'⟩ v₁ ⟨rfl, m₁, l₁⟩
    exact .map ((m₁.aloud k (x := .kit a c) nofun).mono fun _ _ _ _ ⟨m₂, l₂, _, _, s, l⟩ =>
      ⟨m₂, grows_trans l₁ l₂, l.made (Sound.Keep.made_by (.inr (.inl ⟨_, _, rfl, rfl⟩)) (keyed_later keyed l₁) s)⟩)
  | coin a =>
    exact .map ((m.aloud k (x := .coin a) nofun).mono fun _ _ _ _ ⟨m₂, l₂, _, _, s, l⟩ =>
      ⟨m₂, l₂, l.made (Sound.Keep.made_by (.inr (.inr ⟨_, rfl, rfl⟩)) keyed s)⟩)
/-- The items of a batch. -/
theorem Mid.make (k : Kit Y C C' ε) (n : Name) (keyed : u.state.2.1.desk.book.key ≠ none) (m : Mid key D N u N' v) :
    Pair C' Q key g (Ledger.network Z (.inr (.make n)) N) (Firm.network C (cheats C' Z (extras g) b) (.inr (.make n)) N') u v fun a u' a' v' =>
      a.1 = a'.1 ∧ Mid key D a.2 u' a'.2 v' ∧ Grows u u' := by
  refine Pair.foldlM k (I := fun (a : (Name → X.R.Slot) × Y.Net Z.σ) u' (a' : (Name → X.R.Slot) × X.Net (cheats C' Z (extras g) b).σ) v' =>
    a.1 = a'.1 ∧ Mid key D a.2 u' a'.2 v' ∧ Grows u u') ?_ ⟨rfl, m, .refl _⟩
  rintro y ⟨s, M⟩ u₁ ⟨_, M'⟩ v₁ ⟨rfl, m₁, l₁⟩
  refine (m₁.making k y (keyed_later keyed l₁)).bind k fun M₂ u₂ M₂' v₂ ⟨m₂, l₂, made⟩ => ?_
  refine (m₂.naming k (y := some y) (fun z hz => by cases hz; exact made) nofun).bind k ?_
  rintro ⟨t, M₃⟩ u₃ ⟨_, M₃'⟩ v₃ ⟨rfl, m₃, l₃, -⟩
  exact .pure ⟨rfl, m₃, grows_trans l₁ (grows_trans l₂ l₃)⟩

end Ordering
end RobustTables.Blame
