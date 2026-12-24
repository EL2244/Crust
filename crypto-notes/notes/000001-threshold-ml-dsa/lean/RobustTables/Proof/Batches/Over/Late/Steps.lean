import RobustTables.Proof.Batches.Over.Late.Frame
import RobustTables.Proof.After.Moves.Dispute
import RobustTables.Proof.After.Moves.Showing

/-! # After the message: the steps that call no step of the book but Reclaim -/
noncomputable section
namespace RobustTables.Batch.Over.Late
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
open MoulinCores (Chal coupled_maps coupled_binds)
open RobustTables.After (Wires Lates secs secsOf padded lockOf bodyOf streamOf tagsOf)
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {ε : ℝ}
  {E : Extra (F.setting C C')} {X : Rules F C C'} {N : ℕ} {g : Fns Y E} {key : Key} {c : Guess F} {υ : F.Dg → Finset p.Party → F.Rounds} {ω : Drawn F}
open RobustTables.After (Gives Hasher rearBy wireBy)

/-! ## Fixed functions as a host -/
def hasher (o : Ora Y) : Hasher Unit := fun z t => .pure (o.H z, t)
abbrev hostOf (o : Ora Y) := rearBy (hasher o) (wires o) (lates o)
theorem fixed_rear {α : Type} (o : Ora Y) (x : Y.firm.Rear α) : fixed (rear o) x = (lawWith (hostOf o) x ()).map (·.1) := by
  rw [fixed_eq_lawWith]
  congr 2
  funext z t
  rcases z with (z | z) | z <;> rfl
theorem fixed_gives {α : Type} {o : Ora Y} {x : Y.firm.Rear α} {v} (h : Gives (hostOf o) x v) : fixed (rear o) x = .pure v := by
  rw [fixed_rear, h, PMF.pure_map]
theorem gives_pos {Q σ α : Type} {A : Q → Type} {H : (x : Q) → σ → PMF (A x × σ)} {P : Prop} {_ : Decidable P} {x x' : Prog Q A α} {v} (q : P)
    (h : Gives H x v) : Gives H (if P then x else x') v := by rwa [if_pos q]
theorem gives_neg {Q σ α : Type} {A : Q → Type} {H : (x : Q) → σ → PMF (A x × σ)} {P : Prop} {_ : Decidable P} {x x' : Prog Q A α} {v} (q : ¬ P)
    (h : Gives H x' v) : Gives H (if P then x else x') v := by rwa [if_neg q]
theorem Shared.lates (sh : Shared g) : lates g.left = lates g.right := funext fun _ => sh.same _ id
theorem Shared.wires (sh : Shared g) : (∀ z, wires g.left (.hash z) = wires g.right (.hash z)) ∧ ∀ l, wires g.left (.pads l) = wires g.right (.pads l) :=
  ⟨fun _ => sh.same _ id, fun _ => sh.same _ id⟩
theorem Shared.H (sh : Shared g) : g.left.H = g.right.H := funext fun _ => sh.same _ id

/-! ## What the relation gives -/
section Rel
variable {s : Home Y} {e : Eng E} {r : Copy Y E} {G : Y.firm.Front} {W : Y.firm.Held} {V : Vault p} (R : Rel X g key c υ ω (s, e) (r, G, W, V))
include R
theorem held_eq (a) : W = other W (mineAt s a) := R.desks.held
theorem lists_kept : Run.Over.Lists s.held.desk.book := fun j n o h => R.desks.lists j n o (.inl h)
theorem went_of {B : Book p} (k : Run.Late.Keeps s.held.desk.book B) {H : Y.firm.Held} (b : H.desk.book = B) (z : H.seen = s.held.seen) :
    Went s.held.desk.book W V (H, { shifts := s.shifts }) (other W H, V) :=
  ⟨by rw [← show V.shifts = s.shifts from R.desks.shifts], rfl, b ▸ k, fun j n o h => b ▸ kept_marks (R.desks.lists j n o (.inr (z ▸ h))) k.marks⟩
theorem keeps_refl : Run.Late.Keeps s.held.desk.book s.held.desk.book := ⟨rfl, rfl, rfl, fun _ _ => .rfl, lists_kept R⟩
theorem went_refl (a) : Went s.held.desk.book W V (mineAt s a, { shifts := s.shifts }) (W, V) := by
  have := went_of R (keeps_refl R) (H := mineAt s a) rfl rfl
  rwa [← held_eq R] at this
theorem held_item {j y} (h : s.held.desk.book.mark j y ≠ none) : Matches C' g.right V j (s.mine j (some y)) (W.desk.at' (some y)) y ∧
    (∀ a, y = .attempt a → Second C' V j (s.mine j (some y)) (W.desk.at' (some y)) a) ∧ KeyMatches C' j (s.mine j none) (W.desk.at' none) key := by
  obtain ⟨a, b, d⟩ := R.desks.marks j y h
  obtain ⟨-, k, -, -, n, e₁, e₂, e₃⟩ := R.fronts.has j y a
  obtain ⟨m, e₄, e₅⟩ := R.fronts.dealer.1 (by_contra fun z => k (R.fronts.dealer.2.1 z).2)
  have u : W.desk.at' (some y) = n := congrArg (·.getD {}) (d.trans e₁)
  have u' : W.desk.at' none = m := congrArg (·.getD {}) (b.trans e₄)
  rw [u, u']
  exact ⟨e₂, fun a q => (e₃ a q).1 (.inr h), e₅ j⟩
/-- A party reads its own points of the items of a list. -/
theorem reads_of {j} {v : View p} {n} (coin : s.held.desk.book.mark j (.coin v.list.coin) ≠ none) (items : ∀ y ∈ v.list.items, s.held.desk.book.mark j y ≠ none)
    (short : v.list.positions.length ≤ 16) (hn : n ≤ v.list.positions.length) {D D' : Desk F.R} (a : D.named = fun y => some (s.mine j y))
    (b : D'.named = W.desk.named) (chals) : Reads C' g.right key V j (D.setting chals) (D'.setting chals) v n := by
  have u (y) : D.at' y = s.mine j y := by rw [Desk.at', a]; rfl
  have u' (y) : D'.at' y = W.desk.at' y := by rw [Desk.at', b]; rfl
  refine ⟨?_, rfl, ?_, hn.trans short, fun i hi => ?_⟩
  · simp only [Desk.setting, u, u']; exact (held_item R coin).2.2
  · simp only [Setting.coin, Desk.setting, u, u']; exact (held_item R coin).1
  · obtain ⟨x, y⟩ := Ends.Real.names_at (v := v) (i := i) (hi.trans_le hn)
    have x := held_item R (items _ (x.resolve_left nofun)); have y := held_item R (items _ (y.resolve_left nofun))
    simp only [HoldsAt, Setting.attempt, Setting.kit, Desk.setting, u, u']
    exact ⟨x.1, x.2.1 _ rfl, y.1⟩
theorem reads_kept {j n o} (k : Kept s.held.desk.book j n o) {D D' : Desk F.R} (a : D.named = fun y => some (s.mine j y))
    (b : D'.named = W.desk.named) (chals) : Reads C' g.right key V j (D.setting chals) (D'.setting chals) o.view o.view.total :=
  reads_of R (k.1 ▸ k.2.1) k.2.2.1 k.2.2.2.1 (k.2.2.2.2.2.1.ge.trans k.2.2.2.2.1) a b chals
omit R in
theorem sent_le {B : Book p} {j n o} (k : Kept B j n o) : o.sent ≤ o.view.total := k.2.2.2.2.2.2.trans_le (Ends.done_le _)
/-- A showing. -/
theorem shown_eq (γ : Wires Y.firm) (j n i k) : let a := After.shown {j} γ (mineAt s (some j)).desk j n i k
    After.shown C'.1 (wires g.right) W.desk j n i k = (a.1, Run.Late.remade W.desk.book.made a.2) ∧ Run.Late.Keeps s.held.desk.book a.2 := by
  have hb : W.desk.book = Run.Late.remade W.desk.book.made s.held.desk.book := congrArg (·.desk.book) (held_eq R none)
  have hl : W.desk.book.lists j n = s.held.desk.book.lists j n := by rw [hb]
  have hm : (mineAt s (some j)).desk.book = s.held.desk.book := rfl
  simp only [After.shown, hl, hm]
  cases ho : s.held.desk.book.lists j n with
  | none => exact ⟨Prod.ext rfl hb, keeps_refl R⟩
  | some o =>
    have kept := lists_kept R j n o ho
    have ac (hi : i < o.sent) := accept_eq (reads_kept R kept (D := (mineAt s (some j)).desk) (D' := W.desk) rfl rfl []) (hi.trans_le (sent_le kept))
      (γ (.kitKeys (position o.view i).kit))
    dsimp only
    by_cases q : i < o.sent ∧ k = ((mineAt s (some j)).desk.at' (some (.kit (position o.view i).kit))).accept {j} (γ (.kitKeys (position o.view i).kit)) j
    · rw [if_pos q, if_pos ⟨q.1, q.2.trans (ac q.1)⟩, hb]
      simp only [After.reclaimed]
      split_ifs
      exacts [⟨rfl, keeps_refl R⟩, ⟨rfl, Run.Late.keeps_leave (lists_kept R) ..⟩]
    · rw [if_neg q, if_neg fun z => q ⟨z.1, z.2.trans (ac z.1).symm⟩]
      exact ⟨Prod.ext rfl hb, keeps_refl R⟩
end Rel

/-- The record with the made items M and the named points m. -/
abbrev lay (M : Set Item) (m : Option Item → Option (Named F.R)) (H : Y.firm.Held) : Y.firm.Held :=
  { H with desk := { H.desk with book := { H.desk.book with made := M }, named := m } }
/-- A step whose outcome is a value on both sides. -/
theorem steps_pure {x : Y.firm.Step} (h : ∀ s e r G M m V, Rel X g key c υ ω (s, e) (r, G, lay M m (mineAt s (actor x)), V) → ∃ y a b,
    Gives (hostOf g.left) (step C (actor x).toFinset N (key.1, 0) x (mineAt s (actor x), { shifts := s.shifts })) (y, a) ∧
    Gives (hostOf g.right) (step C C'.1 N key x (lay M m (mineAt s (actor x)), V)) (y, b) ∧
    Went s.held.desk.book (lay M m (mineAt s (actor x))) V a b) : Steps X N g key c υ ω x := by
  rintro ⟨s, e⟩ ⟨r, G, W, V⟩ R
  obtain ⟨M, m, rfl⟩ : ∃ M m, W = lay M m (mineAt s (actor x)) := ⟨_, _, held_eq R _⟩
  obtain ⟨y, a, b, u, u', w⟩ := h s e r G M m V R
  rw [fixed_gives u, fixed_gives u']
  exact .pure ⟨rfl, w⟩

variable (sh : Shared g)
include sh
theorem steps_hash (z) : Steps X N g key c υ ω (.hash z) := steps_pure fun _ _ _ _ _ _ _ R =>
  ⟨_, _, _, ((After.gives_look _ _ _).lift _).map _, (((After.gives_look _ _ _).lift _).of_eq ((Shared.wires sh).1 z).symm).map _, went_refl R _⟩
theorem steps_ask (z) : Steps X N g key c υ ω (.ask z) := steps_pure fun _ _ _ _ _ _ _ R =>
  ⟨_, _, _, (After.gives_asked _ _ _ z).map _, ((After.gives_asked _ _ _ z).of_eq (congrFun (Shared.lates sh) _).symm).map _, went_refl R _⟩
theorem steps_masks (d) : Steps X N g key c υ ω (.masks d) := steps_pure fun _ _ _ _ _ _ _ R =>
  ⟨_, _, _, (After.gives_masksOf _ _ _ d).map _, ((After.gives_masksOf _ _ _ d).of_eq (congrFun (Shared.lates sh) _).symm).map _, went_refl R _⟩
theorem steps_pads (l y) : Steps X N g key c υ ω (.pads l y) := steps_pure fun s _ _ _ _ _ _ R => by
  have pd : After.pad C (wires g.right) (lates g.right) l = After.pad C (wires g.left) (lates g.left) l := by
    rw [pad_eq _ (Shared.wires sh), Shared.lates sh]
  simp only [step, actor]
  by_cases q : y ∈ (mineAt s none).opened
  · exact ⟨_, _, _, gives_pos q ((After.gives_padsAt C _ _ _ l).map _), gives_pos q (((After.gives_padsAt C _ _ _ l).of_eq pd).map _), went_refl R _⟩
  · exact ⟨_, _, _, gives_neg q (.pure _), gives_neg q (.pure _), went_refl R _⟩
omit sh in
theorem steps_show (j n i k) : Steps X N g key c υ ω (.show j n i k) := steps_pure fun s _ _ _ _ _ _ R => by
  obtain ⟨a, b⟩ := shown_eq R (wires g.left) j n i k
  refine ⟨_, _, _, ((After.gives_show C {j} N _ _ _ _ _ j n i k).lift _).map _, (((After.gives_show C C'.1 N _ _ _ _ _ j n i k).lift _).map _).of_eq ?_,
    went_of R b rfl rfl⟩
  rw [a]; rfl
omit sh in
theorem steps_sign (j n l) : Steps X N g key c υ ω (.sign j n l) := steps_pure fun s _ _ _ _ _ _ R => by
  simp only [step, actor]
  rcases (mineAt s none).answered j n with _ | a
  · exact ⟨_, _, _, .pure _, .pure _, went_refl R _⟩
  · simp only [Option.elim]
    by_cases q : (j, n) ∈ (mineAt s none).holds ∧ l ∈ a.1.view.list.signers.erase j
    · exact ⟨_, _, _, (Gives.pure _).of_eq (if_pos q), (Gives.pure _).of_eq (if_pos q), went_of R (keeps_refl R) rfl rfl⟩
    · exact ⟨_, _, _, (Gives.pure _).of_eq (if_neg q), (Gives.pure _).of_eq (if_neg q), went_refl R _⟩
theorem steps_pair (j l d ψ ψ') : Steps X N g key c υ ω (.pair j l d ψ ψ') := steps_pure fun s _ _ _ _ _ _ R => by
  simp only [step, actor]
  by_cases q : j ≠ l ∧ ψ ≠ ψ' ∧ (j ∈ C ∨ (j, l, d, ψ) ∈ (mineAt s none).signed) ∧ (l ∈ C ∨ (l, j, d, ψ') ∈ (mineAt s none).signed)
  · exact ⟨_, _, _, gives_pos q ((After.gives_masksOf _ _ _ d).map _),
      gives_pos q (((After.gives_masksOf _ _ _ d).of_eq (congrFun (Shared.lates sh) _).symm).map _), went_of R (keeps_refl R) rfl rfl⟩
  · exact ⟨_, _, _, gives_neg q (.pure _), gives_neg q (.pure _), went_refl R _⟩
omit sh in
theorem steps_dismiss (j n) : Steps X N g key c υ ω (.dismiss j n) := steps_pure fun s _ _ _ _ _ _ R =>
  ⟨_, _, _, .pure _, .pure _, went_of R (keeps_refl R) rfl rfl⟩

end RobustTables.Batch.Over.Late
