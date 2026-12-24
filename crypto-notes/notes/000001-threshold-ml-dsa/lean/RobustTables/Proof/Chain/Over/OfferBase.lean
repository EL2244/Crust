import RobustTables.Proof.Chain.Over.Basic
import RobustTables.Proof.Chain.Over.Spare
import RobustTables.Proof.Batches.Over.Cover.Shown

/-! # Moves of the run that change the views alone -/
noncomputable section
namespace RobustTables.Chain.Onto
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Over (nonceX)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Over
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁] {σ β : Type}
open MoulinCores (coupled_binds coupled_seq)
namespace Offer
variable {X : Rules F C C'} {N : ℕ} {code : F.Dg → Bytes} {g : Fns Y E} {sd : Side R C σ} {key : Key} {c : Guess F}
  {υ : F.Dg → Finset p.Party → F.Rounds} {ω : Drawn F} {l : HallL E R σ} {r : HallR E R σ} {ε : ℝ}

variable (X code) in
/-- What the relation asks of the views T on the left and T' on the right. -/
structure Tracks (l : HallL E R σ) (r : HallR E R σ) (T T' : R.Track) : Prop where
  (known : T'.known = T.known) (runs : T'.runs = T.runs)
  offers : ∀ b, T'.offers b = (T.offers b).map fun o => (offerOn l.1.home ((r.2.cut b).getD ∅) o.1, o.2)
  offered : ∀ b, T.offers b ≠ none → l.1.home.fixed.isSome ∧ r.2.cut b ≠ none
  string : ∀ b x, T'.string b = some x → ∃ rid o B d y, Recorded X l.2.1.2 rid o ∧ b = Y.lot rid o.crew ∧ l.2.1.2.records rid = some B ∧
    B.first = some (d, y) ∧ x = code d
  sets : ∀ j b u ph, T.runs j b = some (u, ph) → ph ≠ .over → (u.said = [] ∧ ph = .talking) ∨
    (u.said ≠ [] ∧ r.2.K j b = u.first.2 ∧ u.first.2 ⊆ (Y.firm.attempts b).toFinset)
theorem tracks (t : Ties X code g key c υ ω l r) : Tracks X code l r l.1.track r.2.track := ⟨t.known, t.runs, t.offers, t.offered, t.string, t.sets⟩
theorem retrack (t : Ties X code g key c υ ω l r) {T T' : R.Track} (h : Tracks X code l r T T') {w : Prop} (hw : ¬ w) (u : σ) :
    Ties X code g key c υ ω ({ l.1 with track := T, split := l.1.split ∨ w }, l.2.1, u) (r.1, { r.2 with track := T', side := u }) :=
  ⟨t.base, rfl, h.known, h.runs, h.offers, h.offered, h.string, t.under, t.staged, t.named, t.ends, h.sets, t.said, fun a => a.elim t.whole hw, t.unbroken, t.cuts⟩
/-- The end of a move of the run on the right side. -/
def after (r : HallR E R σ) (a : (β × R.Track × Option (p.Party × Name × R.Sight)) × σ) : β × HallR E R σ :=
  (a.1.1, a.1.2.2.elim (r.1, { r.2 with track := a.1.2.1, side := a.2 }) fun y =>
    ((r.1.1, r.1.2.1.note ∅ (.pass y.1 y.2.1 y.2.2.first.2), r.1.2.2),
      { r.2 with track := a.1.2.1, broken := r.2.broken ∨ BreaksRead r.1.2 r.2.cut y.2.1 y.2.2, side := a.2 }))
theorem inGame_eq (x : R.Turn C) (r : HallR E R σ) (h : leaving r.2.cut (.inr (.inr x)) = r.2.cut) : inGame g sd key x r =
    (lawWith (sided g.right sd) (Course.running C' (unnamed r.1.2.1 r.2.cut) ((trueUnder key r.1.2.2.2).less Y.firm r.2.cut) r.2.track x) r.2.side).map (after r) := by
  simp only [inGame, h]; rfl
/-- A move that the translator does not pass on. -/
theorem refused (a : β) (r : HallR E R σ) : PMF.pure (a, r) = (PMF.pure ((a, r.2.track, none), r.2.side)).map (after r) := by
  rw [PMF.pure_map]; rfl
variable (X code) in
/-- Equal replies, no pass, and related views. -/
def Step (l : HallL E R σ) (r : HallR E R σ) (a b : β × R.Track × Option (p.Party × Name × R.Sight)) : Prop :=
  a.1 = b.1 ∧ a.2.2 = none ∧ b.2.2 = none ∧ Tracks X code l r a.2.1 b.2.1
theorem close {x : R.Turn C} (hx : ∀ a, ¬ Fails g key (.run x) l a) (t : Ties X code g key c υ ω l r)
    {μ : PMF ((x.Reply × R.Track × Option (p.Party × Name × R.Sight)) × σ)}
    (h : Coupled (fun a b => Step X code l r a.1 b.1 ∧ a.2 = (l.2.1, b.2)) 1 0
      (lawWith (beside (hostL X g) sd) (Chain.running ports code key l.1.home l.1.track x) l.2) μ) :
    Coupled (fun a b => Dead c a.2.2.1.2 ∨ Won a.2 b.2 ∨ (a.1 = b.1 ∧ Ties X code g key c υ ω a.2 b.2)) 1 0
      (marked X N code g sd key υ (.run x) l) (μ.map (after r)) := by
  rw [marked, actL, act, lawWith_seq, PMF.map_bind, PMF.map_bind, ← PMF.bind_pure_comp (after r)]
  refine coupled_seq h ?_
  rintro ⟨⟨a, T, z⟩, w⟩ ⟨⟨a', T', z'⟩, u⟩ ⟨⟨e₁, e₂, e₃, tr⟩, e₄⟩
  dsimp only at e₁ e₂ e₃ e₄ tr
  subst e₁ e₂ e₃ e₄
  show Coupled _ 1 0 (((PMF.pure _).map _).map _) (PMF.pure _)
  rw [PMF.pure_map, PMF.pure_map]
  exact Coupled.pure (.inr (.inr ⟨rfl, retrack t tr (hx a) u⟩))
/-- Both sides refuse. -/
theorem stay (t : Ties X code g key c υ ω l r) (a : β) : Coupled (fun a b => Step X code l r a.1 b.1 ∧ a.2 = (l.2.1, b.2)) 1 0
    (PMF.pure ((a, l.1.track, none), l.2)) (PMF.pure ((a, r.2.track, none), r.2.side)) :=
  Coupled.pure ⟨⟨rfl, rfl, rfl, tracks t⟩, by rw [t.side]⟩
theorem alike {Q' : Type} {A' : Q' → Type} (o : (x : Q') → A' x) (t : Ties X code g key c υ ω l r) {x : Chain.Over R C E.Call (Extra.Call.Ans E) _}
    {y : R.Over C Q' A' _} (h : Alike (Step (β := β) X code l r) x y) : Coupled (fun a b => Step X code l r a.1 b.1 ∧ a.2 = (l.2.1, b.2)) 1 0
      (lawWith (beside (hostL X g) sd) x l.2) (lawWith (sided o sd) y r.2.side) := by
  rw [t.side]; exact h.run (hostL X g) o sd l.2.1 l.2.2
theorem offers_none (t : Ties X code g key c υ ω l r) (b) : l.1.track.offers b = none ↔ r.2.track.offers b = none := by
  rw [t.offers, Option.map_eq_none_iff]

theorem agree_ask (z) : Agrees X N code g sd key c υ ω (.run (.ask z) : Act E R) := fun l r t => by
  refine close (x := .ask z) (fun _ => id) t (alike g.right t ?_)
  refine Alike.map (Rel := Eq) (.ite ?_ (fun _ => .pure rfl) fun _ => (Alike.onExtra z).map fun _ _ e => e ▸ rfl) fun _ _ e => ⟨e, rfl, rfl, tracks t⟩
  simp only [offers_none t]
theorem agree_fix (k) : Agrees X N code g sd key c υ ω (.run (.fix k) : Act E R) := fun l r t => by
  refine close (x := .fix k) (fun _ => id) t (alike g.right t (.pure ⟨rfl, rfl, rfl, ?_, t.runs, t.offers, t.offered, t.string, t.sets⟩))
  show some _ = some _
  rw [t.known]
theorem attempt_item {a b} (h : a ∈ Y.firm.attempts b) : .attempt a ∈ Y.items b := by
  obtain ⟨y, m, d⟩ := List.mem_filterMap.1 h
  cases y <;> cases d
  exact m
/-- The naming of the attempts that no taker holds keeps the relation. -/
theorem recut (J : Joined Y E X ε) (t : Ties X code g key c υ ω l r) {b} (h : (l.1.home.takers b).Nonempty) :
    let D := update r.2.cut b (some ((r.2.cut b).getD (spare l.1.home b)))
    Ties X code g key c υ ω l (r.1, { r.2 with cut := D }) ∧ D b = some (spare l.1.home b) := by
  rcases e : r.2.cut b with _ | K
  · have no : l.1.track.offers b = none := by_contra fun n => (t.offered b n).2 e
    refine ⟨{ t with offers := fun b' => ?_, offered := fun b' n => ⟨(t.offered b' n).1, ?_⟩, cuts := fun b' K q => ?_ }, update_self ..⟩
    · by_cases d : b' = b
      · subst d; rw [t.offers, no]; rfl
      · simp only [update_of_ne d]; exact t.offers b'
    · simp only [update_of_ne (show b' ≠ b by rintro rfl; exact n no)]; exact (t.offered b' n).2
    · by_cases d : b' = b
      · subst d
        obtain ⟨j, hj⟩ := id h
        obtain ⟨rid, o, rec, lot, -⟩ := t.base.noted.takers b' j hj
        exact ⟨rid, o, rec, lot, (Option.some.inj ((update_self b' (some (spare l.1.home b')) r.2.cut).symm.trans q)).symm.trans (Spare.spare_eq J t.base h rec lot)⟩
      · exact t.cuts b' K ((update_of_ne d ..).symm.trans q)
  · obtain ⟨rid, o, rec, lot, hK⟩ := t.cuts b K e
    rw [Option.getD_some, ← e, update_eq_self]
    exact ⟨t, e.trans (congrArg some (hK.trans (Spare.spare_eq J t.base h rec lot).symm))⟩
theorem agree_offer (J : Joined Y E X ε) (b o) : Agrees X N code g sd key c υ ω (.run (.offer b o) : Act E R) := fun l r t => by
  have tk : r.1.1.home.takers = l.1.home.takers := t.base.copied.takers
  have fx : r.1.1.home.fixed = l.1.home.fixed := t.base.copied.fixed
  have sp : spare r.1.1.home b = spare l.1.home b := by simp only [spare, tk, show r.1.1.home.has = l.1.home.has from t.base.copied.has]
  show Coupled _ 1 0 _ (if (r.1.1.home.takers b).Nonempty then _ else _)
  rw [tk, sp]
  split_ifs with h
  · obtain ⟨t, e⟩ := recut J t h
    rw [inGame_eq _ _ (by simp only [leaving, update_self, Option.getD_some, update_idem])]
    refine close (x := .offer b o) (fun _ => id) t (alike g.right t (.ite ?_ (fun _ => (Alike.sample _).map ?_) fun _ => .pure ⟨rfl, rfl, rfl, tracks t⟩))
    · rw [t.known, offers_none t]
      refine and_congr_right fun _ => and_congr_right fun _ => iff_of_true h fun a ha => ?_
      simp only [unnamed]
      split_ifs
      exacts [nofun, t.named b h _ (attempt_item ha)]
    · rintro μ _ rfl
      refine ⟨rfl, rfl, rfl, t.known, t.runs, fun b' => ?_, fun b' n => ?_, t.string, t.sets⟩
      · by_cases d : b' = b
        · subst d; simp only [e]; simp only [update_self, Option.map_some, offerOn, fx, Option.getD_some]
        · simp only [update_of_ne d]; simpa only [update_of_ne d] using t.offers b'
      · by_cases d : b' = b
        · subst d
          obtain ⟨j, hj⟩ := h
          obtain ⟨rid, _, ⟨B, _, q, -⟩, -⟩ := t.base.noted.takers b' j hj
          exact ⟨t.base.noted.fixed.2 (t.base.sound.request rid B q).1, e.trans_ne nofun⟩
        · exact t.offered b' (by simpa only [update_of_ne d] using n)
  · rw [refused]
    refine close (x := .offer b o) (fun _ => id) t ?_
    rw [Chain.running, if_neg fun a => h a.2.2]
    exact stay t ()

end Offer

end RobustTables.Chain.Onto
