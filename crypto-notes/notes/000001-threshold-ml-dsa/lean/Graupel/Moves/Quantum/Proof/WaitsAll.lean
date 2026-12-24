import Graupel.Moves.Quantum.Proof.ToolSteady
import Graupel.Moves.Quantum.Proof.WaitsServe
/-! # Across resharing, with calls in superposition: values wait for the opening, and each coin is claimed when it is due -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide.Steady
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof Graupel.Reshare.Moves.Wide.Wait
open scoped ENNReal
variable {E : Evaluator} {L : Line} (S : Source) (F : Primitives E) (rel : Bool)
namespace Claims
variable (g g' : (z : Table' L) → z.Ans)

variable {g} in
/-- The relation passes to a memory and a setting at which no further coin is due. -/
theorem Owed.carry {P P' : Setting E} {κ κ' W m m' a t b s} (k : Paid g P κ W m a t b s) (r : Rel g P' κ' W m' a t (plainOf b) (ghost [] s))
    (d : ∀ p, Due g P' m' t.1 p → Due g P m t.1 p) : Paid g P' κ' W m' a t b s :=
  ⟨r, k.fine, fun p => by simp [k.idle], fun p u => k.caught p (d p u)⟩
def boxS : Up.Fix Unit Tossed Bool := .on (V := fun _ : Toss => Digest) (fun z => g (.coin z)) (pure ((), (⟨0, [], [], false⟩ : Box)))
  (Toss.Steady.host coins call none) fun b s => pure (b && @decide (¬ s.bad) (propDecidable _))
/-- The relation on whole states, where late says whether the change has come. -/
def Linked (late : Bool) (κ : Up.Keys engine) (ρ : Dealing L) (m : Memory E L) (s : Left L) (b : Side E L) (w : Late × Box) : Prop :=
  Tied ρ.1 m ∧ (late ∨ Early m) ∧ Paid g (setting F κ) (κ, ρ.2.share) s.2 m s.1 w.1 b w.2
theorem gives {α : Type} {T : Late × Box → Prop} {p q} {a : α} (h : Gives (HL g g') p a) (h' : Gives (HS g g') q a) :
    (simJudge (HL g g') (HS g g')).Still (fun _ => T) 0 p q := still_pure a (at_ h) (at_ h')
theorem worth (hL : Sums.Sized L) (B) : ((boxL g).under (committed L S F rel) (gLeft g g')).worth B ≤
    ((boxS g).under (tossing L S F rel) (gRight g g')).worth B := by
  have top {T} (z) := gives g g' (T := T) (givesL g g' (.top z)) (givesS g g' (.top z))
  have none {κ ρ m s b w} (k : Linked F g false κ ρ m s b w) {P : Setting E} {m' : Memory E L} (e : m'.listed = m.listed) (p) (d : Due g P m' w.1.1 p) :
      Due g (setting F κ) m w.1.1 p := by
    obtain ⟨_, l, -⟩ := d; rw [e, (k.2.1.resolve_left nofun).listed] at l; cases l
  refine Steady.vault_worth S rel (boxL g) (boxS g) _ _ rfl rfl (Rel := Linked F g) (Lost := fun m _ t => Dead m t)
    ⟨fun _ _ _ _ _ _ _ _ _ _ => id, fun _ _ _ _ _ => top, fun _ _ _ _ _ z => gives g g' (givesL g g' (.deal z)) (givesS g g' (.deal z)),
      ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, fun _ _ _ _ => id, ?_⟩ (I := (· = ((.start _, fun _ => .none), ⟨0, [], [], false⟩))) top ?_ rfl B
  · rintro x _ late κ ρ m ⟨a, W⟩ b ⟨t, r⟩ e d ⟨u, v, k⟩
    have kept := serve_leaves (P := setting F κ) (sealing (setting F κ) (κ, ρ.2.share)) plainly x
      (A := fun y m' => Tied (marking ρ.1 x y) m' ∧ (late ∨ Early m'))
      (fun h _ => ⟨by (cases x <;> first | exact u | cases h), v⟩) (fun s => leaves_and (u.serve _ _ x s) (by
        cases late
        exacts [leaves_weak (serve_early _ _ (e.resolve_left nofun) (v.resolve_left nofun) _) fun _ => .inr,
          leaves_weak (leaves_true _) fun _ _ => .inl rfl])) (a, W)
    exact (simJudge ..).mono (leaves_post (post := fun y y' w => Next g _ _ (y, w.1) (y', w.2)) (step_sim k d x) kept)
      fun _ _ _ h => h.2.imp id fun c => ⟨c.1, c.2.1, h.1.1, h.1.2, c.2.2⟩
  · rintro y c _ κ ρ m ⟨a, W⟩ b ⟨t, r⟩ ⟨e, d⟩ ⟨u, -, k⟩
    have same : keeper y c.1 = y.kept c.1 := by cases y <;> rfl
    have k' : Rel g (setting F κ) (κ, c.2.2.share) W m a t _ _ := k.rel.share fun i h => by
      split at d
      · exact congrFun d.2 i
      · obtain ⟨n, -, -, v, d⟩ := d
        exact (congrFun d i).trans (update_of_ne (fun q => n (by rw [← q, u.held, h])) ..)
    refine ⟨u.stored e ?_, .inl rfl, ?_⟩
    · rw [same]; split at d <;> rename_i q <;> rw [q]; exacts [d.1, d.2.2.1]
    · have st := Step.stored (setting F κ) (m := m) y c.1 fun p q => by
        rw [same] at q; rw [q] at d; exact u.none.1 d.1
      rw [Memory.stored_eq] at st ⊢
      exact k.carry (k'.still st rfl (fun _ _ _ => rfl) rfl rfl rfl rfl rfl) fun _ => id
  · rintro y _ κ ρ m s b w ⟨u, v, k⟩
    exact ⟨u, v, k.carry (k.rel.early (v.resolve_left nofun) (v.resolve_left nofun).good) (none ⟨u, v, k⟩ rfl)⟩
  · rintro d name _ κ ρ m s b w ⟨u, v, k⟩
    exact ⟨u.dealt name, .inl rfl, k.carry (k.rel.early (v.resolve_left nofun) ((v.resolve_left nofun).dealt name)) (none ⟨u, v, k⟩ rfl)⟩
  · rintro o _ κ ρ m s b ⟨t, r⟩ ⟨-, -, k⟩
    refine pure_le fun h => ?_
    have := k.fine; have e : b.seals = t.1 := k.rel.seals; have e' : b.pads = (m.book, s.2) := k.rel.pads
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', e, e'] at h ⊢
    exact ⟨⟨h.1.1, h.1.2.1, by simp [h.2], h.1.2.1.2⟩, by simpa using this⟩
  · intro κ x m s t d r l
    have st := flags (lawWith_leaves (serve_leaves (P := setting F κ.1) (sealing _ κ) plainly x (A := fun _ m' => Step (setting F κ.1) m m')
      (fun _ _ => .same) (serve_step _ _ x m) s) t r l)
    exact d.imp st.1 (.imp (.imp st.2) fun c => clash_stays g g' c r l)
  iterate 2 exact fun _ _ _ _ d r l => d.imp_right (.imp_right fun c => clash_stays g g' c r l)
  · intro o m s t d
    refine le_antisymm ((pure_le (b' := false) ?_).trans (by simp)) zero_le
    rcases d with d | ⟨c, d⟩ | d <;> simp_all [Memory.Clean]
    exact fun _ _ n => nomatch (n c).symm.trans d
  · rintro _ κ a rfl
    have n (c : L.Place) := (hL c).1
    exact ⟨tied_start, .inr (early_start n), ⟨rfl, rfl, rfl, good_start n, sealing_start,
      ⟨nofun, nofun, nofun, nofun, zero_le⟩, nofun, fun _ _ => rfl⟩, rfl, by simp, fun _ ⟨_, l, _⟩ => nomatch l⟩
variable (L)
def leftPart : Up.Part ((committed L S F rel).comp (Commit.last _)) (law L) :=
  let W := Wait.leftPart L S F rel; { e := W.e, m := W.m, inj := W.inj, law := W.law }
def rightPart : Up.Part ((tossing L S F rel).comp (Toss.Steady.real coins)) (law L) :=
  let W := Wait.rightPart L S F rel; { e := W.e, m := W.m, inj := W.inj, law := W.law }
end Claims
theorem waits : Waits := fun L S E F rel B hL => by
  have : ∀ z : Table' L ⊕ Table' L, Countable (Two Table'.Ans Table'.Ans z) := fun | .inl z | .inr z => table_countable z
  beta_reduce
  rw [← chance_comp, ← chance_comp]
  refine Up.compare' (Claims.leftPart L S F rel) (Claims.rightPart L S F rel) B B fun G => ?_
  convert Claims.worth S F rel (fun z => G (.inl z)) (fun z => G (.inr z)) hL B using 2
  · refine (Up.fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) ((Up.fix_on ..).trans ?_) (funext fun z => by cases z <;> rfl))
    exact congrArg (Up.Fix.on · _ _ _) (funext fun z => by cases z <;> rfl)
  · exact (Up.fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) (Up.fix_on ..) (funext fun z => by cases z <;> rfl))
end Graupel.Reshare.Moves.Wide.Steady
