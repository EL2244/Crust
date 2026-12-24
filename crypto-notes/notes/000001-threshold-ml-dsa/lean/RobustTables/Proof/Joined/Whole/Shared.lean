import RobustTables.Proof.Joined.Whole.Ports

/-! # What the proofs on single calls share -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
open RobustTables.Knitting (answered proved answered_first proved_proved)
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
open RobustTables.Sworn (law_byFun gives_fixed)
variable {Z : Setup E J} {g g' : Fns E J} {N N' : Note C J} {t : PairKeys Y.firm}

theorem left_deed {x : Deed E J} (hx : ∀ y, x ≠ .move y) (s : Inside E J.toJoint) (L : Book' C C' J) (O : Oath J C) (u) : left Z g (.inr x) ((s, L, O), u) =
    (lawWith (tower extra (byFun g)) (deed Z.X Z.many (honest Z s L) L O False x) u).map fun r => (r.1.1, (s, L, r.1.2), r.2) := by
  have e : host Z.X Z.N Z.many Z.code Z.key Z.υ Z.w Z.t (.inr x) (s, L, O) = (fun r => (r.1, s, L, r.2)) <$> deed Z.X Z.many (honest Z s L) L O False x := by
    cases x with
    | move y => exact (hx y rfl).elim
    | _ => rfl
  rw [left, under, e, lawWith_map, PMF.map_comp]; rfl
theorem right_deed {x : Deed E J} (hx : ∀ y, x ≠ .move y) (L : Book' C C' J) (O : Oath J C) (u) : right Z g (.inr x) ((L, O), u) =
    (lawWith (tower (own (V := Added.Val)) (inner Z g)) (deed Z.X Z.many (falsePorts L) L O True x) u).map fun r => (r.1.1, (L, r.1.2), r.2) := by
  have e : feigned Z.X Z.many (.inr x) (L, O) = (fun r => (r.1, L, r.2)) <$> deed Z.X Z.many (falsePorts L) L O True x := by
    cases x with
    | move y => exact (hx y rfl).elim
    | _ => rfl
  rw [right, under, e, lawWith_map, PMF.map_comp]; rfl
/-- The further oracles of the simulator, but for pads. -/
theorem false_more (L : Book' C C' J) {z : More J C} (h : ∀ l e k, z ≠ .pad l e k) (N s) :
    lawWith (inner Z g) ((falsePorts L).extra (.inl z)) (N, s, ()) = .pure (more g z, noted z (more g z) N, s, ()) := by
  cases z with
  | pad l e k => exact (h l e k rfl).elim
  | _ => exact inner_more Z g N s _
theorem true_prove (k : Linked g g') (A b j st S h) : lawWith (tower extra (byFun g)) (act (.prove j st S h)) (A, b, ()) =
    (talked (fun r u e => more g' (.step r u e)) S st).map fun m => (m, proved A j st S h m, b, ()) :=
  tower_prove _ _ A b () (fun r u e => true_more k (z := .step r u e) (fun _ _ _ => nofun) ()) ..
theorem false_prove (A b N s j st S h) : lawWith (tower (own (V := Added.Val)) (inner Z g)) (act (.prove j st S h)) (A, b, N, s, ()) =
    (talked (fun r u e => more g (.step r u e)) S st).map fun m => (m, proved A j st S h m, b, N, s, ()) :=
  tower_prove _ _ A b _ (fun r u e => inner_more Z g N s (.step r u e)) ..

/-! ## The record grows -/
theorem subset_noted (z : More J C) (v) (N : Note C J) : N ⊆ noted z v N := by
  cases z <;> first | exact List.subset_cons_self .. | exact List.Subset.refl _
theorem Clash.mono {D : Type} {f : (z : More J C) × z.Val → Option D} (h : Clash f N) (m : N ⊆ N') : Clash f N' :=
  let ⟨x, a, y, b, c⟩ := h; ⟨x, m a, y, m b, c⟩
theorem Bad.mono (h : Bad t N) (m : N ⊆ N') : Bad t N' :=
  h.imp (·.mono m) (Or.imp (·.mono m) fun ⟨l, e, v, a, b⟩ => ⟨l, e, v, m a, b⟩)
theorem name_inj (h : ¬ Bad t N) {j c j' c'} (a : Asked g N (.name j c)) (b : Asked g N (.name j' c')) (e : more g (.name j c) = more g (.name j' c')) :
    j = j' ∧ c = c' := by
  by_contra z
  exact h (.inl ⟨_, a, _, b, fun u => z (by cases u; exact ⟨rfl, rfl⟩), nofun, congrArg some e⟩)
theorem sketch_inj (h : ¬ Bad t N) {e d e' d'} (a : Asked g N (.sketch e d)) (b : Asked g N (.sketch e' d')) (u : more g (.sketch e d) = more g (.sketch e' d')) :
    e = e' ∧ d = d' := by
  by_contra z
  exact h (.inl ⟨_, a, _, b, fun u => z (by cases u; exact ⟨rfl, rfl⟩), nofun, congrArg some u⟩)
theorem summary_inj (h : ¬ Bad t N) {z z'} (a : Asked g N (.summary z)) (b : Asked g N (.summary z')) (u : more g (.summary z) = more g (.summary z')) : z = z' := by
  by_contra c
  exact h (.inr (.inl ⟨_, a, _, b, fun u => c (by cases u; rfl), nofun, congrArg some u⟩))
theorem Grew.refl (s : Inside E J.toJoint) (L : Book' C C' J) : Grew s L s L := ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
/-- Sources that stand keep their wires. -/
theorem Grew.stays {s s' : Inside E J.toJoint} {L L' : Book' C C' J} (k : Grew s L s' L') (h : Ties s.1.1 L) (h' : Ties s'.1.1 L') {src : Sources Y} (c : L.Stands Z.many src) :
    L'.Stands Z.many src ∧ ∀ (a : Under E J) t side, worldOf Z a t s' L' src side = worldOf Z a t s L src side := by
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇⟩ := c
  have known := k.known (h.known ▸ c₃)
  have offers (b) (m : b ∈ src.runs) : s'.1.1.track.offers b = s.1.1.track.offers b := k.offers b fun e => c₇ b m (by rw [h.offers, e]; rfl)
  refine ⟨⟨by rwa [k.dealt c₁], by rwa [(k.fixed c₂).1], by rwa [h'.known, known, ← h.known], c₄, c₅, c₆, fun b m => by
    rw [h'.offers, offers b m, ← h.offers]; exact c₇ b m⟩, fun a t side => ?_⟩
  have runs : (fun b => if b ∈ src.runs then s'.1.1.track.offers b else none) = fun b => if b ∈ src.runs then s.1.1.track.offers b else none :=
    funext fun b => if_ctx_congr Iff.rfl (offers b) fun _ => rfl
  have streams : streamsOf Z s'.2 = streamsOf Z s.2 := funext fun d => by rw [streamsOf, (k.fixed c₂).2]; rfl
  simp only [worldOf, named, pieceOf, k.dealt c₁, (k.fixed c₂).1, known, runs, streams]
theorem Books.grow {s s' : Inside E J.toJoint} {L L' O A b} (h : Books Z g s L O A b N) (m : N ⊆ N') (k : Grew s L s' L') (c : Ties s.1.1 L) (c' : Ties s'.1.1 L') :
    Books Z g s' L' O A b N' where
  fair := h.fair
  shown := h.shown
  signed j x e := (h.signed j x e).imp
    (fun ⟨src, st, S, t, u, a, b, d, f, v⟩ => ⟨src, st, S, t, u, a, m b, d, (k.stays c c' f).1, by rw [(k.stays c c' f).2]; exact v⟩)
    fun ⟨l, d, a, b⟩ => ⟨l, d, a, m b⟩
  proved j st e := let ⟨c, a, b, d⟩ := h.proved j st e; ⟨c, a, m b, d⟩
  first j sm y e := let ⟨z, u, a, b, d, f, v, w⟩ := h.first j sm y e; ⟨z, u, a, m b, d, f, (k.stays c c' v).1, by rw [(k.stays c c' v).2]; exact w⟩
theorem Books.note {s : Inside E J.toJoint} {L O A b} (h : Books Z g s L O A b N) (m : N ⊆ N') : Books Z g s L O A b N' where
  fair := h.fair
  shown := h.shown
  signed j x e := (h.signed j x e).imp (fun ⟨src, st, S, t, u, a, b, d⟩ => ⟨src, st, S, t, u, a, m b, d⟩) fun ⟨l, d, a, b⟩ => ⟨l, d, a, m b⟩
  proved j st e := let ⟨c, a, b, d⟩ := h.proved j st e; ⟨c, a, m b, d⟩
  first j sm y e := let ⟨z, u, a, b, d⟩ := h.first j sm y e; ⟨z, u, a, m b, d⟩
/-- The record of calls grows, and all else stays. -/
theorem Tied.note {l : Left E J} {L O A b s} (h : Tied Z g l ((L, O), A, b, N, s, ())) (m : N ⊆ N') : Tied Z g l ((L, O), A, b, N', s, ()) :=
  ⟨h.state, h.log, h.oath, h.said, h.book, h.kept, h.books.note m⟩

end RobustTables.Whole.Knit.Hop
