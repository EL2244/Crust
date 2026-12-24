import LargeTables.Proof.Join.Mid.FirstSwap
import LargeTables.Proof.Join.Mid.Tools

/-! # The first batch: its outputs are those on fresh pieces, set to a key from its law -/
noncomputable section
namespace LargeTables.Run.Over.First
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open scoped ENNReal
variable {p : Profile} {F : Frame p} {L : F.Layout} {C' : Finset p.Party}

theorem moved_role {ρ x} (h : Moved (F := F) ρ x) : (F.firstBatch.program L).role ρ x = .drawn := by
  cases ρ <;> try exact h.elim
  cases x <;> first | rfl | exact h.elim
theorem moved_slice {ρ x} (h : Moved (F := F) ρ x) : (F.firstBatch.program L).slice (.prog x) ≠ 0 := by
  simp [Program.slice, moved_role h]
theorem exch_mem (ok : F.Ok) (v : Slots' F) (r : Raw F) {ρ x} (h : Moved ρ x) : exch v r ρ x ∈ ((F.firstBatch.program L).shape ρ x).domain := by
  cases ρ <;> try exact h.elim
  cases x <;> try exact h.elim
  exacts [((ok.shapes .bit .laned).2 _).2 (exch_laned v r _ _), ((ok.shapes .bit .whole).2 _).2 (exch_whole v r _)]
theorem begins_exch (ok : F.Ok) {w : F.setting.Vals} (hw : (F.firstBatch.program L).Begins w) (r : Raw F) :
    (F.firstBatch.program L).Begins (exch w.1 r, w.2) :=
  ⟨fun ρ x hx => by
    by_cases h : Moved ρ x
    · exact exch_mem ok _ r h
    · show exch w.1 r ρ x ∈ _
      rw [exch_other w.1 r h]; exact hw.1 ρ x hx, fun ρ x y e => by
    by_cases h : Moved ρ x
    · rw [moved_role h] at e; cases e
    · exact (exch_other w.1 r h).trans (hw.2 ρ x y e)⟩

abbrev Dom {G : Setting} (P : G.Program) := (ρ : G.Rg) → (x : G.Wire ρ) → (P.shape ρ x).domain
theorem pieces_swap {G : Setting} (P : G.Program) {W : Type} [Fintype W] [Nonempty W] (Ψ : Dom P × W → Dom P × W) (inv : Involutive Ψ) (φ : G.Vals → ℝ≥0∞)
    (H : G.Vals → W → ℝ≥0∞) (h : ∀ z b, φ (fun ρ x => (Ψ z).1 ρ x, b) = H (fun ρ x => z.1 ρ x, b) z.2) :
    mean P.pieces φ = mean P.pieces fun u => mean (unif W) (H u) := by
  simp only [Program.pieces, mean_bind', mean_pure']
  rw [mean_comm, mean_comm (unif (Dom P))]
  refine congrArg _ (funext fun b => ?_)
  rw [← mean_unif_prod fun z : Dom P × W => H (fun ρ x => z.1 ρ x, b) z.2]
  simp only [← h]
  refine Eq.trans ?_ (mean_unif_equiv inv.toPerm fun z => φ (fun ρ x => z.1 ρ x, b)).symm
  rw [mean_unif_prod]; simp only [mean_const]
theorem at_base (ok : F.Ok) {ρ h a} (ha : a ∈ (F.shape ρ h).used) (e : h = .whole ∨ h = .one) : a = F.base := by
  have := (ok.shapes ρ h).1
  rcases e with rfl | rfl <;> (rw [this] at ha; exact mem_singleton.1 ha)

/-- The bits of the key and the seed may be drawn anew. -/
theorem exchange (ok : F.Ok) (given priv) {shift : F.setting.Vals} (hs : (F.firstBatch.program L).Within shift) (G : F.setting.Vals → ℝ≥0∞) :
    let P := F.firstBatch.program L
    mean P.pieces (fun u => G (P.start C' given priv u shift)) = mean P.pieces fun u => mean (unif (Raw F)) fun r =>
      G (exch (P.start C' given priv u shift).1 r, (P.start C' given priv u shift).2) := by
  intro P
  let D := Dom P
  let up (m : D) : Slots' F := fun ρ x => m ρ x + shift.1 ρ x
  have mem (m : D) (r : Raw F) (ρ x) : exch (up m) r ρ x - shift.1 ρ x ∈ (P.shape ρ x).domain := by
    by_cases h : Moved ρ x
    · exact sub_mem (exch_mem ok _ r h) (hs ρ x (moved_slice h))
    · rw [exch_other _ _ h]; simp [up]
  let Ψ (z : D × Raw F) : D × Raw F := (fun ρ x => ⟨_, mem z.1 z.2 ρ x⟩, read (up z.1))
  have upΨ (z : D × Raw F) : up (Ψ z).1 = exch (up z.1) z.2 := by funext ρ x; simp [up, Ψ]
  have inv : Involutive Ψ := fun z => by
    refine Prod.ext (funext fun ρ => funext fun x => Subtype.ext ?_) (by show read (up (Ψ z).1) = z.2; rw [upΨ, read_exch])
    show exch (up (Ψ z).1) (read (up z.1)) ρ x - shift.1 ρ x = z.1 ρ x
    have in' {ρ x} (h : Moved ρ x) : up z.1 ρ x ∈ (P.shape ρ x).domain := add_mem (z.1 ρ x).2 (hs ρ x (moved_slice h))
    rw [upΨ, exch_exch (fun t b => ((ok.shapes .bit .laned).2 _).1 (in' (ρ := .bit) (x := .keyIn t b) trivial))
      fun t => ((ok.shapes .bit .whole).2 _).1 (in' (ρ := .bit) (x := .seed t) trivial)]
    simp [up]
  have st (z : D × Raw F) (b) : P.start C' given priv (fun ρ x => (Ψ z).1 ρ x, b) shift =
      (exch (P.start C' given priv (fun ρ x => z.1 ρ x, b) shift).1 z.2, (P.start C' given priv (fun ρ x => z.1 ρ x, b) shift).2) := by
    refine Prod.ext (funext fun ρ => funext fun x => ?_) rfl
    by_cases h : Moved ρ x
    · have e (u : F.setting.Vals) {ρ x} (h : Moved ρ x) : (P.start C' given priv u shift).1 ρ x = u.1 ρ x + shift.1 ρ x := by
        simp only [Program.start, P, moved_role h]
      rw [e _ h]
      refine (sub_add_cancel _ _).trans ?_
      cases ρ <;> try exact h.elim
      cases x <;> try exact h.elim
      · simp only [exch]; rw [e _ h]
      · rfl
    · refine Eq.trans ?_ (exch_other _ _ h).symm
      have : ((Ψ z).1 ρ x : F.σ → (F.kind ρ).P) = z.1 ρ x := by simp [Ψ, exch_other _ _ h, up]
      simp only [Program.start, this]
  exact pieces_swap P Ψ inv _ _ fun z b => congrArg G (st z b)

/-- On exchanged values the outputs are those of the old values, set to the key. -/
theorem set_eq (ok : F.Ok) (hC : #C' = p.f) {w : F.setting.Vals} (hw : (F.firstBatch.program L).Begins w) (r : Raw F) (M : Mat) (f : F.setting.Func) (g y) :
    let P := F.firstBatch.program L
    setKey C' (((decode r).1, M), (decode r).2) (setMade f g (P.outs C' (P.last w) y)) g = setMade f g (P.outs C' (P.last (exch w.1 r, w.2)) y) := by
  intro P
  have hw' := begins_exch ok hw r
  have src {ρ x} (h : ∀ r, P.role ρ x ≠ .kept r) (h' : ∀ ρ' l e, P.role ρ x ≠ .parity ρ' l e) (m : ¬ Moved ρ x) :
      (P.last (exch w.1 r, w.2)).1 ρ x = (P.last w).1 ρ x := by rw [last_source h h', last_source h h']; exact exch_other _ _ m
  rw [setKey, refill_made f g _ (P.last (exch w.1 r, w.2))]
  · simp only [setMade, update_idem]
  intro ρ x hx a ha
  cases ρ <;> cases x <;> first | (obtain ⟨_, h, h'⟩ := hx; cases h; cases h'; done) | (obtain ⟨_, h, -⟩ := hx; cases h; done) | skip
  all_goals simp only [Option.getD_some, Option.getD_none]
  · rw [first_maskBit ok hw', first_maskBit ok hw]
  · rename_i t
    obtain rfl : a = F.base := at_base ok (ρ := .bit) (h := .whole) ha (.inl rfl)
    rw [last_source (fun _ e => by cases e) fun _ _ _ e => by cases e]
    simp [exch, decode, Kind.glue, Finsupp.single_apply]
  · rename_i t
    rw [first_packed ok hw', mixed]
    refine congrArg _ (funext fun b => ?_)
    obtain ⟨b, rfl⟩ := F.downL.lane.symm.surjective b
    rw [Equiv.apply_symm_apply]
    by_cases he : ∃ e, F.keyAt e = (t, a, b)
    · obtain ⟨e, he⟩ := he
      have h₁ := named_hit (inj_long (F := F)) (fun e => ((coefficient (decode r).2 e : F.long.A) + 4)) e
      have h₂ := drawn_coef (w := w) (w' := (exch w.1 r, w.2)) rfl e
      simp only [he] at h₁ h₂
      refine Eq.trans ?_ (congrArg (Option.getD · _) h₁).symm
      have := congrArg (Int.cast (R := F.long.A)) h₂
      simpa using this
    · push Not at he
      have h₁ := named_miss (inj_long (F := F)) (fun e => ((coefficient (decode r).2 e : F.long.A) + 4)) (a := (a, b)) he
      refine Eq.trans ?_ (congrArg (Option.getD · _) h₁).symm
      rw [Option.getD_none, slotsAt_made ok hC hx _ _ _ _ ha, first_packed ok hw, Ring.out_inn, Equiv.apply_symm_apply,
        drawn_miss (w := w) (w' := (exch w.1 r, w.2)) rfl he]
  · rw [first_equal ok hw', secret_eq (w := w) rfl]
  · obtain rfl : a = F.base := at_base ok (ρ := .long) (h := .one) ha (.inr rfl)
    rw [first_gram ok hw', secret_eq (w := w) rfl, Pi.single_eq_same]
  · obtain rfl : a = F.base := at_base ok (ρ := .long) (h := .one) ha (.inr rfl)
    rw [first_squares ok hw', secret_eq (w := w) rfl, Pi.single_eq_same]
  · rw [first_masks ok hw', first_masks ok hw]; rfl
  all_goals rw [src (fun _ e => by cases e) (fun _ _ _ e => by cases e) id]

end LargeTables.Run.Over.First
namespace LargeTables.Run
open Common LargeTables.Setting Over First

theorem lawFirst' {p : Profile} {F : Frame p} {L : F.Layout} {C' : Finset p.Party} (M : Mat) (given priv) {shift : F.setting.Vals} (y)
    (f : F.setting.Func) (g : F.Dg) (ok : F.Ok) (hC : C'.card = p.f) (hs : (F.firstBatch.program L).Within shift) (φ : F.setting.Func → ENNReal) :
    let P := F.firstBatch.program L
    mean P.pieces (fun u => φ (setMade f g (P.outs C' (P.last (P.start C' given priv u shift)) y))) = mean P.pieces fun u => mean (unif (Raw F)) fun r =>
      φ (setKey C' (((decode r).1, M), (decode r).2) (setMade f g (P.outs C' (P.last (P.start C' given priv u shift)) y)) g) := by
  intro P
  have h := exchange (L := L) (C' := C') ok given priv hs fun w => φ (setMade f g (P.outs C' (P.last w) y))
  dsimp only at h
  rw [h]
  refine mean_congr _ fun u hu => ?_
  refine mean_congr _ fun r _ => ?_
  have hP : P.Sane := sane_sketch ok (o := .first) (s := F.firstBatch) rfl L
  have hw : P.Begins (P.start C' given priv u shift) := begins_start hP C' given priv hu hs
  have e := set_eq ok hC hw r M f g y
  dsimp only at e
  rw [e]
theorem lawFirst : LawFirst := by
  intro p F L C' M given priv shift y f g ok hC P hs
  refine ext_mean fun φ => ?_
  rw [mean_map, mean_bind, ← law_decode]
  simp only [mean_map, outsOf]
  exact lawFirst' M given priv y f g ok hC hs φ

end LargeTables.Run
