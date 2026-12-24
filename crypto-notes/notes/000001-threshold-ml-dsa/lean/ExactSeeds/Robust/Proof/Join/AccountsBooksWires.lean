import ExactSeeds.Robust.Proof.Join.AccountsDefs
/-! The outputs of a batch read seeds and replies alone, and their points pass to the rings of runs. -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Acc
open Classical Finset Function Common Setup
open SeedEngine (Setting Points Sets)
open SeedEngine.Setting (Wire)
open Shares (Rg)

section Plain
variable {E : Setting} {k k' : SeedEngine.Kind E.H E.σ}
/-- The wire reads no carried wire, no lasting wire and no known value. -/
structure Seeded (w : E.Wire k) : Prop where
  carried : ∀ s c e, w.carried s c e = none
  lasting : ∀ s c e, w.lasting s c e = none
  piece : ∀ U t x x' e, w.piece U t x e = w.piece U t x' e
theorem Seeded.family (s F g) : Seeded (Wire.family (G := E) (k := k) s F g) := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
theorem Seeded.public' (s c) : Seeded (Wire.public' (G := E) (k := k) s c) := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
theorem Seeded.ofSet (s U) (g : E.Stream → k.W) : Seeded (Wire.ofSet (G := E) s U fun t _ _ => g t) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
theorem Seeded.add {w w' : E.Wire k} (a : Seeded w) (b : Seeded w') : Seeded (w.add w') :=
  ⟨fun s c e => by simp only [Wire.add, a.carried, b.carried]; rfl, fun s c e => by simp only [Wire.add, a.lasting, b.lasting]; rfl,
    fun U t x x' e => by simp only [Wire.add, Pi.add_apply, a.piece U t x x', b.piece U t x x']⟩
theorem Seeded.map {w : E.Wire k} (a : Seeded w) (m : E.Replies → k.Map k') : Seeded (w.map m) :=
  ⟨fun s c e => by simp only [Wire.map, a.carried, Option.map_none], fun s c e => by simp only [Wire.map, a.lasting, Option.map_none],
    fun U t x x' e => by simp only [Wire.map, a.piece U t x x']⟩
theorem Seeded.wire {w : E.Wire k} (a : Seeded w) (P : E.Program) (l : E.H) (h : E.Hand) (e : E.Replies) :
    P.wire w (some l) h e = k.pts.point (k.slot w.slot) (fun U => w.piece U (h.t U) (fun _ _ => none) e) l + w.const e := by
  simp only [Setting.Program.wire, a.carried, a.lasting, Option.map_none, Option.getD_none, sum_const_zero, add_zero,
    fun U => a.piece U (h.t U) (P.within U.1 h.vals) fun _ _ => none]
  rfl
end Plain

section Outputs
open SlotBatch.Prep SlotBatch.Prep.Design
variable {N : ℕ} {D : Design N} (y : D.Order)
theorem seeded_linear {k : SeedEngine.Kind D.base.H D.base.σ} {α : Type} [Fintype α] {w : α → D.setting.Wire k} (h : ∀ a, Seeded (E := D.setting) (w a))
    (c z) : Seeded (E := D.setting) (Design.linear w c z) := by
  unfold Design.linear
  induction (univ : Finset α).toList with
  | nil => exact .public' ..
  | cons a l ih => exact ((h a).map _).add ih
theorem seeded_kept (p o) : Seeded (E := D.setting) (Design.kept (D := D) p o) := (Seeded.family ..).add (.public' ..)
theorem seeded_rows (s c z) : Seeded (E := D.setting) (Design.rows y s c z) := by
  unfold Design.rows
  exact seeded_linear (fun _ => .family ..) ..
theorem seeded_power (u l e) : Seeded (E := D.setting) (powerWire y u l e) := by
  unfold powerWire
  split_ifs
  exacts [.public' .., by unfold digitWire; dsimp only; refine seeded_linear (fun v => ?_) _ _; exact seeded_rows .., seeded_kept ..]
theorem seeded_bits (ρ x) : Seeded (E := D.setting) (bitWire y ρ x) := by
  unfold bitWire
  exact seeded_linear (fun a => by split <;> exact seeded_kept ..) ..
theorem seeded_form {s x w} (e : outForm y s x = some w) : Seeded (E := D.setting) w := by
  unfold outForm at e
  split at e
  case h_3 =>
    split_ifs at e
    cases e
    exact ((Seeded.family ..).add (.public' ..)).add (.ofSet ..)
  all_goals cases e
  · exact (seeded_rows ..).map _
  · exact (seeded_rows ..).map _
  · exact (seeded_linear (fun _ => seeded_power ..) ..).map _
  · exact (seeded_rows ..).map _
  · exact ((seeded_rows ..).add (.public' ..)).map _
  all_goals exact seeded_bits ..
theorem seeded_out {s x u} (e : (program y).out s x = some u) : Seeded (E := D.setting) u.wire ∧ u.wire.slot = x.2 := by
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 (show ((flat y).out s x).map _ = some u from e)
  have hv : (if y.slots.holds x.1 x.2 then (outWire y s x.1).map fun w => (⟨w, some x.1, ∅⟩ : D.setting.Output _) else none) = some v := hv
  split_ifs at hv
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hv
  unfold outWire at hw
  split_ifs at hw
  have := seeded_form y hw
  exact ⟨⟨this.carried, this.lasting, this.piece⟩, rfl⟩
end Outputs

section Move
variable {R R' A A' : Type} [CommRing R] [CommRing R'] (φ : R ≃+* R')
theorem map_inverse (x : R) : φ (Ring.inverse x) = Ring.inverse (φ x) := by
  by_cases h : IsUnit x
  · have e : φ x * φ (Ring.inverse x) = 1 := by rw [← map_mul, Ring.mul_inverse_cancel _ h, map_one]
    rw [← Ring.inverse_mul_cancel_left (φ x) (φ (Ring.inverse x)) (h.map φ), e, mul_one]
  · rw [Ring.inverse_non_unit _ h, map_zero, Ring.inverse_non_unit _ fun k => h (by simpa using k.map φ.symm)]
theorem map_point [Fintype A] [Fintype A'] {f f' : ℕ} (π : Points A R) (π' : Points A' R') (η : A' ≃ A) (σ : Sets A' f' ≃ Sets A f)
    (hσ : ∀ U, (σ U).1 = U.1.map η.toEmbedding) (hx : ∀ j, φ (π.x (η j)) = π'.x j) (a : R) (p : Sets A f → R) (j : A') :
    φ (π.point a p (η j)) = π'.point (φ a) (fun U => φ (p (σ U))) j := by
  unfold Points.point Points.phi
  rw [map_sum]
  refine (sum_equiv σ (fun U => ?_) fun U _ => ?_).symm
  · simp only [mem_filter, mem_univ, true_and, hσ, mem_map_equiv, Equiv.symm_apply_apply]
  · rw [map_mul, map_prod, hσ, prod_map]
    simp only [map_mul, map_sub, map_inverse, Equiv.coe_toEmbedding, hx]
end Move

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {A : Mat}
theorem into_zero (c : Rg) : J.into c 0 = 0 := by cases c <;> exact map_zero _
theorem into_add (c : Rg) (x y) : J.into c (x + y) = J.into c x + J.into c y := by cases c <;> exact map_add ..
theorem into_point (fit : J.Fits A) (c : Rg) (t : G.Sl) (p) (j : G.H) :
    J.into c ((J.E.kind (ring c)).pts.point ((J.E.kind (ring c)).slot (J.slot t)) p (J.holder j)) =
      (G.pts c).point ((G.slots c).a t) (fun U => J.into c (p (J.sets U))) j := by
  cases c
  · exact (map_point J.bits _ G.ptsE J.holder J.sets fit.sets.2.2.2 (fun j => (fit.points j).1) _ p j).trans
      (congrArg (G.ptsE.point · _ j) (fit.stands t).1)
  · exact (map_point J.D.toP.symm _ G.ptsP J.holder J.sets fit.sets.2.2.2
      (fun j => (congrArg J.D.toP.symm (fit.points j).2.1).trans (J.D.toP.symm_apply_apply _)) _ p j).trans
      (congrArg (G.ptsP.point · _ j) ((congrArg J.D.toP.symm (fit.stands t).2.1).trans (J.D.toP.symm_apply_apply _)))
  · exact (map_point J.D.toQ.symm _ G.ptsQ J.holder J.sets fit.sets.2.2.2
      (fun j => (congrArg J.D.toQ.symm (fit.points j).2.2).trans (J.D.toQ.symm_apply_apply _)) _ p j).trans
      (congrArg (G.ptsQ.point · _ j) ((congrArg J.D.toQ.symm (fit.stands t).2.2).trans (J.D.toQ.symm_apply_apply _)))

theorem replies_said {E : Setting} (P : E.Program) (v : E.View) :
    P.replies ((v.steps.map (·.1.e)).map (⟨·, 0, 0, 0⟩)) = P.replies v.seen := by
  funext p
  simp only [Setting.Program.replies, Setting.Program.reply, Setting.Seen.step, Setting.View.seen, List.map_map, List.getElem?_map]
  split_ifs
  · rfl
  · cases v.steps[P.when (.prog p) - 1]? <;> rfl

/-- The points of a result are those of the descriptions in the book. -/
theorem described_eq (fit : J.Fits A) {B : J.Book} {L : J.E.Live} {z : J.Seeds} {j : G.H} (key) (req : J.X.parse B.x = some L.req)
    (rid : L.view.rid = B.rid) (said : B.said = L.view.steps.map (·.1.e)) (out : B.out = some (L.result (z.1 L.req.prog) (J.holder j)))
    (c : Rg) (w) : J.spread (fun s x => ((L.result (z.1 L.req.prog) (J.holder j)).held s x).elim 0 (·.point)) c w =
      B.described (hold key z j) c w := by
  funext t
  simp only [Setup.spread, Book.described, out, req, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rcases J.address c w with _ | o
  · rfl
  simp only [Option.elim, Option.bind_some, Setting.Live.result]
  rcases e : L.req.prog.out (ring c) (o, J.slot t) with _ | u
  · exact into_zero c
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (fit.programs _ _ req).2.1
  obtain ⟨k, s⟩ := seeded_out y ((J.π.ok _ y hy).2.symm ▸ e)
  simp only [Option.map_some, Option.bind_some, Option.getD_some]
  rw [k.wire, into_add, s, into_point fit, said, replies_said, ← rid]
  rfl
end ExactSeeds.Robust.Join.Proof.Acc
