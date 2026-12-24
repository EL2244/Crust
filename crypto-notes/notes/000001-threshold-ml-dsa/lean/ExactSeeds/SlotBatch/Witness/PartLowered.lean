import ExactSeeds.SlotBatch.Statement.PartPlayed
import ExactSeeds.SlotBatch.Witness.PlayedDeployedSigns
/-! # A lower cap on runs keeps the premises -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness.Lowered
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SlotRuns.Engine (Mem)

variable {Γ : Profile} {G : Engine Γ} (n : ℕ) {C : Finset G.H} {k m g : ℕ}
theorem engine_fits (h : G.Fits C k) : (lowered G n).Fits C k :=
  let v := h.engine
  ⟨h.profile, ⟨v.bits, v.nodes, v.cut, v.weights, v.joined, v.folds, v.tops, v.lows, v.bands, v.releases,
    fun c x k => let ⟨s, p⟩ := v.packs c x k; ⟨⟨s.all, s.room, s.few, s.keys, s.anchors⟩, p⟩, v.coords, fun c D home y hy =>
      ⟨by cases c <;> exact (v.pos _ _ _ _ (mem_map_of_mem _ hy)).1, fun y' hy' e p => Embedding.injective _
        ((v.pos c _ _ _ (mem_map_of_mem _ hy)).2 _ (mem_map_of_mem _ hy')
          (by rw [(Embedding.injective _).extend_apply, (Embedding.injective _).extend_apply, e]) p)⟩⟩, h.corrupt, h.size⟩
theorem engine_sized (h : G.Sized) : (lowered G n).Sized :=
  ⟨h.two, h.short, h.long, h.digest, h.mac, (min_le_right ..).trans h.most⟩
theorem runs_met {lever brief} (h : RunsMet G C lever brief) : RunsMet (lowered G n) C lever brief :=
  ⟨engine_fits n h.fits, engine_sized n h.sized, h.levels, h.slots, h.packs, h.short⟩
variable {J : Setup Γ G} {S : Suite Γ G}
theorem setup_fits {A} (h : J.Fits A C k) : (J.lowered n).Fits A C k :=
  ⟨h.design, h.matrix, h.slots, h.sets, h.points, h.stands, h.rings, h.programs⟩
theorem suite_fits {e} (h : S.Fits e C k) : (S.lowered n).Fits e C k :=
  ⟨h.design, h.matrix, h.sets, h.points, h.stands, h.keyed, h.rings, h.programs⟩
theorem sized {l c brief} (h : Sized S.J l c brief) : Sized (S.lowered n).J l c brief :=
  ⟨h.batches, engine_sized n h.runs, h.slots⟩
theorem atCap {A lever brief} (runs : RunsMet G C lever brief) (h : J.Met A C lever brief)
    (small : ∀ z, ∀ y ∈ J.order z, y.r.attempts.length ≤ 64 ∧ y.r.kept ≤ 64 ∧ y.r.fresh ≤ 64 ∧ y.r.gates ≤ 64) : J.AtCap A C lever brief := by
  obtain ⟨x, -, f, -⟩ := h.session []
  exact ⟨h, small, min_eq_left (by have := f.sizes; omega), runs_met 16 runs, setup_fits 16 h.fits.1⟩

/-! ## Sessions -/

/-- The same session over the engine with the lower cap. -/
def session (x : J.Session) : (J.lowered n).Session :=
  ⟨x.table, Classical.arbitrary _, 0, x.y, x.name, x.write, x.back, x.O, x.S, x.msg, ⟨x.plan.attempts, x.plan.gates⟩⟩
variable {x : J.Session}
theorem needs_back {reqs r} {l : G.Plan} {d d' c w t} (h : (Mem.first { Mem.start (lowered G n) noRule with reqs := reqs } r
    ⟨l.attempts, l.gates⟩ d).Needs c w t) : (Mem.first { Mem.start G noRule with reqs := reqs } r l d').Needs c w t := by
  obtain ⟨a, la, g, lg, x, r₁, r₂⟩ := h
  refine ⟨a, la, g, lg, x, ?_, ?_⟩
  · cases c <;> cases x <;> exact r₁
  · cases c <;> cases x <;> cases w <;> exact r₂
/-- A run on a part reads no more than the run on all attempts and gates. -/
theorem needs_part (hm : m ≤ x.y.r.attempts.length) (hg : g ≤ x.y.r.gates) {mem : G.Mem noRule} {d c w t}
    (h : (mem.first (x.part m g) x.plan d).Needs c w t) : (mem.first x.request x.plan d).Needs c w t := by
  obtain ⟨a, la, i, li, y, r⟩ := h
  have la : a < m := by simpa [Mem.first, Session.part] using la
  have li : i < g := by simpa [Mem.first, Session.part] using li
  refine ⟨a, by simpa [Mem.first, Session.request] using la.trans_le hm, i, by simpa [Mem.first, Session.request] using li.trans_le hg,
    y, ?_⟩
  simpa [Mem.first, Session.part, Session.request, la, li, la.trans_le hm, li.trans_le hg] using r
/-- **A session that fits takes each part within the lower cap.** -/
theorem takes (f : x.Fits C k) (hm : 0 < m ∧ m ≤ k ∧ m ≤ n) (hg : 0 < g ∧ g ≤ m) :
    Session.Takes (J := J.lowered n) C (session n x) k m g := by
  have z := f.sizes
  refine ⟨⟨f.parse, f.read, f.back, f.honest, f.sets, f.attempts⟩, fun c w t need => ?_,
    ⟨hm.1, hm.2.1, le_min hm.2.2 (by omega)⟩, ⟨hg.1, show g ≤ x.y.r.gates by omega, le_min (by omega) (by omega)⟩,
    (min_le_right ..).trans z.2.2.2⟩
  have held := f.held c w t (needs_part (m := m) (g := g) (by simp [f.attempts.1, hm.2.1]) (by omega) (needs_back n need))
  cases c <;> cases w <;> exact held
theorem short_le (h : m ≤ k) : short (session n x).y m ≤ short x.y k :=
  ENNReal.toReal_mono (event_ne_top _ _) (MeasureTheory.measure_mono fun _ c all => c fun i hi => all i (hi.trans_le h))
theorem loss_le (h : m ≤ k) (c k') : (session n x).loss c m k' ≤ x.loss c k k' :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (by unfold Engine.nodeChance; positivity))
/-- The session under another pair of sets. -/
def moved (C : Finset G.H) (U : SeedEngine.Sets G.H Γ.f) (x : J.Session) : ((J.lowered n).under C U).Session :=
  session n (Moving.moved C U x)

/-! ## Runs in turn -/

variable (x) in
/-- Each sharing that a run on `r` in the slots `l` may read is one of the key or of the batch. -/
def Held (r : RunReq Γ.N) (l : G.Plan) : Prop :=
  ∀ c w s, (Mem.first { Mem.start G noRule with reqs := [x.y.r] } r l (Classical.arbitrary _)).Needs c w s →
    if SlotRuns.Wire.batch c w = none then J.keyed c w s
    else ∃ o ∈ J.address c w, (Prep.Design.program x.y).out (ring c) (o, J.slot s) ≠ none
theorem Held.moved {r l} (h : Held x r l) (C U) : Held (Moving.moved C U x) r ⟨l.attempts, l.gates⟩ := fun c w s need => by
  have := h c w s (Moving.needs_back U need)
  rw [Moving.moved_program]
  split_ifs at this ⊢
  exacts [this, let ⟨o, a, n⟩ := this; ⟨o, a, fun e => n (Option.map_eq_none_iff.1 e)⟩]
/-- **A session that fits takes runs in turn within the lower cap.** -/
theorem turns {t : ℕ} {l : ℕ → G.Plan} (f : x.Fits ∅ k) (held : ∀ i < t, Held x (x.turn m g i) (l i)) (hm : t * m ≤ k ∧ m ≤ n)
    (hg : 0 < g ∧ g ≤ m) (ht : 0 < t) :
    Session.Turns (J := J.lowered n) (session n x) k m g t fun i => ⟨(l i).attempts, (l i).gates⟩ := by
  have z := f.sizes
  have a := Nat.mul_le_mul_left t hg.2
  have b := Nat.le_mul_of_pos_left m ht
  refine ⟨⟨f.parse, f.read, f.back, f.honest, f.sets, f.attempts⟩, fun i hi c w s need => ?_,
    ⟨by omega, hm.1, le_min hm.2 (by omega)⟩, ⟨hg.1, show t * g ≤ x.y.r.gates by omega, le_min (by omega) (by omega)⟩, ht, by omega, by omega⟩
  have := held i hi c w s (needs_back n need)
  cases c <;> cases w <;> exact this
theorem turnsLoss_le {t l : ℕ} (h : t * m ≤ k) (deep : 1 ≤ G.deep) (levels : ∀ one, G.levels one ≤ l) (c k') :
    (session n x).turnsLoss c m t k' ≤ x.loss c k k' + short x.y k + (t * (7 + m * (l + 7)) : ℕ) * G.nodeChance := by
  have a : (0 : ℝ) ≤ k * G.nodeChance := by unfold Engine.nodeChance; positivity
  refine add_le_add (add_le_add (le_add_of_nonneg_right a) (short_le n h)) (mul_le_mul (Nat.cast_le.2 ?_) ?_ (by positivity) (by positivity))
  · have := levels (m == 1)
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right this 7)) _)
  · exact le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 deep)
end ExactSeeds.SlotBatch.Joined.Witness.Lowered
