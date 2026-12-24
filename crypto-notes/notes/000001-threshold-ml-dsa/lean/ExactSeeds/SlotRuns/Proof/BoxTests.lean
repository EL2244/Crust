import ExactSeeds.SlotRuns.Proof.BoxStep
/-! Tests of Verdict, MACs and tests of MACs, and the bound for a whole run. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Box
open Classical Finset Function Common Engine
open scoped ENNReal
variable {Γ : Profile} {G : Engine Γ} {C : Finset G.H} {L : BoxLog G} {g : G.Dg} {j v : G.H} {f : Frame G} {d : Own G}

theorem never {W : Type} (μ : PMF W) {E : W → Prop} (h : ∀ w, ¬ E w) (b : ℝ≥0∞) : mean μ (fun w => ind (E w)) ≤ b := by
  simp [ind_neg (h _)]

theorem test_kind {k : ℕ} (onto : ∀ c, Surjective (G.cut c)) (hk : ∀ c, k ≤ Fintype.card (G.Vd c)) (h : Good C L) (y : G.Ver) :
    Kinds C (.test g v f d y) L (k : ℝ≥0∞)⁻¹ := by
  by_cases fair : L.Fouls C (.test g v f d y)
  · refine .fouls fun r hr => ?_
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact .inr fair
  refine .tests _ _ rfl (fun _ => .rfl) ⟨fun e => e.elim h.1 fair, h.2⟩ ?_
  simp only [BoxLog.Fouls, not_or, not_not] at fair
  obtain ⟨⟨m, s⟩, c₀, r₀⟩ := fair
  obtain ⟨hv, same⟩ := h.2 _ _ _ _ _ s
  by_cases fixed : Others C f.O v (L.sent g) ∧ ∀ c, f.rings c → L.Cancels C g v f d c
  · refine never _ (fun w a => a.2 (propext ?_)) _
    have (c) (r : f.rings c) : realTo C w g v f d v c = d.b v c + L.total C g f.O v fun z => z.1.b v c - z.2.2.1 v c := by
      rw [realTo_eq, if_pos r, last_to a.1 same hv fixed.1 r (fixed.2 c r) fun l hl =>
        mem_erase.2 ⟨(mem_erase.1 hl).1.symm, (mem_sdiff.1 hv).1⟩]
    exact ⟨fun e => ⟨fixed.1, fun c r => ⟨fixed.2 c r, by rw [add_assoc, ← this c r]; exact e c r⟩⟩,
      fun e c r => by rw [this c r, ← add_assoc]; exact (e.2 c r).2⟩
  obtain ⟨c, r, free⟩ : ∃ c, f.rings c ∧ FreeTo C L g v f d v c := by
    by_cases all : Others C f.O v (L.sent g)
    · obtain ⟨c, r, no⟩ : ∃ c, f.rings c ∧ ¬ L.Cancels C g v f d c := by
        simpa only [all, true_and, not_forall, exists_prop] using fixed
      exact ⟨c, r, freeTo_blind h.2 (onto c) same (.inr rfl) hv no fun _ _ _ _ _ _ _ o =>
        ⟨v, mem_sdiff.2 ⟨o, (mem_sdiff.1 hv).2⟩, .inr rfl⟩⟩
    · obtain ⟨b, hb, nb⟩ : ∃ b ∈ (f.O \ C).erase v, L.sent g b = none := by
        simpa only [Others, not_forall, not_not, exists_prop] using all
      exact ⟨c₀, r₀, freeTo_pad h.2 same (.inr rfl) hv hb (.inl nb)⟩
  refine (guess_le (φ := fun w => hiddenTo C w g v f d v c) (-(y c + d.b v c)) (fun δ => ?_) fun w a => ?_).trans ?_
  · obtain ⟨e, null, -, q, -⟩ := joint h.2 (j := v) (d := d) same (0, fun _ => Pi.single c δ, 0)
    exact ⟨e, null.keeps, fun w => by rw [hiddenTo_add, q v c free]; simp⟩
  · have : boxReal C w (.test g v f d y) := not_not.1 fun no =>
      a (propext ⟨fun e => (no e).elim, fun e => (fixed ⟨e.1, fun c r => (e.2 c r).1⟩).elim⟩)
    have := this c r
    rw [realTo_eq, if_pos r, ← add_assoc] at this
    exact eq_neg_of_add_eq_zero_right this
  · gcongr
    exact_mod_cast hk c

/-- A translation of MACs alone. -/
theorem null_mac (M : G.Dg → G.H → G.H → G.Mac) (h : ∀ g j ends m, L.macs g j = some (ends, m) → ∀ v ∈ ends, M g j v = 0) :
    Null C L ⟨0, 0, 0, 0, M, 0⟩ :=
  ⟨fun _ _ _ _ _ _ _ _ _ => padSum_zero .., fun _ _ _ _ _ _ _ _ _ _ => by simp [hiddenTo, padSum_zero], h,
    fun _ _ _ _ _ _ _ _ => hiddenCover_zero ..⟩

theorem mac_kind (h : Good C L) (ends ε) : Kinds C (.mac g j ends) L ε := by
  by_cases fair : L.Fouls C (.mac g j ends)
  · refine .fouls fun r hr => ?_
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact .inr fair
  have n : L.macs g j = none := not_not.1 fair
  refine .shows (fun m => { L with
    macs := update L.macs g (update (L.macs g) j (some (ends, m))), foul := L.foul ∨ L.Fouls C (.mac g j ends) }) ?_ (fun m w => ?_)
    fun m => ⟨fun e => e.elim h.1 fair, h.2⟩
  · refine shows_read (φ := fun w : G.Streams => w.mac g j) (fun u : G.H → G.Mac => ((fun v => if v ∈ ends then u v else 0 : G.H → G.Mac), ({ L with
      macs := update L.macs g (update (L.macs g) j (some (ends, fun v => if v ∈ ends then u v else 0)))
      foul := L.foul ∨ L.Fouls C (.mac g j ends) } : BoxLog G))) fun δ => ?_
    refine ⟨_, (null_mac (fun g' l => if g' = g ∧ l = j then δ else 0) fun g' l _ _ s v _ => ?_).keeps, fun w => ?_⟩
    · rw [if_neg]
      · rfl
      · rintro ⟨rfl, rfl⟩
        simp [n] at s
    · simp only [add_mac, and_self, if_true, Pi.add_apply]
  · simp only [Gives, update_some n]
    constructor
    · exact fun k => ⟨⟨k.1, fun _ _ _ _ s => k.2 _ _ _ _ (.inl s)⟩, k.2 _ _ _ _ (.inr ⟨rfl, rfl, rfl⟩)⟩
    · rintro ⟨k, e⟩
      refine ⟨k.1, ?_⟩
      rintro g' l f' m' (s | ⟨rfl, rfl, s⟩)
      · exact k.2 _ _ _ _ s
      · cases s; exact e

theorem admit_kind (h : Good C L) (S y) : Kinds C (.admit g v S y) L (Fintype.card G.Mac : ℝ≥0∞)⁻¹ := by
  refine .tests _ _ rfl (fun _ => .rfl) h ?_
  by_cases all : ∀ j ∈ S, ∃ z, L.macs g j = some z ∧ v ∈ z.1
  · refine never _ (fun w a => a.2 (propext ?_)) _
    rw [and_iff_right all]
    refine Eq.congr_right (sum_congr rfl fun j hj => ?_)
    obtain ⟨⟨ends, m⟩, s, o⟩ := all j hj
    rw [s, ← a.1.2 _ _ _ _ s]
    exact (if_pos o).symm
  obtain ⟨j, hj, no⟩ : ∃ j ∈ S, ¬ ∃ z, L.macs g j = some z ∧ v ∈ z.1 := by simpa only [not_forall, exists_prop] using all
  refine guess_le (φ := fun w => ∑ j ∈ S, w.mac g j v) y (fun δ => ?_) fun w a => Eq.symm (not_not.1 fun e =>
    a (propext ⟨fun e' => (e e').elim, fun e' => (all e'.1).elim⟩))
  refine ⟨_, (null_mac (fun g' l v' => if l = j ∧ g' = g ∧ v' = v then δ else 0) fun g' l _ _ s v' o => if_neg ?_).keeps, fun w => ?_⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact no ⟨_, s, o⟩
  · simp [add_mac, sum_add_distrib, hj]

theorem foul_stays (x : BoxCall G) (L : BoxLog G) (h : L.foul) : ∀ r ∈ (boxIdeal C x L).support, r.2.foul := by
  intro r hr
  cases x <;> simp only [boxIdeal, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hr
  · obtain ⟨u, -, u', -, u'', -, rfl⟩ := hr
    exact .inl h
  · exact hr ▸ .inl h
  · obtain ⟨u, -, rfl⟩ := hr
    exact .inl h
  · exact hr ▸ h

theorem boxLe : BoxLe := fun Γ G C k few onto hk α p n n' c c' F hF => by
  have := run (μ := unif G.Streams) (ans := boxReal C) (sim := boxIdeal C) (K := Gives C) (Good := Good C) (ε := (k : ℝ≥0∞)⁻¹)
    (ε' := (Fintype.card G.Mac : ℝ≥0∞)⁻¹) foul_stays (fun x L h => ?_) hF p (s := .start) ⟨id, fun _ _ _ _ _ s => by cases s⟩ c c'
  · have all (w) : Gives C .start w := ⟨fun _ _ _ _ _ s => (by cases s), fun _ _ _ _ s => by cases s⟩
    simpa only [all, ind_true, one_mul, mean_const, div_eq_mul_inv, add_assoc] using this
  · cases x
    · exact send_kind few onto h _
    · simpa using test_kind onto hk h _
    · exact mac_kind h _ _
    · simpa using admit_kind h _ _
end ExactSeeds.SlotRuns.Proof.Box
