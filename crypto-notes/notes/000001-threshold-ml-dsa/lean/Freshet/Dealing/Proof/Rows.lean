import Freshet.Dealing.Proof.Tests
import Common.Tools.OracleTable
import Common.Tools.Calls
/-! # Rows are consistent (`RowsConsistent`)

The bad event is read off the game's oracle table. A corrupt dealer's header digest, weights and roots are the marked
points. The table is *bad* if, for a corrupt dealer, a header input with digest `hd`, the weights at `hd`, and roots that
give each party of a set `H0` of `f + 2` honest parties its holding, the holdings' rows are false on `H0` while the test
passes there; it *collides* if two header inputs of one dealer, or two root inputs of one link, have one value. Each new
marked point makes the table bad or colliding with chance at most `C(N - f, f + 2) (2/q)^reps + K/2^512` for a table of at
most `K` marked points, by range keys' test (`catchesRows`) at a new weights value and by a new digest's meeting an old
one otherwise. The game makes at most `3Q` marked calls. A corrupt dealer may show each party another header, but the
echoers of a deal took one header digest and one set of scores, so they share the header's roots unless the table
collides, and a false row under a held deal leaves a bad or colliding table (`took_bad`). -/
noncomputable section
open Finset Function
open scoped BigOperators ENNReal
namespace Freshet.Dealing
open Common Classical

variable {G : Setting}

/-- The game's oracle table. -/
abbrev Table (G : Setting) := Tab (Point.Ans (G := G))

/-- The points that the bound charges: a corrupt dealer's header digest, weights and roots. -/
def marked : Point G → Bool
  | .header _ i .. => decide (i ∈ G.C)
  | .weights _ i _ => decide (i ∈ G.C)
  | .root _ i .. => decide (i ∈ G.C)
  | _ => false

/-- The test at degree `f` passes at every party of `H0` with the weights `w`. -/
def PassesF (w : Weights G) (held : Party G → Holding G) (masks : Party G → (Fin G.reps → Fq) × (Fin G.repsE → Fq))
    (H0 : Finset (Party G)) : Prop :=
  ∀ r, ∃ v coef, ∀ j ∈ H0, RangeKeys.Progress.score (w.f r) ((masks j).1 r) (held j).low = poly v coef j

/-- Some row of the holdings is false on `H0`. -/
def OffPoly (held : Party G → Holding G) (H0 : Finset (Party G)) : Prop :=
  ∃ v k, ¬ Fits H0 fun j => (held j).rows v k

/-- The sets of `f + 2` honest parties. -/
def honestSets (G : Setting) : Finset (Finset (Party G)) := G.Cᶜ.powersetCard (G.f + 2)

theorem mem_honestSets {H0 : Finset (Party G)} : H0 ∈ honestSets G ↔ (∀ j ∈ H0, j ∉ G.C) ∧ H0.card = G.f + 2 := by
  simp only [honestSets, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_compl]

theorem card_honestSets (hG : G.Valid) : (honestSets G).card = (G.N - G.f).choose (G.f + 2) := by
  rw [honestSets, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, hG.2.2.1]

/-- **A bad table.** -/
def Bad (T : Table G) : Prop :=
  ∃ (κ : Fin G.U) (b : Party G) (cm : Lot G → Dig) (bodies : Lot G → RangeKeys.Cover G.toSetting) (listed : (Lot G → Op) × Bytes)
    (roots : Party G → Dig) (hd : Dig) (w : Weights G) (H0 : Finset (Party G)) (held : Party G → Holding G)
    (masks : Party G → (Fin G.reps → Fq) × (Fin G.repsE → Fq)),
    b ∈ G.C ∧ T (.header κ b cm bodies listed roots) = some hd ∧ T (.weights κ b hd) = some w ∧ H0 ∈ honestSets G ∧
    (∀ j ∈ H0, ∃ salt, T (.root κ b j salt (held j) (masks j)) = some (roots j)) ∧ OffPoly held H0 ∧
    PassesF w held masks H0

/-- **A colliding table.** -/
def Coll (T : Table G) : Prop :=
  (∃ (κ : Fin G.U) (b : Party G) (cm cm' : Lot G → Dig) (bodies bodies' : Lot G → RangeKeys.Cover G.toSetting)
      (listed listed' : (Lot G → Op) × Bytes) (roots roots' : Party G → Dig) (hd : Dig), b ∈ G.C ∧
      (cm, bodies, listed, roots) ≠ (cm', bodies', listed', roots') ∧
      T (.header κ b cm bodies listed roots) = some hd ∧ T (.header κ b cm' bodies' listed' roots') = some hd) ∨
  (∃ (κ : Fin G.U) (b j : Party G) (salt salt' : Fin 32 → Fin 256) (h h' : Holding G)
      (m m' : (Fin G.reps → Fq) × (Fin G.repsE → Fq)) (rv : Dig), b ∈ G.C ∧ (salt, h, m) ≠ (salt', h', m') ∧
      T (.root κ b j salt h m) = some rv ∧ T (.root κ b j salt' h' m') = some rv)

/-- The potential: one on a bad or colliding table. -/
def Psi (T : Table G) : ℝ≥0∞ := ind (Bad T ∨ Coll T)

/-- The marked points at which the table holds a value. -/
def markedSize (T : Table G) : ℕ∞ := {z : Point G | marked z = true ∧ T z ≠ none}.encard

theorem upd_eq {T : Table G} {x z : Point G} (v : Option x.Ans) (hx : marked x = false) (hz : marked z = true) :
    update T x v z = T z :=
  update_of_ne (fun e => by subst e; rw [hx] at hz; exact Bool.false_ne_true hz) _ _

theorem bad_update (T : Table G) (x : Point G) (v : Option x.Ans) (hx : marked x = false) :
    Bad (update T x v) ↔ Bad T := by
  have m1 : ∀ κ b cm bodies listed roots, b ∈ G.C →
      marked (Point.header (G := G) κ b cm bodies listed roots) = true := fun _ _ _ _ _ _ hb => by simp [marked, hb]
  have m2 : ∀ κ b hd, b ∈ G.C → marked (Point.weights (G := G) κ b hd) = true := fun _ _ _ hb => by simp [marked, hb]
  have m3 : ∀ κ b j salt h m, b ∈ G.C → marked (Point.root (G := G) κ b j salt h m) = true :=
    fun _ _ _ _ _ _ hb => by simp [marked, hb]
  constructor
  · rintro ⟨κ, b, cm, bodies, listed, roots, hd, w, H0, held, masks, hb, h1, h2, h3, h4, h5, h6⟩
    refine ⟨κ, b, cm, bodies, listed, roots, hd, w, H0, held, masks, hb, ?_, ?_, h3, fun j hj => ?_, h5, h6⟩
    · rwa [upd_eq v hx (m1 _ _ _ _ _ _ hb)] at h1
    · rwa [upd_eq v hx (m2 _ _ _ hb)] at h2
    · obtain ⟨salt, hs⟩ := h4 j hj
      exact ⟨salt, by rwa [upd_eq v hx (m3 _ _ _ _ _ _ hb)] at hs⟩
  · rintro ⟨κ, b, cm, bodies, listed, roots, hd, w, H0, held, masks, hb, h1, h2, h3, h4, h5, h6⟩
    refine ⟨κ, b, cm, bodies, listed, roots, hd, w, H0, held, masks, hb, ?_, ?_, h3, fun j hj => ?_, h5, h6⟩
    · rwa [upd_eq v hx (m1 _ _ _ _ _ _ hb)]
    · rwa [upd_eq v hx (m2 _ _ _ hb)]
    · obtain ⟨salt, hs⟩ := h4 j hj
      exact ⟨salt, by rwa [upd_eq v hx (m3 _ _ _ _ _ _ hb)]⟩

theorem coll_update (T : Table G) (x : Point G) (v : Option x.Ans) (hx : marked x = false) :
    Coll (update T x v) ↔ Coll T := by
  have m1 : ∀ κ b cm bodies listed roots, b ∈ G.C →
      marked (Point.header (G := G) κ b cm bodies listed roots) = true := fun _ _ _ _ _ _ hb => by simp [marked, hb]
  have m3 : ∀ κ b j salt h m, b ∈ G.C → marked (Point.root (G := G) κ b j salt h m) = true :=
    fun _ _ _ _ _ _ hb => by simp [marked, hb]
  unfold Coll
  constructor
  · rintro (⟨κ, b, cm, cm', bo, bo', li, li', ro, ro', hd, hb, hne, h1, h2⟩ |
      ⟨κ, b, j, s, s', h, h', m, m', rv, hb, hne, h1, h2⟩)
    · left; refine ⟨κ, b, cm, cm', bo, bo', li, li', ro, ro', hd, hb, hne, ?_, ?_⟩
      · rwa [upd_eq v hx (m1 _ _ _ _ _ _ hb)] at h1
      · rwa [upd_eq v hx (m1 _ _ _ _ _ _ hb)] at h2
    · right; refine ⟨κ, b, j, s, s', h, h', m, m', rv, hb, hne, ?_, ?_⟩
      · rwa [upd_eq v hx (m3 _ _ _ _ _ _ hb)] at h1
      · rwa [upd_eq v hx (m3 _ _ _ _ _ _ hb)] at h2
  · rintro (⟨κ, b, cm, cm', bo, bo', li, li', ro, ro', hd, hb, hne, h1, h2⟩ |
      ⟨κ, b, j, s, s', h, h', m, m', rv, hb, hne, h1, h2⟩)
    · left; refine ⟨κ, b, cm, cm', bo, bo', li, li', ro, ro', hd, hb, hne, ?_, ?_⟩
      · rwa [upd_eq v hx (m1 _ _ _ _ _ _ hb)]
      · rwa [upd_eq v hx (m1 _ _ _ _ _ _ hb)]
    · right; refine ⟨κ, b, j, s, s', h, h', m, m', rv, hb, hne, ?_, ?_⟩
      · rwa [upd_eq v hx (m3 _ _ _ _ _ _ hb)]
      · rwa [upd_eq v hx (m3 _ _ _ _ _ _ hb)]

theorem psi_update (T : Table G) (x : Point G) (v : Option x.Ans) (hx : marked x = false) :
    Psi (update T x v) = Psi T := by
  unfold Psi; rw [bad_update T x v hx, coll_update T x v hx]


/-! ## One new marked point -/
theorem psi_le_one (T : Table G) : Psi T ≤ 1 := ind_le_one _

theorem card_dig : Fintype.card Dig = 2 ^ 512 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]

theorem unif_dig_le (a : Dig) : (PMF.uniformOfFintype Dig) a ≤ (2 ^ 512 : ℝ≥0∞)⁻¹ := by
  rw [PMF.uniformOfFintype_apply, card_dig]; push_cast; exact le_rfl

/-- The values that a map reads off the marked entries number at most the marked entries. -/
theorem encard_le_marked (T : Table G) (g : Point G → Dig) (S : Set Dig)
    (hS : ∀ d ∈ S, ∃ z, marked z = true ∧ T z ≠ none ∧ g z = d) : S.encard ≤ markedSize T := by
  have : S ⊆ g '' {z : Point G | marked z = true ∧ T z ≠ none} := fun d hd => by
    obtain ⟨z, h1, h2, h3⟩ := hS d hd; exact ⟨z, ⟨h1, h2⟩, h3⟩
  exact (Set.encard_le_encard this).trans (Set.encard_image_le _ _)

/-- Header inputs of one dealer with one digest are one, on a table that does not collide. -/
theorem header_unique {T : Table G} (hc : ¬ Coll T) {κ : Fin G.U} {b : Party G} (hb : b ∈ G.C)
    {cm cm' : Lot G → Dig} {bo bo' : Lot G → RangeKeys.Cover G.toSetting} {li li' : (Lot G → Op) × Bytes}
    {ro ro' : Party G → Dig} {hd : Dig}
    (h1 : T (.header κ b cm bo li ro) = some hd) (h2 : T (.header κ b cm' bo' li' ro') = some hd) :
    (cm, bo, li, ro) = (cm', bo', li', ro') := by
  by_contra hne
  exact hc (Or.inl ⟨κ, b, cm, cm', bo, bo', li, li', ro, ro', hd, hb, hne, h1, h2⟩)

theorem root_unique {T : Table G} (hc : ¬ Coll T) {κ : Fin G.U} {b j : Party G} (hb : b ∈ G.C)
    {s s' : Fin 32 → Fin 256} {h h' : Holding G} {m m' : (Fin G.reps → Fq) × (Fin G.repsE → Fq)} {rv : Dig}
    (h1 : T (.root κ b j s h m) = some rv) (h2 : T (.root κ b j s' h' m') = some rv) : (s, h, m) = (s', h', m') := by
  by_contra hne
  exact hc (Or.inr ⟨κ, b, j, s, s', h, h', m, m', rv, hb, hne, h1, h2⟩)

theorem fits_congr {H0 : Finset (Party G)} {y y' : Party G → G.F} (h : ∀ j ∈ H0, y j = y' j) :
    Fits H0 y ↔ Fits H0 y' := by
  constructor
  · rintro ⟨p, hp⟩; exact ⟨p, fun j hj => by rw [← h j hj]; exact hp j hj⟩
  · rintro ⟨p, hp⟩; exact ⟨p, fun j hj => by rw [h j hj]; exact hp j hj⟩

theorem offPoly_congr {H0 : Finset (Party G)} {held held' : Party G → Holding G} (h : ∀ j ∈ H0, held j = held' j) :
    OffPoly held H0 ↔ OffPoly held' H0 := by
  unfold OffPoly
  refine exists_congr fun v => exists_congr fun k => not_congr (fits_congr fun j hj => by rw [h j hj])

theorem passesF_congr {w : Weights G} {H0 : Finset (Party G)} {held held' : Party G → Holding G}
    {masks masks' : Party G → (Fin G.reps → Fq) × (Fin G.repsE → Fq)} (h : ∀ j ∈ H0, held j = held' j)
    (hm : ∀ j ∈ H0, masks j = masks' j) : PassesF w held masks H0 ↔ PassesF w held' masks' H0 := by
  unfold PassesF
  refine forall_congr' fun r => exists_congr fun v => exists_congr fun coef => ?_
  exact ⟨fun H j hj => by rw [← h j hj, ← hm j hj]; exact H j hj, fun H j hj => by rw [h j hj, hm j hj]; exact H j hj⟩


instance Holding.nonempty : Nonempty (Holding G) := ⟨⟨0, 0, 0, 0, 0, []⟩⟩

/-- Coll reads header digests and roots alone. -/
theorem coll_update_weights (T : Table G) (κ : Fin G.U) (b : Party G) (hd : Dig) (v : Weights G) :
    Coll (update T (.weights κ b hd) (some v)) ↔ Coll T := by
  have e1 : ∀ κ' b' cm bo li ro, (Point.header (G := G) κ' b' cm bo li ro) ≠ .weights κ b hd := by intros; simp
  have e2 : ∀ κ' b' j s h m, (Point.root (G := G) κ' b' j s h m) ≠ .weights κ b hd := by intros; simp
  unfold Coll
  simp only [update_of_ne (e1 _ _ _ _ _ _), update_of_ne (e2 _ _ _ _ _ _)]

/-- **A new weights value.** -/
theorem weights_step (hG : G.Valid) (T : Table G) (κ : Fin G.U) (b : Party G) (hd : Dig) (hb : b ∈ G.C)
    (hbad : ¬ (Bad T ∨ Coll T)) :
    mean (Point.law (Point.weights κ b hd)) (fun v => Psi (update T (.weights κ b hd) (some v))) ≤
      ((G.N - G.f).choose (G.f + 2) : ℝ≥0∞) * (2 / (Common.q : ℝ≥0∞)) ^ G.reps := by
  have hnb : ¬ Bad T := fun h => hbad (Or.inl h)
  have hnc : ¬ Coll T := fun h => hbad (Or.inr h)
  have hcoll : ∀ v, ¬ Coll (update T (.weights κ b hd) (some v)) := fun v h => hnc ((coll_update_weights T κ b hd v).1 h)
  have ne1 : ∀ κ' b' cm bo li ro, (Point.header (G := G) κ' b' cm bo li ro) ≠ .weights κ b hd := by intros; simp
  have ne2 : ∀ κ' b' j s h m, (Point.root (G := G) κ' b' j s h m) ≠ .weights κ b hd := by intros; simp
  by_cases hdr : ∃ cm bo li ro, T (.header κ b cm bo li ro) = some hd
  · obtain ⟨cm, bo, li, ro, hI⟩ := hdr
    let hf : Party G → Holding G := fun j => Classical.epsilon fun h => ∃ s m, T (.root κ b j s h m) = some (ro j)
    let mf : Party G → (Fin G.reps → Fq) × (Fin G.repsE → Fq) := fun j =>
      Classical.epsilon fun m => ∃ s, T (.root κ b j s (hf j) m) = some (ro j)
    have hspec : ∀ j s h m, T (.root κ b j s h m) = some (ro j) → ∃ s', T (.root κ b j s' (hf j) (mf j)) = some (ro j) := by
      intro j s h m hs
      have h1 : ∃ s m, T (.root κ b j s (hf j) m) = some (ro j) := Classical.epsilon_spec (p := fun h =>
        ∃ s m, T (.root κ b j s h m) = some (ro j)) ⟨h, s, m, hs⟩
      obtain ⟨s1, m1, hs1⟩ := h1
      exact Classical.epsilon_spec (p := fun m => ∃ s, T (.root κ b j s (hf j) m) = some (ro j)) ⟨m1, s1, hs1⟩
    have claim : ∀ v, Bad (update T (.weights κ b hd) (some v)) →
        ∃ H0 ∈ honestSets G, OffPoly hf H0 ∧ PassesF v hf mf H0 := by
      rintro v ⟨κ', b', cm', bo', li', ro', hd', w', H0, held, masks, hb', h1, h2, h3, h4, h5, h6⟩
      rw [update_of_ne (ne1 _ _ _ _ _ _)] at h1
      by_cases e : (Point.weights (G := G) κ' b' hd') = .weights κ b hd
      · simp only [Point.weights.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        rw [update_self] at h2
        have hw : w' = v := (Option.some.inj h2).symm
        have hins := header_unique hnc hb hI h1
        simp only [Prod.mk.injEq] at hins
        obtain ⟨-, -, -, hro⟩ := hins
        have hroot : ∀ j ∈ H0, held j = hf j ∧ masks j = mf j := by
          intro j hj
          obtain ⟨s, hs⟩ := h4 j hj
          rw [update_of_ne (ne2 _ _ _ _ _ _), ← hro] at hs
          obtain ⟨s2, hs2⟩ := hspec j s _ _ hs
          have := root_unique hnc hb hs hs2
          simp only [Prod.mk.injEq] at this
          exact ⟨this.2.1, this.2.2⟩
        refine ⟨H0, h3, (offPoly_congr fun j hj => (hroot j hj).1).1 h5, ?_⟩
        rw [← hw]
        exact (passesF_congr (fun j hj => (hroot j hj).1) (fun j hj => (hroot j hj).2)).1 h6
      · exfalso; apply hnb
        rw [update_of_ne e] at h2
        refine ⟨κ', b', cm', bo', li', ro', hd', w', H0, held, masks, hb', h1, h2, h3, fun j hj => ?_, h5, h6⟩
        obtain ⟨s, hs⟩ := h4 j hj
        exact ⟨s, by rwa [update_of_ne (ne2 _ _ _ _ _ _)] at hs⟩
    have term : ∀ H0 ∈ honestSets G,
        mean (Point.law (Point.weights κ b hd)) (fun v => ind (OffPoly hf H0 ∧ PassesF v hf mf H0)) ≤
          (2 / (Common.q : ℝ≥0∞)) ^ G.reps := by
      intro H0 _
      by_cases hoff : OffPoly hf H0
      · have hc := catchesRows G hG H0 hf (fun r j => (mf j).1 r) hoff
        calc _ ≤ mean (Point.law (Point.weights κ b hd)) (fun v => ind (PassesF v hf mf H0)) :=
              mean_mono _ fun v _ => ind_mono fun h => h.2
          _ = (PMF.uniformOfFintype (Fin G.reps → (Fin G.chunks → Fq) × (Fin 128 → Fq))).toOuterMeasure
                {w | ∀ r, ∃ v coef, ∀ j ∈ H0, RangeKeys.Progress.score (w r) ((mf j).1 r) (hf j).low = poly v coef j} := by
              rw [← mean_ind]
              simp only [Point.law, mean_bind', mean_pure', PassesF, mean_const]
          _ ≤ _ := hc
      · calc _ ≤ mean (Point.law (Point.weights κ b hd)) (fun _ => (0 : ℝ≥0∞)) :=
              mean_mono _ fun v _ => by rw [ind, if_neg (fun h => hoff h.1)]
          _ = 0 := mean_const _ _
          _ ≤ _ := by simp
    calc mean (Point.law (Point.weights κ b hd)) (fun v => Psi (update T (.weights κ b hd) (some v)))
        ≤ mean (Point.law (Point.weights κ b hd)) (fun v =>
            ind (∃ H0 ∈ honestSets G, OffPoly hf H0 ∧ PassesF v hf mf H0)) :=
          mean_mono _ fun v _ => ind_mono fun h => h.elim (claim v) fun hc => absurd hc (hcoll v)
      _ ≤ ∑ H0 ∈ honestSets G,
            mean (Point.law (Point.weights κ b hd)) (fun v => ind (OffPoly hf H0 ∧ PassesF v hf mf H0)) :=
          mean_ind_exists_le _ _ _
      _ ≤ ∑ _H0 ∈ honestSets G, (2 / (Common.q : ℝ≥0∞)) ^ G.reps :=
          Finset.sum_le_sum term
      _ = ((G.N - G.f).choose (G.f + 2) : ℝ≥0∞) * (2 / (Common.q : ℝ≥0∞)) ^ G.reps := by
          rw [Finset.sum_const, nsmul_eq_mul, card_honestSets hG]
  · calc _ ≤ mean (Point.law (Point.weights κ b hd)) (fun _ => (0 : ℝ≥0∞)) := mean_mono _ fun v _ => by
          unfold Psi
          rw [ind, if_neg]
          rintro (⟨κ', b', cm', bo', li', ro', hd', w', H0, held, masks, hb', h1, h2, h3, h4, h5, h6⟩ | hc)
          · rw [update_of_ne (ne1 _ _ _ _ _ _)] at h1
            by_cases e : (Point.weights (G := G) κ' b' hd') = .weights κ b hd
            · simp only [Point.weights.injEq] at e
              obtain ⟨rfl, rfl, rfl⟩ := e
              exact hdr ⟨cm', bo', li', ro', h1⟩
            · apply hnb
              rw [update_of_ne e] at h2
              refine ⟨κ', b', cm', bo', li', ro', hd', w', H0, held, masks, hb', h1, h2, h3, fun j hj => ?_, h5, h6⟩
              obtain ⟨s, hs⟩ := h4 j hj
              exact ⟨s, by rwa [update_of_ne (ne2 _ _ _ _ _ _)] at hs⟩
          · exact hcoll v hc
      _ = 0 := mean_const _ _
      _ ≤ _ := by simp


/-- **A new header digest.** It makes a table bad or colliding only by meeting an old digest of the dealer's headers or
weights. -/
theorem header_step (T : Table G) (K : ℕ) (hK : markedSize T ≤ K) (κ : Fin G.U) (b : Party G) (cm : Lot G → Dig)
    (bo : Lot G → RangeKeys.Cover G.toSetting) (li : (Lot G → Op) × Bytes) (ro : Party G → Dig) (hb : b ∈ G.C)
    (hbad : ¬ (Bad T ∨ Coll T)) :
    mean (Point.law (Point.header κ b cm bo li ro)) (fun v => Psi (update T (.header κ b cm bo li ro) (some v))) ≤
      K * (2 ^ 512 : ℝ≥0∞)⁻¹ := by
  have hnb : ¬ Bad T := fun h => hbad (Or.inl h)
  have hnc : ¬ Coll T := fun h => hbad (Or.inr h)
  have neW : ∀ κ' b' hd', (Point.weights (G := G) κ' b' hd') ≠ .header κ b cm bo li ro := by intros; simp
  have neR : ∀ κ' b' j s h m, (Point.root (G := G) κ' b' j s h m) ≠ .header κ b cm bo li ro := by intros; simp
  let S : Set Dig := {hd | (∃ cm' bo' li' ro', (cm', bo', li', ro') ≠ (cm, bo, li, ro) ∧
      T (.header κ b cm' bo' li' ro') = some hd) ∨ T (.weights κ b hd) ≠ none}
  have claim : ∀ v, Bad (update T (.header κ b cm bo li ro) (some v)) ∨
      Coll (update T (.header κ b cm bo li ro) (some v)) → v ∈ S := by
    intro v h
    rcases h with ⟨κ', b', cm', bo', li', ro', hd', w', H0, held, masks, hb', h1, h2, h3, h4, h5, h6⟩ | hc
    · rw [update_of_ne (neW _ _ _)] at h2
      by_cases e : (Point.header (G := G) κ' b' cm' bo' li' ro') = .header κ b cm bo li ro
      · simp only [Point.header.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
        rw [update_self] at h1
        have : hd' = v := (Option.some.inj h1).symm
        subst this
        exact Or.inr (by rw [h2]; simp)
      · exfalso; apply hnb
        rw [update_of_ne e] at h1
        refine ⟨κ', b', cm', bo', li', ro', hd', w', H0, held, masks, hb', h1, h2, h3, fun j hj => ?_, h5, h6⟩
        obtain ⟨s, hs⟩ := h4 j hj
        exact ⟨s, by rwa [update_of_ne (neR _ _ _ _ _ _)] at hs⟩
    · rcases hc with ⟨κ', b', c1, c2, bo1, bo2, li1, li2, ro1, ro2, hd', hb', hne, e1, e2⟩ |
        ⟨κ', b', j, s1, s2, h1, h2, m1, m2, rv, hb', hne, e1, e2⟩
      · by_cases x1 : (Point.header (G := G) κ' b' c1 bo1 li1 ro1) = .header κ b cm bo li ro
        · simp only [Point.header.injEq] at x1
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := x1
          rw [update_self] at e1
          have : hd' = v := (Option.some.inj e1).symm
          subst this
          by_cases x2 : (Point.header (G := G) κ' b' c2 bo2 li2 ro2) = .header κ' b' c1 bo1 li1 ro1
          · simp only [Point.header.injEq] at x2
            obtain ⟨-, -, rfl, rfl, rfl, rfl⟩ := x2
            exact absurd rfl hne
          · rw [update_of_ne x2] at e2
            exact Or.inl ⟨c2, bo2, li2, ro2, fun h => hne h.symm, e2⟩
        · rw [update_of_ne x1] at e1
          by_cases x2 : (Point.header (G := G) κ' b' c2 bo2 li2 ro2) = .header κ b cm bo li ro
          · simp only [Point.header.injEq] at x2
            obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := x2
            rw [update_self] at e2
            have : hd' = v := (Option.some.inj e2).symm
            subst this
            exact Or.inl ⟨c1, bo1, li1, ro1, hne, e1⟩
          · exfalso; rw [update_of_ne x2] at e2
            exact hnc (Or.inl ⟨κ', b', c1, c2, bo1, bo2, li1, li2, ro1, ro2, hd', hb', hne, e1, e2⟩)
      · exfalso
        rw [update_of_ne (neR _ _ _ _ _ _)] at e1 e2
        exact hnc (Or.inr ⟨κ', b', j, s1, s2, h1, h2, m1, m2, rv, hb', hne, e1, e2⟩)
  let g : Point G → Dig := fun z => match z with
    | .header κ' b' cm' bo' li' ro' => (T (.header κ' b' cm' bo' li' ro')).getD default
    | .weights _ _ hd => hd
    | _ => default
  have hS : S.encard ≤ K := by
    refine (encard_le_marked T g S fun d hd => ?_).trans hK
    rcases hd with ⟨cm', bo', li', ro', -, h⟩ | h
    · exact ⟨.header κ b cm' bo' li' ro', by simp [marked, hb], by rw [h]; simp, by simp [g, h]⟩
    · exact ⟨.weights κ b d, by simp [marked, hb], h, rfl⟩
  calc _ ≤ mean (Point.law (Point.header κ b cm bo li ro)) (fun v => ind (v ∈ S)) :=
        mean_mono _ fun v _ => ind_mono (claim v)
    _ ≤ K * (2 ^ 512 : ℝ≥0∞)⁻¹ := mean_ind_mem_le _ (fun a => unif_dig_le a) S K hS

/-- **A new root.** It makes a table bad or colliding only by meeting an old root of the link or a root named in one of
the dealer's headers. -/
theorem root_step (T : Table G) (K : ℕ) (hK : markedSize T ≤ K) (κ : Fin G.U) (b j : Party G)
    (s : Fin 32 → Fin 256) (h : Holding G) (m : (Fin G.reps → Fq) × (Fin G.repsE → Fq)) (hb : b ∈ G.C)
    (hbad : ¬ (Bad T ∨ Coll T)) :
    mean (Point.law (Point.root κ b j s h m)) (fun v => Psi (update T (.root κ b j s h m) (some v))) ≤
      K * (2 ^ 512 : ℝ≥0∞)⁻¹ := by
  have hnb : ¬ Bad T := fun h => hbad (Or.inl h)
  have hnc : ¬ Coll T := fun h => hbad (Or.inr h)
  have neW : ∀ κ' b' hd', (Point.weights (G := G) κ' b' hd') ≠ .root κ b j s h m := by intros; simp
  have neH : ∀ κ' b' cm bo li ro, (Point.header (G := G) κ' b' cm bo li ro) ≠ .root κ b j s h m := by intros; simp
  let S : Set Dig := {rv | (∃ s' h' m', (s', h', m') ≠ (s, h, m) ∧ T (.root κ b j s' h' m') = some rv) ∨
      (∃ cm bo li ro, T (.header κ b cm bo li ro) ≠ none ∧ ro j = rv)}
  have claim : ∀ v, Bad (update T (.root κ b j s h m) (some v)) ∨
      Coll (update T (.root κ b j s h m) (some v)) → v ∈ S := by
    intro v hv
    rcases hv with ⟨κ', b', cm', bo', li', ro', hd', w', H0, held, masks, hb', h1, h2, h3, h4, h5, h6⟩ | hc
    · rw [update_of_ne (neH _ _ _ _ _ _)] at h1
      rw [update_of_ne (neW _ _ _)] at h2
      by_cases hall : ∀ j' ∈ H0, ∃ salt, T (.root κ' b' j' salt (held j') (masks j')) = some (ro' j')
      · exact absurd ⟨κ', b', cm', bo', li', ro', hd', w', H0, held, masks, hb', h1, h2, h3, hall, h5, h6⟩ hnb
      · push Not at hall
        obtain ⟨j', hj', hno⟩ := hall
        obtain ⟨salt, hs⟩ := h4 j' hj'
        by_cases e : (Point.root (G := G) κ' b' j' salt (held j') (masks j')) = .root κ b j s h m
        · simp only [Point.root.injEq] at e
          obtain ⟨rfl, rfl, rfl, rfl, hh, hm⟩ := e
          rw [hh, hm, update_self] at hs
          have : v = ro' j' := Option.some.inj hs
          subst this
          exact Or.inr ⟨cm', bo', li', ro', by rw [h1]; simp, rfl⟩
        · rw [update_of_ne e] at hs
          exact absurd hs (hno salt)
    · rcases hc with ⟨κ', b', c1, c2, bo1, bo2, li1, li2, ro1, ro2, hd', hb', hne, e1, e2⟩ |
        ⟨κ', b', j', s1, s2, h1, h2, m1, m2, rv, hb', hne, e1, e2⟩
      · exfalso
        rw [update_of_ne (neH _ _ _ _ _ _)] at e1 e2
        exact hnc (Or.inl ⟨κ', b', c1, c2, bo1, bo2, li1, li2, ro1, ro2, hd', hb', hne, e1, e2⟩)
      · by_cases x1 : (Point.root (G := G) κ' b' j' s1 h1 m1) = .root κ b j s h m
        · simp only [Point.root.injEq] at x1
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := x1
          rw [update_self] at e1
          have : rv = v := (Option.some.inj e1).symm
          subst this
          by_cases x2 : (Point.root (G := G) κ' b' j' s2 h2 m2) = .root κ' b' j' s1 h1 m1
          · simp only [Point.root.injEq] at x2
            obtain ⟨-, -, -, rfl, rfl, rfl⟩ := x2
            exact absurd rfl hne
          · rw [update_of_ne x2] at e2
            exact Or.inl ⟨s2, h2, m2, fun e => hne e.symm, e2⟩
        · rw [update_of_ne x1] at e1
          by_cases x2 : (Point.root (G := G) κ' b' j' s2 h2 m2) = .root κ b j s h m
          · simp only [Point.root.injEq] at x2
            obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := x2
            rw [update_self] at e2
            have : rv = v := (Option.some.inj e2).symm
            subst this
            exact Or.inl ⟨s1, h1, m1, hne, e1⟩
          · exfalso; rw [update_of_ne x2] at e2
            exact hnc (Or.inr ⟨κ', b', j', s1, s2, h1, h2, m1, m2, rv, hb', hne, e1, e2⟩)
  let g : Point G → Dig := fun z => match z with
    | .root κ' b' j' s' h' m' => (T (.root κ' b' j' s' h' m')).getD default
    | .header _ _ _ _ _ ro => ro j
    | _ => default
  have hS : S.encard ≤ K := by
    refine (encard_le_marked T g S fun d hd => ?_).trans hK
    rcases hd with ⟨s', h', m', -, e⟩ | ⟨cm, bo, li, ro, e, rfl⟩
    · exact ⟨.root κ b j s' h' m', by simp [marked, hb], by rw [e]; simp, by simp [g, e]⟩
    · exact ⟨.header κ b cm bo li ro, by simp [marked, hb], e, rfl⟩
  calc _ ≤ mean (Point.law (Point.root κ b j s h m)) (fun v => ind (v ∈ S)) :=
        mean_mono _ fun v _ => ind_mono (claim v)
    _ ≤ K * (2 ^ 512 : ℝ≥0∞)⁻¹ := mean_ind_mem_le _ (fun a => unif_dig_le a) S K hS


/-! ## The potential over a run -/
/-- The rise of the potential at one marked call, on a table of at most `K` marked points. -/
def delta (G : Setting) (K : ℕ) : ℝ≥0∞ :=
  ((G.N - G.f).choose (G.f + 2) : ℝ≥0∞) * (2 / (Common.q : ℝ≥0∞)) ^ G.reps + K * (2 ^ 512 : ℝ≥0∞)⁻¹

theorem marked_cases {x : Point G} (hm : marked x = true) :
    (∃ κ b hd, b ∈ G.C ∧ x = .weights κ b hd) ∨ (∃ κ b cm bo li ro, b ∈ G.C ∧ x = .header κ b cm bo li ro) ∨
      (∃ κ b j s h m, b ∈ G.C ∧ x = .root κ b j s h m) := by
  cases x with
  | weights κ b hd => exact Or.inl ⟨κ, b, hd, by simpa [marked] using hm, rfl⟩
  | header κ b cm bo li ro => exact Or.inr (Or.inl ⟨κ, b, cm, bo, li, ro, by simpa [marked] using hm, rfl⟩)
  | root κ b j s h m => exact Or.inr (Or.inr ⟨κ, b, j, s, h, m, by simpa [marked] using hm, rfl⟩)
  | h _ => simp [marked] at hm
  | g _ => simp [marked] at hm
  | commit _ _ => simp [marked] at hm
  | draw _ _ => simp [marked] at hm
  | list _ _ _ _ => simp [marked] at hm
  | salt _ _ _ => simp [marked] at hm
  | tab _ _ _ => simp [marked] at hm
  | coins _ _ => simp [marked] at hm

/-- **One call.** The potential rises in the mean by at most `delta` at a marked call, and not at all at another. -/
theorem step_mean (hG : G.Valid) (K : ℕ) (x : Point G) (T : Table G) (hT : markedSize T ≤ K) :
    mean (ro Point.law x T) (fun r => Psi r.2) ≤ Psi T + (marked x).toNat * delta G K := by
  rcases hTx : T x with _ | v0
  · rw [ro_none Point.law hTx, mean_map]
    by_cases hm : marked x = true
    · by_cases hbad : Bad T ∨ Coll T
      · calc _ ≤ 1 := mean_le _ fun _ _ => psi_le_one _
          _ = Psi T := by simp [Psi, ind, hbad]
          _ ≤ _ := le_self_add
      · have h0 : Psi T = 0 := by simp [Psi, ind, hbad]
        rw [h0, zero_add, hm, Bool.toNat_true, Nat.cast_one, one_mul]
        unfold delta
        rcases marked_cases hm with ⟨κ, b, hd, hb, rfl⟩ | ⟨κ, b, cm, bo, li, ro, hb, rfl⟩ | ⟨κ, b, j, s, h, m, hb, rfl⟩
        · exact (weights_step hG T κ b hd hb hbad).trans le_self_add
        · exact (header_step T K hT κ b cm bo li ro hb hbad).trans le_add_self
        · exact (root_step T K hT κ b j s h m hb hbad).trans le_add_self
    · have hm' : marked x = false := by simpa using hm
      simp only [psi_update T x _ hm', mean_const]
      exact le_self_add
  · rw [ro_some Point.law hTx, mean_pure]; exact le_self_add

theorem markedSize_update (T : Table G) (x : Point G) (v : x.Ans) :
    markedSize (update T x (some v)) ≤ markedSize T + (marked x).toNat := by
  unfold markedSize
  by_cases hm : marked x = true
  · rw [hm, Bool.toNat_true, Nat.cast_one]
    refine (Set.encard_le_encard fun z hz => ?_).trans (Set.encard_insert_le _ x)
    by_cases e : z = x
    · exact Or.inl e
    · refine Or.inr ⟨hz.1, ?_⟩
      have := hz.2; rwa [update_of_ne e] at this
  · have hm' : marked x = false := by simpa using hm
    rw [hm', Bool.toNat_false, Nat.cast_zero, add_zero]
    refine Set.encard_le_encard fun z hz => ?_
    have e : z ≠ x := by
      rintro rfl
      have h1 : marked z = true := hz.1
      rw [hm'] at h1
      exact Bool.false_ne_true h1
    refine ⟨hz.1, ?_⟩
    have := hz.2; rwa [update_of_ne e] at this

theorem markedSize_step (x : Point G) (T : Table G) (n K : ℕ) (hn : (marked x).toNat ≤ n)
    (hT : markedSize T + n ≤ K) : ∀ r ∈ (ro Point.law x T).support, markedSize r.2 + ↑(n - (marked x).toNat) ≤ K := by
  intro r hr
  obtain ⟨e, _⟩ := mem_ro Point.law hr
  rw [e]
  calc markedSize (update T x (some r.1)) + ↑(n - (marked x).toNat)
      ≤ markedSize T + (marked x).toNat + ↑(n - (marked x).toNat) := by gcongr; exact markedSize_update T x r.1
    _ = markedSize T + n := by rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' hn]
    _ ≤ K := hT

theorem psi_empty : Psi (fun _ => none : Table G) = 0 := by
  simp only [Psi, ind, Bad, Coll]
  simp

theorem markedSize_empty : markedSize (fun _ => none : Table G) = 0 := by
  simp [markedSize]

/-- **The bound over a run** with at most `K` marked calls. -/
theorem mean_psi_le (hG : G.Valid) (K : ℕ) {α : Type} (p : Prog (Point G) Point.Ans α) (hp : Law.Calls marked p K) :
    mean (lawWith (ro Point.law) p (fun _ => none)) (fun r => Psi r.2) ≤ K * delta G K := by
  have := mean_lawWith_le_calls (h := ro Point.law) (Ψ := Psi) (δ := delta G K)
    (Inv := fun n (T : Table G) => markedSize T + n ≤ K) (c := marked) (o := marked)
    (fun x T n hn hinv r hr => markedSize_step x T n K hn hinv r hr)
    (fun x T n _ hinv => step_mean hG K x T (le_trans le_self_add hinv)) hp hp (s := fun _ => none)
    (by rw [markedSize_empty, zero_add])
  rwa [psi_empty, zero_add] at this


/-! ## The count of marked calls -/
theorem bind0 {α β : Type} {p : O G α} {f : α → O G β} (hp : p.Calls marked 0) (hf : ∀ x, (f x).Calls marked 0) :
    (p >>= f).Calls marked 0 := Prog.Calls.bind_le hp hf (by simp)
theorem each0 {α : Type} {n : ℕ} {f : Fin n → O G α} (hf : ∀ i, (f i).Calls marked 0) :
    (each n f).Calls marked 0 := (Prog.Calls.each hf).mono (by simp)
theorem read_calls0 {z : Point G} (h : marked z = false) : (read z : O G z.Ans).Calls marked 0 :=
  Prog.Calls.call_zero h 0
theorem lot_calls (s : Fin G.U) (i : Party G) (c : Coins G) (a : Lot G) : (lot s i c a).Calls marked 0 :=
  bind0 (read_calls0 (by simp [marked])) fun _ => Prog.Calls.pure _ _
theorem sealed_calls (A : Mat) (s : Fin G.U) (i : Party G) (c : Coins G) (a : Lot G) :
    (sealed A s i c a).Calls marked 0 :=
  bind0 (lot_calls s i c a) fun _ => bind0 (read_calls0 (by simp [marked])) fun _ => Prog.Calls.pure _ _
theorem listed_calls (s : Fin G.U) (i : Party G) (c : Coins G) (a : Lot G) : (listed s i c a).Calls marked 0 := by
  unfold listed
  split
  · exact Prog.Calls.pure _ _
  · exact bind0 (lot_calls s i c a) fun _ => bind0 (read_calls0 (by simp [marked])) fun _ => Prog.Calls.pure _ _
theorem holding_calls (s : Fin G.U) (i : Party G) (c : Coins G) (l : Party G) : (holding s i c l).Calls marked 0 :=
  bind0 (each0 fun a => lot_calls s i c a) fun _ => Prog.Calls.pure _ _
theorem rootOf_calls (s : Fin G.U) (i : Party G) (h : Holding G) (l : Party G)
    (m : (Fin G.reps → Fq) × (Fin G.repsE → Fq)) : (rootOf s i h l m).Calls marked (decide (i ∈ G.C)).toNat :=
  Prog.Calls.bind_le (a := 0) (b := (decide (i ∈ G.C)).toNat) (read_calls0 (by simp [marked]))
    (fun _ => (Prog.Calls.call _).mono (by simp [marked])) (by simp)
theorem rootOf_calls0 (s : Fin G.U) (i : Party G) (hi : i ∉ G.C) (h : Holding G) (l : Party G)
    (m : (Fin G.reps → Fq) × (Fin G.repsE → Fq)) : (rootOf s i h l m).Calls marked 0 :=
  (rootOf_calls s i h l m).mono (by simp [hi])


/-- Whether a request is a give. -/
def Ask.isGive : Ask G → Bool | .give _ => true | _ => false

theorem act_calls_give (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (i : Party G) :
    (act s κ l a (.give i)).Calls marked 3 := by
  rw [act.eq_3]
  split
  · split
    · rename_i sub _ h
      refine Prog.Calls.bind_le (a := 1) (b := 2) ((Prog.Calls.call _).mono (by simp [marked, h.1]))
        (fun _ => Prog.Calls.bind_le (a := 1) (b := 1) ((Prog.Calls.call _).mono (by simp [marked, h.1]))
          (fun _ => Prog.Calls.bind_le (a := 1) (b := 0) ((rootOf_calls _ _ _ _ _).mono (by simp [h.1]))
            (fun _ => Prog.Calls.pure _ _) (by simp)) (by simp)) (by simp)
    · exact Prog.Calls.pure _ _
  · exact Prog.Calls.pure _ _

theorem act_calls_take (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (i : Party G) :
    (act s κ l a (.take i)).Calls marked 0 := by
  rw [act.eq_2]
  split
  · rename_i h
    have hi : i ∉ G.C := h.1
    repeat (first
      | exact Prog.Calls.pure _ _
      | exact read_calls0 (by simp [marked, *])
      | exact lot_calls _ _ _ _
      | exact sealed_calls _ _ _ _ _
      | exact listed_calls _ _ _ _
      | exact holding_calls _ _ _ _
      | exact rootOf_calls0 _ _ (by assumption) _ _ _
      | apply bind0
      | apply Prog.Calls.map
      | apply each0
      | apply Prog.Calls.ite
      | split
      | intro _)
  · exact Prog.Calls.pure _ _

theorem act_calls_deal (s : State G) (κ : Fin G.U) (l : Party G) (hl : l ∉ G.C) (a : Rho × Mat) :
    (act s κ l a .deal).Calls marked 0 := by
  rw [act.eq_1]
  repeat (first
    | exact Prog.Calls.pure _ _
    | exact read_calls0 (by simp [marked, *])
    | exact lot_calls _ _ _ _
    | exact sealed_calls _ _ _ _ _
    | exact listed_calls _ _ _ _
    | exact holding_calls _ _ _ _
    | exact rootOf_calls0 _ _ (by assumption) _ _ _
    | apply bind0
    | apply Prog.Calls.map
    | apply each0
    | apply Prog.Calls.ite
    | split
    | intro _)

theorem act_calls_echoDeal (s : State G) (κ : Fin G.U) (l : Party G) (hl : l ∉ G.C) (a : Rho × Mat) (d : Deal G) :
    (act s κ l a (.echoDeal d)).Calls marked 0 := by
  rw [act.eq_4]
  repeat (first
    | exact Prog.Calls.pure _ _
    | exact read_calls0 (by simp [marked, *])
    | exact lot_calls _ _ _ _
    | exact sealed_calls _ _ _ _ _
    | exact listed_calls _ _ _ _
    | exact holding_calls _ _ _ _
    | exact rootOf_calls0 _ _ (by assumption) _ _ _
    | apply bind0
    | apply Prog.Calls.map
    | apply each0
    | apply Prog.Calls.ite
    | split
    | intro _)

theorem act_calls_spares (s : State G) (κ : Fin G.U) (l : Party G) (hl : l ∉ G.C) (a : Rho × Mat) :
    (act s κ l a .spares).Calls marked 0 := by
  rw [act.eq_5]
  repeat (first
    | exact Prog.Calls.pure _ _
    | exact read_calls0 (by simp [marked, *])
    | exact lot_calls _ _ _ _
    | exact sealed_calls _ _ _ _ _
    | exact listed_calls _ _ _ _
    | exact holding_calls _ _ _ _
    | exact rootOf_calls0 _ _ (by assumption) _ _ _
    | apply bind0
    | apply Prog.Calls.map
    | apply each0
    | apply Prog.Calls.ite
    | split
    | intro _)

theorem act_calls_echoPlan (s : State G) (κ : Fin G.U) (l : Party G) (hl : l ∉ G.C) (a : Rho × Mat) (π : Plan G) :
    (act s κ l a (.echoPlan π)).Calls marked 0 := by
  rw [act.eq_6]
  repeat (first
    | exact Prog.Calls.pure _ _
    | exact read_calls0 (by simp [marked, *])
    | exact lot_calls _ _ _ _
    | exact sealed_calls _ _ _ _ _
    | exact listed_calls _ _ _ _
    | exact holding_calls _ _ _ _
    | exact rootOf_calls0 _ _ (by assumption) _ _ _
    | apply bind0
    | apply Prog.Calls.map
    | apply each0
    | apply Prog.Calls.ite
    | split
    | intro _)

theorem act_calls_openKeys (s : State G) (κ : Fin G.U) (l : Party G) (hl : l ∉ G.C) (a : Rho × Mat) :
    (act s κ l a .openKeys).Calls marked 0 := by
  rw [act.eq_7]
  repeat (first
    | exact Prog.Calls.pure _ _
    | exact read_calls0 (by simp [marked, *])
    | exact lot_calls _ _ _ _
    | exact sealed_calls _ _ _ _ _
    | exact listed_calls _ _ _ _
    | exact holding_calls _ _ _ _
    | exact rootOf_calls0 _ _ (by assumption) _ _ _
    | apply bind0
    | apply Prog.Calls.map
    | apply each0
    | apply Prog.Calls.ite
    | split
    | intro _)

theorem act_calls_key (s : State G) (κ : Fin G.U) (l : Party G) (hl : l ∉ G.C) (a : Rho × Mat) (k : Fin G.K) (ops : Fin G.D → Op) :
    (act s κ l a (.key k ops)).Calls marked 0 := by
  rw [act.eq_8]
  repeat (first
    | exact Prog.Calls.pure _ _
    | exact read_calls0 (by simp [marked, *])
    | exact lot_calls _ _ _ _
    | exact sealed_calls _ _ _ _ _
    | exact listed_calls _ _ _ _
    | exact holding_calls _ _ _ _
    | exact rootOf_calls0 _ _ (by assumption) _ _ _
    | apply bind0
    | apply Prog.Calls.map
    | apply each0
    | apply Prog.Calls.ite
    | split
    | intro _)

theorem act_calls_vouch (s : State G) (κ : Fin G.U) (l : Party G) (hl : l ∉ G.C) (a : Rho × Mat) (k : Fin G.K) :
    (act s κ l a (.vouch k)).Calls marked 0 := by
  rw [act.eq_9]
  split
  · exact Prog.Calls.pure _ _
  · exact Prog.Calls.pure _ _

theorem act_calls_openMasters (s : State G) (κ : Fin G.U) (l : Party G) (hl : l ∉ G.C) (a : Rho × Mat) :
    (act s κ l a .openMasters).Calls marked 0 := by
  rw [act.eq_10]
  repeat (first
    | exact Prog.Calls.pure _ _
    | exact read_calls0 (by simp [marked, *])
    | exact lot_calls _ _ _ _
    | exact sealed_calls _ _ _ _ _
    | exact listed_calls _ _ _ _
    | exact holding_calls _ _ _ _
    | exact rootOf_calls0 _ _ (by assumption) _ _ _
    | apply bind0
    | apply Prog.Calls.map
    | apply each0
    | apply Prog.Calls.ite
    | split
    | intro _)

theorem act_calls_table (s : State G) (κ : Fin G.U) (l : Party G) (hl : l ∉ G.C) (a : Rho × Mat) (e : Fin G.V → Option (Fin G.V × Vec 6 (ZMod 16))) (ex : Bytes) :
    (act s κ l a (.table e ex)).Calls marked 0 := by
  rw [act.eq_11]
  repeat (first
    | exact Prog.Calls.pure _ _
    | exact read_calls0 (by simp [marked, *])
    | exact lot_calls _ _ _ _
    | exact sealed_calls _ _ _ _ _
    | exact listed_calls _ _ _ _
    | exact holding_calls _ _ _ _
    | exact rootOf_calls0 _ _ (by assumption) _ _ _
    | apply bind0
    | apply Prog.Calls.map
    | apply each0
    | apply Prog.Calls.ite
    | split
    | intro _)

theorem act_calls_columns (s : State G) (κ : Fin G.U) (l : Party G) (hl : l ∉ G.C) (a : Rho × Mat) (j : Party G) :
    (act s κ l a (.columns j)).Calls marked 0 := by
  rw [act.eq_12]
  repeat (first
    | exact Prog.Calls.pure _ _
    | exact read_calls0 (by simp [marked, *])
    | exact lot_calls _ _ _ _
    | exact sealed_calls _ _ _ _ _
    | exact listed_calls _ _ _ _
    | exact holding_calls _ _ _ _
    | exact rootOf_calls0 _ _ (by assumption) _ _ _
    | apply bind0
    | apply Prog.Calls.map
    | apply each0
    | apply Prog.Calls.ite
    | split
    | intro _)

theorem act_calls_decode (s : State G) (κ : Fin G.U) (l : Party G) (hl : l ∉ G.C) (a : Rho × Mat) (ss : Finset (Party G)) (vs : Party G → Fin G.V → Fin 4 → G.F) :
    (act s κ l a (.decode ss vs)).Calls marked 0 := by
  rw [act.eq_13]
  repeat (first
    | exact Prog.Calls.pure _ _
    | exact read_calls0 (by simp [marked, *])
    | exact lot_calls _ _ _ _
    | exact sealed_calls _ _ _ _ _
    | exact listed_calls _ _ _ _
    | exact holding_calls _ _ _ _
    | exact rootOf_calls0 _ _ (by assumption) _ _ _
    | apply bind0
    | apply Prog.Calls.map
    | apply each0
    | apply Prog.Calls.ite
    | split
    | intro _)

theorem act_calls_notarize (s : State G) (κ : Fin G.U) (l : Party G) (hl : l ∉ G.C) (a : Rho × Mat) (v : Fin G.V) (M : Bytes) :
    (act s κ l a (.notarize v M)).Calls marked 0 := by
  rw [act.eq_14]
  repeat (first
    | exact Prog.Calls.pure _ _
    | exact read_calls0 (by simp [marked, *])
    | exact lot_calls _ _ _ _
    | exact sealed_calls _ _ _ _ _
    | exact listed_calls _ _ _ _
    | exact holding_calls _ _ _ _
    | exact rootOf_calls0 _ _ (by assumption) _ _ _
    | apply bind0
    | apply Prog.Calls.map
    | apply each0
    | apply Prog.Calls.ite
    | split
    | intro _)

theorem act_calls_finalize (s : State G) (κ : Fin G.U) (l : Party G) (hl : l ∉ G.C) (a : Rho × Mat) (v : Fin G.V) (M : Bytes) (φ : Row G) (ls : Finset (Party G)) (cs : Party G → Fin 32 → Fin 256) :
    (act s κ l a (.finalize v M φ ls cs)).Calls marked 0 := by
  rw [act.eq_15]
  repeat (first
    | exact Prog.Calls.pure _ _
    | exact read_calls0 (by simp [marked, *])
    | exact lot_calls _ _ _ _
    | exact sealed_calls _ _ _ _ _
    | exact listed_calls _ _ _ _
    | exact holding_calls _ _ _ _
    | exact rootOf_calls0 _ _ (by assumption) _ _ _
    | apply bind0
    | apply Prog.Calls.map
    | apply each0
    | apply Prog.Calls.ite
    | split
    | intro _)

theorem act_calls (s : State G) (κ : Fin G.U) (l : Party G) (hl : l ∉ G.C) (a : Rho × Mat) (x : Ask G) :
    (act s κ l a x).Calls marked (3 * x.isGive.toNat) := by
  cases x with
  | give i => simpa [Ask.isGive] using act_calls_give s κ l a i
  | take i => simpa [Ask.isGive] using act_calls_take s κ l a i
  | deal => simpa [Ask.isGive] using act_calls_deal s κ l hl a
  | echoDeal d => simpa [Ask.isGive] using act_calls_echoDeal s κ l hl a d
  | spares => simpa [Ask.isGive] using act_calls_spares s κ l hl a
  | echoPlan π => simpa [Ask.isGive] using act_calls_echoPlan s κ l hl a π
  | openKeys => simpa [Ask.isGive] using act_calls_openKeys s κ l hl a
  | key k ops => simpa [Ask.isGive] using act_calls_key s κ l hl a k ops
  | vouch k => simpa [Ask.isGive] using act_calls_vouch s κ l hl a k
  | openMasters => simpa [Ask.isGive] using act_calls_openMasters s κ l hl a
  | table e ex => simpa [Ask.isGive] using act_calls_table s κ l hl a e ex
  | columns j => simpa [Ask.isGive] using act_calls_columns s κ l hl a j
  | decode ss vs => simpa [Ask.isGive] using act_calls_decode s κ l hl a ss vs
  | notarize v M => simpa [Ask.isGive] using act_calls_notarize s κ l hl a v M
  | finalize v M φ ls cs => simpa [Ask.isGive] using act_calls_finalize s κ l hl a v M φ ls cs


/-- The marked calls of the game's host: a marked point of the protocol's oracles, never a signature. -/
def bmarked : Point G ⊕ Party G × Bytes → Bool
  | .inl z => marked z
  | .inr _ => false

theorem toNat_le_three (b : Bool) : b.toNat ≤ 3 := by cases b <;> decide

theorem via_h_calls0 {β : Type} (p : Prog Bytes (fun _ => Out) β) :
    (p.via fun x => (read (.h x) : O G Out)).Calls marked 0 := by
  have := Prog.Calls.via (o := fun _ : Bytes => false) (o' := marked) (k := 0)
    (g := fun x => (read (.h x) : O G Out)) (fun x => read_calls0 (by simp [marked])) (Prog.Calls.none p 0)
  simpa using this

theorem call_bound (z : Point G) : (bmarked (G := G) (.inl z)).toNat ≤ 3 * (Move.isDealing (G := G) (.call z)).toNat := by
  cases z <;> simp [bmarked, marked, Move.isDealing] <;> exact toNat_le_three _

theorem host_calls (a : Rho × Mat) (x : Move G) (s : State G) :
    (host a x s).Calls bmarked (3 * (Move.isDealing x).toNat) := by
  cases x with
  | call z =>
    have hb := call_bound z
    cases z <;> simp only [host] <;>
      first
      | exact Prog.Calls.pure _ _
      | exact Prog.Calls.ite (Prog.Calls.map ((Prog.Calls.call _).mono hb)) (Prog.Calls.pure _ _)
      | exact Prog.Calls.map ((Prog.Calls.call _).mono hb)
  | submit κ i sub => exact Prog.Calls.pure _ _
  | ask κ l x =>
    simp only [host]
    split
    · exact Prog.Calls.pure _ _
    · rename_i hl
      have := Prog.Calls.via (o := marked) (o' := bmarked) (k := 1) (g := fun y => (call (Sum.inl y) :
        Prog (Point G ⊕ Party G × Bytes) (Below G) _)) (fun y => (Prog.Calls.call _).mono (by simp [bmarked]))
        (act_calls s κ l hl a x)
      refine this.mono ?_
      cases x <;> simp [Ask.isGive, Move.isDealing]
  | sign i m =>
    simp only [host]
    exact Prog.Calls.ite (Prog.Calls.map (Prog.Calls.call_zero (by simp [bmarked]) _)) (Prog.Calls.pure _ _)

theorem below_calls (sk : Party G → G.Γ.SK) (y : Point G ⊕ Party G × Bytes) :
    (below sk y).Calls marked (1 * (bmarked y).toNat) := by
  cases y with
  | inl z =>
    simp only [below, bmarked, one_mul]
    exact Prog.Calls.call z
  | inr y => simpa [below, bmarked] using via_h_calls0 (G.Γ.sign (sk y.1) y.2)

theorem passes_calls (a : Rho × Mat) (pub : Keys G) (F : Forgery G) : (passes a pub F).Calls marked 0 := by
  unfold passes
  refine bind0 (each0 fun i => via_h_calls0 _) fun _ => bind0 ?_ fun _ => Prog.Calls.pure _ _
  have := Prog.Calls.accepts (hash := fun x => (read (.h x) : O G Out)) (o := marked) (k := 0)
    (fun x => read_calls0 (by simp [marked])) 55 F.pk (Core.formatted F.salt F.M) F.sig
  simpa using this

/-- **The game makes at most `3Q` marked calls.** -/
theorem game_calls (𝒜 : Adversary G) (Q : ℕ) (hQ : ∀ i, (𝒜 i).Calls Move.isDealing Q) :
    (game 𝒜).Calls marked (3 * Q) := by
  unfold game play
  refine Prog.Calls.sample_bind fun a => ?_
  refine Prog.Calls.bind_le (a := 0) (b := 3 * Q) (each0 fun _ => via_h_calls0 _) (fun k => ?_) (by simp)
  refine Prog.Calls.bind_le (a := 3 * Q) (b := 0) ?_ (fun r => bind0 (passes_calls _ _ _) fun _ => Prog.Calls.pure _ _)
    (by simp)
  have hs := Prog.Calls.serve (o := Move.isDealing) (o' := bmarked) (k := 3) (h := host a)
    (fun x s => host_calls a x s) (hQ (a, fun i => (k i).1)) (State.empty : State G)
  have := Prog.Calls.via (o := bmarked) (o' := marked) (k := 1) (g := below fun i => (k i).2)
    (fun y => below_calls _ y) hs
  simpa using this


/-! ## What honest parties took, against the table -/
/-- The table only grows. -/
def TabGrows (T T' : Table G) : Prop := ∀ z v, T z = some v → T' z = some v

theorem grows_refl (T : Table G) : TabGrows T T := fun _ _ h => h
theorem grows_trans {T T' T'' : Table G} (h : TabGrows T T') (h' : TabGrows T' T'') : TabGrows T T'' :=
  fun z v e => h' z v (h z v e)

theorem ro_grows (x : Point G) (T : Table G) : ∀ r ∈ (ro Point.law x T).support, TabGrows T r.2 := by
  intro r hr z v e
  obtain ⟨h1, h2⟩ := mem_ro Point.law hr
  rw [h1]
  by_cases hz : z = x
  · subst hz; rw [update_self, h2 v e]
  · rw [update_of_ne hz]; exact e

theorem lawWith_ro_grows {α : Type} (p : O G α) (T : Table G) :
    ∀ r ∈ (lawWith (ro Point.law) p T).support, TabGrows T r.2 :=
  lawWith_inv (Inv := fun T' => TabGrows T T') (fun x T' hT' r hr => grows_trans hT' (ro_grows x T' r hr)) p (grows_refl T)

/-- A read records its value, and the run goes on from there. -/
theorem mem_read_bind {α : Type} {z : Point G} {f : z.Ans → O G α} {T : Table G} {r : α × Table G}
    (hr : r ∈ (lawWith (ro Point.law) (read z >>= f) T).support) :
    ∃ v T1, T1 z = some v ∧ TabGrows T T1 ∧ r ∈ (lawWith (ro Point.law) (f v) T1).support := by
  rw [mem_lawWith_seq] at hr
  obtain ⟨r1, hr1, hr2⟩ := hr
  rw [read, lawWith_call] at hr1
  refine ⟨r1.1, r1.2, ?_, ro_grows z T r1 hr1, hr2⟩
  rw [(mem_ro Point.law hr1).1, update_self]

/-- Party `j` found corrupt dealer `b` good with the header digest and scores `e`, the lot digests `cm` and the holding `h`:
the table maps a header input with these lot digests to the digest, and a root input with this holding and some mask
points to the root that this header names for `j`, and the scores pass the test with the weights at the digest. -/
def Took (T : Table G) (κ : Fin G.U) (b j : Party G) (e : Dig × Scores G) (cm : Lot G → Dig) (h : Holding G) : Prop :=
  ∃ bodies listed roots m, T (.header κ b cm bodies listed roots) = some e.1 ∧
    (∃ w, T (.weights κ b e.1) = some w ∧ Passes w e.2 h m j) ∧ ∃ salt, T (.root κ b j salt h m) = some (roots j)

theorem Took.grows {T T' : Table G} {κ : Fin G.U} {b j : Party G} {e : Dig × Scores G} {cm : Lot G → Dig}
    {h : Holding G} (ht : Took T κ b j e cm h) (hg : TabGrows T T') : Took T' κ b j e cm h := by
  obtain ⟨bo, li, ro, m, e1, ⟨w, e2, e3⟩, salt, e4⟩ := ht
  exact ⟨bo, li, ro, m, hg _ _ e1, ⟨w, hg _ _ e2, e3⟩, salt, hg _ _ e4⟩

/-- **One digest and one set of scores bind the rows.** If honest parties found a corrupt dealer good with one header
digest and one set of scores, and a row of their holdings is false, the table is bad or collides. -/
theorem took_bad (hG : G.Valid) {T : Table G} {κ : Fin G.U} {b : Party G} (hb : b ∈ G.C) {E : Finset (Party G)}
    (hE : ∀ j ∈ E, j ∉ G.C) {e : Dig × Scores G} {cm : Lot G → Dig} {h : Party G → Holding G}
    (ht : ∀ j ∈ E, Took T κ b j e cm (h j)) {v : Fin G.V} {k : Fin 4} (hoff : ¬ Fits E fun j => (h j).rows v k) :
    Bad T ∨ Coll T := by
  by_cases hc : Coll T
  · exact Or.inr hc
  left
  obtain ⟨H0, hsub, hcard, hoff0⟩ := exists_false_sub hG E _ hoff
  obtain ⟨j0, hj0⟩ : H0.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨bo, li, ro, m0, hhead, ⟨w, hw, hp0⟩, -⟩ := ht j0 (hsub hj0)
  have hj : ∀ j, ∃ m, j ∈ H0 → Passes w e.2 (h j) m j ∧ ∃ salt, T (.root κ b j salt (h j) m) = some (ro j) := by
    intro j
    by_cases hjH : j ∈ H0
    · obtain ⟨bo', li', ro', m, hh, ⟨w', hw', hp⟩, salt, hr⟩ := ht j (hsub hjH)
      have hro : ro = ro' := congrArg (fun x => x.2.2.2) (header_unique hc hb hhead hh)
      rw [hw] at hw'
      cases hw'
      exact ⟨m, fun _ => ⟨hp, salt, by rw [hro]; exact hr⟩⟩
    · exact ⟨0, fun h => absurd h hjH⟩
  choose m hm using hj
  refine ⟨κ, b, cm, bo, li, ro, e.1, w, H0, h, m, hb, hhead, hw, mem_honestSets.2 ⟨fun j hj => hE j (hsub hj), hcard⟩,
    fun j hj => (hm j hj).2, ⟨v, k, hoff0⟩, fun r => ?_⟩
  obtain ⟨vv, coef, hvv⟩ := hp0.1.1 r
  refine ⟨vv, coef, fun j hjH => ?_⟩
  rw [← hvv j, ← (hm j hjH).1.2]
  rfl

/-- **The invariant.** An honest party echoed a deal only with each counted dealer found good; an honest dealer's rows at
an honest party are those of its coins in the table; and the table records what an honest party's good entry for a
corrupt dealer needs (`Took`). -/
def J (s : State G) (T : Table G) : Prop :=
  (∀ κ j d, j ∉ G.C → (s.proc κ j).deal = some d →
      ∀ i ∈ d.counted, ∃ h, (s.proc κ j).got i = some (d.hd i, d.cm i, h, true)) ∧
  (∀ κ j b hd cm h good, j ∉ G.C → b ∉ G.C → (s.proc κ j).got b = some (hd, cm, h, good) →
      ∃ c, T (.coins κ b) = some c ∧ ∀ v k, h.rows v k = Locks.evalRow (c.rows v k) (G.x j)) ∧
  (∀ κ j b hd cm h, j ∉ G.C → b ∈ G.C → (s.proc κ j).got b = some (hd, cm, h, true) → Took T κ b j hd cm h)

theorem J.grows {s : State G} {T T' : Table G} (hJ : J s T) (hg : TabGrows T T') : J s T' := by
  obtain ⟨h1, h2, h3⟩ := hJ
  refine ⟨h1, fun κ j b hd cm h good hj hb e => ?_, fun κ j b hd cm h hj hb e => (h3 κ j b hd cm h hj hb e).grows hg⟩
  obtain ⟨c, hc, hr⟩ := h2 κ j b hd cm h good hj hb e
  exact ⟨c, hg _ _ hc, hr⟩

/-- A state that keeps every deal and every entry taken. -/
structure Keeps (s s' : State G) : Prop where
  proc : ∀ κ j, (s'.proc κ j).deal = (s.proc κ j).deal ∧ (s'.proc κ j).got = (s.proc κ j).got

theorem J.keeps {s s' : State G} {T : Table G} (hJ : J s T) (hk : Keeps s s') : J s' T := by
  obtain ⟨h1, h2, h3⟩ := hJ
  obtain ⟨hp⟩ := hk
  refine ⟨fun κ j d hj e => ?_, fun κ j b hd cm h good hj hb e => ?_, fun κ j b hd cm h hj hb e => ?_⟩
  · rw [(hp κ j).1] at e
    intro i hi
    rw [(hp κ j).2]
    exact h1 κ j d hj e i hi
  · rw [(hp κ j).2] at e
    exact h2 κ j b hd cm h good hj hb e
  · rw [(hp κ j).2] at e
    exact h3 κ j b hd cm h hj hb e

theorem keeps_refl (s : State G) : Keeps s s := ⟨fun _ _ => ⟨rfl, rfl⟩⟩

theorem keeps_put (s : State G) (κ : Fin G.U) (l : Party G) (p : Process G)
    (h1 : p.deal = (s.proc κ l).deal) (h2 : p.got = (s.proc κ l).got) : Keeps s (s.put κ l p) := by
  refine ⟨fun κ' j => ?_⟩
  unfold State.put
  by_cases e : κ' = κ
  · subst e
    by_cases e' : j = l
    · subst e'; simp [h1, h2]
    · simp [update_of_ne e']
  · simp [update_of_ne e]


/-! ## Requests that keep deals and entries -/
theorem leaves_bind {α β : Type} {P : α → Prop} {P' : β → Prop} {p : O G α} {k : α → O G β}
    (hp : Leaves P p) (hk : ∀ a, P a → Leaves P' (k a)) : Leaves P' (p >>= k) := by
  induction p with
  | ret a => exact hk a hp
  | draw d f ih => exact fun b => ih b (hp b)
  | ask x f ih => exact fun r => ih r (hp r)

theorem leaves_any {α : Type} (p : O G α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw d f ih => exact ih
  | ask x f ih => exact ih

theorem leaves_bind_any {α β : Type} {P' : β → Prop} {p : O G α} {k : α → O G β}
    (hk : ∀ a, Leaves P' (k a)) : Leaves P' (p >>= k) := leaves_bind (leaves_any p) fun a _ => hk a

theorem keeps_of {s s' : State G} (h1 : s'.proc = s.proc) : Keeps s s' :=
  ⟨fun κ j => by rw [h1]; exact ⟨rfl, rfl⟩⟩

theorem leaves_ite' {Q : Type} {R : Q → Type} {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {p p' : Prog Q R α}
    (h : Leaves P p) (h' : Leaves P p') : Leaves P (if c then p else p') := by split <;> assumption

theorem act_keeps_deal (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) :
    Leaves (fun r => Keeps s r.2) (act s κ l a .deal) := by
  rw [act.eq_1]
  repeat (first
    | exact keeps_refl _
    | exact keeps_of rfl
    | exact keeps_put _ _ _ _ rfl rfl
    | apply leaves_bind_any
    | split
    | intro _
    | dsimp only)

theorem act_keeps_spares (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) :
    Leaves (fun r => Keeps s r.2) (act s κ l a .spares) := by
  rw [act.eq_5]
  repeat (first
    | exact keeps_refl _
    | exact keeps_of rfl
    | exact keeps_put _ _ _ _ rfl rfl
    | apply leaves_bind_any
    | split
    | intro _
    | dsimp only)

theorem act_keeps_echoPlan (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (π : Plan G) :
    Leaves (fun r => Keeps s r.2) (act s κ l a (.echoPlan π)) := by
  rw [act.eq_6]
  repeat (first
    | exact keeps_refl _
    | exact keeps_of rfl
    | exact keeps_put _ _ _ _ rfl rfl
    | apply leaves_bind_any
    | split
    | intro _
    | dsimp only)

theorem act_keeps_openKeys (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) :
    Leaves (fun r => Keeps s r.2) (act s κ l a .openKeys) := by
  rw [act.eq_7]
  repeat (first
    | exact keeps_refl _
    | exact keeps_of rfl
    | exact keeps_put _ _ _ _ rfl rfl
    | apply leaves_bind_any
    | split
    | intro _
    | dsimp only)

theorem act_keeps_key (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (k : Fin G.K) (ops : Fin G.D → Op) :
    Leaves (fun r => Keeps s r.2) (act s κ l a (.key k ops)) := by
  rw [act.eq_8]
  repeat (first
    | exact keeps_refl _
    | exact keeps_of rfl
    | exact keeps_put _ _ _ _ rfl rfl
    | apply leaves_bind_any
    | split
    | intro _
    | dsimp only)

theorem act_keeps_vouch (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (k : Fin G.K) :
    Leaves (fun r => Keeps s r.2) (act s κ l a (.vouch k)) := by
  rw [act.eq_9]
  repeat (first
    | exact keeps_refl _
    | exact keeps_of rfl
    | exact keeps_put _ _ _ _ rfl rfl
    | apply leaves_bind_any
    | split
    | intro _
    | dsimp only)

theorem act_keeps_openMasters (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) :
    Leaves (fun r => Keeps s r.2) (act s κ l a .openMasters) := by
  rw [act.eq_10]
  repeat (first
    | exact keeps_refl _
    | exact keeps_of rfl
    | exact keeps_put _ _ _ _ rfl rfl
    | apply leaves_bind_any
    | split
    | intro _
    | dsimp only)

theorem act_keeps_table (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (e : Fin G.V → Option (Fin G.V × Vec 6 (ZMod 16))) (ex : Bytes) :
    Leaves (fun r => Keeps s r.2) (act s κ l a (.table e ex)) := by
  rw [act.eq_11]
  repeat (first
    | exact keeps_refl _
    | exact keeps_of rfl
    | exact keeps_put _ _ _ _ rfl rfl
    | apply leaves_bind_any
    | split
    | intro _
    | dsimp only)

theorem act_keeps_columns (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (j : Party G) :
    Leaves (fun r => Keeps s r.2) (act s κ l a (.columns j)) := by
  rw [act.eq_12]
  repeat (first
    | exact keeps_refl _
    | exact keeps_of rfl
    | exact keeps_put _ _ _ _ rfl rfl
    | apply leaves_bind_any
    | split
    | intro _
    | dsimp only)

theorem act_keeps_decode (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (ss : Finset (Party G)) (vs : Party G → Fin G.V → Fin 4 → G.F) :
    Leaves (fun r => Keeps s r.2) (act s κ l a (.decode ss vs)) := by
  rw [act.eq_13]
  split
  · refine leaves_ite' ?_ ?_
    · exact keeps_put _ _ _ _ rfl rfl
    · exact keeps_refl _
  · exact keeps_refl _

theorem act_keeps_notarize (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (v : Fin G.V) (M : Bytes) :
    Leaves (fun r => Keeps s r.2) (act s κ l a (.notarize v M)) := by
  rw [act.eq_14]
  repeat (first
    | exact keeps_refl _
    | exact keeps_of rfl
    | exact keeps_put _ _ _ _ rfl rfl
    | apply leaves_bind_any
    | split
    | intro _
    | dsimp only)

theorem act_keeps_finalize (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (v : Fin G.V) (M : Bytes) (φ : Row G) (ls : Finset (Party G)) (cs : Party G → Fin 32 → Fin 256) :
    Leaves (fun r => Keeps s r.2) (act s κ l a (.finalize v M φ ls cs)) := by
  rw [act.eq_15]
  repeat (first
    | exact keeps_refl _
    | exact keeps_of rfl
    | exact keeps_put _ _ _ _ rfl rfl
    | apply leaves_bind_any
    | split
    | intro _
    | dsimp only)


/-! ## The invariant over the requests -/
theorem leaves_each {α : Type} : ∀ (n : ℕ) {P : Fin n → α → Prop} {f : Fin n → O G α},
    (∀ j, Leaves (P j) (f j)) → Leaves (fun v => ∀ j, P j (v j)) (each n f)
  | 0, P, f, _ => fun j => j.elim0
  | n + 1, P, f, h => by
    simp only [each]
    refine leaves_bind (h 0) fun a ha => leaves_bind (leaves_each n (P := fun j => P j.succ) (fun j => h j.succ))
      fun v hv => ?_
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa using ha
    · simpa using hv i

theorem J_add_got {s : State G} {T : Table G} (hJ : J s T) (κ : Fin G.U) (l i : Party G)
    (hnone : (s.proc κ l).got i = none) (e : (Dig × Scores G) × (Lot G → Dig) × Holding G × Bool)
    (h2 : i ∉ G.C → ∃ c, T (.coins κ i) = some c ∧ ∀ v k, e.2.2.1.rows v k = Locks.evalRow (c.rows v k) (G.x l))
    (h3 : i ∈ G.C → e.2.2.2 = true → Took T κ i l e.1 e.2.1 e.2.2.1) :
    J (s.put κ l { s.proc κ l with got := update (s.proc κ l).got i (some e) }) T := by
  obtain ⟨J1, J2, J3⟩ := hJ
  have hproc : ∀ κ' j, (s.put κ l { s.proc κ l with got := update (s.proc κ l).got i (some e) }).proc κ' j =
      if κ' = κ ∧ j = l then { s.proc κ l with got := update (s.proc κ l).got i (some e) } else s.proc κ' j := by
    intro κ' j
    unfold State.put
    by_cases h1 : κ' = κ
    · subst h1
      by_cases h2 : j = l
      · subst h2; simp
      · simp [update_of_ne h2, h2]
    · simp [update_of_ne h1, h1]
  refine ⟨fun κ' j d hj hd => ?_, fun κ' j b hd cm h good hj hb e' => ?_, fun κ' j b hd cm h hj hb e' => ?_⟩
  · rw [hproc] at hd ⊢
    split_ifs at hd ⊢ with hc
    · obtain ⟨rfl, rfl⟩ := hc
      intro i' hi'
      obtain ⟨h, hh⟩ := J1 κ' j d hj hd i' hi'
      by_cases e2 : i' = i
      · subst e2; rw [hnone] at hh; exact absurd hh (by simp)
      · exact ⟨h, by simp [update_of_ne e2, hh]⟩
    · exact J1 κ' j d hj hd
  · rw [hproc] at e'
    split_ifs at e' with hc
    · obtain ⟨rfl, rfl⟩ := hc
      by_cases e2 : b = i
      · subst e2
        simp only [update_self, Option.some.injEq] at e'
        subst e'
        exact h2 hb
      · simp only [update_of_ne e2] at e'
        exact J2 κ' j b hd cm h good hj hb e'
    · exact J2 κ' j b hd cm h good hj hb e'
  · rw [hproc] at e'
    split_ifs at e' with hc
    · obtain ⟨rfl, rfl⟩ := hc
      by_cases e2 : b = i
      · subst e2
        simp only [update_self, Option.some.injEq] at e'
        subst e'
        exact h3 hb rfl
      · simp only [update_of_ne e2] at e'
        exact J3 κ' j b hd cm h hj hb e'
    · exact J3 κ' j b hd cm h hj hb e'

theorem J_set_deal {s : State G} {T : Table G} (hJ : J s T) (κ : Fin G.U) (l : Party G) (d : Deal G)
    (hd : ∀ i ∈ d.counted, ∃ h, (s.proc κ l).got i = some (d.hd i, d.cm i, h, true)) :
    J (s.put κ l { s.proc κ l with deal := some d }) T := by
  obtain ⟨J1, J2, J3⟩ := hJ
  have hproc : ∀ κ' j, (s.put κ l { s.proc κ l with deal := some d }).proc κ' j =
      if κ' = κ ∧ j = l then { s.proc κ l with deal := some d } else s.proc κ' j := by
    intro κ' j
    unfold State.put
    by_cases h1 : κ' = κ
    · subst h1
      by_cases h2 : j = l
      · subst h2; simp
      · simp [update_of_ne h2, h2]
    · simp [update_of_ne h1, h1]
  refine ⟨fun κ' j d' hj hd' => ?_, fun κ' j b hd' cm h good hj hb e' => ?_, fun κ' j b hd' cm h hj hb e' => ?_⟩
  · rw [hproc] at hd' ⊢
    split_ifs at hd' ⊢ with hc
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [Option.some.injEq] at hd'
      subst hd'
      exact hd
    · exact J1 κ' j d' hj hd'
  · rw [hproc] at e'
    split_ifs at e' with hc
    · obtain ⟨rfl, rfl⟩ := hc; exact J2 κ' j b hd' cm h good hj hb e'
    · exact J2 κ' j b hd' cm h good hj hb e'
  · rw [hproc] at e'
    split_ifs at e' with hc
    · obtain ⟨rfl, rfl⟩ := hc; exact J3 κ' j b hd' cm h hj hb e'
    · exact J3 κ' j b hd' cm h hj hb e'


theorem holding_rows (s : Fin G.U) (i : Party G) (c : Coins G) (j : Party G) :
    Leaves (fun h : Holding G => ∀ v k, h.rows v k = Locks.evalRow (c.rows v k) (G.x j)) (holding s i c j) :=
  leaves_bind_any fun _ => fun _ _ => rfl

theorem act_inv_take (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (i : Party G) (T : Table G)
    (hJ : J s T) : ∀ r ∈ (lawWith (ro Point.law) (act s κ l a (.take i)) T).support, J r.1.2 r.2 := by
  intro r hr
  rw [act.eq_2] at hr
  split at hr
  · rename_i hcond
    obtain ⟨c, T1, hc, hg1, hr⟩ := mem_read_bind hr
    rw [mem_lawWith_seq] at hr
    obtain ⟨r1, hr1, hr⟩ := hr
    rw [mem_lawWith_seq] at hr
    obtain ⟨r2, hr2, hr⟩ := hr
    rw [mem_lawWith_seq] at hr
    obtain ⟨r3, hr3, hr⟩ := hr
    have hrows := lawWith_leaves (leaves_each _ fun j => holding_rows κ i c j) _ r3 hr3
    rw [mem_lawWith_seq] at hr
    obtain ⟨r4, hr4, hr⟩ := hr
    obtain ⟨hd, T5, _, g5, hr⟩ := mem_read_bind hr
    obtain ⟨w, T6, _, g6, hr⟩ := mem_read_bind hr
    rw [mem_lawWith_pure] at hr
    subst hr
    have hgr : TabGrows T1 T6 := grows_trans (lawWith_ro_grows _ _ r1 hr1) (grows_trans (lawWith_ro_grows _ _ r2 hr2)
      (grows_trans (lawWith_ro_grows _ _ r3 hr3) (grows_trans (lawWith_ro_grows _ _ r4 hr4) (grows_trans g5 g6))))
    exact J_add_got (J.grows hJ (grows_trans hg1 hgr)) κ l i hcond.2.2 _ (fun _ => ⟨c, hgr _ _ hc, hrows l⟩)
      (fun hi => absurd hi hcond.1)
  · rw [mem_lawWith_pure] at hr
    subst hr
    exact hJ

theorem act_inv_give (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (i : Party G) (T : Table G)
    (hJ : J s T) : ∀ r ∈ (lawWith (ro Point.law) (act s κ l a (.give i)) T).support, J r.1.2 r.2 := by
  intro r hr
  rw [act.eq_3] at hr
  split at hr
  · rename_i sub _
    split at hr
    · rename_i hcond
      obtain ⟨hd, T1, h1, g1, hr⟩ := mem_read_bind hr
      obtain ⟨w, T2, h2, g2, hr⟩ := mem_read_bind hr
      rw [mem_lawWith_seq] at hr
      obtain ⟨r3, hr3, hr⟩ := hr
      unfold rootOf at hr3
      obtain ⟨salt, T4, h4, g4, hr3⟩ := mem_read_bind hr3
      rw [read, lawWith_call] at hr3
      have h5 : r3.2 (.root κ i l salt (sub.held l) (sub.masks l)) = some r3.1 := by
        rw [(mem_ro Point.law hr3).1, update_self]
      have g5 := ro_grows (.root κ i l salt (sub.held l) (sub.masks l)) T4 r3 hr3
      rw [mem_lawWith_pure] at hr
      subst hr
      refine J_add_got (J.grows hJ (grows_trans g1 (grows_trans g2 (grows_trans g4 g5)))) κ l i hcond.2 _
        (fun hi => absurd hcond.1 hi) (fun _ hgood => ?_)
      simp only [decide_eq_true_eq] at hgood
      exact ⟨sub.bodies, (sub.listed, sub.extra), sub.roots, sub.masks l, (grows_trans g2 (grows_trans g4 g5)) _ _ h1,
        ⟨w, (grows_trans g4 g5) _ _ h2, hgood.2⟩, salt, h5.trans (congrArg some hgood.1)⟩
    · rw [mem_lawWith_pure] at hr
      subst hr
      exact hJ
  · rw [mem_lawWith_pure] at hr
    subst hr
    exact hJ

theorem act_inv_echoDeal (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (d : Deal G) (T : Table G)
    (hJ : J s T) : ∀ r ∈ (lawWith (ro Point.law) (act s κ l a (.echoDeal d)) T).support, J r.1.2 r.2 := by
  intro r hr
  rw [act.eq_4, mem_lawWith_pure] at hr
  subst hr
  split
  · rename_i hcond
    exact J_set_deal hJ κ l d hcond.2.2
  · exact hJ


theorem keeps_case {s : State G} {κ : Fin G.U} {l : Party G} {a : Rho × Mat} {x : Ask G} {T : Table G} (hJ : J s T)
    (hk : Leaves (fun r => Keeps s r.2) (act s κ l a x)) :
    ∀ r ∈ (lawWith (ro Point.law) (act s κ l a x) T).support, J r.1.2 r.2 :=
  fun r hr => J.keeps (J.grows hJ (lawWith_ro_grows _ T r hr)) (lawWith_leaves hk T r hr)

theorem act_inv (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (x : Ask G) (T : Table G) (hJ : J s T) :
    ∀ r ∈ (lawWith (ro Point.law) (act s κ l a x) T).support, J r.1.2 r.2 := by
  have keeps_case := fun {x : Ask G} (hk : Leaves (fun r => Keeps s r.2) (act s κ l a x)) =>
    keeps_case (T := T) hJ hk
  cases x with
  | take i => exact act_inv_take s κ l a i T hJ
  | give i => exact act_inv_give s κ l a i T hJ
  | echoDeal d => exact act_inv_echoDeal s κ l a d T hJ
  | deal => exact keeps_case (act_keeps_deal s κ l a)
  | spares => exact keeps_case (act_keeps_spares s κ l a)
  | echoPlan π => exact keeps_case (act_keeps_echoPlan s κ l a π)
  | openKeys => exact keeps_case (act_keeps_openKeys s κ l a)
  | key k ops => exact keeps_case (act_keeps_key s κ l a k ops)
  | vouch k => exact keeps_case (act_keeps_vouch s κ l a k)
  | openMasters => exact keeps_case (act_keeps_openMasters s κ l a)
  | table e ex => exact keeps_case (act_keeps_table s κ l a e ex)
  | columns j => exact keeps_case (act_keeps_columns s κ l a j)
  | decode ss vs => exact keeps_case (act_keeps_decode s κ l a ss vs)
  | notarize v M => exact keeps_case (act_keeps_notarize s κ l a v M)
  | finalize v M φ ls cs => exact keeps_case (act_keeps_finalize s κ l a v M φ ls cs)

theorem leaves_all' {Q : Type} {R : Q → Type} {α : Type} {P : α → Prop} (h : ∀ a, P a) (p : Prog Q R α) :
    Leaves P p := by
  induction p with
  | ret a => exact h a
  | draw d f ih => exact ih
  | ask x f ih => exact ih

theorem leaves_map' {Q : Type} {R : Q → Type} {α β : Type} {P : β → Prop} {f : α → β} {p : Prog Q R α}
    (hp : Leaves (fun a => P (f a)) p) : Leaves P (f <$> p) := by
  induction p with
  | ret a => exact hp
  | draw d g ih => exact fun b => ih b (hp b)
  | ask x g ih => exact fun r => ih r (hp r)

/-! ## The invariant over the game -/
variable (sk : Party G → G.Γ.SK)
/-- The game's host for the calls of the served program: each call answered by the oracles. -/
def gHost : (y : Point G ⊕ Party G × Bytes) → Table G → PMF (Below G y × Table G) :=
  fun y T => lawWith (ro Point.law) (below sk y) T

theorem gHost_grows {α : Type} (p : Prog (Point G ⊕ Party G × Bytes) (Below G) α) (T : Table G) :
    ∀ r ∈ (lawWith (gHost sk) p T).support, TabGrows T r.2 :=
  lawWith_inv (Inv := fun T' => TabGrows T T') (fun y T' hT' r hr => grows_trans hT' (lawWith_ro_grows _ T' r hr)) p
    (grows_refl T)

theorem via_inl_eq {α : Type} (p : O G α) (T : Table G) :
    lawWith (gHost sk) (p.via fun y => (call (Sum.inl y) : Prog (Point G ⊕ Party G × Bytes) (Below G) _)) T =
      lawWith (ro Point.law) p T := by
  rw [lawWith_via]
  congr 1
  funext y T'
  simp only [gHost, below, read, lawWith_call]

theorem host_inv (a : Rho × Mat) (x : Move G) (s : State G) (T : Table G) (hJ : J s T) :
    ∀ r ∈ (lawWith (gHost sk) (host a x s) T).support, J r.1.2 r.2 := by
  intro r hr
  have hg := gHost_grows sk _ T r hr
  cases x with
  | call z =>
    have hs : Leaves (fun r => r.2 = s) (host a (.call z) s) := by
      cases z <;> simp only [host] <;>
        first
        | exact rfl
        | (apply leaves_map'; exact leaves_all' (fun _ => rfl) _)
        | (apply leaves_ite' <;> first | exact rfl | (apply leaves_map'; exact leaves_all' (fun _ => rfl) _))
    rw [lawWith_leaves hs T r hr]
    exact J.grows hJ hg
  | submit κ i sub =>
    simp only [host, mem_lawWith_pure] at hr
    subst hr
    split
    · exact J.keeps hJ (keeps_of rfl)
    · exact hJ
  | ask κ l x =>
    simp only [host] at hr
    split at hr
    · rw [mem_lawWith_pure] at hr; subst hr; exact hJ
    · rw [via_inl_eq] at hr
      exact act_inv s κ l a x T hJ r hr
  | sign i m =>
    have hs : Leaves (fun r => r.2 = s) (host a (.sign i m) s) := by
      simp only [host]
      apply leaves_ite' <;> first | exact rfl | (apply leaves_map'; exact leaves_all' (fun _ => rfl) _)
    rw [lawWith_leaves hs T r hr]
    exact J.grows hJ hg


theorem J_empty (T : Table G) : J (State.empty : State G) T := by
  refine ⟨fun κ j d _ h => ?_, fun κ j b hd cm h good _ _ e => ?_, fun κ j b hd cm h _ _ e => ?_⟩ <;>
    simp [State.empty, Process.empty] at *

/-- **At the end of each run** the invariant holds between the final state and the final table. -/
theorem game_J (𝒜 : Adversary G) :
    ∀ r ∈ (lawWith (ro Point.law) (game 𝒜) (fun _ => none)).support, J r.1.s r.2 := by
  intro r hr
  unfold game at hr
  rw [mem_lawWith_seq] at hr
  obtain ⟨r0, -, hr⟩ := hr
  unfold play at hr
  rw [mem_lawWith_seq] at hr
  obtain ⟨r1, -, hr⟩ := hr
  rw [mem_lawWith_seq] at hr
  obtain ⟨r2, hr2, hr⟩ := hr
  rw [mem_lawWith_seq] at hr
  obtain ⟨r3, hr3, hr⟩ := hr
  rw [mem_lawWith_pure] at hr
  subst hr
  have hJ2 : J r2.1.2 r2.2 := by
    rw [lawWith_via] at hr2
    exact lawWith_serve_inv (Inv := J) (fun x s T hJ r hr => host_inv (fun i => (r1.1 i).2) r0.1 x s T hJ r hr) _
      (J_empty _) r2 hr2
  exact J.grows hJ2 (lawWith_ro_grows _ _ r3 hr3)

theorem base_sub (d : Deal G) : d.base ⊆ d.counted := fun i hi => (Finset.mem_filter.1 hi).1

/-- **False rows of a corrupt base dealer leave a bad or colliding table**, in any state in which echoers found each counted
dealer good and the table records what their good entries for corrupt dealers need. -/
theorem falseRows_corrupt (hG : G.Valid) {s : State G} {T : Table G}
    (J1 : ∀ κ j d, j ∉ G.C → (s.proc κ j).deal = some d →
      ∀ i ∈ d.counted, ∃ h, (s.proc κ j).got i = some (d.hd i, d.cm i, h, true))
    (J3 : ∀ κ j b hd cm h, j ∉ G.C → b ∈ G.C → (s.proc κ j).got b = some (hd, cm, h, true) → Took T κ b j hd cm h)
    {κ : Fin G.U} {d : Deal G} {b : Party G} (hb : b ∈ d.base) (hbC : b ∈ G.C) {v : Fin G.V} {k : Fin 4}
    (hfalse : ¬ ∃ p : Row G, ∀ j ∈ s.echoers κ d, (s.proc κ j).pt b v k = Locks.evalRow p (G.x j)) :
    Bad T ∨ Coll T := by
  have hE : ∀ j ∈ s.echoers κ d, j ∉ G.C ∧ (s.proc κ j).deal = some d := fun j hj => by
    simpa [State.echoers] using hj
  have hgot : ∀ j ∈ s.echoers κ d, ∃ h, (s.proc κ j).got b = some (d.hd b, d.cm b, h, true) :=
    fun j hj => J1 κ j d (hE j hj).1 (hE j hj).2 b (base_sub d hb)
  choose! h hh using hgot
  refine took_bad hG hbC (fun j hj => (hE j hj).1) (h := h)
    (fun j hj => J3 κ j b _ _ _ (hE j hj).1 hbC (hh j hj)) (v := v) (k := k) fun ⟨p, hp⟩ => hfalse ⟨p, fun j hj => ?_⟩
  rw [← hp j hj]
  simp [Process.pt, hh j hj]

/-- **False rows leave a bad or colliding table.** -/
theorem falseRows_bad (hG : G.Valid) (e : Ending G) (T : Table G) (hJ : J e.s T) (hF : e.FalseRows) :
    Bad T ∨ Coll T := by
  obtain ⟨J1, J2, J3⟩ := hJ
  obtain ⟨κ, l, d, -, b, hb, v, k, hfalse⟩ := hF
  by_cases hbC : b ∈ G.C
  · exact falseRows_corrupt hG J1 J3 hb hbC hfalse
  · exfalso
    have hE : ∀ j ∈ e.s.echoers κ d, j ∉ G.C ∧ (e.s.proc κ j).deal = some d := fun j hj => by
      simpa [State.echoers] using hj
    have hgot : ∀ j ∈ e.s.echoers κ d, ∃ h, (e.s.proc κ j).got b = some (d.hd b, d.cm b, h, true) :=
      fun j hj => J1 κ j d (hE j hj).1 (hE j hj).2 b (base_sub d hb)
    have hempty : (e.s.echoers κ d).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact hfalse ⟨0, by simp [hne]⟩
    obtain ⟨j0, hj0⟩ := hempty
    obtain ⟨h0, hg0⟩ := hgot j0 hj0
    apply hfalse
    obtain ⟨c, hc, -⟩ := J2 κ j0 b _ _ h0 true (hE j0 hj0).1 hbC hg0
    refine ⟨c.rows v k, fun j hjE => ?_⟩
    obtain ⟨h, hg⟩ := hgot j hjE
    obtain ⟨c', hc', hrows⟩ := J2 κ j b _ _ h true (hE j hjE).1 hbC hg
    rw [hc] at hc'
    cases hc'
    simp [Process.pt, hg, hrows]

/-- **Rows are consistent.** -/
theorem rowsConsistent : RowsConsistent := by
  intro G hG 𝒜 Q hQ
  have hcalls : Law.Calls marked (game 𝒜) (3 * Q) := (game_calls 𝒜 Q hQ).law
  have hmean := mean_psi_le hG (3 * Q) (game 𝒜) hcalls
  have key : lazy Point.law (Ending.FalseRows <$> game 𝒜) (fun _ => none) True ≤
      ((3 * Q : ℕ) : ℝ≥0∞) * delta G (3 * Q) := by
    rw [← mean_ind_true (lazy Point.law (Ending.FalseRows <$> game 𝒜) (fun _ => none)), lazy_eq_lawWith, mean_map]
    show mean (lawWith (ro Point.law) (Ending.FalseRows <$> game 𝒜) (fun _ => none)) (fun a => ind a.1) ≤ _
    rw [mean_lawWith_map]
    refine le_trans (mean_mono _ fun r hr => ?_) hmean
    unfold Psi
    exact ind_mono fun hF => falseRows_bad hG r.1 r.2 (game_J 𝒜 r hr) hF
  have hq : (Common.q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show Common.q ≠ 0 by decide)
  have h2q : (2 / (Common.q : ℝ≥0∞)) ≠ ⊤ := ENNReal.div_ne_top (by simp) hq
  have hfin : ((3 * Q : ℕ) : ℝ≥0∞) * delta G (3 * Q) ≠ ⊤ := by
    unfold delta
    refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top
      (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top h2q), ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp)⟩)
  unfold chance
  refine (ENNReal.toReal_mono hfin key).trans (le_of_eq ?_)
  unfold delta
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top h2q))
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp)), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_pow]
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  push_cast
  ring

end Freshet.Dealing
