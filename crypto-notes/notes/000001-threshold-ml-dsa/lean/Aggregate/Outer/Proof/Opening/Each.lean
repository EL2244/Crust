import Aggregate.Outer.Proof.Opening.Complete
import Aggregate.Outer.Proof.Opening.Main
import Aggregate.Outer.Statement.OpeningByRuns
open Compressed

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop

namespace Each

section Frame
variable {S T : Type} {R : S → Prop}

@[simp] theorem doomedBy_none (ks : List ℚ) : DoomedBy R ks (Prot.done none) := trivial

theorem doomedBy_send {ks : List ℚ} {M : Type} {k : M → Prot S} :
    DoomedBy R ks (send M k) ↔ ∀ m, DoomedBy R ks (k m) := Iff.rfl

theorem doomedBy_check {ks : List ℚ} {b : Prop} [Decidable b] {k : Prot S} :
    DoomedBy R ks (check b k) ↔ (b → DoomedBy R ks k) := by
  unfold check; split <;> simp_all

theorem doomedBy_chal_of_bad {κ : ℚ} {ks : List ℚ} {C : Type} {μ : PMF C} {k : C → Prot S}
    (B : Set C) (hB : Pr μ B ≤ ENNReal.ofReal κ) (h : ∀ c, c ∉ B → DoomedBy R ks (k c)) :
    DoomedBy R (κ :: ks) (chal C μ k) :=
  le_trans (MeasureTheory.measure_mono fun c hc => by by_contra hn; exact hc (h c hn)) hB

theorem DoomedBy.bind {R' : T → Prop} {q : S → Prot T} {ks₂ : List ℚ}
    (hq : ∀ s, ¬ R s → DoomedBy R' ks₂ (q s)) :
    ∀ {p : Prot S} {ks₁ : List ℚ}, DoomedBy R ks₁ p → DoomedBy R' (ks₁ ++ ks₂) (p.bind q)
  | .done none, _, _ => trivial
  | .done (some s), ks₁, h => by
      obtain ⟨rfl, hs⟩ := h
      exact hq s hs
  | .send _ _, _, h => fun m => DoomedBy.bind hq (h m)
  | .chal _ _ _, [], h => h.elim
  | .chal _ _ _, _ :: _, h => doomedBy_chal_of_bad _ h fun _ hc => DoomedBy.bind hq (not_not.mp hc)

theorem doomedBy_draw_of {κ : ℚ} {ks : List ℚ} {C : Type} [Fintype C] [Nonempty C]
    {k : C → Prot S} (B : Set C) (hB : chance B ≤ κ) (h : ∀ c, c ∉ B → DoomedBy R ks (k c)) :
    DoomedBy R (κ :: ks) (draw C k) := by
  unfold draw
  refine doomedBy_chal_of_bad B ?_ h
  rw [Pr_uniform_eq_chance]
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hB)

theorem doomedBy_ground_of {κ : ℚ} {ks : List ℚ} {C : Type} [Fintype C] [Nonempty C]
    {k : C → Prot S} {gv : ℕ} (hg : gv % 64 ≤ 56) (B : Set C) {x : ℚ} (hB : chance B ≤ x)
    (hx : x * pass gv ≤ κ) (h : ∀ c, c ∉ B → DoomedBy R ks (k c)) :
    DoomedBy R (κ :: ks) (ground gv C k) := by
  unfold ground
  refine doomedBy_draw_of
    {c : Fin (2 ^ 64) × C | c.1 ∈ {w : Fin (2 ^ 64) | passes gv w} ∧ c.2 ∈ B} ?_ ?_
  · rw [OpFrame.chance_prod_mem, chance_passes hg]
    have hp : 0 ≤ pass gv := by unfold pass; positivity
    calc pass gv * chance B ≤ pass gv * x := mul_le_mul_of_nonneg_left hB hp
      _ = x * pass gv := mul_comm _ _
      _ ≤ κ := hx
  · rintro ⟨w, c⟩ hc
    rw [doomedBy_check]
    intro hw
    exact h c fun hcB => hc ⟨hw, hcB⟩

theorem doomedBy_false_of_rounds : ∀ {p : Prot S} {ks : List ℚ},
    Rounds p ks.length → DoomedBy (fun _ => False) ks p
  | .done none, _, _ => trivial
  | .done (some _), ks, h => ⟨List.length_eq_zero_iff.mp h, not_false⟩
  | .send _ _, _, h => fun m => doomedBy_false_of_rounds (h m)
  | .chal _ _ _, [], h => absurd h.1 (lt_irrefl 0)
  | .chal _ _ _, _ :: ks, h => doomedBy_chal_of_bad ∅ (by simp [Pr]) fun c _ =>
      doomedBy_false_of_rounds (ks := ks) (by simpa using h.2 c)

theorem doomedBy_of_doomed {κ : ℚ} : ∀ {p : Prot S} {m : ℕ},
    Doomed (ENNReal.ofReal κ) R p → Rounds p m → DoomedBy R (List.replicate m κ) p
  | .done none, _, _, _ => trivial
  | .done (some _), m, h, hm => by
      simp only [Rounds] at hm
      subst hm
      exact ⟨rfl, h⟩
  | .send _ _, _, h, hm => fun x => doomedBy_of_doomed (h x) (hm x)
  | .chal _ _ k, m, h, hm => by
      obtain ⟨hpos, hk⟩ := hm
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      refine doomedBy_chal_of_bad {c | ¬ Doomed (ENNReal.ofReal κ) R (k c)} h fun c hc => ?_
      exact doomedBy_of_doomed (not_not.mp hc) (by simpa using hk c)

theorem doomed_of_doomedBy {κ : ℚ} : ∀ {p : Prot S} {ks : List ℚ},
    DoomedBy R ks p → (∀ x ∈ ks, x ≤ κ) → Doomed (ENNReal.ofReal κ) R p
  | .done none, _, _, _ => trivial
  | .done (some _), _, h, _ => h.2
  | .send _ _, _, h, hk => fun x => doomed_of_doomedBy (h x) hk
  | .chal _ _ _, [], h, _ => h.elim
  | .chal _ _ _, a :: ks, h, hk => by
      refine doomed_chal_of_bad _ (le_trans h (ENNReal.ofReal_le_ofReal ?_)) fun c hc =>
        doomed_of_doomedBy (not_not.mp hc) fun x hx => hk x (List.mem_cons_of_mem _ hx)
      exact_mod_cast hk a List.mem_cons_self

theorem doomedBy_bridge : DoomedByBridgeStmt := fun _ _ _ _ _ _ =>
  ⟨fun h hm => doomedBy_of_doomed h hm, fun h hk => doomed_of_doomedBy h hk⟩

theorem SurvBy.bind {R' : T → Prop} {q : S → Prot T} {ks₂ : List ℚ}
    (hq : ∀ s, R s → SurvBy R' ks₂ (q s)) :
    ∀ {p : Prot S} {ks₁ : List ℚ}, SurvBy R ks₁ p → SurvBy R' (ks₁ ++ ks₂) (p.bind q)
  | .done none, _, h => h.elim
  | .done (some s), ks₁, h => by
      obtain ⟨rfl, hs⟩ := h
      exact hq s hs
  | .send _ _, _, ⟨m, h⟩ => ⟨m, SurvBy.bind hq h⟩
  | .chal _ _ _, [], h => h.elim
  | .chal _ _ _, _ :: _, h => le_trans h (MeasureTheory.measure_mono fun _ hc => SurvBy.bind hq hc)

theorem survBy_check {ks : List ℚ} {b : Prop} [Decidable b] {k : Prot S} (hb : b)
    (h : SurvBy R ks k) : SurvBy R ks (check b k) := by
  unfold check; rwa [if_pos hb]

theorem survBy_draw {δ : ℚ} {ks : List ℚ} {C : Type} [Fintype C] [Nonempty C] {k : C → Prot S}
    (G : Set C) (hG : δ ≤ chance G) (h : ∀ c ∈ G, SurvBy R ks (k c)) :
    SurvBy R (δ :: ks) (draw C k) := by
  show ENNReal.ofReal δ ≤ Pr (PMF.uniformOfFintype C) {c | SurvBy R ks (k c)}
  have h1 : ENNReal.ofReal δ ≤ Pr (PMF.uniformOfFintype C) G := by
    rw [Pr_uniform_eq_chance]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hG)
  exact le_trans h1 (MeasureTheory.measure_mono fun c hc => h c hc)

theorem survBy_ground {δ : ℚ} {ks : List ℚ} {C : Type} [Fintype C] [Nonempty C] {k : C → Prot S}
    {gv : ℕ} (hg : gv % 64 ≤ 56) (G : Set C) (hG : δ ≤ pass gv * chance G)
    (h : ∀ c ∈ G, SurvBy R ks (k c)) : SurvBy R (δ :: ks) (ground gv C k) := by
  unfold ground
  refine survBy_draw {d : Fin (2 ^ 64) × C | d.1 ∈ {w : Fin (2 ^ 64) | passes gv w} ∧ d.2 ∈ G}
    ?_ ?_
  · rw [OpFrame.chance_prod_mem, chance_passes hg]; exact hG
  · rintro ⟨w, c⟩ ⟨hw, hc⟩
    exact survBy_check hw (h c hc)

end Frame

section Sound

variable {E : Type} [Field E] [Fintype E] [CharP E 2] {nz n : ℕ} {κ : ℚ} {l : Lv} {cm : ℕ → E}
  {om0 : (ℕ → E) → E} {f : ℕ → ℕ → E}

theorem folds_by (hnz : 2 ≤ nz) (hA : Affine om0) (hok : l.Ok (Fintype.card E) nz n κ)
    (hcm : Set.InjOn cm (Set.Iio (2 ^ 27))) :
    ∀ (c : ℕ) (st : St E nz), c + 1 ≤ l.k → InvF cm om0 n l f c st →
      DoomedBy (fun s => ¬ InvM cm om0 n l f 0 s) (linesFolds (Fintype.card E) nz n l c)
        (folds c st) := by
  intro c
  induction c with
  | zero =>
    intro st hc hF
    simp only [folds, linesFolds]
    intro m
    refine doomedBy_ground_of powG_small.2.2
      {d : E × E | d.1 ≠ 1 ∧ ∃ next, ¬ InvM cm om0 n l f 0 (st.fold 0 m d.1 d.2 next)}
      (round_fold hA hok hcm hc hF m) (le_of_eq (by simp [lineFold])) ?_
    intro d hd
    rw [doomedBy_check]
    intro hr
    refine ⟨rfl, fun hnot => hd ⟨hr, st.pt, hnot⟩⟩
  | succ c ih =>
    intro st hc hF
    simp only [folds, linesFolds]
    intro m
    let U : Set (E × E) :=
      {d | d.1 ≠ 1 ∧ ∃ next, ¬ InvM cm om0 n l f (c + 1) (st.fold (c + 1) m d.1 d.2 next)}
    let V : E × E → Set (Fin nz → E × E) := fun d => {pt | ¬ GoodAt cm n l f c (d :: st.cf) pt}
    have hU : chance U ≤ _ := round_fold hA hok hcm hc hF m
    have hB := chance_fst_or_snd_le U V hU
      (OpFold.pointsLine_nonneg (OpFold.bigK_lt hok))
      (fun d _ => round_points (f := f) hnz hok hcm c (d :: st.cf))
    refine doomedBy_ground_of powG_small.2.2 {d | d.1 ∈ U ∨ d.2 ∈ V d.1} hB
      (le_of_eq (by simp [lineFold, Lv.rows, Lv.deg])) ?_
    rintro ⟨⟨r, β⟩, next⟩ hd
    simp only [Set.mem_setOf_eq, not_or, U, V, not_and, not_exists, not_not] at hd
    obtain ⟨hdU, hdV⟩ := hd
    rw [doomedBy_check]
    rintro ⟨hr, hnext⟩
    intro hv
    refine doomedBy_ground_of powG_small.1 _ (round_merge (hdU hr next) hdV hnext hv)
      (le_of_eq (by rw [lineMerge, one_div_mul_eq_div])) ?_
    intro η hη
    simp only [Set.mem_setOf_eq, not_not] at hη
    exact ih _ (by omega) hη

theorem final_by (hA : Affine om0) {G : ℕ → E} :
    ∀ (i : ℕ) (st : St E nz), i ≤ n → InvE om0 n G i st →
      DoomedBy (fun _ => True) (List.replicate i (lineFinal (Fintype.card E)))
        (final om0 n G i st) := by
  intro i
  induction i with
  | zero =>
    intro st _ hE
    simp only [final]
    rw [doomedBy_check]
    intro hcheck
    exfalso
    apply hE
    rw [tableValue_last, ← hcheck]
    unfold wfun gcur
    simp
  | succ i ih =>
    intro st hi hE
    simp only [final, List.replicate_succ]
    intro m
    exact doomedBy_ground_of powG_small.2.1 _ (round_final hA hi hE m) le_rfl
      fun r hr => ih _ (by omega) (not_not.1 hr)

theorem levels_by (hnz : 2 ≤ nz) (hA : Affine om0) (hcm : Set.InjOn cm (Set.Iio (2 ^ 27))) :
    ∀ (rest : List Lv) (l : Lv) (before : ℕ) (f : ℕ → ℕ → E) (st : St E nz),
      levelsOk (Fintype.card E) nz κ before (l :: rest) →
      InvF cm om0 (before - l.k) l f (l.k - 1) st →
      DoomedBy (fun _ => True) (linesLevels (Fintype.card E) nz before (l :: rest))
        (levels cm om0 before (l :: rest) f st) := by
  intro rest
  induction rest with
  | nil =>
    intro l before f st hlev hF
    obtain ⟨-, hok, -⟩ := hlev
    obtain ⟨hk1, hg, -, -⟩ := OpMain.ok_parts hok
    simp only [levels, linesLevels]
    refine DoomedBy.bind (R := fun s => ¬ InvM cm om0 (before - l.k) l f 0 s) ?_
      (folds_by hnz hA hok hcm (l.k - 1) st (by omega) hF)
    intro s hs
    have hM : InvM cm om0 (before - l.k) l f 0 s := not_not.mp hs
    refine doomedBy_send.2 fun Go => ?_
    refine doomedBy_ground_of hg {d | RowsOk cm (before - l.k) l f s.cf Go.1 Go.2 d.1 ∧
      ¬ InvE om0 (before - l.k) Go.1 (before - l.k) ((s.merge d.2).close (before - l.k) l.k Go.2)}
      (round_last hok hM Go.1 Go.2) le_rfl ?_
    intro d hd
    rw [doomedBy_check]
    intro hrows
    have hE : InvE om0 (before - l.k) Go.1 (before - l.k)
        ((s.merge d.2).close (before - l.k) l.k Go.2) := by
      by_contra h
      exact hd ⟨hrows, h⟩
    exact final_by hA (before - l.k) _ le_rfl hE
  | cons l' rest' ih =>
    intro l before f st hlev hF
    obtain ⟨-, hok, hlev'⟩ := hlev
    obtain ⟨hk1, hg, -, -⟩ := OpMain.ok_parts hok
    have hnext := hlev'
    obtain ⟨hkb', hok', -⟩ := hlev'
    obtain ⟨hk1', -, -, -⟩ := OpMain.ok_parts hok'
    have hn' : before - l.k - l'.k + l'.k = before - l.k := by omega
    have hc' : l'.k - 1 + 1 = l'.k := by omega
    simp only [levels, linesLevels]
    refine DoomedBy.bind (R := fun s => ¬ InvM cm om0 (before - l.k) l f 0 s) ?_
      (folds_by hnz hA hok hcm (l.k - 1) st (by omega) hF)
    intro s hs
    have hM : InvM cm om0 (before - l.k) l f 0 s := not_not.mp hs
    refine doomedBy_send.2 fun go => ?_
    refine doomedBy_draw_of {pt | ¬ GoodAt cm (before - l.k - l'.k) l' go.1 (l'.k - 1) [] pt}
      (round_points hnz hok' hcm (l'.k - 1) []) ?_
    intro pt hpt
    have hgood : GoodAt cm (before - l.k - l'.k) l' go.1 (l'.k - 1) [] pt := not_not.mp hpt
    rw [doomedBy_check]
    intro hd
    refine doomedBy_send.2 fun hv => ?_
    refine doomedBy_ground_of hg {d | ¬ InvF cm om0 (before - l.k - l'.k) l' go.1 (l'.k - 1)
      (s.next cm (before - l.k) l f go.2 pt hv d.1 d.2.1 d.2.2)}
      (round_index (l' := l') (n' := before - l.k - l'.k) (c := l'.k - 1) hok hM hn' hc'
        go.1 go.2 hgood hd hv) le_rfl ?_
    intro d hdn
    exact ih l' (before - l.k) go.1 _ hnext (not_not.mp hdn)

end Sound

theorem linesFolds_mem {q nz n : ℕ} {l : Lv} : ∀ c, c + 1 ≤ l.k →
    ∀ x ∈ linesFolds q nz n l c, x ∈ l.lines q nz n
  | 0, hc, x, hx => by
      rw [linesFolds, List.mem_singleton] at hx
      rw [hx, lines_parts]
      exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hc))
  | c + 1, hc, x, hx => by
      rw [linesFolds, List.mem_cons, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · rw [lines_parts]
        exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hc))
      · rw [lines_parts]; simp
      · exact linesFolds_mem c (by omega) x hx

theorem linesLevels_le {q nz : ℕ} {κ : ℚ} : ∀ (ls : List Lv) (before : ℕ),
    levelsOk q nz κ before ls → ∀ x ∈ linesLevels q nz before ls, x ≤ κ
  | [], _, _, _, hx => by simp [linesLevels] at hx
  | [l], before, ⟨_, hok, hfin⟩, x, hx => by
      have h1 : 1 ≤ l.k := hok.1
      rw [linesLevels, List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact OpFold.lines_le hok x (linesFolds_mem _ (by omega) x hx)
      · exact OpFold.lines_le hok _ (by rw [lines_parts]; simp)
      · rw [List.eq_of_mem_replicate hx]; exact hfin
  | l :: l' :: rest, before, ⟨_, hok, hrest⟩, x, hx => by
      have h1 : 1 ≤ l.k := hok.1
      rw [linesLevels, List.mem_append, List.mem_cons, List.mem_cons] at hx
      rcases hx with hx | rfl | rfl | hx
      · exact OpFold.lines_le hok x (linesFolds_mem _ (by omega) x hx)
      · exact OpFold.lines_le hrest.2.1 _ (by rw [lines_parts]; simp)
      · exact OpFold.lines_le hok _ (by rw [lines_parts]; simp)
      · exact linesLevels_le (l' :: rest) _ hrest x hx

theorem linesCheck_le {q nz : ℕ} {κ : ℚ} {kd : Kind} {fl : List ℚ}
    (hok : levelsOk q nz κ kd.mu kd.levels) (hfl : ∀ x ∈ fl, x ≤ κ) :
    ∀ x ∈ linesCheck q nz kd fl, x ≤ κ := by
  intro x hx
  unfold linesCheck at hx
  split at hx
  · exact hfl x hx
  · rename_i l rest hl
    rw [List.cons_append, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · rw [hl] at hok
      exact OpFold.lines_le hok.2.1 _ (by rw [lines_parts]; simp)
    · exact hfl x hx
    · exact linesLevels_le _ _ hok x hx

section Survive

open Aggregate.Iop.Complete

variable {E : Type} [Field E] {nz n : ℕ} {l : Lv} {cm : ℕ → E} {om0 : (ℕ → E) → E}
  {f : ℕ → ℕ → E} {b : Prop}

def TrackF (b : Prop) (cm : ℕ → E) (om0 : (ℕ → E) → E) (n : ℕ) (l : Lv) (f : ℕ → ℕ → E) (c : ℕ)
    (st : St E nz) : Prop :=
  ∃ v, HonF cm om0 n l f c { st with claim := v } ∧ (b → v = st.claim)

def TrackM (b : Prop) (cm : ℕ → E) (om0 : (ℕ → E) → E) (n : ℕ) (l : Lv) (f : ℕ → ℕ → E) (c : ℕ)
    (st : St E nz) : Prop :=
  ∃ v, HonM cm om0 n l f c { st with claim := v } ∧ (b → v = st.claim)

def lastN : ℕ → List Lv → ℕ
  | before, [] => before
  | before, l :: rest => lastN (before - l.k) rest

def genLevels (q nz : ℕ) (fin : List ℚ) : List Lv → List ℚ
  | [] => []
  | [l] => honestFolds q nz (l.k - 1) ++ pass l.gq :: fin
  | l :: l' :: rest => honestFolds q nz (l.k - 1) ++
      honestPoints q nz :: pass l.gq :: genLevels q nz fin (l' :: rest)

theorem honestLevels_eq (q nz : ℕ) : ∀ (ls : List Lv) (before : ℕ), honestLevels q nz before ls =
    genLevels q nz (List.replicate (lastN before ls) (pass (powG 2))) ls
  | [], _ => rfl
  | [_], _ => rfl
  | l :: l' :: rest, before => by
      rw [honestLevels, genLevels, honestLevels_eq q nz (l' :: rest)]
      rfl

variable [CharP E 2]

theorem track_fold (hA : Affine om0) {c : ℕ} (hc : c + 1 ≤ l.k) {st : St E nz}
    (h : TrackF b cm om0 n l f c st) :
    ∃ m, ∀ r β next, r ≠ 1 → TrackM b cm om0 n l f c (st.fold c m r β next) := by
  obtain ⟨v, h, hb⟩ := h
  obtain ⟨m, hm⟩ := fold_step hA hc h
  exact ⟨m, fun r β next hr => ⟨newClaim v m.1 m.2.1 m.2.2.1 m.2.2.2 r β, hm r β next hr,
    fun hb' => by rw [hb hb']; rfl⟩⟩

theorem track_merge {c : ℕ} {st : St E nz} (h : TrackM b cm om0 n l f (c + 1) st) :
    ∃ hv, ∀ η, TrackF b cm om0 n l f c (St.merge { st with hv := hv } η) := by
  obtain ⟨v, h, hb⟩ := h
  obtain ⟨hv, hη⟩ := merge_step h
  exact ⟨hv, fun η => ⟨v + ∑ s, η s * st.V s, hη η, fun hb' => by rw [hb hb']; rfl⟩⟩

theorem track_start {c : ℕ} (hc : c + 1 = l.k) (T : ℕ → E)
    (hf : ∀ x < l.rows n, ∀ t < 2 ^ l.k, f x t = enc n (fun j => T (t * 2 ^ n + j)) (cm x))
    (pt : Fin nz → E × E) :
    ∃ hv, ∀ (om0 : (ℕ → E) → E) (st : St E nz), st.pt = pt → st.hv = hv → st.mer = [] →
      st.cf = [] → (b → tableValue om0 st.out (n + l.k) st.ro T = st.claim) →
        TrackF b cm om0 n l f c st := by
  obtain ⟨hv, hst⟩ := start_step (cm := cm) (f := f) hc T hf pt
  exact ⟨hv, fun om0 st h1 h2 h3 h4 h5 => ⟨tableValue om0 st.out (n + l.k) st.ro T,
    hst om0 { st with claim := tableValue om0 st.out (n + l.k) st.ro T } h1 h2 h3 h4 rfl, h5⟩⟩

variable [Fintype E]

theorem pass_nonneg (gv : ℕ) : 0 ≤ pass gv := by unfold pass; positivity

theorem folds_surv (hA : Affine om0) :
    ∀ (c : ℕ) (st : St E nz), c + 1 ≤ l.k → TrackF b cm om0 n l f c st →
      SurvBy (TrackM b cm om0 n l f 0) (honestFolds (Fintype.card E) nz c) (folds c st)
  | 0, st, hc, h => by
      obtain ⟨m, hm⟩ := track_fold hA hc h
      rw [folds, honestFolds]
      refine ⟨m, survBy_ground powG_small.2.2 {d : E × E | d.1 ≠ 1} ?_ fun d hd => ?_⟩
      · rw [chance_ne_one]; simp [honestFold]
      · exact survBy_check hd ⟨rfl, hm _ _ _ hd⟩
  | c + 1, st, hc, h => by
      obtain ⟨m, hm⟩ := track_fold hA hc h
      rw [folds, honestFolds]
      refine ⟨m, survBy_ground powG_small.2.2
        {d : (E × E) × (Fin nz → E × E) | d.1.1 ≠ 1 ∧ Distinct d.2} ?_ fun d hd => ?_⟩
      · refine le_trans (le_of_eq ?_)
          (mul_le_mul_of_nonneg_left (chance_fold_passes nz) (pass_nonneg _))
        simp [honestFold]
      · obtain ⟨hv, hη⟩ := track_merge (hm d.1.1 d.1.2 d.2 hd.1)
        refine survBy_check hd ⟨hv, survBy_ground powG_small.1 Set.univ ?_ fun η _ => ?_⟩
        · rw [chance_univ, mul_one]
        · exact folds_surv hA c _ (by omega) (hη η)

theorem final_surv (hA : Affine om0) {G : ℕ → E} :
    ∀ (i : ℕ) (st : St E nz), i ≤ n →
      tableValue om0 st.out i st.ro (gcur G (n - i) i st.ro) = st.claim →
      SurvBy (fun _ => True) (List.replicate i (pass (powG 2))) (final om0 n G i st)
  | 0, st, _, h => by
      rw [final]
      refine survBy_check ?_ ⟨rfl, trivial⟩
      rw [tableValue_last] at h
      simpa [wfun, gcur] using h
  | i + 1, st, hi, h => by
      obtain ⟨m, hm⟩ := final_step hA hi h
      rw [final, List.replicate_succ]
      refine ⟨m, survBy_ground powG_small.2.1 Set.univ ?_ fun r _ => ?_⟩
      · rw [chance_univ, mul_one]
      · exact final_surv hA i _ (by omega) (hm r)

theorem levels_surv {κ : ℚ} {N : ℕ} {fin : List ℚ} (hA : Affine om0)
    (hfin : ∀ (G : ℕ → E) (st : St E nz), (b → tableValue om0 st.out N st.ro G = st.claim) →
      SurvBy (fun _ => True) fin (final om0 N G N st)) :
    ∀ (rest : List Lv) (l : Lv) (before : ℕ) (f : ℕ → ℕ → E) (st : St E nz),
      levelsOk (Fintype.card E) nz κ before (l :: rest) → lastN before (l :: rest) = N →
      TrackF b cm om0 (before - l.k) l f (l.k - 1) st →
      SurvBy (fun _ => True) (genLevels (Fintype.card E) nz fin (l :: rest))
        (levels cm om0 before (l :: rest) f st)
  | [], l, before, f, st, hok, hN, h => by
      obtain ⟨-, ⟨h1, h2, -, h4, -⟩, -⟩ := hok
      obtain rfl : before - l.k = N := hN
      rw [levels, genLevels]
      refine SurvBy.bind (fun s hs => ?_) (folds_surv hA _ st (by omega) h)
      obtain ⟨v, hs, hb⟩ := hs
      obtain ⟨T, o, hcf, hrow, hval⟩ := close_step h2 hs
      refine ⟨(T, o), survBy_ground h4 Set.univ ?_ fun d _ => ?_⟩
      · rw [chance_univ, mul_one]
      · refine survBy_check (fun h => ?_) (hfin _ _ fun hb' => ?_)
        · exact (row_solved_iff (c := cj l.k s.cf (cm (d.1 h))) (row := f (d.1 h))
            (cj_zero_ne hcf _ _)).2 (hrow (d.1 h))
        · obtain rfl := hb hb'
          exact hval d.2
  | l' :: rest, l, before, f, st, hok, hN, h => by
      obtain ⟨-, ⟨h1, h2, -, h4, -⟩, hok'⟩ := hok
      have hle : l'.k ≤ before - l.k := hok'.1
      have h1' : 1 ≤ l'.k := hok'.2.1.1
      rw [levels, genLevels]
      refine SurvBy.bind (fun s hs => ?_) (folds_surv hA _ st (by omega) h)
      obtain ⟨v, hs, hb⟩ := hs
      obtain ⟨T, o, hcf, hrow, hval⟩ := close_step h2 hs
      let g : ℕ → ℕ → E := fun x t =>
        enc (before - l.k - l'.k) (fun j => T (t * 2 ^ (before - l.k - l'.k) + j)) (cm x)
      refine ⟨(g, o), survBy_draw {pt | Distinct pt} (chance_distinct nz) fun pt hpt => ?_⟩
      obtain ⟨hv, hst⟩ := track_start (b := b) (cm := cm) (f := g) (n := before - l.k - l'.k) (l := l')
        (c := l'.k - 1) (by omega) T (fun _ _ _ _ => rfl) pt
      refine survBy_check hpt ⟨hv, survBy_ground h4 Set.univ ?_ fun d _ => ?_⟩
      · rw [chance_univ, mul_one]
      · refine levels_surv hA hfin rest l' _ g
          (s.next cm (before - l.k) l f o pt hv d.1 d.2.1 d.2.2) hok' hN
          (hst om0 _ rfl rfl rfl rfl fun hb' => ?_)
        obtain rfl := hb hb'
        rw [Nat.sub_add_cancel hle]
        show tableValue om0 (_ ++ List.ofFn fun h => (before - l.k, d.2.2 h, cm (d.1 h)))
          (before - l.k) s.ro T = _ + _
        rw [tableValue_queries]
        refine congrArg₂ (· + ·) (hval d.2.1) (Finset.sum_congr rfl fun h _ => ?_)
        have hr : ∑ j ∈ range (2 ^ l.k), cj l.k s.cf (cm (d.1 h)) j * f (d.1 h) j = _ :=
          hrow (d.1 h)
        rw [hr]
        have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
        linear_combination (-d.2.2 h * above (before - l.k) l.k o (cm (d.1 h))) * h2

theorem core_surv {K : Type} [Field K] [Algebra K E] {κ : ℚ} {cm : ℕ → K} {kd : Kind} {l : Lv}
    {rest : List Lv} {front : Prot (E × (ℕ → E))} {fl fin : List ℚ} {W : ℕ → K} {f : ℕ → ℕ → K}
    (hl : kd.levels = l :: rest) (hok : levelsOk (Fintype.card E) nz κ kd.mu kd.levels)
    (hon : Honest cm kd.mu l W f)
    (hfin : ∀ (om0 : (ℕ → E) → E), Affine om0 → ∀ (G : ℕ → E) (st : St E nz),
      (b → tableValue om0 st.out (lastN kd.mu kd.levels) st.ro G = st.claim) →
      SurvBy (fun _ => True) fin
        (final om0 (lastN kd.mu kd.levels) G (lastN kd.mu kd.levels) st))
    (hfront : SurvBy
      (fun o => b → ∑ y ∈ range (2 ^ kd.mu), o.2 y * algebraMap K E (W y) = o.1) fl front) :
    SurvBy (fun _ => True)
      (honestPoints (Fintype.card E) nz :: (fl ++ genLevels (Fintype.card E) nz fin kd.levels))
      (outerCheck nz (fun x => algebraMap K E (cm x)) kd front fun x t => algebraMap K E (f x t)) := by
  rw [hl] at hok hfin
  have hle : l.k ≤ kd.mu := hok.1
  have h1 : 1 ≤ l.k := hok.2.1.1
  rw [outerCheck, hl]
  refine survBy_draw {pt | Distinct pt} (chance_distinct nz) fun pt hpt => ?_
  obtain ⟨hv, hst⟩ := track_start (b := b) (cm := fun x => algebraMap K E (cm x))
    (f := fun x t => algebraMap K E (f x t)) (n := kd.mu - l.k) (l := l) (c := l.k - 1) (by omega)
    (fun y => algebraMap K E (W y))
    (fun x hx t ht => by rw [hon.2 x hx t ht]; exact (enc_map _ _ _ _).symm) pt
  refine survBy_check hpt ⟨hv, SurvBy.bind (fun o ho => ?_) hfront⟩
  refine levels_surv (affine_extOf kd.mu o.2) (hfin _ (affine_extOf kd.mu o.2)) rest l _ _ _ hok rfl
    (hst _ _ rfl rfl rfl rfl fun hb => ?_)
  rw [Nat.sub_add_cancel hle]
  exact (tableValue_first kd.mu o.2 _).trans (ho hb)

end Survive

end Each

open Aggregate.Iop.Each in
theorem open_each : RbEachStmt := by
  intro K E _ _ _ _ _ nz ncols κ cm kd l rest Wit front fl f hlev hnz hok hcm hz hrounds hfront hlam
  have hcmE : Set.InjOn (fun x => algebraMap K E (cm x)) (Set.Iio (2 ^ 27)) :=
    fun a ha b hb h => hcm ha hb ((algebraMap K E).injective h)
  have hok0 := hok
  rw [hlev] at hok0
  obtain ⟨hkmu, hokl, -⟩ := hok0
  obtain ⟨hk1, -, -, -⟩ := OpMain.ok_parts hokl
  have hlist : linesCheck (Fintype.card E) nz kd fl =
      lineFirst (Fintype.card E) nz (kd.mu - l.k) l ::
        (fl ++ linesLevels (Fintype.card E) nz kd.mu (l :: rest)) := by
    simp only [linesCheck, hlev, List.cons_append]
  rw [hlist]
  unfold outerCheck
  refine doomedBy_draw_of {pt | ¬ GoodAt (fun x => algebraMap K E (cm x)) (kd.mu - l.k) l
      (fun x t => algebraMap K E (f x t)) (l.k - 1) [] pt}
    (round_points hnz hokl hcmE (l.k - 1) []) ?_
  intro pt hpt
  have hgood : GoodAt (fun x => algebraMap K E (cm x)) (kd.mu - l.k) l
      (fun x t => algebraMap K E (f x t)) (l.k - 1) [] pt := not_not.mp hpt
  rw [doomedBy_check]
  intro hd
  refine doomedBy_send.2 fun hv => ?_
  have hmu : kd.mu - l.k + (l.k - 1 + 1) = kd.mu := by omega
  by_cases hex : ∃ W ∈ listAt (fun x => algebraMap K E (cm x)) (kd.mu - l.k) l
      (fun x t => algebraMap K E (f x t)) (l.k - 1 + 1) [],
      Near (T := cols (l.k - 1)) pt (fun s => (hv s).1) (fun s => (hv s).2) W
  · obtain ⟨W, hW, hWn⟩ := hex
    obtain ⟨T, hT, hTz, hTW⟩ := start_table (nz := nz) hkmu hokl hcm hz (by omega) hW
    refine DoomedBy.bind
      (R := fun o => ∑ y ∈ range (2 ^ kd.mu), o.2 y * algebraMap K E (T y) = o.1) ?_
      (hfront T hTz (hlam T hT))
    intro o ho
    rw [hlev]
    refine levels_by hnz (affine_extOf kd.mu o.2) hcmE rest l kd.mu _ _ (hlev ▸ hok) ?_
    refine ⟨fun d hd => by simp at hd, hgood, hd, ?_⟩
    intro W' hW' hW'n
    have hWW : W' = W := by
      by_contra hne
      exact hgood.2 ⟨_, _, W', hW', W, hW, hne, hW'n, hWn⟩
    subst hWW
    rw [value_start (kd.mu - l.k) (l.k - 1 + 1) _ rfl W']
    show tableValue (extOf kd.mu o.2) [] (kd.mu - l.k + (l.k - 1 + 1)) []
      (tableOf (kd.mu - l.k) W') ≠ o.1
    rw [hmu, tableValue_first]
    simpa [hTW] using ho
  · refine DoomedBy.bind (R := fun _ => False) ?_ (doomedBy_false_of_rounds hrounds)
    intro o _
    rw [hlev]
    refine levels_by hnz (affine_extOf kd.mu o.2) hcmE rest l kd.mu _ _ (hlev ▸ hok) ?_
    exact ⟨fun d hd => by simp at hd, hgood, hd, fun W' hW' hW'n => absurd ⟨W', hW', hW'n⟩ hex⟩

theorem open_each_bridge : DoomedByBridgeStmt := Each.doomedBy_bridge

theorem lam_list : LamListStmt := by
  intro K _ cm mu l f hk hk2
  set n := mu - l.k with hn
  have hpos : 0 < 2 ^ n := by positivity
  have hmu : 2 ^ mu = 2 ^ l.k * 2 ^ n := by rw [← pow_add]; congr 1; omega
  ext W
  constructor
  · rintro ⟨hz, o, ho⟩
    refine ⟨fun t => encP n (fun j => W (t * 2 ^ n + j)) + overP n l.k (o t),
      ⟨fun t => natDegree_encP_add_overP hk2 _ _, le_trans ho (Set.ncard_le_ncard ?_)⟩, ?_⟩
    · intro x hx t
      rw [eval_add, eval_encP, eval_overP]
      exact hx t t.2
    · funext y
      unfold tupleTable
      split_ifs with h
      · rw [coord_encP_add_overP hk2 (Nat.mod_lt _ hpos)]
        show W (y / 2 ^ n * 2 ^ n + y % 2 ^ n) = W y
        rw [Nat.div_add_mod']
      · refine (hz y ?_).symm
        rw [hmu]
        exact (Nat.le_div_iff_mul_le hpos).1 (not_lt.1 h)
  · rintro ⟨P, ⟨hdeg, hag⟩, rfl⟩
    refine ⟨fun y hy => ?_, fun t u => if h : t < 2 ^ l.k then coord (2 ^ n + u) (P ⟨t, h⟩) else 0,
      le_trans hag (Set.ncard_le_ncard ?_)⟩
    · unfold tupleTable
      rw [dif_neg]
      rw [hmu] at hy
      exact not_lt.2 ((Nat.le_div_iff_mul_le hpos).2 hy)
    · intro x hx t ht
      have hval := hx ⟨t, ht⟩
      rw [eq_encP_add_overP hk2 (hdeg ⟨t, ht⟩), eval_add, eval_encP, eval_overP] at hval
      refine Eq.trans ?_ hval
      congr 1
      · unfold enc
        refine Finset.sum_congr rfl fun j hj => ?_
        obtain ⟨hd, hm⟩ := ListProof.div_mod_aux (t := t) (Finset.mem_range.mp hj)
        have hlt : (t * 2 ^ n + j) / 2 ^ n < 2 ^ l.k := by rw [hd]; exact ht
        congr 1
        show tupleTable n l.k P (t * 2 ^ n + j) = _
        unfold tupleTable
        rw [dif_pos hlt]
        have e : (⟨(t * 2 ^ n + j) / 2 ^ n, hlt⟩ : Fin (2 ^ l.k)) = ⟨t, ht⟩ := Fin.ext hd
        rw [e, hm]
      · congr 1
        funext u
        exact dif_pos ht

open Aggregate.Iop.Each in
theorem open_each_complete : RbEachCompleteStmt := by
  intro K E _ _ _ _ _ nz κ cm kd l rest front fl W f hl hok hon hfront
  have h := core_surv (b := True) (fin := List.replicate (lastN kd.mu kd.levels) (pass (powG 2)))
    hl hok hon (fun om0 hA G st hv => final_surv hA _ st le_rfl (by rw [gcur_start]; exact hv trivial))
    (by simpa using hfront)
  rw [← honestLevels_eq] at h
  exact h

end Aggregate.Iop
