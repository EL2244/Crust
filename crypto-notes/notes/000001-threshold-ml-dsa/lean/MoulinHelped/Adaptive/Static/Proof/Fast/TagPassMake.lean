-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagPassMake`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TagPassAim
import MoulinHelped.Adaptive.Static.Proof.Fast.TagPassRows
import MoulinHelped.Adaptive.Static.Proof.Fast.UpFirstLaw
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Hand MoulinHelped.Adaptive.Fast.First
open Moulin.Engine (nth)
open scoped ENNReal
attribute [local irreducible] Check.instFintypeF4 instFintypeF8
variable {G : Setup} {s : State G} {Γ : Ghost G} {w : World G} {a : PrepRun G} {κ : PrepResult G} {ρ : ℕ}

def makeRow (x : Loc) : Vals := rowOf [x 0, x 1, x 0 * x 1, x 2, x 3, x 2 * x 3]
def withTest (y : OutputShares) (v : Vals × Vals) : OutputShares := update (update y .macKeys v.1) .tagTest v.2
abbrev Drawn := (Fin 2968 → Twin) × (Fin 112 → Twin)
def keyF : Drawn →+ Vals × Vals := (cutA 2968 (2968, 1328)).prodMap (cutA 112 (56, 112))
def keyP : Vals × Vals →+ Vals × Vals := .mk' (fun v => (cat (16, 32) 0 (skip (16, 32) v.1), testMasks v.2)) fun _ _ => by
  simp only [Prod.fst_add, Prod.snd_add, skip_plus, cat_plus, testMasks_add, Prod.mk_add_mk]
def keyE : Loc →+ Vals × Vals := .mk' (fun x => (cat (8, 16) (narrow (x 7)) (narrow (x 6)), free x (x 5) 0)) fun x x' => by
  simp only [Pi.add_apply, narrow_add, cat_add, Prod.mk_add_mk, ← free_add, add_zero]
def keyQ (y : OutputShares) (x : Loc) : Vals × Vals := (cat (16, 32) 0 (byCoef (369, 81) fun b =>
  (if b = 0 then x 7 else shareBlock (cut (2944, 1280) (keyWithMasks y)) b) * x 6), rowOf [0, 0, x 0 * x 1, 0, 0, x 2 * x 3])
def KeyIn (v : Vals × Vals) : Prop := cut (2968, 1328) v.1 = v.1 ∧ cut (56, 112) v.2 = v.2
theorem key_range (v : Vals × Vals) : KeyIn v ↔ ∃ u, keyF u = v := by
  rw [KeyIn, cutA_range (m := 2968) (by decide) (by decide), cutA_range (m := 112) (by decide) (by decide)]
  exact ⟨fun ⟨⟨a, h⟩, b, h'⟩ => ⟨(a, b), Prod.ext h h'⟩, fun ⟨u, h⟩ => ⟨⟨u.1, congrArg Prod.fst h⟩, u.2, congrArg Prod.snd h⟩⟩
theorem keyP_at (v : Vals × Vals) : keyP v = (cat (16, 32) 0 (skip (16, 32) v.1), testMasks v.2) := rfl
theorem keyE_at (x : Loc) : keyE x = (cat (8, 16) (narrow (x 7)) (narrow (x 6)), free x (x 5) 0) := rfl
theorem key_into (v x) (h : KeyIn v) : KeyIn (keyP v + keyE x) := by
  have e : cut (2952, 1296) (skip (16, 32) v.1) = skip (16, 32) v.1 := (Fast.First.skip_cut (16, 32) (2952, 1296) _).symm.trans (congrArg _ h.1)
  simp only [KeyIn, keyP_at, keyE_at, Prod.mk_add_mk]
  constructor
  · rw [cut_plus, cut_over (m := (2952, 1296)) (by decide), cut_over (m := (2960, 1312)) (by decide), cut_narrow (by decide) (by decide), e]
  · rw [cut_plus, masks_eq, cut_seven (by simp [element_seven h.2]), free, rowOf, cut_seven rfl]
theorem key_onto (v) (h : KeyIn v) : ∃ x, keyP v + keyE x = v := by
  refine ⟨![element v.2 0, element v.2 1, element v.2 3, element v.2 4, 0, 0, element v.1 1, element v.1 0], ?_⟩
  rw [keyP_at, keyE_at, Prod.mk_add_mk, cat_two]
  exact Prod.ext (cat_elements _) (masks_free _ (row_of_cut h.2 (by decide) (by decide)) _ _)
theorem keyQ_in (y x) : KeyIn (keyQ y x) := by
  simp only [KeyIn, keyQ]
  exact ⟨by rw [cut_over (m := (8 * (369, 81).1, 16 * (369, 81).2)) (by decide), cut_byCoef], cut_seven rfl⟩
theorem key_un (y : OutputShares) (v : Vals × Vals) : (Task.keygen ρ : Task G).untagged (withTest y v) = withTest y (keyP v) := by
  funext x; cases x <;> simp [Task.untagged, withTest, keyP]
theorem key_coin (y : OutputShares) (v : Vals × Vals) (ε : Vals) : withTest y v + coinAim (.keygen ρ : Task G) ε = withTest y (v + (0, ε)) := by
  funext x; cases x <;> simp [coinAim, withTest]
theorem key_gain (y : OutputShares) (v : Vals × Vals) (x : Loc) : let t : Task G := .keygen ρ
    withTest y (keyP (v + keyQ y x) + keyE x) = t.untagged (withTest y v) + coinAim t (coinRow t False (x 5)) +
      makeGap (x 6) (x 7) (makeRow x) (t.untagged (withTest y v)) := by
  intro t
  have held (v) : cut (2944, 1280) (keyWithMasks (withTest y v)) = cut (2944, 1280) (keyWithMasks y) := by
    simp only [keyWithMasks, cut_cat, withTest, update_of_ne (show Output.key ≠ .tagTest from nofun), update_of_ne (show Output.key ≠ .macKeys from nofun),
      update_of_ne (show Output.tieMask ≠ .tagTest from nofun), update_of_ne (show Output.tieMask ≠ .macKeys from nofun)]
  rw [key_un, key_coin, makeGap, held, recGap, skip_cat, map_add]
  funext n
  cases n <;> simp only [withTest, Pi.add_apply, update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, Pi.single_eq_same,
    Pi.single_eq_of_ne, add_zero, Prod.fst_add, Prod.snd_add, zero_add, add_assoc]
  · simp only [keyP_at, keyE_at, keyQ, skip_cat, cat_two]
  · simp only [keyP_at, keyE_at, keyQ]
    rw [show coinRow t False (x 5) = row (Pi.single 6 (x 5)) from if_neg id, makeRow, rowOf, masks_row, free, rowOf, rowOf, ← row_add, ← row_add]
    exact congrArg _ (row_congr fun k hk => by interval_cases k <;> simp)
theorem make_real (y : OutputShares) (F : OutputShares → ℝ≥0∞) : let t : Task G := .keygen ρ
    avg (unif Drawn) (fun u => F (withTest y (keyF u))) = avg (unif Loc) fun x => avg (unif Drawn) fun u =>
      F (t.untagged (withTest y (keyF u)) + coinAim t (coinRow t False (x 5)) + makeGap (x 6) (x 7) (makeRow x) (t.untagged (withTest y (keyF u)))) := by
  simp only [← key_gain]
  exact mean_trade keyF keyP keyE key_range key_into key_onto (keyQ y) (keyQ_in y) fun v => F (withTest y v)
theorem make_ideal (y : OutputShares) (F : OutputShares → ℝ≥0∞) (ε : Elt) : let t : Task G := .keygen ρ
    avg (unif Drawn) (fun u => F (t.untagged (withTest y (keyF u)))) =
      avg (unif Drawn) fun u => F (t.untagged (withTest y (keyF u)) + coinAim t (coinRow t False ε)) := by
  intro t
  have r : coinRow t False ε = row (Pi.single 6 ε) := if_neg id
  obtain ⟨u₀, h⟩ := (key_range (0, row (Pi.single 6 ε))).1 ⟨map_zero (cutL _), cut_seven (by simp)⟩
  have e : keyP (0, row (Pi.single 6 ε)) = (0, row (Pi.single 6 ε)) := Prod.ext (cat_zero _) (by
    show testMasks (row _) = row _
    rw [masks_row]; exact row_congr fun k hk => by interval_cases k <;> simp)
  refine (Up.mean_unif_add u₀ _).symm.trans (Up.mean_congr _ fun u _ => ?_)
  rw [key_un, key_un, key_coin, r, map_add, map_add, h, e]
theorem make_law (ht : a.transcript.task = .keygen ρ) (F : OutputShares → ℝ≥0∞) : let t := a.transcript.task
    avg (w.ideal a κ) F = (avg (unif Loc) fun x => avg (w.ideal a κ) fun y =>
      F (t.untagged y + coinAim t (coinRow t False (x 5)) + makeGap (x 6) (x 7) (makeRow x) (t.untagged y))) ∧
    ∀ e, avg (w.ideal a κ) (fun y => F (t.untagged y)) = avg (w.ideal a κ) fun y => F (t.untagged y + coinAim t (coinRow t False e)) := by
  obtain ⟨μ, h⟩ : ∃ μ : PMF OutputShares, ∀ F : OutputShares → ℝ≥0∞, avg (w.ideal a κ) F = avg μ fun y => avg (unif Drawn) fun u =>
      F (withTest y (keyF u)) := by
    refine ⟨w.ideal a κ, fun F => ?_⟩
    unfold World.ideal World.idealOn; rw [ht]
    simp only [Up.mean_bind', Up.mean_pure']
    refine congrArg _ (funext fun s => congrArg _ (funext fun qm => congrArg _ (funext fun ω => congrArg _ (funext fun u => ?_))))
    refine (Up.mean_const _ _).symm.trans (Up.mean_congr _ fun x _ => Up.mean_congr _ fun x' _ => congrArg F (funext fun y => ?_))
    cases y <;> simp [withTest] <;> rfl
  simp only [h, ht]
  exact ⟨(Up.mean_congr _ fun y _ => make_real y F).trans (Up.mean_comm ..), fun e => Up.mean_congr _ fun y _ => make_ideal y F e⟩

theorem makeGap_congr {o o' : OutputShares} (h : o .key = o' .key) (h' : o .tieMask = o' .tieMask) (tk v₀ τ) : makeGap tk v₀ τ o = makeGap tk v₀ τ o' := by
  simp only [makeGap, keyWithMasks, cut_cat, h, h']
theorem untagged_make (y : OutputShares) : let o := (Task.keygen ρ : Task G).untagged y
    cut (16, 32) (o .macKeys) = 0 ∧ ∀ k ∈ [0, 1, 3, 4], element (o .tagTest) k = 0 := by
  refine ⟨?_, by simpa only [Task.untagged, update_self] using element_masks_zero (y .tagTest)⟩
  simp only [Task.untagged, update_of_ne (show Output.macKeys ≠ .tagTest from nofun), update_self, cut_cat]
  exact map_zero (cutL _)
theorem claims_cancel (hG : G.Ok) (ok : (Task.keygen ρ : Task G).Ok) {E : Party G → OutputShares} {c : ℕ → OutputShares} {o : OutputShares}
    (fit : ∀ j ∈ G.members ρ \ G.corrupt, ∀ x, x ≠ .pad → E j x = curve (G.f ρ) (c · x) (G.point j)) (h0 : ∀ x, x ≠ .pad → c 0 x = o x)
    (h : cut (16, 32) (o .macKeys) = 0 ∧ ∀ k ∈ [0, 1, 3, 4], element (o .tagTest) k = 0) (x : Loc) :
    ∑ j ∈ G.members ρ \ G.corrupt, -cut (4269, 2629) (cat (1301, 1301) 0 (weightIn (Task.keygen ρ : Task G).dealers.toFinset j •
      (tagRelations (E j + vanishing ρ j • makeGap (x 6) (x 7) (makeRow x) o) - tagRelations (E j)))) = 0 := by
  set D := (Task.keygen ρ : Task G).dealers.toFinset
  have hD : D ⊆ G.members ρ := dealers_subset (.keygen ρ)
  have card : #D = 2 * G.f ρ + 1 := by obtain ⟨h1, h2⟩ := dealers_card hG ok; rw [h1, h2]; rfl
  let L : Vals →+ Vals := .mk' (fun z => cut (4269, 2629) (cat (1301, 1301) 0 z)) fun _ _ => by rw [cat_plus, cut_plus]
  rw [sum_neg_distrib, neg_eq_zero]
  refine (map_sum L _ _).symm.trans ?_
  rw [← sum_subset (sdiff_subset_sdiff hD subset_rfl) fun j hj hn => by
      rw [weightIn, if_neg fun c => hn (mem_sdiff.2 ⟨c, (mem_sdiff.1 hj).2⟩), zero_smul],
    claims_sum hG hD card E c fun j hj x hx => fit j (sdiff_subset_sdiff hD subset_rfl hj) x (by rintro rfl; simp at hx),
    claims_congr (o := c 0) (o' := o) fun x hx => h0 x (by rintro rfl; simp at hx),
    claims_congr (o := c 0 + _) (o' := o + makeGap (x 6) (x 7) (makeRow x) o) fun x hx => congrArg (· + _) (h0 x (by rintro rfl; simp at hx))]
  show cut _ (cat _ 0 _) = 0
  rw [cut_over (m := (2968, 1328)) (by decide), ← cutL_apply, map_sub, cutL_apply, cutL_apply, claims_gap _ _ o h.1 h.2 _
    (by simp [makeRow, rowOf, element_row]) (by simp [makeRow, rowOf, element_row]), sub_self, cat_zero]
theorem keySum_gap {t : Task G} {j : Party G} {o E γ B : OutputShares} {z : Twin} (h : ∀ y, y ≠ .pad → γ y = z • B y) (hB : B .key = 0 ∧ B .tieMask = 0 ∧ B .wideMask = 0)
    (hp : γ .pad = cut (2 ^ 21, 2 ^ 21) (-cut (4269, 2629) (cat (1301, 1301) 0 (weightIn t.dealers.toFinset j • (tagRelations (E + z • B) - tagRelations E)))))
    (ho : ∀ y ∈ [Output.key, .tieMask, .macKeys], o y = E y) (ht : cut (48, 96) (o .tagTest) = cut (48, 96) (E .tagTest)) : keySum t j (o + γ) = keySum t j o := by
  have e1 : (o + γ) .key = o .key := by rw [Pi.add_apply, h .key nofun, hB.1, smul_zero, add_zero]
  have e2 : (o + γ) .tieMask = o .tieMask := by rw [Pi.add_apply, h .tieMask nofun, hB.2.1, smul_zero, add_zero]
  have m : movedValues (o + γ) = movedValues o := by unfold movedValues; rw [e1, e2]
  have c : tagRelations (o + γ) = tagRelations o + (tagRelations (E + z • B) - tagRelations E) := by
    rw [claims_same ho ht, add_sub_cancel]
    refine claims_same (fun y hy => ?_) ?_
    · rw [Pi.add_apply, Pi.add_apply, ho y hy, h y (by rintro rfl; simp at hy)]; rfl
    · rw [Pi.add_apply, Pi.add_apply, cut_plus, cut_plus, ht, h .tagTest nofun]; rfl
  simp only [keySum, m, c, Pi.add_apply, h .wideMask nofun, hB.2.2, smul_zero, add_zero, hp, smul_add]
  rw [← add_zero (_ • (_ - o .wideMask)), cat_add, add_zero, add_add_add_comm, cut_plus, cut_plus (x := cat _ 0 _), cut_big (by decide) (by decide),
    ← cutL_apply _ (-_), map_neg, cutL_apply, cut_cut, min_self, min_self, add_neg_cancel, add_zero]
theorem couples_make (hG : G.Ok) (ok : a.transcript.task.Ok) (ht : a.transcript.task = .keygen ρ) (nz : notes s w.committed.length = 0)
    (fit : ∃ c : ℕ → OutputShares, ∀ j ∈ a.transcript.task.holders \ G.corrupt, ∀ x ≠ .pad, (w.due a κ s).raw j x = curve a.transcript.task.f (c · x) (G.point j)) :
    Couples s Γ w a κ (w.ideal a κ) := by
  have new : a.transcript.task.receivers = ∅ := by rw [ht]; rfl
  have home : a.transcript.task.committee = ρ := by rw [ht]; rfl
  let E (y : OutputShares) (j : Party G) : OutputShares := (w.due a κ s).raw j + vanishing ρ j • (a.transcript.task.untagged y - w.secrets a κ)
  let B (y : OutputShares) (x : Loc) := makeGap (x 6) (x 7) (makeRow x) (a.transcript.task.untagged y)
  have aim (tot A : OutputShares) (j) : shiftTo a.transcript.task tot A j = vanishing ρ j • (A - tot) := by rw [ht]; funext x; cases x <;> rfl
  have tot (y) {E' : Party G → OutputShares} {x} (hx : x ≠ .pad) (h : ∀ j, E' j x = E y j x) : secretOf (G.members ρ) (G.f ρ) E' x = a.transcript.task.untagged y x := by
    have := total_aimed (w := w) (κ := κ) (s := s) (E := E') hG ok new hx (aim := a.transcript.task.untagged y) fun j _ => (h j).trans (by rw [home]; rfl)
    rwa [ht] at this ⊢
  have zero (y x) : ∑ j ∈ G.members ρ \ G.corrupt, -cut (4269, 2629) (cat (1301, 1301) 0 (weightIn a.transcript.task.dealers.toFinset j •
      (tagRelations (E y j + vanishing ρ j • B y x) - tagRelations (E y j)))) = 0 := by
    obtain ⟨c, hc⟩ := fit
    obtain ⟨c', h'⟩ := curve_less hG ρ c (w.secrets a κ - a.transcript.task.untagged y)
    have cv (j) (hj : j ∈ G.members ρ \ G.corrupt) (n) (hn : n ≠ Output.pad) : E y j n = curve (G.f ρ) (c' · n) (G.point j) := by
      rw [← curve_name, h', Pi.sub_apply, curve_name, ← Z_eq, ← neg_sub (a.transcript.task.untagged y), smul_neg, Pi.neg_apply, sub_neg_eq_add]
      exact congrArg (· + _) ((hc j (by rwa [ht]) n hn).trans (by rw [Task.f, home]))
    have := claims_cancel hG (ht ▸ ok) cv (o := a.transcript.task.untagged y) (fun n hn =>
      (total_curve hG (ht ▸ ok : (Task.keygen ρ : Task G).Ok) rfl fun j hj => cv j hj n hn).symm.trans (tot y hn fun _ => rfl)) (ht ▸ untagged_make y) x
    rwa [ht]
  have ne : (G.members ρ \ G.corrupt).Nonempty := by have := honest_nonempty hG ok; rwa [ht] at this
  choose c hc using fun y x => padOn_zero sdiff_disjoint ne _ (zero y x)
  have law := make_law (w := w) (κ := κ) ht
  refine ⟨False, fun y x => gained w a.transcript (B y x) (c y x), fun _ => (· * ·), fun _ => (· * ·), coupling_of B c (fun z F => (law F).1.trans ?_)
    fun e F => (law F).2 e, fun y _ π => ?_⟩
  · simp [B, trim, mix, makeRow, ht]
  intro C
  have ct : C.t = .keygen ρ := by rw [fresh_t, ht]; rfl
  have ce (j n) (hn : n ≠ Output.pad) : C.E j n = E y j n := by
    show fill C.t j _ _ n = _
    rw [ct]
    show ((w.due a κ s).raw j + w.added a κ _ π j) n = _
    rw [World.added, aim, Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne hn, add_zero]; rfl
  have tt (n) (hn : n ≠ Output.pad) : C.totT n = a.transcript.task.untagged y n := by rw [Crowd.totT, ct, testers_make]; exact tot y hn fun j => ce j n hn
  have fl (x j) : filled s C (Γ.put w.committed.length (fun x => gained w a.transcript (B y x) (c y x)) (· * ·) (· * ·) False) x j =
      vanishing ρ j • B y x + Pi.single .pad (padOn (G.members ρ \ G.corrupt) (c y x) j) := by
    rw [filled, ct]
    show update Γ.pre w.committed.length _ w.committed.length x j = _
    rw [update_self, gained, aim, sub_zero, World.pads_old _ (by rw [new]; exact notMem_empty _), ht]; rfl
  have cn : C.t.receivers = ∅ := by rw [ct]; rfl
  have us : ¬ (Γ.put w.committed.length (fun x => gained w a.transcript (B y x) (c y x)) (· * ·) (· * ·) False).stuck C.no := by
    show ¬ update Γ.stuck w.committed.length False w.committed.length
    rw [update_self]; exact id
  have un := untagged_make (G := G) (ρ := ρ) y
  rw [← ht] at un
  refine ⟨fun _ => ⟨by rw [tt .tagTest nofun]; exact un.2, fun _ => by rw [tt .macKeys nofun]; exact un.1⟩, (if_pos (by rw [Tests, ct]; exact Bool.false_ne_true)).mpr
    ⟨fun x j hj _ o ho ho' => ?_, fun _ => ⟨us, fun x j _ n h1 h2 => ?_⟩, fun h => absurd cn h, fun x => ⟨makeRow x, fun j _ => ?_, ?_, fun _ => ?_⟩,
      fun _ _ a b => by simp only [Ghost.put, show C.no = w.committed.length from rfl, update_self, and_self], fun h => absurd h us⟩⟩
  · have g := makeGap_at (x 6) (x 7) (makeRow x) (a.transcript.task.untagged y)
    rw [show notes s C.no = 0 from nz, lump_zero, Pi.zero_apply, sub_zero, ce _ .tagTest nofun] at ho'
    rw [firstSum, if_pos cn, fl, ct, ← ht]
    refine keySum_gap (E := E y j) (B := B y x) (z := vanishing ρ j) (fun n hn => by rw [Pi.add_apply, Pi.single_eq_of_ne hn, add_zero]; rfl)
      ⟨g.1, g.2.1, by simp [B, makeGap]⟩ ?_ (fun n hn => (ho n (by simp only [List.mem_cons] at hn ⊢; tauto)).trans (ce _ _ (by rintro rfl; simp at hn))) ho'
    have := (hc y x).2 0 j (by rw [ct] at hj; simpa [Task.receivers, Task.parties] using hj)
    rw [show 0 + c y x = c y x from funext₂ fun _ _ => zero_add _, padOn_none, zero_add] at this
    rw [Pi.add_apply, Pi.single_eq_same, this, Pi.smul_apply, show B y x .pad = 0 by simp [B, makeGap], smul_zero, zero_add]
  · rw [fl, Pi.add_apply, Pi.single_eq_of_ne h1, add_zero, ct, makeGap_congr (tt .key nofun) (tt .tieMask nofun)]
    simp only [B, makeGap, Pi.smul_apply, Pi.add_apply, Pi.single_eq_of_ne h2]; rfl
  · rw [fl, Pi.add_apply, Pi.single_eq_of_ne (show Output.tagTest ≠ .pad from nofun), add_zero, ct, Pi.smul_apply, show B y x .tagTest = makeRow x from (makeGap_at ..).2.2.2]; rfl
  · rw [show C.coinAt = 6 by rw [Crowd.coinAt, ct], makeRow, rowOf, element_row _ (by decide)]; rfl
  · rw [makeRow, rowOf]
    refine row_congr fun k hk => ?_
    interval_cases k <;> simp [testRow, cn, Ghost.put, show C.no = w.committed.length from rfl]
end MoulinHelped.Adaptive.Tags
