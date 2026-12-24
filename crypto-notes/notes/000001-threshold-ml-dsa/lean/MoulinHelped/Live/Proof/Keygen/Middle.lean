import MoulinHelped.Live.Proof.Keygen.Cap
import MoulinHelped.Live.Proof.Keys
open MoulinMajority MoulinMajority.Live
open Common.Hop Moulin.Proof
noncomputable section
namespace MoulinHelped.Live
open Classical Function Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w w' : World G} {s s' : State G} {no : ℕ} {D : Due G} {ds ds' : List (Due G)}
  {a : PrepRun G} {κ : PrepResult G} {I : SessionId G}

theorem fine_congr {x y : OutputShares} (h : ∀ n, n ≠ .pad → n ≠ .wideMask → n ≠ .part → x n = y n) : KeyFine g x ↔ KeyFine g y := by
  unfold KeyFine
  rw [h .seedCoin nofun nofun nofun, h .testBits nofun nofun nofun]
  simp only [publicVectorShares, h .key nofun nofun nofun, h .quotient nofun nofun nofun]
variable (g) in
def markAt (z : World G × State G × Bool) (no : ℕ) : Option Bool :=
  if h : ∃ D, Pins z.1 z.2.1 no D ∧ IsMake D.base.task then some (decide ¬ KeyFine g (Up.crowdOf z.1 no h.choose).tot) else none
variable (g) in
def marks (z : World G × State G × Bool) : List Bool := (List.range z.1.committed.length).reverse.filterMap (markAt g z)
theorem markAt_eq (hG : G.Ok) {l : Bool} (hw : w.Sane Task.plan) (P : Pins w s no D) (hb : IsMake D.base.task) :
    markAt g (w, s, l) no = some (decide ¬ KeyFine g (Up.crowdOf w no D).tot) := by
  have h : ∃ D, Pins w s no D ∧ IsMake D.base.task := ⟨D, P, hb⟩
  rw [markAt, dif_pos h, (h.choose_spec.1.unique hG hw P).2.2]
theorem markAt_none {z : World G × State G × Bool} (h : ∀ y ∈ z.1.committed[no]?, ¬ IsMake y.1.1) : markAt g z no = none :=
  dif_neg fun ⟨_, P, hb⟩ => let ⟨y, hy, r⟩ := P.rid; h y hy (rid_fst r ▸ hb)
theorem markAt_stays (hG : G.Ok) (W : Well w g s ds) (W' : Well w' g s' (ds ++ ds')) (same : w'.committed[no]? = w.committed[no]?)
    (hno : no < w.committed.length) (l l' : Bool) : markAt g (w', s', l') no = markAt g (w, s, l) no := by
  have lt : no < ds.length := W.owes.length ▸ hno
  obtain ⟨D, hD⟩ : ∃ D, ds[no]? = some D := ⟨_, List.getElem?_eq_getElem lt⟩
  have hD' : (ds ++ ds')[no]? = some D := by rw [List.getElem?_append_left lt, hD]
  have P := pins_of W hD
  by_cases hb : IsMake D.base.task
  · rw [markAt_eq hG W.sane P hb, markAt_eq hG W'.sane (pins_of W' hD') hb, tot_congr same]
  · obtain ⟨y, hy, r⟩ := P.rid
    have n (y') (h : y' ∈ w.committed[no]?) : ¬ IsMake y'.1.1 := by cases hy.symm.trans h; rwa [rid_fst r]
    rw [markAt_none (z := (w, s, l)) n, markAt_none (z := (w', s', l')) fun y' h => n y' (same ▸ h)]
theorem marks_eq {z z' : World G × State G × Bool} (e : z'.1.committed = z.1.committed)
    (old : ∀ no < z.1.committed.length, markAt g z' no = markAt g z no) : marks g z' = marks g z := by
  rw [marks, e]
  exact List.filterMap_congr fun _ h => old _ (List.mem_range.1 (List.mem_reverse.1 h))
theorem marks_snoc {z z' : World G × State G × Bool} {y} (e : z'.1.committed = z.1.committed ++ [y])
    (old : ∀ no < z.1.committed.length, markAt g z' no = markAt g z no) : marks g z' = (markAt g z' z.1.committed.length).toList ++ marks g z := by
  rw [marks, e, List.length_append, List.length_singleton, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.filterMap_append, List.filterMap_congr fun _ h => old _ (List.mem_range.1 (List.mem_reverse.1 h))]
  cases h : markAt g z' z.1.committed.length <;> simp [h, marks]
theorem markAt_step (hG : G.Ok) {z : St (Mid G g)} (h : Reached z) (un : z.2.2 = false) {x : Move G} {r}
    (hr : r ∈ (step Task.plan (midMode g) x z).support) (ur : r.2.2.2 = false) (hno : no < z.1.committed.length) :
    markAt g r.2 no = markAt g z no := by
  obtain ⟨w, s, l⟩ := z
  obtain rfl : l = false := un
  obtain ⟨ds, W, -⟩ := invM hG logged_carriedM h rfl
  rcases step_dues hG W hr ur with ⟨e, W'⟩ | ⟨w', a, κ, I, aim, -, π, u, pw, -, e, W'⟩
  · exact markAt_stays (ds' := []) hG W (by rwa [List.append_nil]) (by rw [e]) hno _ _
  · exact markAt_stays hG W W' (by rw [e, World.with, pw, List.getElem?_append_left hno]) hno _ _
theorem markAt_new {aim : OutputShares} {π : Table G} {u : Fin 1301 → ℤ} (hG : G.Ok) (W : Well w g s ds) (pw : w'.committed = w.committed)
    (hb : IsMake a.transcript.task) (W' : Well (w'.with I (w'.added a κ aim π + wideOf a u)) g s' (ds ++ [w'.due a κ s])) (l' : Bool) :
    markAt g (w'.with I (w'.added a κ aim π + wideOf a u), s', l') w.committed.length = some (decide ¬ KeyFine g aim) := by
  have hD : (ds ++ [w'.due a κ s])[w.committed.length]? = some (w'.due a κ s) := W.owes.length ▸ List.getElem?_concat_length ..
  have P := pins_of W' hD
  rw [markAt_eq hG W'.sane P hb, ← pw]
  obtain ⟨ρ, ht⟩ := hb
  have e : (Up.crowdOf (w'.with I (w'.added a κ aim π + wideOf a u)) w'.committed.length (w'.due a κ s)).tot =
      ((w'.due a κ s).plain 0 0 (Up.keyAdds w' a κ aim π (wideVals u))).tot := by
    have k0 : (w'.due a κ s).base.task.slots = 0 := Task.plain_of_make ht
    have wd : wideOf a u = fun j => Pi.single .wideMask (if a.transcript.task.IsLeader j then wideVals u else 0) := by
      funext j; simp only [wideOf, ht, true_and]
    simp only [Crowd.tot, Crowd.t, Up.crowdOf, Due.plain, World.with, List.getElem?_concat_length, Option.elim, Transcript.after_plain k0,
      Up.keyAdds, wd]
  rw [e]
  exact congrArg some (decide_eq_decide.2 (not_congr (fine_congr fun n h1 h2 _ => Up.tot_make hG P.pays.ok ht 0 0 h1 h2)))
theorem length_marks (z : World G × State G × Bool) : (marks g z).length = (keysOf z).length := by
  rw [marks, keysOf, List.length_filterMap_eq_countP, List.length_filterMap_eq_countP]
  refine List.countP_congr fun n _ => ?_
  unfold markAt keyAt
  split_ifs <;> simp
theorem rest_marks (hG : G.Ok) (h : Reached (g := g) (w, s, false)) {x : Move G} {y : MoveOutcome x}
    (hy : y ∈ (w.ahead s.takes x).support) (hb : makeOf y = none) :
    ∀ r ∈ (MoveOutcome.rest w (midMode g) (s, false) y).support, r.2.2.2 = false → marks g (r.2.1, r.2.2) = marks g (w, s, false) := by
  intro r hr un
  obtain ⟨ds, W, -⟩ := invM hG logged_carriedM h rfl
  have old (no) (m : no < w.committed.length) : markAt g r.2 no = markAt g (w, s, false) no := markAt_step hG h rfl (x := x) (by
    have e := step_parts g x w (s, false)
    erw [e]
    exact (PMF.mem_support_bind_iff ..).2 ⟨y, hy, hr⟩) un m
  have F := (fronts_holds G w s.takes x hG W.sane).2 y hy
  cases y with
  | said b w' => cases (PMF.mem_support_pure_iff ..).1 hr; exact marks_eq F.2.1.passed old
  | late y f => obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact marks_eq rfl old
  | pass w' a κ f =>
    obtain ⟨I, P⟩ := F
    have pw := P.grows.passed
    simp only [MoveOutcome.rest, P.run.2.2, Option.elim] at hr
    obtain ⟨z₁, h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨v, h3, rfl⟩ := (PMF.mem_support_map_iff ..).1 h2
    obtain ⟨v', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h3
    split_ifs at h1 with lk
    · cases (PMF.mem_support_pure_iff ..).1 h1; exact marks_eq pw old
    · obtain ⟨e, he, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
      have st := mid_first_state w' a κ (s, false) e he
      by_cases sd : w'.Sound Task.plan a.transcript
      · have ep : (w'.with I e.1).committed = w.committed ++ [(I, e.1)] := by rw [← pw]; rfl
        refine (marks_snoc (z := (w, s, false)) ep old).trans (congrArg (·.toList ++ marks g (w, s, false)) (markAt_none fun y hy => ?_))
        cases (List.getElem?_concat_length ..).symm.trans ((congrArg (·[w.committed.length]?) ep).symm.trans hy)
        intro bt
        rw [rid_fst P.run.2.2] at bt
        simp only [makeOf] at hb
        rw [if_pos ⟨⟨I, P.run.2.2, Option.not_isSome_iff_eq_none.1 lk⟩, isMake_iff.2 bt, sd⟩] at hb
        cases hb
      · rw [if_neg sd] at st
        have : e.2.2 = false := un
        rw [st] at this; cases this

theorem ideal_mark (law : KeyLaw) (h : IsMake a.transcript.task) (l : ℝ≥0∞) (hl : 1 ≤ l) (lt : l ≠ ⊤) :
    avg (w.idealOn Task.blurred a κ) (fun aim => if KeyFine g aim then 1 else l) ≤ (1 + 12 * l) / 13 := by
  obtain ⟨ρ, ht⟩ := h
  obtain ⟨e, rfl⟩ : ∃ e, l = 1 + e := ⟨l - 1, (add_tsub_cancel_of_le hl).symm⟩
  let F (ω : Omega) (s : Pair) (qm : Moulin.Proof.Quotient) : ℝ≥0∞ :=
    if Lives (bits (G.params ρ).row s) (opened (g (.a (rhoOf ω))) s qm) then 0 else 1
  show mean _ _ ≤ _
  simp only [World.idealOn, ht, mean_bind', mean_bind, mean_map, mean_pure']
  refine (mean_mono _ fun s hs => mean_mono _ fun qm _ => mean_mono _ fun ω _ => mean_le _ (c := 1 + e * F ω s qm) fun u _ => mean_le _ fun x _ => ?_).trans ?_
  · simp only [F]
    split_ifs with h1 h2 h2
    · simp
    · exact le_self_add
    · refine absurd ?_ h1
      have om : (fun l : Fin 12 => (ofP (nth ω) l : Twin).1) = ω := funext fun l => by simp [ofP, nth, l.2]
      obtain ⟨hb, hr⟩ := h2
      refine ⟨?_, ?_, fun c hc => ?_, fun k hk => ?_⟩
      · show (ofP (nth ![(bits (G.params ρ).row s).1.toNat, (bits (G.params ρ).row s).2.toNat]) 0 : Twin).1 = 1
        rw [hb]; simp [ofP, nth]
      · show (ofP (nth ![(bits (G.params ρ).row s).1.toNat, (bits (G.params ρ).row s).2.toNat]) 1 : Twin).1 = 1
        rw [hb]; simp [ofP, nth]
      · show (tzOf (G.params ρ) (g (.a (rhoOf fun l : Fin 12 => (ofP (nth ω) l : Twin).1))) s qm (⟨c, hc⟩ : Fin (6 * 256))).1.val < _
        rw [om, tzOf_eq]; exact hr _
      · have rng := OneKey.key_range s hs
        have e : centredP (fun i => (cut (2944, 0) (keyAndGram (G.params ρ).row s) i).1) = s :=
          centredP_eq (fun n hn => (if_pos (show n < 2944 by omega)).trans (plain_P _ s hn)) fun n => (flat_small rng n).trans (by norm_num)
        show |(centredP fun i => (cut (2944, 0) (keyAndGram (G.params ρ).row s) i).1).1 ⟨k, hk⟩| ≤ 4
        rw [e]; exact size_le_iff_abs.1 rng.1 _
    · simp
  simp only [mean_add, mean_const, mean_mul]
  have : (mean keyLaw fun s => mean (unif Moulin.Proof.Quotient) fun qm => mean (unif Omega) fun ω => F ω s qm) ≤ 12 / 13 := by
    simp only [mean_comm (unif Moulin.Proof.Quotient) (unif Omega)]
    rw [mean_comm]
    exact mean_le _ fun ω _ => law _ _
  refine (add_le_add le_rfl (mul_le_mul_right this e)).trans_eq ?_
  rw [mul_add, ← add_assoc, ENNReal.add_div, mul_comm 12 e, mul_div_assoc]
  congr 1
  rw [show (1 + 12 * 1 : ℝ≥0∞) = 13 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]
theorem rest_mark (φ : List Bool → ℝ≥0∞) (z : State G × Bool) {x : Move G} (f : Response G → x.Reply) (next : OutputShares → List Bool)
    (hI : a.transcript.sid = some I) (hl : (w'.committed.lookup I).isSome = false) (sound : w'.Sound Task.plan a.transcript) (idx : ∃ n ∈ w'.index a.transcript, n < G.maxRuns)
    (hN : ∀ aim π u, ∀ r ∈ ((laterOn G g midHooks).enter ((w'.with I (w'.added a κ aim π + wideOf a u)).entryAt I a κ) z).support,
      marks g (w'.with I (w'.added a κ aim π + wideOf a u), r.2) = next aim) :
    avg (MoveOutcome.rest w (midMode g) z (MoveOutcome.pass (x := x) w' a κ f)) (fun r => if r.2.2.2 = true then 0 else φ (marks g (r.2.1, r.2.2))) ≤
      avg (w'.idealOn Task.blurred a κ) fun aim => φ (next aim) := by
  simp only [MoveOutcome.rest, hI, Option.elim, hl, Bool.false_eq_true, if_false]
  rw [avg_bind]
  have e1 : (midMode g).firstCommit w' a κ z = (((w'.idealOn Task.blurred a κ).bind fun aim => (unif (Table G)).bind fun π =>
      (each 1301 fun _ => gauss sW).map fun u => (w'.added a κ aim π + wideOf a u, z)) : PMF ((Party G → OutputShares) × (laterOn G g midHooks).σ)) := by
    simp only [midMode, midOn, mode', sound, not_true_eq_false, and_false, if_false, idx, if_true, Above.pick]
    unfold Above.pick
    show (PMF.map (fun v => (v, z)) ((w'.idealOn Task.blurred a κ).bind fun aim => (unif (Table G)).bind fun π => PMF.pure (w'.added a κ aim π))).bind
      (fun y : (Party G → OutputShares) × (State G × Bool) => (PMF.map (fun u => (u, y.2)) (each 1301 fun _ => gauss sW)).bind
        fun y' : (Fin 1301 → ℤ) × (State G × Bool) => PMF.pure (y.1 + wideOf a y'.1, y'.2)) = _
    simp only [PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rfl
  change avg (PMF.map _ ((midMode g).firstCommit w' a κ z)) _ ≤ _
  rw [avg_map', e1, avg_bind]
  refine avg_mono' _ fun aim ha => avg_le_of _ _ _ fun y hy => ?_
  simp only [Function.comp]
  rw [PMF.mem_support_bind_iff] at hy
  obtain ⟨π, -, hy⟩ := hy
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  refine avg_le_of _ _ _ fun r hr => ?_
  obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  split_ifs with h
  · exact zero_le
  · dsimp only
    rw [hN aim π u r' hr']

def weight (R : ℕ) (l : ℝ≥0∞) (L : List Bool) : ℝ≥0∞ := if L.length ≤ R then l ^ L.count true * ((1 + 12 * l) / 13) ^ (R - L.length) else 0
theorem mark_step (law : KeyLaw) (hG : G.Ok) (R : ℕ) {l : ℝ≥0∞} (hl : 1 ≤ l) (lt : l ≠ ⊤) {z : World G × State G × Bool} (h : Reached (g := g) z)
    (un : z.2.2 = false) (x : Move G) : avg (step Task.plan (midMode g) x z)
      (fun r => if r.2.2.2 = true then 0 else weight R l (marks g r.2)) ≤ weight R l (marks g z) := by
  obtain ⟨w, s, b⟩ := z
  obtain rfl : b = false := un
  obtain ⟨ds, W, -⟩ := invM hG logged_carriedM h rfl
  have e := step_parts g x w (s, false)
  erw [e]
  erw [avg_bind]
  refine avg_le_of _ _ _ fun y hy => ?_
  cases hb : makeOf y with
  | none =>
    refine avg_le_of _ _ _ fun r hr => ?_
    split_ifs with d
    · exact zero_le
    · exact (congrArg _ (rest_marks hG h hy hb r hr (by simpa using d))).le
  | some ξ =>
    have F := (fronts_holds G w s.takes x hG W.sane).2 y hy
    cases y with
    | said => cases hb
    | late => cases hb
    | pass w' a κ f =>
      obtain ⟨I, P⟩ := F
      simp only [makeOf] at hb
      split_ifs at hb with c
      obtain ⟨⟨I', hI', lk⟩, bt, sd⟩ := c
      obtain rfl : I = I' := Option.some.inj (P.run.2.2.symm.trans hI')
      have pw : w'.committed = w.committed := P.grows.passed
      have lk' : w.committed.lookup I = none := pw ▸ lk
      refine (rest_mark (weight R l) (s, false) f (fun aim => decide (¬ KeyFine g aim) :: marks g (w, s, false)) P.run.2.2
        (by rw [lk]; rfl) sd (first_index hG W P lk') fun aim π u r hr => ?_).trans ?_
      · have W' := well_new hG W P lk' sd r hr
        exact (marks_snoc (z := (w, s, false)) (congrArg (· ++ [(I, _)]) pw) fun no m =>
          markAt_stays hG W W' (by rw [World.with, pw, List.getElem?_append_left m]) m false r.2.2).trans
          (congrArg (·.toList ++ marks g (w, s, false)) (markAt_new hG W pw (isMake_iff.1 bt) W' r.2.2))
      generalize marks g (w, s, false) = L
      by_cases room : L.length + 1 ≤ R
      swap
      · exact avg_le_of _ _ _ fun aim _ => (if_neg room).le.trans zero_le
      have one (aim : OutputShares) : weight R l (decide (¬ KeyFine g aim) :: L) =
          l ^ L.count true * ((1 + 12 * l) / 13) ^ (R - (L.length + 1)) * if KeyFine g aim then 1 else l := by
        by_cases hf : KeyFine g aim <;> simp [weight, room, hf, pow_succ, mul_right_comm]
      simp only [one]
      refine (mean_mul ..).trans_le ((mul_le_mul_right (ideal_mark law (isMake_iff.1 bt) l hl lt) _).trans_eq ?_)
      rw [weight, if_pos (by omega), show R - L.length = R - (L.length + 1) + 1 by omega, pow_succ, mul_assoc]
theorem mark_of_spoilt (hG : G.Ok) (W : Well w g s ds) {ρ} (hρ : (G.members ρ).Nonempty) (h : Spoilt g ρ no s) (l : Bool) :
    no < w.committed.length ∧ markAt g (w, s, l) no = some true := by
  obtain ⟨o, ho, bad⟩ := h
  have ok : (Task.keygen ρ : Task G).Ok := ⟨Subset.refl _, hρ, ((hG.2 ρ).2.2.resolve_left hρ.ne_empty).2.1, trivial⟩
  have tie (j) (hj : j ∈ G.members ρ \ G.corrupt) : ∃ C, (w.crowds ds)[no]? = some C ∧ C.t = .keygen ρ ∧ ∀ n, n ≠ .wideMask → n ≠ .part → o j n = C.E j n := by
    obtain ⟨a, ha, rfl, own, ht⟩ := ho j hj
    obtain ⟨C, hC, F⟩ := W.tidy.runs a ha
    rw [own] at hC
    obtain ⟨u, e⟩ := F.own
    rw [own] at e
    refine ⟨C, hC, F.under.1.t.symm.trans ht, fun n h1 h2 => (congrFun e n).trans ?_⟩
    rw [Pi.add_apply, Pi.single_eq_of_ne h1, add_zero, Crowd.owns]
    split_ifs
    exacts [update_of_ne h2 .., rfl]
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG ok
  obtain ⟨C, hC, ct, -⟩ := tie j₀ hj₀
  have hC' := hC
  rw [Up.crowds_get, Option.map_eq_some_iff] at hC'
  obtain ⟨D, hD, rfl⟩ := hC'
  have hb : IsMake D.base.task := by
    have : (D.base.afterCommit.task matches .keygen _) = true := by rw [show D.base.afterCommit.task = .keygen ρ from ct]
    rw [Transcript.after_t] at this
    rcases e : D.base.task with ρ | ⟨_, _, _, _ | _, _⟩ | _ <;> rw [e] at this <;> first | exact ⟨_, rfl⟩ | cases this
  refine ⟨W.owes.length ▸ (List.getElem?_eq_some_iff.1 hD).1, (markAt_eq hG W.sane (pins_of W hD) hb).trans
    (congrArg some (decide_eq_true fun f => bad ((fine_congr fun n _ h2 h3 => ?_).1 f)))⟩
  rw [Crowd.tot, ct]
  refine total_congr fun j hj => ?_
  obtain ⟨C', hC', -, e⟩ := tie j hj
  cases hC.symm.trans hC'
  exact (e n h2 h3).symm
theorem count_of_many (hG : G.Ok) (W : Well w g s ds) {ρ n} (hρ : (G.members ρ).Nonempty) (h : ManySpoilt g ρ n s) (l : Bool) :
    n ≤ (marks g (w, s, l)).count true := by
  obtain ⟨N, hn, hN⟩ := h
  rw [marks, List.count_filterMap, List.countP_eq_length_filter]
  refine hn.trans ((card_le_card fun no m => ?_).trans (List.toFinset_card_le _))
  obtain ⟨h1, h2⟩ := mark_of_spoilt hG W hρ (hN no m) l
  exact List.mem_toFinset.2 (List.mem_filter.2 ⟨List.mem_reverse.2 (List.mem_range.2 h1), by simp [h2]⟩)

theorem spoiltRare_of (law : KeyLaw) : SpoiltRare := by
  intro G α g A ρ n l R hG hρ hl calls
  have hl' : (1 : ℝ≥0∞) ≤ l := by exact_mod_cast hl
  have lt : (l : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top l
  have c1 : (1 : ℝ≥0∞) ≤ (1 + 12 * l) / 13 := by
    rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num)), one_mul, show (13 : ℝ≥0∞) = 1 + 12 * 1 by norm_num]
    gcongr
  have main (k : ℕ) (calls : Law.Calls opensKey A k) (z : World G × State G × Bool) (h : Reached (g := g) z) (few : cnt 0 z.1 + k ≤ R) : Hop.val (step Task.plan (midMode g))
      (fun (_ : α) z => if z.2.2 = false ∧ ManySpoilt g ρ n z.2.1 then 1 else 0) A z ≤
      ((l : ℝ≥0∞) ^ n)⁻¹ * if z.2.2 = true then 0 else weight R l (marks g z) := by
    clear * - law hG hρ hl' lt c1 calls h few
    induction A generalizing z k with
    | ret a =>
      refine (val_ret ..).trans_le ?_
      split_ifs with h1 h2 h2
      · rw [h1.1] at h2; cases h2
      · obtain ⟨w, s, b⟩ := z
        obtain ⟨ds, W, -⟩ := invM hG logged_carriedM h h1.1
        rw [← ENNReal.inv_mul_cancel (pow_ne_zero n (zero_lt_one.trans_le hl').ne') (ENNReal.pow_ne_top lt)]
        refine mul_le_mul_right ((pow_le_pow_right₀ hl' (count_of_many hG W hρ h1.2 b)).trans ?_) _
        rw [weight, if_pos (((length_marks _).trans_le (length_keysOf _)).trans ((makes_le_cnt hG W.sane).trans (le_of_add_le_left few)))]
        exact le_mul_of_one_le_right' (one_le_pow_of_one_le' c1 _)
      all_goals exact zero_le
    | draw p f ih => exact (val_draw ..).trans_le (avg_le_of _ _ _ fun b hb => ih b _ (calls b hb) z h few)
    | ask x f ih =>
      refine (val_ask ..).trans_le ?_
      refine (avg_mono' _ fun r hr => ih r.1 _ (calls.2 r.1) r.2 (Relation.ReflTransGen.tail h
        ⟨x, by cases x with | online y => cases y <;> simp [CoordRuns.Holds] | _ => simp [CoordRuns.Holds], r.1, hr⟩)
        (by have := cnt_moves (moves_of hG (planned G hG) hr); have := calls.1; dsimp only at *; omega)).trans
        ((mean_mul ..).trans_le (mul_le_mul_right ?_ _))
      split_ifs with d
      · exact avg_le_of _ _ _ fun r hr => (if_pos (mid_lost_stays x z d r hr)).le
      · exact mark_step law hG R hl' lt h (by simpa using d) x
  refine (main R calls _ .refl (by simp [cnt, World.empty])).trans_eq ?_
  show ((l : ℝ≥0∞) ^ n)⁻¹ * weight R l [] = _
  simp [weight, div_eq_mul_inv, mul_comm]
end MoulinHelped.Live
