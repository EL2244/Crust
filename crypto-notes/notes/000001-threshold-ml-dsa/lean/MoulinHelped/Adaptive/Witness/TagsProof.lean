import MoulinHelped.Adaptive.Witness.Reshare
import MoulinHelped.Adaptive.Witness.Tags
/-! # The tag test stops a false share after a fall -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness.Reshare
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Correct (Tables)
open MoulinHelped.Witness.Handover (olds all5 T₁ Made firstSum first_sums part_old gap_ne)
variable {G : Setup} {g : Tables}

theorem take_true [Bad] (a : OnlineRun G) (tags : List (Tag G)) (r : Broadcast G) (p : Private G) {k m b} (hw : a.wait = some k)
    (hl : a.log.head? = some (m, b)) (hs : m.spread = false) (own : r.list a.party = b.entry a.party) (hbad : p.spoiled = ∅)
    (h : ∀ j ∈ m.echo, ∃ τ ∈ tags, τ.1 = j ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = r.list j) :
    a.take tags (fun _ => False) r p = some (.inr (k r r.list)) := by
  have hf : ((m.echo.erase a.party).filter fun j => j ∈ p.spoiled ∨ j ∉ G.corrupt ∧ (False ∨
      ∀ τ ∈ tags, ¬ (τ.1 = j ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = r.list j))) = ∅ := by
    rw [filter_eq_empty_iff]
    rintro j hj (u | ⟨-, u | u⟩)
    · simp [hbad] at u
    · exact u
    · obtain ⟨τ, m, v⟩ := h j (mem_of_mem_erase hj); exact u τ m v
  simp only [Run.take, hw, hl, Option.bind_eq_bind]
  dsimp only [Option.bind]
  simp only [hs, Bool.false_eq_true, if_false]
  rw [if_neg (fun h => h.2 own), hf]
  rfl
/-- A reply that passes the tags hands the run its next steps. -/
theorem next_steps {z : Stand G} {c r p} {a : OnlineRun G} (ha : z.s.runs[c]? = some a) {q}
    (h : @Run.take (Bad.of z.fallen) G _ _ _ _ _ a z.s.tags (fun _ => False) r p = some (.inr q)) {u}
    (m : u ∈ (fixed g (z.answer (.move (.online (.next c r p))))).support) : letI := Bad.of z.fallen
    (u.1, u.2.s) ∈ (fixed g (State.settle realHooks c q
      { z.s with runs := z.s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } })).support := by
  let _ := Bad.of z.fallen
  simp only [Stand.answer, Stand.move, Early.host_online, State.answer, ha, h, Up.fixed_map, PMF.mem_support_map_iff] at m
  obtain ⟨_, ⟨y, m, rfl⟩, rfl⟩ := m
  exact m
theorem error_cut {e : Vals} (h : e = 0 ∨ OneError e) : cut (5912, 2608) e = e := by
  funext n
  obtain rfl | ⟨k, hk, x, -, rfl⟩ | ⟨k, hk, x, -, rfl⟩ := h <;> simp only [cut, ofP, ofQ, Pi.zero_apply] <;> ext <;> dsimp only <;> split_ifs <;>
    first | rfl | rw [Pi.single_eq_of_ne (show n ≠ k by omega)]
theorem error_ne {e : Vals} (h : OneError e) : e ≠ 0 := by
  obtain ⟨k, -, x, hx, rfl⟩ | ⟨k, -, x, hx, rfl⟩ := h
  · exact fun u => hx (by simpa [ofP] using congrArg Prod.fst (congrFun u k))
  · exact fun u => hx (by simpa [ofQ] using congrArg Prod.snd (congrFun u k))

theorem false_share_stops : FalseShareStops := by
  refine ⟨six, six_fit, fun g s rng hb => ?_⟩
  obtain ⟨key, c, w, st, w₁, w', s₁, no, I, D₀, hk, h⟩ := run g s rng hb (n := 2) one_le_two le_rfl
  obtain ⟨z₀, b⟩ := before rng hk h
  obtain ⟨_, p₂⟩ := h.after
  obtain ⟨xs, path⟩ := b.path
  obtain ⟨ys, z₁, pz, fol, -⟩ := Early.follow_path (still_of_path (G := six) (C := ∅) p₂.1)
    (((up_len (G := six) (C := ∅)).trans h.len.2).trans ((up_len (G := six) (C := ∅)).trans h.len.1).symm).le
    (fun x m c ts u => (shut p₂ x m c ts u).2) b.calm b.follows
  let o : PartyState six := ⟨fun i => (upTable (C := ∅) T₁ 1 i, upTable (C := ∅) T₁ i 1), 0, 0⟩
  have sum : ∑ i ∈ (olds ∪ six.members 1).erase 1, firstSum c i + handedOver (G := six) (.reshare olds key.up 1) 1 (curve 1 c (six.point 1)) o = cut (5912, 2608) (c 0) := by
    have e := part_old (key := key) (i := 1) (by decide) (o := o.down ∅) (funext fun l => Prod.ext (funext fun u => by simp [o, PartyState.down, downPair, upTable])
      (funext fun u => by simp [o, PartyState.down, downPair, upTable]))
    have : handedOver (G := six) (.reshare olds key.up 1) 1 (curve 1 c (six.point 1)) o = firstSum c 1 := by
      rw [handedOver, firstSum, if_pos (by decide)]
      rw [← up_outputs (G := six), ← up_plan (G := six), ← up_curve (G := six)] at e
      exact congrArg _ ((congrArg (_ + ·) e).trans (add_zero _))
    rw [this, sum_erase_add _ _ (by decide), ← first_sums]
    exact (sum_subset subset_union_left fun j _ hj => if_neg hj).symm
  have tags : MoulinHelped.TrueTags (cut (5912, 2608) (c 0)) := (tagged_new hk).2
  refine ⟨xs, ys, z₀, z₁, key.up, olds, 1, no, c, flatAt (cut (5912, 2608) (c 0)), 1, upSid I, _, _, o, D₀.up, firstSum c, task_ok hk.home, rfl, rfl, path, b.falls, b.holds,
    b.task, b.waits, by decide, b.fall, b.share, b.row, pz, by rw [Adaptive.up_sid, h.sid]; rfl, fun i hi => ?_, unit_tag hk, rfl, tagged_new hk, fun e he => ?_⟩
  · obtain ⟨a, ha, e₁, e₂, e₃⟩ := h.first i (mem_erase.1 hi).2
    obtain ⟨n, hn⟩ := List.getElem?_of_mem ha
    obtain ⟨-, -, f, k⟩ := fol
    refine ⟨upOnline a, List.mem_of_getElem? (k.runs n _ ((List.getElem?_map ..).trans (congrArg _ hn)) fun q => (mem_erase.1 hi).1 (e₁.symm.trans q)), e₁,
      congrArg (MoulinHelped.Transcript.up (G := six) (C := ∅)) e₂, ?_⟩
    rw [← e₃]; exact List.map_map ..
  obtain ⟨_, s₂, D, p₃, same, past, ⟨r₀, hr₀, sum₀⟩, last⟩ := h.test e (error_cut he)
  obtain ⟨zs, z₂, pz₂, ⟨fz, -, f, k⟩, -⟩ := Early.follow_path (still_of_path (G := six) (C := ∅) p₃.1) le_rfl
    (fun x m c ts u => (shut p₃ x m c ts u).2) (by have := b.calm; simp only [upGame, up_side, h.fast] at this ⊢; exact this) fol
  have old (y) (hy : y ∈ (MoulinHelped.State.up (G := six) (C := ∅) st).stored) : y.2.1.committee ≠ 1 := by
    obtain ⟨y, m, rfl⟩ := List.mem_map.1 hy
    exact fun q => absurd ((hk.only y m).1.symm.trans q) (by decide)
  have gap : MoulinHelped.tagGap 1 (cut (5912, 2608) (c 0) + e) = 0 ↔ e = 0 := ⟨fun u => he.resolve_right fun v =>
    gap_ne tags ((MoulinHelped.parts_cut _).2.1.trans hk.tag) v u, fun u => by rw [u, add_zero]; exact tags.gap _⟩
  have ne (i) (hi : i ∈ six.members 1) : i ≠ 1 := by rintro rfl; exact absurd (new ▸ hi) (by decide)
  refine ⟨zs, z₂, D.up, fun _ => narrow (MoulinHelped.tagGap 1 (cut (5912, 2608) (c 0) + e)), pz₂, fz, fun y hy => ?_,
    (List.map_drop ..).symm.trans (congrArg _ past), ⟨MoulinHelped.Broadcast.up (G := six) (C := ∅) r₀, (List.getElem?_map ..).trans (congrArg _ hr₀), by rw [sum]; exact sum₀⟩,
    ⟨flatAt _, fun _ _ => (curve_flat ..).symm, by rw [flatAt, if_pos rfl, wide_narrow]; exact gap⟩, fun i hi => ?_⟩
  · by_cases q : y.1 = 1
    · exact old y (by have := k.mine y hy q; rwa [show z₀.s.stored = _ from congrArg (·.2.stored) b.same] at this)
    · have := k.stored ▸ List.mem_filter.2 (⟨hy, decide_eq_true q⟩ : y ∈ z₂.s.stored ∧ decide (y.1 ≠ 1) = true)
      have := List.mem_of_mem_filter this
      simp only [upGame, up_stored, same] at this
      exact old y this
  obtain ⟨n, a, m, body, next, ha, e₁, e₂, len, res, wait, head, entry, echo, spread, -, step⟩ := last i hi
  have ha' : z₂.s.runs[f n]? = some (upOnline a) := k.runs n _ ((List.getElem?_map ..).trans (congrArg _ ha)) fun q => ne i hi (e₁.symm.trans q)
  have head' : (upOnline (G := six) (C := ∅) a).log.head? = some (m.up downShares, body.up) := (List.head?_map ..).trans (congrArg _ head)
  refine ⟨f n, _, ha', e₁, congrArg (MoulinHelped.Transcript.up (G := six) (C := ∅)) e₂, (List.length_map _).trans len, ⟨_, head', entry⟩, fun r p hl hp u hu => ?_⟩
  have tk' := @take_true six (Bad.of z₂.fallen) (upOnline a) z₂.s.tags r p _ _ _ (congrArg (Option.map _) wait) head' spread
    ((congrArg r.list e₁).trans ((hl i hi).trans (congrFun entry _).symm)) hp fun j hj => by
      have hj : j ∈ six.members 1 := (echo.subset hj :)
      obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, t, -⟩ := last j hj
      exact ⟨_, k.tags _ (List.mem_map_of_mem (f := upTag) t) (ne j hj), rfl, congrArg (MoulinHelped.Transcript.up (G := six) (C := ∅)) e₂.symm, (hl j hj).symm⟩
  have hu := next_steps ha' tk' hu
  have lt := (List.getElem?_eq_some_iff.1 ha').1
  have := step (r.down ∅) r.list hl
  simp only [gap] at this
  split_ifs at this ⊢ with z
  · obtain ⟨sh, f', k', e₃, e₄⟩ := this
    simp only [e₃, MoulinHelped.PartySteps.up, MoulinHelped.Ask.up, State.settle, List.getElem?_set_self lt, Option.elim_some, realHooks, id, State.serve, pure_bind,
      Option.getD_some, Up.fixed_pure, PMF.mem_support_pure_iff] at hu
    rw [show u.2.s.stored = _ from congrArg (·.2.stored) hu, curve_flat]
    simp only [upOnline, MoulinHelped.Run.up, shares_down_up, e₄, e₁, z, add_zero]
    rfl
  · simp only [this, MoulinHelped.PartySteps.up, State.settle, Up.fixed_pure, PMF.mem_support_pure_iff] at hu
    obtain ⟨e₃, e₄⟩ := Prod.mk.inj hu
    rw [e₄]
    refine ⟨e₃, rfl, fun x hx => ?_⟩
    cases (List.getElem?_set_self lt).symm.trans hx
    exact ⟨rfl, congrArg (Option.map _) res⟩
end MoulinHelped.Adaptive.Witness.Reshare
