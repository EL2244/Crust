import MoulinHelped.Adaptive.Proof.SplitFillBase
/-! # The parties of a set fall -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Apart (Went plays)
namespace Fill
variable {G : Setup} {g : Oracles} {z : Stand G} {j i : Party G} {C D : Finset (Party G)} {no k : ℕ} {I : SessionId G} {m : Shot G}

def ended (j : Party G) (a : OnlineRun G) : OnlineRun G := if a.party = j then { a with wait := none, result := none } else a
theorem runs_fall : (z.without j).s.runs = z.s.runs.map (ended j) := rfl
theorem like_ended (a : OnlineRun G) : Like a (ended j a) ∧ (ended j a).own = a.own := by
  unfold ended; split_ifs <;> exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
theorem shares_fall : (z.without j).s.sharesOf = z.s.sharesOf := by
  funext no i
  rw [State.sharesOf, State.sharesOf, runs_fall, List.find?_map]
  have e : ((fun b : OnlineRun G => decide (b.party = i ∧ b.own.1 = no)) ∘ ended j) = fun b => decide (b.party = i ∧ b.own.1 = no) :=
    funext fun b => by simp only [comp, (like_ended b).1.1, (like_ended b).2]
  rw [e]
  generalize z.s.runs.find? _ = o
  rcases o with _ | b
  exacts [rfl, congrArg Prod.snd (like_ended b).2]
theorem quiet_fall : Quiet z.s (z.without j).s :=
  ⟨fun a ha => ⟨_, List.mem_map_of_mem ha, (like_ended a).1⟩,
    fun _ hb _ _ _ _ _ => let ⟨a, ha, e⟩ := List.mem_map.1 hb; ⟨a, ha, e ▸ (like_ended a).1⟩,
    fun _ _ _ => by rw [points, points, shares_fall]⟩
theorem has_fall : Has (z.without j).s no i ↔ Has z.s no i := by
  refine ⟨fun ⟨b, hb, e1, e2⟩ => ?_, quiet_fall.has⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  exact ⟨a, ha, (like_ended a).1.1.symm.trans e1, (like_ended a).1.2.1.symm.trans e2⟩
theorem tries_fall (h : Tries g (z.without j).s k I m) : Tries g z.s k I m := by
  obtain ⟨b, hb, h⟩ := h
  rw [runs_fall, List.getElem?_map] at hb
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hb
  unfold ended at h
  split_ifs at h
  · obtain ⟨-, -, -, _, _, _, e⟩ := h
    cases e
  · exact ⟨a, ha, h⟩
theorem leave_same (a : PrepRun G) : (z.leave j a).party = a.party ∧ (z.leave j a).transcript = a.transcript := ⟨rfl, rfl⟩
theorem masks_fall : masks (z.without j) no i = masks z no i := by
  unfold masks
  show z.w.committed[no]?.elim 0 _ = _
  rcases z.w.committed[no]? with _ | y
  · rfl
  simp only [Option.elim, without_runs, List.find?_map]
  show ((z.w.runs.find? fun b => b.party = i ∧ b.transcript.sid = some y.1).map (z.leave j)).elim 0 _ =
    (z.w.runs.find? fun b => b.party = i ∧ b.transcript.sid = some y.1).elim 0 _
  generalize z.w.runs.find? _ = o
  rcases o with _ | b
  · simp only [Option.map_none, Option.elim]
  · simp only [Option.map_some, Option.elim]
    rw [without_own]
theorem soon_fall : soon (z.without j) no i = soon z no i := by
  simp only [soon, has_fall, masks_fall, points, shares_fall]
theorem owed_fall {t : Task G} (ne : i ≠ j) (h : Owed z no t i) : Owed (z.without j) no t i := by
  refine h.imp has_fall.2 fun ⟨n, y, hy, b, hb, e1, e2, e3⟩ => ⟨n, y, hy, z.leave j b, List.mem_map_of_mem hb, e1, e2, ?_⟩
  show (if b.party = j then none else b.wait).isSome
  rwa [if_neg (e1 ▸ ne)]
theorem caps_fall (h : CapsAt z D) : CapsAt (z.without j) D := by
  refine ⟨fun t => ?_, h.2⟩
  rw [without_runs, List.countP_map]
  exact h.1 t
theorem spoilt_fall (hj : j ∈ C) : SpoiltAt C z.s → SpoiltAt C (z.without j).s := by
  refine @spoilt_congr G _ _ (Bad.of C) ?_ rfl
  show (z.s.runs.map (ended j)).filter _ = z.s.runs.filter _
  rw [List.filter_map]
  have e : ((fun b : OnlineRun G => decide (b.party ∉ C)) ∘ ended j) = fun b => decide (b.party ∉ C) :=
    funext fun b => by simp only [comp, (like_ended b).1.1]
  rw [e]
  refine (List.map_congr_left fun b hb => ?_).trans (List.map_id _)
  exact if_neg fun c : b.party = j => of_decide_eq_true (List.mem_filter.1 hb).2 (c ▸ hj)
theorem fires_fall (hj : j ∈ C) (h : Fires g z C k I m) : Fires g (z.without j) C k I m := by
  obtain ⟨a, of, x, sm, co, seat, te, sid, un, ow, ea⟩ := h
  obtain ⟨ha, P, f, q, tk, hd, st⟩ := (@coming_some G g _ _ (Bad.of z.fallen) ..).1 co
  let _ := Bad.of C
  refine ⟨a, of, x, sm, (@coming_some G g _ _ (Bad.of (z.without j).fallen) ..).2 ⟨?_, P, f, q, take_more ?_ tk, hd, st⟩, seat, te, sid,
    quiet_fall.unsent un, fun i hi => owed_fall (fun c => (mem_sdiff.1 hi).2 (c ▸ hj)) (ow i hi), quiet_fall.each (fun _ _ => soon_fall.symm) ea⟩
  · rw [runs_fall, List.getElem?_map, ha, Option.map_some, ended, if_neg fun c : a.party = j => (mem_sdiff.1 seat).2 (c ▸ hj)]
  · rw [Stand.fallen_without]; exact subset_insert ..
theorem flag_same {z' : Stand G} (h : z'.w.committed = z.w.committed) (b : Bool) : (b || decide (z.Spoils z')) = b := by
  rw [decide_eq_false fun c => absurd c.1 (h ▸ lt_irrefl _), Bool.or_false]
/-- What the falls of the parties of l leave. -/
def Fallen (g : Oracles) (z z' : Stand G) (l : List (Party G)) : Prop :=
  (Reach g z → Reach g z') ∧ z'.s.runs.length = z.s.runs.length ∧ (∀ k I m, Tries g z'.s k I m → Tries g z.s k I m) ∧
  ∀ C, Open z C → (∀ j ∈ l, j ∈ C) → Open z' C ∧ z.fallen ∪ l.toFinset ⊆ z'.fallen ∧ (NiceAt C z'.s → NiceAt C z.s) ∧
    (BrokenAt C z'.s → BrokenAt C z.s) ∧ (SpoiltAt C z.s → SpoiltAt C z'.s) ∧ ∀ k I m, Fires g z C k I m → Fires g z' C k I m
theorem fell_all (l : List (Party G)) : ∀ (z : Stand G) b, ∀ y ∈ (lawWith (flags g) (fell l) ((z, ()), b)).support,
    y.2.2 = b ∧ Fallen g z y.2.1.1 l := by
  induction l with
  | nil =>
    intro z b y hy
    rw [mem_ret hy]
    exact ⟨rfl, id, rfl, fun _ _ _ => id, fun C o _ => ⟨o, by simp, id, id, id, fun _ _ _ => id⟩⟩
  | cons j l ih =>
    intro z b y hy
    obtain ⟨r, hr, hy⟩ := mem_ask (x := .fall j) hy
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    by_cases may : z.May j
    · simp only [if_pos may] at hy
      rw [flag_same (z := z) (z' := z.without j) rfl] at hy
      obtain ⟨e, h1, h2, h3, h4⟩ := ih _ _ y hy
      refine ⟨e, fun re => h1 (re.tail (.fall j may)), h2.trans (List.length_map ..), fun k I m t => tries_fall (h3 k I m t), fun C o sub => ?_⟩
      have hj := sub j List.mem_cons_self
      obtain ⟨o', s', n', b', p', f'⟩ := h4 C ⟨by rw [Stand.fallen_without]; exact insert_subset hj o.1, o.2.1, fun D hD => caps_fall (o.2.2 D hD)⟩
        fun i hi => sub i (List.mem_cons_of_mem _ hi)
      refine ⟨o', ?_, fun n => @Quiet.nice G _ _ (Bad.of C) quiet_fall (fun _ _ => has_fall.1) (n' n),
        fun n => @Quiet.broken G _ _ (Bad.of C) quiet_fall (b' n), fun n => p' (spoilt_fall hj n), fun k I m n => f' k I m (fires_fall hj n)⟩
      rwa [Stand.fallen_without, insert_union, ← union_insert, ← List.toFinset_cons] at s'
    · simp only [if_neg may] at hy
      rw [flag_same rfl] at hy
      obtain ⟨e, h1, h2, h3, h4⟩ := ih _ _ y hy
      refine ⟨e, h1, h2, h3, fun C o sub => ?_⟩
      obtain ⟨o', s', rest⟩ := h4 C o fun i hi => sub i (List.mem_cons_of_mem _ hi)
      refine ⟨o', ?_, rest⟩
      have hj : j ∈ z.fallen := by_contra fun c => may ⟨c, o.2.1.mono (insert_subset (sub j List.mem_cons_self) o.1)⟩
      rwa [List.toFinset_cons, union_insert, ← insert_union, insert_eq_of_mem hj]
end Fill
theorem fells : Fells := fun G g z b P y hy => by
  obtain ⟨e, h1, h2, h3, h4⟩ := Fill.fell_all _ z b y hy
  refine ⟨e, h1, h2, h3, fun _ _ o => ?_⟩
  obtain ⟨o', s', rest⟩ := h4 _ o fun j hj => mem_union_right _ (mem_toList.1 hj)
  rw [toList_toFinset] at s'
  have f := Subset.antisymm o'.1 s'
  exact ⟨f, fun D hD => o'.2.2 D (f ▸ hD), rest⟩
end MoulinHelped.Adaptive.Rift
