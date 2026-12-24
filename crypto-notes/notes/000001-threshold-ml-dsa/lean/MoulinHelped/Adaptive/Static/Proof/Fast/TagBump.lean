-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagBump`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TagBlind
import MoulinHelped.Adaptive.Static.Proof.Fast.TagBumpCrowd
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Hand
open Moulin.Engine (nth)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {C : Crowd G} {i j : Party G} {d : Transcript G}
  {ε : ℕ → Vals} {k : ℕ}

structure Loose (s : State G) (C : Crowd G) (k : ℕ) (e : Vals) : Prop where
  tests : Tests C
  step : k ∈ Icc 2 5
  none : ∀ τ ∈ s.tags, ¬ AtStep C τ.2.1 k
  free : Free C k e
  first : cut (48, 96) e = 0 ∨ 3 ≤ k ∧ ∃ i d, s.Reached C i d ∧ AtStep C d k
section
variable {cs : List (Crowd G)} {e : Vals} (hG : G.Ok) (T : s.Tidy g cs) (hC : C ∈ cs) (L : Loose s C k e)
include hG T hC L
theorem Loose.at_le (r : s.Reached C i d) : C.at d ≤ C.lag k := not_lt.1 fun h =>
  let ⟨τ, hτ, st⟩ := some_tag hG T hC L.tests r (Icc_subset_Icc_right (by decide) L.step) h; L.none τ hτ st
theorem Loose.tag_lt (r : s.Reached C i d) (h : s.Tagged i d) : C.at d < C.lag k :=
  (L.at_le hG T hC r).lt_of_ne fun x => let ⟨τ, hτ, _, e⟩ := h; L.none τ hτ (e ▸ ⟨r.under, x⟩)
theorem Loose.body (r : s.Reached C i d) {f k₀} (hf : (C.flow g i d).head g = .send f k₀) (tag : i ∈ f.echo → s.Tagged i d)
    (zero : C.at d = 0 → ∃ a ∈ s.runs, a.own.1 = C.no ∧ a.party = i ∧ a.transcript = d) (o : OutputShares) : f.body (o + lump C.t e i) = f.body o := by
  by_cases hi : i ∈ C.t.testers
  swap
  · rw [lump_out (.inl hi), add_zero]
  have ok := (crowd_facts T hC).1
  have off (y) (hy : y ≠ .tagTest) : (o + lump C.t e i) y = o y := by rw [Pi.add_apply, lump_ne _ _ _ hy, add_zero]
  have early := early_gap (o := o) (γ := lump C.t e i) fun y hy => lump_ne _ _ _ (by rintro rfl; simp at hy)
  have one (h0 : C.at d = 0) : firstSum C i (o + lump C.t e i) = firstSum C i o := by
    refine firstSum_congr off ?_
    rcases L.first with z | ⟨h3, i', d', r', st⟩
    · rw [Pi.add_apply, lump_at L.tests hi, ← cutL_apply, map_add, map_smul, cutL_apply, cutL_apply, z, smul_zero, add_zero]
    · obtain ⟨a, ha, no, rfl, rfl⟩ := zero h0
      obtain ⟨τ, hτ, e1, e2⟩ := tagged_at T hC L.tests r' (k := 2) (by decide) (st.2 ▸ lag_lt (by decide) h3)
        (mem_sdiff.2 ⟨hi, (mem_sdiff.1 r.seat).2⟩)
      obtain ⟨-, -, b, hb, no', sb, pre⟩ := tag_under T hC hτ e2.1
      obtain rfl := one_run T hC L.tests hb ha no' no (sb.trans e1)
      have := Crowd.at_mono (C := C) pre
      have := (lag_bounds (C := C) 2).1
      have := e2.2
      omega
  have D := C.does g i d
  generalize (C.flow g i d).asks g = l at D
  rw [hf] at D
  generalize eq : PartySteps.send f k₀ = p at D
  cases D with
  | key0 m h => cases eq; have := one h; rw [firstSum, if_pos (new_make m)] at this; exact congrArg (fun v => ({ sum := v } : Message G)) this
  | hand0 m h =>
    cases eq; have := one h
    rw [firstSum, if_neg (new_hand ok m), show land C.t = _ from congrArg land m] at this
    exact congrArg (fun v => ({ sum := v } : Message G)) this
  | key1 => cases eq; simp only [upList, (early 0 0).1]
  | key2 => cases eq; simp only [spreadSent, (early _ 0).2.1]
  | key3 => cases eq; simp only [restSent, upList, (early 0 _).2.2]
  | @tag k' _ hk' hn =>
    cases eq
    have lt := L.tag_lt hG T hC r (tag hi)
    have : k' < k := by_contra fun n => absurd (hn ▸ lt) (not_lt.2 ((lag_bounds k).2 k' (not_lt.1 n)))
    simp only [Crowd.tagSent, upList, lump_test L.tests hi, entry_free ok L.free (mem_Icc.1 hk').1 this (mem_Icc.1 L.step).2]
  | store => cases eq; rfl
  | report | fail | load2 => cases eq
  | load0 m | load1 m | wave3 m | wave4 m | wave5 m | wave6 m | wave7 m | wave8 m => exact absurd (by rw [m]) L.tests
theorem Loose.flow (r : s.Reached C i d) : (turned e C).flow g i d = C.flow g i d :=
  flow_free hG (crowd_facts T hC).1 L.tests L.free (mem_Icc.1 L.step).2 (L.at_le hG T hC r)
theorem Loose.reached {s' : State G} (tags : s.tags ⊆ s'.tags) (r : s.Reached C i d) : s'.Reached (turned e C) i d :=
  reached_free hG (crowd_facts T hC).1 L.tests L.free (mem_Icc.1 L.step).2 (L.at_le hG T hC r) tags r
theorem Loose.no_store (r : s.Reached C i d) {key share} : Ask.store key share ∉ (C.flow g i d).asks g := fun h => by
  have := (store_of h).2.1; have := L.at_le hG T hC r
  have := lag_lt (C := C) (k := k) (k' := 6) (by have := mem_Icc.1 L.step; omega) (by have := mem_Icc.1 L.step; omega); omega
theorem Loose.no_report (r : s.Reached C i d) {key} : Ask.report key ∉ (C.flow g i d).asks g := fun h => by
  have le := L.at_le hG T hC r
  have D := C.does g i d
  generalize (C.flow g i d).head g = p, (C.flow g i d).asks g = l at D h
  cases D with
  | report _ hn => have := lag_lt (C := C) (k := k) (k' := 7) (by have := mem_Icc.1 L.step; omega) (by have := mem_Icc.1 L.step; omega); omega
  | fail hl => exact absurd (hl _ h) (by simp)
  | _ => simp at h
theorem Loose.fine {a : OnlineRun G} (ha : a ∈ s.runs) (no : a.own.1 = C.no) (F : s.Fine g C a) {s' : State G} (tags : s'.tags = s.tags) :
    s'.Fine g (turned e C) { a with own := (a.own.1, a.own.2 + lump C.t e a.party) } := by
  have nw {d} : ¬ C.Wave d := fun h => L.tests h.1
  have nk {p} : a.result ≠ some (some p) := fun h => by
    obtain ⟨-, -, -, S, key, K, m, -⟩ := F.kept p h
    exact L.tests (by rw [m])
  refine ⟨F.under, ?_, fun k₀ hk => ?_, fun p hp => absurd hp nk, fun _ _ _ _ h => absurd h nw, fun h => absurd h nw⟩
  · obtain ⟨u, hu⟩ := F.own
    refine ⟨u, ?_⟩
    rw [Crowd.owns, if_neg (by rintro (h | ⟨p, h⟩); exacts [nw h, nk h])] at hu ⊢
    show a.own.2 + _ = (turned e C).E a.party + _
    rw [hu, seat_turned (crowd_facts T hC).1 (mem_sdiff.1 F.under.2.1).1, add_right_comm]
  · obtain ⟨r, f, hf, log, tag⟩ := F.wait k₀ hk
    refine ⟨L.reached hG T hC (tags ▸ fun _ x => x) r, f, (congrArg (PartySteps.head g) (L.flow hG T hC r)).trans hf, log.trans ?_,
      fun h => (tag h).imp fun _ x => ⟨tags ▸ x.1, x.2⟩⟩
    exact congrArg (fun b => some (f, b)) (L.body hG T hC r hf tag (fun _ => ⟨a, ha, no, rfl, rfl⟩) _).symm
end

theorem well_shift (hG : G.Ok) (W : Well w g s ds) (h : ∀ n C, (w.crowds ds)[n]? = some C → ε n = 0 ∨ ∃ k, Loose s C k (ε n)) (drawn) :
    Well ((shift w ε).world w) g { (shift w ε).state s with fast.drawn := drawn } ds := by
  have T := W.tidy
  rw [shift_state]
  set S := shift w ε
  set s' : State G := { s with runs := s.runs.map S.run, fast.drawn := drawn }
  show Well _ g s' ds
  have get := crowds_shift (ε := ε) W.owes
  have same {n C} (hC : (w.crowds ds)[n]? = some C) (z : ε n = 0) : ((S.world w).crowds ds)[n]? = some C := by
    rw [get, hC, z, Option.map_some, turned_zero]
  have run {a : OnlineRun G} {C} (hC : (w.crowds ds)[a.own.1]? = some C) :
      S.run a = { a with own := (a.own.1, a.own.2 + lump C.t (ε a.own.1) a.party) } := by rw [← lump_crowd W.owes hC]; rfl
  have still {a : OnlineRun G} (ha : a ∈ s.runs) (z : ε a.own.1 = 0) : a ∈ s'.runs :=
    List.mem_map.2 ⟨a, ha, run_zero (by rw [z, lump_zero]; rfl)⟩
  have back {n C'} (hC : ((S.world w).crowds ds)[n]? = some C') : ∃ C, (w.crowds ds)[n]? = some C ∧ C' = turned (ε n) C :=
    let ⟨C, a, b⟩ := Option.map_eq_some_iff.1 ((get n).symm.trans hC); ⟨C, a, b.symm⟩
  have batch {n C} (hC : (w.crowds ds)[n]? = some C) (b : C.t matches .batch ..) : ε n = 0 := (h n C hC).resolve_right fun ⟨_, L⟩ => L.tests b
  have re {C i d} (r : s.Reached C i d) : s'.Reached C i d := ⟨r.1, r.2, r.3, r.4, r.5, r.6⟩
  refine ⟨sane_passed W.sane (world_rids ..), owes_passed W.owes (world_rids ..),
    ⟨⟨?_, fun n C' hC => ?_⟩, fun a ha => ?_, ?_, fun τ hτ => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩, W.holds, W.keys,
    fun a ha => ?_, fun C' hC m => ?_, fun C' hC m => ?_, ⟨fun a ha C' hC sh => ?_, fun c k hk => ?_, W.shorts.once, fun j d hm => ?_⟩⟩
  · have : ((S.world w).crowds ds).map (·.base.sid) = (w.crowds ds).map (·.base.sid) := List.ext_getElem? fun n => by
      rw [List.getElem?_map, List.getElem?_map, get]; cases (w.crowds ds)[n]? <;> rfl
    rw [this]; exact T.crowds.1
  · obtain ⟨C, h₀, rfl⟩ := back hC; exact T.crowds.2 n C h₀
  · obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
    obtain ⟨C, hC, F⟩ := T.runs a ha'
    rcases h _ C hC with z | ⟨k, L⟩
    · rw [run_zero (by rw [z, lump_zero]; rfl)]
      refine ⟨C, same hC z, F.under, F.own, fun k hk => ⟨re (F.wait k hk).1, (F.wait k hk).2⟩, fun p hp => ?_, F.spent, fun wv => ?_⟩
      · obtain ⟨r, n, wt, S, key, K, h1, h2, h3, h4, h5, h6⟩ := F.kept p hp
        refine ⟨re r, n, wt, S, key, K, h1, h2, h3, h4, h5, fun b hb => ?_⟩
        obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
        exact h6 b' hb'
      · obtain ⟨b, hb, x⟩ := F.born wv; exact ⟨S.run b, List.mem_map_of_mem hb, x⟩
    · refine ⟨turned (ε a.own.1) C, (get _).trans (congrArg _ hC), ?_⟩
      rw [run hC]; exact L.fine hG T (List.mem_of_getElem? hC) ha' (T.crowds.2 _ _ hC).1.symm F rfl
  · refine List.pairwise_map.2 (T.apart.imp fun {a b} x e e' C' hC => ?_)
    obtain ⟨C, h₀, rfl⟩ := back hC
    exact x e e' C h₀
  · obtain ⟨a, ha, C, hC, seat, had, r, ⟨f, k₀, hf, he, hv⟩, st⟩ := T.tags τ hτ
    rcases h _ C hC with z | ⟨k, L⟩
    · exact ⟨a, still ha z, C, same hC z, seat, had, re r, ⟨f, k₀, hf, he, hv⟩, st⟩
    have hm := List.mem_of_getElem? hC
    have ok := (crowd_facts T hm).1
    refine ⟨S.run a, List.mem_map_of_mem ha, turned (ε a.own.1) C, (get _).trans (congrArg _ hC), seat, had,
      L.reached hG T hm (fun _ x => x) r, ⟨f, k₀, (congrArg (PartySteps.head g) (L.flow hG T hm r)).trans hf, he, ?_⟩, fun key share x => ?_⟩
    · rw [seat_turned ok (mem_sdiff.1 r.seat).1, L.body hG T hm r hf (fun _ => ⟨τ, hτ, rfl, rfl⟩) fun z => ?_, hv]
      rw [echo_of ok hf, z, echo_zero L.tests] at he; exact absurd he (notMem_empty _)
    · exact absurd (L.flow hG T hm r ▸ x) (L.no_store hG T hm r)
  · obtain ⟨a, ha, C, hC, d, share, seat, had, r, st, rest⟩ := T.recs x hx
    have z := (h _ C hC).resolve_right fun ⟨_, L⟩ => L.no_store hG T (List.mem_of_getElem? hC) r st
    exact ⟨a, still ha z, C, same hC z, d, share, seat, had, re r, st, rest⟩
  · obtain ⟨C, hC, d, r, rp⟩ := T.reports x hx
    have z := (h _ C (crowd_index T hC)).resolve_right fun ⟨_, L⟩ => L.no_report hG T hC r rp
    exact ⟨C, List.mem_of_getElem? (same (crowd_index T hC) z), d, re r, rp⟩
  · refine ⟨le_of_eq_of_le ?_ T.met.1, T.met.2⟩
    show ((s.runs.map S.run).map _).sum = _
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
    show spends _ (S.run a) = _
    unfold spends
    rw [show (S.run a).own.1 = a.own.1 from rfl, get]
    cases (w.crowds ds)[a.own.1]? <;> rfl
  · obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha; exact W.entered a ha'
  · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hC
    obtain ⟨C, h₀, rfl⟩ := back hn
    have hm := List.mem_of_getElem? h₀
    have ok := (crowd_facts T hm).1
    obtain ⟨c, hc⟩ := W.fit C hm m
    obtain ⟨ρ, mk⟩ : ∃ ρ, C.t = .keygen ρ := by
      change C.t matches .keygen _ at m; revert m; cases C.t <;> simp
    have ts : Tests C := by rw [Tests, mk]; nofun
    obtain ⟨z, hz⟩ := (zAt_deg hG ρ).map (LinearMap.toSpanSingleton Twin OutputShares (Pi.single .tagTest (ε n)))
    refine ⟨fun k => c k + z k, fun j hj x h1 h2 => ?_⟩
    have hj' : j ∈ C.t.testers := by have : j ∈ C.t.parties := (mem_sdiff.1 hj).1; rw [mk] at this ⊢; exact (testers_make ρ).symm ▸ this
    have e := congrFun (hz (G.point j)) x
    rw [curve_name] at e
    rw [turned_tester ok ts hj', Pi.add_apply, hc j hj x h1 h2, show land C.t = ρ by rw [mk]; rfl, Pi.single_smul]
    refine Eq.trans (congrArg _ e) ?_
    show _ = curve C.t.f _ _
    rw [show C.t.f = G.f ρ by rw [mk]; rfl]
    simp only [curve, Pi.add_apply, smul_add, sum_add_distrib]
  · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hC
    obtain ⟨C, h₀, rfl⟩ := back hn
    rw [batch h₀ m, turned_zero]; exact W.fits C (List.mem_of_getElem? h₀) m
  · obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
    obtain ⟨C, h₀, rfl⟩ := back hC
    exact W.shorts.runs a ha' C h₀ sh
  · obtain ⟨a, ha, C, hC, fm, rest⟩ := W.shorts.waits c k hk
    have z := batch hC fm.1.1.1
    refine ⟨a, ?_, C, same hC z, fm, rest⟩
    show (s.runs.map S.run)[c]? = _
    rw [List.getElem?_map, ha, Option.map_some, run_zero (by rw [z, lump_zero]; rfl)]
  · obtain ⟨a, ha, C, hC, seat, had, k, fm⟩ := W.shorts.marks j d hm
    have z := batch hC fm.1.1.1
    exact ⟨a, still ha z, C, same hC z, seat, had, k, fm⟩
theorem free_noted (hk : k ∈ Icc 3 5) (_ok : C.t.Ok) (e u : Vals) : Free C k (noted (C.t.receivers ≠ ∅) k C.r e u) := by
  have hk' : k = 3 ∨ k = 4 ∨ k = 5 := by have := mem_Icc.1 hk; omega
  have off {n} (h8 : n < 8) (h6 : n ≠ 6) (h : n ≠ k) (h3 : k = 3 → 2 ≤ n) : element (noted (C.t.receivers ≠ ∅) k C.r e u) n = 0 :=
    noted_off _ hk' _ _ _ h8 (absurd · h6) (by split_ifs with c; exacts [h3 c, h])
  refine ⟨fun _ => ?_, fun h => ⟨off (by decide) (by decide) (by omega) (by omega), off (by decide) (by decide) (by omega) (by omega),
    fun hn => ?_⟩, fun h => ⟨off (by decide) (by decide) (by omega) (by omega), off (by decide) (by decide) (by omega) (by omega)⟩⟩
  · refine noted_off _ hk' _ _ _ six_le.2 (fun c => not_not.2 ?_) (by have := (six_le (C := C)).1; split_ifs <;> omega)
    unfold Crowd.coinAt at c; revert c; cases C.t <;> simp [Task.receivers]
  · rw [eq_true hn]; exact more_noted _ (by omega) e u
theorem flow_turned (hG : G.Ok) (ok : C.t.Ok) (T : Tests C) {e : Vals} (F : Free C k e) (h : C.at d ≤ C.lag k) (hk : k ∈ Icc 2 5) :
    (turned e C).flow g i d = C.flow g i d := flow_free hG ok T F (mem_Icc.1 hk).2 h
theorem reached_turned (hG : G.Ok) (ok : C.t.Ok) (T : Tests C) {e : Vals} (F : Free C k e) (h : C.at d ≤ C.lag k) (hk : k ∈ Icc 2 5)
    {s' : State G} (tags : s'.tags = s.tags) (r : s.Reached C i d) : s'.Reached (turned e C) i d :=
  reached_free hG ok T F (mem_Icc.1 hk).2 h (tags ▸ fun _ x => x) r
theorem well_bump (hG : G.Ok) (W : Well w g s ds) (hC : (w.crowds ds)[C.no]? = some C) (T : Tests C) (re : s.Reached C i d)
    (st : AtStep C d k) (hk : k ∈ Icc 3 5) (un : ∀ τ ∈ s.tags, ¬ AtStep C τ.2.1 k) (e u : Vals) (drawn) :
    let v := noted (C.t.receivers ≠ ∅) k C.r e u; let S := shift w (Pi.single C.no v); let s' : State G := { S.state s with fast.drawn := drawn }
    Well (S.world w) g s' ds ∧ (S.world w).crowds ds = (w.crowds ds).set C.no (turned v C) ∧
      ∀ j d', C.at d' ≤ C.lag k → (turned v C).flow g j d' = C.flow g j d' ∧ (s.Reached C j d' → s'.Reached (turned v C) j d') := by
  intro v S s'
  have ok := (crowd_facts W.tidy (List.mem_of_getElem? hC)).1
  have F := free_noted hk ok e u
  have hk' : k ∈ Icc 2 5 := Icc_subset_Icc_left (by decide) hk
  refine ⟨well_shift hG W (fun n C' h => ?_) drawn, List.ext_getElem? fun n => ?_, fun j d' h =>
    ⟨flow_turned hG ok T F h hk', reached_turned hG ok T F h hk' rfl⟩⟩
  · by_cases c : n = C.no
    · subst c
      obtain rfl := Option.some.inj (hC.symm.trans h)
      rw [Pi.single_eq_same]; exact .inr ⟨k, T, hk', un, F, .inr ⟨(mem_Icc.1 hk).1, i, d, re, st⟩⟩
    · exact .inl (Pi.single_eq_of_ne c _)
  · rw [crowds_shift W.owes]
    by_cases c : n = C.no
    · subst c; rw [hC, Pi.single_eq_same, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hC).1]; rfl
    · rw [Pi.single_eq_of_ne c, List.getElem?_set_ne (Ne.symm c)]
      cases (w.crowds ds)[n]?
      exacts [rfl, congrArg some (turned_zero _)]
def drawnAt (s : State G) (C : Crowd G) (d : Transcript G) (k : ℕ) (v : Vals) : List ((ℕ × ℕ) × Vals) :=
  ((C.no, k), v) :: (if k < 5 then [] else [((C.keyNo, 0), first s C d)]) ++ s.fast.drawn
theorem held_total {cs} (T : s.Tidy g cs) (hC : C ∈ cs) (ts : Tests C) (re : s.Reached C i d) (h : C.lag 2 < C.at d) {x : Output}
    (hx : x ≠ .wideMask) : secretOf C.t.testers (C.t.degree true) (s.sharesOf C.no) x = C.totT x := total_congr fun j hj => by
  obtain ⟨τ, hτ, e, st⟩ := tagged_at T hC ts re (k := 2) (by decide) h hj
  obtain ⟨-, -, a, ha, no, sa, -⟩ := tag_under T hC hτ st.1
  unfold State.sharesOf
  cases hb : s.runs.find? fun b => b.party = j ∧ b.own.1 = C.no with
  | none => exact absurd (decide_eq_true ⟨sa.trans e, no⟩) (List.find?_eq_none.1 hb a ha)
  | some b =>
    have p := List.find?_some hb
    simp only [decide_eq_true_eq] at p
    obtain ⟨C', hC', F⟩ := T.runs b (List.mem_of_find?_eq_some hb)
    obtain rfl := Option.some.inj ((p.2 ▸ crowd_index T hC).symm.trans hC')
    obtain ⟨u, hu⟩ := F.own
    rw [Crowd.owns, if_neg] at hu
    · rw [Option.elim, hu, p.1, Pi.add_apply, Pi.single_eq_of_ne hx, add_zero]
    · rintro (wv | ⟨q, hq⟩)
      · exact ts wv.1
      · obtain ⟨-, -, -, S, key, K, m, -⟩ := F.kept q hq; exact ts (by rw [m])
theorem record_names {o o' : OutputShares} (h : ∀ x, x ≠ .wideMask → o x = o' x) : C.record d o = C.record d o' := by
  unfold Crowd.record
  generalize C.t = t; cases t
  case reshare => simp only [handShare, h .keyMask nofun]
  all_goals simp only [keyTagged, keyWithMasks, h .key nofun, h .tieMask nofun, h .macKeys nofun]
theorem retag_eq (hG : G.Ok) (W : Well w g s ds) {a : OnlineRun G} (hC : (w.crowds ds)[a.own.1]? = some C) (T : Tests C)
    (re : s.Reached C a.party a.transcript) (st : AtStep C a.transcript k) (hk : k ∈ Icc 3 5) (un : drew s C.no k = none) :
    fixed g (s.retag a k C.keyNo (C.record a.transcript) (C.sums a.transcript)) = (unif (Fin 128 → Twin)).map fun u =>
      let v := noted (C.t.receivers ≠ ∅) k C.r (errs s C a.transcript) (nth u)
      { (shift w (Pi.single C.no v)).state s with fast.drawn := drawnAt s C a.transcript k v } := by
  have hm := List.mem_of_getElem? hC
  have ok := (crowd_facts W.tidy hm).1
  have h3 := (mem_Icc.1 hk).1
  have past : C.lag 2 < C.at a.transcript := st.2 ▸ lag_lt (by decide) h3
  have no : a.own.1 = C.no := (W.tidy.crowds.2 _ _ hC).1.symm
  have ta : a.transcript.task = C.t := re.under.t
  have home := home_tester ok T (re.rows 2 (by decide) T past).1
  have tot {x} := held_total W.tidy hm T re past (x := x)
  have rc := record_names (C := C) (d := a.transcript) fun x hx => tot hx
  rw [(testers_land ok T).2] at tot rc
  unfold State.retag
  dsimp only
  rw [no, ta, home, if_neg (by rintro (c | c); exacts [by omega, by rw [show s.fast.drawn.lookup _ = none from un] at c; cases c]),
    rc, tot (x := .tagTest) nofun, Up.fixed_bind, Up.fixed_sample]
  refine congrArg _ (funext fun u => congrArg PMF.pure ?_)
  have v : noted (C.t.receivers ≠ ∅) k (element (C.totT .tagTest) 7) (errs s C a.transcript) (nth u) = noted (C.t.receivers ≠ ∅) k C.r (errs s C a.transcript) (nth u) := by
    rcases T.cases with ⟨ρ, m⟩ | ⟨S, key, ρ, m⟩
    · simp only [noted, new_make m, ne_eq, not_true, false_and, if_false]
    · rw [Crowd.r, entryCoin, wide_narrow, show C.coinAt = 7 by rw [Crowd.coinAt, m]]
  have fin (v' v : Vals) (hv : v' = v) : ({ s with
      fast.drawn := ((C.no, k), v') :: (if k < 5 then [] else [((C.keyNo, 0), first s C a.transcript)]) ++ s.fast.drawn
      runs := s.runs.map fun b => if b.own.1 = C.no ∧ b.party ∈ C.t.testers then
        { b with own := (C.no, b.own.2 + Pi.single .tagTest (vanishing (land C.t) b.party • v')) } else b } : State G) =
      { (shift w (Pi.single C.no v)).state s with fast.drawn := drawnAt s C a.transcript k v } := by
    subst hv
    rw [shift_state]
    refine congrArg (fun l => ({ s with runs := l, fast.drawn := drawnAt s C a.transcript k v' } : State G)) (List.map_congr_left fun b _ => ?_)
    split_ifs with c
    · show _ = ({ b with own := (b.own.1, b.own.2 + lump (taskAt w b.own.1) ((Pi.single C.no v' : ℕ → Vals) b.own.1) b.party) } : OnlineRun G)
      rw [c.1, lump_crowd W.owes (no ▸ hC), Pi.single_eq_same, lump_test T c.2]
    · refine (run_zero ?_).symm
      by_cases c' : b.own.1 = C.no
      · rw [c', lump_crowd W.owes (no ▸ hC), lump_out (.inl fun x => c ⟨c', x⟩)]
      · rw [Pi.single_eq_of_ne c', lump_zero]; rfl
  have vec (p p' : Vals) (i : Decidable (C.t.receivers ≠ ∅ ∧ k ≠ 3)) (h : p' = p) (hp : p = picked (C.t.receivers ≠ ∅) k (errs s C a.transcript) (nth u) := by rfl) :
      (@ite _ _ i (p' - cat (48, 96) 0 (fitSum (5960, 2704) (element (C.totT .tagTest) 7) (cat (5912, 2608) 0 p'))) p') =
        noted (C.t.receivers ≠ ∅) k (element (C.totT .tagTest) 7) (errs s C a.transcript) (nth u) := by
    subst h hp; unfold noted; dsimp only; congr
  refine fin _ _ (Eq.trans ?_ v)
  refine vec (picked (C.t.receivers ≠ ∅) k (errs s C a.transcript) (nth u)) _ _ ?_
  unfold picked
  exact congrArg (only · (nth u)) (funext fun n => by congr)
end MoulinHelped.Adaptive.Tags
