import MoulinHelped.Adaptive.Proof.WrapFall
/-! # Starts and aborts -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {w w' : World G} {a a' : PrepRun G} {c : ℕ} {slots : List ℕ} {j : Party G} {t : Task G}

theorem law_call {σ : Type} (h : (x : Move G) → σ → PMF (x.Reply × σ)) (x : Move G) (s : σ) : lawWith h (call x) s = h x s := PMF.bind_pure _

/-! ## Aborts -/
/-- The run is told to abort at a time when it discloses. -/
abbrev Tells (a : PrepRun G) : Prop :=
  a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit
theorem step_abort [Bad] {U : Above G} {μ : Mode G (Laws U)} {s : U.σ} (hc : w.runs[c]? = some a) : step Task.plan μ (.abort c) (w, s) =
    PMF.pure (if Tells a then .disclosed (w.own a).streams a.own.2 else .quiet, { w with runs := w.runs.set c { a with wait := none } }, s) := by
  rw [step, answer_stop, hc]; exact PMF.pure_map _ _
theorem lazy_abort {z : Stand G × τ} (hc : z.1.w.runs[c]? = some a) : K.lazy g C (.move (.abort c)) z =
    PMF.pure (if Tells a then .disclosed (ownAt z.1.fallen z.1.w a).streams a.own.2 else .quiet,
      { z.1 with w := { z.1.w with runs := z.1.w.runs.set c { a with wait := none } } }, z.2) :=
  (PMF.pure_bind _ _).trans ((congrArg (PMF.map _) (@step_abort G _ _ _ (Bad.of z.1.fallen) _ _ _ hc)).trans (PMF.pure_map _ _))
theorem lazy_abort_none {z : Stand G × τ} (hc : z.1.w.runs[c]? = none) : K.lazy g C (.move (.abort c)) z = PMF.pure (.quiet, z) := by
  refine (PMF.pure_bind _ _).trans ?_
  let _ := Bad.of z.1.fallen
  have : step Task.plan (K.liveMode g C z.1.fallen) (.abort c) (z.1.w, z.1.s, z.2) = PMF.pure (.quiet, z.1.w, z.1.s, z.2) := by
    rw [step, answer_stop, hc]; exact PMF.pure_map _ _
  exact (congrArg (PMF.map _) this).trans (PMF.pure_map _ _)
theorem abortB_eq {z : Stand G} (hc : z.w.runs[c]? = some a) : abortB C z c =
    let z' := { z with w := { z.w with runs := z.w.runs.set c { a with wait := none } } }
    if Tells a then (if a.party ∈ C then pure (.disclosed (ownAt z.fallen z.w a).streams a.own.2, z') else (·, z') <$> call (Move.abort c))
    else pure (.quiet, z') := by
  rw [abortB, hc]; exact if_congr Iff.rfl rfl rfl
/-- A static run that is not at the commit point is ended with the run that it follows. -/
theorem Near.kill (N : Near C F w w' slots) (hc : w.runs[c]? = some a) (hc' : w'.runs[c]? = some a') (ha : a.party ∉ C) (hs : c ∉ slots)
    (idle : a.wait = none) (free : ∀ s k, (steps Task.plan a).after a.transcript.gots = .send s k → ¬ s.step matches .commit) :
    Near C F w { w' with runs := w'.runs.set c { a' with wait := none } } slots := by
  refine ⟨List.length_set.trans N.len, N.tags, N.committed, N.read, N.unread, fun n x hx y hy => ?_⟩
  by_cases e : c = n
  · subst e
    obtain rfl : x = a := Option.some.inj (hx.symm.trans hc)
    rw [Option.mem_def, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hc').1] at hy
    obtain rfl := Option.some.inj hy
    rw [if_neg ha, if_neg hs]
    have tw := N.twin hc hc' ha hs
    exact ⟨by rw [tw.same], fun _ => idle.symm, fun s k hk q => absurd q (free s k hk)⟩
  · rw [Option.mem_def, List.getElem?_set_ne e] at hy
    exact N.runs n x hx y hy
theorem follows_abort (S : Set K g C) (c) : Follows K g C (.move (.abort c)) := fun z b y good => by
  have runs : b.z.w.runs[c]? = (z.1.w.runs[c]?).map (veilP C) := by rw [good.mind]; exact veil_runs
  rcases hc : z.1.w.runs[c]? with _ | a
  · refine pair_good S good (lazy_abort_none hc) rfl (m' := b) (y' := y) ?_ fun _ => good
    simp only [play, abortB, runs, hc]; rfl
  rw [hc, Option.map_some] at runs
  have h1 := lazy_abort (K := K) (g := g) (C := C) hc
  have tells : Tells (veilP C a) ↔ Tells a := by simp only [Tells, veilP_wait, veilP_transcript, veilP_log]
  by_cases ht : Tells a
  swap
  · rw [if_neg ht] at h1
    refine pair_good S good h1 rfl (y' := y) ?_ (good.stop hc)
    simp only [play, abortB_eq runs, if_neg (mt tells.1 ht)]; rfl
  rw [if_pos ht] at h1
  by_cases ha : a.party ∈ C
  · refine pair_good S good h1 rfl (y' := y) ?_ (good.stop hc)
    have e : ownAt b.z.fallen b.z.w a = ownAt z.1.fallen z.1.w a := by rw [good.mind]; exact own_veil ha
    simp only [play, abortB_eq runs, veilP_in ha, if_pos ht, if_pos ha, e]; rfl
  let _ := Bad.of z.1.fallen
  obtain ⟨w', h, t⟩ := y
  have tidy := good.sane.1.tidy
  have hs : c ∉ b.slots := fun hs => by
    obtain ⟨u, hu, q⟩ := Fallen.locked_head tidy hc (good.locked S hc hs)
    exact ht.2.2.2 u hu q
  obtain ⟨a', hc'⟩ := good.near.get hc
  have tw := good.near.twin hc hc' ha hs
  have e1 : a'.transcript = a.transcript := tw.transcript
  have e2 : a'.log = a.log := tw.log
  have e3 : a'.wait = a.wait := tw.waits ht.1
  have ht' : Tells a' := by simpa only [Tells, e1, e2, e3] using ht
  have own : ownAt C w' a' = ownAt z.1.fallen z.1.w a := good.near.own good.sane.2 ha (fun I hI => ⟨a, List.mem_of_getElem? hc, ha, hI⟩)
    ht.2.2.1 tw.party (by rw [e1]) tw.own
  have h2 : K.static g C (.abort c) (w', h, t) = PMF.pure (.disclosed (ownAt z.1.fallen z.1.w a).streams a.own.2,
      { w' with runs := w'.runs.set c { a' with wait := none } }, h, t) := by
    refine (@step_abort G _ _ _ (Bad.of C) _ _ _ hc').trans ?_
    rw [if_pos ht', ← own, show a'.own.2 = a.own.2 from congrArg (·.2) tw.own]
    rfl
  refine pair_good S good h1 rfl (y' := ({ w' with runs := w'.runs.set c { a' with wait := none } }, h, t))
    (m' := { b with z := { b.z with w := { b.z.w with runs := b.z.w.runs.set c { veilP C a with wait := none } } } }) ?_ fun sane => ?_
  · simp only [play, abortB_eq runs, if_pos (tells.2 ht), if_neg (show (veilP C a).party ∉ C by rwa [veilP_party]), lawWith_map]
    exact (congrArg (fun q => PMF.map _ (PMF.map _ q)) ((law_call _ _ _).trans h2)).trans
      ((congrArg (PMF.map _) (PMF.pure_map _ _)).trans (PMF.pure_map _ _))
  · have G' := good.stop hc sane
    have hn : (z.1.w.runs.set c { a with wait := none })[c]? = some { a with wait := none } :=
      List.getElem?_set_self (List.getElem?_eq_some_iff.1 hc).1
    refine ⟨G'.mind, G'.same, G'.sane, G'.near.kill hn hc' ha hs rfl fun s k hk q => ?_,
      G'.buffer.move rfl (fun _ x hx => ⟨x, hx, rfl, rfl, rfl, id⟩) ⟨rfl, rfl⟩ fun n hn x hx => ?_, G'.far, G'.homes, G'.lost⟩
    · have e := PartySteps.getLast_sent hk
      rw [show steps Task.plan { a with wait := none } = steps Task.plan a from rfl, ← (tidy.runs c a hc).sent, List.getLast?_map,
        List.getLast?_reverse] at e
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 e
      exact ht.2.2.2 u hu q
    · exact (List.getElem?_set_ne fun e : c = n => hs (e ▸ hn)).trans hx

/-! ## Starts -/
theorem share_blank (s : State G) : ((veilS C s).share t j).isSome = (s.share t j).isSome := by
  have e (key : KeyInfo) : (((veilS C s).stored.find? fun y => y.1 = j ∧ y.2.1 = key).map (·.2.2)).isSome =
      ((s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).map (·.2.2)).isSome := by
    simp only [veilS, List.find?_map, Option.isSome_map]; rfl
  cases t <;> simp only [State.share] <;> split_ifs <;> first | rfl | exact e _
theorem share_far {s s' : State G} (e : s'.stored = s.stored.filter (·.1 ∉ C)) (hj : j ∉ C) : s'.share t j = s.share t j := by
  have f (key : KeyInfo) : (s'.stored.find? fun y => y.1 = j ∧ y.2.1 = key) = s.stored.find? fun y => y.1 = j ∧ y.2.1 = key := by
    rw [e, List.find?_filter]
    congr 1; funext y
    by_cases q : y.1 = j <;> simp [q, hj]
  cases t <;> simp only [State.share, f]
theorem led_veil : led C (veilW C w) t = led C w t := by
  simp only [led, veilW, List.countP_map, Function.comp_def, veilP_transcript, veilP_party]
theorem spare_spec (fit : G.Fit) (bears : G.Bears C) (j : Party G) : (Task.keygen (G := G) (G.committee j)).Ok ∧
    spare C j ∈ G.members (G.committee j) \ C ∧ ¬ leads C (.keygen (G.committee j)) (spare C j) := by
  have hj : j ∈ G.members (G.committee j) := by simp [Setup.members]
  obtain ⟨-, -, e | ⟨h3, hT, -⟩⟩ := fit.2 (G.committee j)
  · rw [e] at hj; exact absurd hj (notMem_empty _)
  have two : 1 < #(G.members (G.committee j) \ C) := by
    have := bears (G.committee j)
    have e := card_sdiff_add_card_inter (G.members (G.committee j)) C
    have := (le_max_right _ _).trans hT
    omega
  have ex : ∃ i ∈ G.members (G.committee j) \ C, ¬ leads C (.keygen (G.committee j)) i := by
    obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.1 two
    by_contra q
    push Not at q
    exact ne (Option.some.inj ((q x hx).symm.trans (q y hy)))
  refine ⟨⟨subset_rfl, ⟨j, hj⟩, hT, trivial⟩, ?_⟩
  rw [spare, dif_pos ex]; exact ex.choose_spec
theorem static_start {h : Held G} {x : τ} (hs : @World.Starts (Bad.of C) G w' j t (h.s.share t j).isSome) :
    K.static g C (.start j t) (w', h, x) = PMF.pure (.sent {}, w'.begun Task.plan j t, h, x) := by
  let _ := Bad.of C
  unfold Kit.static step
  rw [answer_start]
  refine (congrArg (PMF.map _) (PMF.pure_bind _ _)).trans ((PMF.pure_map _ _).trans ?_)
  show PMF.pure ((if w'.Starts j t (h.s.share t j).isSome then _ else _ : Response G × World G).1,
    (if w'.Starts j t (h.s.share t j).isSome then _ else _ : Response G × World G).2, h, x) = _
  rw [if_pos hs]
theorem begun_get {b : PrepRun G} (hb : (w.begun Task.plan j t).runs[c]? = some b) : w.runs[c]? = some b ∨ c = w.runs.length ∧
    b = ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [({}, {})], (t.plan.party t j).cont, none⟩ := by
  rcases lt_or_ge c w.runs.length with l | l
  · exact .inl ((List.getElem?_append_left l).symm.trans hb)
  · simp only [World.begun, List.getElem?_append_right l, List.getElem?_singleton] at hb
    split_ifs at hb with e
    exact .inr ⟨by omega, (Option.some.inj hb).symm⟩
theorem begun_old (hc : w.runs[c]? = some a) : (w.begun Task.plan j t).runs[c]? = some a :=
  (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hc).1).trans hc
theorem Near.begun (N : Near C F w w' slots) (old : w.runs.length ∉ slots) {j' t'} (mine : j ∈ C → ¬ leads C t' j') (out : j ∉ C → j' = j ∧ t' = t) :
    Near C F (w.begun Task.plan j t) (w'.begun Task.plan j' t') slots := by
  have rd (I) : Read C (w.begun Task.plan j t) I ↔ Read C w I := by
    refine ⟨fun ⟨b, hb, h1, h2⟩ => ?_, fun ⟨b, hb, h⟩ => ⟨b, List.mem_append_left _ hb, h⟩⟩
    rcases List.mem_append.1 hb with hb | hb
    · exact ⟨b, hb, h1, h2⟩
    · obtain rfl := List.mem_singleton.1 hb
      cases h2
  refine ⟨by simp [World.begun, N.len], N.tags, N.committed, fun I hI => N.read I ((rd I).1 hI), fun I hI => N.unread I (mt (rd I).2 hI),
    fun c b hb b' hb' => ?_⟩
  rcases begun_get hb with hb | ⟨rfl, rfl⟩ <;> rcases begun_get hb' with hb' | ⟨e, rfl⟩
  · exact N.runs c b hb b' hb'
  · have := (List.getElem?_eq_some_iff.1 hb).1
    have := N.len
    omega
  · have := (List.getElem?_eq_some_iff.1 hb').1
    have := N.len
    omega
  · by_cases hj : j ∈ C
    · rw [if_pos hj]; exact ⟨rfl, mine hj⟩
    · obtain ⟨rfl, rfl⟩ := out hj
      rw [if_neg hj, if_neg old]
      refine ⟨?_, fun _ => rfl, fun s k hk _ => ?_⟩
      · simp [World.freeze]
      · let _ := Bad.of C
        have : Plan.party t' t'.plan j' = .send s k := (PartySteps.after_nil ..).symm.trans hk
        simp only [this, PartySteps.cont]
theorem follows_start (S : Set K g C) (j t) : Follows K g C (.move (.start j t)) := fun z b y good => by
  have h1 : K.lazy g C (.move (.start j t)) z =
      PMF.pure (if Begins z.1 j t then (.sent {}, { z.1 with w := z.1.w.begun Task.plan j t }, z.2) else (.quiet, z)) := PMF.pure_bind _ _
  have begins : Begins b.z j t ↔ Begins z.1 j t := by
    rw [good.mind]
    simp only [Begins, veil_fallen, show (veil C z.1).w.runs.length = z.1.w.runs.length from List.length_map _,
      show ((veil C z.1).s.share t j).isSome = _ from share_blank _]
  have led' : led C b.z.w t = led C z.1.w t := by rw [good.mind]; exact led_veil
  by_cases hb : Begins z.1 j t
  swap
  · rw [if_neg hb] at h1
    refine pair_good S good h1 rfl (m' := b) (y' := y) ?_ fun _ => good
    simp only [play, startB, if_neg (mt begins.1 hb)]; rfl
  rw [if_pos hb] at h1
  by_cases cap : leads C t j ∧ t.cap.2 ≤ led C z.1.w t
  · refine pair_dead h1 rfl (y' := y) ?_ (.inr fun q => ?_)
    · simp only [play, startB, if_pos (begins.2 hb), led', if_pos cap]; rfl
    · have := q.1 t
      simp only [led, World.begun, List.countP_append, List.countP_singleton, cap.1, and_self, decide_true, if_true] at this
      have := cap.2
      unfold led at this
      omega
  obtain ⟨w', h, x⟩ := y
  have len : w'.runs.length < G.maxRuns := good.near.len ▸ hb.2.2.1
  obtain ⟨j', t', e, h2, mine, out⟩ : ∃ j' t', (if j ∈ C then Move.start (spare C j) (.keygen (G.committee j)) else .start j t) = .start j' t' ∧
      @World.Starts (Bad.of C) G w' j' t' (h.s.share t' j').isSome ∧ (j ∈ C → ¬ leads C t' j') ∧ (j ∉ C → j' = j ∧ t' = t) := by
    by_cases hj : j ∈ C
    · obtain ⟨s1, s2, s3⟩ := spare_spec S.fit S.bears j
      refine ⟨_, _, if_pos hj, ⟨s1, ?_, len, rfl, fun q => absurd q s3⟩, fun _ => s3, fun q => absurd hj q⟩
      rw [corrupt_of]; exact mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 s2).1, (mem_sdiff.1 s2).2⟩
    · refine ⟨_, _, if_neg hj, ⟨hb.1, ?_, len, ?_, fun q => ?_⟩, fun q => absurd q hj, fun _ => ⟨rfl, rfl⟩⟩
      · rw [corrupt_of]; exact mem_sdiff.2 ⟨(mem_sdiff.1 hb.2.1).1, hj⟩
      · rw [share_far good.far.stored hj]; exact hb.2.2.2
      · exact lt_of_eq_of_lt (good.near.led t) (not_le.1 fun l => cap ⟨q, l⟩)
  refine pair_good S good h1 rfl (y' := (w'.begun Task.plan j' t', h, x))
    (m' := { b with z := { b.z with w := b.z.w.begun Task.plan j t } }) ?_ fun sane => ?_
  · simp only [play, startB, if_pos (begins.2 hb), led', if_neg cap, lawWith_map, law_call]
    rw [PMF.map_comp]
    generalize (if j ∈ C then Move.start (spare C j) (.keygen (G.committee j)) else .start j t) = m at e
    subst e
    rw [static_start h2, PMF.pure_map]; rfl
  · have old : z.1.w.runs.length ∉ b.slots := fun q => by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 q
      obtain ⟨a, a', κ, I, s⟩ := good.buffer.slot i _ hi
      exact lt_irrefl _ (List.getElem?_eq_some_iff.1 s.run.1).1
    refine ⟨?_, good.same, ⟨sane, good.sane.2⟩, good.near.begun old mine out, good.buffer.move rfl
      (fun _ a ha => ⟨a, begun_old ha, rfl, rfl, rfl, id⟩) ⟨rfl, rfl⟩ fun _ _ _ ha => begun_old ha, good.far, good.homes, good.lost⟩
    rw [good.mind]
    simp only [veil, veilW, World.begun, List.map_append, List.map_cons, List.map_nil, veilP, ite_self]
end MoulinHelped.Adaptive.Wrap
