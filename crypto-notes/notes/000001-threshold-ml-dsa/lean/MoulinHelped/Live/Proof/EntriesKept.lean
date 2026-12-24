import MoulinHelped.Live.Proof.Commit
import MoulinHelped.Live.Proof.Entries
/-! # Later moves keep the entries, and a commit point adds the drawn one -/
open MoulinMajority
open MoulinHelped.Correct
noncomputable section
namespace MoulinHelped.Live
open Classical Function Finset Shared.Games Moulin.Proof Common MoulinHelped.FirstBatch MoulinHelped.Fast.First
open Moulin.Engine (nth)
variable {G : Setup} {g : Oracles} {w w' : World G} {s s' : State G} {no : ℕ} {D : Due G} {ds ds' : List (Due G)}
  {a : PrepRun G} {κ : PrepResult G} {I : SessionId G} {d : Transcript G} {told : ℕ → Option (ℕ → Moulin.Fp)} {tot tot' : OutputShares}

theorem IsBatch.new {t : Task G} (h : IsBatch t) : t.receivers = ∅ := by obtain ⟨_, _, _, rfl⟩ := h; rfl
theorem isBatch_iff {t : Task G} : (t matches .batch ..) = true ↔ IsBatch t := by cases t <;> simp [IsBatch]
theorem rounders_old (t : Task G) : t.rounders ⊆ t.parties := fun _ hi =>
  t.holders_subset ((Finset.mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 hi)))

theorem Entry.of_congr (h : ∀ x, x ≠ .pad → tot x = tot' x) : Entry.of w no d told tot = .of w no d told tot' := by
  simp only [Entry.of, Values.of, h .key nofun, fun τ => h (.nonce τ) nofun, fun τ => h (.noise τ) nofun]
theorem pubOf_upto {n : ℕ} (h : 3 ≤ n) : pubOf w (d.upto n) = pubOf w d ∧ restOf w (d.upto n) = restOf w d := by
  have m (j) : w.peerRun (d.upto n) j = w.peerRun d j := Up.mate_of_rid w (d.rid_upto (by omega)) j
  have c (τ) : roundingPair (d.upto n) τ = roundingPair d τ := by rw [roundingPair, d.reply_upto (by omega)]; rfl
  constructor
  · funext told τ
    have f : roundedSum w (d.upto n) τ = roundedSum w d τ := funext fun k => by simp only [roundedSum, m, c, Transcript.upto_t]
    have e : Correct.handed w (d.upto n) τ = Correct.handed w d τ := funext fun k => by simp only [Correct.handed, m, Transcript.upto_t]
    simp only [pubOf, f, e, Transcript.upto_t]
  · funext τ; simp only [restOf, m, c, Transcript.upto_t]
theorem Entry.of_upto {n : ℕ} (h : 3 ≤ n) : Entry.of w no (d.upto n) told tot = .of w no d told tot := by
  simp only [Entry.of, (pubOf_upto h).1, (pubOf_upto h).2, Transcript.upto_t]
theorem mate_grows (hw : w.Sane Task.plan) (hw' : w'.Sane Task.plan) (e : w.Grows w') (P : w.Pays D) (hn : D.base.task.receivers = ∅) {j}
    (hj : j ∈ D.base.task.parties) : (w.peerRun D.base j = none ∧ w'.peerRun D.base j = none) ∨ ∃ b b', w.peerRun D.base j = some b ∧
      w'.peerRun D.base j = some b' ∧ b'.log.reverse[2]? = b.log.reverse[2]? ∧ b'.own.1.received = b.own.1.received ∧ b'.own.2 = b.own.2 := by
  by_cases hc : j ∈ G.corrupt
  · have none {u : World G} (hu : u.Sane Task.plan) : u.peerRun D.base j = none := Option.eq_none_iff_forall_ne_some.2 fun b hb => by
      obtain ⟨m1, m2, -⟩ := mate_spec hb
      obtain ⟨c, h⟩ := List.getElem?_of_mem m1
      exact (mem_sdiff.1 (hu.runs c b h).task.2).2 (m2 ▸ hc)
    exact .inl ⟨none hw, none hw'⟩
  obtain ⟨b, hb, -, l, u, -⟩ := P.seats j (mem_sdiff.2 ⟨mem_union_left _ hj, hc⟩)
  obtain ⟨m1, m2, m3, m4⟩ := mate_spec hb
  obtain ⟨c, h⟩ := List.getElem?_of_mem m1
  have four := P.long.2 hn
  have len : D.base.past.length ≤ b.transcript.past.length := by
    have := congrArg (·.past.length) u
    simp only [Transcript.upto_size] at this; omega
  have ne : b.transcript.past ≠ [] := fun z => by rw [z, List.length_nil] at len; omega
  obtain ⟨b', hb', b1, b2, b3, b4, -, b6, -⟩ := e.runs c b h
  have rid := Glob.rid_suffix b2 b3 ne
  refine .inr ⟨b, b', hb, mate_eq hw'.toTidy (List.mem_of_getElem? hb') (b1.trans m2) (rid ▸ m3) (rid.trans m4), ?_,
    e.handed h hb' ?_, (b6 (by omega)).2⟩
  · obtain ⟨x, hx⟩ := b4
    rw [← hx, List.reverse_append, List.getElem?_append_left (by rw [List.length_reverse]; omega)]
  · split_ifs with h0
    · omega
    · have := P.packed (by rwa [← Transcript.t_of_rid m3 m4]); omega
theorem Entry.of_grows (hw : w.Sane Task.plan) (hw' : w'.Sane Task.plan) (e : w.Grows w') (P : w.Pays D) (hn : D.base.task.receivers = ∅) :
    Entry.of w' no D.base told tot = .of w no D.base told tot := by
  have M {j} (hj : j ∈ D.base.task.parties) := mate_grows hw hw' e P hn hj
  have f (τ) : roundedSum w' D.base τ = roundedSum w D.base τ := funext fun k => sum_congr rfl fun i hi => by
    rcases M (rounders_old _ hi) with ⟨h1, h2⟩ | ⟨b, b', h1, h2, h3, -⟩
    · rw [h1, h2]
    · simp only [h1, h2, Option.elim, h3]
  have h (τ) : Correct.handed w' D.base τ = Correct.handed w D.base τ := funext fun k => by
    unfold Correct.handed
    refine congrArg Prod.fst (congrFun (total_congr fun i hi => ?_) _)
    rcases M (Task.holders_subset _ (Task.after_old (t := D.base.task) ▸ (mem_sdiff.1 hi).1)) with ⟨h1, h2⟩ | ⟨b, b', h1, h2, -, h3, -⟩
    · rw [h1, h2]
    · simp only [h1, h2, Option.elim, h3]
  have r : restOf w' D.base = restOf w D.base := funext fun τ => sum_congr rfl fun i hi => by
    rcases M (rounders_old _ (mem_sdiff.1 hi).1) with ⟨h1, h2⟩ | ⟨b, b', h1, h2, -, -, h3⟩
    · rw [h1, h2]
    · simp only [h1, h2, Option.elim, h3]
  simp only [Entry.of, pubOf, f, h, r]

theorem tot_congr (h : w'.committed[no]? = w.committed[no]?) : (Up.crowdOf w' no D).tot = (Up.crowdOf w no D).tot := by
  simp only [Crowd.tot, Crowd.t, Up.crowdOf, h]
theorem batchAt_stays (hG : G.Ok) (W : Well w g s ds) (W' : Well w' g s' (ds ++ ds')) (e : w.Grows w') (hno : no < w.committed.length)
    (l l' : Bool) : batchAt (w', s', l') no = batchAt (w, s, l) no := by
  have lt : no < ds.length := W.owes.length ▸ hno
  obtain ⟨D, hD⟩ : ∃ D, ds[no]? = some D := ⟨_, List.getElem?_eq_getElem lt⟩
  have hD' : (ds ++ ds')[no]? = some D := by rw [List.getElem?_append_left lt, hD]
  have same : w'.committed[no]? = w.committed[no]? := by obtain ⟨x, hx⟩ := e.passed; rw [← hx, List.getElem?_append_left hno]
  have P := pins_of W hD
  by_cases hb : IsBatch D.base.task
  · rw [batchAt_eq hG W.sane P hb, batchAt_eq hG W'.sane (pins_of W' hD') hb, Entry.of_grows W.sane W'.sane e P.pays hb.new,
      tot_congr same]
  · obtain ⟨y, hy, r⟩ := P.rid
    have n (y') (h : y' ∈ w.committed[no]?) : ¬ IsBatch y'.1.1 := by cases hy.symm.trans h; rwa [rid_task r]
    rw [batchAt_none (z := (w, s, l)) n, batchAt_none (z := (w', s', l')) fun y' h => n y' (same ▸ h)]
theorem triesOf_eq {z z' : World G × State G × Bool} (e : z'.1.committed = z.1.committed)
    (old : ∀ no < z.1.committed.length, batchAt z' no = batchAt z no) : entries z' = entries z := by
  rw [entries, e]
  exact List.filterMap_congr fun _ h => old _ (List.mem_range.1 (List.mem_reverse.1 h))
theorem triesOf_snoc {z z' : World G × State G × Bool} {y} (e : z'.1.committed = z.1.committed ++ [y])
    (old : ∀ no < z.1.committed.length, batchAt z' no = batchAt z no) : entries z' = (batchAt z' z.1.committed.length).toList ++ entries z := by
  rw [entries, e, List.length_append, List.length_singleton, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.filterMap_append, List.filterMap_congr fun _ h => old _ (List.mem_range.1 (List.mem_reverse.1 h))]
  cases h : batchAt z' z.1.committed.length <;> simp [h, entries]

variable {aim : OutputShares} {π : Table G} {u : Fin 1301 → ℤ}
theorem tot_new (hG : G.Ok) (hb : IsBatch a.transcript.task) (ok : a.transcript.task.Ok) (x) (hx : x ≠ .pad) :
    (Up.crowdOf (w'.with I (w'.added a κ aim π + wideOf a u)) w'.committed.length (w'.due a κ s)).tot x =
      update aim .key (keyTotal s a.transcript.task) x := by
  obtain ⟨S, key, K, ht⟩ := hb
  have e : (Up.crowdOf (w'.with I (w'.added a κ aim π + wideOf a u)) w'.committed.length (w'.due a κ s)).tot =
      ((w'.due a κ s).crowd 0 0 (w'.added a κ aim π + midOwn a.transcript.task u)).tot := by
    simp only [Crowd.tot, Crowd.t, Up.crowdOf, Due.crowd, World.with, List.getElem?_concat_length, Option.elim]
    rfl
  rw [e]
  by_cases hk : x = .key
  · subst hk
    simp only [update_self, keyTotal, Crowd.tot, Crowd.t, Due.crowd, Transcript.after_t, Task.after_old, Task.after_f, fill_after, due_t]
    refine total_congr fun j hj => (congrFun (fill_batch ht j _ _) .key).trans ((update_self ..).trans ?_)
    rfl
  · rw [tot_of hG ht ok 0 0 x hk hx, update_of_ne hk]
theorem batchAt_new (hG : G.Ok) (W : Well w g s ds) (pw : w'.committed = w.committed) (hb : IsBatch a.transcript.task)
    (W' : Well (w'.with I (w'.added a κ aim π + wideOf a u)) g s' (ds ++ [w'.due a κ s])) (l l' : Bool) :
    batchAt (w'.with I (w'.added a κ aim π + wideOf a u), s', l') w.committed.length = some (drawnOf (w, s, l) w' a κ aim) := by
  have hD : (ds ++ [w'.due a κ s])[w.committed.length]? = some (w'.due a κ s) := W.owes.length ▸ List.getElem?_concat_length ..
  have P := pins_of W' hD
  have four : 4 ≤ (a.transcript.upto (a.transcript.past.length - 1)).past.length := P.pays.long.2 hb.new
  rw [Transcript.upto_size] at four
  rw [batchAt_eq hG W'.sane P hb, drawnOf, ← pw, Entry.of_congr (tot_new hG hb P.pays.ok)]
  exact congrArg some (Entry.of_upto (w := w') (d := a.transcript) (by omega))

theorem mid_first_aim (z : State G × Bool) (sound : w'.Sound Task.plan a.transcript) (idx : ∃ n ∈ w'.index a.transcript, n < G.maxRuns) :
    ∀ r ∈ ((midMode g).firstCommit w' a κ z).support, ∃ aim ∈ (w'.idealOn Task.blurred a κ).support, ∃ π u,
      r = (w'.added a κ aim π + wideOf a u, z) := by
  have e1 : (midMode g).firstCommit w' a κ z = (((w'.idealOn Task.blurred a κ).bind fun aim => (unif (Table G)).bind fun π =>
      (each 1301 fun _ => gauss sW).map fun u => (w'.added a κ aim π + wideOf a u, z)) : PMF ((Party G → OutputShares) × (laterOn G g midHooks).σ)) := by
    simp only [midMode, midOn, mode', sound, not_true_eq_false, and_false, if_false, idx, if_true, Above.pick]
    unfold Above.pick
    show (PMF.map (fun v => (v, z)) ((w'.idealOn Task.blurred a κ).bind fun aim => (unif (Table G)).bind fun π => PMF.pure (w'.added a κ aim π))).bind
      (fun y : (Party G → OutputShares) × (State G × Bool) => (PMF.map (fun u => (u, y.2)) (each 1301 fun _ => gauss sW)).bind
        fun y' : (Fin 1301 → ℤ) × (State G × Bool) => PMF.pure (y.1 + wideOf a y'.1, y'.2)) = _
    simp only [PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rfl
  intro r hr
  rw [e1] at hr
  obtain ⟨aim, ha, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨π, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact ⟨aim, ha, π, u, rfl⟩
theorem well_new (hG : G.Ok) (W : Well w g s ds) (P : w.Passing s.takes w' a κ I) (lk : w.committed.lookup I = none)
    (sound : w'.Sound Task.plan a.transcript) : ∀ r ∈ ((Mid G g).enter ((w'.with I (w'.added a κ aim π + wideOf a u)).entryAt I a κ) (s, false)).support,
      Well (w'.with I (w'.added a κ aim π + wideOf a u)) g r.2.1 (ds ++ [w'.due a κ s]) := by
  intro r hr
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have R := ((kept_holds G g hG).2 w s ds W).2.1 w' a κ I P
  rw [lk, if_neg (by simp)] at R
  have R' := R sound aim π fun j => if a.transcript.task matches .keygen _ ∧ a.transcript.task.IsLeader j then wideVals u else 0
  exact ((kept_holds G g hG).2 _ s _ R'.well).2.2.1 a κ I _ _ R' v hv
theorem step_dues (hG : G.Ok) (W : Well w g s ds) {x : Move G} {r} (hr : r ∈ (step Task.plan (midMode g) x (w, s, false)).support)
    (un : r.2.2.2 = false) : (r.2.1.committed = w.committed ∧ Well r.2.1 g r.2.2.1 ds) ∨ ∃ w' a κ I,
      ∃ aim ∈ (World.idealOn w' Task.blurred a κ).support, ∃ π u, w'.committed = w.committed ∧ (a.transcript.sid = some I ∧ a ∈ w'.runs ∧ a.result = some κ) ∧
        r.2.1 = w'.with I (w'.added a κ aim π + wideOf a u) ∧ Well r.2.1 g r.2.2.1 (ds ++ [w'.due a κ s]) := by
  obtain ⟨k1, k2, k3, k4⟩ := (kept_holds G g hG).2 w s ds W
  have e := step_parts g x w (s, false)
  erw [e] at hr
  obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  have F := (fronts_holds G w s.takes x hG W.sane).2 y hy
  cases y with
  | said b w' => cases (PMF.mem_support_pure_iff ..).1 hr; exact .inl ⟨F.2.1.passed, k1 w' F.1 F.2.1⟩
  | late y f =>
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    exact .inl ⟨rfl, k4 y _ _ (fits_padded g) v hv⟩
  | pass w' a κ f =>
    obtain ⟨I, P⟩ := F
    have pw := P.grows.passed
    simp only [MoveOutcome.rest, P.run.2.2, Option.elim, pw] at hr
    obtain ⟨z₁, h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨v, h3, rfl⟩ := (PMF.mem_support_map_iff ..).1 h2
    split_ifs at h1 with lk
    · cases (PMF.mem_support_pure_iff ..).1 h1
      have R := k2 w' a κ I P
      rw [if_pos lk] at R
      obtain ⟨v', hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 h3
      exact .inl ⟨pw, ((kept_holds G g hG).2 w' s ds R.well).2.2.1 a κ I _ _ R v' hv⟩
    · obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
      have lk' := Option.not_isSome_iff_eq_none.1 lk
      by_cases sound : w'.Sound Task.plan a.transcript
      · obtain ⟨aim, ha, π, u, rfl⟩ := mid_first_aim (s, false) sound (first_facts firsts_holds hG W P lk').2.2.1 q hq
        exact .inr ⟨w', a, κ, I, aim, ha, π, u, pw, ⟨P.run.2.2, P.run.1, P.run.2.1⟩, rfl, well_new hG W P lk' sound v h3⟩
      · have st := mid_first_state w' a κ (s, false) q hq
        rw [if_neg sound] at st
        obtain ⟨v', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h3
        have : q.2.2 = false := un
        rw [st] at this; cases this

theorem batchAt_step (hG : G.Ok) {z : St (Mid G g)} (h : Reached z) (un : z.2.2 = false) {x : Move G} {r}
    (hr : r ∈ (step Task.plan (midMode g) x z).support) (ur : r.2.2.2 = false) (hno : no < z.1.committed.length) :
    batchAt r.2 no = batchAt z no := by
  obtain ⟨w, s, l⟩ := z
  obtain rfl : l = false := un
  obtain ⟨ds, W, -⟩ := invM hG logged_carriedM h rfl
  have e := grows_step hG (planned G hG) W.sane hr
  rcases step_dues hG W hr ur with ⟨-, W'⟩ | ⟨w', a, κ, I, aim, -, π, u, -, -, -, W'⟩
  · exact batchAt_stays (ds' := []) hG W (by rwa [List.append_nil]) e hno _ _
  · exact batchAt_stays hG W W' e hno _ _
theorem grows_pass (hG : G.Ok) (hw : w.Sane Task.plan) (P : w.Passing s.takes w' a κ I) (lk : w.committed.lookup I = none) {x : Move G} {f}
    (hy : MoveOutcome.pass (x := x) w' a κ f ∈ (w.ahead s.takes x).support) (v : Party G → OutputShares) : w.Grows (w'.with I v) := by
  let g : Oracles := fun o => (Box.Ora.law o).support_nonempty.some
  obtain ⟨r, hr⟩ := (MoveOutcome.rest w (midMode g) (s, false) (MoveOutcome.pass (x := x) w' a κ f)).support_nonempty
  have e : w.Grows r.2.1 := grows_step (μ := midMode g) (z := (w, s, false)) (x := x) hG (planned G hG) hw (by
    have e := step_parts g x w (s, false)
    erw [e]
    exact (PMF.mem_support_bind_iff ..).2 ⟨_, hy, hr⟩)
  simp only [MoveOutcome.rest, P.run.2.2, Option.elim, P.grows.passed, lk, Option.isSome_none, Bool.false_eq_true, if_false] at hr
  obtain ⟨z₁, h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h2
  obtain ⟨q, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
  exact ⟨e.tables, e.tags, by rw [World.with, P.grows.passed]; exact List.prefix_append .., e.runs, e.held⟩

theorem reads (hG : G.Ok) : Reads (entries (G := G)) fun z w' a κ aim => drawnOf z w' a κ aim :: entries z where
  keep g z x h un r hr ur nb := by
    have old (no) (m : no < z.1.committed.length) := batchAt_step hG h un hr ur m
    rcases nb with e | ⟨I, v, e, n⟩
    · exact triesOf_eq e old
    · refine (triesOf_snoc e old).trans (congrArg (·.toList ++ entries z) (batchAt_none fun y hy => ?_))
      cases (List.getElem?_concat_length ..).symm.trans ((congrArg (·[z.1.committed.length]?) e).symm.trans hy)
      exact fun b => n (isBatch_iff.2 b)
  adds g z w' a κ I h un P := by
    rintro ⟨x, f, hy⟩ lk bt sound aim - π u r hr ur
    obtain ⟨w, s, l⟩ := z
    obtain rfl : l = false := un
    obtain ⟨ds, W, -⟩ := invM hG logged_carriedM h rfl
    have W' := well_new hG W P lk sound r hr
    have pw : w'.committed = w.committed := P.grows.passed
    exact (triesOf_snoc (z := (w, s, false)) (congrArg (· ++ [(I, _)]) pw) fun no m =>
      batchAt_stays hG W W' (grows_pass hG W.sane P lk hy _) m false r.2.2).trans
      (congrArg (·.toList ++ entries (w, s, false)) (batchAt_new hG W pw (isBatch_iff.1 bt) W' false r.2.2))
theorem triesOf_init : entries (G := G) (World.empty, GameState.init.2, false) = [] := rfl
end MoulinHelped.Live
