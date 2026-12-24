import MoulinMajority.Sealed.Adaptive.Late.Proof.MoreSide
/-! # One move on both sides, where later moves may give late names -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.More.Late
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Adaptive.Late
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {ω ω' : ℕ → Coins G} {tot : ℕ → OutputShares}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {c : ℕ} {a b : PrepRun G} {r : Broadcast G} {p : Private G} {i : Party G} {κ : PrepResult G}

/-- What the rest of the left run makes of the state: it grows to zf up to late names, and the totals grow to tot by moves that the levels allow. -/
structure Toward (g : Oracles) (P : Finset (Party G)) (zf : Stand G) (nf : Notes G) (z : Stand G) (n : Notes G) (l : List KeyState) : Prop where
  grows : Swells P (cold P z) (cold P zf)
  moved : ∀ no, ∀ I ∈ z.w.committed[no]?, ∀ y ∈ n.moved[no]?, ∃ yf ∈ nf.moved[no]?, yf.k = y.k ∧ yf.own = y.own ∧
    Hidden (mat g I.1.1) (levels l I.1.1 no) (yf.total - y.total)
theorem ends (goal : Goal g P j ω ω' tot zf nf lf) (t : Toward g P zf nf z n l) : Ends g tot z.w n l := fun no I hI y hy => by
  obtain ⟨yf, hf, -, -, d⟩ := t.moved no I hI y hy
  rwa [goal.pact.total no yf hf]
/-- A party of P holds the same points on both sides. -/
theorem gap_mem (goal : Goal g P j ω ω' tot zf nf lf) (h : z.Tidy) (ahead : Toward g P zf nf z n l) (hi : i ∈ P) {no : ℕ}
    (home : ∃ I ∈ z.w.committed[no]?, i ∈ I.1.1.signers ∪ I.1.1.receivers) : gap P j ω' tot z.w n no i = 0 := by
  obtain ⟨I, hI, hm⟩ := home
  have ok := committed_ok h (List.mem_of_getElem? hI)
  rcases hy : n.moved[no]? with _ | y
  · simp only [gap, hy, Option.map_none, Option.bind_fun_none, Option.getD_none]
  simp only [gap, hy, Option.mem_def.1 hI, Option.map_some, Option.bind_some, Option.getD_some, role_mem goal.out hi, add_zero]
  rcases mem_union.1 hm with hs | hr
  · have m := ok.1 (@Task.keepers_subset (Bad.of P) G _ _ hs)
    rw [zeroOn_of_mem goal.fit (goal.bears.mono (subset_insert _ _)) hi m, zeroOn_of_mem goal.fit goal.bears (mem_insert_of_mem hi) m, sub_zero, zero_smul]
  · obtain ⟨yf, hf, -, -, hid⟩ := ahead.moved no I hI y hy
    have e : levels l I.1.1 no = fun _ => 3 := by
      generalize I.1.1 = t at hr
      cases t <;> first | rfl | cases hr
    rw [e] at hid
    rw [goal.pact.total no yf hf, hid.eq_zero, smul_zero]
theorem fall_twin (goal : Goal g P j ω ω' tot zf nf lf) (h : Inv g P j ω z n l) (hi : i ∈ P) (ahead : Toward g P zf nf z n l)
    (near : Near P j ω' tot z n z' n') : z'.history i = z.history i ∧ Near P j ω' tot (z.without i) n (z'.without i) n' := by
  have f : z'.fallen = z.fallen := congrArg List.toFinset near.falls
  have tidy := h.sane.toTidy
  refine ⟨?_, congrArg (· ++ [i]) near.falls, near.opened, ?_, near.notes, ?_⟩
  · have e1 : (z'.history i).rows = (z.history i).rows := by
      have t : z.w.tables = (redo z.w ω).tables := (congrArg World.tables h.fed.redo).symm
      simp only [Stand.history, near.w]
      rw [t]
      simp only [redo, List.filter_map, List.map_map, Function.comp_def]
      exact List.map_congr_left fun y _ => by simp only [goal.pact.rows _ _ _ (.inl hi), fun k a => goal.pact.rows k a _ (.inr hi)]
    have e2 : (z'.history i).prep = (z.history i).prep := by
      simp only [Stand.history, near.w, redo_runs, List.filter_map, List.map_map, Function.comp_def, redoRun_party]
      refine List.map_congr_left fun a ha => Prod.ext (redoRun_own1 a) ?_
      obtain ⟨ha, hp⟩ := List.mem_filter.1 ha
      exact congrArg PartyState.dither (own_fixed goal.pact tidy h.fed.redo ha (of_decide_eq_true hp ▸ hi))
    have e3 : (z'.history i).online = (z.history i).online := by
      have live := h.live
      simp only [Stand.history]
      rw [near.s] at live ⊢
      simp only [lifted, List.filter_map, List.map_map, Function.comp_def] at live ⊢
      refine List.map_congr_left fun b hb => ?_
      obtain ⟨hb, hp⟩ := List.mem_filter.1 hb
      obtain ⟨I, hI, -, hm, -⟩ := (live _ (List.mem_map_of_mem hb)).home
      rw [gap_mem goal tidy ahead (of_decide_eq_true hp ▸ hi) ⟨I, hI, hm⟩, add_zero]
    have e4 : (z'.history i).stored = (z.history i).stored := by simp only [Stand.history, near.s, lifted]
    show Shown.mk _ _ _ _ = Shown.mk _ _ _ _
    congr 1
  · have e : (z'.without i).w.runs = (redo (z.without i).w ω').runs := by
      rw [without_runs, near.w, redo_runs, redo_runs, without_runs, List.map_map, List.map_map]
      refine List.map_congr_left fun a ha => ?_
      have e2 : (redoRun (z.without i).w ω' (z.leave i a)).own.2 = (redoRun z.w ω' a).own.2 := by rw [redoRun_own2, redoRun_own2]; rfl
      simp only [Function.comp]
      rw [redoRun_eq (z.leave i a), e2]
      simp only [Stand.leave, near.w, redoRun_transcript, redoRun_party, redoRun_own1, redoRun_log, redoRun_wait, redoRun_result]
      rw [f]
      congr 3
      funext k
      exact if_ctx_congr Iff.rfl (fun q => congrArg some (streams_fixed tidy h.fed.redo goal.pact.rows ha
        (q.2.imp (fun e : k = i => e ▸ hi) fun e : a.party = i => e ▸ hi))) fun _ => rfl
    have e' := near.w
    have t1 : (z'.without i).w.tables = (redo (z.without i).w ω').tables := (congrArg World.tables e' :)
    have t2 : (z'.without i).w.tags = (redo (z.without i).w ω').tags := (congrArg World.tags e' :)
    have t3 : (z'.without i).w.committed = (redo (z.without i).w ω').committed := (congrArg World.committed e' :)
    generalize (z'.without i).w = u at e t1 t2 t3
    generalize redo (z.without i).w ω' = v at e t1 t2 t3
    cases u; cases v; congr
  · have e : gap P j ω' tot (z.without i).w n = gap P j ω' tot z.w n := rfl
    rw [e]
    simp only [Stand.without, near.s, lifted, List.map_map, Function.comp_def]
    congr 1
    exact List.map_congr_left fun b _ => by split_ifs <;> rfl
theorem spoils_twin (goal : Goal g P j ω ω' tot zf nf lf) (h : Inv g P j ω z₁ n₁ l₁) (gr : Swells P (cold P z₁) (cold P zf))
    (near : Near P j ω' tot z₁ n₁ z₁' n₁') : ¬ z'.Spoils z₁' := by
  rintro ⟨-, I, -, a', ha', sid, res, bad⟩
  rw [near.w, redo_runs] at ha'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
  rw [redoRun_transcript] at sid bad
  rw [redoRun_result] at res
  obtain ⟨κ, kept⟩ := Option.isSome_iff_exists.1 res
  obtain ⟨k, index⟩ := passed_index h.sane.toTidy ha sid
  rw [near.fallen, near.w] at bad
  exact bad (sound_twin goal h.sane.toTidy h.sub h.fed.redo gr ha kept index (h.clean a ha res))
theorem pass_twin {I : SessionId G} {n₀ : Notes G} {out} (goal : Goal g P j ω ω' tot zf nf lf) (h : Inv g P j ω z n l) (st : z.Steps z₁) (ok : ¬ z.Spoils z₁)
    (hb : b ∈ w.runs) (kept : b.result = some κ) (sid : b.transcript.sid = some I) (cm : w.committed = z.w.committed) (mv : n₀.moved = n.moved)
    (co : n₀.coins = (List.range w.tables.length).map ω) (re : redo w ω = w)
    (go : Goes (box G g) (passAt (insert j P) z w n₀ I b κ) l τ ((out, z₁), n₁) l₁) (ahead : Toward g P zf nf z₁ n₁ l₁) (near : Near P j ω' tot z n z' n') :
    ∃ z₁' n₁', Goes (box G g) (passAt P z' (redo w ω') ⟨(List.range w.tables.length).map ω', n'.moved⟩ I (redoRun w ω' b) κ) l τ ((out, z₁'), n₁') l₁ ∧
      Near P j ω' tot z₁ n₁ z₁' n₁' := by
  have inv₁ := (pass_inv goal.fit h st ok hb kept sid cm mv co re go).1
  have t₁ := inv₁.sane.toTidy
  obtain ⟨τ₁, τ₂, w₂, n₂, l₂, s₁, rfl, first, enter, rfl⟩ := goes_pass.1 go
  have ew := first_world first
  have hb₂ : b ∈ w₂.runs := by rw [ew]; exact hb
  obtain ⟨k, index₂⟩ := passed_index t₁ hb₂ sid
  have index : w.index b.transcript = some k := by rw [ew] at index₂; exact index₂
  have ps := passed goal.fit h st rfl hb kept sid index cm mv co re first
  have gr := h.sane.toTidy.grows st
  have tb : w₂.tables = w.tables := by rw [ew]
  have rb : redoRun w₂ ω' b = redoRun w ω' b := redoRun_congr (index₂.trans index.symm)
  have first' : Goes (box G g) (firstAt z.fallen P (redo w ω') ⟨(List.range w.tables.length).map ω', n'.moved⟩ I (redoRun w ω' b) κ) l τ₁
      (redo w₂ ω', ⟨(List.range w.tables.length).map ω', n₂.moved⟩) l₂ := by
    rw [goes_first index co] at first
    rw [goes_first (ω := ω') (k := k) (by simpa using index) (by simp), redo_committed]
    split_ifs at first ⊢
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := first
      exact ⟨rfl, rfl, by rw [near.moved, mv], rfl⟩
    obtain ⟨y, go', rfl, rfl⟩ := first
    have := opening_eq goal t₁ inv₁.sub inv₁.fed.redo ahead.grows hb₂ kept index₂ w.committed
    exact ⟨y, (show _ = _ from this) ▸ go', rfl, by rw [near.moved, mv]⟩
  obtain ⟨v, y, at', hy, yk⟩ := ps.record
  obtain ⟨-, crew, flat, -⟩ := ps.mid.fed.moved _ _ at' y hy
  obtain ⟨y₁, hy₁, -, o₁, -⟩ := (enter_mid goal.fit ps.mid ps.enters enter).2.moved _ _ at' y hy
  obtain ⟨yf, hf, -, of, -⟩ := ahead.moved _ _ at' y₁ hy₁
  have eq := entry_eq goal t₁ inv₁.sub inv₁.fed.redo ahead.grows hb₂ kept index₂ sid ⟨v, at'⟩ crew
    (fun y' e => by cases hf.symm.trans e; exact of.trans o₁) flat
  have lt := index_lt index
  let e' := withAdded P ⟨(List.range w.tables.length).map ω', n₂.moved⟩ (@World.entryAt (Bad.of z.fallen) G (redo w₂ ω') I (redoRun w ω' b) κ)
  obtain ⟨s₁', enter', ns⟩ := enter_twin (ω' := ω') (n' := ⟨(List.range w.tables.length).map ω', n₂.moved⟩) (o := e'.out) goal.fit ps.mid ps.enters enter
    (ends goal ahead) rfl (lifted_grows h.mid near.s gr.passed ps.pre) (by
      have c₁ : n₂.coins[k]? = some (ω k) := by simp [ps.mid.fed.coins, tb, lt]
      have c₂ : ((List.range w.tables.length).map ω')[k]? = some (ω' k) := by simp [lt]
      rw [rb] at eq
      simp only [e', withAdded, World.entryAt, gap, redo_committed, at', hy, yk, c₁, c₂, Option.bind_some, Option.map_some, Option.getD_some,
        redoRun_party, redoRun_transcript] at eq ⊢
      exact eq)
  refine ⟨{ z' with w := redo w₂ ω', s := s₁' }, _, goes_pass.2 ⟨τ₁, τ₂, redo w₂ ω', _, l₂, s₁', rfl, near.fallen ▸ first', ?_, rfl⟩,
    near.falls, near.opened, rfl, by rw [tb], ns⟩
  rw [near.fallen]
  convert enter' using 2
  simp only [e', withAdded, World.entryAt, redo_committed, redoRun_party, redoRun_transcript]
theorem move_near {x : Move G} {out : x.Reply} (goal : Goal g P j ω ω' tot zf nf lf) (h : Inv g P j ω z n l)
    (go : Goes (box G g) (moveAt ω (insert j P) x z n) l τ ((out, z₁), n₁) l₁) (ok : ¬ z.Spoils z₁) (ahead : Toward g P zf nf z₁ n₁ l₁)
    (near : Near P j ω' tot z n z' n') :
    ∃ z₁' n₁', Goes (box G g) (moveAt ω' P x z' n') l τ ((out, z₁'), n₁') l₁ ∧ Near P j ω' tot z₁ n₁ z₁' n₁' := by
  have st := go.steps
  have inv₁ := (move_inv goal.fit h go ok).1
  have t₁ := inv₁.sane.toTidy
  have get (c : ℕ) : z'.w.runs[c]? = z.w.runs[c]?.map (redoRun z.w ω') := by rw [near.w, redo_get]
  have hush (c a) : Near P j ω' tot (hushed z c a) n (hushed z' c (redoRun z.w ω' a)) n' :=
    ⟨near.falls, near.opened, by
      refine Eq.trans ?_ (redo_set (w := z.w) _ z.w.tags).symm
      rw [show redoRun z.w ω' { a with wait := none } = _ from redoRun_with a.log none a.result]
      simp only [hushed, near.w, redo_tags, redoRun_log, redoRun_result], near.notes, near.s⟩
  cases x with
  | online x =>
    obtain ⟨e, -⟩ := online_mid goal.fit h.mid go
    exact online_twin goal.fit h.mid go (e ▸ ends goal ahead) near
  | look =>
    rw [moveAt_view] at go ⊢
    obtain ⟨rfl, e, rfl⟩ := goes_pure.1 go
    cases e
    exact ⟨z', n', goes_pure.2 ⟨rfl, by rw [near.w, redo_tags, redo_length], rfl⟩, near⟩
  | abort c =>
    rw [moveAt_abort] at go ⊢
    obtain ⟨rfl, e, rfl⟩ := goes_pure.1 go
    rw [get]
    cases ha : z.w.runs[c]? <;> rw [ha] at e <;> cases e
    · exact ⟨z', n', goes_pure.2 ⟨rfl, rfl, rfl⟩, near⟩
    rename_i a
    refine ⟨_, n', goes_pure.2 ⟨rfl, ?_, rfl⟩, hush c a⟩
    suffices lastWord z'.fallen z'.w (redoRun z.w ω' a) = lastWord z.fallen z.w a by rw [← this]; rfl
    simp only [lastWord, redoRun_wait, redoRun_transcript, redoRun_log]
    split_ifs with d
    swap
    · rfl
    have early : ¬ ({ a with wait := none } : PrepRun G).Locked := fun lk => letI := Bad.of z.fallen
      let ⟨y, hy, s⟩ := Fallen.locked_head h.sane.tidy ha lk; d.2.2.2 y hy s
    have := own_ended goal t₁ inv₁.sub inv₁.fed.redo ahead.grows (set_mem ha) rfl early
    rw [show redoRun (hushed z c a).w ω' { a with wait := none } = _ from redoRun_with (w := z.w) a.log none a.result] at this
    rw [near.fallen, near.w]
    exact congrArg₂ _ (congrArg (·.streams) this) (congrArg (·.dither) this)
  | start i t =>
    rw [moveAt_start] at go ⊢
    obtain ⟨rfl, e, rfl⟩ := goes_pure.1 go
    have b : Begins z' i t ↔ Begins z i t := by simp only [Begins, near.fallen, near.w, redo_length, near.s, share_lifted]
    split_ifs at e with s <;> cases e
    · rw [if_pos (b.2 s)]
      exact ⟨_, n', goes_pure.2 ⟨rfl, rfl, rfl⟩, near.falls, near.opened, by rw [redo_begun, near.w], near.notes, near.s⟩
    · rw [if_neg (mt b.1 s)]
      exact ⟨z', n', goes_pure.2 ⟨rfl, rfl, rfl⟩, near⟩
  | reply c r p =>
    have hy' : hears z' c r p = hears z c r p := hears_redo near.falls near.w
    rcases hy : hears z c r p with _ | x | q <;> rw [hy] at hy'
    · rw [moveAt_deaf hy] at go
      obtain ⟨rfl, e, rfl⟩ := goes_pure.1 go
      cases e; exact ⟨z', n', moveAt_deaf hy' ▸ goes_pure.2 ⟨rfl, rfl, rfl⟩, near⟩
    · obtain ⟨a, ha⟩ := hears_run hy
      rw [moveAt_word ha hy] at go
      obtain ⟨rfl, e, rfl⟩ := goes_pure.1 go
      cases e; exact ⟨_, n', moveAt_word (by rw [get, ha]; rfl) hy' ▸ goes_pure.2 ⟨rfl, rfl, rfl⟩, hush c a⟩
    obtain ⟨a, ha⟩ := hears_run hy
    have ha' : z'.w.runs[c]? = some (redoRun z.w ω' a) := by rw [get, ha]; rfl
    obtain ⟨rn, -, cm, mv⟩ := taken_same (ω := ω) (z := z) (n := n) (c := c) (a := a) (r := r) (p := p)
    obtain ⟨re, co, rb⟩ := taken_fed (r := r) (p := p) h ha
    have tk := taken_redo (ω := ω) (r := r) (p := p) h.sane.toTidy ha h.fed.count near.falls near.w near.coins
    cases q with
    | ask x => exact x.elim
    | send o k =>
      rw [moveAt_send ha hy] at go
      rw [moveAt_send ha' hy', tk, near.fallen]
      obtain ⟨rfl, e, rfl⟩ := goes_pure.1 go
      cases e
      generalize taken ω z n c a r p = u at *
      let _ := Bad.of z.fallen
      have seen := seen_back goal inv₁.sane inv₁.sub inv₁.fed.redo ahead.grows _ (List.mem_map_of_mem (set_mem (rn ▸ ha))) (o, o.body (u.1.own u.2.2))
        (by rw [redoRun_log]; exact List.mem_cons_self)
      rw [show redoRun (u.1.flown c u.2.2 o k) ω' _ = _ from redoRun_with (w := u.1) (a := u.2.2) _ _ u.2.2.result] at seen
      have msg : o.body ((redo u.1 ω').own (redoRun u.1 ω' u.2.2)) = o.body (u.1.own u.2.2) := seen.symm
      refine ⟨_, _, goes_pure.2 ⟨rfl, ?_, rfl⟩, near_still (w := u.1.flown c u.2.2 o k) near cm mv⟩
      simp only [msg, World.flown, Prod.mk.injEq, true_and, and_true, Stand.mk.injEq]
      rw [redo_set, show redoRun u.1 ω' _ = _ from redoRun_with (w := u.1) (a := u.2.2) _ _ u.2.2.result]
      simp only [redoRun_party, redoRun_transcript, redoRun_log, redoRun_result, redo_tags]
    | fail =>
      rw [moveAt_fail ha hy] at go
      rw [moveAt_fail ha' hy', tk]
      obtain ⟨rfl, e, rfl⟩ := goes_pure.1 go
      cases e
      refine ⟨_, _, goes_pure.2 ⟨rfl, ?_, rfl⟩, near_still near cm mv⟩
      rw [redo_set]; rfl
    | done κ =>
      obtain ⟨I, sid⟩ := taken_sid (ω := ω) (z := z) (n := n) (c := c) (a := a) (r := r) (p := p)
      rw [moveAt_done ha hy sid] at go
      rw [moveAt_done (I := I) ha' hy' (by rw [tk]; simpa using sid), tk]
      generalize taken ω z n c a r p = u at *
      have := pass_twin (w := { u.1 with runs := u.1.runs.set c { u.2.2 with result := some κ } }) (b := { u.2.2 with result := some κ }) goal h st ok (set_mem (rn ▸ ha)) rfl sid cm mv co (redo_put re rb _ _ _ _) go ahead near
      rw [redo_set, redoRun_set (w := u.1) (u.1.runs.set _ _), show redoRun u.1 ω' { u.2.2 with result := some κ } = _ from redoRun_with u.2.2.log u.2.2.wait _] at this
      simpa only [redoRun_log, redoRun_wait, redo_tags] using this
theorem move_twin {x : Move G} {out : x.Reply} (goal : Goal g P j ω ω' tot zf nf lf) (h : Inv g P j ω z n l)
    (go : Goes (box G g) (moveAt ω (insert j P) x z n) l τ ((out, z₁), n₁) l₁) (ok : ¬ z.Spoils z₁) (ahead : Toward g P zf nf z₁ n₁ l₁)
    (near : Near P j ω' tot z n z' n') :
    ∃ z₁' n₁', Goes (box G g) (moveAt ω' P x z' n') l τ ((out, z₁'), n₁') l₁ ∧ Near P j ω' tot z₁ n₁ z₁' n₁' ∧ ¬ z'.Spoils z₁' :=
  let ⟨z₁', n₁', go', near'⟩ := move_near goal h go ok ahead near
  ⟨z₁', n₁', go', near', spoils_twin goal (move_inv goal.fit h go ok).1 ahead.grows near'⟩
end MoulinMajority.Adaptive.More.Late
