import MoulinMajority.Adaptive.Proof.MorePass
import MoulinMajority.Adaptive.Proof.MoreFalls
/-! # All moves keep the invariant -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {ω ω' : ℕ → Coins G} {tot : ℕ → OutputShares}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {c : ℕ} {a b : PrepRun G} {r : Broadcast G} {p : Private G} {i : Party G} {κ : PrepResult G}

theorem inv_start : Inv g P j ω .init ⟨[], []⟩ [] :=
  ⟨empty_subset _, Stand.sane_init, ⟨rfl, rfl, fun _ h => (nomatch h), rfl, fun _ _ h => (nomatch h)⟩, fun _ h => (nomatch h), fun _ h => (nomatch h),
    Stand.sounds_init⟩
theorem near_start : Near P j ω' tot (.init : Stand G) ⟨[], []⟩ .init ⟨[], []⟩ := ⟨rfl, rfl, rfl, rfl, rfl⟩
section
variable (ha : z.w.runs[c]? = some a)
include ha
theorem moveAt_send {o k} (h : hears z c r p = some (.inr (.send o k))) : letI := Bad.of z.fallen; let u := taken ω z n c a r p
    moveAt ω D (.reply c r p) z n = pure ((.sent (o.body (u.1.own u.2.2)), { z with w := u.1.flown c u.2.2 o k }), u.2.1) := moveAt_reply ha h
theorem moveAt_fail (h : hears z c r p = some (.inr .fail)) : let u := taken ω z n c a r p
    moveAt ω D (.reply c r p) z n = pure ((.quiet, { z with w := { u.1 with runs := u.1.runs.set c u.2.2 } }), u.2.1) := moveAt_reply ha h
theorem moveAt_done (h : hears z c r p = some (.inr (.done κ))) {I} (sid : (taken ω z n c a r p).2.2.transcript.sid = some I) : let u := taken ω z n c a r p
    moveAt ω D (.reply c r p) z n =
      passAt D z { u.1 with runs := u.1.runs.set c { u.2.2 with result := some κ } } u.2.1 I { u.2.2 with result := some κ } κ :=
  (moveAt_reply ha h).trans (settle_pass (b := { (taken ω z n c a r p).2.2 with result := some κ }) sid)
end
theorem hears_run {y} (h : hears z c r p = some y) : ∃ a, z.w.runs[c]? = some a := by
  cases e : z.w.runs[c]? with
  | none => simp [hears, World.hears, e] at h
  | some a => exact ⟨a, rfl⟩
theorem taken_sid : ∃ I, (taken ω z n c a r p).2.2.transcript.sid = some I := by
  simp only [taken, heard, Transcript.sid, List.getLast?_cons, Option.map_some]; exact ⟨_, rfl⟩
theorem taken_same : let u := taken ω z n c a r p
    u.1.runs = z.w.runs ∧ u.1.tags = z.w.tags ∧ u.1.committed = z.w.committed ∧ u.2.1.moved = n.moved := by
  simp only [taken, drawnAt]
  split
  · split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
theorem Fed.count (h : Fed ω w n) : n.coins.length = w.tables.length := by simp [h.coins]
theorem taken_fed (h : Inv g P j ω z n l) (ha : z.w.runs[c]? = some a) : let u := taken ω z n c a r p
    redo u.1 ω = u.1 ∧ u.2.1.coins = (List.range u.1.tables.length).map ω ∧ redoRun u.1 ω u.2.2 = u.2.2 := by
  have := taken_redo (ω := ω) (r := r) (p := p) h.sane.toTidy ha h.fed.count rfl h.fed.redo.symm h.fed.coins
  rw [redoRun_fed h.fed.redo (List.mem_of_getElem? ha)] at this
  exact ⟨(congrArg (·.1) this).symm, congrArg (·.2.1.coins) this, (congrArg (·.2.2) this).symm⟩
theorem redo_put (re : redo w ω = w) (rb : redoRun w ω b = b) (lg wt rs tg) :
    redo { w with runs := w.runs.set c { b with log := lg, wait := wt, result := rs }, tags := tg } ω =
      { w with runs := w.runs.set c { b with log := lg, wait := wt, result := rs }, tags := tg } := by
  rw [redo_set, redoRun_with, re, rb]
theorem redo_begun {t : Task G} : redo (w.begun Task.plan i t) ω = (redo w ω).begun Task.plan i t := by
  simp only [redo, World.begun, List.map_append, List.map_cons, List.map_nil]
  congr 3
  exact if_neg fun h => by simpa using h.2.1
theorem set_mem {α : Type} {m : List α} {x y : α} (h : m[c]? = some x) : y ∈ m.set c y :=
  List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1)
theorem passed_index (t : z₁.Tidy) (hb : b ∈ z₁.w.runs) {I} (sid : b.transcript.sid = some I) : ∃ k, z₁.w.index b.transcript = some k :=
  letI := Bad.of z₁.fallen; index_of t.tidy hb fun e => by simp [Transcript.sid, e] at sid
theorem first_world {I : SessionId G} {w₂ n₂ l₂} (go : Goes (box G g) (firstAt F D w n I b κ) l τ (w₂, n₂) l₂) : w₂ = { w with committed := w₂.committed } := by
  unfold firstAt at go
  split_ifs at go
  · cases (goes_pure.1 go).2.1; rfl
  · cases e : (w.index b.transcript).bind fun k => n.coins[k]?.map (k, ·) <;> rw [e] at go
    · cases (goes_pure.1 go).2.1; rfl
    · obtain ⟨_, -, e⟩ := goes_map.1 go
      cases e; rfl
theorem pass_inv {I : SessionId G} {n₀ : Notes G} {out} (fit : G.Fit) (h : Inv g P j ω z n l) (st : z.Steps z₁) (ok : ¬ z.Spoils z₁)
    (hb : b ∈ w.runs) (kept : b.result = some κ) (sid : b.transcript.sid = some I) (cm : w.committed = z.w.committed) (mv : n₀.moved = n.moved)
    (co : n₀.coins = (List.range w.tables.length).map ω) (re : redo w ω = w)
    (go : Goes (box G g) (passAt (insert j P) z w n₀ I b κ) l τ ((out, z₁), n₁) l₁) : Inv g P j ω z₁ n₁ l₁ ∧ Later g z.w n l n₁ l₁ := by
  obtain ⟨τ₁, τ₂, w₂, n₂, l₂, s₁, -, first, enter, rfl⟩ := goes_pass.1 go
  have ew := first_world first
  obtain ⟨k, index⟩ := passed_index (b := b) (h.sane.toTidy.step st) (by rw [ew]; exact hb) sid
  have ps := passed fit h st rfl hb kept sid (by rw [ew] at index; exact index) cm mv co re first
  obtain ⟨m, la⟩ := enter_mid fit ps.mid ps.enters enter
  exact ⟨inv_of fit h st ok m, ps.later.trans la (h.sane.toTidy.grows st).passed⟩
theorem move_inv {x : Move G} {out : x.Reply} (fit : G.Fit) (h : Inv g P j ω z n l)
    (go : Goes (box G g) (moveAt ω (insert j P) x z n) l τ ((out, z₁), n₁) l₁) (ok : ¬ z.Spoils z₁) :
    Inv g P j ω z₁ n₁ l₁ ∧ Later g z.w n l n₁ l₁ := by
  have st := go.steps
  have gr := h.sane.toTidy.grows st
  have still (e : z₁.s = z.s) (e' : l₁ = l) (cm : z₁.w.committed = z.w.committed) (mv : n₁.moved = n.moved)
      (co : n₁.coins = (List.range z₁.w.tables.length).map ω) (re : redo z₁.w ω = z₁.w) : Inv g P j ω z₁ n₁ l₁ ∧ Later g z.w n l n₁ l₁ :=
    ⟨inv_of fit h st ok (e ▸ e' ▸ h.mid.still gr cm mv co re), e' ▸ later_of (mv ▸ List.prefix_rfl) fun _ _ _ => le_rfl⟩
  have hush {c a} (ha : z.w.runs[c]? = some a) : redo (hushed z c a).w ω = (hushed z c a).w :=
    redo_put h.fed.redo (redoRun_fed h.fed.redo (List.mem_of_getElem? ha)) _ _ _ _
  cases x with
  | online x =>
    obtain ⟨e, m, la⟩ := online_mid fit h.mid go
    exact ⟨inv_of fit h st ok (e ▸ m), la⟩
  | look => cases goes_pure.1 go with | intro _ e => cases e.1; exact ⟨e.2 ▸ h, e.2 ▸ .refl⟩
  | abort c =>
    rw [moveAt_abort] at go
    obtain ⟨-, e, rfl⟩ := goes_pure.1 go
    cases ha : z.w.runs[c]? <;> rw [ha] at e <;> cases e
    exacts [⟨h, .refl⟩, still rfl rfl rfl rfl h.fed.coins (hush ha)]
  | start i t =>
    rw [moveAt_start] at go
    obtain ⟨-, e, rfl⟩ := goes_pure.1 go
    split_ifs at e <;> cases e
    exacts [still rfl rfl rfl rfl h.fed.coins (by rw [redo_begun, h.fed.redo]), ⟨h, .refl⟩]
  | reply c r p =>
    rcases hy : hears z c r p with _ | x | q
    · rw [moveAt_deaf hy] at go
      obtain ⟨-, e, rfl⟩ := goes_pure.1 go
      cases e; exact ⟨h, .refl⟩
    · obtain ⟨a, ha⟩ := hears_run hy
      rw [moveAt_word ha hy] at go
      obtain ⟨-, e, rfl⟩ := goes_pure.1 go
      cases e; exact still rfl rfl rfl rfl h.fed.coins (hush ha)
    obtain ⟨a, ha⟩ := hears_run hy
    obtain ⟨rn, -, cm, mv⟩ := taken_same (ω := ω) (z := z) (n := n) (c := c) (a := a) (r := r) (p := p)
    obtain ⟨re, co, rb⟩ := taken_fed (r := r) (p := p) h ha
    cases q with
    | ask x => exact x.elim
    | send o k =>
      rw [moveAt_send ha hy] at go
      obtain ⟨-, e, rfl⟩ := goes_pure.1 go
      cases e; exact still rfl rfl cm mv co (redo_put re rb _ _ _ _)
    | fail =>
      rw [moveAt_fail ha hy] at go
      obtain ⟨-, e, rfl⟩ := goes_pure.1 go
      cases e; exact still rfl rfl cm mv co (redo_put re rb _ _ _ _)
    | done κ =>
      obtain ⟨I, sid⟩ := taken_sid (ω := ω) (z := z) (n := n) (c := c) (a := a) (r := r) (p := p)
      rw [moveAt_done ha hy sid] at go
      refine pass_inv fit h st ok ?_ rfl ?_ ?_ mv ?_ ?_ go
      exacts [set_mem (rn ▸ ha), sid, cm, co, redo_put re rb _ _ _ _]

/-! ## The right side -/
theorem Near.fallen (near : Near P j ω' tot z n z' n') : z'.fallen = z.fallen := congrArg List.toFinset near.falls
theorem Near.coins (near : Near P j ω' tot z n z' n') : n'.coins = (List.range z.w.tables.length).map ω' := by rw [near.notes]
theorem Near.moved (near : Near P j ω' tot z n z' n') : n'.moved = n.moved := by rw [near.notes]
theorem near_still (near : Near P j ω' tot z n z' n') (cm : w.committed = z.w.committed) (mv : n₁.moved = n.moved) :
    Near P j ω' tot { z with w := w } n₁ { z' with w := redo w ω' } ⟨(List.range w.tables.length).map ω', n'.moved⟩ :=
  ⟨near.falls, near.opened, rfl, by rw [near.moved, mv], near.s.trans (by congr 1; funext no i; simp only [gap, cm, mv])⟩
theorem spoils_twin (goal : Goal g P j ω ω' tot zf nf lf) (h : Inv g P j ω z₁ n₁ l₁) (gr : (cold P z₁).Grows (cold P zf))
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
    (goal.ends ahead) rfl (lifted_grows h.mid near.s gr.passed ps.pre) (by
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
    exact online_twin goal.fit h.mid go (e ▸ goal.ends ahead) near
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
      letI := Bad.of z.fallen
      have seen := seen_back goal t₁ inv₁.sub inv₁.fed.redo ahead.grows _ (List.mem_map_of_mem (set_mem (rn ▸ ha))) (o, o.body (u.1.own u.2.2))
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
end MoulinMajority.Adaptive.More
