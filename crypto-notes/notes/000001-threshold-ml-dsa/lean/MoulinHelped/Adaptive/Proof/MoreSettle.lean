import MoulinHelped.Adaptive.Proof.MoreSafe
import MoulinHelped.Adaptive.Proof.MoreOldCalls
/-! # A run after the commit point goes on until it sends or ends: the left side -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {Sx : ℕ → ℕ → Prop} {ω ω' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {c no : ℕ} {a a' : OnlineRun G} {v : OutputShares} {lev : ℕ → ℕ} {r : Response G}

theorem settle_ask (h : s.runs[c]? = some a) (x : Ask) (k : x.Ans → PostCommit G (Option ReadyBatch)) :
    State.settle (Sim.hooksAt D) c (.ask x k) s n = viaIdeal (s.serve a x) >>= fun y => State.settle (Sim.hooksAt D) c (k y.1) y.2 n := by
  simp only [State.settle, h, Option.elim]
  show (((·, n) <$> viaIdeal (s.serve a x)) >>= _ : OverIdeal _) = _
  rw [bind_map_left]
/-- The run with the move v on its points. -/
def pushRun (D : Finset (Party G)) (ρ no : ℕ) (v : OutputShares) (b : OnlineRun G) : OnlineRun G :=
  if b.own.1 = no then { b with own := (b.own.1, b.own.2 + zeroOn D ρ b.party • v) } else b
theorem pushed_runs (ρ : ℕ) : (pushed D ρ no v s).runs = s.runs.map (pushRun D ρ no v) := rfl
theorem settle_send (h : s.runs[c]? = some a) (f : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)) :
    State.settle (Sim.hooksAt D) c (.send f k) s n = (fun v => let ρ := a.transcript.task.committee
      ((pushed D ρ a.own.1 v s).sends c (pushRun D ρ a.own.1 v a) f k, noted a.own.1 v n)) <$> pull a n.moved f.step := by
  simp only [State.settle, h, Option.elim]
  show (@Sim.ahead G (Bad.of D) a f.step s n >>= _ : OverIdeal _) = _
  rw [ahead_eq, bind_map_left, map_eq_pure_bind]
  refine bind_congr fun v => ?_
  simp only [pushed_runs, List.getElem?_map, h, Option.map_some, Option.getD_some]
  rfl
theorem Goes.serve {x : Ask} {y : x.Ans} (h : Goes (box G g) (viaIdeal (s.serve a x)) l τ (y, s₁) l₁) :
    l₁ = l ∧ Fair g x y ∧ s₁.runs = s.runs := by
  letI := Bad.of (∅ : Finset (Party G))
  obtain ⟨e, m⟩ := h.via
  rw [fixed_serve, PMF.mem_support_pure_iff, Prod.mk.injEq] at m
  obtain ⟨rfl, rfl⟩ := m
  refine ⟨e, ?_, did_runs ..⟩
  cases x with
  | matrix rho => rfl
  | offsets r A mu wt =>
    intro τ h e
    exact h (by simp [Ask.ans, e])
  | _ => trivial

theorem pushRun_eq (ρ : ℕ) (b : OnlineRun G) : pushRun D ρ no v b =
    { b with own := (b.own.1, b.own.2 + if b.own.1 = no then zeroOn D ρ b.party • v else 0) } := by
  unfold pushRun; split_ifs <;> simp
theorem noted_get (m : ℕ) : (noted no v n).moved[m]? =
    n.moved[m]?.map fun y => if no = m then { y with total := y.total + v, secret := y.secret + v } else y := by
  simp only [noted, List.getElem?_modify]
  split_ifs <;> simp
theorem room_after (t : Task G) (Rv : ℕ → Prop) : room t.afterCommit Rv = room t Rv := by
  letI := Bad.of (∅ : Finset (Party G))
  exact room_congr (Task.after_tries _) (Task.after_guards _) fun _ => .rfl
theorem levels_flat {t : Task G} (h : t.receivers ≠ ∅) (l : List KeyState) (no : ℕ) : levels l t no = fun _ => 3 := by
  cases t <;> first | rfl | exact absurd rfl h
theorem lows_le (t : Task G) : lows Sx l t no ≤ levels l t no := by
  cases t <;> first | exact le_rfl | skip
  intro k; simp only [lows, levels]; split_ifs; exacts [le_rfl, Nat.zero_le _]
theorem lows_high (t : Task G) : lows Sx l t no ≤ highs Sx l t no := fun k => by
  have top : levels l t no k ≤ 3 := by
    cases t <;> first | exact le_rfl | skip
    rename_i key _
    simp only [levels, level_eq, levelAt, tryLevel]
    split_ifs
    · exact le_rfl
    · cases l[key.keyNo]? with
      | none => exact le_rfl
      | some y => dsimp only [Option.elim]; cases y.tries.get _ _; exacts [le_rfl, stageLevel_le _ _]
  unfold highs
  split_ifs
  exacts [lows_le t k, (lows_le t k).trans top]
theorem lows_after (t : Task G) : lows Sx l t.afterCommit no = lows Sx l t no := by
  rcases t with _ | ⟨S, key, K, _ | k, w, b⟩ | _ <;> rfl
theorem Rises.lows {m : ℕ} {t : Task G} (h : Rises G m l l₁) (lt : no < m) : lows Sx l t no ≤ lows Sx l₁ t no := by
  cases t <;> first | exact le_rfl | skip
  intro k; simp only [More.lows]; split_ifs; exacts [h _ _ lt k, le_rfl]
theorem Rises.highs {m : ℕ} {t : Task G} (h : Rises G m l l₁) (lt : no < m) : highs Sx l t no ≤ highs Sx l₁ t no := fun k => by
  simp only [More.highs]; split_ifs; exacts [h.levels lt k, le_rfl]
theorem highs_flat {t : Task G} (h : t.receivers ≠ ∅) : highs Sx l t no = fun _ => 3 := by
  funext k; simp only [highs, levels_flat h, ite_self]
theorem raise_lows {t : Task G} {ts : List ℕ} {x : Step} (le : lev ≤ lows Sx l t no) (names : ∀ k, Names ts x k → Sx no k)
    (up : raise lev ts x ≤ levels l₁ t no) : raise lev ts x ≤ lows Sx l₁ t no := by
  cases t <;> first | exact up | skip
  intro k
  have := le k
  simp only [lows] at this ⊢
  split_ifs at this ⊢ with e
  · exact up k
  · refine le_of_eq_of_le ?_ this
    have n := mt (names k) e
    cases x <;> simp only [Names] at n <;> simp [raise, n]
/-- Run a has opened a session of six or four rounds. -/
def Opened (w : World G) (a : OnlineRun G) : Prop := ∃ C ∈ (crowds w)[a.own.1]?, C.Wave a.transcript ∧ C.at a.transcript = 3
variable (g Sx) in
/-- The steps p of run a are safe. -/
abbrev Clear (w : World G) (a : OnlineRun G) (p : PostCommit G (Option ReadyBatch)) (lev : ℕ → ℕ) : Prop :=
  Soft g a.transcript.task (Told w a.own.1) (fun τ => Told w a.own.1 τ ∧ Sx a.own.1 τ) (Opened w a)
    (∀ τ ∈ (a.transcript.past.headD {}).request.1, Sx a.own.1 τ) p a.transcript.past lev
/-- The parties and points of all runs. -/
def owns (s : State G) : List (Party G × ℕ × OutputShares) := s.runs.map fun b => (b.party, b.own)
theorem Lively.lt (h : Lively g Sx ω D w n l a) : a.own.1 < w.committed.length := by
  obtain ⟨I, hI, -⟩ := h.home
  exact (List.getElem?_eq_some_iff.1 hI).1
/-- A move that is hidden keeps what holds of a run. -/
theorem Lively.push {b : OnlineRun G} {ρ : ℕ} (h : Lively g Sx ω D w n l b) (wide : v .wideMask = 0) (up : ∀ k, Rises G k l l₁) :
    Lively g Sx ω D w (noted no v n) l₁ (pushRun D ρ no v b) := by
  rw [pushRun_eq]
  obtain ⟨I, hI, e, m, hw⟩ := h.home
  refine ⟨⟨I, hI, e, m, fun k y hy => ?_⟩, fun k hk => ?_, h.ready⟩
  · rw [noted_get, Option.mem_def, Option.map_eq_some_iff] at hy
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    have := hw k y₀ hy₀
    have z : (if b.own.1 = no then zeroOn D ρ b.party • v else 0) .wideMask = 0 := by split_ifs <;> simp [wide]
    simp only [Pi.add_apply, z, add_zero, this]
    split_ifs <;> rfl
  · obtain ⟨lev, le, safe⟩ := h.wait k hk
    exact ⟨lev, le.trans ((up (b.own.1 + 1)).lows (Nat.lt_succ_self _)), safe⟩
theorem Fed.note {I : SessionId G × (Party G → OutputShares)} (h : Fed g Sx ω w n) (hI : w.committed[no]? = some I)
    (hid : Hidden (mat g I.1.1) (highs Sx l I.1.1 no) v) (wi : Within I.1.1 (Told w no) v) : Fed g Sx ω w (noted no v n) := by
  refine ⟨h.coins, h.redo, h.zero, by simpa [noted] using h.length, fun m J hJ y hy => ?_, fun m J hJ y hy => ?_⟩
  all_goals
    rw [noted_get, Option.mem_def, Option.map_eq_some_iff] at hy
    obtain ⟨y₀, hy₀, rfl⟩ := hy
  · obtain ⟨h1, h2, h3, h4⟩ := h.moved m J hJ y₀ hy₀
    split_ifs with e
    · subst e
      cases hI.symm.trans hJ
      refine ⟨h1, h2, fun k => ?_, h4.add wi⟩
      rw [highs_flat k] at hid
      simp [h3 k, hid.eq_zero]
    · exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨h1, h2⟩ := h.first m J hJ y₀ hy₀
    split_ifs with e
    · subst e
      cases hI.symm.trans hJ
      refine ⟨h1, ?_⟩
      show Hidden _ _ (y₀.total + v - y₀.first)
      rw [add_sub_right_comm]
      exact h2.add (hid.mono fun k => by unfold highs; split_ifs; exacts [Nat.zero_le _, le_rfl])
    · exact ⟨h1, h2⟩
theorem later_note {I : SessionId G × (Party G → OutputShares)} (hI : w.committed[no]? = some I)
    (hid : Hidden (mat g I.1.1) (highs Sx l I.1.1 no) v) (up : ∀ k, Rises G k l l₁) : Later g Sx w n l (noted no v n) l₁ := by
  refine ⟨up _, fun m J hJ y hy => ⟨_, by rw [noted_get, Option.mem_def, hy]; rfl, ?_⟩⟩
  split_ifs with e
  · subst e
    cases hI.symm.trans hJ
    exact ⟨rfl, ⟨rfl, rfl⟩, by simp, by simpa using hid⟩
  · exact ⟨rfl, ⟨rfl, rfl⟩, by simp, by simpa using Hidden.zero⟩
theorem forall_set {α : Type} {p : α → Prop} {l : List α} {x : α} (h : ∀ b ∈ l, p b) (hx : p x) (c : ℕ) : ∀ b ∈ l.set c x, p b :=
  fun b hb => (List.mem_or_eq_of_mem_set hb).elim (h b) (· ▸ hx)

/-- What the calls before a step give, in terms of the session of the run. -/
theorem Mid.pull (fit : G.Fit) (h : Mid g P j Sx ω w s n l) (ha : a ∈ s.runs) {x : Step} (go : Goes (box G g) (pull a n.moved x) l τ v l₁)
    (names : ∀ τ, Names (a.transcript.past.getD 1 {}).request.1 x τ → Told w a.own.1 τ ∧ Sx a.own.1 τ) :
    Mid g P j Sx ω w (pushed (insert j P) a.transcript.task.committee a.own.1 v s) (noted a.own.1 v n) l₁ ∧ Later g Sx w n l (noted a.own.1 v n) l₁ ∧
      ∀ lev ≤ lows Sx l a.transcript.task a.own.1, raise lev (a.transcript.past.getD 1 {}).request.1 x ≤ lows Sx l₁ a.transcript.task a.own.1 := by
  have live := h.live a ha
  obtain ⟨sg, up, hid, rise, wi⟩ := go.pull (Rv := Told w a.own.1) h.signer (h.fed.length ▸ live.lt)
  obtain ⟨I, hI, e, -⟩ := live.home
  have ok : I.1.1.afterCommit.Ok := letI := Bad.of (∅ : Finset (Party G)); (h.tasks I (List.mem_of_getElem? hI)).after fit
  have wi' : Within I.1.1 (Told w a.own.1) v := by
    have := wi (e ▸ ok) fun τ q => (names τ q).1
    intro x; rw [← room_after, ← e]; exact this x
  have hid' : Hidden (mat g I.1.1) (highs Sx l I.1.1 a.own.1) v := by
    have := hid (highs Sx l I.1.1 a.own.1) fun k q => by rw [highs, if_pos (names k q).2, e, levels_after]
    rwa [e, mat_after] at this
  refine ⟨⟨h.tasks, h.fed.note hI hid' wi', sg, fun b hb => ?_⟩, later_note hI hid' up,
    fun lev le => raise_lows le (fun k q => (names k q).2) (rise lev (le.trans (lows_le _)))⟩
  obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
  exact (h.live b₀ hb₀).push (hid'.other _ (by simp) (by simp)) up

/-- The steps end in the ready batch pool, with no message on the way. -/
def Closes (pool : ReadyBatch) : PostCommit G (Option ReadyBatch) → Prop
  | .done b => b = some pool
  | .ask _ k => ∃ y, Closes pool (k y)
  | _ => False
theorem not_closes {pool : ReadyBatch} (q : PostCommit G Unit) : ¬ Closes pool ((fun _ => none) <$> q) := by
  induction q with
  | done => exact nofun
  | fail => exact id
  | send => exact id
  | ask x k ih => exact fun ⟨y, h⟩ => ih y h
theorem ready_own (b : Option ReadyBatch) {x : Output} (h : x ≠ .part) : (a.ready b).own.2 x = a.own.2 x := by
  cases b
  exacts [rfl, update_of_ne h ..]
theorem settle_mid (fit : G.Fit) (p : PostCommit G (Option ReadyBatch)) : ∀ {s : State G} {τ : Calls}, Mid g P j Sx ω w s n l → s.runs[c]? = some a →
    lev ≤ lows Sx l a.transcript.task a.own.1 → Clear g Sx w a p lev →
    Goes (box G g) (State.settle (Sim.hooksAt (insert j P)) c p s n) l τ ((r, s₁), n₁) l₁ → Mid g P j Sx ω w s₁ n₁ l₁ ∧ Later g Sx w n l n₁ l₁ := by
  induction p with
  | done b =>
    intro s τ h ha le safe go
    obtain ⟨-, e, rfl⟩ := goes_pure.1 go
    cases e
    refine ⟨⟨h.tasks, h.fed, h.signer, ?_⟩, .refl⟩
    have live := h.live a (List.mem_of_getElem? ha)
    show ∀ x ∈ s.runs.modify c _, _
    rw [List.modify_eq_set_getElem?, ha]
    refine forall_set h.live ?_ c
    obtain ⟨I, hI, et, seat, wide⟩ := live.home
    exact ⟨⟨I, hI, et, seat, fun k y hy => (ready_own (x := .wideMask) b nofun).trans (wide k y hy)⟩, live.wait, fun pool e => safe pool (by cases b <;> cases e; rfl)⟩
  | fail =>
    intro s τ h ha le safe go
    obtain ⟨-, e, rfl⟩ := goes_pure.1 go
    cases e
    exact ⟨h, .refl⟩
  | ask x k ih =>
    intro s τ h ha le safe go
    rw [settle_ask ha, goes_bind] at go
    obtain ⟨τ₁, τ₂, ⟨y, s₂⟩, l₂, -, g₁, g₂⟩ := go
    obtain ⟨rfl, fair, runs⟩ := g₁.serve
    exact ih y ⟨h.tasks, h.fed, h.signer, runs ▸ h.live⟩ (runs ▸ ha) le (safe.2 y fair) g₂
  | send f k _ =>
    intro s τ h ha le safe go
    rw [settle_send ha, goes_map] at go
    obtain ⟨v, go, e⟩ := go
    cases e
    obtain ⟨mid, later, rise⟩ := h.pull fit (List.mem_of_getElem? ha) go safe.1
    refine ⟨⟨mid.tasks, mid.fed, mid.signer, forall_set mid.live ?_ c⟩, later⟩
    have live := mid.live _ (List.mem_map_of_mem (List.mem_of_getElem? ha))
    change Lively _ _ _ _ _ _ _ (pushRun _ _ _ _ _) at live
    rw [pushRun_eq] at live ⊢
    obtain ⟨q, hq, next⟩ := safe.2.2
    refine ⟨live.home, fun k' hk => ?_, live.ready⟩
    cases hk
    refine ⟨_, rise lev le, q, hq.imp_right fun ⟨⟨C, hC, wave, at'⟩, echo, on'⟩ => ⟨⟨C, hC, wave, at', fun y hy => ?_⟩, on'⟩, next⟩
    cases hy; exact echo
/-- The points move with the record, or the batch becomes ready. The calls name attempts of six rounds alone. -/
theorem settle_shape {m : ℕ} (p : PostCommit G (Option ReadyBatch)) : ∀ {s : State G} {τ : Calls}, s.runs[c]? = some a → Clear g Sx w a p lev →
    Goes (box G g) (State.settle (Sim.hooksAt D) c p s n) l τ ((r, s₁), n₁) l₁ →
    ((∃ v, n₁ = noted a.own.1 v n ∧ owns s₁ = owns (pushed D a.transcript.task.committee a.own.1 v s)) ∨
      ∃ pool, Closes pool p ∧ n₁ = n ∧ s₁.runs = s.runs.set c (a.ready (some pool))) ∧ ∀ e ∈ τ, Fits Sx m e.1 := by
  have set {s : State G} {b b' : OnlineRun G} (hb : s.runs[c]? = some b) (e : (b'.party, b'.own) = (b.party, b.own)) :
      (s.runs.set c b').map (fun b => (b.party, b.own)) = owns s := by
    rw [List.map_set, e, owns]
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hb
    exact List.ext_getElem (by simp) fun i _ _ => by simp only [List.getElem_set, List.getElem_map]; split_ifs with q; exacts [by subst q; rfl, rfl]
  induction p with
  | done b =>
    intro s τ ha safe go
    obtain ⟨rfl, e, rfl⟩ := goes_pure.1 go
    cases e
    refine ⟨?_, fun _ h => nomatch h⟩
    cases b with
    | none =>
      refine .inl ⟨0, (noted_zero ..).symm, ?_⟩
      rw [pushed_zero]
      show (s.runs.modify c _).map _ = _
      rw [List.modify_eq_set_getElem?, ha]
      exact set ha rfl
    | some pool =>
      refine .inr ⟨pool, rfl, rfl, ?_⟩
      show s.runs.modify c _ = _
      rw [List.modify_eq_set_getElem?, ha]; rfl
  | fail =>
    intro s τ ha safe go
    obtain ⟨rfl, e, rfl⟩ := goes_pure.1 go
    cases e
    exact ⟨.inl ⟨0, (noted_zero ..).symm, by rw [pushed_zero]⟩, fun _ h => nomatch h⟩
  | ask x k ih =>
    intro s τ ha safe go
    rw [settle_ask ha, goes_bind] at go
    obtain ⟨τ₁, τ₂, ⟨y, s₂⟩, l₂, rfl, g₁, g₂⟩ := go
    obtain ⟨rfl, fair, runs⟩ := g₁.serve
    obtain ⟨form, calls⟩ := ih y (runs ▸ ha) (safe.2 y fair) g₂
    exact ⟨form.imp (fun ⟨v, e, o⟩ => ⟨v, e, by rw [o, owns, owns, pushed_runs, pushed_runs, runs]⟩) fun ⟨pool, cl, e, o⟩ => ⟨pool, ⟨y, cl⟩, e, runs ▸ o⟩,
      fun e he => (List.mem_append.1 he).elim (g₁.asks (asks_via _) e) (calls e)⟩
  | send f k _ =>
    intro s τ ha safe go
    rw [settle_send ha, goes_map] at go
    obtain ⟨v, go, e⟩ := go
    cases e
    refine ⟨.inl ⟨v, rfl, ?_⟩, go.asks (asks_pull fun k q => (safe.1 k q).2)⟩
    exact set (s := pushed D a.transcript.task.committee a.own.1 v s) (b := pushRun D a.transcript.task.committee a.own.1 v a) (by rw [pushed_runs, List.getElem?_map, ha]; rfl) rfl
theorem shares_congr (h : owns s₁ = owns s) (no : ℕ) (i : Party G) : s₁.sharesOf no i = s.sharesOf no i := by
  have e (s : State G) : s.sharesOf no i = ((owns s).find? fun x => x.1 = i ∧ x.2.1 = no).elim 0 (·.2.2) := by
    rw [State.sharesOf, owns, List.find?_map]
    simp only [Function.comp_def]
    cases s.runs.find? _ <;> rfl
  rw [e, e, h]
theorem shares_pushed {ρ m : ℕ} {i : Party G} (h : ∃ b ∈ s.runs, b.party = i ∧ b.own.1 = m) :
    (pushed D ρ no v s).sharesOf m i = s.sharesOf m i + if m = no then zeroOn D ρ i • v else 0 := by
  obtain ⟨b, hb, e⟩ := h
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun b : OnlineRun G => b.party = i ∧ b.own.1 = m) |>.2 ⟨b, hb, decide_eq_true e⟩)
  have found := List.find?_some hx
  obtain ⟨rfl, rfl⟩ := of_decide_eq_true found
  have : (pushed D ρ no v s).runs.find? (fun b => b.party = x.party ∧ b.own.1 = x.own.1) = some (pushRun D ρ no v x) := by
    rw [pushed_runs, List.find?_map]
    refine (congrArg (fun p => (s.runs.find? p).map _) (funext fun b => ?_)).trans (congrArg (Option.map _) hx)
    simp only [Function.comp, pushRun_eq]
  simp only [State.sharesOf, this, hx, Option.elim, pushRun_eq]
theorem shares_append {i : Party G} (h : ∃ b ∈ s.runs, b.party = i ∧ b.own.1 = no) {L} (e : owns s₁ = owns s ++ L) : s₁.sharesOf no i = s.sharesOf no i := by
  have e' (s : State G) : s.sharesOf no i = ((owns s).find? fun x => x.1 = i ∧ x.2.1 = no).elim 0 (·.2.2) := by
    rw [State.sharesOf, owns, List.find?_map]
    simp only [Function.comp_def]
    cases s.runs.find? _ <;> rfl
  obtain ⟨b, hb, q⟩ := h
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun x : Party G × ℕ × OutputShares => x.1 = i ∧ x.2.1 = no) (xs := owns s) |>.2
    ⟨_, List.mem_map_of_mem hb, decide_eq_true q⟩)
  rw [e', e', e, List.find?_append, hx]; rfl
theorem find_set {α : Type} {q : α → Bool} {x y : α} (hx : q x = false) (hy : q y = false) : ∀ {m : List α} {c : ℕ}, m[c]? = some x → (m.set c y).find? q = m.find? q
  | _ :: _, 0, e => by cases e; simp only [List.set_cons_zero, List.find?_cons, hx, hy]
  | _ :: _, c + 1, e => by simp only [List.set_cons_succ, List.find?_cons, find_set hx hy (c := c) e]
variable (D) in
/-- The points of a party that signs move with the total of the session. -/
def Shoved (w : World G) (s : State G) (n : Notes G) (s₁ : State G) (n₁ : Notes G) : Prop := ∀ no i, (∃ b ∈ s.runs, b.party = i ∧ b.own.1 = no ∧ Signs w b) →
  ∀ I ∈ w.committed[no]?, ∀ y ∈ n.moved[no]?, ∀ y₁ ∈ n₁.moved[no]?, s₁.sharesOf no i = s.sharesOf no i + zeroOn D I.1.1.committee i • (y₁.total - y.total)
theorem shoved_signs (e : ∀ no i, (∃ b ∈ s.runs, b.party = i ∧ b.own.1 = no ∧ Signs w b) → s₁.sharesOf no i = s.sharesOf no i) (pre : n.moved <+: n₁.moved) :
    Shoved D w s n s₁ n₁ := fun no i h I _ y hy y₁ hy₁ => by
  obtain ⟨u, e'⟩ := pre
  rw [← e', Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy).1, Option.mem_def.1 hy] at hy₁
  cases hy₁
  rw [e no i h, sub_self, smul_zero, add_zero]
theorem shoved_still (e : ∀ no i, (∃ b ∈ s.runs, b.party = i ∧ b.own.1 = no) → s₁.sharesOf no i = s.sharesOf no i) (pre : n.moved <+: n₁.moved) :
    Shoved D w s n s₁ n₁ := shoved_signs (fun no i ⟨b, hb, e₁, e₂, _⟩ => e no i ⟨b, hb, e₁, e₂⟩) pre
/-- A run goes on from the state s₀, which holds the points of s and perhaps more runs. -/
theorem settle_shoved {m : ℕ} {s₀ : State G} {p : PostCommit G (Option ReadyBatch)} {L} (h : Mid g P j Sx ω w s₀ n l) (ha : s₀.runs[c]? = some a)
    (safe : Clear g Sx w a p lev) (go : Goes (box G g) (State.settle (Sim.hooksAt D) c p s₀ n) l τ ((r, s₁), n₁) l₁) (e : owns s₀ = owns s ++ L)
    (lone : ∀ pool, Closes pool p → ∀ b ∈ s.runs, b.party = a.party → b.own.1 = a.own.1 → ¬ Signs w b) :
    Shoved D w s n s₁ n₁ ∧ ∀ e ∈ τ, Fits Sx m e.1 := by
  obtain ⟨⟨v, rfl, o⟩ | ⟨pool, cl, rfl, o⟩, calls⟩ := settle_shape (m := m) p ha safe go
  swap
  · refine ⟨shoved_signs (fun no i ⟨b, hb, e₁, e₂, sg⟩ => ?_) List.prefix_rfl, calls⟩
    have ne : decide (a.party = i ∧ a.own.1 = no) = false := decide_eq_false fun q => lone pool cl b hb (e₁.trans q.1.symm) (e₂.trans q.2.symm) sg
    rw [← shares_append ⟨b, hb, e₁, e₂⟩ e, State.sharesOf, State.sharesOf, o,
      find_set (q := fun b : OnlineRun G => decide (b.party = i ∧ b.own.1 = no)) (y := a.ready (some pool)) ne ne ha]
  refine ⟨fun no i ⟨b', hb', e₁, e₂, _⟩ I hI y hy y₁ hy₁ => ?_, calls⟩
  have hb : ∃ b ∈ s.runs, b.party = i ∧ b.own.1 = no := ⟨b', hb', e₁, e₂⟩
  have hb₀ : ∃ b ∈ s₀.runs, b.party = i ∧ b.own.1 = no := by
    obtain ⟨b, hb, q⟩ := hb
    obtain ⟨b₀, h₀, e₀⟩ := List.mem_map.1 (show (b.party, b.own) ∈ owns s₀ from e ▸ List.mem_append_left _ (List.mem_map_of_mem hb))
    cases Prod.mk.inj e₀ with | intro e₁ e₂ => exact ⟨b₀, h₀, e₁.trans q.1, e₂ ▸ q.2⟩
  rw [shares_congr o, shares_pushed hb₀, shares_append hb e]
  rw [noted_get, Option.mem_def, Option.mem_def.1 hy] at hy₁
  cases hy₁
  by_cases q : no = a.own.1
  · subst q
    obtain ⟨J, hJ, et, -⟩ := (h.live a (List.mem_of_getElem? ha)).home
    cases hI.symm.trans hJ
    have ρ : a.transcript.task.committee = I.1.1.committee := by let _ := Bad.of P; rw [et, Task.after_home]
    simp [ρ]
  · simp [q, Ne.symm q]
theorem Macs.of (m : Macs P j tot w s) (h : ∀ b₁ ∈ s₁.runs, ∃ b ∈ s.runs, b.party = b₁.party ∧ b.own.1 = b₁.own.1 ∧ b.own.2 .macKeys = b₁.own.2 .macKeys) :
    Macs P j tot w s₁ := fun b₁ hb₁ out I hI pj => by
  obtain ⟨b, hb, e₁, e₂, e₃⟩ := h b₁ hb₁
  rw [← e₃, ← e₂, ← e₁]
  exact m b hb (e₁ ▸ out) I (e₂ ▸ hI) pj
theorem Macs.owns (m : Macs P j tot w s) (h : owns s₁ ⊆ owns s) : Macs P j tot w s₁ := m.of fun b₁ hb₁ => by
  obtain ⟨b, hb, e⟩ := List.mem_map.1 (h (List.mem_map_of_mem hb₁))
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  exact ⟨b, hb, e₁, by rw [e₂], by rw [e₂]⟩
/-- The steps keep the MAC keys. -/
theorem settle_macs {p : PostCommit G (Option ReadyBatch)} (fit : G.Fit) (h : Mid g P j Sx ω w s n l) (ha : s.runs[c]? = some a)
    (le : lev ≤ lows Sx l a.transcript.task a.own.1) (safe : Clear g Sx w a p lev)
    (go : Goes (box G g) (State.settle (Sim.hooksAt (insert j P)) c p s n) l τ ((r, s₁), n₁) l₁) (m : Macs P j tot w s) : Macs P j tot w s₁ := by
  have later := (settle_mid fit p h ha le safe go).2
  obtain ⟨⟨v, rfl, o⟩ | ⟨pool, -, -, o⟩, -⟩ := settle_shape (m := 0) p ha safe go
  · have live := h.live a (List.mem_of_getElem? ha)
    obtain ⟨I, hI, -⟩ := live.home
    obtain ⟨y, hy⟩ : ∃ y, n.moved[a.own.1]? = some y := ⟨_, List.getElem?_eq_getElem (h.fed.length ▸ live.lt)⟩
    obtain ⟨y₁, hy₁, -, -, -, hid⟩ := later.moved _ I hI y hy
    rw [noted_get, Option.mem_def, hy, Option.map_some, if_pos rfl] at hy₁
    cases hy₁
    have zero : v .macKeys = 0 := by simpa using hid.other .macKeys nofun nofun
    refine Macs.owns (s := pushed (insert j P) a.transcript.task.committee a.own.1 v s) (m.of fun b₁ hb₁ => ?_) (o ▸ List.Subset.refl _)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (pushed_runs _ ▸ hb₁)
    refine ⟨b, hb, ?_⟩
    rw [pushRun_eq]
    refine ⟨rfl, rfl, ?_⟩
    show _ = (b.own.2 + _) .macKeys
    split_ifs <;> simp [zero]
  · refine m.of fun b₁ hb₁ => ?_
    rcases List.mem_or_eq_of_mem_set (o ▸ hb₁) with q | rfl
    exacts [⟨b₁, q, rfl, rfl, rfl⟩, ⟨a, List.mem_of_getElem? ha, rfl, rfl, (ready_own (x := .macKeys) _ nofun).symm⟩]
end MoulinHelped.Adaptive.More
