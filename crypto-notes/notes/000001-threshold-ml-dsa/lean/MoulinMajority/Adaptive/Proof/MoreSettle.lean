import MoulinMajority.Adaptive.Proof.MoreSafe
/-! # A run after the commit point goes on until it sends or ends: the left side -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {ω ω' : ℕ → Coins G} {tot : ℕ → OutputShares}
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
  funext x; simp only [room, Task.after_tries]
theorem levels_flat {t : Task G} (h : t.receivers ≠ ∅) (l : List KeyState) (no : ℕ) : levels l t no = fun _ => 3 := by
  cases t <;> first | rfl | exact absurd rfl h
theorem Lively.lt (h : Lively g ω D w n l a) : a.own.1 < w.committed.length := by
  obtain ⟨I, hI, -⟩ := h.home
  exact (List.getElem?_eq_some_iff.1 hI).1
/-- A move that is hidden keeps what holds of a run. -/
theorem Lively.push {b : OnlineRun G} {ρ : ℕ} (h : Lively g ω D w n l b) (wide : v .wideMask = 0) (up : ∀ k, Rises G k l l₁) :
    Lively g ω D w (noted no v n) l₁ (pushRun D ρ no v b) := by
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
    exact ⟨lev, le.trans ((up (b.own.1 + 1)).levels (Nat.lt_succ_self _)), safe⟩
theorem Fed.note {I : SessionId G × (Party G → OutputShares)} (h : Fed ω w n) (hI : w.committed[no]? = some I)
    (hid : Hidden (mat g I.1.1) (levels l I.1.1 no) v) (wi : Within I.1.1 (Told w no) v) : Fed ω w (noted no v n) := by
  refine ⟨h.coins, h.redo, h.zero, by simpa [noted] using h.length, fun m J hJ y hy => ?_⟩
  rw [noted_get, Option.mem_def, Option.map_eq_some_iff] at hy
  obtain ⟨y₀, hy₀, rfl⟩ := hy
  obtain ⟨h1, h2, h3, h4⟩ := h.moved m J hJ y₀ hy₀
  split_ifs with e
  · subst e
    cases hI.symm.trans hJ
    refine ⟨h1, h2, fun k => ?_, h4.add wi⟩
    rw [levels_flat k] at hid
    simp [h3 k, hid.eq_zero]
  · exact ⟨h1, h2, h3, h4⟩
theorem later_note {I : SessionId G × (Party G → OutputShares)} (hI : w.committed[no]? = some I)
    (hid : Hidden (mat g I.1.1) (levels l I.1.1 no) v) (up : ∀ k, Rises G k l l₁) : Later g w n l (noted no v n) l₁ := by
  refine ⟨up _, fun m J hJ y hy => ⟨_, by rw [noted_get, Option.mem_def, hy]; rfl, ?_⟩⟩
  split_ifs with e
  · subst e
    cases hI.symm.trans hJ
    exact ⟨rfl, rfl, by simpa using hid⟩
  · exact ⟨rfl, rfl, by simpa using Hidden.zero⟩
theorem forall_set {α : Type} {p : α → Prop} {l : List α} {x : α} (h : ∀ b ∈ l, p b) (hx : p x) (c : ℕ) : ∀ b ∈ l.set c x, p b :=
  fun b hb => (List.mem_or_eq_of_mem_set hb).elim (h b) (· ▸ hx)

/-- What the calls before a step give, in terms of the session of the run. -/
theorem Mid.pull (fit : G.Fit) (h : Mid g P j ω w s n l) (ha : a ∈ s.runs) {x : Step} (go : Goes (box G g) (pull a n.moved x) l τ v l₁)
    (names : ∀ τ, Names (a.transcript.past.getD 1 {}).request.1 x τ → Told w a.own.1 τ) :
    Mid g P j ω w (pushed (insert j P) a.transcript.task.committee a.own.1 v s) (noted a.own.1 v n) l₁ ∧ Later g w n l (noted a.own.1 v n) l₁ ∧
      ∀ lev ≤ levels l a.transcript.task a.own.1, raise lev (a.transcript.past.getD 1 {}).request.1 x ≤ levels l₁ a.transcript.task a.own.1 := by
  have live := h.live a ha
  obtain ⟨sg, up, hid, rise, wi⟩ := go.pull (Rv := Told w a.own.1) h.signer (h.fed.length ▸ live.lt)
  obtain ⟨I, hI, e, -⟩ := live.home
  have ok : I.1.1.afterCommit.Ok := letI := Bad.of (∅ : Finset (Party G)); (h.tasks I (List.mem_of_getElem? hI)).after fit
  have wi' : Within I.1.1 (Told w a.own.1) v := by
    have := wi (e ▸ ok) names
    intro x; rw [← room_after, ← e]; exact this x
  have hid' := hid
  rw [e, mat_after, levels_after] at hid'
  refine ⟨⟨h.tasks, h.fed.note hI hid' wi', sg, fun b hb => ?_⟩, later_note hI hid' up, rise⟩
  obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
  exact (h.live b₀ hb₀).push (hid.other _ (by simp) (by simp)) up

theorem settle_mid (fit : G.Fit) (p : PostCommit G (Option ReadyBatch)) : ∀ {s : State G} {τ : Calls}, Mid g P j ω w s n l → s.runs[c]? = some a →
    lev ≤ levels l a.transcript.task a.own.1 → Safe g a.transcript.task (Told w a.own.1) p a.transcript.past lev →
    Goes (box G g) (State.settle (Sim.hooksAt (insert j P)) c p s n) l τ ((r, s₁), n₁) l₁ → Mid g P j ω w s₁ n₁ l₁ ∧ Later g w n l n₁ l₁ := by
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
    exact ⟨live.home, live.wait, fun pool e => safe pool (by cases b <;> cases e; rfl)⟩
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
    change Lively _ _ _ _ _ _ (pushRun _ _ _ _ _) at live
    rw [pushRun_eq] at live ⊢
    exact ⟨live.home, fun k' hk => by cases hk; exact ⟨_, rise lev le, safe.2.2⟩, live.ready⟩
end MoulinMajority.Adaptive.More
