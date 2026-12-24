import MoulinHelped.Live.Proof.PlainMid
import MoulinHelped.Proof.Correct.Fast
import MoulinHelped.Proof.Correct.Top
/-! # The invariant of correctness holds in the middle game -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles}

abbrev Mid (G : Setup) (g : Oracles) := laterOn G g midHooks
def Reached (z : St (Mid G g)) : Prop := Free (midMode (G := G) g) {} (.empty, GameState.init.2, false) z
structure CarriedM (g : Oracles) (Q : State G → List (Crowd G) → Prop) : Prop where
  start : Q GameState.init.2 []
  answer : ∀ w s ds x, Well w g s ds → Q s (w.crowds ds) → ∀ r ∈ (fixed g (State.answer midHooks x s)).support,
    Well w g r.2 ds → Q r.2 (w.crowds ds)
  enter : ∀ s cs e C, Q s cs → cs[e.runNo]? = some C → C.at e.transcript = 0 → ∀ r ∈ (fixed g (State.enter midHooks e s)).support,
    r.2.Tidy g cs → Q r.2 cs
  append : ∀ s cs C, (∀ a ∈ s.runs, a.own.1 < cs.length) → Q s cs → Q s (cs ++ [C])
theorem logged_carriedM : CarriedM (G := G) g (Correct.Logged g) := ⟨nofun,
  fun _ _ _ x W L r hr W' => Correct.logged_answer W.tidy W.shorts L _ x r hr W'.tidy,
  fun _ _ e _ L _ _ => Correct.logged_enter L _ e, fun _ _ _ lt L b hb C hC => L b hb C (by rwa [List.getElem?_append_left (lt b hb)] at hC)⟩
theorem briefed_carriedM (hG : G.Ok) : CarriedM (G := G) g (Correct.Briefed g) := ⟨⟨fun _ _ h => (nomatch h), fun _ h => (nomatch h)⟩,
  fun _ _ _ x W B r hr _ => B.answer hG W.tidy W.shorts _ x r hr, fun _ _ e _ B hC h0 r hr _ => B.enter _ e hC h0 r hr,
  fun _ _ _ lt B => ⟨fun c a h C hC => B.runs c a h C (by rwa [List.getElem?_append_left (lt a (List.mem_of_getElem? h))] at hC), B.pads⟩⟩
theorem both_carriedM (hG : G.Ok) : CarriedM (G := G) g fun s cs => Correct.Logged g s cs ∧ Correct.Briefed g s cs :=
  let L := logged_carriedM (G := G) (g := g); let B := briefed_carriedM (g := g) hG
  ⟨⟨L.start, B.start⟩, fun w s ds x W h r hr W' => ⟨L.answer w s ds x W h.1 r hr W', B.answer w s ds x W h.2 r hr W'⟩,
    fun s cs e C h hC h0 r hr T => ⟨L.enter s cs e C h.1 hC h0 r hr T, B.enter s cs e C h.2 hC h0 r hr T⟩,
    fun s cs C lt h => ⟨L.append s cs C lt h.1, B.append s cs C lt h.2⟩⟩
/-- The four rounds ran among honest parties on the true sums. -/
structure Ran (b : Correct.FastPhase G) (z : GameState G) (A : Mat) (a : PrepRun G) (o : Party G → OutputShares) : Prop extends b.phase.Ready z A a where
  honest : Disjoint b.d.task.parties G.corrupt
  sent : ∀ j ∈ b.d.task.signers, b.Sent z.2 o j
  deposited : ∀ j ∈ b.d.task.parties \ b.d.task.signers, ∃ c ∈ z.2.runs, c.party = j ∧ c.own = (b.no, o j) ∧ ∃ p, c.result = some (some p)
  sums : b.r₁.sum = ∑ j ∈ b.d.task.signers, b.m₁ j + b.h₁ ∧ b.r₂.sum = ∑ j ∈ b.d.task.signers, b.m₂ j + b.h₂ ∧
    b.r₃.sum = ∑ j ∈ b.d.task.signers, b.m₃ j + b.h₃
/-- The phase ran to its end, in six rounds or in four. -/
def RanOut (v : Correct.Phase G) (z : GameState G) (A : Mat) (pick : ℕ → Option Pick) (a : PrepRun G) (o : Party G → OutputShares) : Prop :=
  v.Completed z A pick a o ∨ ∃ b : Correct.FastPhase G, b.phase = v ∧ Ran b z A a o
theorem RanOut.ready {v : Correct.Phase G} {z A pick a o} (h : RanOut v z A pick a o) : v.Ready z A a := by
  obtain h | ⟨b, rfl, h⟩ := h; exacts [h.toReady, h.toReady]
def InvM (g : Oracles) (Q : State G → List (Crowd G) → Prop) (z : St (Mid G g)) : Prop :=
  z.2.2 = false → ∃ ds, Well z.1 g z.2.1 ds ∧ Q z.2.1 (z.1.crowds ds)

theorem mid_first_value (w : World G) (a κ) (z : State G × Bool) (sd : w.Sound Task.plan a.transcript) :
    ∀ r ∈ ((midMode g).firstCommit w a κ z).support, r.2 = z ∧ ∃ aim π, ∃ u : Party G → Vals,
      r.1 = w.added a κ aim π + fun j => Pi.single .wideMask (u j) := by
  intro r hr
  obtain ⟨⟨v, z₁⟩, h1, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨⟨u, z₂⟩, h2, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨_, -, e⟩ := (PMF.mem_support_map_iff ..).1 h2
  obtain rfl : r = (_, z₂) := (PMF.mem_support_pure_iff ..).1 hr
  obtain rfl : z₁ = z₂ := congrArg Prod.snd e
  change (v, z₁) ∈ ((if true ∧ ¬ _ then _ else if _ then _ else _ : Laws (laterOn G g midHooks) _) z).support at h1
  rw [if_neg fun c => c.2 sd] at h1
  split_ifs at h1
  · obtain ⟨v', hv', e'⟩ := (PMF.mem_support_map_iff ..).1 h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    obtain ⟨aim, -, hv'⟩ := (PMF.mem_support_bind_iff ..).1 hv'
    obtain ⟨π, -, hv'⟩ := (PMF.mem_support_bind_iff ..).1 hv'
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hv'
    exact ⟨rfl, aim, π, _, rfl⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 h1)
    refine ⟨rfl, w.secrets a κ, 0, fun j => if (match a.transcript.task with | .keygen _ => true | _ => false) = true ∧ a.transcript.task.IsLeader j then wideVals u else 0, ?_⟩
    have e0 := Correct.added_zero w a κ
    funext j x
    have := congrFun (congrFun e0 j) x
    simp only [Pi.add_apply, Pi.zero_apply, Pi.single_zero, zero_add, add_zero] at this ⊢
    rw [this, zero_add]
    congr

theorem mid_lost_stays (x : Move G) (z : World G × State G × Bool) (d : z.2.2 = true) :
    ∀ r ∈ (step Task.plan (midMode g) x z).support, r.2.2.2 = true := by
  intro r hr
  obtain ⟨w, z⟩ := z
  replace hr := (PMF.mem_support_bind_iff ..).1 ((parts G).1 _ (midMode g) x w z link_mid_plain ▸ hr)
  obtain ⟨y, -, hr⟩ := hr
  have enter_keeps {e : Entry G} {z' : State G × Bool} (dz : z'.2 = true) : ∀ r ∈ ((Mid G g).enter e z').support, r.2.2 = true := by
    intro r hr; obtain ⟨r', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact dz
  cases y with
  | said r w' => exact (PMF.mem_support_pure_iff ..).1 hr ▸ d
  | late y f =>
    obtain ⟨r, h1, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨y', hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
    exact d
  | pass w' a κ f =>
    simp only [MoveOutcome.rest] at hr
    cases hI : a.transcript.sid with
    | none => rw [hI] at hr; exact (PMF.mem_support_pure_iff ..).1 hr ▸ d
    | some I =>
      rw [hI] at hr
      obtain ⟨z₁, h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain ⟨r, h3, rfl⟩ := (PMF.mem_support_map_iff ..).1 h2
      refine enter_keeps ?_ r h3
      split_ifs at h1
      · exact (PMF.mem_support_pure_iff ..).1 h1 ▸ d
      · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
        have := mid_first_state w' a κ z y hy
        split_ifs at this
        · exact this ▸ d
        · exact congrArg Prod.snd this

theorem invM_steady (hG : G.Ok) {Q} (hQ : CarriedM g Q) : Steady (midMode (G := G) g) (InvM g Q) := by
  rintro x ⟨w, s, l⟩ h r hr kept
  obtain rfl : l = false := by
    cases l
    · rfl
    · exact absurd (mid_lost_stays x (w, s, true) rfl r hr) (by simp [kept])
  obtain ⟨ds, W, L⟩ := h rfl
  obtain ⟨k1, k2, k3, k4⟩ := (kept_holds G g hG).2 w s ds W
  replace hr := ((parts G).1 (Mid G g) _ x w (s, false) link_mid_plain) ▸ hr
  rw [PMF.mem_support_bind_iff] at hr
  obtain ⟨y, hy, hr⟩ := hr
  have F := (fronts_holds G w s.takes x hG W.sane).2 y hy
  cases y with
  | said b w' =>
    cases (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨ds, k1 w' F.1 F.2.1, by rw [Up.crowds_congr F.2.1.passed]; exact L⟩
  | late y f =>
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    have W' := k4 y _ _ (fits_padded g) v hv
    exact ⟨ds, W', hQ.answer _ _ _ y W L v hv W'⟩
  | pass w' a κ f =>
    obtain ⟨I, P⟩ := F
    have R := k2 w' a κ I P
    have pw := P.grows.passed
    simp only [MoveOutcome.rest, P.run.2.2, Option.elim, pw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
    obtain ⟨z, hz, u, hu, rfl⟩ := hr
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    split_ifs at hz R with lk
    · cases (PMF.mem_support_pure_iff ..).1 hz
      have W' := ((kept_holds G g hG).2 w' s ds R.well).2.2.1 a κ I _ _ R v hv
      obtain ⟨C, hC, h0⟩ := Correct.entry_at hG R
      exact ⟨ds, W', hQ.enter _ _ _ C (by rw [Up.crowds_congr pw]; exact L) hC h0 v hv W'.tidy⟩
    · obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
      by_cases sound : w'.Sound Task.plan a.transcript
      · obtain ⟨e2, aim, π, u', e1⟩ := mid_first_value w' a κ _ sound q hq
        obtain ⟨v₀, z₀⟩ := q
        dsimp only at e1 e2
        subst e1 e2
        have R' := R sound aim π u'
        have W' := ((kept_holds G g hG).2 _ s _ R'.well).2.2.1 a κ I _ _ R' v hv
        have len : ds.length = w'.committed.length := by rw [pw]; exact W.owes.length_eq
        obtain ⟨C, hC, h0⟩ := Correct.entry_at hG R'
        refine ⟨_, W', hQ.enter _ _ _ C ?_ hC h0 v hv W'.tidy⟩
        rw [Up.crowds_with len, Up.crowds_congr pw]
        exact hQ.append _ _ _ (fun b hb => by rw [Up.crowds_length]; exact W.lt hb) L
      · have := mid_first_state (g := g) w' a κ _ q hq
        rw [if_neg sound] at this
        obtain ⟨v₀, z₀⟩ := q
        dsimp only at this
        subst this
        simp at kept
theorem invM (hG : G.Ok) {Q} (hQ : CarriedM g Q) {z : St (Mid G g)} (h : Reached z) : InvM g Q z :=
  (invM_steady hG hQ).free h fun _ => ⟨[], (kept_holds G g hG).1, hQ.start⟩

end MoulinHelped.Live
