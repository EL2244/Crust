import MoulinHelped.Witness.PackedCoordinator.LoadAlg
import MoulinHelped.Witness.PackedCoordinator.LoadHub
import MoulinHelped.Witness.PackedCoordinator.LoadWalk
import MoulinHelped.Witness.Runs.WaveRounds
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.Beside
open Classical Finset Function MoulinHelped MoulinHelped.Witness MoulinHelped.Witness.More Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk Under)
open MoulinHelped.Packed.CoordinatorWitness.Run (formed_lateView walk_afterH)
variable {G : Setup} {g : Oracles} {B : Cheaters G} {α β : Type}

theorem walk_of {p : X β} {a} (h : a ∈ (fixed g p).support) : Walk g p a := by
  induction p with
  | ret b => cases (PMF.mem_support_pure_iff _ _).1 h; exact .ret _
  | draw q f ih => obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; exact .draw b hb (ih b h)
  | ask z f ih => exact .ask (ih _ h)
theorem goes_oracles {p : X β} {a} (h : Walk g p a) (m : CoordRuns G) (s : B.σ × GameState G) : Goes g B (oracles p) m s a m s := by
  refine Under.map (·, m) ?_
  induction h with
  | ret a => exact Under.pure a
  | draw b hb _ ih => exact .draw b hb ih
  | ask _ ih => exact Under.bind (under_move B g (.online (.ora _)) s.1 s.2 s.2 _ (walk_ora g _ s.2)) ih
theorem pure_inj {a b : β} (h : (PMF.pure a : PMF β) = PMF.pure b) : a = b :=
  (PMF.mem_support_pure_iff _ _).1 (h ▸ (PMF.mem_support_pure_iff _ _).2 rfl)
theorem served_map (φ : α → β) (p : PostCommit G α) : servedW g (φ <$> p) = ((servedW g p).1, φ <$> (servedW g p).2) := by
  induction p with
  | ask x k ih => exact congrArg (fun y : List Ask × PostCommit G β => (x :: y.1, y.2)) (ih _)
  | _ => rfl
theorem served_log (p : PostCommit G β) (h : ∀ x k, (servedLog g p).2 ≠ .ask x k) : servedW g p = servedLog g p := by
  induction p with
  | ask x k ih => cases x <;> first | exact (h _ _ rfl).elim | exact congrArg (fun y : List Ask × PostCommit G β => (_ :: y.1, y.2)) (ih _ h)
  | _ => rfl
theorem map_fly {φ : α → β} {p : PostCommit G α} {f k} (h : φ <$> p = .send f k) : ∃ k', p = .send f k' ∧ ∀ r l, k r l = φ <$> k' r l := by
  cases p <;> cases h
  exact ⟨_, rfl, fun _ _ => rfl⟩
theorem map_done {φ : α → β} {p : PostCommit G α} {b} (h : φ <$> p = .done b) : ∃ a, p = .done a ∧ φ a = b := by
  cases p <;> cases h
  exact ⟨_, rfl, rfl⟩
def Can (g : Oracles) (B : Cheaters G) (p : Coordinator G β) (m : CoordRuns G) (s : B.σ × GameState G) (Φ : β → B.σ × GameState G → Prop) : Prop :=
  ∃ a m' s', Goes g B p m s a m' s' ∧ Φ a s'
theorem Can.bind {p : Coordinator G α} {f : α → Coordinator G β} {m s Φ} (h : ∃ a m' s', Goes g B p m s a m' s' ∧ Can g B (f a) m' s' Φ) : Can g B (p >>= f) m s Φ :=
  let ⟨_, _, _, u, b, m', s', v, w⟩ := h; ⟨b, m', s', u.bind v, w⟩
variable (t : Task G) (i : Party G) {S : Finset (Party G)} {v : View G} {x : Party G → Coordinator G (Response G)} {new opens : Bool} {c : Party G → ℕ}
  {due : Option Vals} {m m₁ : CoordRuns G} {σ σ₁ : B.σ × GameState G} {Φ : Finding G ⊕ Option β × (Party G → ℕ) → B.σ × GameState G → Prop}
theorem late_served (p : PostCommit G β) (h : Can g B (coordAfterCommit t i S (servedW g p).2 v x new opens c due) m σ Φ) :
    Can g B (coordAfterCommit t i S p v x new opens c due) m σ Φ := by
  induction p with
  | ask z k ih =>
    rw [coordAfterCommit]
    exact Can.bind ⟨_, _, _, goes_oracles (walk_of (by rw [fixed_serve]; exact (PMF.mem_support_pure_iff _ _).2 rfl)) _ _, ih (z.at g) h⟩
  | _ => exact h
variable {φ : β → Option ReadyBatch} {p : PostCommit G β} {q : Party G → PostCommit G (Option ReadyBatch)} {own : Party G → OutputShares} {a : CorruptReply G} {w : Party G → Response G}
  {at' : Party G → ℕ × ℕ} {f : Party G → Outgoing G OutputShares} {k : Party G → Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)}
theorem late_step (hC : G.corrupt = ∅) (hp : φ <$> (servedW g p).2 = q i) (hq : ∀ j, q j = .send (f j) (k j))
    (hw : ∀ j, w j = .sent ((f j).body (own j))) (sp : (f i).spread = true ↔ lateSpread univ q) (he : (f i).echo ≠ ∅)
    (hg : Goes g B (gather t v opens x) m σ (a, w, at') m₁ σ₁) {pts : Party G → Vals}
    (hpts : ∀ j, pts j = if (f i).spread then ((f j).body (own j)).toCoordinator else ((f j).body (own j)).entry j)
    (hdue : ∀ d ∈ due, ∀ j, pts j = codeword t.f d (G.point j)) {F : ℕ → Vals}
    (hf : (if (f i).lists then fit G.point t.parties t.f pts else some 0) = some F)
    (next : ∀ (p' : PostCommit G β) (v' : View G), v'.broadcast = (lateView t univ own q).broadcast → (∀ j, v'.priv j = (lateView t univ own q).priv j) →
      φ <$> (servedW g p').2 = (servedW g (k i (lateView t univ own q).broadcast (lateGot t univ own q i))).2 →
      Can g B (coordAfterCommit t i S p' v' (fun j => move (.online (.next ((if new then fun j => (at' j).2 else c) j) v'.broadcast (v'.priv j)))) false false
        (if new then fun j => (at' j).2 else c) (if (f i).spread then F 0 else none)) m₁ σ₁ Φ) :
    Can g B (coordAfterCommit t i S p v x new opens c due) m σ Φ := by
  refine late_served t i p ?_
  obtain ⟨k', e, hk⟩ := map_fly (hp.trans (hq i))
  have hv := formed_lateView hC t univ own q w (fun j _ => ⟨_, _, hq j, hw j⟩) (fun j h => (h (mem_univ j)).elim) a
    (sp := (f i).spread) (by rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact sp)
  have hp' (j) : (if (f i).spread ∨ (f i).echo = ∅ then (w j).body.toCoordinator else (w j).body.entry j) = pts j := by
    simp only [hpts, hw, he, or_false, Response.body]
  obtain ⟨y, m₂, σ₂, go, fin⟩ := next (k' (lateView t univ own q).broadcast (lateGot t univ own q i)) _ hv.1 hv.2 (by rw [hk, served_map])
  refine ⟨y, m₂, σ₂, e ▸ Packed.CoordinatorWitness.Run.late_fly t i hg (fun j _ => ⟨_, hw j⟩) (fun j _ d hd => (hp' j).trans (hdue d hd j)) (f := F)
    (by rw [funext hp', ← hf]; simp only [he, or_false]) he ?_, fin⟩
  rw [← got_eq t univ own sp i, ← hv.1, ← hv.2 i] at go
  exact go
theorem late_end (hp : φ <$> (servedW g p).2 = q i) (hq : ∀ j, q j = .send (f j) (k j)) (hw : ∀ j, w j = .sent ((f j).body (own j)))
    (he : (f i).echo = ∅) (hg : Goes g B (gather t v opens x) m σ (a, w, at') m₁ σ₁) {F : ℕ → Vals}
    (hf : fit G.point t.parties t.f (fun j => ((f j).body (own j)).toCoordinator) = some F) (fin : Φ (.inr (none, c)) σ₁) :
    Can g B (coordAfterCommit t i S p v x false opens c none) m σ Φ := by
  refine late_served t i p ?_
  obtain ⟨k', e, -⟩ := map_fly (hp.trans (hq i))
  refine ⟨_, m₁, σ₁, ?_, fin⟩
  rw [e, coordAfterCommit]
  refine hg.bind ?_
  dsimp only
  refine Goes.neg (taken_sent t (fun j _ => ⟨_, hw j⟩) _ (fun _ => rfl) S) ?_
  simp only [he, or_true, if_true, hw, Response.body, hf]
  rw [if_neg (by simp)]
  exact Goes.pure _ _ _

variable (g) (S) (own) (no : Party G → ℕ) (D₀ : Transcript G) (q₀ : Party G → PostCommit G (Option ReadyBatch))
theorem loggedW_met (a : OnlineRun G) : ∀ (l : List Ask) (s : State G), (loggedW g s a l).attemptsSpent = s.attemptsSpent
  | [], _ => rfl
  | x :: l, s => (loggedW_met a l _).trans (by cases x <;> rfl)
theorem lq_succ {n j f k} (hf : lqW g t S own q₀ n j = .send f k) : lateAtW g t S own q₀ (n + 1) j =
    servedW g (k (lateView t S own (lqW g t S own q₀ n)).broadcast (lateGot t S own (lqW g t S own q₀ n) j)) := by
  rw [lateAtW]; unfold lqW at hf; rw [hf]; rfl
def Says (n : ℕ) (j : Party G) (y : Response G) : Prop := (∀ f k, lqW g t S own q₀ n j = .send f k → y = .sent (f.body (own j))) ∧
  ∀ b, lqW g t S own q₀ n j = .done b → ∀ i, y ≠ .complaint i
theorem half_says (hC : G.corrupt = ∅) (d : Party G → ℕ) (hdi : Set.InjOn d S) {N n : ℕ} (hn : n < N) (hcalm : LCalmW g t S own q₀ N)
    {D' : Finset (Party G)} {s : State G} (hs : LHalfW g t S own no D₀ q₀ d n D' s) {j : Party G} (hj : j ∈ S) (hjD : j ∉ D') :
    ∃ said s', fixed g (State.answer realHooks (.next (d j) (lateView t S own (lqW g t S own q₀ n)).broadcast
      ((lateView t S own (lqW g t S own q₀ n)).priv j)) s) = PMF.pure (said, s') ∧ LHalfW g t S own no D₀ q₀ d n (insert j D') s' ∧
      s.reports ⊆ s'.reports ∧ s'.attemptsSpent = s.attemptsSpent ∧ Says g t S own q₀ (n + 1) j said := by
  obtain ⟨said, s', e, h, -, -, -, rp⟩ := late_halfW g t S own no D₀ q₀ hC d hdi hn hcalm hs hj hjD
  refine ⟨said, s', e, h, rp, ?_⟩
  have hc := hs.runs j hj; rw [if_neg hjD] at hc
  obtain ⟨f, k, hf, -, -⟩ := hcalm.fly n hn j hj
  rw [late_oneW g s (d j) _ hc _ _ (late_takeW g t S own no D₀ q₀ hC hn hcalm d hs hj hf), ← lq_succ g t S own q₀ hf] at e
  have lt := (List.getElem?_eq_some_iff.1 hc).1
  unfold Says lqW
  cases hq : (lateAtW g t S own q₀ (n + 1) j).2 with
  | send f' k' =>
    rw [hq, late_fly g _ (d j) _ ((congrArg (·[d j]?) (loggedW_runs ..).1).trans (List.getElem?_set_self lt)) f' k'] at e
    cases pure_inj e
    refine ⟨loggedW_met .., fun _ _ e => ?_, nofun⟩
    cases e
    exact congrArg (fun o : ℕ × OutputShares => Response.sent (f'.body o.2)) (lrunW_own g t S own no D₀ q₀ hf)
  | done b => rw [hq, late_done] at e; cases pure_inj e; refine ⟨loggedW_met .., nofun, fun _ _ i => ?_⟩
              generalize (loggedW g _ _ _).runs[d j]? = x
              rcases x with _ | x; · nofun
              simp only [Option.elim, OnlineRun.deposit]; split_ifs <;> nofun
  | fail => rw [hq] at e; cases pure_inj e; exact ⟨loggedW_met .., nofun, nofun⟩
  | ask x k => exact absurd hq (hcalm.noask (n + 1) hn j hj x k)
variable {g}
theorem gather_next (hC : G.corrupt = ∅) (hS : hon t = S) {d : Party G → ℕ} (hdi : Set.InjOn d S) {N n : ℕ} (hn : n < N)
    (hcalm : LCalmW g t S own q₀ N) {s : State G} (hs : LHalfW g t S own no D₀ q₀ d n ∅ s) (xs : List (Move G))
    (A : ℕ → CorruptReply G) (e : ℕ) (hA : (A (e + 1)).mute = ∅) {v : View G} (hr : v.broadcast = (lateView t S own (lqW g t S own q₀ n)).broadcast)
    (hv : ∀ j, v.priv j = (lateView t S own (lqW g t S own q₀ n)).priv j) {c : Party G → ℕ} (hc : ∀ j ∈ S, c j = d j) (w₀ : World G) (m : CoordRuns G) :
    ∃ w at' m' s', Goes g (listed xs A) (gather t v false fun j => move (.online (.next (c j) v.broadcast (v.priv j)))) m
      ((e + 1 : ℕ), (w₀, s)) (A (e + 1), w, at') m' ((e + 2 : ℕ), (w₀, s')) ∧ LHalfW g t S own no D₀ q₀ d (n + 1) ∅ s' ∧
      (∀ j ∈ S, Says g t S own q₀ (n + 1) j (w j)) ∧ s.reports ⊆ s'.reports ∧ s'.attemptsSpent = s.attemptsSpent := by
  obtain ⟨w, a, m', ⟨w₁, s₁⟩, hg, -, hQ, -, rfl, hz2, hz3⟩ := Goes.gather2 (g := g) xs A e hA t v false
    (fun j => move (.online (.next (c j) v.broadcast (v.priv j))))
    (fun k z => z.1 = w₀ ∧ LHalfW g t S own no D₀ q₀ d n (More.below t k) z.2 ∧ s.reports ⊆ z.2.reports ∧ z.2.attemptsSpent = s.attemptsSpent)
    (fun j y _ => Says g t S own q₀ (n + 1) j y)
    (fun j hj z ⟨h1, h2, h3, h4⟩ => by
      have hjS : j ∈ S := hS ▸ hj
      obtain ⟨said, s', hfix, hs', rp, mt, sy⟩ := half_says g t S own no D₀ q₀ hC d hdi hn hcalm h2 hjS (not_below t j)
      refine ⟨said, (z.1, s'), fun m σ => Goes.move _ m σ ?_, sy, h1, by rwa [below_in t hj], fun _ u => rp (h3 u), mt.trans h4⟩
      rw [hc j hjS, hr, hv j]
      exact walk_afterH g _ z.1 z.2 s' said hfix)
    (fun j hj z ⟨h1, h2, h3⟩ => ⟨h1, by rwa [below_out t hj], h3⟩) m (w₀, s) ⟨rfl, by rwa [below_zero], fun _ => id, rfl⟩
  rw [below_all, hS] at hz2
  exact ⟨w, a, m', s₁, hg, LHalfW.next g t S own no D₀ q₀ hz2, fun j hj => hQ j (hS ▸ hj), hz3⟩
end MoulinHelped.Witness.Beside
