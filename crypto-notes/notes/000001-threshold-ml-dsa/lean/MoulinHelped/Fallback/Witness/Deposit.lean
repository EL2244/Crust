import MoulinHelped.Fallback.Witness.Batch
import MoulinHelped.Fallback.Witness.SixSteps
/-! The rounds that open the masked key, with the helpers' deposits as the coordinator keeps them. -/
open Moulin.Engine Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.Beside
open Classical Finset Function MoulinHelped MoulinHelped.Witness MoulinHelped.Witness.More MoulinHelped.Fast.Witness Shared.Games Moulin.Proof _root_.Common Fallback
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Packed.CoordinatorWitness.Run (walk_afterH)
variable {G : Setup} {g : Oracles}

section
variable {B : Cheaters G} {β : Type} (t : Task G) (i : Party G) {S H : Finset (Party G)} {v : View G} {x : Party G → Coordinator G (Response G)}
  {new opens : Bool} {c : Party G → ℕ} {due : Option Vals} {m m₁ : CoordRuns G} {σ σ₁ : B.σ × GameState G}
  {Φ : Seen G β → B.σ × GameState G → Prop} {φ : β → Option ReadyBatch} {p : PostCommit G β} {q : Party G → PostCommit G (Option ReadyBatch)}
  {own : Party G → OutputShares} {a : CorruptReply G} {w : Party G → Response G} {at' : Party G → ℕ × ℕ} {f : Party G → Outgoing G OutputShares}
  {k : Party G → Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)}
theorem seen_stepC (ha : a.streams = 0 ∧ a.spoil = fun _ => ∅) (hp : φ <$> (servedW g p).2 = q i) (hq : ∀ j, q j = .send (f j) (k j))
    (hw : ∀ j, w j = .sent ((f j).body (own j))) (sp : (f i).spread = true ↔ lateSpread H q) (he : (f i).echo ≠ ∅)
    (hg : Goes g B (gather t v opens x) m σ (a, w, at') m₁ σ₁) {pts : Party G → Vals}
    (hpts : ∀ j, pts j = if (f i).spread then ((f j).body (own j)).toCoordinator else ((f j).body (own j)).entry j)
    (hdue : ∀ d ∈ due, ∀ j, pts j = codeword t.f d (G.point j)) {F : ℕ → Vals}
    (hf : (if (f i).lists then fit G.point t.parties t.f pts else some 0) = some F)
    (next : ∀ (p' : PostCommit G β) (v' : View G) (r : RoundSeen G), v' = lateView t H own q →
      φ <$> (servedW g p').2 = (servedW g (k i (lateView t H own q).broadcast (lateGot t H own q i))).2 →
      Can g B (seenAfterCommit t i S p' v' (fun j => move (.online (.next ((if new then fun j => (at' j).2 else c) j) v'.broadcast (v'.priv j)))) false false
        (if new then fun j => (at' j).2 else c) (if (f i).spread then F 0 else none)) m₁ σ₁ fun y σ => Φ (push r y) σ) :
    Can g B (seenAfterCommit t i S p v x new opens c due) m σ Φ := by
  refine seen_served t i p ?_
  obtain ⟨k', e, hk⟩ := map_fly (hp.trans (hq i))
  have hv : formReply t (f i).spread a (fun j => (w j).body) {} = lateView t H own q := by
    rw [show (f i).spread = decide (lateSpread H q) by rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact sp]
    simp only [lateView, honest, formReply, ha.1, ha.2, hq, hw, Response.body]
  have hp' (j) : (if (f i).spread ∨ (f i).echo = ∅ then (w j).body.toCoordinator else (w j).body.entry j) = pts j := by
    simp only [hpts, hw, he, or_false, Response.body]
  obtain ⟨y, m₂, σ₂, go, fin⟩ := next (k' (lateView t H own q).broadcast (lateGot t H own q i)) _ _ hv (by rw [hk, served_map])
  refine ⟨_, m₂, σ₂, e ▸ seen_fly t i hg (fun j _ => ⟨_, hw j⟩) (fun j _ d hd => (hp' j).trans (hdue d hd j)) (f := F)
    (by rw [funext hp', ← hf]; simp only [he, or_false]) he ?_, fin⟩
  rw [← got_eq t H own sp i, ← hv] at go
  exact go
theorem seen_done (b : β) (hg : Goes g B (gather t v false x) m σ (a, w, at') m₁ σ₁)
    (hw : ∀ j ∈ t.parties, ∀ i', w j ≠ .complaint i') (hh : ∀ j ∈ t.parties \ t.signers, ∃ b, w j = .sent b) :
    Goes g B (seenAfterCommit t i S (.done b) v x new opens c due) m σ (.inr (b, c, [⟨fun j => (w j).body, v, none⟩])) m₁ σ₁ := by
  rw [seenAfterCommit]
  refine hg.bind ?_
  dsimp only
  have hp : (sortMessages t w (fun _ => True) S).disputes = [] := by
    refine List.filterMap_eq_nil_iff.2 fun j hj => ?_
    have hj' : j ∈ t.parties := (mem_sort _).1 hj
    cases hwj : w j with
    | complaint i' => exact absurd hwj (hw j hj' i')
    | _ => rfl
  have hin : ∀ j ∈ (t.among (t.parties \ t.signers)).sortedParties, ∃ b, w j = .sent b := fun j hj => by
    refine hh j ?_
    rcases t with ρ | ⟨S', key', K'⟩ | ⟨S', key', ρ'⟩ <;> simp [Task.sortedParties, Task.among, Task.signers, Task.parties] at hj ⊢ <;> simpa using hj
  rw [if_neg]
  · exact More.Goes.pure _ _ _
  · intro hsome
    simp only [if_true, Finding.Nonempty, hp] at hsome
    rcases hsome with h | h | h | h
    · exact h (List.filter_eq_nil_iff.2 fun j hj => by obtain ⟨b', hb'⟩ := hin j hj; simp [hb'])
    · exact h rfl
    · exact h (List.filter_eq_nil_iff.2 fun j hj => by obtain ⟨b', hb'⟩ := hin j hj; simp [hb'])
    · simp [sortMessages] at h
end
variable (t : Task G) (own : Party G → OutputShares) (no : Party G → ℕ) (D₀ : Transcript G) (q₀ : Party G → PostCommit G (Option ReadyBatch))
  (xs : List (Move G)) (A : ℕ → CorruptReply G) (e : ℕ)
theorem gather_lastF (hA : (A (e + 1)).mute = ∅) {d : Party G → ℕ} (hdi : Set.InjOn d (hon t)) {N n : ℕ} (hn : n < N)
    (hcalm : LCalmX g t (hon t) own q₀ N) {s : State G} (hs : LHalf g t (hon t) own no D₀ q₀ d n ∅ s) {v : View G}
    (hv : v = lateView t (hon t) own (lq g t (hon t) own q₀ n)) {c : Party G → ℕ} (hc : ∀ j ∈ hon t, c j = d j) (w₀ : World G) (m : CoordRuns G)
    {p : Party G → ReadyBatch} (hq : ∀ j ∈ hon t, lq g t (hon t) own q₀ (n + 1) j = .done (some (p j))) (hD : (Dl g t (hon t) own D₀ q₀ n).task = t) :
    ∃ w at' m' s', Goes g (listed xs A) (gather t v false fun j => move (.online (.next (c j) v.broadcast (v.priv j)))) m
      ((e + 1 : ℕ), (w₀, s)) (A (e + 1), w, at') m' ((e + 2 : ℕ), (w₀, s')) ∧ LHalf g t (hon t) own no D₀ q₀ d (n + 1) ∅ s' ∧
      (∀ j ∈ hon t, w j = if j ∈ t.signers then .quiet else .sent { sum := depositShare t j (p j) (own j) }) ∧ s.reports ⊆ s'.reports ∧
      (s'.attemptsSpent, s'.fast) = (s.attemptsSpent, s.fast) := by
  subst hv
  obtain ⟨w, a, m', ⟨w₁, s₁⟩, hg, -, hQ, -, rfl, hz2, hz3⟩ := Goes.gather2 (g := g) xs A e hA t _ false
    (fun j => move (.online (.next (c j) (lateView t (hon t) own (lq g t (hon t) own q₀ n)).broadcast ((lateView t (hon t) own (lq g t (hon t) own q₀ n)).priv j))))
    (fun k z => z.1 = w₀ ∧ LHalf g t (hon t) own no D₀ q₀ d n (More.below t k) z.2 ∧ s.reports ⊆ z.2.reports ∧ (z.2.attemptsSpent, z.2.fast) = (s.attemptsSpent, s.fast))
    (fun j y _ => y = if j ∈ t.signers then .quiet else .sent { sum := depositShare t j (p j) (own j) })
    (fun j hj z ⟨h1, h2, h3, h4⟩ => by
      obtain ⟨said, s', hfix, hs'⟩ := late_halfX g t (hon t) own no D₀ q₀ d hdi hn hcalm h2 hj (not_below t j)
      have e := hfix
      have hc' := h2.runs j hj; rw [if_neg (not_below t j)] at hc'
      obtain ⟨f, k, hf, -, -⟩ := hcalm.fly n hn j hj
      rw [late_one g z.2 (d j) _ hc' _ _ (late_takeX g t (hon t) own no D₀ q₀ hn hcalm d h2 hj hf), ← lq_succ_of_fly g t _ own q₀ hf] at e
      have lt := (List.getElem?_eq_some_iff.1 hc').1
      have lk := (logged_fast (lateHeard (lrun g t (hon t) own no D₀ q₀ n j) (lateView t (hon t) own (lq g t (hon t) own q₀ n)).broadcast)
        (servedLog g (k (lateView t (hon t) own (lq g t (hon t) own q₀ n)).broadcast (lateGot t (hon t) own (lq g t (hon t) own q₀ n) j))).1
        { z.2 with runs := z.2.runs.set (d j) (lateHeard (lrun g t (hon t) own no D₀ q₀ n j) (lateView t (hon t) own (lq g t (hon t) own q₀ n)).broadcast) }).symm
      have fin : (z.2.reports ⊆ s'.reports ∧ (s'.attemptsSpent, s'.fast) = (z.2.attemptsSpent, z.2.fast)) ∧
          said = if j ∈ t.signers then .quiet else .sent { sum := depositShare t j (p j) (own j) } := by
        rw [hq j hj, late_done] at e; cases pure_inj e
        refine ⟨lk, ?_⟩
        obtain ⟨a1, -, a2⟩ := lrun_seat g t (hon t) own no D₀ q₀ n j
        rw [(logged_runs ..).1, List.getElem?_set_self lt]
        simp only [Option.elim, OnlineRun.deposit, OnlineRun.ready, lateHeard, a1, a2, hD, lrun_own g t (hon t) own no D₀ q₀ hf, update_self, Option.isSome_some,
          true_and, ite_not]
      refine ⟨said, (z.1, s'), fun m σ => Goes.move _ m σ ?_, fin.2, h1, by rwa [below_in t hj], fun _ u => fin.1.1 (h3 u), fin.1.2.trans h4⟩
      rw [hc j hj]
      exact walk_afterH g _ z.1 z.2 s' said hfix)
    (fun j hj z ⟨h1, h2, h3⟩ => ⟨h1, by rwa [below_out t hj], h3⟩) m (w₀, s) ⟨rfl, by rwa [below_zero], fun _ => id, rfl⟩
  rw [below_all] at hz2
  exact ⟨w, a, m', s₁, hg, LHalf.nextC g t _ own no D₀ q₀ hz2, hQ, hz3⟩
end MoulinHelped.Witness.Beside
