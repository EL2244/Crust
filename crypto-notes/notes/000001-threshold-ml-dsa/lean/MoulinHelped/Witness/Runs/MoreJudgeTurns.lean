import MoulinHelped.Witness.Runs.BatchNfKeep
import MoulinHelped.Witness.Runs.CorruptPass
import MoulinHelped.Witness.Runs.CorruptRounds
import MoulinHelped.Witness.Runs.MoreJudgeGather
import MoulinHelped.Witness.Runs.MoreJudgeRound
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.More
open Classical Finset Function MoulinHelped MoulinHelped.Witness Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk)
variable {G : Setup} (g : Oracles) (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)
  (xs : List (Move G)) (A : ℕ → CorruptReply G) (e : ℕ) (hA : (A (e + 1)).mute = ∅)
  (hδ : ∀ r : Row, δ r ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither r).support)

theorem half_inj {c : Party G → ℕ} {n : ℕ} {w : World G} (hw : HalfC t T δ r c n ∅ w) : Set.InjOn c (hon t) := by
  intro i hi j hj h
  have := (hw.runs i hi).symm.trans (h ▸ hw.runs j hj)
  simpa [runAt_seat] using congrArg (Option.map Run.party) this

include hA hδ

theorem gather_start (ht : t.Ok) (w₀ : World G) (s : State G) (hs : ∀ j ∈ hon t, (later G g).takes t j (s, false) = true)
    (hnb : w₀.runs.length + G.n ≤ G.maxRuns)
    (hcap : w₀.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
    (hnamed : ∀ b ∈ w₀.runs, ∀ i ∉ G.corrupt, b.own.1.named i = none) (hun : w₀.tables.lookup (rid₀ t T δ r) = none)
    (v : View G) (opens : Bool) (m : CoordRuns G) :
    ∃ w at' m' w', Goes g (listed xs A) (gather t v opens fun j => move (.start j t)) m ((e + 1 : ℕ), (w₀, s))
      (A (e + 1), w, at') m' ((e + 2 : ℕ), (w', s)) ∧ (∀ j ∈ G.corrupt, w j = (A (e + 1)).said j) ∧
      (∀ j ∈ hon t, w j = .sent {} ∧ (at' j).1 = slot t w₀.runs.length j) ∧
      HalfC t T δ r (slot t w₀.runs.length) 0 ∅ w' ∧ w'.committed = w₀.committed := by
  obtain ⟨w, c, m', ⟨w', s'⟩, hg, hC, hQ, rfl, -, hruns, hnm, htb, hpa, -⟩ := Goes.gather (g := g) xs A e hA t v opens
    (fun j => move (.start j t))
    (fun k z => z.2 = s ∧ z.1.runs.length = w₀.runs.length + #(below t k) ∧
      (∀ j ∈ below t k, z.1.runs[slot t w₀.runs.length j]? = some (runAt t T δ r 0 j)) ∧
      (∀ b ∈ z.1.runs, ∀ i ∉ G.corrupt, b.own.1.named i = none) ∧ z.1.tables = w₀.tables ∧ z.1.committed = w₀.committed ∧
      ∀ i : Party G, k ≤ i → t.IsLeader i →
        z.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
    (fun j y c => y = .sent {} ∧ c = slot t w₀.runs.length j)
    (fun j hj ⟨w, s'⟩ ⟨h1, hlen, hruns, hnm, htb, hpa, hc⟩ => by
      obtain rfl : s' = s := h1
      obtain ⟨k, hk, hr⟩ := runAt_zero t T δ r j
      have hlt : #(below t j) < G.n := by
        simpa using card_lt_univ_of_notMem (not_below t j)
      dsimp only at hlen hruns hnm htb hpa hc ⊢
      refine ⟨_, _, fun m σ => Goes.move _ m σ (walk_start pins (T := T) hδ w s' j t ht
        (mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩) (by omega) (hs j hj) (hc j le_rfl) hk),
        ⟨rfl, hlen⟩, rfl, ?_, fun i hi => ?_, fun b hb => ?_, htb, hpa, fun i hi hL => ?_⟩
      · simp [below_in t hj, not_below, hlen, add_assoc]
      · rw [below_in t hj, mem_insert] at hi
        rcases hi with rfl | hi
        · simp [slot, ← hlen, hr]
        · have := hruns i hi
          dsimp only
          rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 this).1]
      · rcases List.mem_append.1 hb with hb | hb
        · exact hnm b hb
        · rw [List.mem_singleton.1 hb]; exact fun _ _ => rfl
      · have hjL : ¬ t.IsLeader j := fun h => by have := Leads_unique t hL h; subst this; omega
        simpa [List.countP_append, fresh, hjL] using hc i (by omega) hL)
    (fun j hj z ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
      ⟨h1, by rwa [below_out t hj], by rwa [below_out t hj], h4, h5, h6, fun i hi => h7 i (by omega)⟩)
    m (w₀, s) ⟨rfl, by simp [below_zero], by simp [below_zero], hnamed, rfl, rfl, fun _ _ _ => hcap⟩
  rw [below_all] at hruns
  refine ⟨w, c, m', w', hg, hC, hQ, ⟨by simpa using hruns, hnm, fun h => by simp at h, fun _ => htb ▸ hun,
    fun i hi n hn y k hy hie => ?_⟩, hpa⟩
  simp only [notMem_empty, if_false, Nat.le_zero] at hn; subst hn
  rw [first_flight t T δ r hy] at hie; simp at hie

theorem gather_reply (hT : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) (hne : (hon t).Nonempty) {c c' : Party G → ℕ}
    (hc : ∀ j ∈ hon t, c' j = c j) {N n : ℕ} (hn : n + 1 < N) (hcalm : CalmC t T δ r N) {w₀ : World G}
    (hw : HalfC t T δ r c n ∅ w₀) (h0 : ∀ j, (r 0).nonces j = if j ∈ hon t then .inl (c j) else .inr 0) (s : State G)
    (v : View G) (hv : v.broadcast = (V t T δ r n).broadcast ∧ v.priv = (V t T δ r n).priv) (opens : Bool) (m : CoordRuns G)
    (hk : t.slots = 0 := by first | rfl | assumption) : ∃ w at' m' w', Goes g (listed xs A) (gather t v opens fun j => move (.reply (c' j) v.broadcast (v.priv j))) m ((e + 1 : ℕ), (w₀, s))
      (A (e + 1), w, at') m' ((e + 2 : ℕ), (w', s)) ∧ (∀ j ∈ G.corrupt, w j = (A (e + 1)).said j) ∧
      (∀ j ∈ hon t, w j = .sent (sentAfter t T δ r (n + 1) j)) ∧ HalfC t T δ r c (n + 1) ∅ w' ∧ w'.committed = w₀.committed := by
  obtain ⟨w, a, m', ⟨w', s'⟩, hg, hC, hQ, rfl, hw', -, hpa⟩ := Goes.gather (g := g) xs A e hA t v opens
    (fun j => move (.reply (c' j) v.broadcast (v.priv j)))
    (fun k z => z.2 = s ∧ HalfC t T δ r c n (below t k) z.1 ∧ z.1.runs.length = w₀.runs.length ∧ z.1.committed = w₀.committed)
    (fun j y _ => y = .sent (sentAfter t T δ r (n + 1) j))
    (fun j hj ⟨w, s'⟩ ⟨h1, hw₁, hlen, hpa⟩ => by
      obtain rfl : s' = s := h1
      obtain ⟨w', hst, hw', hl, hp⟩ := step_said t T δ r (U := later G g) hT (s', false) c (half_inj t T δ r hw) hn hcalm hw₁ hj
        (not_below t j) fun _ => ⟨by rw [h0, if_pos hj], fun j' i hi => by
          rw [h0] at hi
          split_ifs at hi with h
          rw [← Sum.inl.inj hi, hlen]
          exact (List.getElem?_eq_some_iff.1 (hw.runs j' h)).1⟩
      refine ⟨_, (w', s'), fun m σ => Goes.move _ m σ ?_, rfl, rfl, by rwa [below_in t hj], hl.trans hlen, hp.trans hpa⟩
      rw [hc j hj, hv.1, hv.2]
      exact walk_of_pinned pins hδ hst)
    (fun j hj z ⟨h1, h2, h3⟩ => ⟨h1, by rwa [below_out t hj], h3⟩) m (w₀, s) ⟨rfl, by rwa [below_zero], rfl, rfl⟩
  rw [below_all] at hw'
  exact ⟨w, a, m', w', hg, hC, hQ, hw'.next t T δ r hne, hpa⟩

theorem gather_pass (hT : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) {S : Finset (Party G)} {key : KeyInfo} {K : Size}
    (htb : t = .batch S key K) (hK0 : K.slots = 0) {c c' : Party G → ℕ} (hc : ∀ j ∈ hon t, c' j = c j) {n : ℕ} (hn : 1 ≤ n)
    (hcalm : CalmC t T δ r (n + 1)) {κ : PrepResult G} (hd : ∀ j ∈ hon t, after t j (L t T δ r (n + 1)) = .done κ) {w₀ : World G}
    (hw : HalfC t T δ r c n ∅ w₀) (hP : ∀ y ∈ w₀.committed, y.2 = 0) (s : State G)
    (v : View G) (hv : v.broadcast = (V t T δ r n).broadcast ∧ v.priv = (V t T δ r n).priv) (opens : Bool) (m : CoordRuns G) :
    ∃ w at' m' z', Goes g (listed xs A) (gather t v opens fun j => move (.reply (c' j) v.broadcast (v.priv j))) m ((e + 1 : ℕ), (w₀, s))
      (A (e + 1), w, at') m' ((e + 2 : ℕ), z') ∧ (∀ j ∈ G.corrupt, w j = (A (e + 1)).said j) ∧
      (∀ j ∈ hon t, ∃ b, w j = .sent b ∧ b.toCoordinator = cut (2816, 0) ((s.share t j).getD 0 - κ.out j (own' t T δ j) .keyMask)) ∧
      z'.2.reports = s.reports := by
  have hk : t.slots = 0 := by rw [htb]; exact hK0
  obtain ⟨w, a, m', z', hg, hC, hQ, -, -, -, hrep⟩ := Goes.gather (g := g) xs A e hA t v opens
    (fun j => move (.reply (c' j) v.broadcast (v.priv j)))
    (fun k z => HalfC t T δ r c n (below t k) z.1 ∧ (∀ y ∈ z.1.committed, y.2 = 0) ∧ z.2.stored = s.stored ∧ z.2.reports = s.reports)
    (fun j y _ => ∃ b, y = .sent b ∧ b.toCoordinator = cut (2816, 0) ((s.share t j).getD 0 - κ.out j (own' t T δ j) .keyMask))
    (fun j hj ⟨w, s'⟩ ⟨hw₁, hpa, hrec, hrep⟩ => by
      obtain ⟨b, s₂, hy, hb, hrec', hrep'⟩ := enter_told g (entryAt t T δ r w.committed n j κ) S key K
        ((congrArg Transcript.task (Transcript.after_plain (d := D t T δ r (n + 1)) hk)).trans htb) s'
      obtain ⟨w', hst, hw', -, hp, -⟩ := step_passC g t T δ r (s', false) c (half_inj t T δ r hw) (Nat.lt_succ_self n) hcalm hw₁
        hj (not_below t j) (fun h => absurd h (by omega)) (hd j hj) _ hy
      refine ⟨.sent b, (w', s₂), fun m σ => Goes.move _ m σ ?_, ⟨b, rfl, ?_⟩, by rwa [below_in t hj], fun y hy => ?_,
        hrec'.trans hrec, hrep'.trans hrep⟩
      · rw [hc j hj, hv.1, hv.2]
        exact walk_of_mem g T δ hδ hst
      · rw [hb, ← htb]
        have hsh : s'.share t j = s.share t j := by cases t <;> simp only [State.share, show s'.stored = s.stored from hrec]
        simp only [entryAt, own_ge_twoC t T δ r hT (show 2 ≤ n + 1 by omega) j, passed_zero hpa, hsh]
        simp
      · dsimp only at hy
        rw [hp, passedAfter] at hy
        split_ifs at hy
        · exact hpa y hy
        · rcases List.mem_append.1 hy with hy | hy
          · exact hpa y hy
          · rw [List.mem_singleton.1 hy])
    (fun j hj z ⟨h1, h2⟩ => ⟨by rwa [below_out t hj], h2⟩) m (w₀, s) ⟨by rwa [below_zero], hP, rfl, rfl⟩
  exact ⟨w, a, m', z', hg, hC, hQ, hrep⟩
end MoulinHelped.Witness.More
