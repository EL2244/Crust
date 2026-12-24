import Moulin.Proof.Chain.WitLive
import MoulinHelped.Witness.Runs.MoreJudgeAudit
import MoulinHelped.Witness.Runs.MoreJudgeFly
import MoulinHelped.Witness.Runs.MoreJudgeTurns
open Moulin.Engine
noncomputable section
namespace MoulinHelped.Witness.More
open Classical Finset Function MoulinHelped MoulinHelped.Witness Shared.Games Moulin.Proof _root_.Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (t : Task G) (key : KeyInfo) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)
  (c : Party G → ℕ) (A : ℕ → CorruptReply G) (N : ℕ) (κ : PrepResult G)

structure Follows : Prop where
  ok : G.Ok ∧ t.Ok
  all : t.parties = univ
  batch : ∃ (S : Finset (Party G)) (K : Size), K.slots = 0 ∧ t = .batch S key K
  some : (hon t).Nonempty
  dith : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support
  apart : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0
  zero : r 0 = { nonces := fun j => if j ∈ t.parties \ G.corrupt then .inl (c j) else .inr 0 }
  one : r 1 = {}
  two : ∃ u : Finset (Fin 64), (#u = t.attempts ∧ ∀ c ∈ u, c.val < 2 * t.attempts) ∧
    r 2 = { audited := u.image (·.val), rows := fun _ _ => false }
  three : r 3 = { word := wordOf t (g (Ora.a key.rho)) (V t T δ r 2).broadcast fun n =>
    ∑ i ∈ t.rounders, ((sentAfter t T δ r 2 i).toCoordinator n).2 }
  more : ∀ n, r (n + 4) = {}
  long : 1 < N
  calm : CalmC t T δ r N
  fly : ∀ n < N, ∀ j, ∃ m k, after t j (L t T δ r n) = .send m k
  done : ∀ j, after t j (L t T δ r N) = .done κ
  acts : ∀ n < N, (A (n + 2)).mute = ∅ ∧ (A (n + 2)).streams = 0 ∧ (A (n + 2)).spoil = (fun _ => ∅) ∧
    (A (n + 2)).said = fun j => .sent (sentAfter t T δ r n j)

structure Stage (n : ℕ) (h : RoundLog G) (v : View G) : Prop where
  len : h.rounds.length = n + 1
  view : v.broadcast = (V t T δ r n).broadcast ∧ v.priv = (V t T δ r n).priv
  last : h.rounds.getLast?.elim {} (·.2) = v
  third : 2 ≤ n → ∃ v₂, h.rounds[2]? = some (sentAfter t T δ r 2, v₂)
  dith : 1 ≤ n → h.dither = fun _ => δ t.roundingRow

theorem formed_true {a : CorruptReply G} (hk : a.streams = 0) (hs : a.spoil = fun _ => ∅) (b : Party G → Message G) (r : Broadcast G) :
    formReply t false a b r = honest t false b r := by
  simp only [honest, formReply, hk, hs]

variable {g t key T δ r c A N κ} (F : Follows g t key T δ r c A N κ) (xs : List (Move G)) (i : Party G)
include F

theorem Follows.plain : t.slots = 0 := by obtain ⟨S, K, hK0, htb⟩ := F.batch; rw [htb]; exact hK0

theorem Follows.words {n : ℕ} (hn : n < N) {w : Party G → Response G} (hC : ∀ j ∈ G.corrupt, w j = (A (n + 2)).said j)
    (hH : ∀ j ∈ hon t, w j = .sent (sentAfter t T δ r n j)) (j : Party G) : w j = .sent (sentAfter t T δ r n j) := by
  by_cases hj : j ∈ G.corrupt
  · rw [hC j hj, (F.acts n hn).2.2.2]
  · exact hH j (mem_sdiff.2 ⟨F.all ▸ mem_univ j, hj⟩)

theorem Follows.rest (s : State G) (P : List (SessionId G × (Party G → OutputShares))) : ∀ (k n : ℕ), n + 1 + k = N →
    ∀ (h : RoundLog G) (v : View G) (c' : Party G → ℕ) (m : CoordRuns G) (w : World G), Stage t T δ r n h v → (∀ j ∈ hon t, c' j = c j) →
    HalfC t T δ r c n ∅ w → w.committed = P →
    ∃ h' v' m' w', Goes g (listed xs A) (coordBeforeCommit t key (after t i (L t T δ r (n + 1))) h v c') m ((n + 3 : ℕ), (w, s))
      (.inr (κ, h', c')) m' ((N + 2 : ℕ), (w', s)) ∧ Stage t T δ r (N - 1) h' v' ∧ HalfC t T δ r c (N - 1) ∅ w' ∧ w'.committed = P
  | 0, n, hN, h, v, c', m, w, hs, _, hw, hP => by
    obtain rfl : N = n + 1 := hN.symm
    rw [F.done i, coordBeforeCommit]
    exact ⟨h, v, m, w, Goes.pure _ _ _, hs, hw, hP⟩
  | k + 1, n, hN, h, v, c', m, w, hs, hc, hw, hP => by
    have hk0 : t.slots = 0 := F.plain
    have hn : n + 1 < N := by omega
    obtain ⟨hm, hk, hsp, -⟩ := F.acts (n + 1) hn
    obtain ⟨y, a, m₁, w₁, hg, hC, hH, hw₁, hP₁⟩ := gather_reply g t T δ r xs A (n + 2) hm F.dith F.apart F.some hc hn F.calm hw
      (fun j => by rw [F.zero]; rfl) s v hs.view (decide (n + 1 = 0)) m
    have hy := F.words hn hC hH
    obtain ⟨s₀, k₀, hf⟩ := F.fly (n + 1) hn i
    obtain ⟨d, hd, hdd⟩ := (PMF.mem_support_map_iff _ _ _).1 (F.dith t.roundingRow)
    obtain ⟨h₁, hfl, hh, hdi⟩ : ∃ h₁ : RoundLog G, h₁.rounds = h.rounds ∧ (if n + 1 = 1 then
        ∃ d ∈ (each G.n fun _ => each 64 fun _ => dither t.roundingRow).support,
          h₁ = { h with streams := (A (n + 2 + 1)).streams, dither := fun i => nth (d i) } else h₁ = h) ∧
        h₁.dither = fun _ => δ t.roundingRow := by
      by_cases h0 : n + 1 = 1
      · exact ⟨{ h with streams := (A (n + 2 + 1)).streams, dither := fun _ => nth d }, rfl,
          by rw [if_pos h0]; exact ⟨fun _ => d, Chain.mem_each fun _ => hd, rfl⟩, by rw [← hdd]⟩
      · exact ⟨h, rfl, by rw [if_neg h0], hs.dith (by omega)⟩
    obtain ⟨v', hv'⟩ : ∃ v' : View G, v' = { formReply t false (A (n + 2 + 1)) (sentAfter t T δ r (n + 1)) (r (n + 1)) with
      dither := fun i => if i ∈ G.corrupt then h₁.dither i else 0 } := ⟨_, rfl⟩
    have hview : v'.broadcast = (V t T δ r (n + 1)).broadcast ∧ v'.priv = (V t T δ r (n + 1)).priv := by
      rw [hv', formed_true t hk hsp]; exact ⟨rfl, rfl⟩
    obtain ⟨h', v₂, m', w', hgo, rest⟩ := Follows.rest s P k (n + 1) (by omega)
      { h₁ with rounds := h₁.rounds ++ [(sentAfter t T δ r (n + 1), v')] } v' c' m₁ w₁
      ⟨by simp [hfl, hs.len], hview, by simp, fun h2 => by
        rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
        · exact ⟨v', by simp [hfl, hs.len]⟩
        · obtain ⟨v₂, e⟩ := hs.third h2
          exact ⟨v₂, by simp only [hfl]; rwa [List.getElem?_append_left (by rw [hs.len]; omega)]⟩, fun _ => hdi⟩
      hc hw₁ (hP₁.trans hP)
    refine ⟨h', v₂, m', w', ?_, rest⟩
    rw [hf]
    refine early_fly t key hs.len (by simpa only [Nat.succ_ne_zero, if_false] using hg) (fun j _ => ⟨_, hy j⟩) hh c'
      (by simp) ?_ _ (funext fun j => by rw [hy j]; rfl) (fun h3 => ?_) v' hv' ?_
    · rcases n with _ | _ | _ | n
      · exact F.one
      · exact F.two
      · obtain ⟨v₂, e⟩ := hs.third le_rfl
        refine F.three.trans ?_
        rw [hs.view.1]
        congr 2; funext n
        simp only [RoundLog.roundingSum, hfl, e, Option.elim_some]
      · exact F.more n
    · obtain rfl : n = 2 := by omega
      obtain ⟨S, K, hK0, htb⟩ := F.batch
      obtain ⟨u, -, hu⟩ := F.two
      rw [hs.view.1]
      exact audit_passes F.ok.1 F.ok.2 htb hK0 T δ r (by rw [hu]) (F.fly 3 hn) h₁ hdi
    · rw [after_succ, hf, PartySteps.after_fly_cons, PartySteps.after_nil, ← hview.1] at hgo
      exact hgo

theorem Follows.early (w₀ : World G) (s : State G) (hc : c = slot t w₀.runs.length)
    (hs : ∀ j ∈ hon t, (later G g).takes t j (s, false) = true) (hnb : w₀.runs.length + G.n ≤ G.maxRuns)
    (hcap : w₀.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
    (hnamed : ∀ b ∈ w₀.runs, ∀ i ∉ G.corrupt, b.own.1.named i = none) (hun : w₀.tables.lookup (rid₀ t T δ r) = none) (m : CoordRuns G) :
    ∃ h' v' c' m' w', Goes g (listed xs A) (coordBeforeCommit t key (t.plan.party t i) {} {} 0) m ((2 : ℕ), (w₀, s))
      (.inr (κ, h', c')) m' ((N + 2 : ℕ), (w', s)) ∧ Stage t T δ r (N - 1) h' v' ∧ (∀ j ∈ hon t, c' j = c j) ∧
      HalfC t T δ r c (N - 1) ∅ w' ∧ w'.committed = w₀.committed := by
  have hk0 : t.slots = 0 := F.plain
  have hN : 0 < N := by have := F.long; omega
  obtain ⟨hm, hk, hsp, -⟩ := F.acts 0 hN
  obtain ⟨y, a, m₁, w₁, hg, hC, hH, hw₁, hP₁⟩ := gather_start g t T δ r xs A 1 hm F.dith F.ok.2 w₀ s hs hnb hcap hnamed hun
    {} (decide (0 = 0)) m
  have hy := F.words hN hC fun j hj => (hH j hj).1
  rw [← hc] at hw₁ hH
  obtain ⟨k₀, hf⟩ := after_zero t T δ r i
  obtain ⟨v', hv'⟩ : ∃ v' : View G, v' = { formReply t false (A 2) (sentAfter t T δ r 0) (r 0) with
    dither := fun i => if i ∈ G.corrupt then ({} : RoundLog G).dither i else 0 } := ⟨_, rfl⟩
  have hview : v'.broadcast = (V t T δ r 0).broadcast ∧ v'.priv = (V t T δ r 0).priv := by
    rw [hv', formed_true t hk hsp]; exact ⟨rfl, rfl⟩
  obtain ⟨h', v₂, m', w', hgo, h1, h2, h3⟩ := F.rest xs i s w₀.committed (N - 1) 0 (by omega)
    { rounds := [(sentAfter t T δ r 0, v')] } v' (fun j => (a j).1) m₁ w₁
    ⟨rfl, hview, rfl, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩ (fun j hj => (hH j hj).2) hw₁ hP₁
  refine ⟨h', v₂, _, m', w', ?_, h1, fun j hj => (hH j hj).2, h2, h3⟩
  rw [show t.plan.party t i = .send {} k₀ from (PartySteps.after_nil _).symm.trans hf]
  refine early_fly t key (n := 0) (h₁ := {}) rfl (by simpa only [if_true] using hg) (fun j _ => ⟨_, hy j⟩) (by simp)
    (fun j => (a j).1) (by simp) ?_ _ (funext fun j => by rw [hy j]; rfl) (fun h => absurd h (by omega)) v' hv' ?_
  · refine F.zero.trans ?_
    congr 1; funext j
    split_ifs with hj
    · exact congrArg Sum.inl (hH j hj).2.symm
    · rfl
  · rw [after_succ, hf, PartySteps.after_fly_cons, PartySteps.after_nil, ← hview.1] at hgo
    exact hgo
end MoulinHelped.Witness.More
