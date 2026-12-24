import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Witness.Runs.CorruptMove
import MoulinHelped.Witness.Runs.Find2Calm
import MoulinHelped.Witness.Runs.KeyVal
import MoulinHelped.Witness.Runs.LiarsChance
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.More
open Classical Finset Function MoulinHelped MoulinHelped.Witness Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk)
variable {G : Setup} (g : Oracles) (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)

def below (k : ℕ) : Finset (Party G) := (hon t).filter (·.val < k)
def slot (len : ℕ) (j : Party G) : ℕ := len + #(below t j)

theorem below_zero : below t 0 = ∅ := by simp [below]
theorem below_all : below t G.n = hon t := filter_true_of_mem fun j _ => j.2
theorem not_below (j : Party G) : j ∉ below t j := by simp [below]
theorem below_in {j : Party G} (hj : j ∈ hon t) : below t (j + 1) = insert j (below t j) := by
  ext i
  simp only [below, mem_filter, mem_insert, Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]
  constructor
  · rintro ⟨h, h' | h'⟩
    exacts [.inr ⟨h, h'⟩, .inl h']
  · rintro (h | ⟨h, h'⟩)
    exacts [⟨by rwa [Fin.ext h], .inr h⟩, ⟨h, .inl h'⟩]
theorem below_out {j : Party G} (hj : j ∉ hon t) : below t (j + 1) = below t j := by
  ext i
  simp only [below, mem_filter, Nat.lt_succ_iff_lt_or_eq, and_congr_right_iff]
  exact fun hi => ⟨fun h => h.resolve_right fun e => hj (by rwa [← Fin.ext e]), .inl⟩

def sentAfter (n : ℕ) : Party G → Message G := nextBody t (own' t T δ) (L t T δ r n)

theorem body_true (hT : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) {n : ℕ} {j : Party G} {m : Outgoing G (PartyState G)}
    {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} (hm : after t j (L t T δ r (n + 1)) = .send m k)
    (hk : t.slots = 0 := by first | rfl | assumption) : m.body (ownT T (runAt t T δ r (n + 1) j)) = sentAfter t T δ r (n + 1) j := by
  simp only [sentAfter, nextBody, hm]
  rcases n with _ | n
  · obtain ⟨k', hk'⟩ := after_one t T δ r j
    rw [hk'] at hm; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hm
    have hks : (ownT T (runAt t T δ r 1 j)).streams = (ownT T (runAt t T δ r 2 j)).streams := by
      simp only [ownT, runAt_own_oneG t T δ r j hk, runAt_own_twoG t T δ r j hk, runAt_seat]
    rw [own_ge_twoC t T δ r hT le_rfl j] at hks
    dsimp only
    congr 1; funext b
    exact entry_congr t t.plan j hks b
  · rw [own_ge_twoC t T δ r hT (by omega) j]

theorem walk_of_mem (hδ : ∀ r : Row, δ r ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither r).support) {x : Move G}
    {w w' : World G} {s s' : State G} {y : x.Reply}
    (h : (y, (w', (s', false))) ∈ (step Task.plan (pin g T δ) x (w, (s, false))).support) :
    Walk g (host (μR (G := G)) x (w, s)) (y, (w', s')) :=
  (step_walk g (pins G Task.plan (later G g) false World.ideal 0 T δ x (w, (s, false)) hδ h) rfl).2

theorem step_said {U : Above G} (hT : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) (s : U.σ) (c : Party G → ℕ)
    (hci : Set.InjOn c (hon t)) {N n : ℕ} (hn : n + 1 < N) (hcalm : CalmC t T δ r N) {D' : Finset (Party G)} {w : World G}
    (hw : HalfC t T δ r c n D' w) {j : Party G} (hj : j ∈ hon t) (hjD : j ∉ D')
    (h0 : n = 0 → (r 0).nonces j = .inl (c j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < w.runs.length)
    (hk0 : t.slots = 0 := by first | rfl | assumption) : ∃ w', step Task.plan ((mode' Task.plan U false World.ideal 0).pinned T δ)
      (.reply (c j) (V t T δ r n).broadcast ((V t T δ r n).priv j)) (w, s) = PMF.pure (.sent (sentAfter t T δ r (n + 1) j), w', s) ∧
      HalfC t T δ r c n (insert j D') w' ∧ w'.runs.length = w.runs.length ∧ w'.committed = w.committed := by
  obtain ⟨m, k, hf, -⟩ := hcalm.fly (n + 1) hn j hj
  obtain ⟨b, w', hst, hw', hl, hp⟩ := step_halfC t T δ r (ρ := Task.plan) false World.ideal 0 s c hci
    (Nat.lt_of_succ_lt hn) hcalm hw hj hjD h0 hf
  refine ⟨w', ?_, hw', hl, hp⟩
  have ha := hw.runs j hj; rw [if_neg hjD] at ha
  obtain ⟨m₀, k₀, hm₀, -, -⟩ := hcalm.fly n (by omega) j hj
  have hk : k₀ (V t T δ r n).broadcast (V t T δ r n).broadcast.list = .send m k := by
    rw [after_succ, hm₀] at hf; simpa [PartySteps.after_nil] using hf
  have e := hst
  rw [reply_eq T δ false World.ideal 0 w s (c j) _ _ _ ha (take_halfC t T δ r c (by omega) hcalm hw hj hjD hm₀) (fun h => by
    rw [runAt_len] at h; subst h
    rw [runAt_seat]; simpa [V, honest, formReply] using h0 rfl), hk, settle_fly, PMF.pure_map] at e
  have e' := (PMF.mem_support_pure_iff _ _).1 (e ▸ (PMF.mem_support_pure_iff _ _).2 rfl)
  simp only [Prod.mk.injEq, Response.sent.injEq, and_true] at e'
  obtain ⟨e1, e2⟩ := e'
  have hr := hw'.runs j hj
  rw [if_pos (mem_insert_self _ _), ← e2] at hr
  simp only [(noted_runs T _ _).1, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, Run.send, e1] at hr
  have hh := (runAt_wait t T δ r hf (fun h => absurd h (by omega))).2
  rw [body_true t T δ r hT hf, ← Option.some.inj hr] at hh
  obtain rfl : b = _ := (Prod.mk.inj (Option.some.inj hh)).2
  exact hst

theorem enter_told (e : Entry G) (S : Finset (Party G)) (key : KeyInfo) (K : Size) (he : e.transcript.task = .batch S key K) (s : State G) :
    ∃ b s', (Response.sent b, s') ∈ (fixed g (State.enter realHooks e s)).support ∧
      b.toCoordinator = cut (2816, 0) ((s.share (.batch S key K) e.party).getD 0 - e.out .keyMask) ∧ s'.stored = s.stored ∧
      s'.reports = s.reports := by
  obtain ⟨seat, ⟨t, past⟩, no, of, told, out⟩ := e
  simp only at he; subst he
  obtain ⟨f, k, hf, hb⟩ : ∃ f k, batchQ (.batch S key K) key ⟨.batch S key K, past⟩ told seat = .send f k ∧
    ∀ o, (f.body o).toCoordinator = cut (2816, 0) (o .key - o .keyMask) := ⟨_, _, rfl, fun _ => rfl⟩
  refine ⟨f.body (update out .key (cut (2944, 1280) ((s.share (.batch S key K) seat).getD 0))),
    ({ s with
      runs := s.runs ++ [batchRun0 (.batch S key K) key ⟨.batch S key K, past⟩ told no
        (update out .key (cut (2944, 1280) ((s.share (.batch S key K) seat).getD 0))) seat]
      tags := batchTags (.batch S key K) key ⟨.batch S key K, past⟩ told
        (update out .key (cut (2944, 1280) ((s.share (.batch S key K) seat).getD 0))) seat s.tags } : State G),
    ?_, ?told, rfl, rfl⟩
  simp only [State.enter]
  rw [fixed_bind, fixed_pure, PMF.pure_bind]
  have hq : (some <$> openMaskedKey (.batch S key K) seat key (Transcript.reply ⟨.batch S key K, past⟩ 4).word told : PostCommit G (Option ReadyBatch)) =
      .send f k := hf
  dsimp only
  rw [hq, late_fly g _ _ ⟨seat, ⟨.batch S key K, past⟩, (no, update out .key (cut (2944, 1280) ((s.share (.batch S key K) seat).getD 0))),
    [], none, none⟩ (by simp) f k]
  refine (PMF.mem_support_pure_iff _ _).2 ?_
  simp [Run.send, batchRun0, batchTags, hf, settleRun, List.set_append_right]
  case told =>
    rw [hb]; funext i
    simp only [cut, Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne, Pi.sub_apply]
    split_ifs with h1 h2 h3 <;> first | rfl | omega
end MoulinHelped.Witness.More
