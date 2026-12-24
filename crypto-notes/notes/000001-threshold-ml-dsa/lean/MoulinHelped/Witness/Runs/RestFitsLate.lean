import MoulinHelped.Witness.Runs.LateRounds
import MoulinHelped.Witness.Runs.SignsBPath
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares)
  (no : Party G → ℕ) (D₀ : Transcript G) (q₀ : Party G → PostCommit G (Option ReadyBatch))

theorem logged_new (a : OnlineRun G) : ∀ (l : List Ask) (s : State G), ∀ x ∈ (logged s a l).stored,
    x ∈ s.stored ∨ ∃ key sh, Ask.store key sh ∈ l ∧ x = (a.party, key, sh a.own.2)
  | [], _, _, hx => .inl hx
  | y :: l, s, x, hx => by
    rcases logged_new a l (afterAsk s a y) x hx with h | ⟨key, sh, h, e⟩
    · cases y with
      | store key sh =>
        rcases List.mem_cons.1 h with h | h
        · exact .inr ⟨key, sh, List.mem_cons_self, h⟩
        · exact .inl h
      | _ => exact .inl h
    · exact .inr ⟨key, sh, List.mem_cons_of_mem _ h, e⟩

theorem pure_inj {α : Type} {a b : α} (h : (PMF.pure a : PMF α) = PMF.pure b) : a = b := by
  have : a ∈ (PMF.pure b : PMF α).support := by rw [← h]; exact (PMF.mem_support_pure_iff ..).2 rfl
  exact (PMF.mem_support_pure_iff ..).1 this

theorem settle_same_recs (s : State G) (c : ℕ) (a : OnlineRun G) (hc : s.runs[c]? = some a) (p : PostCommit G (Option ReadyBatch))
    (hp : ∀ x k, p ≠ .ask x k) {y : Response G × State G} (h : fixed g (State.settle realHooks c p s) = PMF.pure y) :
    y.2.stored = s.stored := by
  cases p with
  | send f k => rw [late_fly g s c a hc] at h; rw [← pure_inj h]
  | done b => rw [late_done] at h; rw [← pure_inj h]
  | fail => rw [← pure_inj (show PMF.pure (Response.quiet, s) = _ from h)]
  | ask x k => exact absurd rfl (hp x k)

def FromStores (s : State G) : Prop :=
  ∀ x ∈ s.stored, ∃ m sh, Ask.store x.2.1 sh ∈ (lateAt g t S own q₀ m x.1).1 ∧ x.2.2 = sh (own x.1)

theorem late_half_from (hC : G.corrupt = ∅) (d : Party G → ℕ) {N n : ℕ} (hn : n < N) (hcalm : LCalm g t S own q₀ N)
    {D' : Finset (Party G)} {s : State G} (hs : LHalf g t S own no D₀ q₀ d n D' s) {j : Party G} (hj : j ∈ S) (hjD : j ∉ D')
    {y : Response G × State G} (h : fixed g (State.answer realHooks (.next (d j) (lateView t S own (lq g t S own q₀ n)).broadcast
      ((lateView t S own (lq g t S own q₀ n)).priv j)) s) = PMF.pure y) (hf : FromStores g t S own q₀ s) :
    FromStores g t S own q₀ y.2 := by
  have hc := hs.runs j hj; rw [if_neg hjD] at hc
  obtain ⟨f, k, hfk, -, -⟩ := hcalm.fly n hn j hj
  have htake := late_take g t S own no D₀ q₀ hC hn hcalm d hs hj hfk
  rw [late_one g s (d j) _ hc _ _ htake] at h
  have hla : lateAt g t S own q₀ (n + 1) j = servedLog g (k (lateView t S own (lq g t S own q₀ n)).broadcast
      (lateGot t S own (lq g t S own q₀ n) j)) := by
    show (match (lateAt g t S own q₀ n j).2 with
      | .send _ k => servedLog g (k (lateView t S own fun i => (lateAt g t S own q₀ n i).2).broadcast
          (lateGot t S own (fun i => (lateAt g t S own q₀ n i).2) j))
      | p => ([], p)) = _
    rw [show (lateAt g t S own q₀ n j).2 = .send f k from hfk]; rfl
  rw [← hla] at h
  have hlt : d j < s.runs.length := by rcases List.getElem?_eq_some_iff.1 hc with ⟨h, -⟩; exact h
  obtain ⟨hseat, -, -⟩ := lrun_seat g t S own no D₀ q₀ n j
  have hown := lrun_own g t S own no D₀ q₀ hfk
  generalize ha : lateHeard (lrun g t S own no D₀ q₀ n j) (lateView t S own (lq g t S own q₀ n)).broadcast = a at h
  have hsa : a.party = j ∧ a.own = (no j, own j) := by subst ha; exact ⟨hseat, hown⟩
  have hr := settle_same_recs g _ (d j) a (by
    rw [(logged_runs { s with runs := s.runs.set (d j) a } a _).1]; simp [List.getElem?_set_self hlt]) _
    (hcalm.noask (n + 1) hn j hj) h
  intro x hx
  rw [hr] at hx
  rcases logged_new a _ _ x hx with hx | ⟨key, sh, hst, rfl⟩
  · exact hf x hx
  · rw [hsa.1, hsa.2]; exact ⟨n + 1, sh, hst, rfl⟩

theorem late_listF (hC : G.corrupt = ∅) (d : Party G → ℕ) (hdi : Set.InjOn d S) {N n : ℕ} (hn : n < N) (hcalm : LCalm g t S own q₀ N)
    (w : World G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (s : State G), l.Nodup →
    (∀ j ∈ l, j ∈ S ∧ j ∉ D') → LHalf g t S own no D₀ q₀ d n D' s → FromStores g t S own q₀ s →
    ∃ xs s', PathN g (w, (s, b)) xs (w, (s', b)) ∧ LHalf g t S own no D₀ q₀ d n (D' ∪ l.toFinset) s' ∧
      FromStores g t S own q₀ s'
  | [], D', s, _, _, hs, hf => ⟨[], s, PathN.nil g _, by simpa using hs, hf⟩
  | j :: l, D', s, hnd, hl, hs, hf => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨said, s₁, hfix, hs₁⟩ := late_half g t S own no D₀ q₀ hC d hdi hn hcalm hs hj hjD
    have hf₁ := late_half_from g t S own no D₀ q₀ hC d hn hcalm hs hj hjD hfix hf
    have hp₁ := PathN.single g (after_mem g w s b _ _ s₁ hfix)
    obtain ⟨xs, s', hp, hs', hf'⟩ := late_listF hC d hdi hn hcalm w b l (insert j D') s₁ (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hs₁ hf₁
    refine ⟨_ ++ xs, s', PathN.append g hp₁ hp, ?_, hf'⟩
    have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
    rwa [e]

theorem late_roundsF (hC : G.corrupt = ∅) (d : Party G → ℕ) (hdi : Set.InjOn d S) {N : ℕ} (hcalm : LCalm g t S own q₀ N)
    (w : World G) (b : Bool) : ∀ (k n : ℕ) (s : State G), n + k ≤ N → LHalf g t S own no D₀ q₀ d n ∅ s →
    FromStores g t S own q₀ s →
    ∃ xs s', PathN g (w, (s, b)) xs (w, (s', b)) ∧ LHalf g t S own no D₀ q₀ d (n + k) ∅ s' ∧ FromStores g t S own q₀ s'
  | 0, n, s, _, hs, hf => ⟨[], s, PathN.nil g _, hs, hf⟩
  | k + 1, n, s, hk, hs, hf => by
    obtain ⟨xs₁, s₁, hp₁, hs₁, hf₁⟩ := late_listF g t S own no D₀ q₀ hC d hdi (n := n) (by omega) hcalm w b
      (S.sort (· ≤ ·)) ∅ s (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hs hf
    have hs₁' := LHalf.next g t S own no D₀ q₀ (by simpa using hs₁)
    obtain ⟨xs, s', hp, hs', hf'⟩ := late_roundsF hC d hdi hcalm w b k (n + 1) s₁ (by omega) hs₁' hf₁
    exact ⟨_ ++ xs, s', PathN.append g hp₁ hp, by rwa [show n + (k + 1) = n + 1 + k by omega], hf'⟩
end MoulinHelped.Witness
