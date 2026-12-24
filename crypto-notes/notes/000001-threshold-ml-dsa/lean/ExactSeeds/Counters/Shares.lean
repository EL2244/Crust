import ExactSeeds.Shares.Proof.HonestCourseRounds
import ExactSeeds.Shares.Statement.Completes
import ExactSeeds.Joined.Statement.Turns
import ExactSeeds.Joined.Statement.Carries
/-! # The count of rounds in the honest coordinators on shares

The coordinators allow `8 + k (levels + 7)` rounds for `k` attempts. Since the schedule ends sooner for every answer of the parties
and of the chain, any larger count gives the same program. -/
noncomputable section
namespace ExactSeeds.Shares.Counters
open Classical Finset Function Common Engine
open ExactSeeds.Proof (chalOf challenges_eq step_top step_at' step_early Late)
open ExactSeeds.Shares.Proof.Sched (skipOf lastOf skip_skip)
open ExactSeeds.Shares.Proof.Course (ticks ticks_append blocks_le head_le)

variable {Γ : Profile} {G : Engine Γ} (H : Bytes → Out) (pk : Online.Key)
/-- The view after the reply `e`, with the challenges that the coordinator computes. -/
def after (u : G.Sight) (e : G.Msg) (y : G.Dg × G.Coins) : G.Sight :=
  u.next pk.2 e (chalOf Γ H pk u.req (u.view ++ [u.said pk.2 e]).head?) y
/-- The rounds that a coordinator allows. -/
def allowed (u : G.Sight) : ℕ := 8 + u.req.attempts.length * (G.levels u.one + 7)
/-- What each view of a run keeps, whatever the replies. -/
structure Kept (u : G.Sight) : Prop where
  chal : u.view ≠ [] → ∀ a, (u.seen a).c = (chalOf Γ H pk u.req u.view.head? a).2
  skips : skipOf Γ (u.step pk.2) = []
  sub : u.sub ≤ lastOf G u.one (u.step pk.2)
  round : u.round ≤ u.view.length + min 2 (u.view.length / 2) + G.levels u.one * ticks u.view + u.sub
  within : u.round < allowed u
variable {H pk} {u : G.Sight} {e : G.Msg} {y : G.Dg × G.Coins}

def stepOn (pk : Online.Key) (v : G.Sight) (w : List Reply) : Step := step Γ v.req (fun a => scale (v.seen a).c (low pk.2)) w
theorem after_view : (after H pk u e y).view = (if u.Ends pk.2 then u.view ++ [u.said pk.2 e] else u.view) ++
    skipOf Γ (stepOn pk (after H pk u e y) (if u.Ends pk.2 then u.view ++ [u.said pk.2 e] else u.view)) := rfl
theorem ends_iff (l : u.sub ≤ lastOf G u.one (u.step pk.2)) : u.Ends pk.2 ↔ u.sub = lastOf G u.one (u.step pk.2) := by
  unfold Sight.Ends
  generalize u.step pk.2 = s at l
  cases s <;> simp only [lastOf] at l ⊢ <;> try (simp; omega)
  cases h : Γ.fast <;> simp [h] at l ⊢
  exact l
theorem ends_nil (h : u.view = []) : u.Ends pk.2 := by
  unfold Sight.Ends; rw [show u.step pk.2 = .top from step_top.2 h]; trivial
theorem stays (h : Kept H pk u) (n : ¬ u.Ends pk.2) :
    (after H pk u e y).view = u.view ∧ (after H pk u e y).step pk.2 = u.step pk.2 := by
  have ne : u.view ≠ [] := fun z => n (ends_nil z)
  have s : stepOn pk (after H pk u e y) u.view = u.step pk.2 := by
    change step Γ u.req (fun a => scale (chalOf Γ H pk u.req (u.view ++ [u.said pk.2 e]).head? a).2 (low pk.2)) u.view =
      step Γ u.req (fun a => scale (u.seen a).c (low pk.2)) u.view
    rw [List.head?_append_of_ne_nil _ ne]; simp only [h.chal ne]
  have v : (after H pk u e y).view = u.view := by rw [after_view, if_neg n, s, h.skips, List.append_nil]
  exact ⟨v, by rw [← s, ← v]; rfl⟩
theorem last_cases (h : Kept H pk u) (n : u.Ends pk.2) : u.sub = 0 ∨ (u.sub ≤ 1 ∧ (u.view.length = 1 ∨ u.view.length = 3)) ∨
    (u.sub = G.levels u.one ∧ ∀ e, u.said pk.2 e = .tick) := by
  have l := (ends_iff h.sub).1 n
  rcases s : u.step pk.2 with _ | side | _ | ⟨a, g⟩ | _ | _ | _ | _ | _ <;> rw [s] at l <;> try exact .inl l
  · refine .inr (.inl ⟨by rw [l, lastOf]; split <;> omega, ?_⟩)
    rcases step_early (s := .shift side) s id with s | ⟨v, s⟩ | ⟨_, v, s⟩ | ⟨_, _, v, s⟩ | ⟨_, _, _, v, -, s⟩ | ⟨_, _, _, _, v, -, s⟩ <;>
      simp_all
  · exact .inr (.inr ⟨l, fun e => by unfold Sight.said; rw [s]⟩)
/-- A view after which the run goes on leaves two of the allowed rounds. -/
theorem round_lt (h : Kept H pk u) (g : u.Goes pk.2) : u.round + 1 < allowed u := by
  have R := h.round
  have S := h.sub
  unfold allowed
  by_cases l : Late (u.step pk.2)
  · obtain ⟨base, hd, w1, a, i, e, ⟨x, φ, x', φ', bs, rfl, hb, hk, -⟩, K⟩ := step_at' (s := u.step pk.2) rfl l
    obtain ⟨b1, b2⟩ := blocks_le hb
    obtain ⟨h1, h2, h3⟩ := head_le K g.2
    have i1 := (List.getElem?_eq_some_iff.1 hk).1
    have i2 : (unmarked u.req [φ, φ']).length ≤ u.req.attempts.length := by
      simpa [unmarked] using List.length_filter_le _ (List.range u.req.attempts.length)
    have e1 : u.view.length = 5 + bs.length + hd.length := by rw [e]; simp; omega
    have e2 : ticks u.view = ticks bs + ticks hd := by rw [e, ticks_append]; simp [ticks]
    have e3 : G.levels u.one * ticks hd + u.sub ≤ G.levels u.one := by
      by_cases c : ∃ a g, u.step pk.2 = .levels a g
      · obtain ⟨a, g, c'⟩ := id c
        rw [h3 c, show ticks [] = 0 from rfl]
        simpa [c', lastOf] using S
      · have : u.sub = 0 := by
          generalize u.step pk.2 = s at l c S
          cases s <;> simp_all [lastOf, Late]
        simpa [this] using Nat.mul_le_mul_left (G.levels u.one) h2
    have e4 := Nat.mul_le_mul_left (G.levels u.one) b2
    have e5 := Nat.mul_le_mul_right (G.levels u.one + 7) (show i + 1 ≤ u.req.attempts.length by omega)
    rw [e2, mul_add] at R
    nlinarith [min_le_left 2 (u.view.length / 2)]
  · have key : u.view.length + u.sub ≤ 4 ∧ ticks u.view = 0 := by
      rcases step_early (s := u.step pk.2) rfl l with s | ⟨v, s⟩ | ⟨_, v, s⟩ | ⟨_, _, v, s⟩ | ⟨_, _, _, v, -, s⟩ | ⟨_, _, _, _, v, -, s⟩
      · exact absurd s g.1
      all_goals
        rw [s] at S
        simp only [lastOf] at S
        rw [v]
        refine ⟨?_, rfl⟩
        first | (simp; omega) | (split at S <;> simp <;> omega)
    rw [key.2] at R
    omega
theorem Kept.first (v : u.view = []) (s : u.sub = 0) (r : u.round = 0) : Kept H pk u :=
  ⟨fun n => absurd v n, by rw [show u.step pk.2 = .top from step_top.2 v]; rfl, by omega, by omega, by unfold allowed; omega⟩
theorem Kept.after (h : Kept H pk u) (g : u.Goes pk.2) : Kept H pk (after H pk u e y) := by
  have sub : (Counters.after H pk u e y).sub = if u.Ends pk.2 then 0 else u.sub + 1 := rfl
  have one : (Counters.after H pk u e y).one = u.one := rfl
  have rd : (Counters.after H pk u e y).round = u.round + 1 := rfl
  refine ⟨fun _ a => ?_, ?_, ?_, ?_, round_lt h g⟩
  · change (chalOf Γ H pk u.req (u.view ++ [u.said pk.2 e]).head? a).2 = (chalOf Γ H pk u.req _ a).2
    congr 2
    by_cases n : u.Ends pk.2
    · rw [after_view, if_pos n, List.head?_append_of_ne_nil (u.view ++ _) (by simp)]
    · rw [(stays h n).1, List.head?_append_of_ne_nil _ fun z => n (ends_nil z)]
  · change skipOf Γ (stepOn pk (Counters.after H pk u e y) (Counters.after H pk u e y).view) = []
    rw [after_view]; exact skip_skip
  · rw [sub]
    split_ifs with n
    · exact Nat.zero_le _
    · rw [(stays h n).2, one]
      have := (ends_iff h.sub).not.1 n
      have := h.sub
      omega
  · have ih := h.round
    rw [rd, sub, one]
    split_ifs with n
    · have l : u.view.length < (Counters.after H pk u e y).view.length := by rw [after_view, if_pos n]; simp
      have k : ticks u.view + ticks [u.said pk.2 e] ≤ ticks (Counters.after H pk u e y).view := by
        rw [after_view, if_pos n, ticks_append, ticks_append]; omega
      have k' := Nat.mul_le_mul_left (G.levels u.one) k
      rw [mul_add] at k'
      rcases last_cases h n with s | s | ⟨s, s'⟩
      · omega
      · omega
      · rw [s' e, show ticks [.tick] = 1 from rfl] at k'
        omega
    · rw [(stays h n).1]; omega
/-- A recursion on a count gives the same at two counts that reach the allowed rounds, if each of its steps ends or passes to a view
after a reply. -/
theorem same_of {α β : Type _} (f : ℕ → G.Sight → α → β)
    (hf : ∀ n m u x, (u.Goes pk.2 → ∀ e y x', f n (after H pk u e y) x' = f m (after H pk u e y) x') → f (n + 1) u x = f (m + 1) u x) :
    ∀ n m u x, Kept H pk u → allowed u ≤ u.round + n → allowed u ≤ u.round + m → f n u x = f m u x := by
  intro n
  induction n with
  | zero => intro m u x h a; have := h.within; omega
  | succ n ih =>
    intro m u x h a b
    have := h.within
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    refine hf n m u x fun g e y x' => ih m _ x' (h.after g) ?_ ?_
    · change allowed u ≤ u.round + 1 + n; omega
    · change allowed u ≤ u.round + 1 + m; omega
theorem goes_of (a : u.step pk.2 = .stop → False) (b : ∀ a, u.step pk.2 = .release a → False) : u.Goes pk.2 := ⟨a, b⟩
variable {ρ : Rule}
/-- **Runs on shares.** From a first view, each count of rounds from the allowed one on gives the same program. -/
theorem rounds_same (H : Bytes → Out) (E : Rho → Mat) (C : Finset G.H) (pk : Online.Key) (known : G.Streams) (points : G.H → G.Wires) (k : ℕ)
    (m : G.Mem ρ) (r : RunReq Γ.N) (g : G.Dg) (z : G.Sent) (n : ℕ) (l : 8 + r.attempts.length * (G.levels (m.first r g).one + 7) ≤ n) :
    (rounds H E C pk known points k (8 + r.attempts.length * (G.levels (m.first r g).one + 7)) (m.first r g) z : Driver H E G ρ _) = rounds H E C pk known points k n (m.first r g) z := by
  refine same_of (H := H) (pk := pk) (fun n u z => (rounds H E C pk known points k n u z : Driver H E G ρ _)) (fun n m u z h => ?_) _ _ _ _
    (.first rfl rfl rfl) (Nat.zero_add _).ge (by exact (Nat.zero_add n).symm ▸ l)
  simp only [rounds]
  split
  · rfl
  · rfl
  · simp only [challenges_eq Γ pk (fun _ => rfl), pure_bind]
    exact congrArg _ (funext fun o => congrArg _ (funext fun y => h (goes_of ‹_› ‹_›) _ y _))
/-- **Runs after a batch.** The same for the coordinator of one batch and one run. -/
theorem steps_same {J : Joined.Setup Γ G} (H : Bytes → Out) (pk : Online.Key)
    (m : G.Mem ρ) (r : RunReq Γ.N) (g : G.Dg) (z : G.Sent) (n : ℕ) (l : 8 + r.attempts.length * (G.levels (m.first r g).one + 7) ≤ n) :
    (Joined.Setup.steps H pk (8 + r.attempts.length * (G.levels (m.first r g).one + 7)) (m.first r g) z : J.Caller _) = Joined.Setup.steps H pk n (m.first r g) z := by
  refine same_of (H := H) (pk := pk) (fun n u z => (Joined.Setup.steps H pk n u z : J.Caller _)) (fun n m u z h => ?_) _ _ _ _
    (.first rfl rfl rfl) (Nat.zero_add _).ge (by exact (Nat.zero_add n).symm ▸ l)
  simp only [Joined.Setup.steps]
  split
  · rfl
  · rfl
  · simp only [challenges_eq Γ pk (fun _ => rfl), pure_bind]
    exact congrArg _ (funext fun o => congrArg _ (funext fun y => h (goes_of ‹_› ‹_›) _ y _))
/-- **Runs beside corrupt parties.** The same for the coordinator that runs the code of the corrupt parties. -/
theorem stepsBeside_same {J : Joined.Setup Γ G} (H : Bytes → Out) (C : Finset G.H) (pk : Online.Key) (x : J.Session) (book : G.H → J.Book)
    (m : G.Mem ρ) (r : RunReq Γ.N) (g : G.Dg) (z : G.Sent) (n : ℕ) (l : 8 + r.attempts.length * (G.levels (m.first r g).one + 7) ≤ n) :
    (x.stepsBeside H C pk book (8 + r.attempts.length * (G.levels (m.first r g).one + 7)) (m.first r g) z : J.Caller _) = x.stepsBeside H C pk book n (m.first r g) z := by
  refine same_of (H := H) (pk := pk) (fun n u z => (x.stepsBeside H C pk book n u z : J.Caller _)) (fun n m u z h => ?_) _ _ _ _
    (.first rfl rfl rfl) (Nat.zero_add _).ge (by exact (Nat.zero_add n).symm ▸ l)
  simp only [Joined.Setup.Session.stepsBeside]
  split
  · rfl
  · rfl
  · simp only [challenges_eq Γ pk (fun _ => rfl), pure_bind]
    exact congrArg _ (funext fun o => congrArg _ (funext fun y => h (goes_of ‹_› ‹_›) _ y _))
/-- **Runs in turn.** The same for each of the runs in turn. -/
theorem stepsTurn_same {J : Joined.Setup Γ G} (H : Bytes → Out) (C : Finset G.H) (pk : Online.Key) (x : J.Session) (book : G.H → J.Book) (k : ℕ)
    (m : G.Mem ρ) (r : RunReq Γ.N) (g : G.Dg) (z : G.Sent) (n : ℕ) (l : 8 + r.attempts.length * (G.levels (m.first r g).one + 7) ≤ n) :
    (x.stepsTurn H C pk book k (8 + r.attempts.length * (G.levels (m.first r g).one + 7)) (m.first r g) z : J.Caller _) = x.stepsTurn H C pk book k n (m.first r g) z := by
  refine same_of (H := H) (pk := pk) (fun n u z => (x.stepsTurn H C pk book k n u z : J.Caller _)) (fun n m u z h => ?_) _ _ _ _
    (.first rfl rfl rfl) (Nat.zero_add _).ge (by exact (Nat.zero_add n).symm ▸ l)
  simp only [Joined.Setup.Session.stepsTurn]
  split
  · rfl
  · rfl
  · simp only [challenges_eq Γ pk (fun _ => rfl), pure_bind]
    exact congrArg _ (funext fun o => congrArg _ (funext fun y => h (goes_of ‹_› ‹_›) _ y _))
/-- **Runs with a carried part.** The same for both runs of the coordinator that carries a part. -/
theorem stepsAt_same {J : Joined.Setup Γ G} (H : Bytes → Out) (pk : Online.Key) (k : ℕ)
    (m : G.Mem ρ) (r : RunReq Γ.N) (g : G.Dg) (z : G.Sent) (n : ℕ) (l : 8 + r.attempts.length * (G.levels (m.first r g).one + 7) ≤ n) :
    (Joined.Setup.stepsAt H pk k (8 + r.attempts.length * (G.levels (m.first r g).one + 7)) (m.first r g) z : J.Caller _) = Joined.Setup.stepsAt H pk k n (m.first r g) z := by
  refine same_of (H := H) (pk := pk) (fun n u z => (Joined.Setup.stepsAt H pk k n u z : J.Caller _)) (fun n m u z h => ?_) _ _ _ _
    (.first rfl rfl rfl) (Nat.zero_add _).ge (by exact (Nat.zero_add n).symm ▸ l)
  simp only [Joined.Setup.stepsAt]
  split
  · rfl
  · rfl
  · simp only [challenges_eq Γ pk (fun _ => rfl), pure_bind]
    exact congrArg _ (funext fun o => congrArg _ (funext fun y => h (goes_of ‹_› ‹_›) _ y _))
end ExactSeeds.Shares.Counters
