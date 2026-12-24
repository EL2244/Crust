import MoulinMajority.Adaptive.Proof.MoreSettle
/-! # A run after the commit point goes on until it sends or ends: both sides -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {ω ω' : ℕ → Coins G} {tot : ℕ → OutputShares}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {c no : ℕ} {a a' : OnlineRun G} {v : OutputShares} {lev : ℕ → ℕ} {r : Response G} {e : ℕ → Party G → OutputShares}
  {I : SessionId G × (Party G → OutputShares)} {i : Party G}

/-- The left run from the right one. -/
def liftRun (e : ℕ → Party G → OutputShares) (b : OnlineRun G) : OnlineRun G := { b with own := (b.own.1, b.own.2 + e b.own.1 b.party) }
theorem lifted_runs : (lifted e s).runs = s.runs.map (liftRun e) := rfl
theorem lifted_get (h : s.runs[c]? = some a) : (lifted e s).runs[c]? = some (liftRun e a) := by
  rw [lifted_runs, List.getElem?_map, h]; rfl
theorem Ends.back (h : Ends g tot w n₁ l₁) (later : Later g w n l n₁ l₁) : Ends g tot w n l := fun no I hI y hy => by
  obtain ⟨y₁, hy₁, -, -, hid⟩ := later.moved no I hI y hy
  have := ((h no I hI y₁ hy₁).mono (later.rises.levels (List.getElem?_eq_some_iff.1 hI).1)).add hid
  rwa [sub_add_sub_cancel] at this
theorem masked_zero : masked 0 = 0 := by
  have (m : ℕ × ℕ) : cut m (0 : Vals) = 0 := by funext k; simp [cut]
  simp [masked, this]
theorem veiled_gap (h : Ends g tot w n l) (hI : w.committed[no]? = some I) (i : Party G) :
    Veiled g I.1.1.afterCommit (levels l I.1.1.afterCommit no) (gap P j ω' tot w n no i) := by
  letI := Bad.of P
  rw [levels_after, Veiled, mat_after, Task.after_new]
  rcases hy : n.moved[no]? with _ | y
  · exact ⟨0, 0, .zero, fun _ => rfl, by simp [gap, hI, hy, masked_zero]⟩
  obtain ⟨u, hu, e⟩ : ∃ u, (I.1.1.receivers ≠ ∅ → u = 0) ∧ role P j I.1.1 y.own (ω' y.k) i = masked u := by
    unfold role
    by_cases c : I.1.1.receivers = ∅ ∧ I.1.1.attempts = 0 ∧ I.1.1.IsLeader j
    · rw [if_pos c]
      rcases (I.1.1.parties \ insert j P).min with _ | h
      · exact ⟨0, fun _ => rfl, masked_zero.symm⟩
      · simp only [Option.elim]
        split_ifs
        exacts [⟨_, fun k => absurd c.1 k, rfl⟩, ⟨_, fun k => absurd c.1 k, rfl⟩, ⟨0, fun _ => rfl, masked_zero.symm⟩]
    · exact ⟨0, fun _ => rfl, (if_neg c).trans masked_zero.symm⟩
  exact ⟨_, u, (h no I hI y hy).smul _, hu, by simp only [gap, hI, hy, Option.bind_some, Option.map_some, Option.getD_some, e]; rfl⟩
theorem gap_noted (hI : w.committed[no]? = some I) (has : no < n.moved.length) (m : ℕ) (i : Party G) :
    gap P j ω' tot w n m i + (if m = no then zeroOn (insert j P) I.1.1.committee i • v else 0) =
      (if m = no then zeroOn P I.1.1.committee i • v else 0) + gap P j ω' tot w (noted no v n) m i := by
  by_cases e : m = no
  · subst e
    obtain ⟨y, hy⟩ : ∃ y, n.moved[m]? = some y := ⟨_, List.getElem?_eq_getElem has⟩
    simp only [gap, noted_get, hI, hy, Option.bind_some, Option.map_some, Option.getD_some, if_true, sub_smul, smul_sub, smul_add]
    abel
  · simp only [gap, noted_get, if_neg e, if_neg (Ne.symm e), add_zero, zero_add, Option.map_id']
theorem pushRun_lift (hI : w.committed[no]? = some I) (has : no < n.moved.length) (b : OnlineRun G) :
    pushRun (insert j P) I.1.1.committee no v (liftRun (gap P j ω' tot w n) b) =
      liftRun (gap P j ω' tot w (noted no v n)) (pushRun P I.1.1.committee no v b) := by
  simp only [pushRun_eq, liftRun, add_assoc, gap_noted hI has]
theorem serve_lift {x : Ask} (h : ∀ key share, x = .store key share → share (a.own.2 + e a.own.1 a.party) = share a.own.2) :
    (lifted e s).serve (liftRun e a) x = (fun y => (y.1, lifted e y.2)) <$> s.serve a x := by
  cases x with
  | store key share => simp only [State.serve, liftRun, h key share rfl, map_pure]; rfl
  | report key => rfl
  | spend => simp only [State.serve, Functor.map_map]; rfl
  | _ => simp only [State.serve, Functor.map_map]

theorem settle_twin (fit : G.Fit) (p : PostCommit G (Option ReadyBatch)) (moved : n'.moved = n.moved) (ends : Ends g tot w n₁ l₁) :
    ∀ {s' : State G} {τ : Calls}, Mid g P j ω w (lifted (gap P j ω' tot w n) s') n l → s'.runs[c]? = some a →
    lev ≤ levels l a.transcript.task a.own.1 → Safe g a.transcript.task (Told w a.own.1) p a.transcript.past lev →
    Goes (box G g) (State.settle (Sim.hooksAt (insert j P)) c p (lifted (gap P j ω' tot w n) s') n) l τ ((r, s₁), n₁) l₁ →
    ∃ s₁', Goes (box G g) (State.settle (Sim.hooksAt P) c p s' n') l τ ((r, s₁'), { n' with moved := n₁.moved }) l₁ ∧
      s₁ = lifted (gap P j ω' tot w n₁) s₁' := by
  induction p with
  | done b =>
    intro s' τ h ha le safe go
    obtain ⟨rfl, e, rfl⟩ := goes_pure.1 go
    cases e
    refine ⟨_, goes_pure.2 ⟨rfl, by rw [← moved], rfl⟩, ?_⟩
    simp only [lifted, List.modify_eq_set_getElem?, List.getElem?_map, ha, Option.map_some, Option.map_eq_map, Option.getD_some, List.map_set]
  | fail =>
    intro s' τ h ha le safe go
    obtain ⟨rfl, e, rfl⟩ := goes_pure.1 go
    cases e
    exact ⟨_, goes_pure.2 ⟨rfl, by rw [← moved], rfl⟩, rfl⟩
  | ask x k ih =>
    intro s' τ h ha le safe go
    have hl := lifted_get (e := gap P j ω' tot w n) ha
    have now := ends.back (settle_mid (a := liftRun _ a) fit _ h hl le safe go).2
    obtain ⟨I, hI, et, -⟩ := (h.live _ (List.mem_of_getElem? hl)).home
    change a.transcript.task = _ at et
    have veil := (et ▸ veiled_gap (P := P) (j := j) (ω' := ω') now hI a.party).mono le
    rw [settle_ask hl, serve_lift fun key share e => safe.1 key share e _ _ veil, goes_bind] at go
    obtain ⟨τ₁, τ₂, y, l₂, rfl, g₁, g₂⟩ := go
    rw [viaIdeal, Common.via_map, goes_map] at g₁
    obtain ⟨⟨y, s₂⟩, g₁, rfl⟩ := g₁
    obtain ⟨rfl, fair, runs⟩ := Goes.serve g₁
    obtain ⟨s₁', g₃, e⟩ := ih y ⟨h.tasks, h.fed, h.signer, by rw [lifted_runs, runs]; exact h.live⟩ (runs ▸ ha) le (safe.2 y fair) g₂
    exact ⟨s₁', by rw [settle_ask ha]; exact Goes.bind g₁ g₃, e⟩
  | send f k _ =>
    intro s' τ h ha le safe go
    have hl := lifted_get (e := gap P j ω' tot w n) ha
    have live := h.live _ (List.mem_of_getElem? hl)
    have has : a.own.1 < n.moved.length := h.fed.length ▸ live.lt
    obtain ⟨I, hI, et, -⟩ := live.home
    change a.transcript.task = _ at et
    change w.committed[a.own.1]? = some I at hI
    rw [settle_send hl, goes_map] at go
    obtain ⟨v, go, e⟩ := go
    obtain ⟨-, -, rise⟩ := h.pull fit (List.mem_of_getElem? hl) go safe.1
    have ρ : a.transcript.task.committee = I.1.1.committee := by letI := Bad.of P; rw [et, Task.after_home]
    simp only [Prod.mk.injEq] at e
    obtain ⟨e, rfl⟩ := e
    change _ = (pushed _ a.transcript.task.committee a.own.1 v _).sends c (pushRun _ a.transcript.task.committee a.own.1 v _) f k at e
    have veil := (et ▸ veiled_gap (P := P) (j := j) (ω' := ω') ends hI a.party).mono (rise lev le)
    have body : f.body (liftRun (gap P j ω' tot w (noted a.own.1 v n)) (pushRun P I.1.1.committee a.own.1 v a)).own.2 =
        f.body (pushRun P I.1.1.committee a.own.1 v a).own.2 := by
      rw [pushRun_eq]; exact safe.2.1 _ _ veil
    rw [pull_congr (a := a) (a' := liftRun _ a) rfl rfl, ← moved] at go
    refine ⟨((pushed P I.1.1.committee a.own.1 v s').sends c (pushRun P I.1.1.committee a.own.1 v a) f k).2, ?_, ?_⟩
    · rw [settle_send ha, goes_map]
      refine ⟨v, go, ?_⟩
      rw [ρ, pushRun_lift hI has] at e
      simp only [ρ, Prod.mk.injEq, noted, moved]
      refine ⟨Prod.ext ((congrArg Prod.fst e).trans ?_) rfl, rfl⟩
      simp only [State.sends, body]
    · rw [ρ, pushRun_lift hI has] at e
      refine (congrArg Prod.snd e).trans ?_
      simp only [State.sends, body, lifted, pushed_runs, List.map_set, List.map_map, Function.comp_def]
      congr 1
      congr 1
      exact List.map_congr_left fun b _ => pushRun_lift hI has b
end MoulinMajority.Adaptive.More
