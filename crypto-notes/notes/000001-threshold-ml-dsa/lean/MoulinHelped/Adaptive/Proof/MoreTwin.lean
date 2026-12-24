import MoulinHelped.Adaptive.Proof.MoreSettle
/-! # A run after the commit point goes on until it sends or ends: both sides -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {Sx : ℕ → ℕ → Prop} {ω ω' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {c no : ℕ} {a a' : OnlineRun G} {v : OutputShares} {lev : ℕ → ℕ} {r : Response G} {e : ℕ → Party G → OutputShares}
  {I : SessionId G × (Party G → OutputShares)} {i : Party G}

/-- The left run from the right one. -/
def liftRun (e : ℕ → Party G → OutputShares) (b : OnlineRun G) : OnlineRun G := { b with own := (b.own.1, b.own.2 + e b.own.1 b.party) }
theorem lifted_runs : (lifted e s).runs = s.runs.map (liftRun e) := rfl
theorem lifted_get (h : s.runs[c]? = some a) : (lifted e s).runs[c]? = some (liftRun e a) := by
  rw [lifted_runs, List.getElem?_map, h]; rfl
theorem Ends.back (h : Ends g Sx tot w n₁ l₁) (later : Later g Sx w n l n₁ l₁) : Ends g Sx tot w n l := fun no I hI y hy => by
  obtain ⟨y₁, hy₁, -, own, -, hid⟩ := later.moved no I hI y hy
  obtain ⟨h₁, h₂, h₃⟩ := h no I hI y₁ hy₁
  have := (h₁.mono (later.rises.lows (List.getElem?_eq_some_iff.1 hI).1)).add (hid.mono (lows_high _))
  exact ⟨by rwa [sub_add_sub_cancel] at this, own.1 ▸ h₂, h₃⟩
theorem masked_zero : masked 0 = 0 := by
  have (m : ℕ × ℕ) : cut m (0 : Vals) = 0 := by funext k; simp [cut]
  simp [masked, this]
theorem cut_wideOf (v : Fin 1301 → ℤ) : cut (1301, 1301) (wideOf v) = wideOf v := by
  funext k
  by_cases h : k < 1301
  · simp only [cut, if_pos h]
  · simp [cut, wideOf, nth, h]
theorem veiled_gap (h : Ends g Sx tot w n l) (hI : w.committed[no]? = some I) (i : Party G) :
    Veiled g I.1.1.afterCommit (lows Sx l I.1.1.afterCommit no) (gap P j ω' tot w n no i) := by
  letI := Bad.of P
  rw [lows_after, Veiled, mat_after, Task.after_new, Task.after_tries]
  have nil : cut (1301, 1301) (0 : Vals) = 0 := (cutL _).map_zero
  rcases hy : n.moved[no]? with _ | y
  · exact ⟨0, 0, 0, .zero, fun _ => rfl, nil, fun _ => rfl, by simp [gap, hI, hy, masked_zero]⟩
  obtain ⟨hid, own, dep⟩ := h no I hI y hy
  have sub {a b : Vals} (ha : cut (1301, 1301) a = a) (hb : cut (1301, 1301) b = b) : cut (1301, 1301) (a - b) = a - b := by
    rw [← cutL_apply, map_sub, cutL_apply, cutL_apply, ha, hb]
  obtain ⟨u, hu, short, e⟩ : ∃ u, (I.1.1.receivers ≠ ∅ → u = 0) ∧ cut (1301, 1301) u = u ∧ role P j I.1.1 y.own (ω' y.k) i = masked u := by
    unfold role
    by_cases c : I.1.1.receivers = ∅ ∧ I.1.1.attempts = 0 ∧ I.1.1.IsLeader j
    · rw [if_pos c]
      rcases (I.1.1.holders \ insert j P).min with _ | h
      · exact ⟨0, fun _ => rfl, nil, masked_zero.symm⟩
      · simp only [Option.elim]
        split_ifs
        exacts [⟨_, fun k => absurd c.1 k, sub (cut_wideOf _) own, rfl⟩, ⟨_, fun k => absurd c.1 k, sub own (cut_wideOf _), rfl⟩,
          ⟨0, fun _ => rfl, nil, masked_zero.symm⟩]
    · exact ⟨0, fun _ => rfl, nil, (if_neg c).trans masked_zero.symm⟩
  exact ⟨_, u, tot.dep no i, hid.smul _, hu, short, fun q => by rw [dep q]; rfl,
    by simp only [gap, hI, hy, Option.bind_some, Option.map_some, Option.getD_some, e]; rfl⟩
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

theorem ready_lift {b : Option ReadyBatch} (part : e a.own.1 a.party .part = 0) (h : ∀ pool, b = some pool →
    depositShare a.transcript.task a.party pool (a.own.2 + e a.own.1 a.party) = depositShare a.transcript.task a.party pool a.own.2) :
    (liftRun e a).ready b = liftRun e (a.ready b) ∧ (liftRun e a).deposit b = a.deposit b := by
  cases b with
  | none => exact ⟨rfl, rfl⟩
  | some pool =>
    have := h pool rfl
    refine ⟨?_, ?_⟩
    · simp only [OnlineRun.ready, liftRun, Option.elim, this]
      congr 2
      funext x
      by_cases q : x = .part
      · subst q; rw [Pi.add_apply, update_self, update_self, part, add_zero]
      · rw [Pi.add_apply, update_of_ne q, update_of_ne q, Pi.add_apply]
    · simp only [OnlineRun.deposit, OnlineRun.ready, liftRun, Option.elim, update_self, this]
variable (g P j tot) in
/-- The change of pads keeps the share of the deposit of each holder, once a batch is ready in s at a party outside P. -/
def Covers (w : World G) (n : Notes G) (s : State G) : Prop := ∀ no : ℕ, ∀ I ∈ w.committed[no]?, ∀ y ∈ n.moved[no]?, ∀ i ∈ I.1.1.holders,
  (i ∉ P → ∃ b ∈ s.runs, b.party ∉ P ∧ b.own.1 = no ∧ Loaded b) → ∀ (p : ReadyBatch) (o : OutputShares), p.A = mat g I.1.1 →
    (Patched j I.1.1 → i ∉ P → o .macKeys = tot.mac no i) →
      depositShare I.1.1.afterCommit i p (o + (zeroOn P I.1.1.committee i - zeroOn (insert j P) I.1.1.committee i) • (tot no - y.first) +
        Pi.single .pad (tot.dep no i)) = depositShare I.1.1.afterCommit i p o
theorem settle_twin (fit : G.Fit) (p : PostCommit G (Option ReadyBatch)) (moved : n'.moved = n.moved) (ends : Ends g Sx tot w n₁ l₁) :
    ∀ {s' : State G} {τ : Calls}, Mid g P j Sx ω w (lifted (gap P j ω' tot w n) s') n l → s'.runs[c]? = some a →
    lev ≤ lows Sx l a.transcript.task a.own.1 → Clear g Sx w a p lev →
    (∀ pool, Closes pool p → pool.A = mat g a.transcript.task → (∃ b ∈ s₁.runs, b.party = a.party ∧ b.own.1 = a.own.1 ∧ Loaded b) →
      depositShare a.transcript.task a.party pool (a.own.2 + gap P j ω' tot w n a.own.1 a.party) = depositShare a.transcript.task a.party pool a.own.2) →
    Goes (box G g) (State.settle (Sim.hooksAt (insert j P)) c p (lifted (gap P j ω' tot w n) s') n) l τ ((r, s₁), n₁) l₁ →
    ∃ s₁', Goes (box G g) (State.settle (Sim.hooksAt P) c p s' n') l τ ((r, s₁'), { n' with moved := n₁.moved }) l₁ ∧
      s₁ = lifted (gap P j ω' tot w n₁) s₁' := by
  induction p with
  | done b =>
    intro s' τ h ha le safe cover go
    have hl := lifted_get (e := gap P j ω' tot w n) ha
    obtain ⟨rfl, e, rfl⟩ := goes_pure.1 go
    rw [List.modify_eq_set_getElem?, hl] at e
    cases e
    obtain ⟨I, hI, -⟩ := (h.live _ (List.mem_of_getElem? hl)).home
    have part := (veiled_gap (P := P) (j := j) (ω' := ω') ends hI a.party).plain 0 (x := .part) nofun nofun nofun nofun
    rw [zero_add] at part
    obtain ⟨e₁, e₂⟩ := ready_lift (e := gap P j ω' tot w n) (a := a) (b := b) part fun pool q => cover pool q (safe pool q).1
      ⟨_, List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hl).1), rfl, rfl, pool, by rw [q]; rfl⟩
    refine ⟨{ s' with runs := s'.runs.set c (a.ready b) }, goes_pure.2 ⟨rfl, ?_, rfl⟩, ?_⟩
    · rw [List.modify_eq_set_getElem?, ha, ← moved]
      exact congrArg (fun x => ((x, _), _)) e₂
    · simp only [lifted, List.map_set]
      exact congrArg (fun x => ({ s' with runs := List.set _ c x } : State G)) e₁
  | fail =>
    intro s' τ h ha le safe _ go
    obtain ⟨rfl, e, rfl⟩ := goes_pure.1 go
    cases e
    exact ⟨_, goes_pure.2 ⟨rfl, by rw [← moved], rfl⟩, rfl⟩
  | ask x k ih =>
    intro s' τ h ha le safe cover go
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
    obtain ⟨s₁', g₃, e⟩ := ih y ⟨h.tasks, h.fed, h.signer, by rw [lifted_runs, runs]; exact h.live⟩ (runs ▸ ha) le (safe.2 y fair)
      (fun pool q => cover pool ⟨y, q⟩) g₂
    exact ⟨s₁', by rw [settle_ask ha]; exact Goes.bind g₁ g₃, e⟩
  | send f k _ =>
    intro s' τ h ha le safe _ go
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
end MoulinHelped.Adaptive.More
