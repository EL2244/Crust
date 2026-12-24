import ExactSeeds.SlotRuns.Proof.SpeaksLook
import ExactSeeds.SlotRuns.Proof.SpeaksTied
/-! The act of sending. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine Setup

namespace Setup
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st : X.St} {i : X.G.H} {n : ℕ} {v : X.G.Sight}
/-- The memory after the message. -/
abbrev spoke (m : X.Mem) (i : X.G.H) (n : ℕ) (v : X.G.Sight) : X.Mem := m.put i n (if v.Goes X.t then some (true, v) else none)
theorem truth_masked (s : Protocol.Answer X.ρ) (d : X.G.One) {y : X.G.Spot} (h : X.Masked y) : truth s d y = d y := by
  rcases y with ⟨_ | _ | _, y⟩ | _ | _
  · exact h.elim
  · cases y
    · cases s <;> rfl
    · exact h.elim
  · exact h.elim
  · cases s <;> rfl
  · cases s <;> rfl
theorem left_law (L : BoxLog X.G) (T : X.Tb) (last : Protocol.Answer X.ρ) :
    lawWith (beside (boxIdeal X.C) (ro X.G.uniform)) (speaks X.pk (X.boxed μ) m i n v last st) (L, T) =
      (unif X.G.Msg).bind fun d => (unif (X.G.H → X.G.Ver)).bind fun d' => (unif X.G.Packet).map fun d'' =>
        let s := L.message X.C v.g i (X.frame v) (X.own μ m st v i) d d' d''
        ((.sent s, spoke m i n v, st), { L with
          sent := update L.sent v.g (update (L.sent v.g) i (some (X.frame v, X.own μ m st v i, s)))
          foul := L.foul ∨ L.Fouls X.C (.send v.g i (X.frame v) (X.own μ m st v i)) }, T) := by
  simp only [speaks, boxed, box, lawWith_map, lawWith_call, beside, boxIdeal, PMF.map_bind, PMF.map_comp]
  rfl
theorem right_law (x : X.G.Log) (W : VaultLog X.G) (T : X.Tb) (last : Protocol.Answer X.ρ) {shown st'}
    (h : lawWith (beside (X.inner (vaultReal μ)) (ro X.G.uniform))
      (each X.G.most fun a => shows X.C X.t x v X.asks i last a) ((st, W), T) = .pure (shown, (st', W), T)) :
    lawWith (beside (X.inner (vaultReal μ)) (ro X.G.uniform)) (speaks X.pk X.revealer m i n v last x) ((st, W), T) =
      (unif X.G.Msg).bind fun d => (unif X.G.Msg).bind fun d' => (unif (X.G.H → X.G.Ver)).bind fun d'' =>
        (unif X.G.Packet).map fun d₃ =>
        let s := forms X.C X.A X.t m x v i (fun a => truth (shown a) fun y => if x.Ends X.C X.t v i a y ∧ X.Masked y then
          (if opens x v i a y then (X.showing ⟨m, v, opens x v i⟩ st').f a (μ.mask (v.seen a).tag X.G.plus) y else 0) else d a y)
          d' d'' d₃
        ((.sent s.1, spoke m i n v, s.2), (st', W.note (X.showing ⟨m, v, opens x v i⟩ st')), T) := by
  simp only [speaks, revealer, lawWith_map, lawWith_seq, h, PMF.pure_bind, lawWith_call, beside, Setup.inner, vaultReal,
    PMF.pure_map, lawWith_sample, PMF.bind_map, PMF.map_bind, lawWith_pure, comp_def]
  rfl
/-- The invariant after the message. -/
theorem inv_after {L T x st' W st₁} (R : Ready μ (pub ((m, st), L, T) ((m, x), (st', W), T)) st L x W i n v)
    (K : Looked μ (pub ((m, st), L, T) ((m, x), (st', W), T)) x i v st₁) {τ : X.G.Msg}
    (h : TrueAt μ (pub ((m, st), L, T) ((m, x), (st', W), T)) x i v τ) (d : X.G.Msg) (d' : X.G.H → X.G.Ver) (d'' : X.G.Packet) :
    Inv μ none ((spoke m i n v, st), boxAfter μ (pub ((m, st), L, T) ((m, x), (st', W), T)) L i v
        (L.message X.C v.g i (X.frame v) (X.own μ m st' v i) d d' d''), T)
      ((spoke m i n v, (forms X.C X.A X.t m x v i τ d d' d'').2), (st₁, W.note (X.showing ⟨m, v, opens x v i⟩ st₁)), T) := by
  have e (L' W') : pub (X := X) ((spoke m i n v, st), L', T) ((spoke m i n v, (forms X.C X.A X.t m x v i τ d d' d'').2), (st₁, W'), T) =
      (pub ((m, st), L, T) ((m, x), (st', W), T)).after i n v st₁ := by
    simp only [pub, Pub.after, forms, Pub.mk.injEq, true_and, and_true]
    funext g j
    by_cases a : g = v.g
    · subst a
      by_cases b : j = i <;> simp [b]
    · simp [a]
  have t := R.after K h d d' d''
  rw [← R.message h d d' d''] at t
  exact ⟨rfl, rfl, (e _ _).symm ▸ R.order.after K.same K.reach, (e _ _).symm ▸ t⟩
end Setup

theorem speaksKeeps : Speaks := by
  intro X μ m st L T x st' W i n v last last' I hl
  have R : Ready μ (pub ((m, st), L, T) ((m, x), (st', W), T)) st L x W i n v := ⟨I.order, I.tied, fun _ _ => Iff.rfl⟩
  obtain ⟨shown, st₁, K, tr, law⟩ := R.looks hl
  have e₀ : X.own μ m st v i = X.own μ m st' v i := by
    have : st.values = st'.values := congrArg (·.values) I.tied.same
    simp only [own, points, this]
  have e₁ : X.vals μ m st₁ = X.vals μ m st' := by
    have : st₁.values = st'.values := congrArg (·.values) K.same
    simp only [vals, this]
  rw [left_law, right_law (st := st') x W T last' (law W T), e₀]
  intro F F' _ h
  rw [one_mul, add_zero, ← mean_const (unif X.G.Msg) (mean _ F)]
  simp only [mean_bind, mean_map]
  refine mean_mono _ fun d _ => mean_mono _ fun d' _ => mean_mono _ fun d'' _ => mean_mono _ fun d₃ _ => h _ _ ?_
  have tτ : TrueAt μ (pub ((m, st), L, T) ((m, x), (st', W), T)) x i v fun a => truth (shown a) fun y => if x.Ends X.C X.t v i a y ∧ X.Masked y then
      (if opens x v i a y then (X.showing ⟨m, v, opens x v i⟩ st₁).f a (μ.mask (v.seen a).tag X.G.plus) y else 0) else d a y := by
    intro a y e
    by_cases k : X.Masked y
    · have o : opens x v i a y := ⟨e, k⟩
      simp only [truth_masked _ _ k, if_pos o, if_pos (And.intro e k), showing_real, e₁]
      rfl
    · exact tr a y _ e k
  exact ⟨congrArg Answer.sent (R.message tτ d' d'' d₃), inv_after R K tτ d' d'' d₃⟩
end ExactSeeds.SlotRuns.Proof
