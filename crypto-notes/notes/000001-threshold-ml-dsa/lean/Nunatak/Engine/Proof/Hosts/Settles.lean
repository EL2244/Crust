import Nunatak.Engine.Proof.Hosts.OfHook
/-! # The ways of joining signing give one index for each fresh nonce

The real game's way of joining signing (`records`, in the hook with random seeds) and every framed kernel give, at a state
whose names and runs hold and where a named batch is ready, one index in signing for each fresh nonce of the batch. So the
engine over these hooks keeps the structural invariant. -/
noncomputable section
namespace Nunatak.Engine
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Hosts

section Settles
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

theorem RState.Runs.eq_of {c : Corruption} {z : RState F M} (hR : z.Runs c) {r₁ r₂ : Run F M} (h₁ : r₁ ∈ z.runs)
    (h₂ : r₂ ∈ z.runs) (hme : r₁.me = r₂.me) {sd : Sid} (hs₁ : r₁.sid = some sd) (hs₂ : r₂.sid = some sd) : r₁ = r₂ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h₁
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 h₂
  have := hR.one i j hi hj sd hs₁ hs₂ hme
  subst this; rfl

/-- At a ready named batch whose names and runs hold, `records` finds a done honest run and gives one index for each fresh
nonce. -/
theorem records_length [EarlyRule] (c : Corruption) (a : Rho × Mat) (piece : Party → ModPair)
    (seedP : Piece → Sid → Seed F M) (rq : Request) (sd : Sid) (z : RState F M) (st : Protocol.State M) (hN : z.Names)
    (hR : z.Runs c) (hmem : (rq, sd) ∈ z.names) (hrd : z.ready c rq sd) :
    (records c a piece seedP rq sd z st).2.length = rq.plan.fresh := by
  obtain ⟨-, ⟨r0, hr0, hs0, hd0⟩, -⟩ := hrd
  obtain ⟨rq0, e0, n0⟩ := hN.runs r0 hr0 sd hs0
  have := hN.one _ n0 _ hmem rfl; simp only at this; subst this
  obtain ⟨hplan, -⟩ := Run.request_some e0
  obtain ⟨hparty, hhon, -⟩ := hR.honest r0 hr0
  have hfind : (z.runs.find? fun r => decide (r.me = r0.me ∧ r.sid = some sd ∧
      r.party = rq0.plan.roles (roleOf r0.me))) = some r0 := by
    have hne : (z.runs.find? fun r => decide (r.me = r0.me ∧ r.sid = some sd ∧
        r.party = rq0.plan.roles (roleOf r0.me))) ≠ none := by
      rw [Ne, List.find?_eq_none]
      intro hall
      exact hall r0 hr0 (by simp [hs0, hparty, hplan])
    obtain ⟨r1, h1⟩ := Option.ne_none_iff_exists'.1 hne
    have hp := List.find?_some h1
    simp only [decide_eq_true_eq] at hp
    rw [h1, hR.eq_of (List.mem_of_find?_eq_some h1) hr0 hp.1 hp.2.1 hs0]
  have hsome : (Option.filter (fun r => decide (¬ c.At rq0.plan.roles (roleOf r0.me) ∧ r.done = true))
      (z.runs.find? fun r => decide (r.me = r0.me ∧ r.sid = some sd ∧ r.party = rq0.plan.roles (roleOf r0.me)))) =
      some r0 := by
    rw [hfind]; simp [hhon, hplan, hd0]
  unfold records
  dsimp only
  split
  · rename_i heq
    exfalso
    have h01 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
    rcases h01 r0.me with hm | hm <;> rw [hm] at hsome
    · rw [hsome] at heq; simp at heq
    · cases h0 : Option.filter (fun r => decide (¬c.At rq0.plan.roles (roleOf 0) ∧ r.done = true))
        (z.runs.find? fun r => decide (r.me = 0 ∧ r.sid = some sd ∧ r.party = rq0.plan.roles (roleOf 0))) with
      | none => rw [h0] at heq; simp only [Option.orElse] at heq; rw [hsome] at heq; simp at heq
      | some x => rw [h0] at heq; simp at heq
  · simp
/-- The hook with random seeds gives one index for each fresh nonce. -/
theorem settles_random [EarlyRule] (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
    (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey) :
    Settles (W := W) c (Hook.random W c a s piece Fpr key).settle :=
  fun seed rq sd z st hN hR hm _ hrd => records_length c a piece seed rq sd z st.proto hN hR hm hrd

/-- Every framed kernel gives one index for each fresh nonce. -/
theorem settles_framed (W : World) (c : Corruption) (A : Mat) (piece : Party → ModPair) (κ : FieldKernel F M) :
    Settles (W := W) c (framed c A piece W κ) :=
  fun seed rq sd z st _ _ _ _ _ => leaves_bind_all _ fun ω => leaves_pure (by simp [ideal])

/-- **The engine over the hook with random seeds keeps the structural invariant** on live results, and only adds slips. -/
theorem random_good [EarlyRule] (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece pc : Party → ModPair)
    (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey) (φ : Kernel W F M) (hφ : Settles (W := W) c φ)
    (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) (z : RState F M) (st : RandState F M) (hz : z.Good c) :
    Leaves (fun r => r.2.1.Live → r.2.1.Good c)
      (engineWith c (Ops.ofHook { Hook.random W c a s piece Fpr key with settle := φ } a.2 c pc) x (z, st)) := by
  rw [← engine_eq_engineWith]; exact engine_good _ _ c pc hφ x z st hz
end Settles
end Nunatak.Engine
