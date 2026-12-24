import Nunatak.Engine.Proof.Bound.Keeps
/-! # Runs keep their role and name

Every step keeps each run at its place, with its role and plan, its name once it has one, and a part taken or a failure once
it has one. -/
noncomputable section
namespace Nunatak.Engine.Bound
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine

variable {F : Field₂} {M : EtaMac}
/-- A run has taken its part or failed. -/
def settledPart (r : Run F M) : Prop := r.st.part.isSome ∨ r.st.failed = true
/-- A run is the same run later: its role, plan and own bytes, its name once it has one, and a part or a failure once it has one. -/
def SameRun (r r' : Run F M) : Prop :=
  r'.me = r.me ∧ r'.plan = r.plan ∧ r'.own = r.own ∧ (r.sid.isSome → r'.sid = r.sid ∧ r'.other = r.other) ∧
    (settledPart r → settledPart r')
theorem SameRun.refl (r : Run F M) : SameRun r r := ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, id⟩
theorem SameRun.trans {r r' r'' : Run F M} (h : SameRun r r') (h' : SameRun r' r'') : SameRun r r'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1,
    fun hs => ⟨(h'.2.2.2.1 ((h.2.2.2.1 hs).1 ▸ hs)).1.trans (h.2.2.2.1 hs).1,
      (h'.2.2.2.1 ((h.2.2.2.1 hs).1 ▸ hs)).2.trans (h.2.2.2.1 hs).2⟩, fun p => h'.2.2.2.2 (h.2.2.2.2 p)⟩
/-- Every run keeps its place and is the same run later. -/
def RunKeep (z z' : RState F M) : Prop :=
  z.runs.length ≤ z'.runs.length ∧ ∀ (i : ℕ) (r : Run F M), z.runs[i]? = some r → ∃ r', z'.runs[i]? = some r' ∧ SameRun r r'
theorem RunKeep.refl (z : RState F M) : RunKeep z z := ⟨le_rfl, fun i r h => ⟨r, h, SameRun.refl r⟩⟩
theorem RunKeep.trans {z z' z'' : RState F M} (h : RunKeep z z') (h' : RunKeep z' z'') : RunKeep z z'' :=
  ⟨h.1.trans h'.1, fun i r e => by
    obtain ⟨r', e', s'⟩ := h.2 i r e
    obtain ⟨r'', e'', s''⟩ := h'.2 i r' e'
    exact ⟨r'', e'', s'.trans s''⟩⟩
theorem RunKeep.of_runs {z z' : RState F M} (e : z'.runs = z.runs) : RunKeep z z' := by
  refine ⟨e ▸ le_rfl, fun i r h => ⟨r, e ▸ h, SameRun.refl r⟩⟩
theorem RunKeep.setRun {z z' : RState F M} (h : RunKeep z z') (i : ℕ) (r r' : Run F M) (hi : z'.runs[i]? = some r)
    (hs : SameRun r r') : RunKeep z (z'.setRun i r') := by
  refine ⟨h.1.trans (by simp [RState.setRun]), fun j r₀ e => ?_⟩
  obtain ⟨r₁, e₁, s₁⟩ := h.2 j r₀ e
  by_cases hj : j = i
  · subst hj
    rw [hi] at e₁; cases e₁
    refine ⟨r', ?_, s₁.trans hs⟩
    simp [RState.setRun, List.getElem?_set, (List.getElem?_eq_some_iff.1 hi).1]
  · refine ⟨r₁, ?_, s₁⟩
    simp only [RState.setRun]
    rw [List.getElem?_set_ne (Ne.symm hj)]
    exact e₁
theorem RunKeep.addRun {z z' : RState F M} (h : RunKeep z z') (r : Run F M) :
    RunKeep z { z' with runs := z'.runs ++ [r] } := by
  refine ⟨h.1.trans (by simp), fun j r₀ e => ?_⟩
  obtain ⟨r₁, e₁, s₁⟩ := h.2 j r₀ e
  exact ⟨r₁, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e₁).1]; exact e₁, s₁⟩

section Walk
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {W : World} {Q : Type} {R : Q → Type} {σ : Type} (h : Hook F M W Q R σ) (A : Mat) (c : Corruption)
  (piece : Party → ModPair)

theorem leaves_serve_fst {Q' α : Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q' R' α}
    (hp : Leaves P p) (k : (x : Q') → σ → Prog Q R (R' x × σ)) (s : σ) : Leaves (fun r => P r.1) (p.serve k s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw l f ih => exact fun b => ih b (hp b) s
  | ask x f ih => exact leaves_bind_of fun r => ih r.1 (hp r.1) r.2

theorem seedsZ_eq (rq : Request) (sd : Sid) (z : RState F M) (s : σ) :
    Leaves (fun r => r.2.1 = (z.known c rq sd r.1).keyCheck (h.hiddenKeys r.2.2)) (h.seedsZ c rq sd z s) := by
  unfold Hook.seedsZ
  exact leaves_bind_of fun a => leaves_pure_of rfl

theorem send_part (I : Inputs F M) (P : Part F M) (st : RunState F M) :
    Leaves (fun r => r.2.part = st.part ∧ r.2.failed = st.failed) (I.send P st) := by
  unfold Inputs.send
  exact leaves_bind_of fun b => leaves_pure_of ⟨rfl, rfl⟩

theorem take_part (I : Inputs F M) (P : Part F M) (st : RunState F M) (b : Body F) :
    Leaves (fun r => r.2.part = st.part ∧ (st.failed = true → r.2.failed = true)) (I.take P st b) := by
  unfold Inputs.take
  refine leaves_bind_of fun ok => ?_
  split
  · dsimp only
    split
    · exact leaves_pure_of ⟨rfl, id⟩
    · refine leaves_bind_with (send_part I P _) fun x hx => ?_
      rcases x with ⟨out, st'⟩
      dsimp only at hx ⊢
      split
      · exact leaves_pure_of ⟨rfl, fun _ => rfl⟩
      · exact leaves_pure_of ⟨hx.1, fun e => hx.2 ▸ e⟩
  · exact leaves_pure_of ⟨rfl, fun _ => rfl⟩

theorem runs_keyCheck' (z : RState F M) (l : List B32) : (z.keyCheck l).runs = z.runs := by
  unfold RState.keyCheck; exact slip_runs z _ _
theorem runs_named' (z : RState F M) (rq : Request) (sd : Sid) : (z.named rq sd).runs = z.runs := by
  unfold RState.named; split_ifs <;> simp [RState.reads]
theorem runs_known (z : RState F M) (c : Corruption) (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M) :
    (z.known c rq sd seed).runs = z.runs := rfl

theorem takeBody_runKeep (z : RState F M) (i : ℕ) (r : Run F M) (hi : z.runs[i]? = some r) (b : Body F) (s : σ) :
    Leaves (fun x => RunKeep z x.2.1) (z.takeBody h A c piece i r b s) := by
  unfold RState.takeBody
  split
  · rename_i _ _ _ rq sd P _ _ _
    split
    · rename_i hg
      refine leaves_bind_with (seedsZ_eq h c _ _ z s) fun a ha => ?_
      rcases a with ⟨seed, z₁, s₁⟩
      dsimp only at ha ⊢
      subst ha
      refine leaves_bind_with (leaves_serve_fst (take_part _ _ r.st b) _ s₁) fun y hy => ?_
      rcases y with ⟨⟨out, st⟩, s₂⟩
      dsimp only at hy ⊢
      have hz : ∀ b₁ b₂ b₃ : Prop, (((((z.known c rq sd seed).keyCheck (h.hiddenKeys s₁)).slip .coin b₁).slip .dealerRel
          b₂).slip .signerRel b₃).runs[i]? = some r := fun b₁ b₂ b₃ => by
        simp only [slip_runs, runs_keyCheck']; exact hi
      have hs : SameRun r { r with st := st, done := decide (st.delivered ∧ ¬ st.failed) } :=
        ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun hp => by
          rcases hp with hp | hp
          · exact Or.inl (hy.1 ▸ hp)
          · exact absurd hp hg.1⟩
      have k := fun b₁ b₂ b₃ => (RunKeep.of_runs (z := z) (by simp only [slip_runs, runs_keyCheck']; rfl)).setRun i r _
        (hz b₁ b₂ b₃) hs
      split
      · refine leaves_pure_of ?_
        split_ifs
        · exact k _ _ _
        · exact (k _ _ _).trans (RunKeep.of_runs rfl)
      · split_ifs
        · refine leaves_bind_of fun y => leaves_pure_of ?_
          exact ((k _ _ _).trans (RunKeep.of_runs rfl)).trans (RunKeep.of_runs rfl)
        · exact leaves_pure_of ((k _ _ _).trans (RunKeep.of_runs rfl))
        · exact leaves_pure_of (k _ _ _)
    · exact leaves_pure_of (RunKeep.refl z)
  · exact leaves_pure_of (RunKeep.refl z)

theorem failRun_runKeep (z : RState F M) (i : ℕ) (r : Run F M) (hi : z.runs[i]? = some r) : RunKeep z (z.failRun i r) := by
  have k := (RunKeep.refl z).setRun i r { r with st := { r.st with failed := true } } hi
    ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ => Or.inr rfl⟩
  unfold RState.failRun
  split_ifs
  · exact k
  · exact k.trans (RunKeep.of_runs rfl)

/-- **Every ask keeps the runs**, on a state in which a run without the other signer's bytes has no name. -/
theorem engine_runKeep (x : FAsk F M W) (z : RState F M) (s : σ) (hz : ∀ r ∈ z.runs, r.other = none → r.sid = none) :
    Leaves (fun res => RunKeep z res.2.1) (engine h A c piece x (z, s)) := by
  rcases x with y | x
  · show Leaves _ (h.ora y s >>= _)
    refine leaves_bind_of fun a => ?_
    rcases a with ⟨r, s'⟩
    refine leaves_pure_of (RunKeep.of_runs ?_)
    rw [runs_keyCheck']
    split
    · exact runs_named' _ _ _
    · rfl
    · rfl
    · rfl
  · cases x
    case start plan =>
      simp only [engine]
      split_ifs
      · exact leaves_bind_of fun n => leaves_pure_of ((RunKeep.of_runs (by simp [RState.reads])).addRun _)
      · exact leaves_pure_of (RunKeep.refl z)
    case join plan n₁ =>
      simp only [engine]
      split_ifs
      · refine leaves_bind_of fun n => leaves_bind_of fun a => ?_
        rcases a with ⟨sd, s₁⟩
        dsimp only
        refine leaves_bind_with (seedsZ_eq h c _ _ _ s₁) fun b hb => ?_
        rcases b with ⟨seed, z₁, s₂⟩
        dsimp only at hb ⊢
        subst hb
        exact leaves_pure_of ((RunKeep.of_runs (by simp only [runs_keyCheck', runs_known, runs_named', slip_runs])).addRun _)
      · exact leaves_pure_of (RunKeep.refl z)
    case adopt i n₂ =>
      simp only [engine]
      split
      · rename_i r hi
        split_ifs with hg
        · refine leaves_bind_of fun a => ?_
          rcases a with ⟨sd, s₁⟩
          dsimp only
          refine leaves_bind_with (seedsZ_eq h c _ _ _ s₁) fun b hb => ?_
          rcases b with ⟨seed, z₁, s₂⟩
          dsimp only at hb ⊢
          subst hb
          have hn : r.sid = none := hz r (List.mem_of_getElem? hi) hg.2
          have hs : SameRun r { r with other := some n₂, sid := some sd } :=
            ⟨rfl, rfl, rfl, fun e => by simp [hn] at e, id⟩
          refine leaves_pure_of ((RunKeep.of_runs (by simp only [runs_keyCheck', runs_known, runs_named'])).setRun i r _ ?_ hs)
          simp only [runs_keyCheck', runs_known, runs_named']; exact hi
        · exact leaves_pure_of (RunKeep.refl z)
      · exact leaves_pure_of (RunKeep.refl z)
    case deal rq t₁ t₂ =>
      simp only [engine]
      split_ifs
      · refine leaves_bind_of fun a => ?_
        rcases a with ⟨sd, s₁⟩
        dsimp only
        refine leaves_bind_with (seedsZ_eq h c _ _ _ s₁) fun b hb => ?_
        rcases b with ⟨seed, z₁, s₂⟩
        dsimp only at hb ⊢
        subst hb
        split_ifs
        · exact leaves_bind_of fun d => leaves_pure_of (RunKeep.of_runs (by
            simp only [runs_keyCheck', runs_known, runs_named']))
        · exact leaves_pure_of (RunKeep.of_runs (by simp only [runs_keyCheck', runs_known, runs_named']))
      · exact leaves_pure_of (RunKeep.refl z)
    case part i x mac =>
      rcases x with p | p <;> simp only [engine]
      all_goals
        split
        · rename_i r hi
          split
          · rename_i _ _ rq sd _ _
            split
            · refine leaves_bind_with (seedsZ_eq h c _ _ _ s) fun b hb => ?_
              rcases b with ⟨seed, z₁, s₂⟩
              dsimp only at hb ⊢
              subst hb
              refine leaves_bind_of fun d => ?_
              rcases d with ⟨mac', s₃⟩
              dsimp only
              have hz₁ : ∀ b : Prop, ((((z.known c rq sd seed).keyCheck (h.hiddenKeys s₂)).slip .part b)).runs[i]? = some r :=
                fun b => by simp only [slip_runs, runs_keyCheck', runs_known]; exact hi
              have k := fun b r' (hs : SameRun r r') =>
                (RunKeep.of_runs (z := z) (z' := (((z.known c rq sd seed).keyCheck (h.hiddenKeys s₂)).slip .part b))
                  (by simp only [slip_runs, runs_keyCheck', runs_known])).setRun i r r' (hz₁ b) hs
              split
              · refine leaves_bind_of fun e => ?_
                rcases e with ⟨gs, s₄⟩
                dsimp only
                split
                · refine leaves_bind_with (leaves_serve_fst (send_part _ _ _) _ s₄) fun f hf => ?_
                  rcases f with ⟨⟨out, st⟩, s₅⟩
                  dsimp only at hf ⊢
                  exact leaves_pure_of (k _ _ ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ => Or.inl (by rw [hf.1]; rfl)⟩)
                · exact leaves_pure_of (k _ _ ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ => Or.inl rfl⟩)
              · exact leaves_pure_of (k _ _ ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ => Or.inr rfl⟩)
            · exact leaves_pure_of (RunKeep.refl z)
          · exact leaves_pure_of (RunKeep.refl z)
        · exact leaves_pure_of (RunKeep.refl z)
    case body i b =>
      simp only [engine]
      split
      · rename_i r hi
        repeat' (first
          | exact leaves_pure_of (RunKeep.refl z)
          | exact takeBody_runKeep h A c piece z i r hi _ s
          | split)
      · exact leaves_pure_of (RunKeep.refl z)
    case relay i =>
      simp only [engine]
      split
      · rename_i r hi
        repeat' (first
          | exact leaves_pure_of (RunKeep.refl z)
          | exact leaves_pure_of (failRun_runKeep z i r hi)
          | exact takeBody_runKeep h A c piece z i r hi _ s
          | split)
      · exact leaves_pure_of (RunKeep.refl z)
    case sign y =>
      cases y <;> simp only [engine] <;>
        first
        | exact leaves_pure_of (RunKeep.refl z)
        | exact leaves_map_of fun _ => RunKeep.refl z
    case spoil i =>
      simp only [engine]
      split
      · rename_i r hi
        split_ifs
        · exact leaves_pure_of (failRun_runKeep z i r hi)
        · exact leaves_pure_of (RunKeep.refl z)
      · exact leaves_pure_of (RunKeep.refl z)
    case view i =>
      simp only [engine]
      repeat' (first | exact leaves_pure_of (RunKeep.refl z) | split)
    case onlineKey i =>
      simp only [engine]
      repeat' (first
        | exact leaves_pure_of (RunKeep.refl z)
        | exact leaves_bind_with (seedsZ_eq h c _ _ _ s) fun b hb => leaves_pure_of
            (RunKeep.of_runs (by rw [hb, runs_keyCheck']; rfl))
        | split)
end Walk
end Nunatak.Engine.Bound
