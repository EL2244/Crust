import Nunatak.Engine.Witness.Reaches.Paths
/-! # A run with one name and no slip on keys

Let no party be corrupt, let the name oracle give every request the same name, and let the network call neither the digest
nor the MAC. If the keys that the honest parties use of the seeds at that name differ, the engine notes no slip on keys. -/
noncomputable section
namespace Nunatak.Engine.Reaches
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Delivery
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- Each run with a name has the name `sd`, the network holds no key, and no slip on keys came. -/
structure Calm (sd : Sid) (z : RState F M) : Prop where
  names : ∀ r ∈ z.runs, ∀ s, r.sid = some s → s = sd
  held : z.forgerKeys = []
  slips : SlipKind.key ∉ z.slips

namespace Calm
variable {sd : Sid} {z : RState F M} (h : Calm sd z)
include h
theorem slip {k : SlipKind} (hk : k ≠ .key) (b : Prop) : Calm sd (z.slip k b) := by
  unfold RState.slip
  split
  · exact ⟨h.names, h.held, fun e => (List.mem_append.1 e).elim h.slips fun e => hk (List.mem_singleton.1 e).symm⟩
  · exact h
theorem keyCheck {hid : List B32} (n : hid.Nodup) : Calm sd (z.keyCheck hid) := by
  unfold RState.keyCheck RState.slip
  rw [if_neg (by simp [h.held, n])]
  exact h
theorem reads (plan : Plan) : Calm sd (z.reads plan) := ⟨h.names, h.held, h.slips⟩
theorem named (rq : Request) (s : Sid) : Calm sd (z.named rq s) := by
  have h' : Calm sd (if rq.plan.Ok then z.reads rq.plan else z) := by
    split
    exacts [h.reads _, h]
  have h'' := h'.slip (k := .clash) (by decide) ((if rq.plan.Ok then z.reads rq.plan else z).clash rq s)
  exact ⟨h''.names, h''.held, h''.slips⟩
theorem known (p : Party) (rq : Request) (s : Sid) (seed : Piece → Sid → Seed F M) : Calm sd (z.known ⟨p, false⟩ rq s seed) :=
  ⟨h.names, by simp [RState.known, hiddenKey, h.held], h.slips⟩
theorem setRun (i : ℕ) {r : Run F M} (hr : ∀ s, r.sid = some s → s = sd) : Calm sd (z.setRun i r) :=
  ⟨fun r' e => (List.mem_or_eq_of_mem_set e).elim (h.names r') fun e => e ▸ hr, h.held, h.slips⟩
theorem push {r : Run F M} (hr : ∀ s, r.sid = some s → s = sd) : Calm sd { z with runs := z.runs ++ [r] } :=
  ⟨fun r' e => (List.mem_append.1 e).elim (h.names r') fun e => List.mem_singleton.1 e ▸ hr, h.held, h.slips⟩
theorem drop (p : Party) (plan : Plan) : Calm sd (z.drop p plan) := ⟨h.names, h.held, h.slips⟩
theorem keep (r : Run F M) (I : Inputs F M) : Calm sd (z.keep r I) := ⟨h.names, h.held, h.slips⟩
theorem join (rq : Request) (s : Sid) (idx : List ℕ) : Calm sd (z.join rq s idx) := ⟨h.names, h.held, h.slips⟩
theorem failRun (i : ℕ) {r : Run F M} (hr : ∀ s, r.sid = some s → s = sd) : Calm sd (z.failRun i r) := by
  unfold RState.failRun
  split_ifs
  exacts [h.setRun _ hr, (h.setRun _ (by exact hr)).drop _ _]
theorem at' {i : ℕ} {r : Run F M} (e : z.runs[i]? = some r) : ∀ s, r.sid = some s → s = sd := h.names r (List.mem_of_getElem? e)
end Calm

variable {W : World} {Q : Type} {R : Q → Type} {σ : Type}
/-- Under the answers `o`, the hook gives each request the name `sd`, and keeps a property `T` of its state under which the
keys of the seeds read so far differ. -/
structure Steady (h : Hook F M W Q R σ) (o : (x : Q) → R x) (sd : Sid) (T : σ → Prop) : Prop where
  name : ∀ rq s, All o (fun r : Sid × σ => r = (sd, s)) (h.ora (.inr (.sid rq)) s)
  run : ∀ {α : Type} (p : Ask F M α) s, All o (fun r => r.2 = s) (h.run p s)
  seeds : ∀ rq s, T s → All o (fun r => T r.2) (h.seeds rq sd s)
  sign : ∀ x s, T s → All o (fun r => T r.2) (h.sign x s)
  settle : ∀ seed rq z s, T s → All o (fun r => T r.1) (h.settle seed rq sd z s)
  apart : ∀ s, T s → (h.hiddenKeys s).Nodup
/-- The asks and calls of a network that only carries messages. -/
def Carries : (W.Q ⊕ Call F M) ⊕ RAsk F M → Prop
  | .inl (.inr (.sid _)) | .inr (.start _) | .inr (.join ..) | .inr (.adopt ..) | .inr (.deal ..) | .inr (.part ..)
  | .inr (.relay _) | .inr (.sign _) => True
  | _ => False
/-- The network makes such asks and calls alone. -/
def Only {α : Type} :
    Prog ((W.Q ⊕ Call F M) ⊕ RAsk F M) (Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M)) α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only (k b)
  | .ask x k => Carries x ∧ ∀ v, Only (k v)

namespace Steady
variable {h : Hook F M W Q R σ} {o : (x : Q) → R x} {sd : Sid} {T : σ → Prop} (S : Steady h o sd T) (A : Mat) (p : Party)
  (piece : Party → ModPair) {z : RState F M} {s : σ} (hz : Calm sd z) (hs : T s)
include S hz hs
theorem seedsZ (rq : Request) : All o (fun r => Calm sd r.2.1 ∧ T r.2.2) (h.seedsZ ⟨p, false⟩ rq sd z s) :=
  (S.seeds rq s hs).seq fun _ e => ⟨(hz.known ..).keyCheck (S.apart _ e), e⟩
theorem takeBody (i : ℕ) {r : Run F M} (hr : ∀ s, r.sid = some s → s = sd) (b : Body F) :
    All o (fun x => Calm sd x.2.1 ∧ T x.2.2) (z.takeBody h A ⟨p, false⟩ piece i r b s) := by
  unfold RState.takeBody
  split
  swap
  · exact ⟨hz, hs⟩
  rename_i e _
  obtain rfl := hr _ e
  split
  swap
  · exact ⟨hz, hs⟩
  refine (S.seedsZ p hz hs _).seq ?_
  rintro ⟨seed, z₁, s₁⟩ ⟨hz₁, hs₁⟩
  refine (S.run _ _).seq ?_
  rintro ⟨⟨out, st⟩, _⟩ rfl
  dsimp only at hz₁ hs₁ ⊢
  have k (b₁ b₂ b₃ : Prop) (r' : Run F M) (e : r'.sid = r.sid) := (((hz₁.slip (k := .coin) (by decide) b₁).slip
    (k := .dealerRel) (by decide) b₂).slip (k := .signerRel) (by decide) b₃).setRun i (r := r') (e ▸ hr)
  split
  · refine ⟨?_, hs₁⟩
    dsimp only
    split_ifs
    exacts [k _ _ _ _ (by rfl), (k _ _ _ _ (by rfl)).drop _ _]
  · split_ifs
    · exact (S.settle _ _ _ _ hs₁).seq fun _ e => ⟨((k _ _ _ _ (by rfl)).keep _ _).join .., e⟩
    · exact ⟨(k _ _ _ _ (by rfl)).keep _ _, hs₁⟩
    · exact ⟨k _ _ _ _ (by rfl), hs₁⟩
theorem step (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) (hx : Carries x) :
    All o (fun r => Calm sd r.2.1 ∧ T r.2.2) (engine h A ⟨p, false⟩ piece x (z, s)) := by
  rcases x with (y | y) | x
  · exact hx.elim
  · cases y <;> try exact hx.elim
    refine (S.name _ s).seq ?_
    rintro _ rfl
    exact ⟨(hz.named ..).keyCheck (S.apart _ hs), hs⟩
  cases x <;> try exact hx.elim
  case start plan =>
    simp only [engine]
    split_ifs
    · exact fun n => ⟨((hz.slip (by decide) _).reads _).push fun _ e => (nomatch e), hs⟩
    · exact ⟨hz, hs⟩
  case join plan n₁ =>
    simp only [engine]
    split_ifs
    swap
    · exact ⟨hz, hs⟩
    refine fun n => (S.name _ s).seq ?_
    rintro _ rfl
    exact (S.seedsZ p ((hz.slip (by decide) _).named ..) hs _).seq fun _ e =>
      ⟨e.1.push fun _ e => (Option.some.inj e).symm, e.2⟩
  case adopt i n₂ =>
    simp only [engine]
    repeat' split
    all_goals try exact ⟨hz, hs⟩
    refine (S.name _ s).seq ?_
    rintro _ rfl
    exact (S.seedsZ p (hz.named ..) hs _).seq fun _ e => ⟨e.1.setRun _ fun _ e => (Option.some.inj e).symm, e.2⟩
  case deal rq t₁ t₂ =>
    simp only [engine]
    split_ifs
    swap
    · exact ⟨hz, hs⟩
    refine (S.name _ s).seq ?_
    rintro _ rfl
    refine (S.seedsZ p (hz.named ..) hs _).seq ?_
    rintro ⟨seed, z₁, s₁⟩ ⟨hz₁, hs₁⟩
    dsimp only
    split_ifs
    · refine (S.run _ _).seq ?_
      rintro ⟨out, _⟩ rfl
      exact ⟨⟨hz₁.names, hz₁.held, hz₁.slips⟩, hs₁⟩
    · exact ⟨hz₁, hs₁⟩
  case part i x mac =>
    rcases x with x | x <;> simp only [engine] <;> split
    all_goals try exact ⟨hz, hs⟩
    all_goals
      rename_i r hi
      have hr := hz.at' hi
      split
      swap
      · exact ⟨hz, hs⟩
      rename_i e
      obtain rfl := hr _ e
      split
      swap
      · exact ⟨hz, hs⟩
      refine (S.seedsZ p hz hs _).seq ?_
      rintro ⟨seed, z₁, s₁⟩ ⟨hz₁, hs₁⟩
      dsimp only at hz₁ hs₁ ⊢
      refine (S.run _ _).seq ?_
      rintro ⟨mac', _⟩ rfl
      dsimp only at hz₁ hs₁ ⊢
      have k (b : Prop) (r' : Run F M) (e : r'.sid = r.sid) :=
        (hz₁.slip (k := .part) (by decide) b).setRun i (r := r') (e ▸ hr)
      split
      swap
      · exact ⟨k _ _ (by rfl), hs₁⟩
      refine (S.run _ _).seq ?_
      rintro ⟨gs, _⟩ rfl
      dsimp only
      split
      · refine (S.run _ _).seq ?_
        rintro ⟨⟨out, st⟩, _⟩ rfl
        exact ⟨k _ _ (by rfl), hs₁⟩
      · exact ⟨k _ _ (by rfl), hs₁⟩
  case relay i =>
    simp only [engine]
    split
    swap
    · exact ⟨hz, hs⟩
    rename_i r hi
    repeat' (first
      | exact ⟨hz, hs⟩
      | exact ⟨hz.failRun _ (hz.at' hi), hs⟩
      | exact S.takeBody A p piece hz hs _ (hz.at' hi) _
      | split)
  case sign y =>
    cases y <;> simp only [engine] <;> first
      | exact ⟨hz, hs⟩
      | exact (all_map o).2 ((S.sign _ _ hs).mono fun _ e => ⟨hz, e⟩)
/-- **No slip on keys.** -/
theorem serve {α : Type} {N : Net W F M α} (hN : Only N) :
    All o (fun r => Calm sd r.2.1 ∧ T r.2.2) (N.serve (engine h A ⟨p, false⟩ piece) (z, s)) := by
  induction N generalizing z s with
  | ret a => exact ⟨hz, hs⟩
  | draw l k ih => exact fun b => ih b hz hs (hN b)
  | ask x k ih => exact (S.step A p piece hz hs x hN.1).seq fun r e => ih r.1 e.1 e.2 (hN.2 _)
end Steady
end Nunatak.Engine.Reaches
