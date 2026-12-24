import Nunatak.Engine.Proof.Bound.Run
import Nunatak.Engine.Proof.Bound.Keeps
/-! # Which calls a program makes

`AllCalls P p`: every call that `p` can make, on any path, meets `P`. The honest parties' programs of a batch call the name
oracle never, and call the MAC under given keys alone; under the table of random oracles, a program that makes no call at a
set of points leaves the table there as it was. -/
noncomputable section
namespace Nunatak.Engine.Bound
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine

section General
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
/-- Every call that the program can make, on any path, meets `P`. -/
def AllCalls (P : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, AllCalls P (k b)
  | .ask x k => P x ∧ ∀ r, AllCalls P (k r)
variable {P : Q → Prop}
theorem allCalls_pure (a : α) : AllCalls P (pure a : Prog Q R α) := trivial
theorem allCalls_bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : AllCalls P p) (hf : ∀ a, AllCalls P (f a)) :
    AllCalls P (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem allCalls_call {x : Q} (h : P x) : AllCalls P (call x : Prog Q R (R x)) := ⟨h, fun _ => trivial⟩
theorem allCalls_sample (l : PMF α) : AllCalls P (sample l : Prog Q R α) := fun _ => trivial
theorem allCalls_map {p : Prog Q R α} {f : α → β} (h : AllCalls P p) : AllCalls P (f <$> p) := by
  rw [map_eq_bind_pure_comp]; exact allCalls_bind h fun _ => allCalls_pure _
theorem allCalls_serve {P' : Q' → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (hh : ∀ x s, AllCalls P' (h x s))
    (p : Prog Q R α) (s : σ) : AllCalls P' (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b s
  | ask x k ih => exact allCalls_bind (hh x s) fun r => ih r.1 r.2
theorem allCalls_serve' {P' : Q' → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {p : Prog Q R α}
    (hp : AllCalls P p) (hh : ∀ x, P x → ∀ s, AllCalls P' (h x s)) (s : σ) : AllCalls P' (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact allCalls_bind (hh x hp.1 s) fun r => ih r.1 (hp.2 r.1) r.2
theorem allCalls_foldlM {γ : Type} (f : α → γ → Prog Q R α) (hf : ∀ a g, AllCalls P (f a g)) (l : List γ) (a : α) :
    AllCalls P (l.foldlM f a) := by
  induction l generalizing a with
  | nil => exact allCalls_pure _
  | cons g l ih => exact allCalls_bind (hf a g) fun b => ih b
theorem allCalls_via {P' : Q' → Prop} (h : (x : Q) → Prog Q' R' (R x)) (hh : ∀ x, AllCalls P' (h x)) (p : Prog Q R α) :
    AllCalls P' (p.via h) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b
  | ask x k ih => exact allCalls_bind (hh x) fun r => ih r
theorem allCalls_mono {P'' : Q → Prop} {p : Prog Q R α} (h : AllCalls P p) (hP : ∀ x, P x → P'' x) : AllCalls P'' p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨hP x h.1, fun r => ih r (h.2 r)⟩
end General

section Table
variable {Z α : Type} {V : Z → Type}
/-- A program that makes no call at the points of `S` leaves the table there as it was. -/
theorem lawWith_rh_keeps (ν : (z : Z) → PMF (V z)) (S : Z → Prop)
    {p : Prog (Empty ⊕ Z) (Two (fun _ : Empty => Unit) V) α} (hp : AllCalls (fun y => ∀ z, y = .inr z → ¬ S z) p)
    (T : Tab V) : ∀ r ∈ (lawWith (rh ν) p T).support, ∀ z, S z → r.2 z = T z := by
  induction p generalizing T with
  | ret a => intro r hr z _; rw [mem_lawWith_pure.1 hr]
  | draw l k ih =>
    intro r hr z hz
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b (hp b) T r hb z hz
  | ask y k ih =>
    intro r hr z hz
    obtain ⟨u, hu, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    rcases y with e | z'
    · exact e.elim
    · have hz' : z ≠ z' := fun e => hp.1 z' rfl (e ▸ hz)
      have hT : u.2 z = T z := by
        rw [(mem_ro ν hu).1, update_of_ne hz']
      exact (ih u.1 (hp.2 u.1) u.2 r hb z hz).trans hT
/-- The table only grows. -/
theorem lawWith_rh_grows (ν : (z : Z) → PMF (V z)) (p : Prog (Empty ⊕ Z) (Two (fun _ : Empty => Unit) V) α)
    (T : Tab V) : ∀ r ∈ (lawWith (rh ν) p T).support, ∀ z v, T z = some v → r.2 z = some v := by
  induction p generalizing T with
  | ret a => intro r hr z v hv; rw [mem_lawWith_pure.1 hr]; exact hv
  | draw l k ih =>
    intro r hr z v hv
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b T r hb z v hv
  | ask y k ih =>
    intro r hr z v hv
    obtain ⟨u, hu, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    rcases y with e | z'
    · exact e.elim
    · refine ih u.1 u.2 r hb z v ?_
      obtain ⟨e1, e2⟩ := mem_ro ν hu
      rw [e1]
      by_cases h : z = z'
      · subst h; simp only [update_self]; rw [e2 v hv]
      · rw [update_of_ne h]; exact hv
end Table

/-! ## The honest parties call no name -/
section Honest
variable {F : Field₂} {M : EtaMac}
/-- A call of the engine's oracles other than the name oracle. -/
def Call.NotSid : Call F M → Prop | .sid _ => False | _ => True

theorem dealer_notSid (A : Mat) (rq : Request) (s : Sid) (seedA seedB : Sid → Seed F M) (keyA keyB : ModPair) :
    AllCalls Call.NotSid (dealer A rq s seedA seedB keyA keyB) := by
  dsimp only [dealer, proveFS, weightsOf, ask']
  repeat' (first
    | exact allCalls_pure _
    | exact allCalls_call trivial
    | refine allCalls_bind ?_ fun _ => ?_
    | refine allCalls_map ?_
    | split)

section Inputs
variable (I : Inputs F M) (P : Part F M) (st : RunState F M)
theorem digests_notSid : AllCalls Call.NotSid (I.digests P) := by
  dsimp only [Inputs.digests, ask']
  repeat' (first
    | exact allCalls_pure _
    | exact allCalls_call trivial
    | refine allCalls_bind ?_ fun _ => ?_
    | refine allCalls_map ?_
    | split)
theorem take_notSid (b : Body F) : AllCalls Call.NotSid (I.take P st b) := by
  dsimp only [Inputs.take, Inputs.send, Inputs.nextBody, Inputs.accepts, Inputs.digests, Inputs.firstPart,
    Inputs.dealerCoins, Inputs.myLevel, Inputs.otherPasses, weightsOf, ask']
  repeat' (first
    | exact allCalls_pure _
    | exact allCalls_call trivial
    | refine allCalls_bind ?_ fun _ => ?_
    | refine allCalls_map ?_
    | split)
theorem send_notSid : AllCalls Call.NotSid (I.send P st) := by
  dsimp only [Inputs.send, Inputs.nextBody, Inputs.digests, Inputs.firstPart, Inputs.dealerCoins, Inputs.myLevel,
    weightsOf, ask']
  repeat' (first
    | exact allCalls_pure _
    | exact allCalls_call trivial
    | refine allCalls_bind ?_ fun _ => ?_
    | refine allCalls_map ?_
    | split)
end Inputs
end Honest

/-! ## The engine's plain asks call no name -/
section Engine
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {W : World} {Q : Type} {R : Q → Type} {σ : Type} (h : Hook F M W Q R σ)
  (A : Mat) (c : Corruption) (piece : Party → ModPair)
/-- What a hook needs for its calls to meet `C` when the engine's oracles are called off the name oracle: its oracle passes a
call on as it is (under `C` when the call is not of the name oracle), and its other parts make calls that meet `C`. -/
structure HookCalls (C : Q → Prop) : Prop where
  ora : ∀ y : W.Q ⊕ Call F M, (∀ rq, y ≠ .inr (.sid rq)) → ∀ s, AllCalls C (h.ora y s)
  src : ∀ p rq sd s, AllCalls C (h.src p rq sd s)
  sign : ∀ x s, AllCalls C (h.sign x s)
  settle : ∀ seed rq sd z s, AllCalls C (h.settle seed rq sd z s)
variable {C : Q → Prop} (hc : HookCalls h C)
include hc

theorem run_calls {α : Type} {p : Ask F M α} (hp : AllCalls Call.NotSid p) (s : σ) : AllCalls C (h.run p s) :=
  allCalls_serve' hp (fun y hy s => hc.ora (.inr y) (fun rq e => by cases e; exact hy) s) s

theorem seedsZ_calls (rq : Request) (sd : Sid) (z : RState F M) (s : σ) : AllCalls C (h.seedsZ c rq sd z s) := by
  unfold Hook.seedsZ Hook.seeds Hook.fetch
  repeat' (first
    | exact allCalls_pure _
    | exact hc.src _ _ _ _
    | refine allCalls_bind ?_ fun _ => ?_
    | refine allCalls_foldlM _ (fun _ _ => ?_) _ _
    | split)

theorem takeBody_calls (z : RState F M) (i : ℕ) (r : Run F M) (b : Body F) (s : σ) :
    AllCalls C (z.takeBody h A c piece i r b s) := by
  unfold RState.takeBody
  repeat' (first
    | exact allCalls_pure _
    | exact seedsZ_calls h c hc _ _ _ _
    | exact run_calls h hc (take_notSid _ _ _ _) _
    | exact hc.settle _ _ _ _ _
    | refine allCalls_bind ?_ fun _ => ?_
    | split
    | (dsimp only))

theorem engine_calls (x : FAsk F M W) (hx : FAsk.plainAsk x = true) (z : RState F M) (s : σ) :
    AllCalls C (engine h A c piece x (z, s)) := by
  rcases x with y | x
  · show AllCalls C (h.ora y s >>= _)
    refine allCalls_bind (hc.ora y (fun rq e => by subst e; simp [FAsk.plainAsk] at hx) s) fun _ => ?_
    split
    exact allCalls_pure _
  · cases x with
    | start plan => simp [FAsk.plainAsk] at hx
    | join plan n₁ => simp [FAsk.plainAsk] at hx
    | adopt i n₂ => simp [FAsk.plainAsk] at hx
    | deal rq t₁ t₂ => simp [FAsk.plainAsk] at hx
    | part i x mac =>
      rcases x with p | p <;> simp only [engine]
      all_goals repeat' (first
        | exact allCalls_pure _
        | exact seedsZ_calls h c hc _ _ _ _
        | exact run_calls h hc (allCalls_call trivial) _
        | exact run_calls h hc (digests_notSid _ _) _
        | exact run_calls h hc (send_notSid _ _ _) _
        | exact hc.ora _ (fun rq e => by cases e) _
        | refine allCalls_bind ?_ fun _ => ?_
        | split)
    | body i b =>
      simp only [engine]
      repeat' (first
        | exact allCalls_pure _
        | exact takeBody_calls h A c piece hc z _ _ _ s
        | split)
    | relay i =>
      simp only [engine]
      repeat' (first
        | exact allCalls_pure _
        | exact takeBody_calls h A c piece hc z _ _ _ s
        | split)
    | sign y =>
      cases y <;> simp only [engine] <;>
        first
        | exact allCalls_pure _
        | exact allCalls_map (hc.sign _ _)
    | spoil i =>
      simp only [engine]
      repeat' (first | exact allCalls_pure _ | split)
    | view i =>
      simp only [engine]
      repeat' (first | exact allCalls_pure _ | split)
    | onlineKey i =>
      simp only [engine]
      repeat' (first
        | exact allCalls_pure _
        | exact seedsZ_calls h c hc _ _ _ _
        | refine allCalls_bind ?_ fun _ => ?_
        | split)
end Engine

/-! ## Calls of the engine under a test of the honest programs' calls -/
section EngineD
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {W : World} {Q : Type} {R : Q → Type} {σ : Type} (h : Hook F M W Q R σ)
  (A : Mat) (c : Corruption) (piece : Party → ModPair)
/-- A test of the engine's calls that holds for every call of a signer's programs: digests, coins, weights and the MAC of
an end. -/
def InputsD (D : Call F M → Prop) : Prop :=
  (∀ k s d, D (.digest k s d)) ∧ (∀ s gs cs, D (.coin s gs cs)) ∧ (∀ w, D (.weights w)) ∧ (∀ k i T, D (.mac k (.fin i T)))
/-- A hook whose honest calls meet `C` when the engine's call meets `D`. -/
structure HookCallsD (C : Q → Prop) (D : Call F M → Prop) : Prop where
  ora : ∀ q : Call F M, D q → ∀ s, AllCalls C (h.ora (.inr q) s)
  src : ∀ p rq sd s, AllCalls C (h.src p rq sd s)
  sign : ∀ x s, AllCalls C (h.sign x s)
  settle : ∀ seed rq sd z s, AllCalls C (h.settle seed rq sd z s)

section Inputs
variable {D : Call F M → Prop} (hD : InputsD D) (I : Inputs F M) (P : Part F M) (st : RunState F M)
include hD
theorem take_callsD (b : Body F) : AllCalls D (I.take P st b) := by
  dsimp only [Inputs.take, Inputs.send, Inputs.nextBody, Inputs.accepts, Inputs.digests, Inputs.firstPart,
    Inputs.dealerCoins, Inputs.myLevel, Inputs.otherPasses, weightsOf, ask']
  repeat' (first
    | exact allCalls_pure _
    | exact allCalls_call (hD.1 _ _ _)
    | exact allCalls_call (hD.2.1 _ _ _)
    | exact allCalls_call (hD.2.2.1 _)
    | exact allCalls_call (hD.2.2.2 _ _ _)
    | refine allCalls_bind ?_ fun _ => ?_
    | refine allCalls_map ?_
    | split)
theorem send_callsD : AllCalls D (I.send P st) := by
  dsimp only [Inputs.send, Inputs.nextBody, Inputs.digests, Inputs.firstPart, Inputs.dealerCoins, Inputs.myLevel,
    weightsOf, ask']
  repeat' (first
    | exact allCalls_pure _
    | exact allCalls_call (hD.1 _ _ _)
    | exact allCalls_call (hD.2.1 _ _ _)
    | exact allCalls_call (hD.2.2.1 _)
    | exact allCalls_call (hD.2.2.2 _ _ _)
    | refine allCalls_bind ?_ fun _ => ?_
    | refine allCalls_map ?_
    | split)
theorem digests_callsD : AllCalls D (I.digests P) := by
  dsimp only [Inputs.digests, ask']
  repeat' (first
    | exact allCalls_pure _
    | exact allCalls_call (hD.1 _ _ _)
    | refine allCalls_bind ?_ fun _ => ?_
    | refine allCalls_map ?_
    | split)
end Inputs

variable {C : Q → Prop} {D : Call F M → Prop} (hc : HookCallsD h C D) (hD : InputsD D)
include hc

theorem run_callsD {α : Type} {p : Ask F M α} (hp : AllCalls D p) (s : σ) : AllCalls C (h.run p s) :=
  allCalls_serve' hp (fun y hy s => hc.ora y hy s) s

theorem seedsZ_callsD (rq : Request) (sd : Sid) (z : RState F M) (s : σ) : AllCalls C (h.seedsZ c rq sd z s) := by
  unfold Hook.seedsZ Hook.seeds Hook.fetch
  repeat' (first
    | exact allCalls_pure _
    | exact hc.src _ _ _ _
    | refine allCalls_bind ?_ fun _ => ?_
    | refine allCalls_foldlM _ (fun _ _ => ?_) _ _
    | split)

include hD
theorem takeBody_callsD (z : RState F M) (i : ℕ) (r : Run F M) (b : Body F) (s : σ) :
    AllCalls C (z.takeBody h A c piece i r b s) := by
  unfold RState.takeBody
  repeat' (first
    | exact allCalls_pure _
    | exact seedsZ_callsD h c hc _ _ _ _
    | exact run_callsD h hc (take_callsD hD _ _ _ _) _
    | exact hc.settle _ _ _ _ _
    | refine allCalls_bind ?_ fun _ => ?_
    | split
    | (dsimp only))

/-- The asks of the honest parties that neither name a request, add a run, nor take a part, make calls that meet `C`. -/
theorem engine_callsD (x : RAsk F M) (hx : FAsk.plainAsk (Sum.inr x : FAsk F M W) = true)
    (hp : ∀ i y mac, x ≠ RAsk.part i y mac) (z : RState F M) (s : σ) :
    AllCalls C (engine h A c piece (Sum.inr x) (z, s)) := by
  cases x with
  | start plan => simp [FAsk.plainAsk] at hx
  | join plan n₁ => simp [FAsk.plainAsk] at hx
  | adopt i n₂ => simp [FAsk.plainAsk] at hx
  | deal rq t₁ t₂ => simp [FAsk.plainAsk] at hx
  | part i x mac => exact absurd rfl (hp i x mac)
  | body i b =>
    simp only [engine]
    repeat' (first
      | exact allCalls_pure _
      | exact takeBody_callsD h A c piece hc hD z _ _ _ s
      | split)
  | relay i =>
    simp only [engine]
    repeat' (first
      | exact allCalls_pure _
      | exact takeBody_callsD h A c piece hc hD z _ _ _ s
      | split)
  | sign y =>
    cases y <;> simp only [engine] <;>
      first
      | exact allCalls_pure _
      | exact allCalls_map (hc.sign _ _)
  | spoil i =>
    simp only [engine]
    repeat' (first | exact allCalls_pure _ | split)
  | view i =>
    simp only [engine]
    repeat' (first | exact allCalls_pure _ | split)
  | onlineKey i =>
    simp only [engine]
    repeat' (first
      | exact allCalls_pure _
      | exact seedsZ_callsD h c hc _ _ _ _
      | refine allCalls_bind ?_ fun _ => ?_
      | split)
end EngineD
end Nunatak.Engine.Bound
