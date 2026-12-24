import Refine.GlazeLevers.Statement.Calls
import Refine.GlazeLevers.Proof.Use.Held
import Refine.GlazeLevers.Proof.Rules.Calm
import Refine.GlazeLevers.Proof.Use.Pool
import Refine.GlazeLasting.Proof.Signer
/-! # The test of the store before each call -/
noncomputable section
namespace Refine.GlazeLevers.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store check_eq
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws Beside.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open GlazeLasting.Sign (Premises Seed orElse lift_ok lift_error ok_bind error_bind check_eq on_check on_outcome test_ok)
open Common (Bytes)
open Fips204 (R)
open Mldsa (Gives read intProduct par)
open Glaze (F Four Flow Runs Words64 Holds Canon Small Vec cshake fp fourOf ip text strs stream digest two eight setOf latentOf fixedOf ranges Named)
open glaze_proof.field (Fp)
open glaze_joined (keys.Group keys.Key)
open GlazeJoined (Setting Key Drawn Bound Scored Tested setting keyOf keyWith Digest Bytes32 Words context cut zeros packF hedge fixing turning shifts padCommit cellPad)
open GlazeJoined.Sign (rb kd gd zd zn zm branch_ok branch_err HEAD_val vec_at vec_at' vec_mut vec_mut' vec_to vec_full vec_range_mut array_to array_to_mut slice_range
  slice_from at_map zero_u8 zero_i128 array_zero each_ok u32_cast named per_eq l_eq)
attribute [local irreducible] Glaze.Runs
set_option linter.unusedSectionVars false
open glaze_lasting.error (Abort)

export GlazeLasting.Sign (residual need_ok)
theorem arc {T : Type} (x : T) : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global (⟨x⟩ : alloc.sync.Arc T) = ok x := rfl
variable [Ext] [Load.Laws] {g : keys.Group} {A Φ} {K : keys.Key} {s : sign.Signer} {σ : Signer} {L : glaze_lasting_samples.store.Loaded} {l : Loaded}
/-- What a call gives, read by f. -/
def Told {α : Type} (f : α → Option sign.Step) (g : keys.Group) (A : Glaze.Dealer.Matrix g.public.format) (Φ : Glaze.Steering.File)
    (K : keys.Key) (r : core.result.Result α Abort) (s : sign.Signer) (L : glaze_lasting_samples.store.Loaded) (y : Except Abort Out × Signer × Loaded) : Prop :=
  Alike (fun a b => OutIs (f a) b) r y.1 ∧ SignerIs g A Φ K s y.2.1 ∧ IsLoaded L y.2.2 ∧ y.2.1.On (keyOf g A K) y.2.2
theorem SignerIs.ended (I : SignerIs g A Φ K s σ) : SignerIs g A Φ K { s with pool := none } σ.ended := ⟨I.group, I.key, .none, I.last⟩
theorem SignerIs.holding (I : SignerIs g A Φ K s σ) {p P} (G : PoolIs (setting g A Φ) (keyOf g A K) p P) :
    SignerIs g A Φ K { s with pool := some p } (σ.holding P) := ⟨I.group, I.key, .some G, I.last⟩
theorem on_ended {κ} : σ.ended.On κ l := fun _ h => nomatch h
theorem SignerIs.again (I : SignerIs g A Φ K s σ) {p τ} (J : SignerIs g A Φ K { s with pool := p } τ) : SignerIs g A Φ K ⟨⟨g⟩, K, p, s.last⟩ τ :=
  ⟨rfl, rfl, J.pool, J.last⟩
/-- The store of a run is the party's. -/
theorem on_holding {Γ κ p} {P : Pool} (G : PoolIs Γ κ p P) (o : P.run.On l) : (σ.holding P).On κ l := by
  rintro _ ⟨⟩ - n
  rw [o.2 n, Pool.Run.party, getElem!_def, G.key.2.2.1]
theorem marked_eq (r : core.result.Result Unit Abort) : sign.marked r = ok (decide (r = .Err .Marked)) := by
  unfold sign.marked
  rcases r with _ | e
  · simp
  · cases e <;> simp

variable (I : SignerIs g A Φ K s σ) (hL : IsLoaded L l) (on : σ.On (keyOf g A K) l)
include I hL on
/-- The test of the store, with the three ways on. -/
theorem stored_runs {β : Type} {k : core.result.Result Unit Abort × sign.Signer → Result β} {e f} {Q : β → _ → Prop}
    (no : ∀ x, x ≠ .Marked → Runs (k (.Err x, s)) (some (.error x, σ, l)) Q)
    (mark : ∀ p P, s.pool = some p → PoolIs (setting g A Φ) (keyOf g A K) p P → Runs (k (.Err .Marked, { s with pool := none })) (some (.error (e P), σ.ended, l)) Q)
    (good : ∀ p P, s.pool = some p → σ.pool = some P → PoolIs (setting g A Φ) (keyOf g A K) p P → P.run.On l →
      (∀ j ∈ P.run.ask.set, j < l.store.n) → Runs (k (.Ok (), s)) (f P) Q) :
    Runs (s.stored L >>= k) (σ.stored l e f) Q := by
  obtain ⟨sg, sk, sp, sl⟩ := s
  obtain ⟨σp, σl⟩ := σ
  unfold sign.Signer.stored Signer.stored
  cases I.pool with
  | none => simpa [marked_eq] using no .State nofun
  | @some p P G =>
    simp only [bind_assoc, bind_tc_ok]
    have a := Load.Laws.admits p.run.load p.run.request.set.deref hL
    rw [deref_val, G.run.1.request.set, G.run.1.numbers.1] at a
    refine on_outcome a (fun x hx => ?_) fun u hx => ?_
    · simp only [hx, uncurry_apply_pair, marked_eq, bind_tc_ok, core.result.Result.Err.injEq]
      by_cases c : x = .Marked
      · subst c; simpa using mark p P rfl G
      · have := no x c
        cases x <;> first | exact absurd rfl c | simpa using this
    · have same : l.load = P.run.load := by
        unfold GlazeSamples.Loaded.admits need at hx
        split_ifs at hx with c <;> first | exact c.symm | cases hx
      have inside : ∀ j ∈ P.run.ask.set, j < l.store.n := by
        unfold GlazeSamples.Loaded.admits need at hx
        split_ifs at hx <;> first | assumption | cases hx
      simpa [hx, marked_eq] using good p P rfl rfl G ⟨same, fun n => by rw [on P rfl same n, Pool.Run.party, getElem!_def, G.key.2.2.1]⟩ inside
theorem waits_eq {p} (h : s.pool = some p) {P} (G : PoolIs (setting g A Φ) (keyOf g A K) p P) : s.waits = ok P.waiting.isSome := by
  unfold sign.Signer.waits
  simp [h, G.waits]
theorem admitted_runs {β : Type} {k : core.result.Result Unit Abort × sign.Signer → Result β} {f} {Q : β → _ → Prop}
    (no : ∀ x t τ, SignerIs g A Φ K t τ → τ.On (keyOf g A K) l → Runs (k (.Err x, t)) (some (.error x, τ, l)) Q)
    (good : ∀ p P, s.pool = some p → σ.pool = some P → PoolIs (setting g A Φ) (keyOf g A K) p P → P.run.On l → P.waiting = none →
      (∀ j ∈ P.run.ask.set, j < l.store.n) →
      Runs (k (.Ok (), s)) (f P) Q) : Runs (s.admitted L >>= k) (σ.admitted l f) Q := by
  unfold sign.Signer.admitted Signer.admitted
  rw [bind_assoc]
  refine stored_runs I hL on (fun x _ => ?_) (fun p P _ _ => ?_) fun p P e e' G o i => ?_
  · simpa using no x _ _ I on
  · simpa using no _ _ _ I.ended on_ended
  · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, waits_eq I hL on e G, check_eq]
    cases h : P.waiting
    · simpa using good p P e e' G o h i
    · simpa using no _ _ _ I on
omit on in
/-- A step of the pool is a step of the signer. -/
theorem on_pool {x : Result (core.result.Result (Vec U8) Abort × sign.Pool)} {t : Step Pool} {p P}
    (G : PoolIs (setting g A Φ) (keyOf g A K) p P) (o : P.run.On l) (calm : ∀ {y q}, t = some (y, q) → Rules.Calm P q)
    (h : Runs x t (Gave (setting g A Φ) (keyOf g A K))) : Runs (x >>= fun (r, p1) => ok (r, (⟨⟨g⟩, K, some p1, s.last⟩ : sign.Signer)))
      (t.map fun (r, q) => (r.map .send, σ.holding q, l)) fun r y => Told (some <| .Send ·) g A Φ K r.1 r.2 L y := by
  refine Glaze.Runs.map h ?_
  rintro ⟨r, p'⟩ ⟨y, P'⟩ e ⟨h1, h2⟩
  refine (spec_ok _).2 ⟨?_, ⟨rfl, rfl, .some h2, I.last⟩, hL, ?_⟩
  · cases r <;> (dsimp only at h1; subst h1; exact rfl)
  · rintro _ ⟨⟩ - n
    exact on_holding (σ := σ) G o P rfl o.1 fun c => n ((calm e).2.2 c)
omit I on in
theorem no {α : Type} (f : α → Option sign.Step) (e : Abort) {t τ} (J : SignerIs g A Φ K t τ) (o : τ.On (keyOf g A K) l) :
    Runs (ok ((.Err e : core.result.Result α Abort), t)) (some (.error e, τ, l)) fun r y => Told f g A Φ K r.1 r.2 L y := Glaze.Runs.ok ⟨rfl, J, hL, o⟩
omit I on in
theorem no' {α : Type} (f : α → Option sign.Step) (e : Abort) {t τ} (J : SignerIs g A Φ K t τ) (o : τ.On (keyOf g A K) l) :
    Runs (ok ((.Err e : core.result.Result α Abort), t, L)) (some (.error e, τ, l)) fun r y => Told f g A Φ K r.1 r.2.1 r.2.2 y := Glaze.Runs.ok ⟨rfl, J, hL, o⟩

end Refine.GlazeLevers.Sign
