import Nunatak.Engine.Keygen.Witness.Signed
/-! # The keys in the digest

The heads of the digests can be written one to one (`HeadsMet`). As a control, a digest that ignores the head lets a signature from an
import carry ciphertexts of the adversary's choice through the check (`BlindLends`). The two terms of EUF-CMA can be 0 (`IdleZero`).
`Sizes` sums the two numbers of the binding. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Signed.Witness
open Classical Function Common Nunatak.Protocol
open Bind (third_facts)
open Nunatak.Whole (leaves_all leaves_bind leaves_map)

/-- **The heads can be written one to one**, if the public keys are countable and a ciphertext exists. The keys of the stock game of
ML-DSA-65 are countable, but hold their matrix. `Whole.Signed.Witness.at_design` writes keys that are bytes. -/
def HeadsMet : Prop := (∀ (κ : Kem) (Γ : Scheme) [Countable Γ.PK] [Nonempty κ.CT], ∃ pt : Head Γ → Cts κ, Injective pt) ∧
  ∀ H expandA full P, Countable ((World.plain H expandA).mldsa full Stock.key P 55).PK
/-- **Control: the digest must read the head.** Let the digest be a function `f` of the roles and the broadcasts alone, and let each
honest party answer with a signature that verifies. Take an instance of party `i` in round 2 that holds the digest of some roles and
broadcasts, and any ciphertexts that the other honest party has not signed with it. The adversary has that party sign them for an
import on the same roles and broadcasts, and delivers them. Then the check passes on a message that is forged and lent, on all
draws and answers. The claim starts from such a state, which `Completes` passes through, and ends at the check. -/
def BlindLends : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Γ : Scheme) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L)
    (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G)
    (expandA : Rho → Mat) (c i : Party) (code : Party → Said κ → Bytes) (f : Roles → (Party → Hello κ) → Str64) (pk : Party → Γ.PK)
    (sg : Party → Bytes → Option Γ.Sig) (r : Run G κ Γ (Yb × Wire.Link L)) (ρ : Roles) (hs : Party → Hello κ) (cts : Cts κ)
    (bad : Option (Msg G κ)), i ≠ c → (∀ pk m σ, NoDraw (Γ.verify pk m σ)) → Valid c pk sg → (r.run.party i).stage = 2 →
    ¬ (r.run.party i).stopped → r.note.digest i = some (f ρ hs) → said c r.base (third i c) ≠ some (f ρ hs, cts) →
    Leaves (fun y => Forged (y.2.map Run.note) ∧ Lent (y.2.map Run.note)) ((do
      let σ ← asks (Yb := Yb) (.other (third i c) (.inr (0, ((true, pk), ρ, hs), cts)))
      asks (.deliver 0 i bad none (pk c) (f ρ hs) (σ.map ((f ρ hs, cts), ·)) fun _ => none)).serve
      (hostAt c code C nm Mac F expandA (fun _ => Bind.byFunction f) pk sg) [r])
/-- A toy scheme with no key, whose signatures differ from the fixed pair that a forger outputs when it found nothing. -/
abbrev tagged : Scheme :=
  let tag : Bytes := Classical.arbitrary Bytes ++ [0]
  ⟨Unit, Unit, Bytes, pure ((), ()), fun _ m => pure (some (tag ++ m)), fun _ m σ => pure (σ = tag ++ m)⟩
/-- **Control: the terms of EUF-CMA are not 1 by construction.** At this scheme, which is sure, they are 0 for an adversary that asks
nothing. -/
def IdleZero : Prop := Sure tagged ∧
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
    (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (c : Party)
    (code : Party → Said κ → Bytes) (dg : Digest G κ tagged) (α : Type) (a : α),
    forgeries (Yb := Yb) c code C nm Mac F expandA dg (pure a) = 0
/-- **Sizes.** At `2^128` calls, `2^64` deliveries and other asks to sign, and `2^20` runs, the two numbers of the binding sum to a value
between `2^-215` and `2^-214`. -/
def Sizes : Prop := let x : ℝ := (2 ^ 128 + 301 * 2 ^ 64) ^ 2 / 2 ^ 512 + (2 ^ 20) ^ 2 / 2 ^ 255; 1 / 2 ^ 215 < x ∧ x < 1 / 2 ^ 214

theorem headsMet : HeadsMet := by
  refine ⟨fun κ Γ _ _ => ?_, fun _ _ _ _ => (inferInstance : Countable ((Rho × Mat) × Vec 6 Fq))⟩
  obtain ⟨e, he⟩ := exists_injective_nat (Head Γ)
  exact ⟨fun h => List.replicate (e h) (Classical.arbitrary _), fun a b x => he (by simpa using congrArg List.length x)⟩
theorem blindLends : BlindLends := by
  intro G κ Γ Yb _ _ L C nm Mac F expandA c i code f pk sg r ρ hs cts bad hi hv ok st live own new
  obtain ⟨n₁, -, -⟩ := third_facts i c hi
  obtain ⟨σ, e, v⟩ := ok _ n₁ (code (third i c) (f ρ hs, cts))
  let r' : Run G κ Γ (Yb × Wire.Link L) := { r with note := { r.note with abroad := (((true, pk), ρ, hs), f ρ hs) :: r.note.abroad } }
  have first : hostAt c code C nm Mac F expandA (fun _ => Bind.byFunction f) pk sg
      (.inr (.other (third i c) (.inr (0, ((true, pk), ρ, hs), cts)))) [r] = pure (some σ, [r']) := by
    have no : ¬ (third i c = c ∨ ¬ Foreign c pk (true, pk)) := fun x => x.elim n₁ fun y => y (.inl rfl)
    simp only [hostAt, host, List.getElem?_cons_zero, if_neg no, Bind.byFunction, via_pure, pure_bind, via_map, outerCall, via_call,
      answers, e]
    rfl
  have go : ¬ (i = c ∨ (r'.run.party i).done) := fun x => x.elim hi fun y => y.elim live fun z => by
    rw [show (r'.run.party i).stage = 2 from st] at z; omega
  simp only [serve_seq, asks, outerCall, serve_call, first, pure_bind, Option.map_some,
    host_deliver c code C nm Mac F expandA _ pk sg [r'] r' i _ _ _ _ _ _ hv (k := 0) rfl go]
  have pass : Ok c code pk r' i (f ρ hs) (some ((f ρ hs, cts), σ)) := ⟨st, own, rfl, by dsimp only; rw [v]; trivial⟩
  have none : origin c code pk [r'] r' i (f ρ hs) (some ((f ρ hs, cts), σ)) = none := by
    rw [origin, if_pos pass, Option.bind_some, source, List.findIdx?_singleton, if_neg]
    exact fun x => new (of_decide_eq_true x)
  refine leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun y _ => leaves_map _ (leaves_all (fun g => ?_) _)
  have fo : (ends c code pk sg [r'] r' i bad .none (pk c) (f ρ hs) (some ((f ρ hs, cts), σ)) y g).2.note.forged i =
      some ((f ρ hs, cts), σ) := by simp only [ends, if_pos (And.intro pass none), update_self]
  exact ⟨⟨_, List.mem_singleton.2 rfl, i, by rw [fo]; rfl⟩,
    _, List.mem_singleton.2 rfl, i, _, fo, _, List.mem_singleton.2 rfl, _, List.mem_cons_self, rfl⟩
theorem idleZero : IdleZero := by
  refine ⟨fun m => ⟨_, rfl, congrArg pure (eq_self _)⟩, fun G κ Yb _ _ L C nm Mac F expandA c code dg α a => ?_⟩
  have one (j : Party) : tagged.euf .closed (toEuf (Yb := Yb) c code C nm Mac F expandA dg j (pure a)) = 0 := by
    have e : tagged.euf .closed (toEuf (Yb := Yb) c code C nm Mac F expandA dg j (pure a)) = Env.closed.Pr (pure
        ((Classical.arbitrary Bytes = Classical.arbitrary Bytes ++ [0] ++ []) ∧ ([] : Bytes) ∉ ([] : List (Bytes × Option Bytes)).map Prod.fst)) := rfl
    have no : ¬ ((Classical.arbitrary Bytes = Classical.arbitrary Bytes ++ [0] ++ []) ∧
        ([] : Bytes) ∉ ([] : List (Bytes × Option Bytes)).map Prod.fst) := fun h => by simpa using congrArg List.length h.1
    rw [e, eq_false no]
    simp [Env.Pr, Env.law, Env.closed, Env.fixed, lawWith, pure, PMF.pure_map]
  rw [forgeries, one, one, add_zero]
theorem sizes : Sizes := by
  have : (2 : ℝ) ^ 512 = 2 ^ 256 * 2 ^ 256 := by rw [← pow_add]
  unfold Sizes
  rw [this]
  norm_num
end Nunatak.Engine.Keygen.Signed.Witness
