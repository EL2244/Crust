import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Spec.Tokens.Shipped
import Sylvanite.Proof.Impl.Tokens.Served
import Sylvanite.Proof.Math.Final.SecureSuites
import Sylvanite.Proof.Impl.Tokens.ClosedServers
import Sylvanite.Proof.Impl.Tokens.EngineSuites
/-! The servers on api.rs play the forging game of the claims. -/
open Aeneas Aeneas.Std sylvanite_core ENNReal
namespace Sylvanite.Impl.Tok.Served
open Final hiding Bytes Gives Ledger Table
open Final.Model Sylvanite.Tok Sylvanite.Tok.Engine Sylvanite.Tok.Served Impl.Tok.Engine Code Sylvanite.Bridge Hash
open Sylvanite.Comp hiding pure

theorem mem_seed {x : Code.Str} (l48 : x.val.length = (num(digestBytes)#usize).val) : Code.bv x ∈ uniformDigest.support := by
  rw [seed_eq]
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨_, (PMF.mem_support_map_iff _ _ _).2
    ⟨fun i => (Code.bv x)[i.val]'(by simp only [Code.bv, bytesV, List.length_map, l48]; exact i.2), PMF.mem_support_uniformOfFintype _, rfl⟩, ?_⟩
  have : List.ofFn (fun i : Fin (num(digestBytes)#usize).val => (Code.bv x)[i.val]'(by simp only [Code.bv, bytesV, List.length_map, l48]; exact i.2)) = Code.bv x :=
    List.ext_getElem (by simp only [List.length_ofFn, Code.bv, bytesV, List.length_map, l48])
      fun _ _ _ => by simp only [List.getElem_ofFn]
  rw [this, toVec, dif_pos (show _ ≤ _ from fits_bv x)]
  simp [Code.bv, bytesV, Function.comp_def]

section
variable {𝒪 : List Byte → Block} [Hashing 𝒪]

/-- `Plain` holds the keys of suite `id`. -/
def Holds (id : U8) (S : Scheme Bytes (RB Bytes Block) ℕ) : Prop :=
  ∀ twice H, ∃ ρ : Runs Impl.Scheme.plain id _ H, (holdPlain id twice S).Runs ρ

open Nizk Consts Suites in
theorem holds_of {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P} {h : C.Fits} {f : ProofFits c k} {s n}
    (v : Verified s C h f) (a : Api.Refines s n) (h1 : n.maxPk < 2 ^ 20) (h2 : n.maxReq < 2 ^ 20) (Good) :
    Holds s.id (spec (C.codec (proofs C.hashes c k) (C.clCodec c).words (C.pkCodec k).words)
      Good (bridge h (proofBytes h f))) := by
  obtain ⟨cx, e, -, -, wf, L, R, -⟩ := v
  obtain ⟨cx', e', hs, a1, -, a2, a3, a4⟩ := a
  cases Result.ok_injective (e.symm.trans e')
  rw [← L.codec_env, ← hs]
  intro twice H
  have F : Facts L.env _ n := ⟨rfl, R, L.wfCl, L.wfPk, a1, a2, a3, a4, Api.api_common, derives, h1, h2⟩
  let m := api_meets (Good := Good) F twice
  have nf : ∀ a b, m.sk a b → NoFault a := fun a b r => noFault F.server r.server
  have g : (holdPlain cx.s.id twice _).Runs (runsPlain m rfl nf H) := fun s l k pk hk => by
    have hk := plain_some_ok ((PMF.mem_support_pure_iff _ _).1 hk)
    obtain ⟨x, hx, eg⟩ := Option.map_eq_some_iff.1 hk
    have l48 : x.val.length = (num(digestBytes)#usize).val := by
      by_contra n
      simp only [apiCalls, withDigest] at eg
      erw [dif_neg n] at eg
      cases Result.ok_injective eg
    have hs := mem_seed l48
    obtain ⟨o, -, ⟨_, e, -⟩ | ⟨_, b, e, -, r, -⟩⟩ := m.generate x hs <;> cases Result.ok_injective (eg.symm.trans e)
    obtain ⟨ev, ee, -⟩ := evaluator_eq F r
    exact ⟨⟨rfl, _, r⟩, _, by simp only [holdPlain]; erw [ee]; rw [Api.good, value_ok]; rfl, ee, _, r⟩
  exact ⟨_, g⟩

open Suites in
protected theorem _root_.Sylvanite.SuiteId.holds (s : SuiteId) (hv : s.verifiable) (Good) : Holds s.rust.id (spec s.codec Good s.bridge) :=
  holds_of s.verified s.api (by cases s <;> first | exact absurd hv (by decide) | decide +kernel) (by cases s <;> first | exact absurd hv (by decide) | decide +kernel) Good
end

/-- The game's servers use the scheme only to tell repeated requests. -/
theorem named_congr {Q R Leak} {S S' : Scheme Q R Leak} {M : Model Q R} (e : S.reqId = S'.reqId) (k home) :
    namedServers (M := M) S k home = namedServers S' k home := by
  have a : Tok.ask (M := M) S = Tok.ask S' := by
    have : S.note = S'.note := by funext b q r; cases q <;> simp only [Scheme.note, e]
    funext q s; simp only [Tok.ask, Scheme.noted, this]
  have b : ∀ k keys o br l s, answers (M := M) S k keys o br l s = answers S' k keys o br l s := fun k keys o br l => by
    induction l with
    | nil => intro; rfl
    | cons x l ih => intro s; simp only [answers, a, ih]
  funext ⟨O, q⟩ s
  rcases q with q | _ | _ | _
  · cases q <;> simp only [namedServers, tokenServers, a]
  all_goals simp only [namedServers, tokenServers, verdict, a, b]

section
variable {Q : Type} {R : Q → Type} {Leak Sk E σ : Type} {M : Model Q R} (i : PMF σ) (st)

theorem named_re (S : Scheme Q R Leak) (k home) : namedServers (M := M.re i st) S k home = namedServers (M := M) S k home := by
  have b : ∀ k keys o br l s, answers (M := M.re i st) S k keys o br l s = answers (M := M) S k keys o br l s :=
    fun k keys o br l => by
      induction l with
      | nil => intro; rfl
      | cons x l ih => intro s; simp only [answers, ih]; rfl
  funext ⟨O, q⟩ s
  rcases q with q | _ | _ | _
  · cases q <;> rfl
  · simp only [namedServers, tokenServers, b]
  all_goals rfl

theorem relayed_re (k) (F : Foreign Sk E) (A : M.Adv (SQ Sk E) (SQ.Ans Leak) Unit) :
    relayed (M := M.re i st) k F A = relayed (M := M) k F A := by
  have : relay (M := M.re i st) (Leak := Leak) k F = relay (M := M) k F := by
    funext q s
    rcases q with q | _ | _ | _
    · cases q <;> rfl
    all_goals rfl
  rw [relayed, this, wrap_re]; rfl
end

theorem naming_re {Leak σ} {M : Model Bytes (RB Bytes Block)} (i : PMF σ) (st) (A : M.Adv FQ (FQ.Ans Leak) Unit) :
    naming (M := M.re i st) A = naming (M := M) A := by
  have : lookUp (M := M.re i st) (Leak := Leak) = lookUp (M := M) := by funext q s; cases q <;> rfl
  rw [naming, this, wrap_re]; rfl

/-- Averaged over the hash function, the servers on serve.rs end in `W` as often as the game of
Spec/Tokens/Claims.lean on the specification `S'`, in the classical and in the quantum model. -/
theorem served_mean {T K St Sk E Leak : Type} {M : Model Bytes (RB Bytes Block)} (N : M.Slices) (h : ∀ O, Hashing O)
    (I : (Bytes → Block) → scheme.Scheme T K St Sk E) {code} {S : (Bytes → Block) → Scheme Bytes (RB Bytes Block) Leak} {S'}
    (hold : ∀ O, Holding (S O) Sk E) (run : ∀ O, ∃ ρ : Runs (I O) code (S O) O, (hold O).Runs ρ)
    (ref : ∀ O, Nonempty ((S O).Refines S' O)) (F : Foreign Sk E) (hF : ∀ O, letI := h O; F.True (I O)) (k home) (A : M.Adv (SQ Sk E) (SQ.Ans Leak) Unit) (W : Ledger → Prop) :
    mean (fun O => letI := h O; Pr (Served.ledger (M := N.slice O) (I O) (hold O) k F home A) W) =
      S'.real (won S' k home (naming (relayed k F A)) W) true := by
  rw [← N.real fun O => (ref O).some]
  refine mean_congr fun O => ?_
  let _ := h O
  obtain ⟨ρ, g⟩ := run O
  rw [served_named (M := N.slice O) (N.fixed O) g (hF O), namedLedger,
    named_congr (S' := S') (ref O).some.consts.2.2.2.2, real_map, pr_map, named_re, wrap_re, relayed_re, naming_re]
  exact (@real_true _ _ _ _ (S O) _ _ _ fun _ => Classical.propDecidable _).symm

/-- The adversary of that game makes the same calls, and two more hash queries for each redemption. -/
theorem served_within {Sk E Leak : Type} {M : Model Bytes (RB Bytes Block)} {k} (F : Foreign Sk E)
    {A : M.Adv (SQ Sk E) (SQ.Ans Leak) Unit} {n} (w : Within A (·.shape.calls) (fun _ => []) n) :
    Within (naming (relayed k F A)) (·.2.calls) (fun _ => []) { n with hash := n.hash + 2 * n.check } :=
  have c : ∀ {v : Srv → ℕ} {m}, Calls A (fun q => (q.shape.calls.map v).sum) m →
      Calls (relayed k F A) (fun q => (q.calls.map v).sum) m := fun h =>
    relayed_calls F (w := fun q => (q.calls.map _).sum) (by intros; rfl) (by intros; rfl) h
  have z := fun j => (Calls.zero (naming (relayed k F A))).mono (Nat.zero_le j)
  ⟨naming_hashes (relayed_hashes F w.hash) ((c w.check).mono_weight fun q => by
      cases q <;> simp [FQ.wRedeem, FQ.calls, Srv.wCheck]),
    naming_calls (c w.key), naming_calls (c w.upkeep), naming_calls (c w.eval), naming_calls (c w.value),
    naming_calls (c w.check), naming_calls (c w.session), naming_calls (c w.close), z _, z _, z _⟩

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (D : Data C N) (id : U8)

/-- The same for the scheme `Plain` on the API of suite `id`, with any answers under other keys. -/
def OnPlain : Prop := ∀ (M : Model Bytes (RB Bytes Block)) (X : M.Slices) twice (h : ∀ O, Hashing O) k home
    (A : M.Adv (SQ (api.Server ⊕ Table) (api.Evaluator ⊕ Bool)) (SQ.Ans (Option Bool)) Unit) W,
  mean (fun O => letI := h O
    Pr (Served.ledger (M := X.slice O) (withTables Impl.Scheme.plain) (holdPlain id twice D.spec).left k .tables home A) W) =
  (D.spec.mapLeak noAttempt).real (won (D.spec.mapLeak noAttempt) k home (naming (relayed k .tables A)) W) true

variable {D id} in
theorem on_plain (a : ∀ O h, @Holds O h id D.spec) (r : ∀ O h, @ApiRefines O h id D.spec) : OnPlain D id :=
  fun _ X tw h => served_mean X h (fun O => letI := h O; withTables Impl.Scheme.plain)
      (fun O => letI := h O; (holdPlain id tw D.spec).left) (fun O => (a O (h O) tw O).elim fun _ g => ⟨_, left_runs g⟩)
      (fun O => r O (h O) tw) _ fun O => letI := h O; tables_true

set_option maxRecDepth 8000
open Suites

protected theorem _root_.Sylvanite.SuiteId.on (s : SuiteId) (hv : s.verifiable) : OnPlain s.D s.rust.id :=
  on_plain (D := s.D) (fun O h => by exact @SuiteId.holds O h s hv s.D.Good) fun O h => by exact @SuiteId.code O h s s.D.Good
end Sylvanite.Impl.Tok.Served
