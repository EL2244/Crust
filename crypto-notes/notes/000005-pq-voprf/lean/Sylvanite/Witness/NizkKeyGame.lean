import Meta.Num
import Sylvanite.Witness.NizkForge
import Sylvanite.Witness.MoreKeySuites
import Sylvanite.Witness.Clash
import Sylvanite.Proof.Math.Live.End
import Sylvanite.Proof.Math.Live.AttemptKey
import Sylvanite.Spec.Final.Claims
/-! The key game of Spec/Final/Client.lean for clients that run another verifier on the key proof. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Witness.Cheat
open Params Suite Seeding Final Final.Scheme Final.Model Bridge Privacy Nizk Consts
open _root_.Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}

theorem ro_inst {Q : Type} {R : Q → Type} (i j : DecidableEq Q) (f f' : ∀ q, Fintype (R q))
    (n : ∀ q, Nonempty (R q)) : @ro Q R i (@unif Q R f n) = @ro Q R j (@unif Q R f' n) := by
  cases Subsingleton.elim i j; cases Subsingleton.elim f f'; rfl

abbrev KeyMsg (k : KeyCfg P) := TailB.Msg (ZMod P.q) (k.k + k.l) k.η (k.J + 0) k.ρ k.dq
abbrev KeyPart (k : KeyCfg P) := Fin k.nr ⊕ Fin k.ρ × Fin k.nb → ZMod P.q
abbrev KeyLeaf (k : KeyCfg P) := Leaf (ZMod P.q) (TailB.Row k.nr k.ρ k.nb) k.η
/-- Verifiers of the key proof, for each matrix `A`. -/
abbrev KeyVerifier (C : Consts P) (k : KeyCfg P) :=
  P.MatA → Verifier (PubKey C.hashes) (KeyMsg k) (KeyPart k) (KeyLeaf k) (Raw k.B)
abbrev KeyForger (C : Consts P) (k : KeyCfg P) := P.MatA →
  Comp (Q (PubKey C.hashes) (KeyMsg k) (KeyLeaf k) Digest)
    (Ans (PubKey C.hashes) (KeyMsg k) (KeyLeaf k) Digest (Raw k.B))
    (Option (Proof (KeyMsg k) (KeyPart k) Digest))

variable (c) in
/-- Key validation with the verifier `V`. -/
noncomputable def checkWith (V : KeyVerifier C k) (pk : PubKey C.hashes) (π : (C.full c k).pk.Proof) :
    (C.full c k).M (Option (C.full c k).ClientKey) := do
  let some A := C.toA (← hash (S := C.full c k) (.expA pk.seed)) | pure none
  if ← liftPk (S := C.full c k) (V A pk π) then
    let kid ← hash (S := C.full c k) (.kid pk π)
    pure (some ⟨kid, ⟨pk.mat, A⟩⟩)
  else pure none

open Classical in
/-- With the verifier of the specification it is the validation of the specification. -/
theorem checkWith_whole :
    checkWith c (fun A => whole (underA k C.hashes A).iop) = (C.full c k).checkKey := by
  have e : (fun A => whole (underA k C.hashes A).iop : KeyVerifier C k) =
      fun A pk π => (k.sys C.hashes).verify pk A π := by
    funext A pk π
    rw [underA_iop]; rfl
  rw [e]
  funext pk π
  refine congrArg _ (funext fun r => ?_)
  rw [show (C.full c k).H.toA r = C.toA r from rfl]
  cases C.toA r <;> rfl

variable (c) in
/-- Expands the zero seed, makes a proof for the matrices `mat` and encodes the key. -/
noncomputable def forgeKey (mat : P.PubMat) (G : KeyForger C k) : (C.seeded c k).M (Option Final.Bytes) :=
  (C.seeded c k).lift do
    let some A := C.toA (← hash (S := C.full c k) (.expA (0 : Digest))) | pure none
    Option.map (fun π => (C.wire c k).pk (⟨(0 : Digest), mat⟩, π)) <$> liftPk (S := C.full c k) (G A)

variable (T : Setting C (proofs C.hashes c k))

noncomputable abbrev validating (V : KeyVerifier C k) := changed T.W (checkWith c V) (C.full c k).finalize id

/-- The probability that clients with the verifier `V` lose the key game. A key counts as good if
it has a witness. -/
noncomputable def keyLoss (V : KeyVerifier C k) (A : Env Rom ℕ Unit) : ℝ≥0∞ :=
  (scheme T.W (validating T V) T.Good T.β).keyAdv
    (fun pk r => (hasWitness (validating T V) T.Good pk r).subst T.β.lower) A

open Classical in
/-- For the real verifier this is the probability in the claim. -/
theorem keyLoss_whole (A) : keyLoss T (fun A => whole (underA k C.hashes A).iop) A =
    (scheme T.W (attempts T.W) T.Good T.β).keyAdv
      (fun pk r => (goodKey T.W T.Good pk r).subst T.β.lower) A := by
  rw [keyLoss, validating, checkWith_whole, changed_id, hasWitness_attempts]

/-- The field `key` of `Secure` is false for these clients. It does not depend on the numbers. -/
def KeyFails (V : KeyVerifier C k) : Prop :=
  ∀ n : Numbers, ¬ ∀ A m t, AtClients A m → m.work ≤ t → keyLoss T V A ≤ n.client 0 t

/-- `h` hash calls and one load. -/
def oneLoad (h : ℕ) : Count := ⟨h, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩

theorem at_loader {gen : Comp Final.Bytes (RB Final.Bytes Block) (Option Final.Bytes)} {h}
    (hq : gen.QBound h) :
    AtClients (keyLoader (M := Rom) (Leak := ℕ) gen fun b => [.full b none]) (oneLoad h) := by
  have z : ∀ (w : Cli (List Final.Bytes) → ℕ) n, (∀ l, w (.load l) ≤ n) →
      Calls (keyLoader (M := Rom) (Leak := ℕ) gen fun b => [.full b none]) w n := fun w n hw => by
    refine ((Calls.alone _ _).bind (m := n) fun o => ?_).mono (by simp)
    cases o
    · exact .pure _ _ _
    · exact ((Calls.call _ _).bind fun _ => (.pure _ _ _ : Calls _ _ 0)).mono (by simpa using hw _)
  refine ⟨hashes_loader hq _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact z _ _ fun _ => by simp [oneLoad, Cli.shape, Cli.wLoad, Cli.wStart, Cli.wFinish]

variable {T} (hW : T.W = C.wire c k) (h : C.Fits) (f : ProofFits c k) (s : C.Small c k)
  (hA : Pr (PMF.uniformOfFintype (C.full c k).H.RA) (fun r => C.toA r = none) ≤ 1 / 2 ^ 200)
  {V : KeyVerifier C k} {G : KeyForger C k} {mat : P.PubMat} {ε : ℝ≥0∞}

open Classical in
include hA in
theorem forgeKey_fails {ok} (hG : ∀ A, Forges (V A) ok (G A) ⟨(0 : Digest), mat⟩ 0 ε) :
    Pr (Rom.run (hon ((forgeKey c mat G).subst T.β.read))) (· = none) ≤ ε + 1 / 2 ^ 200 := by
  rw [rom_hon, Clash.out_read, out, run_rom, forgeKey, run_lift_quiet, PMF.map_comp, Pr_map,
    Comp.run_bind, run_hash_rom, pr_bind_ex]
  swap
  · refine Cost.bind0 (Cost.ask _) fun r => ?_
    split
    exacts [(Cost.subst (w := fun _ => 0) (w' := Suite.wKid) (fun _ => Cost.ask _) (Cost.zero _)).map _, .pure _ _]
  refine le_trans (ex_mono (g := fun o => ε + if C.toA o.1 = none then 1 else 0) _ fun o ho => ?_) ?_
  · obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    dsimp only
    cases C.toA o.1 with
    | none => exact (Pr_le_one ..).trans (by simp)
    | some A =>
      erw [run_map, Pr_map, Suite.run_liftPk, Pr_map]
      refine le_trans (Pr_mono' _ (F := fun o => o.1 = none) fun o h => by simpa using h) ?_
      refine le_trans (le_of_eq ?_) (((hG A).fails [] le_rfl).trans le_self_add)
      exact congrArg (fun h => Pr (Comp.run h (G A) []) _) (ro_inst ..)
  · rw [ex_add, ex_const]
    refine add_le_add le_rfl (le_trans (le_of_eq ?_) hA)
    rw [pr_eq_ex, ex_map]
    erw [ex_map]
    congr!

open Classical in
include hW h f s hA in
theorem keyAdv_ge
    (hG : ∀ A, Forges (V A) (Sendable (C.pkCodec k) k.l k.logD) (G A) ⟨(0 : Digest), mat⟩ 0 ε)
    (hm : ∀ A, ¬ ∃ w : P.PkWit, w.Encrypts ⟨mat, A⟩ ∧ T.Good w)
    {gen : Comp Final.Bytes (RB Final.Bytes Block) (Option Final.Bytes)}
    (he : ∀ O, gen.eval O = ((forgeKey c mat G).subst T.β.read).eval (R := RB Final.Bytes Block) O) :
    1 - (ε + 1 / 2 ^ 200) ≤ keyLoss T V (keyLoader gen fun b => [.full b none]) := by
  refine le_keyAdv _ Pointwise.rom (by
    have := forgeKey_fails (T := T) hA hG
    rwa [rom_hon, ← ro_eq_of_eval _ fun O _ => he O, ← rom_hon] at this) fun O b hb => ?_
  rw [May, he, ← liftR_lower] at hb
  replace hb := may_liftR (may_lower.1 hb)
  rw [May, forgeKey, eval_lift, Comp.eval_bind, eval_hash, PMF.pure_bind] at hb
  set H := induced (zf (T.ext O))
  split at hb
  swap; · cases may_pure hb
  rename_i A eA
  obtain ⟨_ | π, hπ, e⟩ := may_map hb
  · cases e
  obtain rfl := Option.some.inj e
  erw [May, eval_liftPk] at hπ
  obtain ⟨a, wf, sb⟩ := (hG A).accepts _ π hπ
  have hc : Final.cut (T.W.pk (⟨(0 : Digest), mat⟩, π)) = T.W.pk (⟨(0 : Digest), mat⟩, π) := by
    have h1 := (pk_sizes s).words (pkCodec_ok h f) wf
    have h3 := s.pk; have h4 := s.body
    change _ ≤ num(digestWords + 1) + 3 * _ + _ + _ at h1
    exact cut_of_lt (by rw [hW, len_wire_pk]; dsimp only; omega)
  have v : Gives H (checkWith c V ⟨(0 : Digest), mat⟩ π)
      (some ⟨H (.inl (.kid ⟨(0 : Digest), mat⟩ π)), ⟨mat, A⟩⟩) := by
    simp only [Gives, checkWith, Comp.eval_bind, eval_hash, PMF.pure_bind, eA]
    erw [eval_liftPk, a, PMF.pure_bind]
    simp; rfl
  have g : Gives (zf (T.ext O)) ((validating T V).validate (T.W.pk (⟨(0 : Digest), mat⟩, π)))
      (0, some ⟨H (.inl (.kid ⟨(0 : Digest), mat⟩ π)), ⟨mat, A⟩⟩) := by
    unfold Gives validating changed
    dsimp only
    erw [hc, Function.partialInv_left T.pk_inj, Comp.eval_map, eval_induced, v, PMF.pure_map]
  rw [← hW]
  refine lost_good (l := 0) (ck := ⟨H (.inl (.kid ⟨(0 : Digest), mat⟩ π)), ⟨mat, A⟩⟩)
    ((T.eval_subst_lower ..).trans ?_) fun hb => ?_
  · change (expect none <$> liftR ((validating T V).validate _)).eval (T.ext O) = _
    rw [Comp.eval_map, eval_zf, g, PMF.pure_map]; rfl
  · obtain ⟨o, ho, hb⟩ := may_bind (may_liftR (may_lower.1 hb))
    obtain rfl := may_eq ho g
    exact hm _ (of_decide_eq_true (may_pure hb).symm)

/-- An attacker with `q` hash calls that beats the bound refutes the claim. -/
theorem keyFails_of {gen : Comp Final.Bytes (RB Final.Bytes Block) (Option Final.Bytes)} {q : ℕ}
    (hq : gen.QBound q) {p : ℝ≥0∞} (hp : p ≤ keyLoss T V (keyLoader gen fun b => [.full b none]))
    (hn : 4 * (q + 2 ^ 13 : ℕ) / 2 ^ num(level) + ((q + 2 ^ 13 : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ num(digestBits - 8) < p) :
    KeyFails T V := fun n H =>
  (hp.trans (H _ _ (q + 2 ^ 13) (at_loader hq) (by simp [Count.work, oneLoad]))).not_gt
    (by simpa [Numbers.client] using hn)

theorem qbound_forgeKey {w q : ℕ} (hw : ∀ q, Fintype.card (T.β.I q) ≤ w) (h1 : 1 ≤ w)
    (hq : ∀ A, (G A).QBound q) : ((forgeKey c mat G).subst T.β.read).QBound (w * (1 + q)) := by
  rw [← liftR_lower]
  refine qb_lower hw h1 (Cost.liftR ?_)
  rw [forgeKey, Seeding.lift, Comp.subst_bind]
  refine Cost.bind (Cost.ask _) fun r => ?_
  split
  swap; · exact .pure _ _
  unfold liftPk
  erw [subst_map, subst_subst]
  exact (Cost.subst (fun _ => Cost.ask _) (hq _)).map _

end Sylvanite.Witness.Cheat
