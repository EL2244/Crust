import Sylvanite.Proof.Math.Uc.QCores
import Sylvanite.Proof.Math.Uc.QFree
import Sylvanite.Proof.Math.Uc.QSetting
import Sylvanite.Proof.Math.Uc.InstSuites
import Sylvanite.Proof.Math.Uc.InstApart
import Sylvanite.Proof.Math.Quantum.QClients
import Sylvanite.Proof.Math.Quantum.KdfSuites
import Sylvanite.Proof.Math.Quantum.ClaimSuites
import Sylvanite.Spec.Uc.QOutside
/-! The lazy scheme asks no foreign string, and its cores in the quantum random-oracle model. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Bridge Consts Nizk Seeding Hash Quantum
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P}

theorem tagged {b : Bytes} (h : C.Fits) {k i : ℕ} (hk : k < 256) (hi : i < 2 ^ 32)
    (e : wordAt b 0 = tg C.id k i) : ¬ free C b := by
  have := h.id
  rw [free, e, toNat_tg h.id hk hi]; omega

theorem leaves_subst {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {p : α → Prop}
    (g : ∀ q, Comp Q' R' (R q)) {c : Comp Q R α} (h : Cl.Leaves p c) : Cl.Leaves p (c.subst g) := by
  induction c with
  | pure a => exact h
  | query q k ih => exact .bind_all _ fun r => ih r (h r)
  | sample μ k ih => exact fun r => ih r (h r)

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}

theorem not_free_enc (h : C.Fits) (f : ProofFits c k) (x) :
    ¬ free C ((bridge h (proofBytes h f)).enc x) := by
  rcases x with ⟨(q | q | q) | q, i⟩
  · have hx := C.hTag_mem _ ⟨q, i⟩
    exact tagged h (by have := hx.1; simp at this; omega) hx.2 (C.wordAt_hEnc _ _ ⟨q, i⟩)
  · obtain ⟨j, n, hj, hn, e⟩ := (C.clCodec c).toWire.enc_tag ⟨q, i⟩
    exact tagged h (by omega) hn (e.trans (C.tag_dom 0x40 j n))
  · obtain ⟨j, n, hj, hn, e⟩ := (C.pkCodec k).toWire.enc_tag ⟨q, i⟩
    exact tagged h (by omega) hn (e.trans (C.tag_dom 0x80 j n))
  · have hx := xTag_mem _ h ⟨q, i⟩
    exact tagged h (by have := hx.1; simp at this; omega) hx.2 (C.wordAt_xEnc _ _ ⟨q, i⟩)

open Classical in
theorem cost_lazyRead_outside (h : C.Fits) (f : ProofFits c k) (q) :
    (lazyRead (bridge h (proofBytes h f)) q).Cost (fun b => if outside C b then 1 else 0) (wStr q) := by
  set v : Bytes → ℕ := fun b => if outside C b then 1 else 0
  have u : ∀ b, (askUsed b).Cost v (v b) := fun b => by
    unfold askUsed; split; exacts [Cost.ask _, .pure _ _]
  have z : ∀ b, ¬ free C b → v b = 0 := fun b e => if_neg fun o => e o.1
  have r : ∀ q, (((bridge h (proofBytes h f)).read q).subst askUsed).Cost v 0 := fun q =>
    (read_zero _ q fun i => z _ (not_free_enc h f _)).subst u
  have n : ∀ B sys g d n, sys + 6 < 256 → (askNonce B (domOf C sys) g d n).Cost v 0 := fun B sys g d n hs => by
    have s : ∀ j, (askUsed (streamIn (tag (domOf C sys + 6) 0) d (BitVec.ofNat 64 n) j)).Cost v 0 := fun j =>
      (u _).mono (z _ (tagged h hs (by norm_num) ((wordAt_zero ..).trans (C.tag_dom sys 6 0)))).le
    refine Cost.bind (n := 0) (m := 0) (s _) fun _ => ?_
    dsimp only; split
    swap; · exact .pure _ _
    refine Cost.bind (n := 0) (m := 0) ?_ fun _ => .pure _ _
    generalize num(nonceBlocks) = m
    induction m with
    | zero => exact .pure _ _
    | succ m ih => exact Cost.bind (n := 0) (m := 0) ih fun _ => (s _).map _
  rcases q with b | (q | (q | _ | _) | (q | _ | _)) | q
  · exact (Cost.ask (R := RB Bytes Block) b).mono (by simp only [v, wStr, Sum.elim_inl]; split <;> simp)
  all_goals first | exact n _ _ _ _ _ (by norm_num) | exact r _

variable {T : Final.Setting C (proofs C.hashes c k)} (s : Std T)
include s

theorem Std.off {α} {p : Comp (TQ C _) (TR C _) α} (h : p.Cost wStr 0) :
    Off (outside C) (p.subst (lazyRead T.β)) := by
  rw [s.β]; exact h.subst (cost_lazyRead_outside _ s.fits)

theorem Std.offAll : OffAll (outside C) (T.sch.lower (lazyRead T.β)) := by
  have f := free_typed T.W T.Good (attempts T.W)
  exact {
    derive := fun m l => ((Cost.ask (R := RB Bytes Block) _).mono
      (if_neg fun o : outside C _ => o.2 m l rfl).le).map _
    keyGen := fun _ => s.off (by simp only [Setting.sch, typed]; split; exacts [.pure _ _, free_liftR _])
    upkeep := fun _ => s.off ((free_liftR _).map _)
    blindEval := fun _ _ _ => s.off (free_liftR _)
    evaluate := fun _ _ _ => s.off ((free_liftR _).map _)
    verify := fun _ _ _ _ => s.off (free_liftR _)
    validate := fun _ _ => s.off (f.validate ..)
    stored := fun _ _ => s.off (f.stored ..)
    blind := fun _ _ _ => s.off (f.blind ..)
    finalize := fun _ _ => s.off (f.finalize ..) }

/-- The proof's setting for the lazy scheme. -/
theorem Std.wrap (M : Reg Bytes) : Wrap.Setting (T.sim.lower (lazyRead T.β)) (T.lst.left (lazyRead T.β))
    ((lazyAux T).kit encD) (lazyAux T).reply (lazyAux T).setLens (Qrom M)
    (2 ^ 41) (2 ^ 30) (2 ^ 38) (2 ^ 30 + 2 ^ 23) 32 67 :=
  s.setting.wrap (Model.Pointwise.qrom _ M) rfl fun st r =>
    leaves_subst _ (clientSim_few T.W T.Good st r)

theorem Std.cores {b : ℕ} (h : T.QClientCores b) (ha : T.Apart) (hp : 2 ^ num(fpBits) ≤ P.p) {εF}
    (hf : T.sch.FreshCore T.model εF) (M : Reg Bytes) :
    let S := T.sch.lower (lazyRead T.β)
    Wrap.SimFull S (T.sim.lower (lazyRead T.β)) (Qrom M) (fun qH qL qS qF => qS * (2 ^ b)⁻¹ +
      qsimRest (tCli (2 ^ 10) (2 ^ 40) (2 ^ 8) qH qL qS qF + 2 ^ 10) +
      2 * qcollRest (tCli (2 ^ 10) (2 ^ 40) (2 ^ 8) qH qL qS qF + 2 ^ 10)) ∧
    S.ZeroCore (Qrom M) (T.lst.left (lazyRead T.β)) Claim.zeroBound ∧
    S.KeyCore (Qrom M) (fun _ _ => pure true) Claim.bindBound ∧
    S.KdfCore (Qrom M) (fun T u => (8 * u * (T + u) : ℕ) / 2 ^ num(digestBits / 2)) ∧ S.FreshCore (Qrom M) εF :=
  have p := Model.Pointwise.qrom (RB Bytes Block) M
  ⟨Wrap.simFull_lower p s.agrees (Setting.QClientCores.closed (k := ⟨0, b, 0⟩) M h),
    Wrap.zeroCore_lower p s.agrees fun A qH u n a =>
      (T.q_zeroCore M C.spread A qH u n a).trans (Claim.badErr_le hp _),
    Wrap.keyCore_lower p s.agrees (h.bind M),
    Wrap.kdfCore_lower p s.agrees (Setting.q_kdfCore_closed ha _ M),
    Wrap.freshCore_lower p s.agrees (Scheme.freshCore_qrom hf)⟩

end Sylvanite.Final.Uc
