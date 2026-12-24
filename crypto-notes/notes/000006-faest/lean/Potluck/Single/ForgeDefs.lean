import Potluck.Single.Defs
import Faest.Proof.SufInv
import Faest.Proof.SufWalk
/-! What the FAEST′ verifier reads from the oracle. -/
namespace Faest.Single.Forge
open Prog hiding pure bind
open Ctx
variable {C : Ctx}

/-- The values that the verifier computes before it uses the message. -/
structure View (C : Ctx) where
  lbl : C.Mu
  iv : BitVec 128
  uh : BitVec (3 * C.P.lam)
  rc : C.Recon
  ch1 : C.Ch1
  ch2 : C.Ch2

structure Reads (c : Cache C.P.M) (pk : PK C.P) (σ : Signature C.P) (v : View C) : Prop where
  lbl : evalIn c (C.label pk) = some v.lbl
  iv : evalIn c (C.hash .H4 (C.zH4 σ.ivpre v.lbl) 128) = some v.iv
  uh : evalIn c (C.uhash v.iv) = some v.uh
  rc : evalIn c (C.reconstruct v.iv v.uh (σ.ch3.setWidth _) σ.coms σ.nodes.toList σ.c σ.cmult) = some v.rc
  ch1 : evalIn c (C.hash .H21 (C.z1 v.lbl v.rc.com σ.c σ.cmult σ.ivpre) _) = some v.ch1
  ch2 : evalIn c (C.hash .H22 (C.z2 v.ch1 σ.ut (C.dTilde v.ch1 v.rc (C.delta (σ.ch3.setWidth _)) σ.ut) σ.d) _)
    = some v.ch2

theorem Reads.grow {c c' : Cache C.P.M} {pk σ} {v : View C} (h : Reads c pk σ v) (hx : Ext c c') :
    Reads c' pk σ v :=
  ⟨(evalIn_ext hx h.lbl).1, (evalIn_ext hx h.iv).1, (evalIn_ext hx h.uh).1, (evalIn_ext hx h.rc).1,
    (evalIn_ext hx h.ch1).1, (evalIn_ext hx h.ch2).1⟩

/-- The verifier's input to `H₂³`. -/
def lastInput (pk : PK C.P) (σ : Signature C.P) (v : View C) (mu : C.Mu) : Bits :=
  C.z3' v.ch2 (C.owfVerify pk σ.d v.rc.Q v.rc.qbar v.ch2 (C.delta (σ.ch3.setWidth _)) (C.addMu mu σ.a) ::
    (C.addMu mu σ.a).toList) mu σ.ctr

def leavesOf (σ : Signature C.P) (v : View C) : List (List (C.Key × C.Com)) :=
  C.leaves v.uh v.iv (C.openedKeys v.iv (σ.ch3.setWidth _) σ.nodes.toList)

/-- Some opened leaf has a second preimage with a different seed. -/
def Ambiguous (σ : Signature C.P) (v : View C) : Prop :=
  ∃ i j, i < C.P.tau ∧ j < C.P.N i ∧ j ≠ C.idx (σ.ch3.setWidth _) i ∧ ∃ r' : C.Key,
    let r := (C.openedKeys v.iv (σ.ch3.setWidth _) σ.nodes.toList).getD (C.P.pos i j) 0
    (C.leafCommit v.uh v.iv i r').2 = (C.leafCommit v.uh v.iv i r).2 ∧
      (C.leafCommit v.uh v.iv i r').1 ≠ (C.leafCommit v.uh v.iv i r).1

/-- The queries to `H₅` give a valid key. -/
def Extractable (c : Cache C.P.M) (pk : PK C.P) (σ : Signature C.P) (v : View C) : Prop :=
  C.validKey pk (σ.d.setWidth _) = true ∨
  ∃ e X a, e < C.P.nmult ∧ (⟨.H5, C.h5Input v.iv e X⟩, a) ∈ c ∧
    C.validKey pk (X ^^^ ((C.labels (C.verifierCols (σ.ch3.setWidth _) σ.c
      (C.streams v.iv (leavesOf σ v)))).getD e 0 ^^^ σ.d.setWidth _)) = true

def Unsound' (C : Ctx) (pk : PK C.P) (c : Cache C.P.M) : Prop :=
  ∃ (σ : Signature C.P) (v : View C) (mu : C.Mu), Reads c pk σ v ∧ C.grindOk σ.ch3 = true ∧
    evalIn c (C.hash .H23 (lastInput pk σ v mu) C.P.lam) = some σ.ch3 ∧ ¬ Ambiguous σ v ∧ ¬ Extractable c pk σ v

theorem addMu_addMu (mu : C.Mu) (a : Vector C.K 6) : C.addMu mu (C.addMu mu a) = a := by
  apply Vector.ext; intro i hi
  have e (x y : C.K) : x + y + y = x := by rw [GF.add_assoc, GF.add_self, GF.add_zero]
  match i, hi with
  | 0, _ => exact e _ _
  | 1, _ => exact e _ _
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl

theorem lastInput_inj {pk : PK C.P} {σ σ' : Signature C.P} {v v' : View C} {mu mu'}
    (h : lastInput pk σ v mu = lastInput pk σ' v' mu') : v.ch2 = v'.ch2 ∧ σ.a = σ'.a ∧ mu = mu' ∧ σ.ctr = σ'.ctr := by
  unfold lastInput z3' at h; simp only [List.append_assoc] at h
  obtain ⟨h1, ha⟩ := toBits_append_inj h
  obtain ⟨h2, hb⟩ := bitsK_append_inj (by simp) ha
  obtain ⟨rfl, hc⟩ := toBits_append_inj hb
  have := congrArg (C.addMu mu) (vec_toList_inj (List.cons.inj h2).2)
  rw [addMu_addMu, addMu_addMu] at this
  exact ⟨h1, this, rfl, toBits_injective hc⟩

theorem noCoin_label (pk) : NoCoin (C.label pk) := Ctx.noCoin_hash _ _ _
theorem noCoin_digest (pk msg) : NoCoin (C.digest pk msg) := Ctx.noCoin_hash _ _ _
theorem label_no23 (pk) : AtMost (S := C.O) (hasTag .H23) (C.label pk) 0 := hash_no23 (by decide) _ _
theorem digest_no23 (pk msg) : AtMost (S := C.O) (hasTag .H23) (C.digest pk msg) 0 := hash_no23 (by decide) _ _

theorem noCoin_verifyPrime (pk msg σ) : NoCoin (C.verify' pk msg σ) := by
  unfold verify'
  refine (noCoin_digest _ _).bind fun _ => (noCoin_label _).bind fun _ => (Ctx.noCoin_hash _ _ _).bind fun _ => ?_
  dsimp only
  split
  · trivial
  refine (Ctx.noCoin_uhash _).bind fun _ => ?_
  split
  · trivial
  exact (noCoin_reconstruct' _ _ _ _ _ _ _).bind fun _ => (Ctx.noCoin_hash _ _ _).bind fun _ =>
    (Ctx.noCoin_hash _ _ _).bind fun _ => (Ctx.noCoin_hash _ _ _).bind fun _ => trivial

/-- An accepting run reads its last hash from the genuine oracle or from the programmed points `P`. -/
theorem verify_reads {P c : Cache C.P.M} (hP : ∀ e ∈ P, hasTag .H23 e.1 = true) {pk msg σ}
    (hv : evalIn (P ++ c) (C.verify' pk msg σ) = some true) :
    ∃ (v : View C) (mu : C.Mu), Reads c pk σ v ∧ evalIn c (C.digest pk msg) = some mu ∧ C.grindOk σ.ch3 = true ∧
      C.openingOk (σ.ch3.setWidth _) σ.nodes.toList = true ∧
      (evalIn c (C.hash .H23 (lastInput pk σ v mu) C.P.lam) = some σ.ch3 ∨
        ∃ e ∈ P, lastInput pk σ v mu = e.1.inp ∧ σ.ch3 = e.2.setWidth _) := by
  unfold verify' at hv
  simp only [bind_eq, pure_eq, evalIn_bind_eq_some] at hv
  obtain ⟨mu, h0, lbl, h1, iv, h2, hv⟩ := hv
  rw [evalIn_append_avoid hP (digest_no23 _ _)] at h0
  rw [evalIn_append_avoid hP (label_no23 _)] at h1
  rw [evalIn_append_avoid hP (hash_no23 (by decide) _ _)] at h2
  split at hv
  · simp at hv
  rename_i hg
  obtain ⟨uh, h3, hv⟩ := evalIn_bind_eq_some.1 hv
  rw [evalIn_append_avoid hP (uhash_no23 _)] at h3
  split at hv
  · simp at hv
  rename_i ho
  simp only [evalIn_bind_eq_some] at hv
  obtain ⟨rc, h4, ch1, h5, ch2, h6, ch3, h7, hv⟩ := hv
  rw [evalIn_append_avoid hP (reconstruct_no23 _ _ _ _ _ _ _)] at h4
  rw [evalIn_append_avoid hP (hash_no23 (by decide) _ _)] at h5 h6
  simp only [evalIn_pure, Option.some.injEq, beq_iff_eq] at hv
  refine ⟨⟨lbl, iv, uh, rc, ch1, ch2⟩, mu, ⟨h1, h2, h3, h4, h5, h6⟩, h0, by simpa using hg, by simpa using ho, ?_⟩
  obtain ⟨a3, ha3, e3⟩ := evalIn_hash_eq_some.1 h7
  rw [List.lookup_append] at ha3
  rcases Option.or_eq_some_iff.1 ha3 with hl | ⟨-, hl⟩
  · exact .inr ⟨_, mem_of_lookup hl, rfl, (e3.trans hv).symm⟩
  · exact .inl (evalIn_hash_eq_some.2 ⟨a3, hl, e3.trans hv⟩)

/-- Without collisions, equal last inputs and challenges force equal signatures up to the node keys. -/
theorem reads_inj {c : Cache C.P.M} (hc : ¬ C.ColS c) {pk σ σ' mu mu'} {v v' : View C}
    (h : Reads c pk σ v) (h' : Reads c pk σ' v') (hz : lastInput pk σ' v' mu' = lastInput pk σ v mu)
    (h3 : σ'.ch3 = σ.ch3) :
    { σ' with nodes := σ.nodes } = σ ∧ ∀ i j, i < C.P.tau → j < C.P.N i → j ≠ C.idx (σ.ch3.setWidth _) i →
      (C.leafAt v.uh v.iv (C.openedKeys v.iv (σ.ch3.setWidth _) σ.nodes.toList) i j).2 =
        (C.leafAt v.uh v.iv (C.openedKeys v.iv (σ.ch3.setWidth _) σ'.nodes.toList) i j).2 := by
  have c1 := fun x => hc (.inr (.inl x))
  have c21 := fun x => hc (.inr (.inr (.inl x)))
  have c22 := fun x => hc (.inr (.inr (.inr x)))
  have e3 := lastInput_inj hz
  clear hz
  obtain ⟨sc, scm, sut, sd, sa, scoms, snodes, sch3, siv, sctr⟩ := σ
  obtain ⟨tc, tcm, tut, td, ta, tcoms, tnodes, tch3, tiv, tctr⟩ := σ'
  obtain ⟨lbl, iv, uh, rc, ch1, ch2⟩ := v
  obtain ⟨lbl', iv', uh', rc', ch1', ch2'⟩ := v'
  obtain ⟨-, a4, au, ar, a1, a2⟩ := h
  obtain ⟨-, b4, bu, br, b1, b2⟩ := h'
  dsimp only at h3 e3 a4 au ar a1 a2 b4 bu br b1 b2 ⊢
  subst h3
  obtain ⟨rfl, rfl, -, rfl⟩ := e3
  obtain ⟨rfl, rfl, -, rfl⟩ := z2_inj (suf_hash_inj c22 b2 a2)
  obtain ⟨rfl, ecom, rfl, rfl, rfl⟩ := z1_inj (suf_hash_inj c21 b1 a1)
  rw [a4] at b4; obtain rfl := Option.some.inj b4
  rw [au] at bu; obtain rfl := Option.some.inj bu
  have r1 := suf_evalIn_recon ar
  have r2 := suf_evalIn_recon br
  rw [ecom] at r2
  rw [openedComs_leaves] at r1 r2
  have hall := suf_hashComs_inj c1 r1 r2
  have ecoms : tcoms = scoms := by
    apply Vector.ext; intro i hi
    have := hall i _ hi (idx_lt (tch3.setWidth _) i)
    simpa [Vector.getD, hi] using this.symm
  exact ⟨by rw [ecoms], fun i j hi hj hne => by simpa only [ite_eq_right hne] using hall i j hi hj⟩

theorem Reads.reopen_eq {c : Cache C.P.M} {pk σ} {v : View C} (h : Reads c pk σ v) :
    evalIn c (Single.reopen C pk σ) = some (v.lbl, v.iv, leavesOf σ v) := by
  unfold Single.reopen
  simp only [bind_eq, pure_eq, evalIn_bind_eq_some, evalIn_pure, Option.some.injEq]
  exact ⟨_, h.lbl, _, h.iv, _, h.uh, rfl⟩

end Faest.Single.Forge
