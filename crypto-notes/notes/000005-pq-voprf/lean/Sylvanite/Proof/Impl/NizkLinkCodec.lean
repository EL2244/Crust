import Meta.Num
import Sylvanite.Proof.Math.Nizk.WireLink
/-! Lengths of proofs, and the values of the oracle programs under a fixed function. -/
namespace Sylvanite.Nizk
open Hash
variable {St Tab Coins Msg Leaf Part : Type} {B : ℕ}

namespace Codec
variable {c : Codec St Msg Leaf Part} {P : Iop St Tab Coins Msg Part Leaf (Raw B)} {l Lm Lp : ℕ}

theorem length_encMsgs (lm : ∀ i m s, c.msg i m = some s → s.length ≤ Lm) (i ms) :
    (c.encMsgs i ms).length ≤ ms.length * Lm := by
  induction ms generalizing i with
  | nil => simp [Codec.encMsgs]
  | cons m ms ih =>
    have := ih (i + 1)
    have : ((c.msg i m).getD []).length ≤ Lm := by
      cases e : c.msg i m with
      | none => simp
      | some s => exact lm i m s e
    simp only [Codec.encMsgs, List.length_append, List.length_cons, Nat.succ_mul]; omega

theorem length_rounds (O : Oracle Id St Msg Leaf Digest (Raw B)) (st w r) (k : ℕ) (d ms xs o)
    (e : P.rounds (m := Id) O st w r k d ms xs = some o) : o.2.1.length = ms.length + k := by
  induction k generalizing d ms xs with
  | zero => cases e; rfl
  | succ k ih =>
    obtain ⟨x, hx⟩ : ∃ x : Raw B, x = O.xof (.chal xs.length d) := ⟨_, rfl⟩
    have e' : (if P.ok st (ms ++ [P.msg st w r (xs ++ [x])]) (xs ++ [x]) then P.rounds (m := Id) O st w r k
        (O.hash (.absorb xs.length d (P.msg st w r (xs ++ [x])))) (ms ++ [P.msg st w r (xs ++ [x])]) (xs ++ [x])
        else none) = some o := by subst hx; exact e
    split_ifs at e'
    rw [ih _ _ _ e']; simp; omega

/-- A bound on the length of a proof, if messages have at most `Lm` words and the `l` columns at most `Lp`. -/
theorem prove_length (pos : ∀ x S, P.pos x = some S → S.length = l)
    (lm : ∀ i m s, c.msg i m = some s → s.length ≤ Lm) (lp : ∀ ps, ps.length = l → (c.encParts ps).length ≤ Lp)
    {O st w r ws} (e : c.prove P O st w r = some ws) : ws.length ≤ num(digestWords + 1) + P.n * Lm + Lp + num(digestWords) * (l * P.logN) := by
  obtain ⟨π, e', rfl⟩ := Option.map_eq_some_iff.1 e
  simp only [Iop.prove, bind, pure] at e'
  split at e'; · cases e'
  rename_i d ms xs e1
  split at e'; · cases e'
  split at e'; · cases e'
  rename_i S e3
  cases e'
  have a := length_encMsgs lm 0 ms
  have n := length_rounds _ _ _ _ _ _ _ _ _ e1
  have hS := pos _ _ e3
  have b := lp (S.map fun i => P.part (P.leaf st w r i)) (by simpa using hS)
  simp only [List.length_nil, Nat.zero_add] at n
  rw [n] at a
  simp only [Codec.encProof, List.length_append, List.length_cons, List.length_ofFn,
    Fips202.length_flatMap_const _ num(digestWords) (fun _ => List.length_ofFn)]
  generalize ht : Merkle.siblings _ _ _ = sb
  have : sb.length ≤ l * P.logN := by rw [← ht, ← hS]; exact Merkle.length_siblings ..
  omega
end Codec

theorem packedWords_le {bits : ℕ} (h : bits ≤ 64) (n : ℕ) : packedWords bits n ≤ n := by
  have := Nat.mul_le_mul_left n h
  unfold packedWords; omega

variable {q bits : ℕ}

theorem length_packF (h : bits ≤ 64) (v : List (ZMod q)) : (packF bits v).length ≤ v.length := by
  simpa [packF, words] using packedWords_le h _

theorem length_encZ {J₀ J₁ zb₀ zb₁ : ℕ} (h₀ : zb₀ ≤ 64) (h₁ : zb₁ ≤ 64) {z : Fin (J₀ + J₁) → ZMod q} {s}
    (e : encZ zb₀ zb₁ z = some s) : s.length ≤ J₀ + J₁ := by
  unfold encZ at e
  split_ifs at e; cases e
  have := packedWords_le h₀ J₀
  have := packedWords_le h₁ J₁
  simp [packZ, words]; omega

theorem length_encParts (h : bits ≤ 64) {ι : Type} {n : ℕ} (ix : ι ≃ Fin n) (ps : List (ι → ZMod q)) :
    (encParts bits ix ps).length ≤ ps.length * n :=
  (length_packF h _).trans (by rw [Fips202.length_flatMap_const _ n fun _ => List.length_ofFn]; nlinarith)

def simDef {Q : Type} {R : Q → Type} (H : ∀ q, R q) : Merkle.Sim (Comp Q R) (Comp Q R) where
  rel x _ := (x.val H).isSome
  pure _ := rfl
  bind h1 h2 := by
    obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 h1
    rw [Comp.val_bind, e]; exact h2 a

theorem rel_def {X} (H : ∀ q, Ans St Msg Leaf Digest X q) : Oracle.Rel (simDef H) romOracle romOracle :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem isSome_ite {Q : Type} {R : Q → Type} (H : ∀ q, R q) (p : Prop) [Decidable p] {x : Comp Q R Bool}
    (h : (x.val H).isSome) : ((if p then x else pure false).val H).isSome := by
  split
  exacts [h, rfl]

end Sylvanite.Nizk

namespace Sylvanite.Consts
open Nizk Params Hash
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}

theorem cl_det_verify (H st key π) : (((proofs C.hashes c k).cl.verify st key π).val H).isSome := by
  classical
  exact isSome_ite H _ ((rel_def H).verify _ st π)

theorem pk_det_verify (H st A π) : (((proofs C.hashes c k).pk.verify st A π).val H).isSome := by
  classical
  exact isSome_ite H _ ((rel_def H).verify _ st π)

theorem cl_det_prove (H st key w y r) : (((proofs C.hashes c k).proveCl st key w y r).val H).isSome :=
  (rel_def H).prove _ st _ r

theorem pk_det_prove (H st A w y r) : (((proofs C.hashes c k).provePk st A w y r).val H).isSome :=
  (rel_def H).prove _ st _ r

/-- A bound on the words of a client proof. -/
def clWords (c : ClientCfg P K) : ℕ :=
  num(digestWords + 1) + (c.μ + 3) * ((c.η + c.e) * (c.k + c.l + 1) + (c.J₀ + c.J₁) + 2 * c.e) + c.l * (c.nr + c.e) +
    num(digestWords) * (c.l * c.logN)

/-- A bound on the words of a key proof. -/
def pkWords (k : KeyCfg P) : ℕ :=
  num(digestWords + 1) + 3 * (k.η * (k.k + k.l + 1) + k.J + k.ρ * (k.dq + 1)) + k.l * (k.nr + k.ρ * k.nb) + num(digestWords) * (k.l * k.logD)

omit [Fintype K] in
open Classical in
theorem cl_length (hb : c.bits ≤ 64) (h₀ : c.zb₀ ≤ 64) (h₁ : c.zb₁ ≤ 64) {O st key W r ws}
    (e : (C.clCodec c).prove ((c.tail C.hashes).iop.comap (·, key)) O st W r = some ws) :
    ws.length ≤ clWords c := by
  refine Codec.prove_length (fun _ _ e => (Sampler.run_queries e).2.2) (fun i m s e => ?_)
    (fun ps hp => (length_encParts hb _ ps).trans_eq (congrArg (· * _) hp)) e
  change TailA.encMsg _ _ _ _ _ _ _ = _ at e
  rw [Nat.add_mul]
  cases m <;> simp only [TailA.encMsg] at e <;> split_ifs at e
  · cases e; have := length_packF hb (rowMajor ‹Polys _ _ _›); simp [rowMajor] at this ⊢; omega
  · have := length_encZ h₀ h₁ e; omega
  · cases e; refine (length_packF hb _).trans ?_; simp; omega
  · cases e; refine (length_packF hb _).trans ?_; simp [rowMajor]; omega

omit [Fintype K] in
open Classical in
theorem pk_length (hb : k.bits ≤ 64) (h₀ : k.zb ≤ 64) {O pk A W r ws}
    (e : (C.pkCodec k).prove ((k.tail C.hashes).iop.comap (·, A)) O pk W r = some ws) :
    ws.length ≤ pkWords k := by
  refine Codec.prove_length (fun _ _ e => (Sampler.run_queries e).2.2) (fun i m s e => ?_)
    (fun ps hp => (length_encParts hb _ ps).trans_eq (congrArg (· * _) hp)) e
  change TailB.encMsg _ _ _ _ _ = _ at e
  cases m <;> simp only [TailB.encMsg] at e <;> split_ifs at e
  · cases e; refine (length_packF hb _).trans ?_; simp [rowMajor]; omega
  · have := length_encZ h₀ (Nat.zero_le _) e; omega
  · cases e; refine (length_packF hb _).trans ?_; simp [rowMajor]

/-- A sampler that reads at most `17 B` words sees the same on the kept blocks as on the whole stream. -/
theorem run_strm (C : Consts P) {α} {p : Sampler α} {n : ℕ} (hp : p.Reads n) (hB : n ≤ 17 * C.B)
    (O kind σ sid) : (p.run (C.strm O kind σ sid).word).1 =
      (p.run (stream O (tg C.id kind 0) σ (BitVec.ofNat 64 sid))).1 := by
  rw [stream, hp.run_flat hB]; rfl

end Sylvanite.Consts
