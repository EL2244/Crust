import Sylvanite.Proof.Math.Numbers.SizeMerkle
import Sylvanite.Proof.Math.Nizk.WireLink
import Sylvanite.Proof.Math.Nizk.RomComplete
/-! The lengths of the encodings of SPEC 6-9. -/
open Finset
namespace Sylvanite.Nizk
open Hash Merkle

/-- `ws` has `fixed` words and a digest more for each sibling of some `l` ascending positions. -/
def ProofSize (fixed logN l : ℕ) (ws : List Word) : Prop :=
  ∃ S : List ℕ, S.length = l ∧ S.Pairwise (· < ·) ∧ (∀ x ∈ S, x < 2 ^ logN) ∧
    ws.length = fixed + num(digestWords) * nsib logN S

theorem ProofSize.le {fixed logN l ws} (h : ProofSize fixed logN l ws) :
    ws.length ≤ fixed + num(digestWords) * sibMax logN l := by
  obtain ⟨S, rfl, a, b, e⟩ := h
  have := nsib_le a b
  omega

namespace Codec
variable {St Tab Coins Msg Leaf Part : Type} {B : ℕ} {c : Codec St Msg Leaf Part}
  {P : Iop St Tab Coins Msg Part Leaf (Raw B)} {l Lp : ℕ} {len : ℕ → ℕ}

theorem length_encMsgs_eq (lm : ∀ i m s, c.msg i m = some s → s.length = len i) (i ms)
    (h : ∀ j m, ms[j]? = some m → (c.msg (i + j) m).isSome) :
    (c.encMsgs i ms).length = ∑ j ∈ range ms.length, len (i + j) := by
  induction ms generalizing i with
  | nil => simp [encMsgs]
  | cons m ms ih =>
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (h 0 m rfl)
    rw [Nat.add_zero] at hs
    rw [encMsgs, List.length_append, hs, Option.getD_some, lm _ _ _ hs, List.length_cons,
      sum_range_succ', ih (i + 1) fun j m' hj => by
        simpa [Nat.add_assoc, Nat.add_comm 1] using h (j + 1) m' (by simpa using hj)]
    simp only [Nat.add_assoc, Nat.add_comm 1, Nat.add_zero]; omega

variable (lm : ∀ i m s, c.msg i m = some s → s.length = len i)
  (lp : ∀ ps, ps.length = l → (c.encParts ps).length = Lp)
include lm lp

theorem Wf.length {π} (w : c.Wf l π) :
    (c.encProof π).length = num(digestWords + 1) + ∑ i ∈ range c.n, len i + Lp + num(digestWords) * π.sibs.length := by
  simp only [encProof, List.length_append, List.length_cons, List.length_ofFn,
    Fips202.length_flatMap_const _ num(digestWords) (fun _ => List.length_ofFn), lp _ w.parts,
    length_encMsgs_eq lm 0 _ (by simpa using w.msg), w.len, Nat.zero_add]
  omega

variable (pos : ∀ x S, P.pos x = some S →
  S.length = l ∧ S.Pairwise (· < ·) ∧ ∀ i ∈ S, i < 2 ^ P.logN)
include pos

theorem size_of_prove {O st w r ws}
    (hwf : ∀ π, (P.prove (m := Id) (c.oracle B O) st w r).run = some π → c.Wf l π)
    (e : c.prove P O st w r = some ws) :
    ProofSize (num(digestWords + 1) + ∑ i ∈ range c.n, len i + Lp) P.logN l ws := by
  obtain ⟨π, e', rfl⟩ := Option.map_eq_some_iff.1 e
  have h := (hwf π e').length lm lp
  simp only [Iop.prove, bind, pure] at e'
  split at e'; · cases e'
  split at e'; · cases e'
  split at e'; · cases e'
  rename_i S e3
  cases e'
  obtain ⟨a, b, d⟩ := pos _ _ e3
  exact ⟨S, a, b, d, by rw [h, length_siblings_eq]⟩

theorem size_of_verify (ok : c.Ok l) {O st ws} (e : c.verify P O st ws = true) :
    ProofSize (num(digestWords + 1) + ∑ i ∈ range c.n, len i + Lp) P.logN l ws := by
  unfold verify at e
  split at e; · cases e
  rename_i π hπ
  obtain ⟨w, rfl⟩ := (ok.decProof _ _).1 hπ
  change (P.verify (m := Id) _ st π).run = true at e
  simp only [Iop.verify, Id.run_bind] at e
  split at e; · cases e
  rename_i S e3
  simp only [Id.run_bind, Id.run_pure, Bool.and_eq_true, decide_eq_true_eq, mapM_id] at e
  obtain ⟨⟨⟨⟨-, hl⟩, -⟩, hr⟩, -⟩ := e
  obtain ⟨a, b, d⟩ := pos _ _ e3
  refine ⟨S, a, b, d, ?_⟩
  rw [w.length lm lp, root_length hr, List.map_map]
  congr 3
  exact List.map_fst_zip hl.ge

end Codec

variable {q bits : ℕ}

theorem length_packF_eq (v : List (ZMod q)) : (packF bits v).length = packedWords bits v.length := by
  simp [packF, words]

theorem length_encZ_eq {J₀ J₁ zb₀ zb₁ : ℕ} {z : Fin (J₀ + J₁) → ZMod q} {s}
    (e : encZ zb₀ zb₁ z = some s) : s.length = packedWords zb₀ J₀ + packedWords zb₁ J₁ := by
  unfold encZ at e
  split_ifs at e; cases e
  simp [packZ, words]

theorem length_encParts_eq {ι : Type} {n : ℕ} (ix : ι ≃ Fin n) (ps : List (ι → ZMod q)) :
    (encParts bits ix ps).length = packedWords bits (ps.length * n) := by
  rw [encParts, length_packF_eq, Fips202.length_flatMap_const _ n fun _ => List.length_ofFn, mul_comm]

end Sylvanite.Nizk

namespace Sylvanite.Consts
open Nizk Params Hash
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}

/-- Words of a client proof without the siblings: root, `C`, `z₀`, `z₁`, the sumcheck
sections, `Vp`, nonce, columns. -/
def clFixed (c : ClientCfg P K) : ℕ :=
  num(digestWords) + packedWords c.bits (c.η * (c.k + c.l + 1)) + packedWords c.zb₀ c.J₀ + packedWords c.zb₁ c.J₁
    + c.μ * packedWords c.bits (2 * c.e) + packedWords c.bits (c.e * (c.k + c.l + 1)) + 1
    + packedWords c.bits (c.l * (c.nr + c.e))

/-- Words of a key proof without the siblings: root, `C`, `z₀`, `Q`, nonce, columns. -/
def pkFixed (k : KeyCfg P) : ℕ :=
  num(digestWords) + packedWords k.bits (k.η * (k.k + k.l + 1)) + packedWords k.zb k.J
    + packedWords k.bits (k.ρ * (k.dq + 1)) + 1 + packedWords k.bits (k.l * (k.nr + k.ρ * k.nb))

private def clLen (c : ClientCfg P K) (i : ℕ) : ℕ :=
  if i = 0 then packedWords c.bits (c.η * (c.k + c.l + 1))
  else if i = 1 then packedWords c.zb₀ c.J₀ + packedWords c.zb₁ c.J₁
  else if i < 2 + c.μ then packedWords c.bits (2 * c.e)
  else packedWords c.bits (c.e * (c.k + c.l + 1))

private def pkLen (k : KeyCfg P) (i : ℕ) : ℕ :=
  if i = 0 then packedWords k.bits (k.η * (k.k + k.l + 1))
  else if i = 1 then packedWords k.zb k.J else packedWords k.bits (k.ρ * (k.dq + 1))

private theorem cl_msg (i m s) (e : (C.clCodec c).msg i m = some s) : s.length = clLen c i := by
  change TailA.encMsg _ _ _ _ _ _ _ = _ at e
  unfold clLen
  cases m <;> simp only [TailA.encMsg] at e <;> split_ifs at e with h
  · cases e; simp [h, length_packF_eq, rowMajor]
  · simp [h, length_encZ_eq e]
  · cases e; rw [if_neg (by omega), if_neg (by omega), if_pos h.2]; simp [length_packF_eq, two_mul]
  · cases e; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp [length_packF_eq, rowMajor]

private theorem pk_msg (i m s) (e : (C.pkCodec k).msg i m = some s) : s.length = pkLen k i := by
  change TailB.encMsg _ _ _ _ _ = _ at e
  unfold pkLen
  cases m <;> simp only [TailB.encMsg] at e <;> split_ifs at e with h
  · cases e; simp [h, length_packF_eq, rowMajor]
  · simp [h, length_encZ_eq e, packedWords]
  · cases e; simp [h, length_packF_eq, rowMajor]

private theorem cl_sum : num(digestWords + 1) + ∑ i ∈ range (c.μ + 3), clLen c i
    + packedWords c.bits (c.l * (c.nr + c.e)) = clFixed c := by
  have : ∑ i ∈ range c.μ, clLen c (i + 1 + 1) = c.μ * packedWords c.bits (2 * c.e) := by
    rw [sum_congr rfl (g := fun _ => packedWords c.bits (2 * c.e)) fun i hi => by
      have := mem_range.1 hi
      rw [clLen, if_neg (by omega), if_neg (by omega), if_pos (by omega)]]
    simp
  rw [sum_range_succ, sum_range_succ', sum_range_succ', this, clFixed]
  simp only [clLen, Nat.zero_add, if_true, one_ne_zero, if_false]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  omega

private theorem pk_sum : num(digestWords + 1) + ∑ i ∈ range 3, pkLen k i
    + packedWords k.bits (k.l * (k.nr + k.ρ * k.nb)) = pkFixed k := by
  simp [sum_range_succ, pkLen, pkFixed]; omega

private theorem pos_shape {B g logN l} (x : Raw B) (S) (e : Raw.pos g logN l x = some S) :
    S.length = l ∧ S.Pairwise (· < ·) ∧ ∀ i ∈ S, i < 2 ^ logN :=
  have := (Sampler.run_queries e).2
  ⟨this.2, this.1⟩

theorem cl_wf_length {π} (w : (C.clCodec c).Wf c.l π) :
    ((C.clCodec c).encProof π).length = clFixed c + num(digestWords) * π.sibs.length :=
  cl_sum (c := c) ▸ w.length cl_msg fun _ h => (length_encParts_eq ..).trans (by rw [h])

open Classical in
theorem cl_prove_size {O st key W r ws}
    (e : (C.clCodec c).prove ((c.tail C.hashes).iop.comap (·, key)) O st W r = some ws) :
    ProofSize (clFixed c) c.logN c.l ws :=
  cl_sum (c := c) ▸ Codec.size_of_prove cl_msg (fun _ h => (length_encParts_eq ..).trans (by rw [h])) pos_shape
    (fun _ => Codec.wf_of_prove rfl le_rfl (fun _ _ e => (Sampler.run_queries e).2.2)
      (fun st W r => TailA.msg_isSome (c.tail C.hashes) rfl c.bits (st, key) W r) _) e

open Classical in
theorem pk_prove_size {O pk A W r ws}
    (e : (C.pkCodec k).prove ((k.tail C.hashes).iop.comap (·, A)) O pk W r = some ws) :
    ProofSize (pkFixed k) k.logD k.l ws :=
  pk_sum (k := k) ▸ Codec.size_of_prove pk_msg (fun _ h => (length_encParts_eq ..).trans (by rw [h])) pos_shape
    (fun _ => Codec.wf_of_prove rfl le_rfl (fun _ _ e => (Sampler.run_queries e).2.2)
      (fun st W r => TailB.msg_isSome (k.tail C.hashes) rfl k.bits (st, A) W r) _) e

open Classical in
theorem cl_verify_size (h : C.Fits) (f : ProofFits c k) {O st key ws}
    (e : (C.clCodec c).verify ((c.tail C.hashes).iop.comap (·, key)) O st ws = true) :
    ProofSize (clFixed c) c.logN c.l ws :=
  cl_sum (c := c) ▸ Codec.size_of_verify cl_msg (fun _ h => (length_encParts_eq ..).trans (by rw [h])) pos_shape
    (clCodec_ok h f) e

open Classical in
theorem pk_verify_size (h : C.Fits) (f : ProofFits c k) {O pk A ws}
    (e : (C.pkCodec k).verify ((k.tail C.hashes).iop.comap (·, A)) O pk ws = true) :
    ProofSize (pkFixed k) k.logD k.l ws :=
  pk_sum (k := k) ▸ Codec.size_of_verify pk_msg (fun _ h => (length_encParts_eq ..).trans (by rw [h])) pos_shape
    (pkCodec_ok h f) e

private theorem len_flat3 {α : Type} {a b c : ℕ} (f : Fin a → Fin b → Fin c → α) :
    (flat3 f).length = a * b * c := by rw [length_flat3]; ring

/-- Bytes of `ct`. -/
def ctBytes (P : Params) : ℕ :=
  8 * (packedWords P.du (P.G * P.n * P.N) + packedWords P.dv (P.G * P.m * P.N))

/-- Bytes of `body`. -/
def bodyBytes (C : Consts P) : ℕ :=
  8 * (num(digestWords) + packedWords C.qb (P.n * P.m * P.N) + packedWords C.qb (P.n * ((P.e + 1) * P.m) * P.N)
    + packedWords C.qb (P.m * ((P.e + 1) * P.m) * P.N))

theorem length_ct (ct : P.Ct) : ct.enc.length = ctBytes P := by
  simp [Ct.enc, Ct.words, packW, len_flat3, ctBytes]

theorem length_request (ct : P.Ct) (π : List Word) :
    (encRequest ct π).length = ctBytes P + 8 * π.length := by
  rw [encRequest, List.length_append, length_ct, length_bytes]

theorem length_body (pk : PubKey C.hashes) : (Hash.bytes (C.bodyWords pk)).length = bodyBytes C := by
  have : (List.ofFn (show Digest from pk.seed)).length = num(digestWords) := List.length_ofFn
  simp only [length_bytes, bodyWords, List.length_append, this]
  simp [matWords, packW, len_flat3, bodyBytes]

theorem length_pk (pk : PubKey C.hashes) (π : List Word) :
    (C.encPk pk π).length = 2 + bodyBytes C + 8 * π.length := by
  rw [encPk, ← length_body pk]; simp [header]; omega

theorem length_sk (seed a d kid) : (C.encSk seed a d kid).length = num(3 + 3 * digestBytes) := by
  simp [encSk, header]

theorem length_ek (kid) (key : P.Blk → P.F) : (C.encEk kid key).length = num(digestBytes + 2) + num(fpBytes) * (P.e + 1) := by
  simp [encEk, header]; omega

theorem length_response (N : Proofs P C.hashes) (r : (C.suite N).Response) :
    (C.encResponse N r).length = num(fpBytes) * P.nMain + if r.hc.isSome then num(digestBytes) else 0 := by
  rw [encResponse, List.length_append, length_encFs, mul_comm]
  obtain ⟨y, _ | d⟩ := r
  exacts [rfl, congrArg (_ + ·) (length_encD d)]

end Sylvanite.Consts

/-- The server sends a check digest exactly in the suites with check slots. -/
theorem Sylvanite.Suite.respond_hc (S : Suite) (H kid tag ct z) :
    ∀ r ∈ ((S.respond kid tag ct z).eval H).support, (r.hc.isSome ↔ S.P.nChk ≠ 0) := by
  intro r hr
  unfold Suite.respond at hr
  split_ifs at hr with h <;> cases (PMF.mem_support_pure_iff ..).1 hr <;> simp [h]
