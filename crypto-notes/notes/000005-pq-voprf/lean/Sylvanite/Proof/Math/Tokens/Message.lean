import Sylvanite.Spec.Math.Tokens.Message
import Sylvanite.Proof.Math.Tokens.Parse
import Sylvanite.Spec.Tokens.Base64
/-! The parsers of the messages, and the injectivity of their encodings. -/
namespace Sylvanite.Tok

/-! ### Extensions -/

def encExt (x : ℕ × Bytes) : Bytes := be 2 x.1 ++ vec16 x.2

def getExt1 : Parser ℕ := fun b => (getBe 2 b).bind fun k => (getVec 2 k.2).map fun v => (k.1, v.2)

/-- A list of extensions whose types ascend from `last`. -/
def ExtList (last : ℕ) (b : Bytes) : Prop :=
  ∃ l : List (ℕ × Bytes), (∀ x ∈ l, x.1 < 2 ^ 16 ∧ x.2.length < 2 ^ 16) ∧
    (last :: l.map Prod.fst).Pairwise (· ≤ ·) ∧ b = l.flatMap encExt

theorem extList_nil (last : ℕ) : ExtList last [] := ⟨[], by simp, by simp, rfl⟩

theorem getExt1_iff (b k r) : getExt1 b = some (k, r) ↔
    ∃ d, k < 2 ^ 16 ∧ d.length < 2 ^ 16 ∧ b = encExt (k, d) ++ r := by
  simp only [getExt1, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, reads_getBe 2 _ _ _,
    reads_getVec 2 _ _ _, Prod.mk.injEq, encExt, vec16_eq]
  constructor
  · rintro ⟨k, _, ⟨h, rfl⟩, d, r, ⟨h2, rfl⟩, rfl, rfl⟩; exact ⟨d, h, h2, by simp⟩
  · rintro ⟨d, h, h2, rfl⟩; exact ⟨k, _, ⟨h, List.append_assoc ..⟩, d, r, ⟨h2, rfl⟩, rfl, rfl⟩

theorem getExt1_lt {b k r} (h : getExt1 b = some (k, r)) : r.length < b.length := by
  obtain ⟨d, -, -, rfl⟩ := (getExt1_iff ..).1 h; simp [encExt]; omega

theorem extList_step {last : ℕ} {b : Bytes} (hb : b ≠ []) :
    ExtList last b ↔ ∃ k r, getExt1 b = some (k, r) ∧ last ≤ k ∧ ExtList k r := by
  constructor
  · rintro ⟨l, h1, h2, rfl⟩
    rcases l with _ | ⟨x, l⟩
    · simp at hb
    simp only [List.map_cons, List.pairwise_cons, List.forall_mem_cons] at h1 h2
    exact ⟨x.1, l.flatMap encExt, (getExt1_iff ..).2 ⟨x.2, h1.1.1, h1.1.2, rfl⟩, h2.1.1, l, h1.2,
      List.pairwise_cons.2 h2.2, rfl⟩
  · rintro ⟨k, r, h, hk, l, h1, h2, rfl⟩
    obtain ⟨d, a1, a2, rfl⟩ := (getExt1_iff ..).1 h
    refine ⟨(k, d) :: l, by simpa using ⟨⟨a1, a2⟩, by simpa using h1⟩, ?_, rfl⟩
    refine List.pairwise_cons.2 ⟨fun y hy => ?_, h2⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hk
    · exact hk.trans ((List.pairwise_cons.1 h2).1 y hy)

theorem isExtensions_iff (b : Bytes) : IsExtensions b ↔ ∃ i, i.length ≤ 254 ∧ ExtList 0 i ∧ b = vec16 i := by
  constructor
  · rintro ⟨l, h1, h2, rfl, h3⟩
    rw [length_vec16] at h3
    refine ⟨_, ?_, ⟨l, fun x hx => ⟨h1 x hx, ?_⟩, by simpa using h2, rfl⟩, rfl⟩
    · exact Nat.le_of_add_le_add_left h3
    have := (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := fun x : ℕ × Bytes => be 2 x.1 ++ vec16 x.2) hx)).length_le
    rw [← List.flatMap_def] at this
    simp only [List.length_append, length_vec16] at this; omega
  · rintro ⟨_, h, ⟨l, h1, h2, rfl⟩, rfl⟩
    exact ⟨l, fun x hx => (h1 x hx).1, (List.pairwise_cons.1 h2).2, rfl, by rw [length_vec16]; omega⟩

theorem IsExtensions.length {b : Bytes} (h : IsExtensions b) : 2 ≤ b.length ∧ b.length ≤ 256 := by
  obtain ⟨i, h1, -, rfl⟩ := (isExtensions_iff b).1 h; rw [length_vec16]; omega

theorem Kind.Fits.length {k : Kind} {b : Bytes} (h : k.Fits b) : b.length ≤ 256 := by
  unfold Kind.Fits at h; split_ifs at h
  · exact h.length.2
  · simp [h]

open Classical in
noncomputable def getExtensions : Parser Bytes := fun b =>
  (getVec 2 b).bind fun x => if x.1.length ≤ 254 ∧ ExtList 0 x.1 then getN (2 + x.1.length) b else none

theorem reads_getExtensions : Reads getExtensions IsExtensions id := by
  intro b v r
  simp only [getExtensions, Option.bind_eq_some_iff, Prod.exists, reads_getVec 2 _ _ _, isExtensions_iff, id]
  constructor
  · rintro ⟨i, t, ⟨-, rfl⟩, h⟩
    split_ifs at h with c
    obtain ⟨rfl, rfl⟩ := (reads_getN _).inj (v := vecN 2 i) (length_vecN ..) ((reads_getN _ _ _ _).1 h).1
      ((reads_getN _ _ _ _).1 h).2
    exact ⟨⟨i, c.1, c.2, rfl⟩, rfl⟩
  · rintro ⟨⟨i, h1, h2, rfl⟩, rfl⟩
    exact ⟨i, r, ⟨by omega, rfl⟩, by rw [if_pos ⟨h1, h2⟩]; exact (reads_getN _).enc (length_vec16 i) r⟩

/-! ### Challenges and tokens -/

open Classical in
noncomputable def getChallenge : Parser Challenge := fun b =>
  (getBe 2 b).bind fun k => (getVec 2 k.2).bind fun i => (getVec 1 i.2).bind fun c => (getVec 2 c.2).bind fun o =>
    if Challenge.WF ⟨k.1, i.1, c.1, o.1⟩ then some (⟨k.1, i.1, c.1, o.1⟩, o.2) else none

theorem reads_getChallenge : Reads getChallenge Challenge.WF Challenge.enc := by
  intro b v r
  simp only [getChallenge, Option.bind_eq_some_iff, Prod.exists, reads_getVec _ _ _ _, reads_getBe _ _ _ _]
  constructor
  · rintro ⟨k, _, ⟨-, rfl⟩, i, _, ⟨-, rfl⟩, c, _, ⟨-, rfl⟩, o, _, ⟨-, rfl⟩, h⟩
    split_ifs at h with w
    cases h; exact ⟨w, by simp [Challenge.enc, vecN, vec16]⟩
  · rintro ⟨w, rfl⟩
    have ⟨h1, _, h3, h4, _, h6⟩ := w
    exact ⟨v.kind, _, ⟨h1, by simp only [Challenge.enc, List.append_assoc]; rfl⟩, v.issuer, _, ⟨h3, rfl⟩, v.context,
      vec16 v.info ++ r, ⟨by omega, by simp [vecN]⟩, v.info, r, ⟨h6, rfl⟩, if_pos w⟩

theorem Challenge.enc_inj {c c' : Challenge} (h : c.WF) (h' : c'.WF) (e : c.enc = c'.enc) : c = c' :=
  (reads_getChallenge.inj h h' (r := []) (r' := []) (by rw [e])).1

theorem reads_getToken : Reads getToken Token.WF Token.enc := by
  intro b v r
  simp only [getToken, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, reads_getN _ _ _ _,
    reads_getBe _ _ _ _, id, Prod.mk.injEq]
  constructor
  · rintro ⟨k, _, ⟨h1, rfl⟩, n, _, ⟨h2, rfl⟩, d, _, ⟨h3, rfl⟩, i, _, ⟨h4, rfl⟩, a, _, ⟨h5, rfl⟩, rfl, rfl⟩
    exact ⟨⟨h1, h2, h3, h4, h5⟩, by simp [Token.enc, Token.input]⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, rfl⟩
    exact ⟨_, _, ⟨h1, by simp only [Token.enc, Token.input, List.append_assoc]⟩, _, _, ⟨h2, rfl⟩, _, _,
      ⟨h3, rfl⟩, _, _, ⟨h4, rfl⟩, _, _, ⟨h5, rfl⟩, rfl, rfl⟩

theorem Token.enc_inj {t t' : Token} (h : t.WF) (h' : t'.WF) (e : t.enc = t'.enc) : t = t' :=
  (reads_getToken.inj h h' (r := []) (r' := []) (by rw [e])).1

/-- The input fixes every field but the authenticator. -/
theorem Token.input_inj {t t' : Token} (h : t.WF) (h' : t'.WF) (e : t.input = t'.input) :
    t.kind = t'.kind ∧ t.nonce = t'.nonce ∧ t.digest = t'.digest ∧ t.keyId = t'.keyId := by
  have := Token.enc_inj (t := t) (t' := { t' with auth := t.auth }) h ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h.2.2.2.2⟩
    (by rw [Token.enc, e]; rfl)
  rw [this]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem Token.WF.length_input {t : Token} (h : t.WF) : t.input.length = 98 := by
  obtain ⟨-, a, b, c, -⟩ := h; simp [Token.input, a, b, c]

theorem Token.WF.length_enc {t : Token} (h : t.WF) : t.enc.length = num(digestBytes + 98) := by
  rw [Token.enc, List.length_append, h.length_input, h.2.2.2.2]

/-! ### Requests -/

theorem kind_iff (v : ℕ) (k : Kind) : kind v = some k ↔ k ∈ kinds ∧ k.value = v := by
  constructor
  · intro h; exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
  · rintro ⟨h, rfl⟩; revert k; decide

theorem kinds_bounds : ∀ k ∈ kinds, k.value < 2 ^ 16 ∧ 1 ≤ k.outputs ∧ k.outputs ≤ 31 ∧ num(digestBytes + 1) ≤ k.keyLen ∧
    k.keyLen ≤ 128 ∧ k.maxPublicKey ≤ num(maxKeyB192) ∧ k.maxRequest ≤ num(maxReqB192) ∧ k.response ≤ num(31 * fpBytes + digestBytes) ∧
    7 + k.maxRequest + (if k.tagged then 256 else 0) ≤ num(maxReqB192 + 7) ∧ (k.tagged → k.outputs = 1) := by decide

noncomputable def getRequest : Parser Request := fun b =>
  (getBe 2 b).bind fun v => (kind v.1).bind fun k => (getBe 1 v.2).bind fun i => (getVar i.2).bind fun x =>
    if x.1.length < k.minRequest ∨ k.maxRequest < x.1.length then none else
    (if k.tagged then getExtensions x.2 else getN 0 x.2).map fun e => (⟨k, BitVec.ofNat 8 i.1, x.1, e.1⟩, e.2)

theorem reads_fits (k : Kind) : Reads (fun b => if k.tagged then getExtensions b else getN 0 b) k.Fits id := by
  intro b v r
  unfold Kind.Fits
  split_ifs with c
  · exact reads_getExtensions b v r
  · simpa using reads_getN 0 b v r

theorem reads_getRequest : Reads getRequest Request.WF Request.enc := by
  intro b v r
  simp only [getRequest, Option.bind_eq_some_iff, Prod.exists, reads_getVar _ _ _, reads_getBe _ _ _ _, kind_iff]
  constructor
  · rintro ⟨_, _, ⟨-, rfl⟩, k, ⟨hk, rfl⟩, i, _, ⟨hi, rfl⟩, x, t, ⟨-, rfl⟩, h⟩
    rw [ite_eq_iff] at h
    obtain ⟨-, h⟩ | ⟨c, h⟩ := h
    · cases h
    obtain ⟨⟨e, t'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h3, rfl⟩ := (reads_fits k _ _ _).1 h1
    cases h2
    exact ⟨⟨hk, by simp only; omega, by simp only; omega, h3⟩, by simp [Request.enc, be]⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, rfl⟩
    have hb := kinds_bounds _ h1
    refine ⟨_, _, ⟨hb.1, by simp only [Request.enc, List.append_assoc]; rfl⟩, _, ⟨h1, rfl⟩, v.truncated.toNat, _,
      ⟨v.truncated.isLt, by rw [be_one]⟩, v.blinded, v.ext ++ r, ⟨by omega, rfl⟩, ?_⟩
    rw [if_neg (by omega)]
    exact Option.map_eq_some_iff.2 ⟨(v.ext, r), (reads_fits _ _ _ _).2 ⟨h4, rfl⟩, by simp⟩

/-- No request is a proper prefix of another. -/
theorem Request.enc_prefix {x y : Request} (h : x.WF) (h' : y.WF) {r r' : Bytes} (e : x.enc ++ r = y.enc ++ r') :
    x = y ∧ r = r' := reads_getRequest.inj h h' e

theorem Request.length_enc_le (x : Request) : x.enc.length ≤ 11 + x.blinded.length + x.ext.length := by
  have := length_vecVar_le x.blinded
  simp only [Request.enc, List.length_append, length_be, List.length_singleton]; omega

theorem Request.enc_ne_nil (x : Request) : x.enc ≠ [] := by simp [Request.enc, be_cons]

/-! ### Batches -/

theorem length_requests {rs : List Request} (hn : rs.length ≤ 16) (h : ∀ r ∈ rs, r.WF) :
    (rs.flatMap Request.enc).length ≤ 16 * num(maxReqB192 + 2344) := by
  refine (length_flatMap_le _ _ num(maxReqB192 + 2344) fun r hr => ?_).trans (Nat.mul_le_mul_right _ hn)
  obtain ⟨h1, -, h3, h4⟩ := h r hr
  have := r.length_enc_le
  have := h4.length
  have := kinds_bounds _ h1
  omega

def encResponse (r : ℕ × Option Bytes) : Bytes := r.2.elim [0] fun b => 1 :: be 2 r.1 ++ b

theorem reads_getResponse (k : Kind) (hk : k.value < 2 ^ 16) :
    Reads (getResponse k) (fun r => ∀ x ∈ r, x.length = k.response) fun r => encResponse (k.value, r) := by
  intro b v r
  simp only [getResponse, Option.bind_eq_some_iff, Prod.exists, reads_getBe _ _ _ _]
  constructor
  · rintro ⟨p, _, ⟨-, rfl⟩, h⟩
    split_ifs at h with c
    · cases h; subst c; exact ⟨by simp, rfl⟩
    simp only [Option.bind_eq_some_iff, Prod.exists, reads_getBe _ _ _ _, reads_getN _ _ _ _] at h
    obtain ⟨_, _, ⟨-, rfl⟩, x, _, ⟨h1, rfl⟩, h⟩ := h
    split_ifs at h with c'
    cases h; obtain ⟨rfl, rfl⟩ := c'
    exact ⟨by simpa using h1, by simp [encResponse, be]⟩
  · rintro ⟨h, rfl⟩
    rcases v with _ | x
    · exact ⟨0, r, ⟨by simp, rfl⟩, rfl⟩
    · refine ⟨1, be 2 k.value ++ (x ++ r), ⟨by simp, by simp [encResponse, be]⟩, ?_⟩
      simp [(reads_getBe 2).enc hk, ← h x rfl, show getN x.length (x ++ r) = _ from (reads_getN _).enc rfl r]

/-- For each type, no answer or one of that type's length. -/
def Answers (ks : List Kind) (rs : List (Option Bytes)) : Prop :=
  List.Forall₂ (fun k r => ∀ x ∈ r, List.length x = k.response) ks rs

theorem reads_getResponses (ks : List Kind) (hk : ∀ k ∈ ks, k.value < 2 ^ 16) :
    Reads (getResponses ks) (Answers ks) fun rs => ((ks.map Kind.value).zip rs).flatMap encResponse := by
  induction ks with
  | nil =>
    intro b v r
    simp only [getResponses, Answers, Option.some.injEq, Prod.mk.injEq, List.forall₂_nil_left_iff]
    constructor
    · rintro ⟨rfl, rfl⟩; simp
    · rintro ⟨rfl, rfl⟩; simp
  | cons k ks ih =>
    intro b v r
    simp only [getResponses, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists,
      reads_getResponse k (hk k (by simp)) _ _ _, ih (fun k h => hk k (by simp [h])) _ _ _, Prod.mk.injEq]
    constructor
    · rintro ⟨x, _, ⟨hx, rfl⟩, l, _, ⟨hl, rfl⟩, rfl, rfl⟩
      exact ⟨.cons hx hl, by simp⟩
    · rintro ⟨h, rfl⟩
      cases h with | cons hx hl => exact ⟨_, _, ⟨hx, by simp⟩, _, r, ⟨hl, rfl⟩, rfl, rfl⟩

theorem readResponses_iff {ks : List Kind} (hk : ∀ k ∈ ks, k ∈ kinds) (hn : ks.length ≤ 16) (b rs) :
    readResponses ks b = some rs ↔ Answers ks rs ∧ b = encResponses ((ks.map Kind.value).zip rs) := by
  simp only [readResponses, Option.bind_eq_some_iff, reads_getVar.whole,
    (reads_getResponses ks fun k h => (kinds_bounds k (hk k h)).1).whole]
  constructor
  · rintro ⟨_, ⟨-, rfl⟩, h, rfl⟩; exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    refine ⟨_, ⟨?_, rfl⟩, h, rfl⟩
    refine (length_flatMap_le _ _ 8545 ?_).trans_lt ?_
    · rintro ⟨v, r⟩ hx
      rw [List.zip_map_left] at hx
      obtain ⟨⟨k, r'⟩, hm, e⟩ := List.mem_map.1 hx
      cases e
      have h1 := kinds_bounds k (hk k (List.of_mem_zip hm).1)
      have h2 := List.forall₂_zip h hm
      rcases r' with _ | x
      · simp
      · have := h2 x rfl; simp; omega
    · have : ((ks.map Kind.value).zip rs).length ≤ 16 := by simp; omega
      omega

theorem names_nil : names [] = [[]] := rfl

theorem names_cons (c : Byte) (s : Bytes) :
    names (c :: s) = if c = 44 then [] :: names s else (names s).modifyHead (c :: ·) := by
  simp [names, List.splitOn, List.splitOnP_cons_eq_if_modifyHead]

end Sylvanite.Tok
