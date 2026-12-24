import NistP.Protocol.Standards.Fips198Thm
import NistP.Protocol.Standards.Sec1Thm
import NistP.Protocol.SignExec

/-!
# The executable generator of nonces is that of RFC 6979, with the hash functions of FIPS 180-4
-/
namespace NistP.Tie
open Standards Standards.Rfc6979 Exec.Rfc6979
open Rfc2104 (HMAC)

variable {hlen : ℕ} {H : Hash}

/-- STATUS: `sha` with `hlen` = 48 or 64 is SHA-384 or SHA-512 of FIPS 180-4, on the byte strings that these take. -/
theorem Sha.sha (g : Sha hlen H) (m : Bytes) (h : (toLib m).length < H.max) : toLib (Api.sha hlen m) = H (toLib m) h := by
  cases g
  exacts [sha384_bytes m h, sha512_bytes m h]

/-- STATUS: `hmacSha` is HMAC of RFC 2104 over that function, on the keys and texts that it takes. -/
theorem Sha.hmac (g : Sha hlen H) (K text : Bytes) (h : (toLib K).length < H.max ∧ H.B + (toLib text).length < H.max) :
    toLib (Api.hmacSha hlen K text) = HMAC H (toLib K) (toLib text) h := by
  cases g
  exacts [hmac_eq _ sha384_bytes K text h, hmac_eq _ sha512_bytes K text h]

theorem Sha.sizes (g : Sha hlen H) : H.L = hlen ∧ H.B = 128 ∧ H.max = 2 ^ 125 ∧ hlen ≤ 64 := by cases g <;> decide

/-- Our state holds the values `K` and `V` of the RFC. -/
private def Same (s : Exec.Rfc6979.State) (t : Rfc6979.State H) : Prop := toLib s.K = t.1 ∧ toLib s.V = t.2

section
variable (g : Sha hlen H)
include g

private theorem step {K text K' text'} (hK : toLib K = K') (ht : toLib text = text') (h) :
    toLib (Api.hmacSha hlen K text) = HMAC H K' text' h := by subst hK ht; exact g.hmac ..

private theorem update_eq {K V : Bytes} {K' V' : Vector Byte H.L} (hK : toLib K = K') (hV : toLib V = V') (tag : UInt8) (X : Bytes) (h h') :
    Same (update (Api.hmacSha hlen) ⟨K, V⟩ tag X) (HMAC H K' (V'.toList ++ [tag.toBitVec] ++ toLib X) h,
      HMAC H (HMAC H K' (V'.toList ++ [tag.toBitVec] ++ toLib X) h) V' h') :=
  have e := step g hK (text := V ++ [tag] ++ X) (by simp [hV]) h
  ⟨e, step g e hV h'⟩

private theorem draw_eq {K : Bytes} {K' : Vector Byte H.L} (hK : toLib K = K') (n : ℕ) {V : Bytes} {V' : Vector Byte H.L} (hV : toLib V = V') :
    let r := Exec.Rfc6979.draw (Api.hmacSha hlen) K n V
    toLib r.2 = (Rfc6979.draw H K' n V').1 ∧ toLib r.1 = (Rfc6979.draw H K' n V').2 := by
  induction n generalizing V V' with
  | zero => exact ⟨hV, rfl⟩
  | succ n ih =>
    have := H.sizes
    have e := step g hK hV (by simp; omega)
    exact ⟨(ih e).1, by rw [Exec.Rfc6979.draw, toLib_append, e, (ih e).2]; rfl⟩

private theorem seed_same {X : Bytes} {Y} (e : toLib X = Y) (h) :
    Same (update (Api.hmacSha hlen) (update (Api.hmacSha hlen) ⟨zeros hlen, .replicate hlen 1⟩ 0 X) 1 X) (seed H Y h) := by
  subst e
  obtain ⟨rfl, -⟩ := g.sizes
  have r (c : UInt8) : toLib (.replicate H.L c) = (Vector.replicate H.L c.toBitVec).toList := by simp [toLib_replicate]
  have := H.sizes
  have a := update_eq g (r 0) (r 1) 0 X (by simp at h ⊢; omega) (by simp; omega)
  exact update_eq g a.1 a.2 1 X (by simp at h ⊢; omega) (by simp; omega)

variable {C : Curve}

private theorem fill_same {s t} (e : Same s t) : let r := Exec.Rfc6979.draw (Api.hmacSha hlen) s.K ((C.bits + 8 * hlen - 1) / (8 * hlen)) s.V
    toLib r.2 = (fill H (qlen C.n) t.1 t.2 []).1 ∧ bitsOfBytesMsb (toLib r.1) = (fill H (qlen C.n) t.1 t.2 []).2 := by
  obtain ⟨rfl, -⟩ := g.sizes
  have := H.sizes
  have d := Nat.div_add_mod (C.bits + 8 * H.L - 1) (8 * H.L)
  have := Nat.mod_lt (C.bits + 8 * H.L - 1) (show 0 < 8 * H.L by omega)
  rw [mul_comm] at d
  rw [fill_eq H _ ((C.bits + 8 * H.L - 1) / (8 * H.L)) _ _ _ (by rw [qlen_n]; simp; omega) fun m hm => by
    have := Nat.mul_le_mul_right (8 * H.L) (Nat.succ_le_of_lt hm)
    rw [Nat.succ_mul] at this; rw [qlen_n, List.length_nil]; omega]
  exact (draw_eq g e.1 _ e.2).imp id (congrArg _)

private theorem candidate_eq {s t} (e : Same s t) :
    Exec.Rfc6979.candidate C.toParams (Api.hmacSha hlen) hlen s = bits2int C.n (fill H (qlen C.n) t.1 t.2 []).2 := by
  rw [← (fill_same g e).2, bits2int_eq]; rfl

private theorem init_same (hL : 8 * C.bytes < C.bits + 8) {d : ℕ} (hd : d < C.n) (D x : Bytes)
    (h : H.B + H.L + 1 + 2 * rolen C.n + (toLib x).length < H.max) : Same (initWith C.toParams (Api.hmacSha hlen) hlen d D x)
      (seed H ((int2octets C.n d hd ++ bits2octets C.n (bitsOfBytesMsb (toLib D))).toList ++ toLib x)) := by
  have int (y : ℕ) (hy : y < C.n) : toLib (beBytes C.bytes y) = int2octets C.n y := by
    have := C.bits_le
    rw [← show rolen C.n = C.bytes by rw [rolen, qlen_n, ceilDiv]; omega, toLib_beBytes, int2octets, BitVec.ofNatLT_eq_ofNat]
  have X : toLib (beBytes C.bytes d ++ beBytes C.bytes (Exec.bits2int C.toParams D % C.n) ++ x) =
      (int2octets C.n d ++ bits2octets C.n (bitsOfBytesMsb (toLib D))).toList ++ toLib x := by
    simp only [toLib_append, int d hd, int _ (Nat.mod_lt _ C.n_prime.pos), bits2octets_eq, bits2int_eq, Vector.toList_append]
  exact seed_same g X _

private theorem finds_iff {α : Type} {use : ℕ → Option α} {a : α} {s t} (e : Same s t) (h) :
    Finds C.toParams (Api.hmacSha hlen) hlen use s a ↔
      ∃ k, search H (q := C.n) (fun k => (use k).isSome) t.1 t.2 h = some k ∧ use k = some a := by
  have := H.sizes
  have range {k : ℕ} : (1 ≤ k ∧ k ≤ C.n - 1) ↔ 0 < k ∧ k < C.n := by omega
  have again {s t} (e : Same s t) := update_eq g e.1 (fill_same (C := C) g e).1 0 [] (by simp; omega) (by simp; omega)
  simp only [toLib_nil, List.append_nil] at again
  constructor
  · intro f
    induction f generalizing t with
    | found z =>
      simp only [turn, candidate_eq g e] at z
      split_ifs at z with c
      exact ⟨⟨_, range.2 c⟩, by rw [search]; exact dif_pos ⟨range.2 c, by simp [z]⟩, z⟩
    | again z _ ih =>
      simp only [turn, candidate_eq g e] at z
      obtain ⟨k, hk, u⟩ := ih (again e)
      exact ⟨k, by rw [search]; exact (dif_neg fun ⟨c, y⟩ => by simp [← z, if_pos (range.1 c)] at y; simp_all [range.1 c]).trans hk, u⟩
  · rintro ⟨k, hk, u⟩
    refine search.partial_correctness H _ h (fun K V r => ∀ s, Same s (K, V) → use r = some a →
      Finds C.toParams (Api.hmacSha hlen) hlen use s a) ?_ t.1 t.2 _ hk s e u
    intro next ih K V r hr s e u
    dsimp only at hr
    split at hr
    next c =>
      cases hr
      exact .found (by simp only [turn, candidate_eq g e, if_pos (range.1 c.1), u])
    next c =>
      refine .again ?_ (ih _ _ _ hr _ (again e) u)
      simp only [turn, candidate_eq g e]
      split
      · exact Option.not_isSome_iff_eq_none.1 fun y => c ⟨range.2 ‹_›, y⟩
      · rfl
end

variable {K : Fq} {T : Domain K} {c : Params} (h : Nist T c) (g : Sha hlen H) (D x : Bytes) (hx : H.B + H.L + 1 + 2 * rolen T.n + (toLib x).length < H.max)
include h g

/-- STATUS: For `d < n`, the first candidate of the executable generator, with further data `x` that the hash function takes, is the number of step h.3
in the first turn of RFC 6979, 3.2, with the additional data of 3.6. -/
theorem Nist.candidate_rfc {d : ℕ} (hd : d < T.n) :
    Exec.Rfc6979.candidate c (Api.hmacSha hlen) hlen (initWith c (Api.hmacSha hlen) hlen d D x) = first T H d D x hd hx := by
  obtain ⟨C, rfl, ⟨⟩, hL⟩ := h.exists_curve
  exact candidate_eq g (init_same g hL hd D x hx)

/-- STATUS: For a key in `[1, n - 1]`, the executable loop ends with what the use makes of the number with which the loop of RFC 6979, 3.2 with 3.6, ends,
if "suitable" means that the use accepts. -/
theorem Nist.finds_rfc {α : Type} (use : ℕ → Option α) (d : Range T.n) (a : α) :
    Finds c (Api.hmacSha hlen) hlen use (initWith c (Api.hmacSha hlen) hlen d D x) a ↔
      ∃ k, kAdditional H (fun k => (use k).isSome) d (bitsOfBytesMsb (toLib D)) (toLib x) hx = some k ∧ use k = some a := by
  obtain ⟨C, rfl, ⟨⟩, hL⟩ := h.exists_curve
  exact finds_iff g (init_same g hL (by have := d.2; dsimp only at this; omega) D x hx) _

omit h g in
/-- STATUS: `first` of `Link` is the number with which the loop of RFC 6979, 3.2 with 3.6, ends, if it is in range and suitable. -/
theorem first_rfc (d k : Range T.n) (hd) (e : first T H d D x hd hx = k) {suitable} (hs : suitable k) :
    kAdditional H suitable d (bitsOfBytesMsb (toLib D)) (toLib x) hx = some k := search_accepts H suitable (seed ..) _ k e hs

omit D hx in
/-- STATUS: witness: the hash functions take all further data of fewer than `2^124` bytes. -/
theorem Nist.further (hx : x.length < 2 ^ 124) : H.B + H.L + 1 + 2 * rolen T.n + (toLib x).length < H.max := by
  have := g.sizes
  have : c.bytes ≤ 66 := by cases h <;> decide
  rw [h.lengths.2.2.1, length_toLib]; omega

end NistP.Tie
