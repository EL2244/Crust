import Refine.Nilas.Witness.RunSteps
import Refine.Nilas.Proof.Certificate
import Refine.Nilas.Proof.Strings
import Refine.Nilas.Statement.Signs
import Nilas.Proof.CorrectOutputs
/-! # Requests, certificates and responses for any threshold, read back from their bytes -/
noncomputable section
namespace Refine.Nilas.Signs
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas Refine.Nilas.Witness

theorem le_len (n k : ℕ) : (Nilas.le n k).length = n := List.length_ofFn
theorem le_one {k : ℕ} (h : k < 256) : Nilas.le 1 k = [⟨k, h⟩] := by
  simp [Nilas.le, Fin.ofNat, Nat.mod_eq_of_lt h]
theorem number_le8 {k : ℕ} (h : k < 2 ^ 64) (y : Bytes) : number ((Nilas.le 8 k ++ y).take 8) = k := by
  rw [List.take_left' (le_len ..), le_eq, number_le, Nat.mod_eq_of_lt (by norm_num; omega)]
theorem terms_length (τ : Nilas.Terms) : τ.bytes.length = 17 + τ.free.length := by
  simp only [Nilas.Terms.bytes, List.length_append, le_len]
theorem byteList_length (S : List ℕ) : (byteList S).length = S.length := List.length_map _
theorem vals_byteList {S : List ℕ} (h : ∀ j ∈ S, j < 256) : (byteList S).map Fin.val = S := by
  rw [byteList, List.map_map]
  exact (List.map_congr_left fun j hj => Nat.mod_eq_of_lt (h j hj)).trans (List.map_id _)

/-- Terms written from place `a` on are read back. -/
theorem terms_at {z y : Bytes} {a : ℕ} {τ : Nilas.Terms} (e : z.drop a = τ.bytes ++ y) (h1 : τ.notBefore < 2 ^ 64)
    (h2 : τ.notAfter < 2 ^ 64) (h3 : τ.free.length ≤ 255) :
    termsEnd z a = a + 17 + τ.free.length ∧ termsAt z a = τ ∧ z.drop (a + 17 + τ.free.length) = y := by
  have e0 : z.drop a = Nilas.le 8 τ.notBefore ++ (Nilas.le 8 τ.notAfter ++ (Nilas.le 1 τ.free.length ++ (τ.free ++ y))) := by
    rw [e, Nilas.Terms.bytes]; simp only [List.append_assoc]
  have e1 : z.drop (a + 8) = Nilas.le 8 τ.notAfter ++ (Nilas.le 1 τ.free.length ++ (τ.free ++ y)) := by
    rw [drop_add, e0, List.drop_left' (le_len ..)]
  have e2 : z.drop (a + 16) = Nilas.le 1 τ.free.length ++ (τ.free ++ y) := by
    rw [show a + 16 = a + 8 + 8 from rfl, drop_add, e1, List.drop_left' (le_len ..)]
  have e3 : z.drop (a + 17) = τ.free ++ y := by
    rw [show a + 17 = a + 16 + 1 from rfl, drop_add, e2, List.drop_left' (le_len ..)]
  have g : termsEnd z a = a + 17 + τ.free.length := by
    rw [termsEnd, getD_drop, e2, le_one (by omega)]; rfl
  refine ⟨g, ?_, by rw [drop_add, e3, List.drop_left]⟩
  rw [termsAt, g, e0, e1, e3, number_le8 h1, number_le8 h2, Nat.add_sub_cancel_left, List.take_left]
theorem termsOf_bytes {τ : Nilas.Terms} (y : Bytes) (h1 : τ.notBefore < 2 ^ 64) (h2 : τ.notAfter < 2 ^ 64)
    (h3 : τ.free.length ≤ 255) : termsOf (τ.bytes ++ y) = some (τ, τ.bytes.length) := by
  obtain ⟨g, t, -⟩ := terms_at (z := τ.bytes ++ y) (a := 0) rfl h1 h2 h3
  have g' : ((τ.bytes ++ y).getD 16 0).val = τ.free.length := by unfold termsEnd at g; simpa using g
  have l : (τ.bytes ++ y).length = 17 + τ.free.length + y.length := by rw [List.length_append, terms_length]
  rw [termsAt, g] at t
  rw [termsOf, g', if_pos ⟨by omega, by omega⟩, terms_length]
  refine congrArg (fun x => some (x, _)) (Eq.trans ?_ t)
  simp only [List.drop_zero, zero_add, Nat.add_sub_cancel_left]

theorem openOf_request {S : List ℕ} (hS : ∀ j ∈ S, j < 256) (ds : List Dig) (hd : ds.length = S.length) (salt : Nilas.Salt)
    (sum : Vec 6 Fq) : openOf S.length (byteList S ++ (joined ds ++ (List.ofFn salt ++ bodyBytes sum))) = some (S, ds, salt, sum) := by
  have l1 := byteList_length S
  have l2 : (joined ds).length = 64 * S.length := by rw [joined_length, hd]
  have l3 : (List.ofFn salt).length = 32 := List.length_ofFn
  have e3 := List.drop_left' (l₂ := joined ds ++ (List.ofFn salt ++ bodyBytes sum)) l1
  have e2 : (byteList S ++ (joined ds ++ (List.ofFn salt ++ bodyBytes sum))).drop (65 * S.length) =
      List.ofFn salt ++ bodyBytes sum := by
    rw [show 65 * S.length = S.length + 64 * S.length by omega, drop_add, e3, List.drop_left' l2]
  have e1 : (byteList S ++ (joined ds ++ (List.ofFn salt ++ bodyBytes sum))).drop (65 * S.length + 32) =
      bodyBytes sum ++ [] := by rw [drop_add, e2, List.drop_left' l3, List.append_nil]
  rw [openOf, if_pos ⟨by simp only [List.length_append, l1, l2, l3, body_length]; omega, fun i hi => by
    rw [e1, body_field sum [] i hi]; exact ZMod.val_lt _⟩]
  congr 1
  refine Prod.ext (by rw [List.take_left' l1]; exact vals_byteList hS) (Prod.ext (by rw [e3, ← hd, digestsOf_joined])
    (Prod.ext (by rw [e2, fix_append]) (funext fun i => ?_)))
  dsimp only
  rw [e1, body_field sum [] i i.isLt, ZMod.natCast_zmod_val]

theorem revealOf_request {b : ℕ} (ds : List Dig) (salt : Nilas.Salt) (sum : Pad b) (ctx M : Bytes) (hc : ctx.length ≤ 255) :
    revealOf ds.length b (List.ofFn salt ++ joined ds ++ padBytes sum ++ Nilas.le 1 ctx.length ++ ctx ++ M) =
      some (salt, ds, sum, ctx, M) := by
  have l2 : (joined ds).length = 64 * ds.length := joined_length ds
  have l3 : (List.ofFn salt).length = 32 := List.length_ofFn
  have l4 : (padBytes sum).length = 192 * b := pad_length sum
  have l5 := le_one (show ctx.length < 256 by omega)
  simp only [List.append_assoc, l5]
  generalize hx : List.ofFn salt ++ (joined ds ++ (padBytes sum ++ ([⟨ctx.length, by omega⟩] ++ (ctx ++ M)))) = x
  have e3 : x.drop 32 = joined ds ++ (padBytes sum ++ ([⟨ctx.length, by omega⟩] ++ (ctx ++ M))) := hx ▸ List.drop_left' l3
  have e1 : x.drop (32 + 64 * ds.length) = padBytes sum ++ ([⟨ctx.length, by omega⟩] ++ (ctx ++ M)) := by
    rw [drop_add, e3, List.drop_left' l2]
  have e4 : x.drop (32 + 64 * ds.length + 192 * b) = [⟨ctx.length, by omega⟩] ++ (ctx ++ M) := by
    rw [drop_add, e1, List.drop_left' l4]
  have e5 : x.drop (32 + 64 * ds.length + 192 * b + 1) = ctx ++ M := by rw [drop_add, e4]; rfl
  have hl : x.length = 32 + 64 * ds.length + 192 * b + 1 + ctx.length + M.length := by
    rw [← hx]; simp only [List.length_append, l2, l3, l4, List.length_singleton]; omega
  have hg : (x.getD (32 + 64 * ds.length + 192 * b) 0).val = ctx.length := by rw [getD_drop, e4]; rfl
  have h1 : fix 32 x = salt := hx ▸ fix_append salt _
  have h2 : digestsOf ds.length (x.drop 32) = ds := by rw [e3]; exact digestsOf_joined ds _
  have h3 : (fun i : Fin (6 * 256) => (field b (x.drop (32 + 64 * ds.length)) i : ZMod (2 ^ b))) = sum := funext fun i => by
    rw [e1, pad_field sum _ i i.isLt, ZMod.natCast_zmod_val]
  simp only [revealOf]
  rw [hg, if_pos ⟨by omega, by omega⟩, h1, h2, h3, drop_add x _ ctx.length, e5, List.take_left, List.drop_left]

/-- A response inside the range of the wire is read back. -/
theorem responseOf_bytes {b : ℕ} (hb : 1 ≤ b) {z : Vec 5 ℤ} (hz : size z < 2 ^ (b - 1)) : responseOf b (responseBytes b z) = z := by
  funext i
  have e : (2 : ℤ) ^ b = 2 * 2 ^ (b - 1) := by rw [← pow_succ']; congr 1; omega
  have p : (0 : ℤ) < 2 ^ (b - 1) := by positivity
  have hi : (z i).natAbs < 2 ^ (b - 1) := (Finset.le_sup (f := fun i => (z i).natAbs) (Finset.mem_univ i)).trans_lt hz
  have hi' : ((z i).natAbs : ℤ) < 2 ^ (b - 1) := by exact_mod_cast hi
  rw [responseOf, responseBytes, ← List.append_nil (bitPack ..), field_bitPack _ [] (by omega) (fun j => by
    have := Int.emod_lt_of_pos (z j + 2 ^ (b - 1)) (show (0 : ℤ) < 2 ^ b by positivity)
    have h0 := Int.emod_nonneg (z j + 2 ^ (b - 1)) (show (2 : ℤ) ^ b ≠ 0 by positivity)
    zify; rwa [Int.toNat_of_nonneg h0]) i i.isLt, centre]
  show (((z i + 2 ^ (b - 1)) % 2 ^ b).toNat : ℤ) - _ = _
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_of_nonneg (by omega)]
  ring

theorem flatten_length {vs : List Bytes} {n : ℕ} (h : ∀ v ∈ vs, v.length = n) : vs.flatten.length = vs.length * n := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.flatten_cons, List.length_append, h v (by simp), ih fun w hw => h w (by simp [hw]), List.length_cons]; ring
theorem chunk_at {vs : List Bytes} {n : ℕ} (h : ∀ v ∈ vs, v.length = n) (j : ℕ) (hj : j < vs.length) :
    (vs.flatten.drop (n * j)).take n = vs[j] := by
  induction vs generalizing j with
  | nil => simp at hj
  | cons v vs ih =>
    have l := h v (by simp)
    rcases j with _ | j
    · simp [l]
    · rw [List.flatten_cons, show n * (j + 1) = n + n * j by ring, drop_add, List.drop_left' l]
      exact ih (fun w hw => h w (by simp [hw])) j (by simpa using hj)

variable {O : Oracles} {set : ℕ} {P : Nilas.Params} {L : Nilas.Committee Bytes} {X : nilas.Ext}
/-- The test takes a certificate whose parts are in order and whose vouches pass. -/
theorem check_takes (hX : Runs X O) {v : list.List} (hL : ListHolds O set L v) (nd : L.keys.Nodup) {x : Slice U8} {S : List ℕ} {pk : Bytes}
    {τ : Nilas.Terms} {vs : List Bytes} (hx : bytes x.val = Nilas.le 1 S.length ++ byteList S ++ pk ++ τ.bytes ++ vs.flatten)
    (hS : S.length = L.t) (hR : Rising L.n S) (hτ : τ.Fit L) (lp : pk.length = 1952) (lv : vs.length = L.t)
    (lσ : ∀ σ ∈ vs, σ.length = sigLen set)
    (hv : ∀ (j : ℕ) p σ, S[j]? = some p → vs[j]? = some σ → ∃ key, L.key p = some key ∧ O.verify set key
      (Nilas.formatted Nilas.vouchContext (bytes v.hash.val ++ Nilas.le 1 L.t ++ byteList S ++ pk ++ τ.bytes)) σ = true) :
    ∃ k, @certificate.check X v x = ok (.Ok k) ∧ nats k.signers.val = S ∧ bytes k.pk.val = pk ∧ terms k.terms = τ := by
  obtain ⟨-, o2, o3, o4, -⟩ := hL.1
  obtain ⟨f1, f2, f3⟩ := hτ
  have big := max_ge
  have sl : sigLen set ≤ 4627 := by unfold sigLen; split <;> omega
  have lf := flatten_length lσ
  have m : L.t * sigLen set ≤ 128 * 4627 := Nat.mul_le_mul (by omega) sl
  have len : x.val.length = 1 + L.t + 1952 + 17 + τ.free.length + L.t * sigLen set := by
    rw [← bytes_length, hx]
    simp only [List.length_append, le_len, byteList_length, hS, lp, terms_length, lf, lv]; omega
  have small : ∀ j ∈ S, j < 256 := fun j hj => by have := (hR.2 j hj).2; omega
  simp only [List.append_assoc] at hx
  have d1 : (bytes x.val).drop 1 = byteList S ++ (pk ++ (τ.bytes ++ vs.flatten)) := by rw [hx, List.drop_left' (le_len ..)]
  have d2 : (bytes x.val).drop (1 + L.t) = pk ++ (τ.bytes ++ vs.flatten) := by
    rw [drop_add, d1, List.drop_left' ((byteList_length S).trans hS)]
  have d3 : (bytes x.val).drop (1 + L.t + 1952) = τ.bytes ++ vs.flatten := by rw [drop_add, d2, List.drop_left' lp]
  obtain ⟨t1, t2, t3⟩ := terms_at d3 (by omega) (by omega) f3
  obtain ⟨res, e, h⟩ := spec_imp_exists (check_spec hX v x hL (by omega) _ rfl)
  rw [if_pos nd, CheckPost, if_neg (by rw [hx, hS, le_one (by omega)]; simp; omega), t1, if_neg (by omega)] at h
  obtain ⟨S', pk', τ', eS, epk, eτ, h⟩ := h
  rw [d1, List.take_left' ((byteList_length S).trans hS)] at eS
  rw [d2, List.take_left' lp] at epk
  rw [t2] at eτ
  have nS : nats S' = S := by rw [← vals_bytes, ← eS, vals_byteList small]
  have fit : τ'.not_before.val ≤ τ'.not_after.val ∧ τ'.not_after.val ≤ L.last ∧ τ'.note.val.length ≤ 255 := by
    subst eτ; exact ⟨f1, f2, by simpa [terms] using f3⟩
  rw [CheckTail, if_neg (by omega), nS, if_neg (not_not.2 hR), if_neg (not_not.2 fit), if_neg, ← eτ, ← epk] at h
  · obtain ⟨k, rfl, -, p⟩ := h
    exact ⟨k, e, p⟩
  · rintro ⟨j, hj, c⟩
    obtain ⟨key, k1, k2⟩ := hv j _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))
    have p1 := (hR.2 _ (List.getElem_mem (show j < S.length by omega))).1
    rw [Nilas.Committee.key, if_neg (by omega)] at k1
    rw [drop_add, t3, chunk_at lσ j (by omega), List.getD_eq_getElem S 0 (by omega), List.getD_eq_getElem?_getD, k1,
      Option.getD_some, ← eS, ← epk, ← eτ, k2] at c
    cases c
end Refine.Nilas.Signs
