import Fips.Twin
import OnProgram.Sample
import OnProgram.FastMul
/-! Parts of key generation. -/
namespace MlDsa.PCode
open MlDsa.Lang MlDsa.Pf MlDsa.Code MlDsa.PPf
open MlDsa.Signer.Spec (Short Pass pattern secret packed unpacked rows flat cent high failZ failR hint hintOk)
open Problems (Mat tab polysQ)
open Sig.Polys (Rq coef toq ofInts matVec)
open Sig.Encode (sigEncode weight hintBitPack hintBitUnpack)
open Rounding (power2Round highBits lowBits useHint)
open Classical
variable (O : Oracle)

def pat (b : Nat) : Nat := (if b % 16 < 15 then 1 else 0) + if b / 16 < 15 then 2 else 0
def one (l : List Nat) (z : Nat) : List Nat := if z < 15 then l ++ [z] else l
/-- The accepted halves of the first t bytes. -/
def accH (s : Vec) : Nat → List Nat
  | 0 => []
  | t + 1 => one (one (accH s t) (rd s t % 16)) (rd s t / 16)
theorem halves_acc {s : Vec} (t : Nat) (h : t ≤ s.size) : Fips.halves (s.toList.take t) = (accH s t).map fun z : Nat => (2 : Int) - z % 5 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : s.toList.take (t + 1) = s.toList.take t ++ [rd s t] := by
      rw [← toList_slice_zero, ← toList_slice_zero, toList_slice_map (by omega), toList_slice_map (by omega), List.range_succ]; simp
    have ih := ih (by omega)
    simp only [Fips.halves_eq] at ih ⊢
    rw [e, List.flatMap_append, List.filterMap_append, ih, accH, one, one]
    by_cases a : rd s t % 16 < 15 <;> by_cases b : rd s t / 16 < 15 <;> simp [a, b]
theorem accH_lt (s : Vec) (t : Nat) : ∀ z ∈ accH s t, z < 15 := by
  have o : ∀ l z, (∀ x ∈ l, x < 15) → ∀ x ∈ one l z, x < 15 := fun l z h x hx => by
    unfold one at hx
    split at hx
    · next c => rcases List.mem_append.1 hx with e | e; exact h x e; rw [List.mem_singleton.1 e]; exact c
    · exact h x hx
  induction t with
  | zero => intro z hz; cases hz
  | succ t ih => exact o _ _ (o _ _ ih)
def Taken (a : Vec) (n : Nat) (l : List Nat) : Prop :=
  n ≤ l.length ∧ (256 ≤ n ∨ n = l.length) ∧ ∀ k, k < n → rd a k = l.getD k 0
theorem Taken.put {a : Vec} {n m z v : Nat} {l : List Nat} (h : Taken a n l) (hn : n = l.length) (hs : n < a.size)
    (hm : (z < 15 ∧ m = n + 1) ∨ (¬ z < 15 ∧ m = n)) (hv : v = z) : Taken (wr a n v) m (one l z) ∧ m = (one l z).length := by
  obtain ⟨-, -, i⟩ := h
  unfold one
  rcases hm with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · rw [if_pos c]
    refine ⟨⟨by simp; omega, .inr (by simp; omega), fun k hk => ?_⟩, by simp; omega⟩
    rw [getD_snoc, rd_wr]
    by_cases e : k = n
    · rw [if_pos (by omega), if_pos (by omega), hv]
    · rw [if_neg (by omega), if_neg (by omega)]; exact i k (by omega)
  · rw [if_neg c]
    exact ⟨⟨by omega, .inr hn, fun k hk => by rw [rd_wr_ne (by omega)]; exact i k hk⟩, hn⟩
theorem Taken.no {a : Vec} {n z : Nat} {l : List Nat} (h : Taken a n l) (hc : 256 ≤ n) : Taken a n (one l z) := by
  obtain ⟨i1, -, i3⟩ := h
  unfold one
  split
  · refine ⟨by simp; omega, .inl hc, fun k hk => ?_⟩
    rw [getD_snoc, if_neg (by omega)]; exact i3 k hk
  · exact ⟨i1, .inl hc, i3⟩
theorem took_two {a : Vec} {n x y : Nat} {l : List Nat} (h : Taken a n l) (hn : n < 256) (hs : a.size = 258) (hx : x < 256) (hy : y = pat x) :
    n + y % 2 + y / 2 ≤ 257 ∧ Taken (wr (wr a n (x % 16)) (n + y % 2) (x / 16)) (n + y % 2 + y / 2) (one (one l (x % 16)) (x / 16)) := by
  have p : y ≤ 3 ∧ (y % 2 = 1 ↔ x % 16 < 15) ∧ (y / 2 = 1 ↔ x / 16 < 15) := by rw [hy]; unfold pat; split <;> split <;> omega
  have t := h.put (m := n + y % 2) (z := x % 16) (by have := h.2.1; omega) (by omega) (by omega) rfl
  exact ⟨by omega, (t.1.put t.2 (by rw [size_wr]; omega) (by omega) rfl).1⟩
theorem pat_cases (b : Nat) : pat b ≤ 3 ∧ (pat b % 2 = 1 ↔ b % 16 < 15) ∧ (pat b / 2 = 1 ↔ b / 16 < 15) := by
  unfold pat; split <;> split <;> omega

theorem bounded.spec (a s : Vec) (ha : a.size = 256) (hs : s.size = 512) (hb : Bnd s 256) :
    bounded.Shows O [] [a, s] fun r out ms => ms = [.reveal (pattern s.toList)] ∧ r = bit (256 ≤ (Fips.halves s.toList).length) ∧
      (r = 1 → Is (out 0) 256 fun k => (2 - (Fips.halves s.toList).getD k 0).toNat) := by
  vc_start
  vc_for Fill p p₀ (fun t => pat (rd s t)) t
  · exact Fill.start
  · have := hb t
    vc
    exact inv.wr (by omega) (by show _ = pat _; unfold pat; split <;> split <;> omega)
  have hp : Is p 512 fun t => pat (rd s t) := inv.is sz_p
  have bp : Bnd p 256 := hp.bnd (by decide) fun k _ => by have := pat_cases (rd s k); omega
  have lp : p.toList = pattern s.toList := by rw [hp.toList, toList_eq_map hs, pattern, List.map_map]; rfl
  clear inv
  vc
  vc_for n ≤ 257 ∧ Taken b n (accH s t)
  · exact ⟨by omega, by omega, .inr (by simp [*, accH]), fun k hk => by omega⟩
  · have e : rd p t = pat (rd s t) := hp.2 t hi_t
    obtain ⟨e0, e1, e2⟩ := pat_cases (rd s t)
    have := hb t
    vc_split
    · have k := took_two inv.2 hc sz_b (hb t) e
      vc
      subst_vars
      exact k
    · vc
      exact ⟨inv.1, (inv.2.no (by omega)).no (by omega)⟩
  · vc
    have h := halves_acc (s := s) 512 (by omega)
    rw [List.take_of_length_le (by simp; omega)] at h
    obtain ⟨i1, i2, i3, i4⟩ := inv
    rw [h, List.length_map, lp]
    refine ⟨rfl, eq_bit (fun h => by omega) fun h => by omega, fun c => ⟨by first | exact size_slice (by omega) | omega, fun k hk => ?_⟩⟩
    have l : k < (accH s 512).length := by omega
    have z := accH_lt s 512 _ (List.getElem_mem l)
    rw [h_fifth.2 k hk]
    dsimp only
    try rw [h_vcopy]
    rw [rd_slice_lt hk, Nat.zero_add, i4 k (by omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem l, Option.map_some, Option.getD_some]
    rw [Nat.mod_eq_of_lt (show (accH s 512)[k] < 16 by omega)]
    generalize (accH s 512)[k] = x
    omega

theorem split.spec (u t : Vec) (p : Nat → Rq) (hu : u.size = 2048) (ht : Coefs t 8 p) :
    split.Does O [] [u, t] fun _ out => (Is (out 0) 2048 fun n => (power2Round (flat p n)).1.toNat) ∧
      Is (out 1) 2048 fun n => (4096 - (power2Round (flat p n)).2).toNat := by
  have st : t.size = 2048 := ht.size
  have key : ∀ n, n < 2048 → rd t n < 8380417 ∧ (rd t n + 4095) / 8192 = (power2Round (flat p n)).1.toNat ∧
      4096 + (rd t n + 4095) / 8192 * 8192 - rd t n = (4096 - (power2Round (flat p n)).2).toNat := fun n hn => by
    have a := ht.2 n (by omega)
    have b := Sig.Polys.coef_range (p (n / 256)) (n % 256)
    have c := Rounding.power2Round_spec (flat p n)
    have e : flat p n = (rd t n : Nat) := by unfold flat; dsimp only at a; omega
    have l : rd t n < 8380417 := ht.bnd n
    rw [show flat p n % 8380417 = (rd t n : Nat) by omega] at c
    generalize power2Round (flat p n) = r at *
    omega
  vc_start
  vc_for Fill u u₀ (fun n => (power2Round (flat p n)).1.toNat) n ∧ Fill t t₀ (fun n => (4096 - (power2Round (flat p n)).2).toNat) n
  · exact ⟨Fill.start, Fill.start⟩
  · have e := inv.2.here
    obtain ⟨k1, k2, k3⟩ := key n hi_n
    rw [← e] at k1 k2 k3
    vc
    exact ⟨inv.1.wr (by omega) (ha.trans k2), inv.2.wr (by omega) (by rw [ha]; exact k3)⟩
  · vc
    exact ⟨inv.1.is (by omega), inv.2.is (by omega)⟩

theorem halves_range (l : List Nat) (k : Nat) : -2 ≤ (Fips.halves l).getD k 0 ∧ (Fips.halves l).getD k 0 ≤ 2 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : (Fips.halves l)[k]? with
  | none => decide
  | some x =>
    obtain ⟨z, _, h⟩ := List.mem_filterMap.1 (Fips.halves_eq _ ▸ List.mem_of_getElem? e)
    split at h
    · cases h; rw [Option.getD_some]; omega
    · cases h
theorem packed_eq (c : Nat) (b : Int) (n : Nat) (v : Nat → Int) : packed c b n v = Spec.pack c (256 * n) fun m => (b - v m).toNat := by
  rw [packed, Fips.bitPack_eq]; exact Pm.pack_rows c n fun m => (b - v m).toNat
theorem pkOf_eq {ρ : Bytes} (l : ρ.length = 32) (b : ∀ x ∈ ρ, x < 256) (t : Nat → Int) : Signer.Spec.pkOf ρ t = ρ ++ Spec.pack 10 2048 fun n => (power2Round (t n)).1.toNat :=
  (Sig.Codec.pkEncode_eq l b _).trans <| congrArg (ρ ++ ·) (Pm.pack_rows 10 8 fun n => (power2Round (t n)).1.toNat)
theorem secret_tab (S : Nat → Bytes) {n : Nat} (hn : n < 3840) : secret (tab 15 S) n = (Fips.halves (S (n / 256))).getD (n % 256) 0 := by
  rw [secret, show (tab 15 S).getD (n / 256) [] = S (n / 256) by simp [tab, List.getD_eq_getElem?_getD, show n / 256 < 15 by omega]]
theorem pk_parts {a b : Vec} (ha : a.size = 32) (hb : b.size = 2560) :
    (splice (splice (zeros 2592) 0 a) 32 b).toList = a.toList ++ b.toList := by
  rw [toList_split (n := 32) (m := 2560) (by simp), slice_splice_out (by omega), slice_splice_same ha (by simp),
    slice_splice_same hb (by simp)]
theorem sk_parts {a b c d e : Vec} (ha : a.size = 32) (hb : b.size = 32) (hc : c.size = 64) (hd : d.size = 1440) (he : e.size = 3328) :
    (splice (splice (splice (splice (splice (zeros 4896) 128 d) 1568 e) 0 a) 32 b) 64 c).toList =
      a.toList ++ b.toList ++ c.toList ++ d.toList ++ e.toList := by
  generalize hz : splice (splice (splice (splice (splice (zeros 4896) 128 d) 1568 e) 0 a) 32 b) 64 c = z
  have s : z.size = 4896 := by rw [← hz]; simp
  have e1 : slice z 0 32 = a := by
    rw [← hz, slice_splice_out (by omega), slice_splice_out (by omega), slice_splice_same ha (by simp)]
  have e2 : slice z 32 32 = b := by rw [← hz, slice_splice_out (by omega), slice_splice_same hb (by simp)]
  have e3 : slice z 64 64 = c := by rw [← hz, slice_splice_same hc (by simp)]
  have e4 : slice z 128 1440 = d := by
    rw [← hz, slice_splice_out (by omega), slice_splice_out (by omega), slice_splice_out (by omega), slice_splice_out (by omega),
      slice_splice_same hd (by simp)]
  have e5 : slice z 1568 3328 = e := by
    rw [← hz, slice_splice_out (by omega), slice_splice_out (by omega), slice_splice_out (by omega), slice_splice_same he (by simp)]
  rw [← slice_all s, show 4896 = 32 + 32 + 64 + 1440 + 3328 from rfl, toList_slice_add, toList_slice_add, toList_slice_add,
    toList_slice_add, e1]
  exact congr (congrArg _ (congr (congrArg _ (congr (congrArg _ (congrArg _ (congrArg _ e2))) (congrArg _ e3))) (congrArg _ e4)))
    (congrArg _ e5)
end MlDsa.PCode
