import SpongeJoin.LawA
import Sponge.OKemFacts
import Kem.Math
import Model.PF.FilterB
/-! Products of chances, the noise of ML-KEM by chunks, and the largest chance of one ciphertext from a count of messages. -/
namespace Threshold.Moulin.Perm.Sp
open Skel Skel.Dist E2E Classical Kem
open Lang (Oracle rd stream)
open Sig.Encode (simpleBitUnpack simpleBitUnpack_pack simpleBitUnpack_lt bytesToBits bitsToInt intToBits)

noncomputable def yes (p : Prop) : Rat := if p then 1 else 0
theorem ind_yes (p : Prop) {d : Decidable p} : ind (@decide p d) = yes p := by by_cases p <;> simp [yes, *]
theorem yes_nonneg (p : Prop) : 0 ≤ yes p := ind_yes p (d := propDecidable p) ▸ ind_nonneg _
theorem yes_le {p : Prop} {x : Rat} (h : p → 1 ≤ x) (z : 0 ≤ x) : yes p ≤ x := by
  unfold yes; split
  · exact h ‹_›
  · exact z
theorem yes_mono {p q : Prop} (h : p → q) : yes p ≤ yes q := yes_le (fun a => le_of_eq' (if_pos (h a)).symm) (yes_nonneg q)
theorem yes_and (p q : Prop) : yes (p ∧ q) = yes p * yes q := by by_cases p <;> by_cases q <;> simp [yes, *]
theorem lsum_yes {α : Type} (u : List α) (p : α → Prop) : lsum u (fun a => yes (p a)) = (u.countP (p ·) : Nat) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [lsum_cons, ih, List.countP_cons]
    by_cases p a <;> simp [yes, Rat.natCast_add, *] <;> grind
theorem union {α ι : Type} (d : Dist α) (l : List ι) (p : ι → α → Prop) {c : Rat} (h : ∀ i ∈ l, (d.E fun x => yes (p i x)) ≤ c) :
    (d.E fun x => yes (∃ i ∈ l, p i x)) ≤ l.length * c := by
  rw [← lsum_const]
  refine Rat.le_trans (E_le_lsum_of_cover d l (h := fun i x => yes (p i x)) fun x _ => ?_) (lsum_le h)
  rw [lsum_yes]
  refine yes_le (fun ⟨i, a, b⟩ => ?_) Rat.natCast_nonneg
  exact Rat.natCast_le_natCast (a := 1).2 (List.countP_pos_iff.2 ⟨i, a, decide_eq_true b⟩)
/-- Events on distinct coordinates, each of chance at most w whatever the other coordinates are. -/
theorem all_le {I V κ : Type} [DecidableEq I] {S : Dist V} (hS : S.mass = 1) (e₀ : I → V) {u : List I} {w : Rat} (hw : 0 ≤ w)
    (pt : κ → I) (Q : κ → (I → V) → V → Prop) (L : List κ)
    (hu : ∀ k ∈ L, pt k ∈ u) (hn : L.Pairwise (pt · ≠ pt ·)) (h1 : ∀ k ∈ L, ∀ σ, (S.E fun s => yes (Q k σ s)) ≤ w)
    (h2 : ∀ k ∈ L, ∀ k' ∈ L, ∀ σ s, Q k (setAt σ (pt k') s) = Q k σ) :
    ((prodF (fun _ => S) e₀ u).E fun σ => yes (∀ k ∈ L, Q k σ (σ (pt k)))) ≤ w ^ L.length := by
  induction L with
  | nil => exact E_le_const _ (by simp) fun _ _ => yes_le (fun _ => by simp) (by simp)
  | cons k L ih =>
    have n := List.pairwise_cons.1 hn
    have m := @List.mem_cons_of_mem _ k
    have t := ih (fun a b => hu a (m b)) n.2 (fun a b => h1 a (m b)) fun a b c d => h2 a (m b) c (m d)
    rw [Ora.prodF_anew hS e₀ (hu k List.mem_cons_self), E_comm, List.length_cons, Rat.pow_succ]
    refine Rat.le_trans (E_mono _ fun σ => ?_) (Rat.le_trans (le_of_eq' (E_mul_right ..)) (Rat.mul_le_mul_of_nonneg_right t hw))
    refine Rat.le_trans (le_of_eq' (E_congr _ fun s => ?_)) (Rat.le_trans (le_of_eq' (E_mul_left ..))
      (Rat.mul_le_mul_of_nonneg_left (h1 k List.mem_cons_self σ) (yes_nonneg _)))
    refine (congrArg yes (propext ?_)).trans (yes_and ..)
    rw [List.forall_mem_cons, setAt_self, h2 k List.mem_cons_self k List.mem_cons_self, and_comm]
    exact and_congr_left fun _ => forall_congr' fun a => forall_congr' fun b => by
      rw [h2 a (m b) k List.mem_cons_self, setAt_ne _ _ (n.1 a b).symm]
/-- Half byte n of a chunk. -/
def nib (y : Y) (n : Nat) : Nat := (y (Fin.ofNat 64 (n / 2))).val / 16 ^ (n % 2) % 16
theorem chunk_le (P : Nat → Nat → Prop) {w : Rat} (hw : 0 ≤ w) (h : ∀ n, ((unifNat 16).E fun x => yes (P n x)) ≤ w) :
    ((unifT Y).E fun y => yes (∀ n < 128, P n (nib y n))) ≤ (w * w) ^ 64 := by
  have k := all_le (PF.unifT_mass (α := Fin 256)) (fun _ : Fin 64 => 0) (u := MM.univ _) (Rat.mul_nonneg hw hw) id
    (fun k _ b => P (2 * k) (b.val % 16) ∧ P (2 * k + 1) (b.val / 16)) (List.finRange 64)
    (fun _ _ => MM.mem_univ _) (List.nodup_finRange 64) (fun k _ _ => ?_) fun _ _ _ _ _ _ => rfl
  · rw [List.length_finRange] at k
    rw [Orc.unifT_fun 0]
    refine Rat.le_trans (E_mono _ fun y => yes_mono fun a k _ => ?_) k
    have b := a (2 * k) (by omega); have c := a (2 * k + 1) (by omega)
    rw [nib, show 2 * k.val / 2 = k by omega, Fin.ofNat_val_eq_self, Nat.mul_mod_right, Nat.pow_zero, Nat.div_one] at b
    rw [nib, show (2 * k.val + 1) / 2 = k by omega, Fin.ofNat_val_eq_self, show (2 * k.val + 1) % 2 = 1 by omega, Nat.mod_eq_of_lt (by omega)] at c
    exact ⟨b, c⟩
  have e := PF.unifNat_mul 16 16 fun x y => yes (P (2 * k) x) * yes (P (2 * k + 1) y)
  rw [PF.unifNat_fin] at e
  refine Rat.le_trans (le_of_eq' ((E_congr _ fun b => yes_and ..).trans e)) ?_
  simp only [E_mul_right, E_mul_left]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (h _) (E_nonneg _ fun _ => yes_nonneg _)) (Rat.mul_le_mul_of_nonneg_left (h _) hw)
/-- The noise of four bits, plus 2. -/
def rank (x : Nat) : Nat := x % 2 + x / 2 % 2 + 2 - (x / 4 % 2 + x / 8)
theorem rank_le (p : Nat → Prop) {c : Nat} (h : [2, 3, 3, 4, 1, 2, 2, 3, 1, 2, 2, 3, 0, 1, 1, 2].countP (p ·) ≤ c) :
    ((unifNat 16).E fun x => yes (p (rank x))) ≤ c / 16 := by
  replace h : ((List.range 16).map rank).countP (p ·) ≤ c := h
  rw [List.countP_map] at h
  rw [unifNat, E_unif, lsum_yes, Rat.div_def, Rat.mul_comm]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h) (by decide +kernel)

theorem strings_length : ∀ n, (strings n).length = 256 ^ n
  | 0 => rfl
  | n + 1 => by
    rw [strings, Sig.Encode.length_flatMap_const _ _ (256 ^ n) fun _ => by rw [List.length_map, strings_length n], List.length_range,
      Nat.pow_succ']
theorem strings_mem : ∀ {n : Nat} {x : Bytes}, x ∈ strings n ↔ x.length = n ∧ IsBytes x
  | 0, x => by cases x <;> simp [strings, IsBytes]
  | n + 1, [] => by simp [strings]
  | n + 1, b :: x => by
    simp only [strings, List.mem_flatMap, List.mem_map, List.mem_range, List.cons.injEq, strings_mem (n := n), IsBytes,
      List.length_cons, Nat.add_right_cancel_iff, List.forall_mem_cons]
    exact ⟨fun ⟨_, a, _, c, e, f⟩ => e ▸ f ▸ ⟨c.1, a, c.2⟩, fun h => ⟨b, h.2.1, x, ⟨h.1, h.2.2⟩, rfl, rfl⟩⟩
theorem prf_point {x : Bytes} {b j : Nat} (h : x ∈ strings 32) (hb : b < 256) (hj : j < 16) : (Dom.shake256, x ++ [b], j) ∈ points :=
  have h := strings_mem.1 h
  Ora.mem_points (.inr rfl) (bytes_append h.2 fun _ m => List.mem_singleton.1 m ▸ hb) (by simp [h.1]) hj
theorem unpack4 : ∀ (v : Bytes) (j : Nat), simpleBitUnpack 4 v j = v.getD (j / 2) 0 / 16 ^ (j % 2) % 16
  | [], j => by simp [simpleBitUnpack, bytesToBits, bitsToInt]
  | b :: v, 0 => by simp [simpleBitUnpack, bytesToBits, bitsToInt, intToBits]; omega
  | b :: v, 1 => by simp [simpleBitUnpack, bytesToBits, bitsToInt, intToBits]; omega
  | b :: v, j + 2 => by
    rw [show (j + 2) / 2 = j / 2 + 1 by omega, show (j + 2) % 2 = j % 2 by omega, List.getD_cons_succ, ← unpack4 v j]
    simp [simpleBitUnpack, bytesToBits, intToBits, show (j + 2) * 4 = j * 4 + 8 by omega]
variable {O O' : Oracle} {r x ek c : Bytes} {b n : Nat}
theorem last_inj (h : r ++ [n] = x ++ [b]) : r = x ∧ n = b := (List.append_inj' h rfl).imp_right List.head_eq_of_cons_eq
theorem stream_congr {d : Dom} (h : ∀ j, O (d, r, j) = O' (d, r, j)) : stream O d r n = stream O' d r n := by simp only [stream, h]
theorem xof_congr (h : ∀ j, O (.shake128, r, j) = O' (.shake128, r, j)) : Ora.XOF O r = Ora.XOF O' r := stream_congr h
theorem noise_congr (h : ∀ j, O (.shake256, r ++ [b], j) = O' (.shake256, r ++ [b], j)) : Ora.noise O r b = Ora.noise O' r b := by
  rw [Ora.noise, Ora.noise, show Ora.PRF O r b = Ora.PRF O' r b from stream_congr h]
theorem noise_at (h : n < 256) : rd (Ora.noise O r b) n = (rank (nib (O (.shake256, r ++ [b], n / 128)) (n % 128)) + 3327) % 3329 := by
  have e : simpleBitUnpack 4 (Ora.PRF O r b) n = nib (O (.shake256, r ++ [b], n / 128)) (n % 128) := by
    rw [unpack4, show Ora.PRF O r b = stream O .shake256 (r ++ [b]) 128 from rfl, Lang.getD_stream (by omega), Lang.byteAt, nib,
      Nat.div_div_eq_div_mul, show n % 128 % 2 = n % 2 by omega,
      show Fin.ofNat 64 (n % 128 / 2) = ⟨n / 2 % 64, by omega⟩ from Fin.ext (show n % 128 / 2 % 64 = n / 2 % 64 by omega)]
  have := simpleBitUnpack_lt 4 (Ora.PRF O r b) n
  rw [Ora.noise, rd_poly _ h, ← e, rank, q]
  dsimp only
  omega
theorem half {d : Nat} (h : d = 4 ∨ d = 5) (z : Nat) :
    (2 ^ (d + 1) * (z % 3329) + 3329) / 6658 % 2 ^ d ≠ (2 ^ (d + 1) * ((z + 1665) % 3329) + 3329) / 6658 % 2 ^ d := by
  have : (z + 1665) % 3329 = z % 3329 + 1665 ∨ (z + 1665) % 3329 + 1664 = z % 3329 := by omega
  generalize z % 3329 = x, (z + 1665) % 3329 = y at *
  have : let a := (2 ^ (d + 1) * x + 3329) / 6658; let b := (2 ^ (d + 1) * y + 3329) / 6658
      a < b ∧ b < a + 2 ^ d ∨ b < a ∧ a < b + 2 ^ d := by rcases h with rfl | rfl <;> omega
  rcases h with rfl | rfl <;> omega
/-- The last part of a ciphertext tells the message. -/
theorem told {d : Nat} (hd : d = 4 ∨ d = 5) {w : Poly} {m m' : Fin 32 → Fin 256}
    (h : compress d (add w (decompress 1 (bytesOf m))) = compress d (add w (decompress 1 (bytesOf m')))) : m = m' := by
  have b : ∀ m : Fin 32 → Fin 256, Spec.pack 1 256 (simpleBitUnpack 1 (bytesOf m)) = bytesOf m := fun m =>
    (Pm.pack_congr fun i _ => bitUnpack_eq 1 _ i).trans <| Pm.pack_unpack (by rw [PF.bytesOf_length]) fun _ a => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 a; exact Fin.isLt _
  refine PF.bytesOf_inj ((b m).symm.trans ((Pm.pack_congr fun n a => ?_).trans (b m')))
  have e := congrArg (simpleBitUnpack d · n) h
  simp only [compress, simpleBitUnpack_pack _ _ _ a, get_eq, rd_add _ _ a, decompress, rd_poly _ a, q, Nat.mod_mod] at e
  have := simpleBitUnpack_lt 1 (bytesOf m) n; have := simpleBitUnpack_lt 1 (bytesOf m') n
  generalize simpleBitUnpack 1 (bytesOf m) n = u, simpleBitUnpack 1 (bytesOf m') n = v, rd w n = z at *
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | k : u = 0 ∧ v = 1 ∨ u = 1 ∧ v = 0 ∨ u = v := by omega
  · exact absurd e (half hd z)
  · exact absurd e.symm (half hd z)
  · exact k
/-- The coins for the message m, and entry i of u before the noise. -/
def coins (O : Oracle) (ek : Bytes) (m : Fin 32 → Fin 256) : Bytes := (Ora.G O (bytesOf m ++ Ora.H O ek)).drop 32
def pre (O : Oracle) (ρ r : Bytes) (i : Nat) : Poly := nttInv (dot (Ora.matrix O ρ · i) fun i => ntt (Ora.noise O r i))
theorem coins_mem (m : Fin 32 → Fin 256) : coins O ek m ∈ strings 32 :=
  strings_mem.2 ⟨by rw [coins, List.length_drop, Ora.length_G], bytes_drop (Ora.G_bytes _) _⟩
theorem rho_mem (s : Bytes) : Ora.rho O s ∈ strings 32 := strings_mem.2 ⟨Ora.length_rho _, bytes_take (Ora.G_bytes _) _⟩
/-- SpreadAt γ ε holds if more than t messages give one ciphertext only for bad tables, these have a chance of ε at most, and t / 2^256 ≤ γ. -/
theorem spread_of {Bad : Oracle → Prop} {t : Nat} {γ ε : Rat} (h : (tables.E fun O => yes (Bad O)) ≤ ε) (g : t / 2 ^ 256 ≤ γ)
    (k : ∀ O s c (l : List (Fin 32 → Fin 256)), l.Nodup → t < l.length → (∀ m ∈ l, (encAt O (Kem.Ora.keyGen O s).1 m).1 = c) → Bad O) :
    SpreadAt γ ε := by
  have z : (0 : Rat) ≤ ((2 : Rat) ^ 256)⁻¹ := by decide +kernel
  rw [Rat.div_def] at g
  refine ⟨Rat.le_trans (Rat.mul_nonneg Rat.natCast_nonneg z) g,
    Rat.le_trans (E_mono _ fun O => Rat.le_trans (le_of_eq' (ind_yes _)) (yes_mono fun ⟨x, c, a, b⟩ => ?_)) h⟩
  obtain ⟨s, -, rfl⟩ := supp_map a
  obtain ⟨l, n, e, m⟩ := MM.exists_list fun m => (encAt O (Kem.Ora.keyGen O s).1 m).1 = c
  refine k O s c l n (Nat.lt_of_not_le fun u => Rat.not_lt.2 (Rat.le_trans ?_ g) b) fun a b => (m a).1 b
  have v := PF.Pr_unifT fun m => (encAt O (Kem.Ora.keyGen O s).1 m).1 = c
  simp only [Pr, ind_yes, MM.card_fun, MM.card_fin, Rat.div_def, ← e] at v
  refine Rat.le_trans (le_of_eq' ((E_map ..).trans ((E_congr _ fun _ => ind_yes _).trans v))) ?_
  rw [show ((256 ^ 32 : Nat) : Rat) = 2 ^ 256 by decide +kernel]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 u) z
end Threshold.Moulin.Perm.Sp
