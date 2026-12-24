import Refine.GraupelReshare.Proof.Base
import Refine.Graupel.Proof.Weighted
import Refine.Graupel.Proof.Sampler
import Refine.GraupelFhe.Proof.More
import Refine.Graupel.Proof.Keys
/-! # Vectors modulo Q as bytes, and Lagrange weights at any points -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset

namespace Values
open Refine.Graupel.Residues
theorem flatMap_range {α : Type} (m n : ℕ) (f : ℕ → ℕ → α) :
    (List.range m).flatMap (fun i => (List.range n).map (f i)) = (List.range (m * n)).map fun j => f (j / n) (j % n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.map_append, List.map_map]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have hj := List.mem_range.1 hj
    simp only [Function.comp_apply]
    congr 1
    · have hn : 0 < n := by omega
      rw [Nat.mul_comm m n, Nat.mul_add_div hn, Nat.div_eq_of_lt hj]; omega
    · rw [Nat.mul_comm m n, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
/-- The residues of n values, limb after limb. -/
abbrev limbList (n : ℕ) (x : ℕ → ZQ) : List ℕ := (List.range (6 * n)).map fun j => (x (j % n)).val % prime (j / n)
/-- The same pieces of each limb, in a row. -/
theorem flatMap_range_take {α : Type} [Inhabited α] (v : List α) (n m a : ℕ) (hm : a + m ≤ n) (hl : v.length = 6 * n) :
    (List.range 6).flatMap (fun i => (v.drop (n * i + a)).take m) =
      (List.range (m * 6)).map fun j => v[n * (j / m) + a + j % m]! := by
  rw [Nat.mul_comm m 6, ← flatMap_range 6 m fun i k => v[n * i + a + k]!]
  refine List.flatMap_congr fun i hi => ?_
  have hi := List.mem_range.1 hi
  have b6 : n * i + n ≤ 6 * n := by nlinarith
  refine List.ext_getElem (by simp only [List.length_take, List.length_drop, List.length_map, List.length_range, hl]; omega)
    fun k h1 h2 => ?_
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
  simp only [List.length_map, List.length_range] at h2
  rw [getElem!_pos v _ (by rw [hl]; omega)]
theorem limbBytes_eq (n : ℕ) (x : ℕ → ZQ) : limbBytes n x = pack (2 ^ 28) (limbList n x) := by
  rw [limbBytes, flatMap_range 6 n fun i k => (x k).val % prime i]
theorem limbList_length (n : ℕ) (x : ℕ → ZQ) : (limbList n x).length = 6 * n := by simp
theorem limbList_get (n : ℕ) (x : ℕ → ZQ) (i k : ℕ) (hi : i < 6) (hk : k < n) :
    (limbList n x)[n * i + k]! = (x k).val % prime i := by
  have h : n * i + k < 6 * n := by nlinarith
  rw [getElem!_pos _ _ (by simpa using h), List.getElem_map, List.getElem_range]
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  simp
theorem limbList_lt (n : ℕ) (x : ℕ → ZQ) : ∀ y ∈ limbList n x, y < 2 ^ 28 := by
  intro y hy
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
  have hj := List.mem_range.1 hj
  have hi : j / n < 6 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · omega
    · exact (Nat.div_lt_iff_lt_mul hn).2 (by linarith)
  exact (Nat.mod_lt _ (by have := prime_bound _ hi; omega)).trans (prime_bound _ hi).2
end Values
open Values

theorem limbBytes_length (n : ℕ) (x : ℕ → ZQ) : (limbBytes n x).length = 21 * n := by
  rw [limbBytes_eq, pack_length, Residues.size_28, limbList_length]; omega
theorem limbBytes_of_limbs {n : ℕ} {v : List U32} {x : ℕ → ZQ} (h : Limbs n v x) : pack (2 ^ 28) (nats v) = limbBytes n x := by
  rw [limbBytes_eq]; congr 1
  refine List.ext_getElem (by rw [nats_length, h.1, limbList_length]) fun j h1 h2 => ?_
  have hj : j < 6 * n := by simpa [h.1] using h1
  have e := limbList_get n x (j / n) (j % n) (by
    rcases Nat.eq_zero_or_pos n with rfl | hn; · omega
    exact (Nat.div_lt_iff_lt_mul hn).2 (by linarith)) (Nat.mod_lt _ (by omega))
  rw [Nat.div_add_mod, getElem!_pos _ _ (by simpa using h2)] at e
  have := h.2 (j / n) ((Nat.div_lt_iff_lt_mul (by omega)).2 (by linarith)) (j % n) (Nat.mod_lt _ (by omega))
  rw [Nat.div_add_mod, getElem!_pos _ _ (by simpa using h1.trans_le (by simp))] at this
  simp only [nats, List.getElem_map, this, e]
theorem val_eq_of_mod {a b : ZQ} (h : ∀ i < 6, a.val % prime i = b.val % prime i) : a = b := by
  have co : ((List.range 6).map prime).Pairwise Nat.Coprime := by decide +kernel
  have hQ : Q = ((List.range 6).map prime).prod := by decide +kernel
  refine ZMod.val_injective _ ?_
  have hm : a.val ≡ b.val [MOD ((List.range 6).map prime).prod] := by
    refine (Nat.modEq_list_prod_iff co).2 fun i => ?_
    have hi : i.val < 6 := by simpa using i.2
    simpa [Nat.ModEq] using h i.val hi
  rw [← hQ] at hm
  exact Nat.ModEq.eq_of_lt_of_lt hm (ZMod.val_lt a) (ZMod.val_lt b)
theorem limbBytes_inj {n : ℕ} {x y : ℕ → ZQ} (h : limbBytes n x = limbBytes n y) : ∀ k < n, x k = y k := by
  rw [limbBytes_eq, limbBytes_eq] at h
  have e := pack_inj (by rw [limbList_length, limbList_length]) (limbList_lt n x) (limbList_lt n y) h
  intro k hk
  refine val_eq_of_mod fun i hi => ?_
  have := congrArg (·[n * i + k]!) e
  simpa only [limbList_get n _ i k hi hk] using this
theorem limbs_unique {n : ℕ} {v w : List U32} {x y : ℕ → ZQ} (hv : Limbs n v x) (hw : Limbs n w y) : v = w ↔ ∀ k < n, x k = y k := by
  constructor
  · rintro rfl; exact limbBytes_inj ((limbBytes_of_limbs hv).symm.trans (limbBytes_of_limbs hw))
  · intro e
    refine List.ext_getElem (by rw [hv.1, hw.1]) fun j h1 h2 => ?_
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have := hv.1; simp at this; simp [this] at h1
      · exact hn
    have hi : j / n < 6 := (Nat.div_lt_iff_lt_mul hn).2 (by rw [← hv.1]; linarith)
    have a := hv.2 (j / n) hi (j % n) (Nat.mod_lt _ hn)
    have b := hw.2 (j / n) hi (j % n) (Nat.mod_lt _ hn)
    rw [Nat.div_add_mod, getElem!_pos v j h1] at a
    rw [Nat.div_add_mod, getElem!_pos w j h2] at b
    exact UScalar.eq_of_val_eq (by rw [a, b, e _ (Nat.mod_lt _ hn)])
theorem length_any (count : Usize) (h : count.val ≤ 2 ^ 20) : graupel.sharing.length count ⦃ r => r.val = 21 * count.val ⦄ := by
  have := usize_big
  unfold graupel.sharing.length
  rw [Residues.limbs_val]
  step*
namespace Values
open Refine.Graupel.Residues
/-- Each word lies below the prime of its limb. -/
def InRange' (c : ℕ) (v : List ℕ) : Prop := ∀ i < 6, ∀ y ∈ (v.drop (c * i)).take c, y < prime i
theorem read_loop0_any (x : Slice U8) (c n : Usize) (hn : n.val = 3 * c.val) (hc : c.val ≤ 2 ^ 20) (hx : x.val.length = 21 * c.val)
    (o : zeroize.Zeroizing (alloc.vec.Vec U32)) (ho : o.val.val = []) :
    graupel.sharing.read_loop0 ⟨0#usize, n⟩ x o ⦃ r => nats r.val.val = fields 28 (6 * c.val) (number (bytes x.val)) ⦄ := by
  have := usize_big
  refine index_loop _ (fun k o => nats o.val.val = fields 28 (2 * k) (number (bytes x.val))) _ _ _ _ (by simp)
    (by simp [ho, fields, nats]) ?_ ?_
  · intro k it it' o hk e ho
    have len : o.val.val.length = 2 * k.val := by simpa using congrArg List.length ho
    unfold graupel.sharing.read_loop0.body
    simp only [e, bind_tc_ok, Residues.zz_mut, bits_val]
    refine spec_bind (index_mut_to _ 7#usize (by simp)) ?_
    rintro ⟨s, back⟩ ⟨es, eback⟩
    dsimp only at es eback ⊢
    have ls : s.val.length = 7 := by rw [es]; simp
    step as ⟨i, ei⟩
    step as ⟨i1, ei1⟩
    step as ⟨j, ej⟩
    step as ⟨s1, es1, ls1⟩
    step as ⟨s2, es2⟩
    step as ⟨both, eb⟩
    have eb' : both.val = number (bytes x.val) / 2 ^ (2 * k.val * 28) % 2 ^ 56 := by
      have : both = core.num.U64.from_le_bytes (back s2) := Rust.Scalar.ueq eb
      rw [this, u64_from_le, eback _ (by rw [es2]; scalar_tac), es2, es1, List.slice, ej, ei1, ei, Nat.add_sub_cancel_left,
        bytes_append, show bytes (List.drop (7#usize).val (Array.repeat 8#usize 0#u8).val) = List.replicate 1 0 from rfl,
        number_zeros, bytes_take, bytes_drop, number_part, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_mul]
      congr 3; omega
    step as ⟨m, em⟩
    step as ⟨a, ea⟩
    have ea' : a.val = both.val % 2 ^ 28 := by rw [← Rust.Scalar.and_low em]; exact ea
    step as ⟨a', ea2⟩
    step as ⟨v1, ev1⟩
    step as ⟨b, eb2⟩
    step as ⟨b', eb3⟩
    step as ⟨v3, ev3⟩
    refine ⟨_, rfl, ?_⟩
    have : both.val < 2 ^ 56 := eb' ▸ Nat.mod_lt _ (by positivity)
    have e1 : a'.val = both.val % 2 ^ 28 := by rw [← ea']; scalar_tac
    have e2 : b'.val = both.val / 2 ^ 28 := by
      rw [Nat.shiftRight_eq_div_pow] at eb2
      rw [← eb2]; scalar_tac
    rw [show 2 * (k.val + 1) = 2 * k.val + 1 + 1 by omega, fields_succ, fields_succ, ← ho, ev3, ev1]
    simp only [nats, List.map_append, List.map_cons, List.map_nil, e1, e2, eb']
    congr 3
    · exact Nat.mod_mod_of_dvd _ (by norm_num)
    · rw [show (2 : ℕ) ^ 56 = 2 ^ 28 * 2 ^ 28 by norm_num, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add,
        Nat.add_mul]
  · intro it it' o e ho
    unfold graupel.sharing.read_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [ho, hn]; ring_nf⟩
theorem read_loop1_any (count : Usize) (hc : count.val ≤ 2 ^ 20) (o : zeroize.Zeroizing (alloc.vec.Vec U32))
    (hl : o.val.val.length = 6 * count.val) (ho : ∀ y ∈ o.val.val, y.val < 2 ^ 28) :
    graupel.sharing.read_loop1 ⟨0#usize, 6#usize⟩ count o 0#u32 ⦃ r => (r.val / 2 ^ 31 = 0 ↔ InRange' count.val (nats o.val.val)) ⦄ := by
  have := usize_big
  refine index_loop _ (fun k r => r.val / 2 ^ 31 = 0 ↔
    ∀ i < k, ∀ y ∈ ((nats o.val.val).drop (count.val * i)).take count.val, y < prime i) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' r hk e hr
    have hk' : k.val < 6 := hk
    unfold graupel.sharing.read_loop1.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    obtain ⟨hkc, hkc'⟩ : (k.val + 1) * count.val ≤ 6 * 2 ^ 20 ∧ k.val * count.val ≤ 6 * 2 ^ 20 :=
      ⟨Nat.mul_le_mul (by omega) hc, Nat.mul_le_mul (by omega) hc⟩
    step as ⟨w, ew⟩
    step as ⟨j, ej⟩
    step as ⟨b, eb⟩
    step as ⟨c, ec⟩
    have hcw : c.val ≤ w.val.length := by rw [ew, ec, eb, hl]; exact Nat.mul_le_mul_right _ (by omega)
    have hjc : j.val ≤ c.val := by rw [ej, ec, eb]; exact Nat.mul_le_mul_right _ (by omega)
    step as ⟨s, es, ls⟩
    step as ⟨p, ep⟩
    have ep' : p.val = prime k.val := by rw [← primes_get _ hk', ep, getElem!_pos]
    have es' : s.val = (o.val.val.drop (count.val * k.val)).take count.val := by
      rw [es, List.slice, ew, ec, eb, ej]; congr 1
      · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
      · rw [Nat.mul_comm]
    have := ep' ▸ prime_bound _ hk'
    have : ∀ y ∈ s.val, y.val < 2 ^ 28 := fun y hy => ho y (List.mem_of_mem_drop (List.mem_of_mem_take (es' ▸ hy)))
    step as ⟨d, ed⟩
    step as ⟨r', er⟩
    refine ⟨_, rfl, ?_⟩
    rw [show r'.val = (r ||| d).val from er, or_top32, hr, ed, es', ep', Nat.forall_lt_succ_right]
    simp only [nats, ← List.map_drop, ← List.map_take, List.forall_mem_map]
  · intro it it' r e hr
    unfold graupel.sharing.read_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
theorem inRange_limbList (n : ℕ) (y : ℕ → ZQ) : InRange' n (limbList n y) := by
  intro i hi z hz
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
  simp only [List.length_take, List.length_drop, limbList_length] at hk
  have hkn : k < n := by omega
  have := limbList_get n y i k hi hkn
  rw [getElem!_pos _ _ (by simp; nlinarith)] at this
  simp only [List.getElem_take, List.getElem_drop, this]
  exact Nat.mod_lt _ (by have := prime_bound i hi; omega)
theorem exists_limbs_any {c : ℕ} {v : List U32} (hl : v.length = 6 * c) (h : InRange' c (nats v)) : ∃ x, Limbs c v x := by
  have : ∀ k, ∃ x : ZQ, k < c → ∀ i < 6, x.val % prime i = v[c * i + k]!.val := fun k => by
    by_cases hk : k < c
    · obtain ⟨x, hx⟩ := Refine.Graupel.Keys.exists_residues (fun i => v[c * i + k]!.val) fun i hi => h i hi _
        (List.mem_iff_getElem.2 ⟨k, by
          have : c * i + c ≤ 6 * c := by nlinarith
          simp only [List.length_take, List.length_drop, nats_length, hl]; omega, by
          simp only [nats, List.getElem_take, List.getElem_drop, List.getElem_map]
          rw [getElem!_pos v _ (by rw [hl]; nlinarith)]⟩)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun c => absurd c hk⟩
  choose x hx using this
  exact ⟨x, hl, fun i hi k hk => (hx k hk i hi).symm⟩
end Values

theorem read_any (x : Slice U8) (count : Usize) (h : count.val ≤ 2 ^ 20) : graupel.sharing.read x count ⦃ out => match out with
    | .Ok v => ∃ y, Limbs count.val v.val.val y ∧ limbBytes count.val y = bytes x.val
    | .Err e => e = .Malformed ∧ ∀ y, limbBytes count.val y ≠ bytes x.val ⦄ := by
  have := usize_big
  unfold graupel.sharing.read
  step with length_any count h as ⟨n, en⟩
  split
  · refine (spec_ok _).2 ⟨rfl, fun y e => ?_⟩
    have := congrArg List.length e
    rw [limbBytes_length, bytes_length] at this; scalar_tac
  have hx : x.val.length = 21 * count.val := by scalar_tac
  rw [Residues.limbs_val]
  step as ⟨a, ea⟩
  simp only [Residues.zz_new, bind_tc_ok]
  step as ⟨b, eb⟩
  step as ⟨c, ec⟩
  refine spec_bind (read_loop0_any x count c (by scalar_tac) h hx _ rfl) fun o ho => ?_
  have hol : o.val.val.length = 6 * count.val := by simpa using congrArg List.length ho
  refine spec_bind (read_loop1_any count h o hol
    fun y hy => fields_lt (by rw [← ho]; exact List.mem_map.2 ⟨y, hy, rfl⟩)) fun r hr => ?_
  step as ⟨r', er⟩
  step as ⟨t, et⟩
  step as ⟨f, ef⟩
  rw [er, Nat.shiftRight_eq_div_pow] at et
  have hnum : number (bytes x.val) < 2 ^ ((6 * count.val) * ((2 ^ 28 - 1 : ℕ).size)) := by
    rw [Residues.size_28]; have := number_lt (bytes x.val); rw [bytes_length, hx] at this
    calc _ < 256 ^ (21 * count.val) := this
      _ = _ := by rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]; ring_nf
  have back : pack (2 ^ 28) (fields 28 (6 * count.val) (number (bytes x.val))) = bytes x.val := by
    have := pack_fields (m := 2 ^ 28) (n := 6 * count.val) (x := bytes x.val) (by rw [bytes_length, hx, Residues.size_28]; omega) hnum
    rwa [Residues.size_28] at this
  split
  · obtain ⟨y, hy⟩ := exists_limbs_any hol (hr.1 (by rw [← et]; scalar_tac))
    exact (spec_ok _).2 ⟨y, hy, by rw [← limbBytes_of_limbs hy, ho, back]⟩
  · refine (spec_ok _).2 ⟨rfl, fun y e => ?_⟩
    have hf : fields 28 (6 * count.val) (number (bytes x.val)) = limbList count.val y := by
      rw [← e, limbBytes_eq]
      have := fields_pack (m := 2 ^ 28) (limbList_lt count.val y)
      rwa [Residues.size_28, limbList_length] at this
    have := hr.2 (by rw [ho, hf]; exact inRange_limbList _ _)
    scalar_tac
namespace Values
/-- The product of u - m over the points m of l that differ from a. -/
def prodOff (p : ℕ) (l : List ℕ) (u a : ℕ) : ZMod p := ((l.filter (· ≠ a)).map fun m : ℕ => (u : ZMod p) - (m : ZMod p)).prod
theorem prodOff_succ (p : ℕ) (l : List ℕ) (u a k : ℕ) (hk : k < l.length) :
    prodOff p (l.take (k + 1)) u a = prodOff p (l.take k) u a * if l[k] ≠ a then (u : ZMod p) - l[k] else 1 := by
  rw [prodOff, prodOff, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.filter_append, List.map_append,
    List.prod_append]
  congr 1
  by_cases h : l[k] = a <;> simp [h]
theorem weight_any (points : Slice U8) (x a : U8) (p : U64) (hp : p.val.Prime) (h3 : 256 < p.val) (h : p.val < 2 ^ 28) :
    graupel.sharing.weight points x a p ⦃ y => y.val < p.val ∧ (y.val : ZMod p.val) =
      prodOff p.val (nats points.val) x.val a.val * (prodOff p.val (nats points.val) a.val a.val)⁻¹ ⦄ := by
  have := usize_big
  unfold graupel.sharing.weight
  have loop : graupel.sharing.weight_loop ⟨0#usize, points.len⟩ points x a p 1#u64 1#u64 ⦃ y => y.1.val < p.val ∧
      y.2.val < p.val ∧ (y.1.val : ZMod p.val) = prodOff p.val (nats points.val) x.val a.val ∧
      (y.2.val : ZMod p.val) = prodOff p.val (nats points.val) a.val a.val ⦄ := by
    unfold graupel.sharing.weight_loop
    refine index_loop _ (fun n (y : U64 × U64) => y.1.val < p.val ∧ y.2.val < p.val ∧
      (y.1.val : ZMod p.val) = prodOff p.val ((nats points.val).take n) x.val a.val ∧
      (y.2.val : ZMod p.val) = prodOff p.val ((nats points.val).take n) a.val a.val) _ _ _ _ (by simp)
      ⟨by scalar_tac, by scalar_tac, by simp [prodOff], by simp [prodOff]⟩ ?_ ?_
    · rintro k it it' ⟨u, w⟩ hk en ⟨h1, h2, h4, h5⟩
      have hk' : k.val < (nats points.val).length := by simp; scalar_tac
      unfold graupel.sharing.weight_loop.body
      simp only [en, bind_tc_ok, Std.uncurry_apply_pair] at h1 h2 h4 h5 ⊢
      step as ⟨i, hi⟩
      have hn : (nats points.val)[k.val] = i.val := by simp [nats, hi]
      split
      · rename_i hh
        have hne' : i ≠ a := by simpa using hh
        have hne : i.val ≠ a.val := fun e => hne' (UScalar.eq_of_val_eq e)
        step as ⟨i1, hi1⟩
        step with Refine.Graupel.share_less_spec _ _ p h3 h as ⟨i2, l2, c2⟩
        have b1 : u.val * i2.val < 2 ^ 56 := by nlinarith
        step as ⟨i3, hi3⟩
        step as ⟨u1, hu1⟩
        step as ⟨i4, hi4⟩
        step with Refine.Graupel.share_less_spec _ _ p h3 h as ⟨i5, l5, c5⟩
        have b2 : w.val * i5.val < 2 ^ 56 := by nlinarith
        step as ⟨i6, hi6⟩
        step as ⟨w1, hw1⟩
        refine ⟨_, rfl, hu1 ▸ Nat.mod_lt _ (by omega), hw1 ▸ Nat.mod_lt _ (by omega), ?_, ?_⟩
        · rw [prodOff_succ _ _ _ _ _ hk', hn, if_pos hne, ← h4, hu1, hi3, ZMod.natCast_mod, Nat.cast_mul, c2, hi1, ← hi]
        · rw [prodOff_succ _ _ _ _ _ hk', hn, if_pos hne, ← h5, hw1, hi6, ZMod.natCast_mod, Nat.cast_mul, c5, hi4, ← hi]
      · rename_i hh
        have he : i.val = a.val := by simpa using hh
        step*
        exact ⟨_, rfl, h1, h2, by rw [prodOff_succ _ _ _ _ _ hk', hn, if_neg (by simp [he]), mul_one, h4],
          by rw [prodOff_succ _ _ _ _ _ hk', hn, if_neg (by simp [he]), mul_one, h5]⟩
    · rintro it it' ⟨u, w⟩ en h1
      unfold graupel.sharing.weight_loop.body
      simp only [en, bind_tc_ok]
      step*
      refine ⟨_, rfl, ?_⟩
      rwa [show points.len.val = (nats points.val).length by simp, List.take_length] at h1
  step with loop as ⟨u, w, h1, h2, h4, h5⟩
  step with Refine.Graupel.share_inverse_spec w p hp (by omega) h h2 as ⟨z, l1, c1⟩
  have b1 : u.val * z.val < 2 ^ 56 := by nlinarith
  step as ⟨i2, hi2⟩
  step as ⟨y, hy⟩
  exact ⟨hy ▸ Nat.mod_lt _ (by omega), by rw [hy, hi2, ZMod.natCast_mod, Nat.cast_mul, c1, h4, h5]⟩
theorem coprime_128 : ∀ d ≤ 128, 0 < d → Nat.Coprime d Q := by decide +kernel
theorem unit_diff {a m : ℕ} (ha : a ≤ 128) (hm : m ≤ 128) (h : a ≠ m) : IsUnit ((a : ZQ) - m) := by
  rcases lt_or_gt_of_ne h with e | e
  · rw [← neg_sub, ← Nat.cast_sub e.le]
    exact ((ZMod.isUnit_iff_coprime _ _).2 (coprime_128 _ (by omega) (by omega))).neg
  · rw [← Nat.cast_sub e.le]
    exact (ZMod.isUnit_iff_coprime _ _).2 (coprime_128 _ (by omega) (by omega))
end Values
open Values

/-- The weight at x of the point a among distinct points up to 128. -/
theorem lagrange_any (points : Slice U8) (x a : U8) (hp : points.val.Nodup) (hl : ∀ y ∈ points.val, y.val ≤ 128) (hx : x.val ≤ 128)
    (ha : a ∈ points.val) : graupel.sharing.lagrange points x a ⦃ k =>
      Scalar k (basis (fun n : ℕ => (n : ZQ)) (nats points.val).toFinset x.val a.val) ⦄ := by
  have hnd : (nats points.val).Nodup := (List.nodup_map_iff fun u v e => UScalar.eq_of_val_eq e).2 hp
  have hS : ∀ m ∈ (nats points.val).toFinset.erase a.val, m ≤ 128 ∧ m ≠ a.val := fun m hm => by
    obtain ⟨hne, hm⟩ := Finset.mem_erase.1 hm
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hm)
    exact ⟨hl y hy, hne⟩
  have hal : a.val ≤ 128 := hl a ha
  unfold graupel.sharing.lagrange graupel.sharing.lagrange_loop graupel_fhe.opening.LIMBS
  refine spec_mono (fill_loop _ (fun i (y : U64) => y.val % prime i =
      (basis (fun n : ℕ => (n : ZQ)) (nats points.val).toFinset x.val a.val).val % prime i) _ _ _ (by simp) (by simp)
    ?_ ?_) fun r hr i hi => hr.1 i (by simp) (by simpa using hi)
  · rintro i it it' y - hi en - -
    have hi' : i.val < 6 := by scalar_tac
    obtain ⟨e1, e2, e3⟩ := Refine.Graupel.primes_val i hi'
    rw [getElem!_pos _ _ (by scalar_tac)] at e1
    unfold graupel.sharing.lagrange_loop.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨p, hp'⟩
    have e : p.val = prime i := hp' ▸ e1
    have : Fact (prime i.val).Prime := ⟨Refine.Graupel.six_prime hi'⟩
    step with weight_any points x a p (e ▸ Refine.Graupel.six_prime hi') (by omega) (by omega) as ⟨w, lw, hw⟩
    step as ⟨y', hy'⟩
    refine ⟨w, ?_, by rw [hy']⟩
    rw [e] at hw lw
    let φ := ZMod.castHom (Refine.Graupel.six_dvd hi') (ZMod (prime i))
    have key : ((basis (fun n : ℕ => (n : ZQ)) (nats points.val).toFinset x.val a.val).val : ZMod (prime i)) =
        prodOff (prime i) (nats points.val) x.val a.val * (prodOff (prime i) (nats points.val) a.val a.val)⁻¹ := by
      rw [ZMod.natCast_val, ← ZMod.castHom_apply (h := Refine.Graupel.six_dvd hi'), basis, map_prod]
      have hf : (nats points.val).toFinset.erase a.val = ((nats points.val).filter (· ≠ a.val)).toFinset := by
        ext m; simp [and_comm]
      have hu : ∀ m ∈ (nats points.val).toFinset.erase a.val, φ (Ring.inverse ((a.val : ZQ) - (m : ZQ))) =
          ((a.val : ZMod (prime i)) - (m : ZMod (prime i)))⁻¹ := fun m hm => by
        obtain ⟨h1, h2⟩ := hS m hm
        refine eq_inv_of_mul_eq_one_left ?_
        have := congrArg φ (Ring.inverse_mul_cancel _ (unit_diff hal h1 (Ne.symm h2)))
        rwa [map_mul, map_sub, map_natCast, map_natCast, map_one] at this
      rw [prod_congr rfl fun m hm => by rw [map_mul, map_sub, map_natCast, map_natCast, hu m hm], prod_mul_distrib,
        prod_inv_distrib, hf, List.prod_toFinset _ (hnd.filter _), List.prod_toFinset _ (hnd.filter _), prodOff, prodOff]
    rw [← key] at hw
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 hw
  · rintro it it' y en
    simp only []
    unfold graupel.sharing.lagrange_loop.body
    simp [en]
theorem cut_spec (v : Slice U32) (a b : Usize) (n : ℕ) (x : ℕ → ZQ) (hv : Limbs n v.val x) (hab : a.val ≤ b.val) (hb : b.val ≤ n)
    (hn : n ≤ 2 ^ 20) : graupel_reshare.cut v a b ⦃ y => Limbs (b.val - a.val) y.val.val fun k => x (a.val + k) ⦄ := by
  have := usize_big
  have hl : v.val.length = 6 * n := hv.1
  unfold graupel_reshare.cut graupel_reshare.cut_loop
  rw [Residues.limbs_val]
  step as ⟨c, hc⟩
  have hc' : c.val = n := by rw [hc]; simp [hl]
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  simp only [Residues.zz_new, bind_tc_ok]
  refine spec_mono (index_loop _ (fun k (o : zeroize.Zeroizing (alloc.vec.Vec U32)) =>
    o.val.val = (List.range k).flatMap fun i => (v.val.drop (n * i + a.val)).take (b.val - a.val))
    (fun o : zeroize.Zeroizing (alloc.vec.Vec U32) => o.val.val = (List.range 6).flatMap fun i =>
      (v.val.drop (n * i + a.val)).take (b.val - a.val)) _ _ _ (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_) fun o ho => ?_
  · intro k it it' o hk en ho
    have hk' : k.val < 6 := by scalar_tac
    unfold graupel_reshare.cut_loop.body
    simp only [en, bind_tc_ok, Residues.zz_mut]
    have b1 : k.val * n + b.val ≤ 6 * n := by nlinarith
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨s, es, ls⟩
    have hol : o.val.val.length ≤ 6 * n := by
      rw [ho, List.length_flatMap]
      calc _ ≤ ((List.range k.val).map fun _ => b.val - a.val).sum := List.sum_le_sum fun i _ => by simp
        _ ≤ 6 * n := by
          simp only [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
          exact Nat.mul_le_mul (by omega) (by omega)
    step with extend_spec' core.clone.CloneU32 (fun _ => rfl) o.val s (by
      rw [es]; simp only [List.slice, List.length_take, List.length_drop]; omega) as ⟨o', eo⟩
    refine ⟨_, rfl, ?_⟩
    simp only [eo, ho, es, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1
    rw [List.slice, e2, e1, e4, e3, hc', Nat.mul_comm]
    congr 1; omega
  · intro it it' o en ho
    unfold graupel_reshare.cut_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho⟩
  · rw [ho]
    have len : ∀ i < 6, ((v.val.drop (n * i + a.val)).take (b.val - a.val)).length = b.val - a.val := fun i hi => by
      simp only [List.length_take, List.length_drop, hl]; have : n * i + b.val ≤ 6 * n := by nlinarith
      omega
    refine ⟨?_, fun i hi k hk => ?_⟩
    · rw [List.length_flatMap]
      rw [List.map_congr_left (fun i hi => len i (List.mem_range.1 hi))]; simp; ring
    · have hba : b.val - a.val ≤ n := by omega
      have hk' : (b.val - a.val) * i + k < (b.val - a.val) * 6 := by
        have := Nat.mul_le_mul_left (b.val - a.val) (show i + 1 ≤ 6 by omega); rw [Nat.mul_succ] at this; omega
      rw [flatMap_range_take _ _ _ _ (by omega) hl, getElem!_pos _ _ (by simpa using hk'), List.getElem_map, List.getElem_range]
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
      have := hv.2 i hi (a.val + k) (by omega)
      rw [show n * i + a.val + k = n * i + (a.val + k) by ring, this]
namespace Values
theorem primes_fit : ∀ i < 6, Refine.Graupel.Fit (prime i) ∧ 2 < prime i ∧ prime i % 2 = 1 := by
  unfold Refine.Graupel.Fit; decide +kernel
theorem reduce_spec (x p : U64) (hp : Refine.Graupel.Fit p.val) (h3 : 2 < p.val) (hodd : p.val % 2 = 1) (hp28 : p.val < 2 ^ 28) :
    graupel_reshare.arith.reduce x p ⦃ r => r.val = x.val % p.val ⦄ := by
  have hs : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
  have hs2 : UScalar.size .U128 = 2 ^ 128 := by simp [U128.size, U128.numBits]
  have hx : x.val < 2 ^ 64 := by scalar_tac
  unfold graupel_reshare.arith.reduce
  step as ⟨a, ea⟩
  step as ⟨M, eM⟩
  have eM' : M.val = (2 ^ 64 - 1) / p.val := by rw [eM]; rfl
  step as ⟨b, eb⟩
  step as ⟨c, ec⟩
  have hMp : (2 ^ 64 - 1) / p.val * p.val ≥ 2 ^ 64 - p.val := by
    have := Nat.lt_div_mul_add (a := 2 ^ 64 - 1) (show 0 < p.val by omega); omega
  have hMp' : (2 ^ 64 - 1) / p.val * p.val ≤ 2 ^ 64 - 1 := Nat.div_mul_le_self _ _
  have hM : M.val < 2 ^ 64 := by scalar_tac
  have ec' : c.val = x.val * M.val := by
    rw [ec, core.num.U128.wrapping_mul_val_eq, hs2, show a.val = x.val by scalar_tac, show b.val = M.val by scalar_tac]
    first | exact Nat.mod_eq_of_lt (by nlinarith) | skip
  step as ⟨d, ed⟩
  have ed' : d.val = x.val * M.val / 2 ^ 64 := by rw [ed, Nat.shiftRight_eq_div_pow, ec']
  step as ⟨q, eq⟩
  have hq : q.val = x.val * M.val / 2 ^ 64 := by rw [← ed']; scalar_tac
  -- The quotient is floor(x / p) or one less.
  have lo : q.val * p.val ≤ x.val := by
    have : q.val * 2 ^ 64 ≤ x.val * M.val := by rw [hq]; exact Nat.div_mul_le_self _ _
    have : q.val * p.val * 2 ^ 64 ≤ x.val * (2 ^ 64 - 1) := by
      calc q.val * p.val * 2 ^ 64 = q.val * 2 ^ 64 * p.val := by ring
        _ ≤ x.val * M.val * p.val := Nat.mul_le_mul_right _ this
        _ = x.val * (M.val * p.val) := by ring
        _ ≤ x.val * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by rw [eM']; exact hMp')
    exact Nat.le_of_mul_le_mul_right (this.trans (Nat.mul_le_mul_left _ (by omega))) (by positivity : 0 < 2 ^ 64)
  have hi : x.val < (q.val + 2) * p.val := by
    have h1 : x.val * M.val < (q.val + 1) * 2 ^ 64 := by
      rw [hq, Nat.mul_comm _ (2 ^ 64)]; exact Nat.lt_mul_div_succ _ (by positivity)
    have h2 : x.val * (2 ^ 64 - p.val) ≤ x.val * M.val * p.val := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by rw [eM']; exact hMp)
    have h3 : x.val * 2 ^ 64 < (q.val + 2) * p.val * 2 ^ 64 := by
      calc x.val * 2 ^ 64 = x.val * (2 ^ 64 - p.val) + x.val * p.val := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        _ ≤ x.val * M.val * p.val + x.val * p.val := Nat.add_le_add_right h2 _
        _ < (q.val + 1) * 2 ^ 64 * p.val + 2 ^ 64 * p.val :=
            Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ h1.le) (Nat.mul_lt_mul_of_pos_right hx (by omega))
        _ = (q.val + 2) * p.val * 2 ^ 64 := by ring
    exact Nat.lt_of_mul_lt_mul_right h3
  obtain ⟨D, hD⟩ : ∃ D, D = q.val * p.val := ⟨_, rfl⟩
  rw [← hD] at lo
  have hi' : x.val < D + 2 * p.val := by rw [hD]; nlinarith
  have hpD : p.val * q.val = D := by rw [hD, Nat.mul_comm]
  step as ⟨e, ee⟩
  have ee' : e.val = D := by rw [ee, core.num.U64.wrapping_mul_val_eq, hs, ← hD]; exact Nat.mod_eq_of_lt (by omega)
  step as ⟨f, ef⟩
  have ef' : f.val = x.val - D := by rw [ef, core.num.U64.wrapping_sub_val_eq, hs, ee']; omega
  step as ⟨g, eg⟩
  have eg' : g.val = (f.val + 2 ^ 64 - p.val) % 2 ^ 64 := by rw [eg, core.num.U64.wrapping_sub_val_eq, hs]; omega
  step with Refine.Graupel.if_negative_spec g p ⟨hp.2.1, hp.2.2⟩ (by rw [eg', ef']; omega) as ⟨k, ek⟩
  rw [core.num.U64.wrapping_add_val_eq, hs, ek, eg', ef']
  have hmod : x.val % p.val = if x.val - D < p.val then x.val - D else x.val - D - p.val := by
    have e1 : (x.val - D) % p.val = x.val % p.val := by rw [← hpD]; exact Nat.sub_mul_mod (by rw [hpD]; exact lo)
    split_ifs with c
    · rw [← e1, Nat.mod_eq_of_lt c]
    · have e2 : (x.val - D - p.val * 1) % p.val = (x.val - D) % p.val := Nat.sub_mul_mod (by omega)
      rw [Nat.mul_one] at e2
      rw [← e1, ← e2, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  split_ifs with c1 c2 c2 <;> omega
end Values

theorem residue_spec (x : I128) (p : U64) (i : ℕ) (hi : i < 6) (hp : p.val = prime i) (hx : |x.val| < 2 ^ 90) :
    graupel_reshare.arith.residue x p ⦃ r => r.val = ((x.val : ZQ)).val % prime i ⦄ := by
  obtain ⟨hf, h3, hodd⟩ := primes_fit i hi
  have hp28 := (Refine.Graupel.Residues.prime_bound i hi).2
  rw [← hp] at hf h3 hodd hp28
  have hs : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
  have hs2 : UScalar.size .U128 = 2 ^ 128 := by simp [U128.size, U128.numBits]
  have hxl := (abs_lt.1 hx).1; have hxh := (abs_lt.1 hx).2
  have hdvd : p.val ∣ Q := hp ▸ Refine.Graupel.six_dvd hi
  have hpx : ∀ n : ℕ, n % prime i = n % p.val := fun n => by rw [hp]
  unfold graupel_reshare.arith.residue
  have hp0 : 0 < p.val := by omega
  step*
  -- moved is x + 2 ^ 90
  have hm : moved1.val = (x.val + 2 ^ 90).toNat := by
    rw [moved1_post, core.num.U128.wrapping_add_val_eq, hs2, i_post, IScalar.hcast_val_eq, i1_post]
    have e : (1 <<< 90 % U128.size : ℕ) = 2 ^ 90 := by simp [U128.size, U128.numBits, Nat.shiftLeft_eq]
    rw [e]; simp only [UScalarTy.numBits]
    omega
  have hm' : moved1.val < 2 ^ 91 := by rw [hm]; omega
  have hhigh : high.val = moved1.val / 2 ^ 60 := by
    rw [high_post]; simp only [UScalar.cast_val_eq, i2_post, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
  have hlow : low.val = moved1.val % 2 ^ 60 := by
    have e4 : i4.val = 2 ^ 60 := by rw [i4_post]; simp [U64.size, U64.numBits, Nat.shiftLeft_eq]
    have e5 : i5.val = 2 ^ 60 - 1 := by rw [i5_post, e4]
    have e3 : i3.val = moved1.val % 2 ^ 64 := by rw [i3_post]; simp [UScalar.cast_val_eq]
    rw [low_post, UScalar.val_and, e5, e3, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by norm_num)]
  have h7 : i7.val = 2 ^ 60 % p.val := by
    rw [i7_post, i6_post]; simp [U64.size, U64.numBits, Nat.shiftLeft_eq]
  have h8 : i8.val = high.val * (2 ^ 60 % p.val) := by
    rw [i8_post, core.num.U64.wrapping_mul_val_eq, hs, h7]
    refine Nat.mod_eq_of_lt ?_
    have : high.val < 2 ^ 31 := by rw [hhigh]; omega
    have : 2 ^ 60 % p.val < 2 ^ 28 := (Nat.mod_lt _ hp0).trans hp28
    calc _ < 2 ^ 31 * 2 ^ 28 := Nat.mul_lt_mul'' ‹_› ‹_›
      _ ≤ 2 ^ 64 := by norm_num
  step with reduce_spec low p hf h3 hodd hp28 as ⟨i9, h9⟩
  step as ⟨s, es⟩
  have hs' : s.val = high.val * (2 ^ 60 % p.val) + low.val % p.val := by
    rw [es, core.num.U64.wrapping_add_val_eq, hs, h8, h9]
    refine Nat.mod_eq_of_lt ?_
    have : high.val < 2 ^ 31 := by rw [hhigh]; omega
    have : 2 ^ 60 % p.val < 2 ^ 28 := (Nat.mod_lt _ hp0).trans hp28
    have : low.val % p.val < 2 ^ 28 := (Nat.mod_lt _ hp0).trans hp28
    have : high.val * (2 ^ 60 % p.val) < 2 ^ 31 * 2 ^ 28 := Nat.mul_lt_mul'' ‹_› ‹_›
    omega
  step with reduce_spec s p hf h3 hodd hp28 as ⟨i10, h10⟩
  step*
  have e11 : i11.val = 2 ^ 90 := by rw [i11_post]; simp [U128.size, U128.numBits, Nat.shiftLeft_eq]
  have e14 : i14.val = 2 ^ 90 % p.val := by
    rw [i14_post, UScalar.cast_val_eq, i13_post, e11, i12_post, UScalar.cast_val_eq]
    simp only [UScalarTy.numBits]
    rw [Nat.mod_eq_of_lt (show p.val < 2 ^ 128 by omega), Nat.mod_eq_of_lt ((Nat.mod_lt _ hp0).trans (by omega))]
  have h15 : i15.val < p.val := by rw [i15_post]; exact Nat.mod_lt _ hp0
  have ecast : (UScalar.cast .U32 i15).val = i15.val := by
    rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; exact Nat.mod_eq_of_lt (by omega)
  rw [ecast]
  have key : ((i15.val : ℕ) : ZMod p.val) = ((x.val : ℤ) : ZMod p.val) := by
    have hmoveZ : ((moved1.val : ℕ) : ℤ) = x.val + 2 ^ 90 := by rw [hm]; exact Int.toNat_of_nonneg (by omega)
    have hmove : ((moved1.val : ℕ) : ZMod p.val) = ((x.val : ℤ) : ZMod p.val) + 2 ^ 90 := by
      have := congrArg (fun z : ℤ => (z : ZMod p.val)) hmoveZ
      push_cast at this; rw [this]; norm_num
    have hsplit : moved1.val = high.val * 2 ^ 60 + low.val := by rw [hhigh, hlow]; omega
    rw [i15_post, ZMod.natCast_mod, Nat.cast_sub (by have := Nat.mod_lt (2 ^ 90) hp0; rw [e14]; omega), Nat.cast_add,
      ZMod.natCast_self, add_zero, h10, ZMod.natCast_mod, hs', e14, ZMod.natCast_mod]
    push_cast
    rw [ZMod.natCast_mod, ZMod.natCast_mod]
    have := hmove; rw [hsplit] at this; push_cast at this
    linear_combination this
  have hx' : (((x.val : ZQ).val : ℕ) : ZMod p.val) = ((x.val : ℤ) : ZMod p.val) := by
    rw [ZMod.natCast_val, ← ZMod.castHom_apply (h := hdvd), map_intCast]
  rw [← hx', ZMod.natCast_eq_natCast_iff'] at key
  rw [hpx, ← key, Nat.mod_eq_of_lt h15]
end Refine.GraupelReshare
