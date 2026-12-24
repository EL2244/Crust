import Refine.GlazeNamed.Argument.Proof.ExactApart
import Refine.GlazeNamed.Argument.Proof.GameLaws
import Refine.GlazeProof.Witness.Verifier
/-! # Each table reads some hash -/
noncomputable section
namespace Refine.Glaze.Argument
open Classical Rust Finset
open Common (Bytes Seed Dig fixed each Prog)
open Fips204.Keccak (encodeString leftEncode)
open _root_.Glaze.Game hiding Proof entry digit slack
variable {Γ : Glaze.Game.Setting}

/-- Numbers of w bytes, one after the other. -/
def strung (w : ℕ) (x : ℕ → ℕ) : Flow := fun n => (le w (x (n / w))).getD (n % w) 0
theorem read_strung {w : ℕ} (hw : 0 < w) (x : ℕ → ℕ) (k : ℕ) (h : x k < 256 ^ w) : number (Mldsa.read (strung w x) (w * k) w) = x k := by
  have : Mldsa.read (strung w x) (w * k) w = le w (x k) := List.ext_getElem (by simp [Mldsa.read]) fun j _ h2 => by
    have hj : j < w := by simpa using h2
    simp only [Mldsa.read, List.getElem_ofFn, strung]
    rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hj, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, List.getD_eq_getElem _ _ h2]
  rw [this, number_le, Nat.mod_eq_of_lt h]
theorem sample_strung (x : ℕ → F) (k : ℕ) : sample (strung 6 fun n => (x n).val) (6 * k) = some (x k, 6 * (k + 1)) := by
  rw [sample_of _ _ _ (read_strung (by norm_num) _ k ((ZMod.val_lt _).trans (by decide))) (ZMod.val_lt _), ZMod.natCast_zmod_val]; rfl
theorem matrix_strung (r n : ℕ) (hn : 0 < n) (x : ℕ → ℕ → F) :
    matrix (strung 6 fun k => (x (k / n) (k % n)).val) r n = some ((List.range r).map fun j => (List.range n).map (x j)) := by
  have : many r (many n (sample (strung 6 fun k => (x (k / n) (k % n)).val))) 0 =
      some ((List.range r).map fun j => (List.range n).map (x j), 0 + 6 * n * r) := many_of _ (6 * n) _ r 0 fun j _ => by
    rw [show 0 + 6 * n * (j + 1) = 0 + 6 * n * j + 6 * n by ring]
    refine many_of _ 6 _ n _ fun i hi => ?_
    have := sample_strung (fun k => x (k / n) (k % n)) (n * j + i)
    rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hi, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hi] at this
    rw [show 0 + 6 * n * j + 6 * i = 6 * (n * j + i) by ring, this]
    congr 2; ring
  rw [matrix, this]; rfl
theorem given_test {α : Type} {p : PMF α} {t : α → Prop} {v} (h : v ∈ (Common.given p t).support) (ex : ∃ x ∈ {x | t x}, x ∈ p.support) : t v := by
  rw [Common.given, dif_pos ex] at h
  exact ((PMF.mem_support_filter_iff _).1 h).1
theorem range_ofFn' {α : Type} (n : ℕ) (f : ℕ → α) : (List.range n).map f = List.ofFn fun i : Fin n => f i :=
  List.ext_getElem (by simp) fun i _ _ => by simp

theorem streamed (z : Ora₃ Γ) (v : z.Ans) (h : v ∈ z.law.support) : ∃ f f', Streamed f f' z v := by
  have bytes (v : Common.Seed) : ∃ f _ : Flow, List.ofFn v = Mldsa.read f 0 48 :=
    ⟨fun n => (List.ofFn v).getD n 0, 0, List.ext_getElem (by simp [Mldsa.read]) fun j k _ => by
      simp only [Mldsa.read, List.getElem_ofFn, Nat.zero_add]; rw [List.getD_eq_getElem _ _ k, List.getElem_ofFn]⟩
  cases z with
  | leaf | node | block | entries => exact bytes v
  | tree => exact ⟨0, 0, trivial⟩
  | degree =>
    refine ⟨_, 0, (matrix_strung 20 88 (by norm_num) fun j i => ((List.ofFn fun j => flat (v j)).getD j []).getD i 0).trans (congrArg some ?_)⟩
    simp only [range_ofFn']
    exact rows_of_list _ List.length_ofFn (fun r hr => by obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hr; exact flat_length _) 0
  | mix =>
    let x (j a : ℕ) : F := if a < 68 then v (Fin.ofNat _ j) (.inl (Fin.ofNat _ a)) else if a < 103 then v (Fin.ofNat _ j) (.inl (Fin.ofNat _ (a + 9)))
      else v (Fin.ofNat _ j) (.inr (lawList.getD (a - 103) .norm))
    refine ⟨_, 0, _, matrix_strung 5 762 (by norm_num) x, fun j i hi => ?_⟩
    have row (a) (ha : a < 762) : (((List.range 5).map fun j => (List.range 762).map (x j)).getD j []).getD a 0 = x j a := by
      rw [List.getD_eq_getElem ((List.range 5).map _) _ (by simp), List.getElem_map, List.getD_eq_getElem _ _ (by simpa using ha)]
      simp
    have ej : Fin.ofNat 5 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.2)
    rcases i with r | l
    · have := r.2
      simp only [mixOf]
      rcases hi with c | c
      · rw [if_pos c, row _ (by omega)]
        simp only [x, if_pos c, ej]
        exact congrArg (fun r => v j (.inl r)) (Fin.ext (Nat.mod_eq_of_lt this)).symm
      · rw [if_neg (by omega), if_pos c, row _ (by omega)]
        simp only [x, ej]
        rw [if_neg (by omega), if_pos (by omega)]
        exact congrArg (fun r => v j (.inl r)) (Fin.ext (show r.val = (r.val - 9 + 9) % 146 by omega))
    · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem (mem_lawList l)
      have len : lawList.length = 659 := by simpa using congrArg List.length lawList_place
      have p : lawPlace lawList[n] = n := by
        have := List.getElem_of_eq lawList_place (i := n) (by simpa using hn)
        simpa using this
      simp only [mixOf]
      rw [p, row _ (by omega)]
      simp only [x, ej]
      rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hn]
  | points =>
    obtain ⟨inj, far⟩ := given_test h ⟨fun i => ((2 ^ 20 + i.val : ℕ) : Score), ⟨fun i j e => by
      have := congrArg ZMod.val e
      rw [ZMod.val_natCast_of_lt (by have := i.2; show _ < Moulin.P; rw [P_eq]; omega),
        ZMod.val_natCast_of_lt (by have := j.2; show _ < Moulin.P; rw [P_eq]; omega)] at this
      exact Fin.ext (by omega), fun i => by
      rw [ZMod.val_natCast_of_lt (by have := i.2; show _ < Moulin.P; rw [P_eq]; omega)]; omega⟩, by simp [Common.unif]⟩
    have ei (i) (hi : i < 6) : (Fin.ofNat 6 i).val = i := Nat.mod_eq_of_lt hi
    refine ⟨_, 0, (distinct_of _ _ 6 (fun i => v (Fin.ofNat _ i)) 6 (fun i _ => sample_strung _ i) (fun i _ => far _) fun i hi j hj e => ?_).trans ?_⟩
    · rw [← ei i hi, inj e, ei j hj]
    · rw [range_ofFn']
      exact congrArg (some ∘ List.ofFn) (funext fun i => congrArg v (Fin.ext (ei i i.2)))
  | finish =>
    obtain ⟨U, -, hU⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 8192))) (n := 27) (by simp)
    have card : v.2.card = 27 := given_test (t := fun x : Fin 4096 × Finset (Fin 8192) => x.2.card = 27) h
      ⟨(0, U), hU, PMF.mem_support_uniformOfFintype _⟩
    let l := v.2.toList.map Fin.val
    have len : l.length = 27 := by simp [l, card]
    have nd : l.Nodup := v.2.nodup_toList.map Fin.val_injective
    have lt (i) (hi : i < 27) : l.getD i 0 < 2 ^ 13 := by
      obtain ⟨p, -, e⟩ := List.mem_map.1 (List.getElem_mem (len ▸ hi : i < l.length))
      rw [List.getD_eq_getElem _ _ (len ▸ hi), ← e]; exact p.2
    refine ⟨strung 8 fun _ => v.1.val, strung 4 (l.getD · 0), ?_, l, (distinct_of _ _ 4 (l.getD · 0) 27 (fun i hi => ?_) (fun _ _ => trivial)
      fun i hi j hj e => ?_).trans ?_, Finset.ext fun p => ?_⟩
    · rw [read_strung (by norm_num) _ 0 (v.1.2.trans (by norm_num))]
      exact (Nat.mod_eq_of_lt v.1.2).symm
    · rw [position, read_strung (by norm_num) _ i ((lt i hi).trans (by norm_num)), Nat.mod_eq_of_lt (lt i hi)]; rfl
    · rw [List.getD_eq_getElem _ _ (len ▸ hi), List.getD_eq_getElem _ _ (len ▸ hj)] at e
      exact nd.getElem_inj_iff.1 e
    · rw [range_ofFn', ofFn_getD l len]
    · simp [l, Fin.val_inj]

theorem readable : Readable := by
  intro Γ K r g hg hp hc hi
  choose f f' e using fun z => streamed z (g z) (hg z)
  let At (y : String × Bytes) (z : Ora₃ Γ) := Formed r z ∧ y ∈ streamsOf K z
  let H (y : String × Bytes) : Flow := if h : ∃ z, At y z then (if (streamsOf K h.choose).idxOf y = 0 then f h.choose else f' h.choose) else 0
  have at' (z) (hz : Formed r z) (y) (hy : y ∈ streamsOf K z) : H y = if (streamsOf K z).idxOf y = 0 then f z else f' z := by
    have ex : ∃ z, At y z := ⟨z, hz, hy⟩
    simp only [H, dif_pos ex]
    rw [streams_apart hp hc hi ex.choose_spec.1 hz ex.choose_spec.2 hy]
  refine ⟨fun l x => H (l, x), fun z hz => ?_⟩
  have nth (n) (h : n < (streamsOf K z).length) : H ((streamsOf K z).getD n default) = if n = 0 then f z else f' z := by
    rw [List.getD_eq_getElem _ _ h, at' z hz _ (List.getElem_mem _), (streams_nodup z).idxOf_getElem]
  have := e z
  show Streamed (H ((streamsOf K z).getD 0 default)) (H ((streamsOf K z).getD 1 default)) z (g z)
  cases z
  case tree => trivial
  case finish => rw [nth 0 (by simp [streamsOf]), nth 1 (by simp [streamsOf])]; exact this
  all_goals rw [nth 0 (by simp [streamsOf])]; exact this

end Refine.Glaze.Argument
