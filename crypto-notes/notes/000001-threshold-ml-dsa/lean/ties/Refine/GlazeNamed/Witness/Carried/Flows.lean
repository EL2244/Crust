import Refine.GlazeNamed.Witness.Carried.Tools
/-! # Streams that give the values of the typed oracles -/
noncomputable section
namespace Refine.Glaze.Play.Reader
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape

theorem ex_str {n : ℕ} (v : Fin n → Fin 256) : ∃ f, str v = read f 0 n := ⟨_, ((at_opening (str v)).eq List.length_ofFn).symm⟩
theorem read_laid {w : ℕ} (hw : 0 < w) (x : ℕ → ℕ) (k : ℕ) (h : x k < 256 ^ w) : number (read (laid w x) (w * k) w) = x k := by
  rw [(at_laid hw x k).eq (le_length ..), number_small h]
theorem padList_lt (ten : Bool) (v : Pad 11) : ∀ x ∈ padList ten v, x < 2 ^ width ten := fun x hx => by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
  have : (v j).val < 2 ^ 11 := ZMod.val_lt _
  cases ten <;> simp only [width, if_true, Bool.false_eq_true, if_false] <;> omega
theorem ex_cells (ten : Bool) (v : Pad 11) :
    ∃ f, padList ten v = (List.range 1536).map fun x => number (read f (2 * x) 2) % 2 ^ width ten := by
  have all := padList_lt ten v
  have len : (padList ten v).length = 1536 := List.length_ofFn
  have top : 2 ^ width ten ≤ 2 ^ 11 := by cases ten <;> decide
  generalize padList ten v = l at all len
  refine ⟨laid 2 fun k => l.getD k 0, List.ext_getElem (by rw [len, List.length_map, List.length_range]) fun k h1 h2 => ?_⟩
  have lt := all _ (List.getElem_mem h1)
  rw [List.getElem_map, List.getElem_range, read_laid (by norm_num) _ _ (by rw [List.getD_eq_getElem _ _ h1]; omega),
    List.getD_eq_getElem _ _ h1, Nat.mod_eq_of_lt lt]
theorem ex_mask (v : Response) : ∃ f, ∀ x, v x = ((number (read f (10 * x.val) 10) : ℕ) : Fq) := by
  refine ⟨laid 10 fun k => if h : k < 5 * 256 then (v ⟨k, h⟩).val else 0, fun x => ?_⟩
  have lt := ZMod.val_lt (v x)
  rw [read_laid (by norm_num) _ _ (by rw [dif_pos x.isLt]; exact lt.trans (by norm_num [q])), dif_pos x.isLt, ZMod.natCast_zmod_val]
theorem ex_shifts (a b : ZMod 32) : ∃ f, (a.val, b.val) = (number (read f 0 8) % 32, number (read f 8 8) % 32) := by
  have ha := ZMod.val_lt a; have hb := ZMod.val_lt b
  refine ⟨laid 8 fun k => if k = 0 then a.val else b.val, ?_⟩
  have e0 := read_laid (w := 8) (by norm_num) (fun k => if k = 0 then a.val else b.val) 0 (by simp; omega)
  have e1 := read_laid (w := 8) (by norm_num) (fun k => if k = 0 then a.val else b.val) 1 (by simp; omega)
  rw [show 8 * 0 = 0 from rfl] at e0; rw [show 8 * 1 = 8 from rfl] at e1
  rw [e0, e1]; simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
theorem ex_elements {n : ℕ} (v : Fin n → F) : ∃ f j, drawF f n 0 = some (List.ofFn v, j) := by
  obtain ⟨j, e⟩ := (at_opening _).drawF (List.ofFn v)
  exact ⟨_, j, by simpa using e⟩
theorem ofFn_get! {α : Type} [Inhabited α] {n : ℕ} (v : Fin n → α) (j : Fin n) : (List.ofFn v)[j.val]! = v j := by
  rw [getElem!_pos _ _ (by simp), List.getElem_ofFn]
theorem ex_link (v : Glaze.Game.Four) : ∃ f, (drawF f 4 0).map (fun x => Glaze.four x.1) = some (four v) := by
  obtain ⟨f, j, e⟩ := ex_elements (four v)
  exact ⟨f, by rw [e]; exact congrArg some (funext (ofFn_get! _))⟩
theorem ex_pad (v : Ext) : ∃ f, (drawF f 3 0).map (fun x => three x.1) = some (ext v) := by
  obtain ⟨f, j, e⟩ := ex_elements fun j => field (v j)
  exact ⟨f, by rw [e]; exact congrArg (fun x => some (Moulin.coords.symm x)) (funext (ofFn_get! fun j => field (v j)))⟩
theorem ex_weights (v : ℕ → Fin 4 → Ext) : ∃ f, ∀ n, ∀ count > n, ∃ rho ∈ (drawF f (12 * count) 0).map fun x =>
    (List.range (4 * count)).map fun i => three (x.1.drop (3 * i)), ∀ j, ext (v n j) = rho[4 * n + j.val]! := by
  let y (k : ℕ) : F := field (v (k / 12) (Fin.ofNat 4 (k / 3)) (Fin.ofNat 3 k))
  refine ⟨laid 8 fun k => (y k).val, fun n count hc => ?_⟩
  obtain ⟨p, e⟩ := At.drawF (f := laid 8 fun k => (y k).val) ((List.range (12 * count)).map y) (by
    rw [List.flatMap_map]; exact at_laid_all (by norm_num) _ _)
  rw [List.length_map, List.length_range] at e
  refine ⟨_, by rw [e]; rfl, fun j => ?_⟩
  have hj := j.isLt
  rw [getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  refine congrArg Moulin.coords.symm (funext fun t => ?_)
  have ht := t.isLt
  rw [getElem!_pos _ _ (by simp; omega), List.getElem_drop, List.getElem_map, List.getElem_range]
  have a : (3 * (4 * n + j.val) + t.val) / 12 = n := by omega
  have b : Fin.ofNat 4 ((3 * (4 * n + j.val) + t.val) / 3) = j := Fin.ext (by simp only [Fin.val_ofNat]; omega)
  have c : Fin.ofNat 3 (3 * (4 * n + j.val) + t.val) = t := Fin.ext (by simp only [Fin.val_ofNat]; omega)
  simp only [y, a, b, c]
theorem ex_tape {L : ℕ} (v : Fin L → Fin 256) : ∃ f, v = string L f 0 :=
  ⟨opening (str v), funext fun m => by simp only [string, opening, str, Nat.zero_add, ofFn_get!]⟩

/-! ## Kept words -/
theorem at_word {f : Flow} {x : Word 192} (k : x.Kept) (j : ℕ) (a : At f j (le 24 x.val)) :
    word f j = some (x, j + (le 24 x.val).length) := by
  have n : number (le 24 x.val) = x.val := number_small (x.isLt.trans_eq (by norm_num))
  rw [word, a.first (v := x) (le_length ..) (by rw [n, if_neg (not_lt.2 k), Fin.ofNat_val_eq_self]), le_length]
theorem at_words {f : Flow} {n i : ℕ} (v : Fin n → Word 192) (k : ∀ t, (v t).Kept) (a : At f i ((List.ofFn v).flatMap fun x => le 24 x.val)) :
    draws (word f) n i = some (List.ofFn v, i + ((List.ofFn v).flatMap fun x => le 24 x.val).length) := by
  have := At.draws (S := word f) (fun x : Word 192 => le 24 x.val) id (List.ofFn v)
    (fun x hx j => by obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hx; exact at_word (k t) j) a
  rwa [List.length_ofFn, List.map_id] at this
def fixingBytes (x : Streams.Fixing) : Bytes := ((List.ofFn x.1).flatMap fun x => le 24 x.val) ++ (le 8 x.2.1.val ++ le 8 x.2.2.val)
theorem at_fixing {f : Flow} {x : Streams.Fixing} (k : ∀ t, (x.1 t).Kept) (j : ℕ) (a : At f j (fixingBytes x)) :
    fixing f j = some (x, j + (fixingBytes x).length) := by
  have b := a.split.2.split
  have n (z : ZMod 32) : ((number (le 8 z.val) : ℕ) : ZMod 32) = z := by
    rw [number_small ((ZMod.val_lt z).trans (by norm_num)), ZMod.natCast_zmod_val]
  rw [fixing, at_words x.1 k a.split.1, Option.map_some]
  rw [le_length] at b
  dsimp only
  rw [b.1.eq (le_length ..), b.2.eq (le_length ..), n, n, show (fun t : Fin 257 => (List.ofFn x.1)[t.val]!) = x.1 from funext (ofFn_get! _)]
  rw [fixingBytes, List.length_append, List.length_append, le_length, le_length, Nat.add_assoc]
theorem at_strings {f : Flow} {n w i : ℕ} (v : Fin n → Fin w → Fin 256) (a : At f i ((List.ofFn v).flatMap str)) : strings n w f i = v := by
  induction n generalizing i with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [List.ofFn_succ, List.flatMap_cons] at a
    have h := ih _ a.split.2
    have h0 : read f i w = str (v 0) := a.split.1.eq List.length_ofFn
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · exact List.ofFn_inj.1 h0
    · rw [← congrFun h k]
      simp only [strings, str, List.length_ofFn, Fin.val_succ, Nat.mul_succ]
      congr 1; omega
theorem ex_pool (B n : ℕ) (v : (Fin n → Streams.Fixing) × (Fin B → B32) × (Fin n → B24) × (Fin 2 → B32)) (k : ∀ a t, ((v.1 a).1 t).Kept) :
    ∃ f j, pooled B n f 0 = some (v, j) := by
  have len {m w} (x : Fin m → Fin w → Fin 256) : ((List.ofFn x).flatMap str).length = w * m := by
    simp [List.length_flatMap, str, Function.comp_def, Nat.mul_comm]
  have a := at_opening ((List.ofFn v.1).flatMap fixingBytes ++ ((List.ofFn v.2.1).flatMap str ++
    ((List.ofFn v.2.2.1).flatMap str ++ (List.ofFn v.2.2.2).flatMap str)))
  generalize opening _ = f at a
  have d := At.draws (S := fixing f) fixingBytes id (List.ofFn v.1)
    (fun x hx j => by obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hx; exact at_fixing (k t) j) a.split.1
  rw [List.length_ofFn, List.map_id] at d
  have b := a.split.2.split
  have c := b.2.split
  rw [len] at c
  rw [len] at c
  refine ⟨f, ?_⟩
  rw [pooled, d, Option.map_some]
  dsimp only
  rw [at_strings _ b.1, at_strings _ c.1, at_strings _ c.2, show (fun k : Fin n => (List.ofFn v.1).getD k 0) = v.1 from
    funext fun k => by rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]]
  exact ⟨_, rfl⟩

end Refine.Glaze.Play.Reader
