import Refine.GlazeNamed.Statement.Carried
import Refine.Glaze.Proof.Pack
/-! # Choice on byte forms, and streams that hold given bytes -/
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
open Fips204.Keccak (encodeString)
variable {α β γ : Type}

/-- A function that takes given values on the forms of some points. -/
theorem exists_fun [Inhabited γ] (P : α → Prop) (enc : α → β) (val : α → γ)
    (same : ∀ a b, P a → P b → enc a = enc b → val a = val b) : ∃ t : β → γ, ∀ a, P a → t (enc a) = val a := by
  refine ⟨fun y => if h : ∃ a, P a ∧ enc a = y then val h.choose else default, fun a ha => ?_⟩
  have h : ∃ b, P b ∧ enc b = enc a := ⟨a, ha, rfl⟩
  simp only [dif_pos h]
  exact same _ _ h.choose_spec.1 ha h.choose_spec.2
/-- A table of streams that meet a wish at each point, on forms that are one to one. -/
theorem exists_table (P : α → Prop) (enc : α → Bytes) (W : α → Flow → Prop) (inj : ∀ a b, P a → P b → enc a = enc b → a = b)
    (ex : ∀ a, P a → ∃ f, W a f) : ∃ t : Bytes → Flow, ∀ a, P a → W a (t (enc a)) := by
  obtain ⟨t, e⟩ := exists_fun P enc (fun a => if h : P a then (ex a h).choose else default) fun a b ha hb e => by rw [inj a b ha hb e]
  exact ⟨t, fun a ha => by rw [e a ha, dif_pos ha]; exact (ex a ha).choose_spec⟩

theorem enc_inj (a b x y : Bytes) (ha : a.length < 2 ^ 61) (hb : b.length < 2 ^ 61)
    (h : encodeString a ++ x = encodeString b ++ y) : a = b ∧ x = y := by
  have dl : ∀ n : ℕ, n < 2 ^ 64 → (if n = 0 then [0] else (Nat.digits 256 n).reverse).length < 256 := by
    intro n hn; split
    · simp
    · have := (Nat.digits_length_le_iff (b := 256) (k := 8) (by norm_num) n).2 (by omega); simp; omega
  have val : ∀ n : ℕ, Nat.ofDigits 256 (((if n = 0 then [0] else (Nat.digits 256 n).reverse).map (Fin.ofNat 256)).map Fin.val).reverse = n := by
    intro n; split
    · simp [*]
    · rw [List.map_map, List.map_congr_left (g := id), List.map_id, List.reverse_reverse, Nat.ofDigits_digits]
      intro x hx; simpa using Nat.mod_eq_of_lt (Nat.digits_lt_base (by norm_num) (List.mem_reverse.1 hx))
  simp only [encodeString, Fips204.Keccak.leftEncode, List.map_cons, List.cons_append, List.cons.injEq, List.append_assoc] at h
  have h1 := congrArg Fin.val h.1
  simp only [Fin.val_ofNat] at h1
  rw [Nat.mod_eq_of_lt (dl _ (by omega)), Nat.mod_eq_of_lt (dl _ (by omega))] at h1
  obtain ⟨h2, h3⟩ := List.append_inj h.2 (by simpa using h1)
  have := val (8 * a.length); rw [h2, val] at this
  exact List.append_inj h3 (by omega)
theorem strings_inj : ∀ {l l' : List Bytes}, (∀ x ∈ l, x.length < 2 ^ 61) → (∀ x ∈ l', x.length < 2 ^ 61) → Glaze.strings l = Glaze.strings l' → l = l'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, e => by simp [Glaze.strings, encodeString, Fips204.Keccak.leftEncode] at e
  | _ :: _, [], _, _, e => by simp [Glaze.strings, encodeString, Fips204.Keccak.leftEncode] at e
  | a :: l, b :: l', h, h', e => by
    obtain ⟨rfl, e'⟩ := enc_inj a b (Glaze.strings l) (Glaze.strings l') (h a (.head _)) (h' b (.head _)) e
    rw [strings_inj (fun x hx => h x (.tail _ hx)) (fun x hx => h' x (.tail _ hx)) e']
theorem le_inj {n a b : ℕ} (ha : a < 256 ^ n) (hb : b < 256 ^ n) (e : le n a = le n b) : a = b := by
  have := congrArg number e
  rwa [number_le, number_le, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
theorem number_small {n k : ℕ} (h : k < 256 ^ n) : number (le n k) = k := by rw [number_le, Nat.mod_eq_of_lt h]
/-- Blocks of one length are read back from their concatenation. -/
theorem flatMap_inj {w : ℕ} (hw : 0 < w) (f : α → List β) (len : ∀ a, (f a).length = w) (P : α → Prop)
    (inj : ∀ a b, P a → P b → f a = f b → a = b) :
    ∀ {l l' : List α}, (∀ a ∈ l, P a) → (∀ a ∈ l', P a) → l.flatMap f = l'.flatMap f → l = l'
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, e => by have := congrArg List.length e; simp [len] at this; omega
  | a :: _, [], _, _, e => by have := congrArg List.length e; simp [len] at this; omega
  | a :: l, b :: l', h, h', e => by
    obtain ⟨e1, e2⟩ := List.append_inj e ((len a).trans (len b).symm)
    rw [inj a b (h a (.head _)) (h' b (.head _)) e1,
      flatMap_inj hw f len P inj (fun x hx => h x (.tail _ hx)) (fun x hx => h' x (.tail _ hx)) e2]

/-! ## Streams -/
/-- The stream holds the bytes b from place i on. -/
def At (f : Flow) (i : ℕ) (b : Bytes) : Prop := read f i b.length = b
theorem read_add (f : Flow) (i m n : ℕ) : read f i (m + n) = read f i m ++ read f (i + m) n := by
  simp only [Mldsa.read, List.ofFn_add]
  congr 1
  exact congrArg _ (funext fun j => by simp [Nat.add_assoc])
theorem At.split {f i a b} (h : At f i (a ++ b)) : At f i a ∧ At f (i + a.length) b := by
  rw [At, List.length_append, read_add] at h
  exact List.append_inj h (by simp [Mldsa.read])
theorem at_opening (b : Bytes) : At (opening b) 0 b :=
  List.ext_getElem (by simp [Mldsa.read]) fun j _ h2 => by
    rw [← getElem!_pos b j h2]
    simp only [Mldsa.read, List.getElem_ofFn, zero_add, opening]
theorem At.eq {f i b n} (h : At f i b) (e : b.length = n) : read f i n = b := e ▸ h
theorem At.first {w : ℕ} {keep : Bytes → Option α} {f i b v} (h : At f i b) (e : b.length = w) (k : keep b = some v) :
    firstKept w keep f i = some (v, i + w) := by
  have r : keep (read f (i + w * 0) w) = some v := by rw [Nat.mul_zero, Nat.add_zero, h.eq e, k]
  have ex : ∃ t, (keep (read f (i + w * t) w)).isSome := ⟨0, by rw [r]; rfl⟩
  have z : Nat.find ex = 0 := (Nat.find_eq_zero ex).2 (by rw [r]; rfl)
  rw [firstKept, dif_pos ex]
  simp only [z, r, Option.get_some, Nat.zero_add, Nat.mul_one]
/-- Draws in turn from a stream that holds the forms of their values. -/
theorem At.draws {S : ℕ → Option (β × ℕ)} {f : Flow} (enc : α → Bytes) (val : α → β) {i : ℕ} (x : List α)
    (one : ∀ a ∈ x, ∀ j, At f j (enc a) → S j = some (val a, j + (enc a).length)) (h : At f i (x.flatMap enc)) :
    draws S x.length i = some (x.map val, i + (x.flatMap enc).length) := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x a ih =>
    rw [List.flatMap_append, List.flatMap_singleton] at h
    rw [List.length_append, List.length_singleton, Glaze.draws, ih (fun b hb => one b (List.mem_append_left _ hb)) h.split.1]
    simp only [Option.bind_eq_bind, Option.bind_some, one a (by simp) _ h.split.2]
    simp [Nat.add_assoc]
/-- Numbers of w bytes, one after the other without end. -/
def laid (w : ℕ) (x : ℕ → ℕ) : Flow := fun n => (le w (x (n / w)))[n % w]!
theorem at_laid {w : ℕ} (hw : 0 < w) (x : ℕ → ℕ) (k : ℕ) : At (laid w x) (w * k) (le w (x k)) := by
  refine List.ext_getElem (by simp [Mldsa.read]) fun j _ h2 => ?_
  have hj : j < w := by simpa using h2
  simp only [Mldsa.read, List.getElem_ofFn, laid]
  rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hj, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  exact getElem!_pos (le w (x k)) j h2
theorem at_laid_all {w : ℕ} (hw : 0 < w) (x : ℕ → ℕ) (m : ℕ) : At (laid w x) 0 ((List.range m).flatMap fun k => le w (x k)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have l : ((List.range m).flatMap fun k => le w (x k)).length = w * m := by simp [List.length_flatMap, Nat.mul_comm]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, At, List.length_append, read_add, ih, Nat.zero_add, l,
      at_laid hw x m]
/-- Elements below P, of 8 bytes each, are kept. -/
theorem At.drawF {f : Flow} (x : List F) (h : At f 0 (x.flatMap fun v => le 8 v.val)) : ∃ j, drawF f x.length 0 = some (x, j) := by
  have := At.draws (S := fun j => (below Moulin.P f j).map fun (x, k) => ((x : F), k)) (fun v : F => le 8 v.val) id x (fun v _ j a => by
    have p : v.val < Moulin.P := ZMod.val_lt v
    have n : number (le 8 v.val) = v.val := number_small (p.trans (by norm_num [Moulin.P]))
    rw [below, a.first (v := v.val) (le_length ..) (by rw [n, if_pos (p.trans (by norm_num [Moulin.P])), Nat.mod_eq_of_lt p])]
    simp) h
  rw [List.map_id] at this
  exact ⟨_, this⟩

end Refine.Glaze.Play.Reader
