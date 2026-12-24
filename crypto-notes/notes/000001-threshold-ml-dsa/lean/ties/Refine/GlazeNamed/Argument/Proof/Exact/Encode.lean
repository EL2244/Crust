import Refine.GlazeNamed.Argument.Statement.Exact
import Refine.GlazeProof.Proof.Pack
/-! # Packed fields are read back -/
noncomputable section
namespace Refine.Glaze.Argument
open Classical Rust Finset
open Common (Bytes Seed Dig fixed each Prog)
open Fips204.Keccak (encodeString leftEncode)
open _root_.Glaze.Game hiding Proof entry digit slack
variable {Γ : Glaze.Game.Setting}

def worth (l : List (ℕ × ℕ)) : ℕ := l.foldr (fun y r => y.2 % 2 ^ y.1 + 2 ^ y.1 * r) 0
def wide (l : List (ℕ × ℕ)) : ℕ := (l.map (·.1)).sum
theorem worth_lt : ∀ l, worth l < 2 ^ wide l
  | [] => by simp [worth, wide]
  | y :: l => by
    have := worth_lt l
    have a : y.2 % 2 ^ y.1 < 2 ^ y.1 := Nat.mod_lt _ (by positivity)
    show y.2 % 2 ^ y.1 + 2 ^ y.1 * worth l < 2 ^ (y.1 + wide l)
    have := Nat.mul_le_mul_left (2 ^ y.1) (Nat.succ_le_of_lt this)
    rw [pow_add]; rw [Nat.mul_succ] at this; omega
/-- From bit a on, B holds the fields l, which end at bit W. -/
def Laid (B : Bytes) (W a : ℕ) (l : List (ℕ × ℕ)) : Prop := number B / 2 ^ a = worth l ∧ a + wide l = W ∧ W ≤ 8 * B.length
/-- The reader p takes the fields F and gives y. -/
def Takes {α : Type} (B : Bytes) (W : ℕ) (p : Reads α) (y : α) (F : List (ℕ × ℕ)) : Prop :=
  ∀ a l, Laid B W a (F ++ l) → ∃ a', p a = some (y, a') ∧ Laid B W a' l
variable {B : Bytes} {W : ℕ} {α : Type}
theorem takes_bits {w v : ℕ} (h : v < 2 ^ w) : Takes B W (bits B w) v [(w, v)] := fun a l ⟨h1, h2, h3⟩ => by
  have e : number B / 2 ^ a = v + 2 ^ w * worth l := by rw [h1, ← Nat.mod_eq_of_lt h]; simp [worth]
  have k : a + (w + wide l) = W := h2
  refine ⟨a + w, ?_, ?_, by omega, h3⟩
  · rw [bits, if_pos (by omega), e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  · rw [pow_add, ← Nat.div_div_eq_div_mul, e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h, zero_add]
theorem takes_octet (y : Fin 256) : Takes B W (octet B) y [(8, y.val)] := fun a l h => by
  obtain ⟨a', e, k⟩ := takes_bits (w := 8) y.2 a l h
  refine ⟨a', ?_, k⟩
  show (bits B 8 a).bind _ = _
  rw [e]
  exact congrArg (fun z => some (z, a')) (Fin.ext (Nat.mod_eq_of_lt y.2))
theorem takes_element (y : F) : Takes B W (element B) y [(44, y.val)] := fun a l h => by
  obtain ⟨a', e, k⟩ := takes_bits (w := 44) ((ZMod.val_lt y).trans (by decide)) a l h
  refine ⟨a', ?_, k⟩
  show (bits B 44 a).bind _ = _
  rw [e, Option.bind_some]
  dsimp only
  rw [if_pos (ZMod.val_lt y), ZMod.natCast_zmod_val]
  rfl
theorem takes_many {p : Reads α} {F : α → List (ℕ × ℕ)} (xs : List α) (h : ∀ y ∈ xs, Takes B W p y (F y)) {n} (hn : xs.length = n) :
    Takes B W (many n p) xs (xs.flatMap F) := by
  subst hn
  induction xs using List.reverseRecOn with
  | nil => exact fun a l k => ⟨a, rfl, k⟩
  | append_singleton xs y ih =>
    intro a l k
    rw [List.flatMap_append, List.append_assoc, List.flatMap_singleton] at k
    obtain ⟨a', e, k⟩ := ih (fun z hz => h z (List.mem_append_left _ hz)) a _ k
    obtain ⟨a'', e', k⟩ := h y (by simp) a' l k
    refine ⟨a'', ?_, k⟩
    rw [List.length_append, List.length_singleton]
    exact draws_succ.2 ⟨_, _, e, e', rfl⟩
theorem takes_octets (x : Bytes) {n} (hn : x.length = n) : Takes B W (many n (octet B)) x (x.map fun y => (8, y.val)) := by
  rw [List.map_eq_flatMap]; exact takes_many x (fun y _ => takes_octet y) hn
theorem takes_elements (x : List F) {n} (hn : x.length = n) : Takes B W (many n (element B)) x (x.map fun y => (44, y.val)) := by
  rw [List.map_eq_flatMap]; exact takes_many x (fun y _ => takes_element y) hn
theorem takes_rows {β : Type} {p : Reads β} {f : β → ℕ × ℕ} (hp : ∀ (x : List β) {n}, x.length = n → Takes B W (many n p) x (x.map f))
    (x : List (List β)) {m n} (h : x.length = m ∧ ∀ r ∈ x, r.length = n) : Takes B W (many m (many n p)) x (x.flatten.map f) := by
  rw [List.map_flatten, ← List.flatMap_def]; exact takes_many x (fun r hr => hp r (h.2 r hr)) h.1
theorem then_some {α β : Type} {p : Reads α} {f : α → Reads β} {k k' : ℕ} {x : α} (h : p k = some (x, k')) : (p >>= f) k = f x k' := by
  show (p k).bind _ = _
  rw [h]; rfl
theorem packed_length (l) : (packed l).length = (wide l + 7) / 8 := le_length ..

theorem decode_packed {m : Message} (h : Shaped level192 m) (hn : m.nonce < 2 ^ 64) : decode level192 (packed (fields m)) = some m := by
  generalize eB : packed (fields m) = B
  have len : B.length = (wide (fields m) + 7) / 8 := by rw [← eB, packed_length]
  have k0 : Laid B (wide (fields m)) 0 (fields m ++ []) := by
    refine ⟨?_, by simp, by omega⟩
    rw [pow_zero, Nat.div_one, List.append_nil, ← eB, packed, number_le]
    refine Nat.mod_eq_of_lt ((worth_lt _).trans_le ?_)
    rw [show 256 = 2 ^ 8 from rfl, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by show wide (fields m) ≤ 8 * ((wide (fields m) + 7) / 8); omega)
  generalize wide (fields m) = W at len k0
  simp only [fields, List.append_assoc] at k0
  obtain ⟨a1, e1, k⟩ := takes_octets _ h.root _ _ k0
  obtain ⟨a2, e2, k⟩ := takes_elements _ h.test _ _ k
  obtain ⟨a3, e3, k⟩ := takes_elements _ h.later _ _ k
  obtain ⟨a4, e4, k⟩ := takes_rows takes_elements _ h.q1 _ _ k
  obtain ⟨a5, e5, k⟩ := takes_rows takes_elements _ h.q2 _ _ k
  obtain ⟨a6, e6, k⟩ := takes_elements _ h.v _ _ k
  obtain ⟨a7, e7, k⟩ := takes_elements _ h.vbar _ _ k
  obtain ⟨a8, e8, k⟩ := takes_bits hn _ _ k
  obtain ⟨a9, e9, k⟩ := takes_elements _ h.cols _ _ k
  obtain ⟨a10, e10, k⟩ := takes_octets _ h.salts _ _ k
  have nn := h.nodes.1
  obtain ⟨a11, e11, k⟩ := takes_bits (w := 16) (v := m.nodes.length) (nn.trans_lt (by decide)) _ _ k
  obtain ⟨a12, e12, k⟩ := takes_rows takes_octets _ ⟨rfl, h.nodes.2⟩ _ _ k
  have p : parse level192 B 0 = some (m, a12) := by
    unfold parse
    rw [then_some e1, then_some e2, then_some e3, then_some e4, then_some e5, then_some e6, then_some e7, then_some e8, then_some e9,
      then_some e10, then_some e11, if_neg (not_lt.2 nn)]
    exact then_some e12
  have a : a12 = W := by simpa [wide] using k.2.1
  rw [decode, p]
  exact if_pos ⟨by omega, k.1⟩

end Refine.Glaze.Argument
