import Faest.Proof.CSConv
import Faest.Proof.CSKey
import Faest.Proof.CSEnc
/-! The byte-level constraints vanish exactly on the extended witness of a preimage. -/
namespace Faest

namespace OWF
variable (p : OWF)

def wt (w : List B8) (c : Nat) : List B8 := (w.drop ((p.lke + c * p.lenc) / 8)).take (p.lenc / 8)

def keyB (w : List B8) : List B8 := if p.em then [] else p.keyCstrB (w.take (p.lke / 8))

/-- Arguments `(in, out, w, k)` of the calls of `EncCstrnts`. -/
def encArgs (w x y : List B8) : List (List B8 × List B8 × List B8 × List B8) :=
  if p.em then [(w.take (p.lam / 8), addBytes (w.take (p.lam / 8)) y, p.wt w 0, p.expand x)]
  else tab p.beta fun c => (block x c, roundKey 4 y c, p.wt w c, p.keyFwdB (w.take (p.lke / 8)))

def encB (w x y : List B8) : List B8 :=
  ((p.encArgs w x y).map fun a => p.encCstrB a.1 a.2.1 a.2.2.1 a.2.2.2).flatten

structure Len (w x y : List B8) : Prop where
  w : w.length = p.ell / 8
  x : x.length = p.nx / 8
  y : y.length = p.ny / 8

theorem length_block (x : List B8) (c : Nat) : (block x c).length = x.length := by
  unfold block; split <;> simp

variable {p}

theorem std_cases (h : p.Std) : p = ⟨128, false⟩ ∨ p = ⟨192, false⟩ ∨ p = ⟨256, false⟩ ∨
    p = ⟨128, true⟩ ∨ p = ⟨192, true⟩ ∨ p = ⟨256, true⟩ := by
  obtain ⟨l, e⟩ := p
  rcases h with h | h | h <;> cases e <;> simp_all

/-- Numeric facts about the six functions. -/
theorem nums6 (h : p.Std) :
    (p.Nst = 4 ∨ p.Nst = 6 ∨ p.Nst = 8) ∧ (p.R = 10 ∨ p.R = 12 ∨ p.R = 14) ∧
    p.nx / 8 = 4 * p.Nst ∧ p.ny / 8 = p.beta * (4 * p.Nst) ∧ p.lenc / 8 = 4 * p.Nst * (p.R / 2 - 1) ∧
    p.ell / 8 = p.lke / 8 + p.beta * (p.lenc / 8) ∧ p.lam / 8 = 4 * p.Nk ∧ p.lam / 8 ≤ p.lke / 8 ∧
    (p.lke + 0 * p.lenc) / 8 = p.lke / 8 ∧ (p.lke + 1 * p.lenc) / 8 = p.lke / 8 + p.lenc / 8 ∧
    (p.beta = 1 ∨ p.beta = 2) ∧ (p.em = true → p.beta = 1 ∧ p.Nst = p.Nk ∧ p.lke = p.lam) ∧
    (p.em = false → p.Nst = 4) ∧ p.ell % 8 = 0 ∧ p.lam % 8 = 0 ∧ p.ny % 8 = 0 ∧
    p.ell + 1 + 2 * p.Ske + p.beta * (4 * p.Nst * (p.R / 2)) ≤ 2 ^ 13 ∧ 16 ≤ p.lam / 8 := by
  rcases std_cases h with h | h | h | h | h | h <;> subst h <;> decide

theorem cipher_eq (h : p.Std) {key inp : List B8} (hk : key.length = 4 * p.Nk) (hi : inp.length = 4 * p.Nst) :
    p.cipher key inp = encrypt p.Nst p.R (p.expand key) inp := by
  unfold cipher
  split
  next e =>
    have n := (nums6 h).2.2.2.2.2.2.1
    have m : p.lam % 8 = 0 := by rcases h with h | h | h <;> omega
    have l := encrypt_length inp (expand_length p h key hk)
    rw [aes_eq_encrypt h, bytesOf_ofBytes (l := key) (by omega), bytesOf_ofBytes (l := inp) (by omega)]
    simp only [expand, R, Nk, e] at l ⊢
    exact bytesOf_ofBytes (by omega)
  next => rfl

theorem eval_eq (h : p.Std) {x k : List B8} (hx : x.length = p.nx / 8) (hk : k.length = p.lam / 8) :
    p.eval x k = if p.em then addBytes (encrypt p.Nst p.R (p.expand x) k) k
      else (tab p.beta fun b => encrypt p.Nst p.R (p.expand k) (block x b)).flatten := by
  obtain ⟨-, -, n3, -, -, -, n7, -, -, -, -, n12, -⟩ := nums6 h
  unfold eval
  split
  next e => rw [cipher_eq h (by have := n12 e; omega) (by have := n12 e; omega)]
  next => simp only [cipher_eq h (n7 ▸ hk) ((length_block x _).trans (n3 ▸ hx))]

theorem encArgs_len (h : p.Std) {w x y : List B8} (hl : p.Len w x y) :
    ∀ a ∈ p.encArgs w x y, p.EncLen a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, -⟩ := nums6 h
  obtain ⟨hw, hx, hy⟩ := hl
  intro a ha
  unfold encArgs at ha
  cases he : p.em with
  | true =>
    obtain ⟨b1, b2, b3⟩ := n12 he
    simp only [he, ite_true, List.mem_singleton] at ha
    subst ha
    rw [b1] at n4 n6
    refine ⟨n1, n2, ?_, ?_, ?_, expand_length p h x (by omega)⟩
    · simp; omega
    · simp [addBytes]; omega
    · simp only [wt, n9, List.length_take, List.length_drop]; omega
  | false =>
    have b := n13 he
    simp only [he, tab, Bool.false_eq_true, ite_false, List.mem_map, List.mem_range] at ha
    obtain ⟨c, hc, rfl⟩ := ha
    have hk := keyFwdB_length p h he (w.take (p.lke / 8)) (by simp; omega)
    have hc' : c = 0 ∨ (c = 1 ∧ p.beta = 2) := by omega
    refine ⟨n1, n2, by rw [length_block]; omega, ?_, ?_, by rw [hk, b]⟩
    · simp only [roundKey, List.length_take, List.length_drop]
      rcases hc' with rfl | ⟨rfl, e⟩ <;> rcases n11 with e' | e' <;> rw [e'] at n4 <;> omega
    · rcases hc' with rfl | ⟨rfl, e⟩
      · simp only [wt, n9, List.length_take, List.length_drop]
        rcases n11 with e' | e' <;> rw [e'] at n6 <;> omega
      · simp only [wt, n10, List.length_take, List.length_drop]
        rw [e] at n6; omega

theorem encB_zero_iff (h : p.Std) {w x y : List B8} (hl : p.Len w x y) :
    (∀ c ∈ p.encB w x y, c = 0) ↔ ∀ a ∈ p.encArgs w x y,
      a.2.2.1 = p.trace a.2.2.2 a.1 ∧ a.2.1 = encrypt p.Nst p.R a.2.2.2 a.1 := by
  simp only [encB, List.mem_flatten, List.mem_map]
  constructor
  · intro H a ha
    exact (enc_iff (encArgs_len h hl a ha)).1 fun c hc => H c ⟨_, ⟨a, ha, rfl⟩, hc⟩
  · rintro H c ⟨_, ⟨a, ha, rfl⟩, hc⟩
    exact (enc_iff (encArgs_len h hl a ha)).2 (H a ha) c hc

theorem addBytes_cancel' (a b : List B8) (h : a.length = b.length) : addBytes (addBytes a b) a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [addBytes]
  | cons x a ih => cases b with
    | nil => simp at h
    | cons y b =>
      have := ih b (by simpa using h)
      simp only [addBytes, List.zipWith_cons_cons] at *
      rw [this]; congr 1; rw [GF.add_comm x y, GF.add_assoc, GF.add_self, GF.add_zero]

theorem addBytes_comm (a b : List B8) : addBytes a b = addBytes b a := by
  unfold addBytes; rw [List.zipWith_comm]; congr; funext x y; exact GF.add_comm _ _

theorem owf_sound (h : p.Std) {w x y : List B8} (hl : p.Len w x y)
    (hk : ∀ c ∈ p.keyB w, c = 0) (he : ∀ c ∈ p.encB w x y, c = 0) :
    p.eval x (w.take (p.lam / 8)) = y := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, -⟩ := nums6 h
  have H := (encB_zero_iff h hl).1 he
  obtain ⟨hw, hx, hy⟩ := hl
  unfold encArgs at H; unfold keyB at hk
  rw [eval_eq h hx (by rw [List.length_take]; omega)]
  cases hem : p.em with
  | true =>
    obtain ⟨b1, b2, b3⟩ := n12 hem
    simp only [hem, ite_true, List.mem_singleton, forall_eq] at H ⊢
    rw [b1] at n4 n6
    rw [← H.2, addBytes_cancel' _ _ (by simp; omega)]
  | false =>
    have b := n13 hem
    simp only [hem, Bool.false_eq_true, ite_false] at H hk ⊢
    have hs := key_sound p h hem (w.take (p.lke / 8)) (by simp; omega) hk
    rw [List.take_take, Nat.min_eq_left n8] at hs
    rw [hs] at H
    rcases n11 with e | e <;> rw [e] at H n4 ⊢ <;>
      simp only [tab, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
        List.cons_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq, forall_eq_or_imp,
        List.flatten_cons, List.flatten_nil, List.append_nil] at H ⊢
    · rw [← H.2]; exact List.take_of_length_le (by rw [List.length_drop]; omega)
    · rw [← H.1.2, ← H.2.2]
      show y.take 16 ++ (y.drop 16).take 16 = y
      rw [List.take_of_length_le (l := y.drop 16) (by rw [List.length_drop]; omega), List.take_append_drop]

theorem owf_complete (h : p.Std) {k x : List B8} (hk : k.length = p.lam / 8) (hx : x.length = p.nx / 8) :
    p.Len (p.extend x k) x (p.eval x k) ∧ (p.extend x k).take (p.lam / 8) = k ∧
    (∀ c ∈ p.keyB (p.extend x k), c = 0) ∧ ∀ c ∈ p.encB (p.extend x k) x (p.eval x k), c = 0 := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, -⟩ := nums6 h
  cases hem : p.em with
  | true =>
    obtain ⟨b1, b2, b3⟩ := n12 hem
    rw [b1] at n4 n6
    have hX := expand_length p h x (by omega)
    have hE := encrypt_length k hX
    have hT := trace_length p (p.expand x) k
    have hl : p.Len (p.extend x k) x (p.eval x k) := by
      refine ⟨?_, hx, ?_⟩
      · simp only [extend, hem, ite_true, List.length_append]; omega
      · simp only [eval_eq h hx hk, hem, ite_true, addBytes, List.length_zipWith]; omega
    have ht : (p.extend x k).take (p.lam / 8) = k := by
      simp only [extend, hem, ite_true]; rw [← hk]; simp
    refine ⟨hl, ht, by simp [keyB, hem], (encB_zero_iff h hl).2 ?_⟩
    simp only [encArgs, hem, ite_true, List.mem_singleton, forall_eq, ht]
    constructor
    · simp only [wt, extend, hem, ite_true, b3]
      rw [Nat.zero_mul, Nat.add_zero, ← hk, List.drop_left, List.take_of_length_le (by omega)]
    · simp only [eval_eq h hx hk, hem, ite_true]
      rw [addBytes_comm, addBytes_comm (encrypt ..), addBytes_cancel' _ _ (by omega)]
  | false =>
    have b := n13 hem
    obtain ⟨c1, c2, c3, c4⟩ := key_complete p h hem k hk
    have hX := expand_length p h k (by omega)
    have hE := fun i => encrypt_length i hX
    have hT := trace_length p (p.expand k)
    have hext : p.extend x k = ((p.expand k).take (4 * p.Nk) ++
        (tab (p.Ske / 4) fun j => word (p.expand k) (p.Nk + p.step * j)).flatten) ++
        (tab p.beta fun b => p.trace (p.expand k) (block x b)).flatten := by
      simp only [extend, hem, Bool.false_eq_true, ite_false]
    have hev : p.eval x k = (tab p.beta fun b => encrypt p.Nst p.R (p.expand k) (block x b)).flatten := by
      simp only [eval_eq h hx hk, hem, Bool.false_eq_true, ite_false]
    have ht : (p.extend x k).take (p.lam / 8) = k := by
      rw [hext, c2, List.append_assoc, ← hk]; simp
    generalize (p.expand k).take (4 * p.Nk) ++ _ = W at *
    have hW : (p.extend x k).take (p.lke / 8) = W := by rw [hext, ← c1]; simp
    have hl : p.Len (p.extend x k) x (p.eval x k) := by
      refine ⟨?_, hx, ?_⟩
      · rw [hext]; rcases n11 with e | e <;> rw [e] at n6 ⊢ <;> simp [tab, List.range_succ, hT] <;> omega
      · rw [hev]; rcases n11 with e | e <;> rw [e] at n4 ⊢ <;> simp [tab, List.range_succ, hE] <;> omega
    refine ⟨hl, ht, by simpa only [keyB, hem, Bool.false_eq_true, ite_false, hW] using c3,
      (encB_zero_iff h hl).2 ?_⟩
    simp only [encArgs, hem, Bool.false_eq_true, ite_false, hW, c4]
    rw [hext, hev]
    have hT0 := hT (block x 0); have hT1 := hT (block x 1)
    have hE0 := hE (block x 0); have hE1 := hE (block x 1)
    rw [← n5] at hT0 hT1; rw [b] at hE0 hE1
    rcases n11 with e | e <;> rw [e] <;>
      simp only [tab, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
        List.cons_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq, forall_eq_or_imp,
        List.flatten_cons, List.flatten_nil, List.append_nil, wt, n9, n10, roundKey, b]
    · rw [← c1, List.drop_left, ← hT0]; simp [← hE0]
    · generalize encrypt 4 p.R _ (block x 0) = E0 at *
      generalize encrypt 4 p.R _ (block x 1) = E1 at *
      generalize p.trace _ (block x 0) = T0 at *
      generalize p.trace _ (block x 1) = T1 at *
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rw [← c1, List.drop_left, ← hT0, List.take_left]
      · simp [← hE0]
      · rw [← List.append_assoc, List.drop_left' (by simp; omega), ← hT1, List.take_length]
      · rw [List.drop_left' (by omega), List.take_of_length_le (by omega)]

theorem lengths (h : p.Std) {w x y : List B8} (hl : p.Len w x y) :
    p.ell + 1 + (p.keyB w).length + (p.encB w x y).length ≤ 2 ^ 13 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, n12, -, -, -, -, n17, -⟩ := nums6 h
  have h1 : (p.keyB w).length ≤ 2 * p.Ske := by
    unfold keyB; cases he : p.em with
    | true => simp
    | false => simp [keyCstrB_length p h he]
  have h2 : (p.encArgs w x y).length = p.beta := by
    unfold encArgs; cases he : p.em with
    | true => simp [(n12 he).1]
    | false => simp
  have h3 : (p.encB w x y).length = p.beta * (4 * p.Nst * (p.R / 2)) := by
    have := encArgs_len h hl
    unfold encB; rw [← h2]
    generalize p.encArgs w x y = l at this
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.flatten_cons, List.length_append, ih (fun b hb => this b (by simp [hb])),
        encCstrB_length (this a (by simp)), List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  omega

end OWF
end Faest
