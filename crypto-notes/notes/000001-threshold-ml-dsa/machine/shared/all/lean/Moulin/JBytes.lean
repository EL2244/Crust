import Moulin.Enc
/-! Numbers, vectors and tables as bytes: lengths, ranges, and each string fixes its value and its end. -/
namespace Threshold.Moulin
open E2E E2E.RO Fields

theorem length_le (n x : Nat) : (le n x).length = n := by simp [le, tab]
theorem le_lt (n x : Nat) : ∀ b ∈ le n x, b < 256 := fun b hb => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb; exact Nat.mod_lt _ (by decide)
theorem le_succ (n x : Nat) : le (n + 1) x = x % 256 :: le n (x / 256) := by
  simp only [le, tab, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.pow_zero, Nat.div_one]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_def, Nat.succ_eq_add_one, Nat.pow_succ', Nat.div_div_eq_div_mul]
theorem num_cons (a : Nat) (l : Bytes) : num (a :: l) = a + 256 * num l := rfl
theorem num_le (n x : Nat) : num (le n x) = x % 256 ^ n := by
  induction n generalizing x with
  | zero => simp [le, tab, num, Nat.mod_one]
  | succ n ih => rw [le_succ, num_cons, ih, Nat.pow_succ', Nat.mod_mul]
theorem num_lt {b : Bytes} (h : ∀ x ∈ b, x < 256) : num b < 256 ^ b.length := by
  induction b with
  | nil => decide
  | cons a l ih =>
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have := h a List.mem_cons_self
    rw [num_cons, List.length_cons, Nat.pow_succ]; omega
theorem le_num {b : Bytes} (h : ∀ x ∈ b, x < 256) : le b.length (num b) = b := by
  induction b with
  | nil => rfl
  | cons a l ih =>
    have := h a List.mem_cons_self
    rw [List.length_cons, le_succ, num_cons, show (a + 256 * num l) % 256 = a by omega, show (a + 256 * num l) / 256 = num l by omega,
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
theorem le_inj {n x y : Nat} (hx : x < 256 ^ n) (hy : y < 256 ^ n) (h : le n x = le n y) : x = y := by
  have := congrArg num h
  rwa [num_le, num_le, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
theorem le_pre {n x y : Nat} {r r' : Bytes} (hx : x < 256 ^ n) (hy : y < 256 ^ n) (h : le n x ++ r = le n y ++ r') : x = y ∧ r = r' :=
  have a := List.append_inj h (by rw [length_le, length_le])
  ⟨le_inj hx hy a.1, a.2⟩

theorem valP_lt (a : FP) : a.val < 2 ^ 34 := Nat.lt_trans (Sig.ZP.val_lt a) (by decide)
theorem valQ_lt (a : Fq) : a.val < 2 ^ 23 := Nat.lt_trans (Sig.ZP.val_lt a) (by decide)
theorem length_encP : ∀ a : List FP, (encP a).length = lenP a.length
  | [] => rfl
  | [a] => (length_le 5 a.val).trans (by simp [lenP])
  | a :: b :: l => by
    rw [encP, List.length_append, length_le, length_encP l]
    simp only [lenP, List.length_cons]; omega
theorem length_encQ (a : List Fq) : (encQ a).length = 3 * a.length := by
  induction a with
  | nil => rfl
  | cons x l ih => rw [encQ, List.flatMap_cons, List.length_append, length_le, ← encQ, ih, List.length_cons]; omega
theorem encP_lt : ∀ a : List FP, ∀ b ∈ encP a, b < 256
  | [], _, h => nomatch h
  | [_], b, h => le_lt _ _ b h
  | _ :: _ :: l, b, h => (List.mem_append.1 h).elim (le_lt _ _ b) (encP_lt l b)
theorem encQ_lt (a : List Fq) : ∀ b ∈ encQ a, b < 256 := fun b hb => by
  obtain ⟨x, -, h⟩ := List.mem_flatMap.1 hb; exact le_lt _ _ b h
theorem encP_inj' : ∀ {a b : List FP}, a.length = b.length → encP a = encP b → a = b
  | [], [], _, _ => rfl
  | [x], [y], _, h => by
    have := valP_lt x; have := valP_lt y
    rw [Sig.ZP.ext (le_inj (n := 5) (x := x.val) (y := y.val) (by omega) (by omega) h)]
  | x :: y :: l, x' :: y' :: l', hl, h => by
    have := valP_lt x; have := valP_lt y; have := valP_lt x'; have := valP_lt y'
    have a := le_pre (n := 9) (by omega) (by omega) h
    have b := a.1
    rw [Sig.ZP.ext (show x.val = x'.val by omega), Sig.ZP.ext (show y.val = y'.val by omega),
      encP_inj' (by simpa using hl) a.2]
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ | [_], _ :: _ :: _, hl, _ | _ :: _ :: _, [_], hl, _ => by simp at hl

/-- enc a fixes a and its own end. -/
def Pre {α : Type} (enc : α → Bytes) (Ok : α → Prop) : Prop :=
  ∀ a b r r', Ok a → Ok b → enc a ++ r = enc b ++ r' → a = b ∧ r = r'
theorem Pre.fixed {α : Type} {enc : α → Bytes} {Ok : α → Prop} (n : Nat) (hl : ∀ a, Ok a → (enc a).length = n)
    (hi : ∀ a b, Ok a → Ok b → enc a = enc b → a = b) : Pre enc Ok := fun a b _ _ ha hb h =>
  have x := List.append_inj h (by rw [hl a ha, hl b hb])
  ⟨hi a b ha hb x.1, x.2⟩
theorem Pre.flat {α : Type} {enc : α → Bytes} {Ok : α → Prop} (h : Pre enc Ok) : ∀ {l l' : List α} {r r' : Bytes},
    l.length = l'.length → (∀ a ∈ l, Ok a) → (∀ a ∈ l', Ok a) → l.flatMap enc ++ r = l'.flatMap enc ++ r' → l = l' ∧ r = r'
  | [], [], _, _, _, _, _, e => ⟨rfl, e⟩
  | a :: l, b :: l', _, _, hl, o, o', e => by
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc] at e
    replace e := h a b _ _ (o a List.mem_cons_self) (o' b List.mem_cons_self) e; obtain ⟨rfl, e⟩ := e
    have z := h.flat (by simpa using hl) (fun x m => o x (List.mem_cons_of_mem _ m))
      (fun x m => o' x (List.mem_cons_of_mem _ m)) e
    exact ⟨by rw [z.1], z.2⟩
  | [], _ :: _, _, _, hl, _, _, _ | _ :: _, [], _, _, hl, _, _, _ => by simp at hl
theorem length_flat {α : Type} {enc : α → Bytes} {n : Nat} {l : List α} (h : ∀ a ∈ l, (enc a).length = n) :
    (l.flatMap enc).length = n * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, h a List.mem_cons_self, ih fun x m => h x (List.mem_cons_of_mem _ m), List.length_cons,
      Nat.mul_succ, Nat.add_comm]
/-- Strings of one length n > 0, to the end. -/
theorem flat_inj {α : Type} {enc : α → Bytes} {Ok : α → Prop} {n : Nat} (hn : 0 < n) (hl : ∀ a, Ok a → (enc a).length = n)
    (hi : ∀ a b, Ok a → Ok b → enc a = enc b → a = b) {l l' : List α} (o : ∀ a ∈ l, Ok a) (o' : ∀ a ∈ l', Ok a)
    (e : l.flatMap enc = l'.flatMap enc) : l = l' := by
  have a := congrArg List.length e
  rw [length_flat fun x m => hl x (o x m), length_flat fun x m => hl x (o' x m)] at a
  exact ((Pre.fixed n hl hi).flat (r := []) (r' := []) (Nat.eq_of_mul_eq_mul_left hn a) o o' (by simpa using e)).1

theorem le3_inj (a b : Fq) (h : le 3 a.val = le 3 b.val) : a = b := by
  have := valQ_lt a; have := valQ_lt b
  exact Sig.ZP.ext (le_inj (n := 3) (x := a.val) (y := b.val) (by omega) (by omega) h)
theorem encQ_inj' {a b : List Fq} (h : encQ a = encQ b) : a = b :=
  flat_inj (Ok := fun _ => True) (n := 3) (by decide) (fun _ _ => length_le ..) (fun a b _ _ => le3_inj a b) (fun _ _ => trivial)
    (fun _ _ => trivial) h
theorem encP_pre {a b : List FP} {r r' : Bytes} (hl : a.length = b.length) (h : encP a ++ r = encP b ++ r') : a = b ∧ r = r' :=
  have x := List.append_inj h (by rw [length_encP, length_encP, hl])
  ⟨encP_inj' hl x.1, x.2⟩
theorem encQ_pre {a b : List Fq} {r r' : Bytes} (hl : a.length = b.length) (h : encQ a ++ r = encQ b ++ r') : a = b ∧ r = r' :=
  have x := List.append_inj h (by rw [length_encQ, length_encQ, hl])
  ⟨encQ_inj' x.1, x.2⟩
theorem length_body (v : Vec) : (body v).length = lenP v.p.length + 3 * v.q.length := by
  rw [body, List.length_append, length_encP, length_encQ]
theorem body_pre {v w : Vec} {r r' : Bytes} (hp : v.p.length = w.p.length) (hq : v.q.length = w.q.length)
    (h : body v ++ r = body w ++ r') : v = w ∧ r = r' := by
  obtain ⟨p, q⟩ := v; obtain ⟨p', q'⟩ := w
  simp only [body, List.append_assoc] at h
  replace h := encP_pre hp h; obtain ⟨rfl, h⟩ := h
  replace h := encQ_pre hq h; obtain ⟨rfl, h⟩ := h
  exact ⟨rfl, h⟩
theorem encV_pre : Pre encV VecOk := fun v w r r' hv hw h => by
  simp only [encV, List.append_assoc] at h
  obtain ⟨a, h⟩ := le_pre (n := 4) hv.1 hw.1 h
  obtain ⟨b, h⟩ := le_pre (n := 4) hv.2 hw.2 h
  exact body_pre a b h

theorem length_bytesOf {n : Nat} (y : Fin n → Fin 256) : (bytesOf y).length = n := by simp [bytesOf]
theorem bytesOf_inj {n : Nat} {y z : Fin n → Fin 256} (h : bytesOf y = bytesOf z) : y = z := funext fun i =>
  Fin.ext (List.map_inj_left.1 h i (List.mem_finRange i))
theorem y_pre {n : Nat} {y z : Fin n → Fin 256} {r r' : Bytes} (h : bytesOf y ++ r = bytesOf z ++ r') : y = z ∧ r = r' :=
  have x := List.append_inj h (by rw [length_bytesOf, length_bytesOf])
  ⟨bytesOf_inj x.1, x.2⟩
theorem flatY_inj {a b : List Y} (h : flatY a = flatY b) : a = b :=
  flat_inj (Ok := fun _ => True) (n := 64) (by decide) (fun _ _ => length_bytesOf _) (fun _ _ _ _ => bytesOf_inj) (fun _ _ => trivial)
    (fun _ _ => trivial) h
theorem length_flatY (a : List Y) : (flatY a).length = 64 * a.length := length_flat fun _ _ => length_bytesOf _
theorem octs_pre {n : Nat} {a b r r' : Bytes} (ha : Octs n a) (hb : Octs n b) (h : a ++ r = b ++ r') : a = b ∧ r = r' :=
  List.append_inj h (ha.1.trans hb.1.symm)

/-- A table of the entries that differ from z. -/
theorem table_pre {β : Type} {enc : β → Bytes} {Ok ne : β → Prop} (h : Pre enc Ok) {z : β} (hz : ∀ x, ¬ ne x → x = z)
    {e e' : Place → β} {l l' : List Place} (hl : ∀ j, j ∈ l ↔ ne (e j)) (hl' : ∀ j, j ∈ l' ↔ ne (e' j)) (n : l.length ≤ 256)
    (n' : l'.length ≤ 256) (o : ∀ j, ne (e j) → Ok (e j)) (o' : ∀ j, ne (e' j) → Ok (e' j)) {r r' : Bytes}
    (x : le 2 l.length ++ l.flatMap (fun j => j.val :: enc (e j)) ++ r = le 2 l'.length ++ l'.flatMap (fun j => j.val :: enc (e' j)) ++ r') :
    e = e' ∧ r = r' := by
  rw [List.append_assoc, List.append_assoc] at x
  obtain ⟨a, x⟩ := le_pre (n := 2) (by omega) (by omega) x
  have P : Pre (fun y : Place × β => y.1.val :: enc y.2) fun y => Ok y.2 := fun ⟨j, u⟩ ⟨j', u'⟩ _ _ hu hu' y => by
    obtain ⟨y1, y2⟩ := List.cons.inj y
    have y3 := h _ _ _ _ hu hu' y2
    exact ⟨Prod.ext (Fin.ext y1) y3.1, y3.2⟩
  have m := P.flat (l := l.map fun j => (j, e j)) (l' := l'.map fun j => (j, e' j)) (r := r) (r' := r') (by simpa using a)
    (fun y hy => by obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy; exact o j ((hl j).1 hj))
    (fun y hy => by obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy; exact o' j ((hl' j).1 hj))
    (by rw [List.flatMap_map, List.flatMap_map]; exact x)
  refine ⟨funext fun j => ?_, m.2⟩
  by_cases c : ne (e j)
  · have : (j, e j) ∈ l'.map fun j => (j, e' j) := m.1 ▸ List.mem_map.2 ⟨j, (hl j).2 c, rfl⟩
    obtain ⟨k, -, hk⟩ := List.mem_map.1 this
    replace hk := Prod.mk.inj hk; obtain ⟨rfl, hk⟩ := hk
    exact hk.symm
  · by_cases c' : ne (e' j)
    · have : (j, e' j) ∈ l.map fun j => (j, e j) := m.1 ▸ List.mem_map.2 ⟨j, (hl' j).2 c', rfl⟩
      obtain ⟨k, -, hk⟩ := List.mem_map.1 this
      replace hk := Prod.mk.inj hk; obtain ⟨rfl, hk⟩ := hk
      exact hk
    · rw [hz _ c, hz _ c']
theorem filter_ids (p : Place → Bool) : (ids.filter p).length ≤ 256 :=
  Nat.le_trans (List.length_filter_le ..) (by simp [ids])
theorem encE_pre : Pre encE fun e => ∀ j, VecOk (e j) := fun e e' _ _ h h' x =>
  table_pre (ne := fun v => v.p ≠ [] ∨ v.q ≠ []) (z := .nil) encV_pre
    (fun ⟨p, q⟩ hv => by simp only [not_or, Decidable.not_not] at hv; obtain ⟨rfl, rfl⟩ := hv; rfl)
    (fun j => by simp [ids]) (fun j => by simp [ids]) (filter_ids _) (filter_ids _) (fun j _ => h j) (fun j _ => h' j) x
theorem encT_pre : Pre encT fun t => ∀ j, t j = [] ∨ Octs 32 (t j) := fun t t' _ _ h h' x =>
  table_pre (enc := id) (Ok := Octs 32) (ne := (· ≠ [])) (z := []) (fun _ _ _ _ => octs_pre) (fun _ hv => Decidable.not_not.1 hv)
    (fun j => by simp [ids]) (fun j => by simp [ids]) (filter_ids _) (filter_ids _) (fun j c => (h j).resolve_left c)
    (fun j c => (h' j).resolve_left c) x
end Threshold.Moulin
