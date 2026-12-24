import Refine.StatelessKeygen.Statement.Coordinator
import Refine.StatelessKeygen.Proof.RoundTrip
/-! # A party reads in a request no other certificate than the one written -/
noncomputable section
namespace Refine.StatelessKeygen.Trip
open Common Rust
variable {α β : Type}

/-- Each value that p gives has P. -/
def Yields (p : Reads α) (P : α → Prop) : Prop := ∀ x y, p x = some y → P y.1
theorem bind_some {p : Reads α} {f : α → Reads β} {x y} (h : (p >>= f) x = some y) : ∃ a z, p x = some (a, z) ∧ f a z = some y := by
  obtain ⟨⟨a, z⟩, e, g⟩ := Option.bind_eq_some_iff.1 (show (p x).bind _ = _ from h)
  exact ⟨a, z, e, g⟩
theorem Yields.pure {P : α → Prop} {a : α} (h : P a) : Yields (pure a) P := fun _ _ e => by cases e; exact h
theorem Yields.bind {p : Reads α} {f : α → Reads β} {P : β → Prop} (h : ∀ a, Yields (f a) P) : Yields (p >>= f) P :=
  fun _ _ e => let ⟨a, z, _, g⟩ := bind_some e; h a z _ g
theorem Yields.map {p : Reads α} {f : α → β} {P : β → Prop} (h : ∀ a, P (f a)) : Yields (f <$> p) P :=
  Yields.bind (p := p) (f := fun a => Pure.pure (f a)) fun a => .pure (h a)
theorem Yields.refuse {P : α → Prop} : Yields refuse P := fun _ _ e => by cases e

/-- A step of the kind commit has the sizes that its reader takes. -/
def Plain (s : Step) : Prop := ∀ c o w, s = .commit c o w → s.Whole
theorem step_certificate {s t : Step} (h : Plain s) {x : Bytes} (e : Step.read s.bytes = some (t, x)) :
    t.certificate = s.certificate := by
  have other (k : ℕ) (hk : k < 256) (n : k ≠ 4) (z : Bytes) (e : Step.read (n1 k ++ z) = some (t, x)) : t.certificate = none := by
    rw [Step.read, bind_ok (byte_ok hk z)] at e
    refine (?_ : Yields _ (·.certificate = none)) _ _ e
    split
    any_goals exact absurd rfl n
    all_goals repeat' first | exact Yields.refuse | exact .pure rfl | exact .map fun _ => rfl | refine .bind fun _ => ?_ | split
  cases s
  case commit =>
    have := roundTrips_hold.step _ (h _ _ _ rfl) []
    rw [List.append_nil, e] at this
    cases this; rfl
  all_goals
    simp only [Step.bytes, List.append_assoc] at e
    first | exact other _ (by norm_num) (by norm_num) _ e | exact other _ (by norm_num) (by norm_num) [] (by simpa using e)
theorem all_some {p : Reads α} {x a} (h : p.all x = some a) : p x = some (a, []) := by
  obtain ⟨⟨b, z⟩, e, g⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at g
  split_ifs at g with c
  cases g; rw [e, c]
theorem take_some {n x a z} (h : take n x = some (a, z)) : x = a ++ z ∧ a.length = n := by
  unfold take at h
  split_ifs at h with c
  cases h; simp [c]
theorem must_some {P : Prop} {x a z} (h : must P x = some (a, z)) : P ∧ z = x := by
  unfold must at h
  split_ifs at h with c
  cases h; exact ⟨c, rfl⟩
theorem num_some {x n z} (h : num x = some (n, z)) : ∃ a, x = a ++ z ∧ a.length = 4 ∧ n = number a := by
  obtain ⟨a, y, e, g⟩ := bind_some (f := fun a => Pure.pure (number a)) h
  cases g; exact ⟨a, (take_some e).1, (take_some e).2, rfl⟩
/-- A step of Whole: four bytes of length, and a string of at most 2^18 bytes that is read whole. -/
theorem stepAt_some {n k x t z} (h : stepAt n k x = some (t, z)) :
    ∃ a b, x = a ++ (b ++ z) ∧ a.length = 4 ∧ b.length = number a ∧ b.length ≤ 2 ^ 18 ∧ Step.read b = some (t, []) := by
  obtain ⟨b, y, e, g⟩ := bind_some h
  obtain ⟨_, y', m, g1⟩ := bind_some g
  obtain rfl := (must_some m).2
  obtain ⟨u, r, g2⟩ := Option.map_eq_some_iff.1 g1
  cases g2
  obtain ⟨l, y1, e1, e2⟩ := bind_some e
  obtain ⟨_, y2, m2, e3⟩ := bind_some e2
  obtain ⟨c, rfl⟩ := must_some m2
  obtain ⟨a, rfl, la, rfl⟩ := num_some e1
  obtain ⟨rfl, lb⟩ := take_some e3
  exact ⟨a, b, rfl, la, lb, lb ▸ c, all_some r⟩
theorem steps_short {n} : ∀ (ks : List ℕ) {x m}, ks.mapM (stepAt n) x = some (m, []) → x.length ≤ ks.length * (2 ^ 18 + 4)
  | [], _, _, h => by cases h; simp
  | k :: ks, x, m, h => by
    rw [List.mapM_cons] at h
    obtain ⟨t, z, e, h⟩ := bind_some h
    obtain ⟨u, y, g, h⟩ := bind_some h
    cases h
    obtain ⟨a, b, rfl, la, -, lb, -⟩ := stepAt_some e
    have := steps_short ks g
    simp only [List.length_append, List.length_cons, Nat.succ_mul]; omega
theorem steps_certificates {n} : ∀ (l : List Step) (ks : List ℕ) {m}, ks.length = l.length → (∀ s ∈ l, Plain s) →
    (l.flatMap (str4 ·.bytes)).length < 2 ^ 32 → ks.mapM (stepAt n) (l.flatMap (str4 ·.bytes)) = some (m, []) →
    m.flatMap (·.certificate.toList) = l.flatMap (·.certificate.toList)
  | [], [], _, _, _, _, h => by cases h; rfl
  | s :: l, k :: ks, m, hk, hp, hl, h => by
    rw [List.mapM_cons] at h
    obtain ⟨t, z, e, h⟩ := bind_some h
    obtain ⟨u, y, g, h⟩ := bind_some h
    cases h
    obtain ⟨a, b, ex, la, lb, -, r⟩ := stepAt_some e
    simp only [List.flatMap_cons, str4, List.append_assoc, List.length_append] at ex hl
    obtain ⟨rfl, ey⟩ := List.append_inj ex (by rw [la, le_length])
    rw [number_le' (by omega)] at lb
    obtain ⟨rfl, rfl⟩ := List.append_inj ey lb.symm
    rw [List.flatMap_cons, List.flatMap_cons, step_certificate (hp s (by simp)) r,
      steps_certificates l ks (by simpa using hk) (fun s h => hp s (by simp [h])) (by simp only [str4]; omega) g]
theorem step_kind (s : Step) : s.bytes.head? ≠ some 15 ∧ s.bytes.head? ≠ some 16 := by
  cases s <;> simp [Step.bytes, le] <;> decide
/-- The shape of a request under which its certificates are read as written. -/
def Framed : Request → Prop
  | .one s => Plain s
  | .on v s => v.length = 64 ∧ Plain s
  | .whole l => l.length ≤ 7 ∧ ∀ s ∈ l, Plain s
theorem read_certificates {r t : Request} (h : Framed r) (e : Request.bare r.bytes = some t) :
    t.certificates = r.certificates := by
  unfold Request.bare at e
  cases r with
  | one s =>
    rw [Request.bytes, if_neg (step_kind s).1, if_neg (step_kind s).2] at e
    obtain ⟨u, g, rfl⟩ := Option.map_eq_some_iff.1 e
    simp only [Request.certificates, step_certificate h (all_some g)]
  | on v s =>
    rw [Request.bytes, if_pos (by rfl), show (n1 15 ++ v ++ s.bytes).tail = v ++ s.bytes from rfl] at e
    obtain ⟨u, g, rfl⟩ := Option.map_eq_some_iff.1 e
    have g := all_some g
    rw [both, bind_ok (take_ok h.1 _)] at g
    obtain ⟨a, z, g1, p⟩ := bind_some g
    cases p
    simp only [Request.certificates, step_certificate h.2 g1]
  | whole l =>
    rw [Request.bytes, if_neg (by simp [le]), if_pos (by rfl),
      show (n1 16 ++ counted (str4 ·.bytes) l).tail = n1 l.length ++ l.flatMap (str4 ·.bytes) from rfl] at e
    obtain ⟨u, g, rfl⟩ := Option.map_eq_some_iff.1 e
    have g := all_some g
    rw [bind_ok (byte_ok (by have := h.1; omega) _)] at g
    obtain ⟨_, z, m, g1⟩ := bind_some g
    obtain rfl := (must_some m).2
    have := steps_short _ g1
    have := h.1
    exact steps_certificates l _ (by simp) h.2 (by rw [List.length_range] at *; nlinarith) g1

end Refine.StatelessKeygen.Trip
