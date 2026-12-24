import Refine.GyreHelped.Proof.Links
/-! # Each encoding that is read back is injective -/
noncomputable section
namespace Refine.GyreHelped.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

open Function

theorem flatMap_inj {α : Type} {f : α → Bytes} {n : ℕ} (hf : Injective f) (hl : ∀ x, (f x).length = n) {x y : List α} {a b : Bytes}
    (h : x.length = y.length) (e : x.flatMap f ++ a = y.flatMap f ++ b) : x = y ∧ a = b := by
  induction x generalizing y with
  | nil => cases y with
    | nil => exact ⟨rfl, e⟩
    | cons => simp at h
  | cons u x ih => cases y with
    | nil => simp at h
    | cons v y =>
      rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc] at e
      obtain ⟨e1, e2⟩ := List.append_inj e ((hl u).trans (hl v).symm)
      obtain ⟨e3, e4⟩ := ih (by simpa using h) e2
      exact ⟨by rw [hf e1, e3], e4⟩
theorem flatMap_ofFn_inj {α : Type} {f : α → Bytes} {n k : ℕ} (hf : Injective f) (hl : ∀ x, (f x).length = n) :
    Injective fun x : Fin k → α => (ofFn x).flatMap f := fun x y e =>
  List.ofFn_injective (flatMap_inj hf hl (a := []) (b := []) (by simp) (by simpa using e)).1
theorem flatMap_ofFn_length {α : Type} {f : α → Bytes} {n k : ℕ} (hl : ∀ x, (f x).length = n) (x : Fin k → α) :
    ((ofFn x).flatMap f).length = k * n := by
  rw [List.length_flatMap, List.map_ofFn, List.sum_ofFn]
  simp [hl]
theorem wire_ofFn_inj {n : ℕ} (hn : n < 2 ^ 32) {x y : Fin n → Fq} {a b : Bytes} (h : wire (ofFn x) ++ a = wire (ofFn y) ++ b) :
    x = y ∧ a = b := by
  obtain ⟨h1, h2⟩ := wire_append_inj (by rwa [Small, List.length_ofFn]) (by rwa [Small, List.length_ofFn]) h
  exact ⟨List.ofFn_injective h1, h2⟩

theorem values_injective {n : ℕ} (hn : n < 2 ^ 32) : Injective fun v : Fin n → Fq => wire (ofFn v) := fun _ _ e =>
  (wire_ofFn_inj hn (a := []) (b := []) (by simpa only [List.append_nil] using e)).1
theorem request1_injective : Injective request1 := by
  rintro ⟨n, m⟩ ⟨n', m'⟩ e
  simp only [request1, List.append_assoc] at e
  obtain ⟨e1, e2⟩ := Name.bytes_append_inj e
  exact Prod.ext e1 (List.append_inj e2 (by simp)).2
theorem request2_injective : Injective request2 := by
  rintro ⟨n, m⟩ ⟨n', m'⟩ e
  obtain ⟨e1, e2⟩ := Name.bytes_append_inj e
  exact Prod.ext e1 (values_injective (by norm_num) e2)
theorem request3_injective : Injective request3 := by
  rintro ⟨n, u, v⟩ ⟨n', u', v'⟩ e
  simp only [request3, List.append_assoc] at e
  obtain ⟨e1, e2⟩ := Name.bytes_append_inj e
  obtain ⟨e3, e4⟩ := wire_ofFn_inj (n := 5 * 256) (by norm_num) e2
  exact Prod.ext e1 (Prod.ext e3 (values_injective (n := 6 * 256) (by norm_num) e4))
theorem flatten_inj {x y : List Bytes} {a b : Bytes} {n : ℕ} (hx : ∀ s ∈ x, s.length = n) (hy : ∀ s ∈ y, s.length = n)
    (h : x.length = y.length) (e : x.flatten ++ a = y.flatten ++ b) : x = y ∧ a = b := by
  induction x generalizing y with
  | nil => cases y with
    | nil => exact ⟨rfl, e⟩
    | cons => simp at h
  | cons u x ih => cases y with
    | nil => simp at h
    | cons v y =>
      rw [List.flatten_cons, List.flatten_cons, List.append_assoc, List.append_assoc] at e
      obtain ⟨e1, e2⟩ := List.append_inj e ((hx u (by simp)).trans (hy v (by simp)).symm)
      obtain ⟨e3, e4⟩ := ih (fun s hs => hx s (by simp [hs])) (fun s hs => hy s (by simp [hs])) (by simpa using h) e2
      exact ⟨by rw [e1, e3], e4⟩
theorem request_append_inj {r r' : Request} {a b : Bytes} (h : r.Fits) (h' : r'.Fits) (e : r.bytes ++ a = r'.bytes ++ b) :
    r = r' ∧ a = b := by
  obtain ⟨g, s, n, l, d⟩ := r
  obtain ⟨g', s', n', l', d'⟩ := r'
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := h'
  dsimp only at *
  simp only [Request.bytes, List.append_assoc] at e
  obtain ⟨a1, e1⟩ := wire_append_inj (by unfold Small; omega) (by unfold Small; omega) e
  obtain ⟨a2, e2⟩ := wire_append_inj (by unfold Small; omega) (by unfold Small; omega) e1
  obtain ⟨a3, e3⟩ := flatten_inj h6 k6 (by rw [h5, k5, a2]) e2
  obtain ⟨a4, e4⟩ := le4_append_inj (by omega) (by omega) e3
  obtain ⟨a5, e5⟩ := wire_append_inj (by unfold Small; omega) (by unfold Small; omega) e4
  exact ⟨by rw [a1, a2, a3, a4, a5], e5⟩
theorem request_injective : Injective fun r : {r : Request // r.Fits} => r.1.bytes := fun x y e =>
  Subtype.ext (request_append_inj x.2 y.2 (a := []) (b := []) (by simpa using e)).1
theorem take_injective (k : ℕ) : Injective (takeBytes k) := by
  rintro ⟨⟨r, i, s, m⟩, h1, h2, h3, h4⟩ ⟨⟨r', i', s', m'⟩, k1, k2, k3, k4⟩ e
  simp only [takeBytes, List.append_assoc] at e
  dsimp only at h1 h2 h3 h4 k1 k2 k3 k4
  obtain ⟨a1, e1⟩ := request_append_inj h1 k1 e
  obtain ⟨a2, e2⟩ := List.append_inj e1 (h2.trans k2.symm)
  obtain ⟨a3, a4⟩ := List.append_inj e2 (by rw [h3, k3, a1])
  exact Subtype.ext (Prod.ext a1 (Prod.ext a2 (Prod.ext a3 a4)))
theorem lane_injective : Injective Lane.bytes := by
  rintro ⟨v, d⟩ ⟨v', d'⟩ e
  obtain ⟨e1, e2⟩ := List.cons.inj e
  have two : Injective fun x : Fin 1024 => le 2 x.val := fun x y e =>
    Fin.ext (le_inj (x.2.trans (by norm_num)) (y.2.trans (by norm_num)) e)
  obtain rfl : d = d' := flatMap_ofFn_inj two (fun _ => le_length _ _) e2
  cases v <;> cases v' <;> first | rfl | simp at e1
theorem lane_length (l : Lane) : l.bytes.length = 3073 := by
  rw [Lane.bytes, List.length_cons, flatMap_ofFn_length fun _ => le_length _ _]
theorem shown_injective (g k : ℕ) : Injective (shownBytes (g := g) (k := k)) :=
  flatMap_ofFn_inj (flatMap_ofFn_inj lane_injective lane_length) (flatMap_ofFn_length lane_length)
theorem reply_injective {n : ℕ} (hn : n < 2 ^ 32) (t : ℕ) : Injective (replyBytes n t) := by
  rintro ⟨v, m⟩ ⟨v', m'⟩ e
  obtain ⟨e1, e2⟩ := wire_ofFn_inj hn e
  exact Prod.ext e1 (flatMap_ofFn_inj List.ofFn_injective (fun _ => List.length_ofFn) e2)

/-- All encodings that the specification reads back. -/
theorem encodings : Injective request1 ∧ Injective request2 ∧ Injective request3 ∧
    (Injective fun r : {r : Request // r.Fits} => r.1.bytes) ∧ (∀ k, Injective (takeBytes k)) ∧
    (∀ g k, Injective (shownBytes (g := g) (k := k))) ∧
    ∀ n < 2 ^ 32, (Injective fun v : Fin n → Fq => wire (ofFn v)) ∧ ∀ t, Injective (replyBytes n t) :=
  ⟨request1_injective, request2_injective, request3_injective, request_injective, take_injective, shown_injective,
    fun _ hn => ⟨values_injective hn, reply_injective hn⟩⟩
end Refine.GyreHelped.Witness
