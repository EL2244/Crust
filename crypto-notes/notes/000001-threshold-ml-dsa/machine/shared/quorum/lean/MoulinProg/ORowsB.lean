import MoulinProg.OForm0
import MoulinProg.ORowCode
/-! One part, from key polynomials and corrections. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

/-- For place j of phase number n: b holds the values of the peers' key polynomials and then the own points, a holds the corrections. -/
structure RowsLaid (G : PartySlot) (z : Sec) (n j : Nat) (a b : Vec) : Prop where
  far : ∀ u k e, G.peers[u]? = some k → e < 20 → rd b (60 * u + (20 * j + e)) = (farAt z n k (20 * j + e)).val
  own : ∀ e, e < 10 → rd b (60 * G.peers.length + (20 * j + e)) = (curve G z n G.f (20 * j + e) G.i).val ∧
    rd b (60 * G.peers.length + (20 * j + 10 + e)) = (curve G z n (2 * G.f) (20 * j + 10 + e) G.i).val
  rest : ∀ u k e, G.peers[u]? = some k → e < 10 →
    (G.f ≤ u → rd a (60 * (u + 1) + (20 * j + e)) = (curve G z n G.f (20 * j + e) k - ownAt z n k (20 * j + e)).val) ∧
    (2 * G.f ≤ u → rd a (60 * (u + 1) + (20 * j + 10 + e)) = (curve G z n (2 * G.f) (20 * j + 10 + e) k - ownAt z n k (20 * j + 10 + e)).val)
/-- The values l stand from place o on. -/
def Vals (a : Vec) (o : Nat) (l : List FP) : Prop := ∀ k, k < l.length → rd a (o + k) = (l.getD k 0).val
theorem Vals.append {a : Vec} {o y : Nat} {l m : List FP} (h : Vals a o l) (g : Vals a y m) (e : y = o + l.length) : Vals a o (l ++ m) := fun k hk => by
  rw [List.length_append] at hk
  rw [List.getD_eq_getElem?_getD]
  by_cases c : k < l.length
  · rw [List.getElem?_append_left c, ← List.getD_eq_getElem?_getD]; exact h k c
  · rw [List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD, ← g _ (by omega), show y + (k - l.length) = o + k by omega]
theorem Vals.of_tab {a : Vec} {o n : Nat} {F : Nat → FP} (h : ∀ e, e < n → rd a (o + e) = (F e).val) : Vals a o (tab n F) := fun k hk => by
  rw [tab_len] at hk
  rw [h k hk, tab, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; rfl
theorem Vals.rows {α : Type} {a : Vec} {F : α → Nat → FP} : ∀ (L : List α) (o : Nat),
    (∀ u k e, L[u]? = some k → e < 10 → rd a (o + (10 * u + e)) = (F k e).val) → Vals a o (L.flatMap fun k => tab 10 (F k))
  | [], _, _ => fun _ hk => absurd hk (Nat.not_lt_zero _)
  | x :: L, o, h => by
    rw [List.flatMap_cons]
    refine (Vals.of_tab fun e he => ?_).append (Vals.rows L (o + 10) fun u k e hu he => ?_) (by rw [tab_len])
    · rw [← h 0 x e rfl he, show o + (10 * 0 + e) = o + e by omega]
    · rw [← h (u + 1) k e hu he, show o + 10 + (10 * u + e) = o + (10 * (u + 1) + e) by omega]
theorem length_tens {α : Type} (F : α → Nat → FP) (L : List α) : (L.flatMap fun k => tab 10 (F k)).length = 10 * L.length :=
  length_rows _ 10 (fun _ => tab_len ..) L
theorem length_part {G : PartySlot} (h : 2 * G.f ≤ G.peers.length) (z : Sec) (n j : Nat) (y : FP) :
    (partAt G z n j y).length = 11 + 30 * (G.peers.length - G.f) := by
  simp only [partAt, rests, List.length_append, List.length_cons, length_tens, tab_len, List.length_drop]
  omega
theorem alg_term {R : Type} [Lean.Grind.Field R] {m b y c : R} (hc : c ≠ 0) (h : m * c = b * (c * y)) : m = b * y := by grind
theorem part_spec {G : PartySlot} {w : Sec} {v a b : Vec} {n g f j : Nat} {y : FP} (h : RowsLaid G w n j a b) (hv : v.size = 3791)
    (ha : a.size = 7680 ∧ Bnd a 16291530649) (hb : b.size = 7680 ∧ Bnd b 16291530649) (hg : g = G.peers.length ∧ f = G.f)
    (hf : 1 ≤ f ∧ 2 * f ≤ g ∧ g ≤ 127) (hj : j < 3) : j_part.Does O [y.val, g, f, j] [v, a, b] fun _ out => (out 0).size = 3791 ∧
      ∀ k, k < 11 + 30 * (g - f) → rd (out 0) k = ((partAt G w n j y).getD k 0).val := by
  obtain ⟨sa, ba⟩ := ha
  obtain ⟨sb, bb⟩ := hb
  obtain ⟨f1, f2, f3⟩ := hf
  obtain ⟨eg, ef⟩ := hg
  have ly : y.val < 16291530649 := val_lt y
  vc_start
  vc_call j_up.spec O (p := Fields.P) _ Md.P ly
  have up := h_j_up
  rw [nat_val] at up
  vc_step 1
  vc_for rd v 0 = y.val ∧ ∀ s, s < t → rd v (1 + s) =
    ((nat (rd b (60 * (s / 10) + 20 * j + s % 10)) : FP) * y + nat (rd b (60 * (s / 10) + 20 * j + s % 10 + 10))).val
  · exact ⟨rd_wr_same (by omega), fun s hs => by omega⟩
  · vc_step 1
    vc_call j_montp.spec O _ _ (Nat.lt_trans (bb z) (by decide)) up.1
    have m1 := h_j_montp
    vc_call j_add.spec O (p := Fields.P) _ _ Md.P m1.1 (bb (z + 10))
    have m2 := h_j_add
    vc
    refine ⟨(rd_wr_ne (by omega)).trans inv.1, fun s hs => ?_⟩
    by_cases q : s = t
    · have m3 := m1.2
      rw [up.2] at m3
      rw [q, rd_wr_same (by omega), ← hz, ← val_nat m2.1, m2.2, alg_term (sc_ne Md.P) m3]
    · rw [rd_wr_ne (by omega)]; exact inv.2 s (by omega)
  obtain ⟨A0, A1⟩ := inv
  vc_for (∀ k, k < 11 + 10 * g → rd v k = rd v₀ k) ∧ ∀ s, s < t → rd v (11 + 10 * g + s) = rd a (60 * (f + 1 + s / 10) + 20 * j + s % 10)
  · exact ⟨fun _ _ => rfl, fun s hs => by omega⟩
  · vc
    refine ⟨fun k hk => (rd_wr_ne (by omega)).trans (inv.1 k hk), fun s hs => ?_⟩
    by_cases q : s = t
    · rw [q, rd_wr_same (by omega)]
    · rw [rd_wr_ne (by omega)]; exact inv.2 s (by omega)
  obtain ⟨B0, B1⟩ := inv
  vc_for (∀ k, k < 11 + 10 * (2 * g - f) → rd v k = rd v₀ k) ∧
    ∀ s, s < t → rd v (11 + 10 * (2 * g - f) + s) = rd a (60 * (2 * f + 1 + s / 10) + 20 * j + 10 + s % 10)
  · exact ⟨fun _ _ => rfl, fun s hs => by omega⟩
  · vc
    refine ⟨fun k hk => (rd_wr_ne (by omega)).trans (inv.1 k hk), fun s hs => ?_⟩
    by_cases q : s = t
    · rw [q, rd_wr_same (by omega)]
    · rw [rd_wr_ne (by omega)]; exact inv.2 s (by omega)
  obtain ⟨C0, C1⟩ := inv
  vc
  have tm : ∀ u e, u ≤ g → e < 10 → rd v (1 + (10 * u + e)) =
      ((nat (rd b (60 * u + (20 * j + e))) : FP) * y + nat (rd b (60 * u + (20 * j + 10 + e)))).val := fun u e hu he => by
    rw [C0 _ (by omega), B0 _ (by omega), A1 _ (by omega), show 60 * ((10 * u + e) / 10) + 20 * j + (10 * u + e) % 10 = 60 * u + (20 * j + e) by omega,
      show 60 * u + (20 * j + e) + 10 = 60 * u + (20 * j + 10 + e) by omega]
  have lt : ∀ {d u k}, (G.peers.drop d)[u]? = some k → G.peers[d + u]? = some k ∧ d + u < g := fun q => by
    rw [List.getElem?_drop] at q
    exact ⟨q, eg ▸ (List.getElem?_eq_some_iff.1 q).1⟩
  have all : Vals v 0 (partAt G w n j y) := by
    refine Vals.append (y := 11 + 10 * (2 * g - f)) (Vals.append (y := 11 + 10 * g) (Vals.append (y := 1 + 10 * g)
      (Vals.append (l := [y]) (y := 1) (fun k hk => ?_) (Vals.rows _ _ fun u k e hu he => ?_) rfl) (Vals.of_tab fun e he => ?_) ?_)
      (Vals.rows _ _ fun u k e hu he => ?_) ?_) (Vals.rows _ _ fun u k e hu he => ?_) ?_
    · obtain rfl : k = 0 := by simpa using hk
      rw [C0 _ (by omega), B0 _ (by omega)]; exact A0
    · have l := (lt (d := 0) hu).2
      have q := h.far u k (10 + e) hu (by omega)
      rw [← Nat.add_assoc (20 * j)] at q
      rw [tm u e (by omega) he, h.far u k e hu (by omega), q, nat_val, nat_val]
    · have q := h.own e he
      rw [← eg] at q
      rw [Nat.add_assoc, tm g e (Nat.le_refl _) he, q.1, q.2, nat_val, nat_val]
    · simp only [List.length_append, List.length_cons, List.length_nil, length_tens]; omega
    · obtain ⟨q, l⟩ := lt hu
      rw [C0 _ (by omega), B1 _ (by omega), ← (h.rest _ k e q he).1 (by omega)]; congr 1; omega
    · simp only [List.length_append, List.length_cons, List.length_nil, length_tens, tab_len]; omega
    · obtain ⟨q, l⟩ := lt hu
      rw [C1 _ (by omega), ← (h.rest _ k e q he).2 (by omega)]; congr 1; omega
    · simp only [rests, List.length_append, List.length_cons, List.length_nil, length_tens, tab_len, List.length_drop]; omega
  refine ⟨sz_v, fun k hk => ?_⟩
  have := all k (by rw [length_part (by omega)]; omega)
  rwa [Nat.zero_add] at this
end Threshold.JPf
