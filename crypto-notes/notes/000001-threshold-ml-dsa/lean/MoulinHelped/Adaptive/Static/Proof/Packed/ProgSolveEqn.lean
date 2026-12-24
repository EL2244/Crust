-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.ProgSolveEqn`.
import MoulinHelped.Adaptive.Static.Proof.Packed.ProgPlan
import MoulinHelped.Adaptive.Static.Proof.Packed.ProgSolvePlace
open Moulin
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Prog.Solve
open Classical Finset Moulin.Proof
variable {G : Setup} (t : Task G) (γ : ℕ → Broadcast G)

inductive Eqn | mask (n j s : ℕ) | mix (p s : ℕ) | cx (p s : ℕ) | tie (j s : ℕ) | u (n : ℕ)
def Eqn.Valid : Eqn → Prop
  | mask n j s => n ∈ Icc 4 10 ∧ j < zeroed t n ∧ s < t.slots
  | mix p s | cx p s => p < polysPerVector t ∧ s < t.slots
  | tie j s => j < 242 * attemptGroups t ∧ s < t.slots
  | u n => n < 256 * t.attempts
def Eqn.cell : Eqn → Bool × ℕ
  | mask n j s => (false, t.slots * (rest t false + (start t n + j)) + s)
  | mix p s => (false, t.slots * mixAt t p + s)
  | cx p s => (true, tieAt t (tiedOf t (γ 3) 6 p) s)
  | tie j s => (true, tieAt t (11 * polysPerUnit t * t.candidates + j) s)
  | u n => (true, rest t true + (2816 + n))
def Eqn.rank : Eqn → ℕ | mask n .. => n | mix .. => 5 | cx .. => 6 | tie .. => 11 | u _ => 7
def Eqn.value : Eqn → Dealt → Fp
  | mask n j s, v => truthAt t v n j s - given t false n (if n = 5 then polysPerVector t + j else j) (atSlot t v s)
  | mix p s, v => Packed.mix (fun e => leadAt t γ v 5 (p - p % polysPerUnit t + e % polysPerUnit t) (e / polysPerUnit t)) (polysPerUnit t * s + p % polysPerUnit t) -
      given t false 5 p (atSlot t v s)
  | cx p s, v => leadAt t γ v 6 p s - given t true 6 (t.slots * p + s) v
  | tie j s, v => truthAt t v 11 (2 * attemptGroups t + j) s - (got t γ s (2 * attemptGroups t + j)).1
  | u n, v => ((crossRelations t (γ 3))[n]?.elim 0 fun x => (x.1.map fun p => p.1 v * p.2 v).sum) - ((γ 7).sum n).1
variable {t γ} (hz : Sized t) (h3 : Test t γ 3)

theorem audit_of (h3 : Test t γ 3) : #(γ 3).audited = t.audits ∧ (γ 3).audited ⊆ range t.candidates := h3
include hz h3
theorem Eqn.cell_inj (x y : Eqn) (hx : x.Valid t) (hy : y.Valid t) (e : x.cell t γ = y.cell t γ) : x = y := by
  have ha := audit_of h3
  rcases x with ⟨n, j, s⟩ | ⟨p, s⟩ | ⟨p, s⟩ | ⟨j, s⟩ | n <;> rcases y with ⟨n', j', s'⟩ | ⟨p', s'⟩ | ⟨p', s'⟩ | ⟨j', s'⟩ | n' <;>
    simp only [Eqn.cell, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and] at e
  · obtain ⟨e1, rfl⟩ := radix_inj hx.2.2 hy.2.2 e
    obtain ⟨rfl, rfl⟩ := mask_inj hx.1 hx.2.1 hy.1 hy.2.1 (by omega)
    rfl
  · have := (radix_inj hx.2.2 hy.2 e).1; have := mixAt_lt hz hy.1; omega
  · have := (radix_inj hx.2 hy.2.2 e).1; have := mixAt_lt hz hx.1; omega
  · obtain ⟨e1, rfl⟩ := radix_inj hx.2 hy.2 e
    rw [mixAt_inj hz e1]
  · obtain ⟨e1, rfl⟩ := tieAt_inj hz hx.2 hy.2 e
    rw [cx_inj hz ha hx.1 hy.1 e1]
  · have := (tieAt_inj hz hx.2 hy.2 e).1; have := cx_lt hz ha hx.1; omega
  · have := tieAt_lt hz ((cx_lt hz ha hx.1).trans_le (Nat.le_add_right _ _)) hx.2; omega
  · have := (tieAt_inj hz hx.2 hy.2 e).1; have := cx_lt hz ha hy.1; omega
  · obtain ⟨e1, rfl⟩ := tieAt_inj hz hx.2 hy.2 e
    rw [show j = j' by omega]
  · have := tieAt_lt hz (Nat.add_lt_add_left hx.1 _) hx.2; omega
  · have := tieAt_lt hz ((cx_lt hz ha hy.1).trans_le (Nat.le_add_right _ _)) hy.2; omega
  · have := tieAt_lt hz (Nat.add_lt_add_left hy.1 _) hy.2; omega
  · rw [show n = n' by omega]
theorem Eqn.free (x : Eqn) (hx : x.Valid t) : Free t (γ 3) (x.cell t γ).1 (x.cell t γ).2 ∧
    (x.cell t γ).2 < if (x.cell t γ).1 then (count t true).1 else t.slots * (count t false).1 := by
  have ha := audit_of h3
  have ct := count_true (t := t)
  have cf := count_false (t := t)
  rcases x with ⟨n, j, s⟩ | ⟨p, s⟩ | ⟨p, s⟩ | ⟨j, s⟩ | n
  · have m := mask_lt hx.1 hx.2.1
    refine ⟨?_, radix_lt hx.2.2 (by omega)⟩
    simp only [Free, Eqn.cell, Bool.false_eq_true, if_false, radix_div hx.2.2, top]
    exact .inr ⟨by omega, by omega, fun h => by omega⟩
  · have m := mixAt_lt hz hx.1
    refine ⟨?_, radix_lt hx.2 (by omega)⟩
    simp only [Free, Eqn.cell, Bool.false_eq_true, if_false, radix_div hx.2]
    exact .inl ⟨p, hx.1, rfl⟩
  · have := tieAt_lt hz ((cx_lt hz ha hx.1).trans_le (Nat.le_add_right _ _)) hx.2
    exact ⟨.inl ⟨p, hx.1, s, hx.2, rfl⟩, show tieAt _ _ _ < (count t true).1 by omega⟩
  · have := tieAt_lt hz (Nat.add_lt_add_left hx.1 _) hx.2
    exact ⟨.inr (.inl ⟨j, hx.1, s, hx.2, rfl⟩), show tieAt _ _ _ < (count t true).1 by omega⟩
  · have : n < 256 * t.attempts := hx
    exact ⟨.inr (.inr (.inl ⟨Nat.le_add_right _ _, show _ + (2816 + n) < rest t true + 2816 + 256 * t.attempts by omega⟩)),
      show _ + (2816 + n) < (count t true).1 by omega⟩
theorem Eqn.lt_top (x : Eqn) (hx : x.Valid t) {m : ℕ} (h : x.cell t γ = (true, m)) : m < top t true := by
  have ha := audit_of h3
  rw [top, if_pos rfl]
  rcases x with ⟨n, j, s⟩ | ⟨p, s⟩ | ⟨p, s⟩ | ⟨j, s⟩ | n
  · cases h
  · cases h
  · have := tieAt_lt hz ((cx_lt hz ha hx.1).trans_le (Nat.le_add_right _ _)) hx.2
    obtain rfl : tieAt _ _ _ = m := congrArg Prod.snd h
    omega
  · have := tieAt_lt hz (Nat.add_lt_add_left hx.1 _) hx.2
    obtain rfl : tieAt _ _ _ = m := congrArg Prod.snd h
    omega
  · have : n < 256 * t.attempts := hx
    obtain rfl : rest t true + (2816 + n) = m := congrArg Prod.snd h
    omega
omit h3 in
theorem Eqn.ne_a (x : Eqn) (hx : x.Valid t) {e s : ℕ} (he : e < roots t) (hs : s < t.slots) :
    x.cell t γ ≠ (false, t.slots * (rest t false + e) + s) := fun h => by
  rcases x with ⟨n, j, s'⟩ | ⟨p, s'⟩ | _ | _ | _ <;>
    simp only [Eqn.cell, Prod.mk.injEq, Bool.true_eq_false, false_and, true_and] at h
  · have := (radix_inj hx.2.2 hs h).1; have := mask_lt hx.1 hx.2.1; omega
  · have := (radix_inj hx.2 hs h).1; have := mixAt_lt hz hx.1; omega
theorem Eqn.ne_given (x : Eqn) (hx : x.Valid t) {b : Bool} {n : ℕ}
    (hn : (if b then (count t true).1 else t.slots * (count t false).1) ≤ n) : x.cell t γ ≠ (b, n) := fun h => by
  have := (x.free hz h3 hx).2
  rw [h] at this
  exact absurd hn (not_le.2 this)
theorem Eqn.ne_m (x : Eqn) (hx : x.Valid t) {j : ℕ} (hj : j < 2816) : x.cell t γ ≠ (true, rest t true + j) := fun h => by
  have ha := audit_of h3
  rcases x with _ | _ | ⟨p, s⟩ | ⟨j', s⟩ | n <;>
    simp only [Eqn.cell, Prod.mk.injEq, Bool.false_eq_true, false_and, true_and] at h
  · have := tieAt_lt hz ((cx_lt hz ha hx.1).trans_le (Nat.le_add_right _ _)) hx.2; omega
  · have := tieAt_lt hz (Nat.add_lt_add_left hx.1 _) hx.2; omega
  · omega

omit hz h3
theorem mix_congr {x x' : ℕ → Fp} {n q : ℕ} (hn : 256 ≤ n) (hq : q < n) (h : ∀ e < n, x e = x' e) :
    mix x q = mix x' q ∧ unmix x q = unmix x' q := by
  have m : mix x q = mix x' q := by
    unfold mix; split_ifs
    · exact sum_congr rfl fun e he => by rw [h e ((mem_range.1 he).trans_le hn)]
    · exact h q hq
  refine ⟨m, ?_⟩
  unfold unmix; split_ifs
  · rw [m]
  · exact h q hq
theorem met_spent (v : Dealt) : MoulinHelped.Adaptive.Met v (spent t γ) ↔
    ∀ n < 256 * t.attempts, v true (rest t true + (2816 + n)) = (Eqn.u n).value t γ v := by
  have get {n} (hn : n < 256 * t.attempts) : ∃ l, (crossRelations t (γ 3))[n]? = some (l, -keptValue t (2816 + n)) := by
    simp only [crossRelations, List.getElem?_map, List.getElem?_range hn, Option.map_some]; exact ⟨_, rfl⟩
  have key {n l} (e : (crossRelations t (γ 3))[n]? = some (l, -keptValue t (2816 + n))) : onPoints (read v) (l, -keptValue t (2816 + n)) = ((γ 7).sum n).1 ↔
      v true (rest t true + (2816 + n)) = (Eqn.u n).value t γ v := by
    simp only [Eqn.value, e, Option.elim, onPoints]
    change (l.map fun p => p.1 v * p.2 v).sum + -v true (rest t true + (2816 + n)) = _ ↔ _
    constructor <;> intro h <;> linear_combination -h
  constructor
  · intro h n hn
    obtain ⟨l, e⟩ := get hn
    exact (key e).1 (h (_, _) (List.mem_map.2 ⟨(_, n), List.mem_zipIdx_iff_getElem?.2 e, rfl⟩))
  · intro h y hy
    obtain ⟨⟨x, n⟩, hx, rfl⟩ := List.mem_map.1 hy
    have e := List.mem_zipIdx_iff_getElem?.1 hx
    have hn : n < 256 * t.attempts := by simpa [crossRelations] using (List.getElem?_eq_some_iff.1 e).1
    obtain ⟨l, e'⟩ := get hn
    obtain rfl := Option.some.inj (e.symm.trans e')
    exact (key e').2 (h n hn)
include hz
theorem mixed_iff (hk : Kron) (v : Dealt) : (∀ p < polysPerVector t, ∀ s < t.slots, leadAt t γ v 5 p s =
      unmix (fun e => mixed t (p - p % polysPerUnit t + e % polysPerUnit t) (atSlot t v (e / polysPerUnit t))) (polysPerUnit t * s + p % polysPerUnit t)) ↔
    ∀ p < polysPerVector t, ∀ s < t.slots, mixed t p (atSlot t v s) =
      mix (fun e => leadAt t γ v 5 (p - p % polysPerUnit t + e % polysPerUnit t) (e / polysPerUnit t)) (polysPerUnit t * s + p % polysPerUnit t) := by
  have hc := c_pos hz
  have at' {p e : ℕ} (hp : p < polysPerVector t) (he : e < polysPerUnit t * t.slots) : let p' := p - p % polysPerUnit t + e % polysPerUnit t
      p' < polysPerVector t ∧ e / polysPerUnit t < t.slots ∧ p' % polysPerUnit t = e % polysPerUnit t ∧ p' - p' % polysPerUnit t = p - p % polysPerUnit t ∧ polysPerUnit t * (e / polysPerUnit t) + p' % polysPerUnit t = e := by
    have e1 : p - p % polysPerUnit t = polysPerUnit t * (p / polysPerUnit t) := by have := Nat.div_add_mod p (polysPerUnit t); omega
    have e2 : (p - p % polysPerUnit t + e % polysPerUnit t) % polysPerUnit t = e % polysPerUnit t := by rw [e1, radix_mod (Nat.mod_lt _ hc)]
    refine ⟨by rw [e1]; exact lt_B (unit_lt hz hp) (Nat.mod_lt _ hc), by rw [Nat.div_lt_iff_lt_mul hc, Nat.mul_comm]; exact he,
      e2, by rw [e2]; omega, by rw [e2, Nat.div_add_mod]⟩
  have own {p s : ℕ} : (polysPerUnit t * s + p % polysPerUnit t) % polysPerUnit t = p % polysPerUnit t ∧ (polysPerUnit t * s + p % polysPerUnit t) / polysPerUnit t = s ∧ p - p % polysPerUnit t + p % polysPerUnit t = p :=
    ⟨radix_mod (Nat.mod_lt _ hc), radix_div (Nat.mod_lt _ hc), Nat.sub_add_cancel (Nat.mod_le _ _)⟩
  constructor
  · intro h p hp s hs
    let X (e : ℕ) := mixed t (p - p % polysPerUnit t + e % polysPerUnit t) (atSlot t v (e / polysPerUnit t))
    rw [(mix_congr (x' := unmix X) hz.units.1 (radix_lt (Nat.mod_lt _ hc) hs) fun e he => ?_).1, (hk.1 X _).2]
    · simp only [X, own.1, own.2.1, (own (s := 0)).2.2]
    · obtain ⟨a1, a2, a3, a4, a5⟩ := at' hp he
      rw [h _ a1 _ a2, a4, a5]
  · intro h p hp s hs
    let L (e : ℕ) := leadAt t γ v 5 (p - p % polysPerUnit t + e % polysPerUnit t) (e / polysPerUnit t)
    rw [(mix_congr (x' := mix L) hz.units.1 (radix_lt (Nat.mod_lt _ hc) hs) fun e he => ?_).2, (hk.1 L _).1]
    · simp only [L, own.1, own.2.1, (own (s := 0)).2.2]
    · obtain ⟨a1, a2, a3, a4, a5⟩ := at' hp he
      rw [h _ a1 _ a2, a4, a5]
theorem masked_iff (hk : Kron) (v : Dealt) :
    Masked t γ v ↔ ∀ x : Eqn, x.Valid t → v (x.cell t γ).1 (x.cell t γ).2 = x.value t γ v := by
  have tie (j s : ℕ) : (got t γ s (2 * attemptGroups t + j)).2 (atSlot t v s) =
      v true (tieAt t (11 * polysPerUnit t * t.candidates + j) s) + (got t γ s (2 * attemptGroups t + j)).1 := by
    simp only [got, if_neg (show ¬ 2 * attemptGroups t + j < 2 * attemptGroups t by omega), tiedOf, if_neg (show ¬ 11 = 6 by omega),
      show 11 * polysPerUnit t * t.candidates + (2 * attemptGroups t + j) - 2 * attemptGroups t = 11 * polysPerUnit t * t.candidates + j by omega]
    exact congrArg (v true (tieAt t (11 * polysPerUnit t * t.candidates + j) s) + ·) (mul_one _)
  constructor
  · intro h x hx
    rcases x with ⟨n, j, s⟩ | ⟨p, s⟩ | ⟨p, s⟩ | ⟨j, s⟩ | n
    · exact eq_sub_of_add_eq (h.masked n hx.1 j hx.2.1 s hx.2.2).symm
    · exact eq_sub_of_add_eq ((mixed_iff hz hk v).1 h.mixed p hx.1 s hx.2)
    · exact eq_sub_of_add_eq (h.nx p hx.1 s hx.2).symm
    · exact eq_sub_of_add_eq ((tie j s).symm.trans (h.ties j hx.1 s hx.2).symm)
    · exact (met_spent v).1 h.u n hx
  · intro h
    exact ⟨fun n hn j hj s hs => (add_eq_of_eq_sub (h (.mask n j s) ⟨hn, hj, hs⟩)).symm,
      (mixed_iff hz hk v).2 fun p hp s hs => add_eq_of_eq_sub (h (.mix p s) ⟨hp, hs⟩),
      fun p hp s hs => (add_eq_of_eq_sub (h (.cx p s) ⟨hp, hs⟩)).symm,
      fun j hj s hs => ((tie j s).trans (add_eq_of_eq_sub (h (.tie j s) ⟨hj, hs⟩))).symm, (met_spent v).2 fun n hn => h (.u n) hn⟩
end MoulinHelped.Adaptive.Packed.Prog.Solve
