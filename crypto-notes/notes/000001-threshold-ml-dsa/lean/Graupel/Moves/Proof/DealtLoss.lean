import Graupel.Moves.Proof.DealtLocal
/-! # A corruption pays the shifts that are owed for it -/
noncomputable section
namespace Graupel.Reshare.Moves.Deal.Ends
open Classical Finset Function Common
open Graupel.Tamper (away)
variable {L : Line} {E : Ends L} {l : List (Sums.Box.Call L)} {p : Pub L} {n : Digest} {y : Sums.Box.Call L} {m : Seat L}
  {σ : Party → Point} {a a' : Part L}

theorem signed_add (T k) (u v : Point) : signed T k (u + v) = signed T k u + signed T k v := by
  unfold signed; split_ifs
  exacts [rfl, neg_add ..]
theorem signed_zero (T k) : signed T k 0 = 0 := by
  unfold signed; split_ifs
  exacts [rfl, neg_zero]
theorem Local.of_fall (h : E.Local (y :: l) p n σ a) (H : E.Ahead (y :: l) p) (f : fell y p = some m) {j : Party} {δ : Party → Values}
    (gift : ∀ j' k, gift E.x n (E.ρ n) (E.blind n) p m j' k = if j' = j then δ k else 0) (inside : j ∈ (E.ρ n).signers ∨ δ = 0)
    (moved : a'.moved = (a.shift (L.t (E.ρ n).new) j δ).moved) (sum : a'.sum = (a.shift (L.t (E.ρ n).new) j δ).sum) (lists : a'.lists = a.lists)
    (pool : weighed p n ≠ none → a'.pool = ((order (E.ρ n) l (p.1, p.2.fall m)).map fun j => E.V n (slot (E.O n) j)).dropLast)
    (off : ∀ m' c, m' ≠ m → a'.written m' c = a.written m' c) (own : ∀ c, E.U' (m, n, c) = (a'.written m c).getD (E.U (m, n, c))) :
    E.Local l (p.1, p.2.fall m) n σ a' := by
  obtain ⟨-, F, u⟩ := fell_some f
  have all (k) : ∑ j' ∈ (E.ρ n).signers, Deal.gift E.x n (E.ρ n) (E.blind n) p m j' k = δ k := by
    rcases inside with v | rfl <;> simp [*]
  refine ⟨fun j' k => ?_, fun z b k v => ?_, fun b => ?_, fun v b => ?_, fun m' c b => ?_, fun m' c b => ?_⟩
  · rw [h.stream, lack_fell f, signed_add, moved, gift, Part.shift]
    by_cases o : j' = j
    · simp only [if_pos o]; abel
    · simp only [if_neg o, Prod.mk_zero_zero, signed_zero, add_zero]
  · rw [h.sum z b k (sdiff_subset_sdiff subset_rfl (fall_sub _ m _) v), sum, Part.shift]
    simp only [lack_fell f, sum_add_distrib]
    rw [show ∑ j' ∈ (E.ρ n).signers, ((0, Deal.gift E.x n (E.ρ n) (E.blind n) p m j' k) : Point) = (0, δ k) from
      Prod.ext (by simp only [Prod.fst_sum, sum_const_zero]) (Prod.snd_sum.trans (all k))]
    abel
  · have := h.early b
    rw [heads, u, if_pos b] at this
    exact lists ▸ this
  · obtain ⟨c, -, g, d, e⟩ := h.late v b
    refine ⟨fun j' o => c j' (sdiff_subset_sdiff subset_rfl (fall_sub _ m _) o), pool (by simp [show weighed p n = _ from b]), g,
      lists ▸ d, fun k => ?_⟩
    have := listOf_add v.1 v.2 (a.sum k) 0 E.x (δ k)
    rw [map_zero, zero_smul, add_zero] at this
    rw [e, ← gift_sum (n := n) H.sound (H.admits (weighed_on b)) b F, all, sum, Part.shift, this]
    abel
  · by_cases o : m' = m
    · exact o ▸ own c
    · exact off m' c o ▸ h.bytes m' c ((mem_fall.1 b).resolve_left (Ne.symm o))
  · exact (off m' c fun o => b (mem_fall.2 (.inl o.symm))).trans (h.clean m' c fun o => b (mem_fall.2 (.inr o)))
theorem shift_zero (a : Part L) (T j) : a.shift T j 0 = a := by
  simp only [Part.shift, Pi.zero_apply, Prod.mk_zero_zero, signed_zero, ite_self, add_zero]
theorem Local.fall (h : E.Local (y :: l) p n σ a) (H : E.Ahead (y :: l) p) (f : fell y p = some m) {T : Table}
    (hT : p.2.runs n ≠ none → p.1 = some T) : E.Local l (p.1, p.2.fall m) n σ (a.fit E.U T p.2 m n) := by
  obtain ⟨-, F, u⟩ := fell_some f
  have H' : E.Ahead l (p.1, p.2.fall m) := u ▸ H.next
  have blank (c) := h.clean m c F.1
  have plain (o : m.1 = (E.ρ n).old → m.2 ∉ E.O n) (c) : E.U' (m, n, c) = (a.written m c).getD (E.U (m, n, c)) := by
    rw [blank, U', source, if_neg fun v => o v.1 v.2.2]; rfl
  have late (b : weighed p n = none) (o : m.1 = (E.ρ n).old) : m.2 ∉ E.O n := fun v => by
    have := (h.early b).2
    rw [heads, u, if_pos (show weighed (p.1, p.2.fall m) n = none from b)] at this
    exact (mem_sdiff.1 (heads_spec.2 _ (this ▸ v))).2 (mem_fall.2 (.inl (Prod.ext o rfl)))
  have idle (g : ∀ j k, gift E.x n (E.ρ n) (E.blind n) p m j k = 0) (o : m.1 = (E.ρ n).old → m.2 ∉ E.O n)
      (c : weighed p n ≠ none → ¬ (m.1 = (E.ρ n).old ∧ m.2 ∈ (E.ρ n).signers)) : E.Local l (p.1, p.2.fall m) n σ a :=
    h.of_fall H f (j := 0) (δ := 0) (by simp [g]) (.inr rfl) (by rw [shift_zero]) (by rw [shift_zero]) rfl (fun b => by
      obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 b
      rw [(h.late v e).2.1, order_fell f, if_neg (c b), u]) (fun _ _ _ => rfl) (plain o)
  unfold Part.fit
  cases e : p.2.runs n with
  | none =>
    have b : weighed p n = none := by simp [weighed, e]
    exact idle (by simp [gift, e]) (late b) fun c => (c b).elim
  | some z =>
    have live : p.2.runs n ≠ none := by simp [e]
    have wt : weighed p n = z.weights.map (T, ·) := by simp [weighed, e, hT live]
    obtain ⟨q, str⟩ := H'.runs (z := z) e
    simp only [← q] at str ⊢
    by_cases c : m.1 = (E.ρ n).old ∧ m.2 ∈ (E.ρ n).signers
    · have str := str m.2 (.inr (mem_fall.2 (.inl (Prod.ext c.1 rfl))))
      have seat : ((E.ρ n).old, m.2) = m := Prod.ext c.1.symm rfl
      have gf (j k) : gift E.x n (E.ρ n) (E.blind n) p m j k = if j = m.2 then away (p.2.fallen (E.ρ n).new) k • E.blind n m.2 else 0 := by
        rw [gift, if_neg live, if_pos c]; split_ifs with o
        exacts [o ▸ rfl, rfl]
      rw [if_pos c]
      cases b : weighed p n with
      | none =>
        have out := late b c.1
        rw [(h.early b).1]
        cases d : z.dealt m.2 with
        | none => exact idle (by simp [gf, blind, out, str, d]) (fun _ => out) fun o => (o b).elim
        | some fresh =>
          exact h.of_fall H f (j := m.2) (by simpa only [blind, if_neg out, str, d, Option.elim, seat] using gf) (.inl c.2) rfl rfl rfl
            (fun o => (o b).elim) (fun _ _ _ => rfl) (plain fun _ => out)
      | some v =>
        obtain ⟨mem, pool, g, d, -⟩ := h.late v b
        have ins := mem m.2 (mem_sdiff.2 ⟨c.2, c.1 ▸ F.1⟩)
        rw [order_fell f, if_pos c, u, List.map_cons, List.dropLast_cons_of_ne_nil (by
          simpa using List.ne_nil_of_mem (mem_order.2 (H'.sound.least (H.admits live))))] at pool
        rw [d]
        refine h.of_fall H f (j := m.2) (by simpa only [blind, if_pos ins, pool, List.headD_cons] using gf) (.inl c.2) rfl rfl rfl
          (fun _ => by simp only [pool, List.tail_cons]) (fun m' _ o => if_neg fun v => o v.1) fun fresh => ?_
        by_cases o : z.dealt m.2 = some fresh
        · simp only [U', source, c.1, str, o, ins, and_self, if_true, pool, List.headD_cons, Option.getD_some]
        · simp only [U', source, str, o, false_and, and_false, if_false, blank, Option.getD_none]
    have out (o : m.1 = (E.ρ n).old) : m.2 ∉ E.O n := fun v => c ⟨o, H.sub n _ v⟩
    rw [if_neg c]
    cases b : z.weights with
    | none =>
      rw [b] at wt
      rw [(h.early wt).1]
      exact idle (by simp [gift, c, wt]) out fun _ => c
    | some w =>
      rw [b] at wt
      obtain ⟨-, pool, g, d, fits⟩ := h.late _ wt
      rw [d]
      by_cases o : m.1 = (E.ρ n).new
      · simp only [if_pos o]
        refine h.of_fall H f (fun j k => ?_) (.inl (mem_sdiff.1 (H.sound.least (H.admits live))).1) rfl rfl rfl
          (fun _ => by rw [order_fell f, if_neg c, u] at pool; exact pool) (fun _ _ _ => rfl) (plain out)
        rw [gift, if_neg live, if_neg c, wt, fits, add_sub_cancel_left, smul_smul, basis_away (o ▸ F.1)]
        simp only [Option.map_some, Option.elim, o, true_and]
      · simp only [if_neg o]
        exact idle (by simp [gift, c, wt, o]) out fun _ => c
end Graupel.Reshare.Moves.Deal.Ends
