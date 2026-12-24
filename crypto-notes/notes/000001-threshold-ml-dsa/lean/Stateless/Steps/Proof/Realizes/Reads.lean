import Stateless.Steps.Proof.Realizes.Grow
import Stateless.Steps.Proof.Tables
/-! # The statement of a proof is read from its view

The prover's view fixes the last view of steps 1 to 3, this view fixes its history, and each slot of the history fixes its message. -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open Nunatak.Adder (Bit)
open Nunatak.Engine (B64 relCap)

variable {P : Setup}

theorem relShape_length (s : Sess) (x : Place) : (s.relShape x).length ≤ 256 := by
  unfold Sess.relShape
  split
  · have := (counts.2.2.2.2 s.kind s.plan).1
    rw [List.length_replicate, Sess.C, Sess.deals_length]; omega
  · rw [List.length_map]; exact s.order.opens_le
/-- The tables of a proof have one shape, of the sizes of a session. -/
theorem fine_tables {s : Sess} (v : s.Valid) {x : Place} {rel₁ rel₂ : Fin 64 → Fin 1536 → List (List Bit × Bit)}
    (h₁ : ∀ k i, (rel₁ k i).map (·.1.length) = s.relShape x) (h₂ : ∀ k i, (rel₂ k i).map (·.1.length) = s.relShape x) :
    Fine (tables s rel₁) (tables s rel₂) := by
  refine ⟨(s.tables_shape h₂).trans (s.tables_shape h₁).symm, (s.tables_sum h₁).trans_le (v.slots_le x), ?_⟩
  obtain ⟨m, hm, -, h1⟩ := s.width_eq
  have hl := v.length_le
  have h2 : s.list.length * s.width / 16 ≤ 6144 := by
    rw [hm, mul_left_comm, Nat.mul_div_cancel_left _ (by norm_num)]; nlinarith
  rw [s.tables_shape h₁, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
  exact (Nat.mul_le_mul h2 (relShape_length s x)).trans (by norm_num)
theorem fine_dealer {s : Sess} (v : s.Valid) (h₁ h₂ : Fin 64 → Fin 1536 → List Bit) :
    Fine (dealerSide s true h₁) (dealerSide s false h₂) :=
  fine_tables v (fun _ _ => s.shape_dealer _ _) fun _ _ => s.shape_dealer _ _
theorem fine_opener {s : Sess} (v : s.Valid) (h : Fin 64 → Fin 1536 → List Bit) (y : Place) (r : Fin 64 → Fin 1536 → ℕ)
    (e sent : Planes) : Fine (openerSide₁ s h) (openerSide₂ s y r e sent) :=
  fine_tables (x := 1) v (fun _ _ => s.shape_opener₁ (by decide) _) fun _ _ => s.shape_opener₂ (by decide) _ _ _ _
theorem upTo_congr {n : ℕ} {f g : ℕ → Planes} (e : ∀ m ≤ n, f m = g m) : upTo n f = upTo n g := by
  funext m
  unfold upTo
  split
  · next hm => exact e m hm
  · rfl
theorem place_cases {y : Place} (h : y ≠ 0) : y = 1 ∨ y = 2 := by revert y; decide

namespace Fix
variable (X : Fix P) {T T' : Table P} {VP : B64} {x x' : Inst P}
theorem stated_unique (i : Inj T) (a : X.stated T VP x) (a' : X.stated T VP x') : x = x' := by
  obtain ⟨s, l, views, slots, msg, -, b, H, a⟩ := a
  obtain ⟨s', l', views', slots', msg', -, b', H', a'⟩ := a'
  have e : views (s.C.E + 1) = views' (s'.C.E + 1) := by
    rcases a with ⟨-, k, -⟩ | ⟨y, sh, -, -, k, -⟩ <;> rcases a' with ⟨-, k', -⟩ | ⟨y', sh', -, -, k', -⟩ <;>
      exact (Call.prover.inj (Pt.pub.inj (i _ _ _ _ VP k k' rfl rfl))).2.1
  obtain ⟨rfl, rfl, -, ev, es⟩ := H.unique_blank i b b' H' e
  have em {m : ℕ} {p q : Place} (hm : m ≤ s.C.E) (w : Wired X.held T s views slots m p q (msg m p q))
      (w' : Wired X.held T s views' slots' m p q (msg' m p q)) : msg m p q = msg' m p q :=
    w.unique i w' (ev m (hm.trans (Nat.le_succ _))) (by rw [es m (Nat.lt_succ_of_le hm)])
  have up (j : Party) : (upTo (s.C.E + 1) fun m => X.held (.adder j (views m))) =
      upTo (s.C.E + 1) fun m => X.held (.adder j (views' m)) := upTo_congr fun m hm => by rw [ev m hm]
  have got (w : ∀ m ≤ s.C.E, Wired X.held T s views slots m 0 2 (msg m 0 2))
      (w' : ∀ m ≤ s.C.E, Wired X.held T s views' slots' m 0 2 (msg' m 0 2)) :
      ∑ m ∈ range (s.C.E + 1), (msg m 0 2).1 = ∑ m ∈ range (s.C.E + 1), (msg' m 0 2).1 :=
    sum_congr rfl fun m hm => have hm := Nat.le_of_lt_succ (mem_range.1 hm); by rw [em hm (w m hm) (w' m hm)]
  rcases a with ⟨-, k, w, rfl⟩ | ⟨y, sh, hy, -, k, w, wd, rfl⟩ <;> rcases a' with ⟨-, k', w', rfl⟩ | ⟨y', sh', -, -, k', w', wd', rfl⟩
  · rw [up, up, got w w']
  · cases (Call.prover.inj (Pt.pub.inj (i _ _ _ _ VP k k' rfl rfl))).2.2
  · cases (Call.prover.inj (Pt.pub.inj (i _ _ _ _ VP k k' rfl rfl))).2.2
  · obtain ⟨rfl, -, e⟩ := Call.prover.inj (Pt.pub.inj (i _ _ _ _ VP k k' rfl rfl))
    obtain rfl : sh = sh' := (Prod.mk.inj (Option.some.inj e)).2
    have e₁ (m) (hm : m ∈ Icc 1 s.C.E) := em (mem_Icc.1 hm).2 (w m hm).1 (w' m hm).1
    have e₂ (m) (hm : m ∈ Icc 1 s.C.E) := em (mem_Icc.1 hm).2 (w m hm).2 (w' m hm).2
    have s₁ : ∑ m ∈ Icc 1 s.C.E, ((msg m 1 2).1 + (msg m 2 1).1) = ∑ m ∈ Icc 1 s.C.E, ((msg' m 1 2).1 + (msg' m 2 1).1) :=
      sum_congr rfl fun m hm => by rw [e₁ m hm, e₂ m hm]
    have s₂ : ∑ m ∈ Icc 1 s.C.E, (msg m y (across y)).1 = ∑ m ∈ Icc 1 s.C.E, (msg' m y (across y)).1 :=
      sum_congr rfl fun m hm => by
        rcases place_cases hy with rfl | rfl
        · exact congrArg Prod.fst (e₁ m hm)
        · exact congrArg Prod.fst (e₂ m hm)
    rw [s₁, s₂, up, up]
    rcases place_cases hy with rfl | rfl
    · simp only [if_true]
    · rw [got (wd rfl) (wd' rfl)]
theorem stated_mono (e : Nunatak.Engine.Tools.Extends T T') (a : X.stated T VP x) : X.stated T' VP x := by
  obtain ⟨s, l, views, slots, msg, v, b, H, a⟩ := a
  refine ⟨s, l, views, slots, msg, v, b, H.mono e, ?_⟩
  rcases a with ⟨d, k, w, r⟩ | ⟨y, sh, hy, p, k, w, wd, r⟩
  · exact .inl ⟨d, e _ _ k, fun m hm => (w m hm).mono e, r⟩
  · exact .inr ⟨y, sh, hy, p, e _ _ k, fun m hm => ⟨(w m hm).1.mono e, (w m hm).2.mono e⟩, fun c m hm => (wd c m hm).mono e, r⟩
theorem stated_back (g : Grow T T') (n : VP ∈ Names T) (a : X.stated T' VP x) : X.stated T VP x := by
  obtain ⟨s, l, views, slots, msg, v, b, H, a⟩ := a
  rcases a with ⟨d, k, w, r⟩ | ⟨y, sh, hy, p, k, w, wd, r⟩ <;> have k := g.back k rfl n <;> have H := H.back g (mem_names k rfl)
  · exact ⟨s, l, views, slots, msg, v, b, H, .inl ⟨d, k, fun m hm => (w m hm).back g H (Nat.lt_succ_of_le hm) (by decide), r⟩⟩
  · refine ⟨s, l, views, slots, msg, v, b, H, .inr ⟨y, sh, hy, p, k, fun m hm => ?_, fun c m hm => ?_, r⟩⟩
    · have lt := Nat.lt_succ_of_le (mem_Icc.1 hm).2
      exact ⟨(w m hm).1.back g H lt (by decide), (w m hm).2.back g H lt (by decide)⟩
    · exact (wd c m hm).back g H (Nat.lt_succ_of_le hm) (by decide)
end Fix

/-- **The statements of the proofs of `J` can be read from the table.** -/
theorem reads : Reads := fun _ X =>
  { unique := fun _ _ _ _ i a a' => X.stated_unique i a a'
    back := fun _ _ _ _ f n a => X.stated_back f.grow n a
    view := by
      rintro T VP x ⟨s, l, views, slots, msg, -, -, -, ⟨-, k, -⟩ | ⟨y, sh, -, -, k, -⟩⟩
      exacts [⟨_, _, _, k⟩, ⟨_, _, _, k⟩]
    fine := by
      rintro T VP x ⟨s, l, views, slots, msg, v, -, -, ⟨-, -, -, rfl⟩ | ⟨y, sh, -, -, -, -, -, rfl⟩⟩
      exacts [fine_dealer v _ _, fine_opener v _ _ _ _ _] }
end Stateless.Steps.Ops
