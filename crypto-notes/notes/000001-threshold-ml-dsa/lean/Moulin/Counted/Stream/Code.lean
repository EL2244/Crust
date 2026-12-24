import Moulin.Counted.Absorb.Facts
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
namespace Cost.Circuit
open Shared.Games Shared.GamesMoulin Common Cost.Val Cost.Circuit.Ab'
variable {L : Lent} {a g : ℕ} {A B P Q U X Y S : Ab'} {b c f f' : Code} {i k m n n' w s : ℕ} {v : Val}

theorem gt_laid' {u : Shape} {F : Need → ℕ × Need} (hu : B.Has u) (h : ∀ d, m + 1 + (F d).1 ≤ n) :
    ∃ x, laid u m F = some x ∧ B.Has x.out ∧ ∀ d, x.pre + (x.back d).1 ≤ n := ⟨_, rfl, hu, fun d => by
  have := h d
  dsimp only; split <;> omega⟩
instance gt_id : Gt' L a g .id A A 1 := ⟨fun t p => gt_laid' p fun _ => le_rfl⟩
instance gt_num : Gt' L a g (.num i) A (kn (num i)) 1 := ⟨fun t p => gt_laid' rfl fun _ => le_rfl⟩
instance gt_fst [h : Parts A X Y k] : Gt' L a g .fst A X (k + 1) :=
  ⟨fun t p => gt_laid' (h.out t p).1 fun _ => Nat.succ_le_succ (h.out t p).2.2.1⟩
instance gt_snd [h : Parts A X Y k] : Gt' L a g .snd A Y (k + 1) :=
  ⟨fun t p => gt_laid' (h.out t p).2.1 fun _ => Nat.succ_le_succ (h.out t p).2.2.2⟩
instance gt_pair [h : Gt' L a g f A X m] [h' : Gt' L a g f' A Y n] : Gt' L a g (.pair f f') A (node X Y) (m + n + 1) := ⟨fun t p => by
  obtain ⟨x, h1, h2, h3⟩ := h.out t p
  obtain ⟨y, e1, e2, e3⟩ := h'.out t p
  simp only [lay, h1, e1, Option.bind_eq_bind, Option.bind_some]
  exact gt_laid' (node_both h2 e2) fun d => by have := h3 d.fst; have := e3 d.snd; dsimp only; omega⟩
instance gt_comp [h' : Gt' L a g f' A Y m] [h : Gt' L a g f Y B n] : Gt' L a g (.comp f f') A B (m + n + 1) := ⟨fun t p => by
  obtain ⟨x, h1, h2, h3⟩ := h'.out t p
  obtain ⟨y, e1, e2, e3⟩ := h.out _ h2
  simp only [lay, h1, e1, Option.bind_eq_bind, Option.bind_some]
  exact gt_laid' e2 fun d => by have := e3 d; have := h3 (y.back d).2; dsimp only; omega⟩
section
variable {t : Shape} {z x y : Laid}
theorem lay_else' (hz : lay L a g b t = some z) (e : z.out = .known (num 0)) (hy : lay L a g f' t = some y) :
    lay L a g (.ite b f f') t = laid y.out (z.pre + y.pre) y.back := by
  simp only [lay, hz, hy, e, Option.bind_eq_bind, Option.bind_some]
theorem lay_then' (hz : lay L a g b t = some z) (c : ∀ w p q, z.out ≠ .cell w p q) (e : z.out.value ≠ some (num 0))
    (hx : lay L a g f t = some x) : lay L a g (.ite b f f') t = laid x.out (z.pre + x.pre) x.back := by
  simp only [lay, hz, hx, Option.bind_eq_bind, Option.bind_some]
  split
  · exact absurd ‹_› (c _ _ _)
  · rename_i q; rw [q] at e; exact absurd rfl e
  · rename_i q; rw [q] at e; exact absurd rfl e
  · rfl
theorem lay_both' {p q : Shape} (hz : lay L a g b t = some z) (e : z.out = .cell w p q) (hx : lay L a g f t = some x)
    (hy : lay L a g f' t = some y) : lay L a g (.ite b f f') t = laid (x.out.join y.out)
      (z.pre + x.pre + y.pre + (x.out.join y.out).text + min x.out.text y.out.text) fun d =>
        ((z.back (.part (w + 1) .none .none)).1 + (x.back ((x.out.join y.out).trim d)).1 + (y.back ((x.out.join y.out).trim d)).1 + w + 1 +
          (x.out.join y.out).reads d, (z.back (.part (w + 1) .none .none)).2.union
            ((x.back ((x.out.join y.out).trim d)).2.union (y.back ((x.out.join y.out).trim d)).2)) := by
  simp only [lay, hz, hx, hy, e, Option.bind_eq_bind, Option.bind_some]
end
theorem gt_one (h : Gt' L a g b A S m) (h1 : Gt' L a g f A P n) (h2 : Gt' L a g f' A Q n') (e : P.Sub U) (e' : Q.Sub U) {t : Shape}
    (p : A.Has t) {z : Laid} (hz : lay L a g b t = some z) (b0 : ∀ d, z.pre + (z.back d).1 ≤ m) (c : ∀ w p q, z.out ≠ .cell w p q)
    (c' : ∀ T u, z.out ≠ .table T u) :
    ∃ x, lay L a g (.ite b f f') t = some x ∧ U.Has x.out ∧ ∀ d, x.pre + (x.back d).1 ≤ m + max n n' + 1 := by
  have := b0 .none
  by_cases q : z.out = .known (num 0)
  · obtain ⟨y, e1, e2, e3⟩ := h2.out t p
    rw [lay_else' hz q e1]; exact gt_laid' (e' _ e2) fun d => by have := e3 d; omega
  · obtain ⟨x, e1, e2, e3⟩ := h1.out t p
    rw [lay_then' hz c (fun r => by
      cases u : z.out <;> rw [u] at r q <;> cases r
      exacts [q rfl, c' _ _ u]) e1]
    exact gt_laid' (e _ e2) fun d => by have := e3 d; omega
theorem gt_test (h : Gt' L a g b A S m) (hS : ∀ t T u, S.Has t → t ≠ .table T u) (hw : S.wid ≤ w) (h1 : Gt' L a g f A P n)
    (h2 : Gt' L a g f' A Q n') (e : P.Sub U) (e' : Q.Sub U) (o : Closed U) (t : U.txt ≤ k) (r : U.rd .all ≤ i) :
    Gt' L a g (.ite b f f') A U (m + n + n' + 2 * k + w + i + 2) := ⟨fun u p => by
  obtain ⟨z, hz, z1, z2⟩ := h.out u p
  by_cases c : ∃ w p q, z.out = .cell w p q
  · obtain ⟨j, p', q, c⟩ := c
    obtain ⟨x, e1, e2, e3⟩ := h1.out u p
    obtain ⟨y, d1, d2, d3⟩ := h2.out u p
    have J := o.out _ _ (e _ e2) (e' _ d2)
    have : j ≤ w := (show z.out.width ≤ _ from z1.width.trans hw).trans' (by rw [c]; exact le_rfl)
    rw [lay_both' hz c e1 d1]
    refine gt_laid' J fun d => ?_
    have := z2 (.part (j + 1) .none .none); have := e3 ((x.out.join y.out).trim d); have := d3 ((x.out.join y.out).trim d)
    have := J.text; have := (e _ e2).text; have := J.reads (d.le_all')
    dsimp only; omega
  · obtain ⟨x, e1, e2, e3⟩ := gt_one h h1 h2 e e' p hz z2 (fun w p q r => c ⟨w, p, q, r⟩) fun T v => hS _ T v z1
    exact ⟨x, e1, e2, fun d => (e3 d).trans (by omega)⟩⟩
class Branch (L : Lent) (a g : ℕ) (S : Ab') (f f' : Code) (A : Ab') (U : outParam Ab') (n : outParam ℕ) : Prop where
  out : ∀ b m, Gt' L a g b A S m → Gt' L a g (.ite b f f') A U (m + n)
instance gt_ite [h : Gt' L a g b A S m] [h' : Branch L a g S f f' A U n] : Gt' L a g (.ite b f f') A U (m + n) := ⟨(h'.out b m h).out⟩
instance branch_zero [h : Gt' L a g f' A U n] : Branch L a g (kn (num 0)) f f' A U (n + 1) := ⟨fun b m hb => ⟨fun t p => by
  obtain ⟨z, hz, z1, z2⟩ := hb.out t p
  obtain ⟨y, e1, e2, e3⟩ := h.out t p
  rw [lay_else' hz z1 e1]; exact gt_laid' e2 fun d => by have := e3 d; have := z2 .none; omega⟩⟩
theorem branch_then (c : ∀ t, S.Has t → (∀ w p q, t ≠ .cell w p q) ∧ t.value ≠ some (num 0)) (h : Gt' L a g f A U n) :
    Branch L a g S f f' A U (n + 1) := ⟨fun b m hb => ⟨fun t p => by
  obtain ⟨z, hz, z1, z2⟩ := hb.out t p
  obtain ⟨y, e1, e2, e3⟩ := h.out t p
  rw [lay_then' hz (c _ z1).1 (c _ z1).2 e1]; exact gt_laid' e2 fun d => by have := e3 d; have := z2 .none; omega⟩⟩
instance (priority := 950) branch_num [e : NeZero i] [h : Gt' L a g f A U n] : Branch L a g (kn (num i)) f f' A U (n + 1) :=
  branch_then (fun t q => by subst q; exact ⟨nofun, fun r => e.out (num.inj (Option.some.inj r))⟩) h
instance branch_node [h : Gt' L a g f A U n] : Branch L a g (node X Y) f f' A U (n + 1) := branch_then (fun t q => by
  rcases t with (_ | _) | _ | _ | _
  exacts [q.1.elim, ⟨nofun, nofun⟩, ⟨nofun, nofun⟩, q.1.elim, q.1.elim]) h
theorem gt_cover {q : ℕ} [h : Gt' L a g b A (cell q s X Y) m] [h1 : Gt' L a g f A P n] [h2 : Gt' L a g f' A Q n'] (e : P.Sub U)
    (e' : Q.Sub U) (o : Closed U) (t : U.txt ≤ k) (r : U.rd .all ≤ i) : Gt' L a g (.ite b f f') A U (m + n + n' + 2 * k + q + i + 2) :=
  gt_test h (fun _ _ _ p e => by subst e; exact p) le_rfl h1 h2 e e' o t r
theorem gt_coverReg {q : ℕ} [h : Gt' L a g b A (reg q) m] [h1 : Gt' L a g f A P n] [h2 : Gt' L a g f' A Q n'] (e : P.Sub U)
    (e' : Q.Sub U) (o : Closed U) (t : U.txt ≤ k) (r : U.rd .all ≤ i) : Gt' L a g (.ite b f f') A U (m + n + n' + 2 * k + q + i + 2) :=
  gt_test h (fun _ _ _ ⟨_, _, _, p⟩ e => by rw [e] at p; cases p) le_rfl h1 h2 e e' o t r
instance (priority := 900) branch_cell [h : Gt' L a g f A P n] [h' : Gt' L a g f' A Q n'] [o : Cover P Q U] [t : Txt' U k]
    [r : Wire' U i] : Branch L a g (cell w s X Y) f f' A U (n + n' + 2 * k + w + i + 2) :=
  ⟨fun b m hb => (gt_cover o.out.1 o.out.2.1 o.out.2.2 t.out r.out).le (by omega)⟩
instance (priority := 900) branch_reg [h : Gt' L a g f A P n] [h' : Gt' L a g f' A Q n'] [o : Cover P Q U] [t : Txt' U k]
    [r : Wire' U i] : Branch L a g (reg w) f f' A U (n + n' + 2 * k + w + i + 2) :=
  ⟨fun b m hb => (gt_coverReg o.out.1 o.out.2.1 o.out.2.2 t.out r.out).le (by omega)⟩
instance (priority := 800) branch_any [h : Gt' L a g f A P n] [h' : Gt' L a g f' A Q n'] [o : Cover P Q U] :
    Branch L a g (kn v) f f' A U (max n n' + 1) := ⟨fun b m hb => ⟨fun t p => by
  obtain ⟨z, hz, z1, z2⟩ := hb.out t p
  exact gt_one hb h h' o.out.1 o.out.2.1 p hz z2 (fun _ _ _ e => by rw [e] at z1; cases z1) fun _ _ e => by rw [e] at z1; cases z1⟩⟩
end Cost.Circuit
