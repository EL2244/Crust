import Model.PE.Plain
set_option linter.unusedSectionVars false
namespace E2E.PE
open Lean.Grind MM MM.Pg Fields Classical
attribute [local irreducible] keygen keygenShape

theorem toLog_reads {F V : Type} [Field F] {φ : Pl → V} {l : List (Ent F)} {zp : Nat → F} {t : Nat} {v : V}
    (hv : ((toLog φ l zp).rel t).Reads v) : ∃ x ∈ l, ∃ p, x.rel.Reads p ∧ φ p = v := by
  cases e : l[t]? with
  | none => simp only [toLog, e] at hv; rcases hv with ⟨_, x, _⟩ | ⟨_, x, _⟩ <;> cases x
  | some x =>
    rw [toLog_rel _ _ e] at hv
    exact ⟨x, List.mem_of_getElem? e, mapR_reads hv⟩

section Alg
variable {F E V : Type} [Field F] [Field E]
theorem poly2 {h : F → F} (hh : IsPoly 2 h) (x : F) : h x = h 0 + x * (h 1 - h 0) := by
  obtain ⟨c, e⟩ := hh.exists_coeffs
  simp only [e, List.range_succ, List.range_zero, List.nil_append, List.cons_append, lsum_cons, lsum_nil]; grind
theorem line {g : (V → F) → F} (hg : LocP 1 1 g) (u d : V → F) (x : F) :
    g (fun n => u n + x * d n) = g u + x * (g (fun n => u n + d n) - g u) := by
  have := poly2 (hg (fun n x => u n + x * d n) fun n => (IsPoly.const 1 (u n)).add (IsPoly.id.mul_const (d n))) x
  rw [this]
  have e0 : (fun n => u n + 0 * d n) = u := funext fun n => by grind
  have e1 : (fun n => u n + 1 * d n) = fun n => u n + d n := funext fun n => by grind
  simp only [e0, e1]
theorem affine_of_loc (h2 : (2 : F) ≠ 0) {g : (V → F) → F} (hg : LocP 1 1 g) (s a a' : V → F) (c : F) :
    g (fun n => s n + (a' n - a n) * c) = g s + (g a' - g a) * c := by
  have e1 := line hg s (fun n => a' n - a n) c
  have e2 := line hg a (fun n => s n + a' n - a n - a n) 2⁻¹
  have e3 := line hg s (fun n => a' n - s n) 2⁻¹
  have f1 : (fun n => s n + (a' n - a n) * c) = fun n => s n + c * (a' n - a n) := funext fun n => by grind
  have f2 : (fun n => a n + 2⁻¹ * (s n + a' n - a n - a n)) = fun n => s n + 2⁻¹ * (a' n - s n) := funext fun n => by grind
  have f3 : (fun n => a n + (s n + a' n - a n - a n)) = fun n => s n + (a' n - a n) := funext fun n => by grind
  have f4 : (fun n => s n + (a' n - s n)) = a' := funext fun n => by grind
  rw [f2, f3, e3, f4] at e2
  rw [f1, e1]
  have : g (fun n => s n + (a' n - a n)) - g s = g a' - g a := by grind
  rw [this]; grind
theorem aff_move (w : Aff V F) {s s' a a' : V → F} {c : F} (h : ∀ n, w.Reads n → s' n = s n + (a' n - a n) * c) :
    w.eval s' = w.eval s + (w.eval a' - w.eval a) * c := by
  unfold Aff.eval
  rw [lsum_congr (g := fun t => t.1 * s t.2 + (t.1 * a' t.2 - t.1 * a t.2) * c) fun t ht => by rw [h t.2 ⟨t, ht, rfl⟩]; grind,
    lsum_add, lsum_mul_right, lsum_sub]
  grind
theorem comb_congr (X : Ext F E) (bl : Nat → V) (n : Nat) (vals : Nat → V) (γ : E) {s s' : V → F}
    (h1 : ∀ k, k < X.dim → s (bl k) = s' (bl k)) (h2 : ∀ t, t < n → s (vals t) = s' (vals t)) :
    comb X bl n vals γ s = comb X bl n vals γ s' := by
  unfold comb; rw [X.ofCoords_congr h1, lsum_congr fun t ht => by rw [h2 t (List.mem_range.1 ht)]]
theorem comb_move (X : Ext F E) (bl : Nat → V) (n : Nat) (vals : Nat → V) (γ : E) (s a a' : V → F) (c : F) :
    comb X bl n vals γ (fun v => s v + (a' v - a v) * c)
      = comb X bl n vals γ s + (comb X bl n vals γ a' - comb X bl n vals γ a) * X.emb c := by
  unfold comb
  rw [X.ofCoords_congr (c' := fun k => s (bl k) + c * (a' (bl k) - a (bl k))) fun k _ => by grind, X.ofCoords_add,
    X.ofCoords_smul, X.ofCoords_sub,
    lsum_congr (g := fun t => γ ^ (t + 1) * X.emb (s (vals t)) +
      (γ ^ (t + 1) * X.emb (a' (vals t)) - γ ^ (t + 1) * X.emb (a (vals t))) * X.emb c) fun t _ => by
        rw [X.hom.add, X.hom.mul, X.hom.sub]; grind,
    lsum_add, lsum_mul_right, lsum_sub]
  grind
theorem rowOf_full (ns : List Nat) (xs : List (Nat → F)) : rowOf ns (xs.take ns.length) = rowOf ns xs := by
  induction ns generalizing xs with
  | nil => funext t; cases xs <;> rfl
  | cons n ns ih => cases xs with
    | nil => rfl
    | cons x xs => funext t; simp only [List.length_cons, List.take_succ_cons, rowOf, ih]
theorem first_round {α : Type} {ns ni : Nat} {P : MM.Pg.Circ F α} {c : Cnt} {sh : List MM.Pg.Sh} {tl : List (List MM.Pg.Sh)}
    {Q : α → Prop} (h : MM.Pg.Good ns ni P c (sh :: tl) Q) (h0 : ∀ x ∈ sh, x.1 = none) (zp : Nat → F) (t : Nat) :
    ∀ e ∈ (P.run zp t c).1.getD 0 [], AvG (Avail ns ni c) e.rel := by
  cases P with
  | done a => cases h.1
  | round reqs k =>
    obtain ⟨tl', e1, h1, -⟩ := h
    intro e he
    obtain ⟨j, hj⟩ := List.getElem?_of_mem (show e ∈ alloc c reqs from he)
    have := (chain_alloc h1).reads hj
    rwa [sh_alloc, ← (List.cons.inj e1).1, show after c sh = c from funext fun k => by
      have : sh.countP (·.1 = some k) = 0 := List.countP_eq_zero.2 fun x hx => by simp [h0 x hx]
      simp only [after, this, Nat.add_zero]] at this
end Alg

section
variable {R : Par} (h : R.Ok) [Plain R] (hk : R.kind ≠ .reshare)
include hk in
theorem kind_kg : R.kind = .keygen := by
  have := nbatch R
  cases e : R.kind <;> simp_all
theorem lens_eq : R.lens = keygenShape.map List.length := if_neg (nbatch R)
theorem lens_len : R.lens.length = 14 := by rw [lens_eq, keygen_counts.1]; rfl
theorem k_range : 9 ≤ R.k ∧ R.k ≤ 15 := by have := lens_len (R := R); rw [k_plain R]; omega
include h in
theorem size_facts : True ∧ 0 < R.M2 ∧ R.c1 ≤ 2 ^ 22 + 8 ∧ R.nP ≤ 2 ^ 22 ∧ R.nq ≤ 2 ^ 22 ∧
    2 * 972 + 2 * R.M2 ≤ 2 ^ 19 := by
  unfold Par.c1 Par.M2 Par.nP Par.nq Par.nsm; decide
theorem lens_bound : ∀ n ∈ R.lens, n ≤ 2 ^ 22 := by
  rw [lens_eq, keygen_counts.1]; decide
include hk in
theorem D_eq : R.D = R.S.take (2 * R.f + 1) := if_neg hk
include hk in
theorem recv_eq (kept : Bool) : R.recv kept = if kept then R.S else R.D := if_neg hk
include hk in
theorem deg_eq (kept : Bool) : R.deg kept = R.f := if_neg fun x => hk x.1
include h in
theorem wd_ge : 2 ≤ R.wd := by have := D_len h; have := h.f_pos; unfold Par.wd; omega

theorem plc_take {cs : List Common} {r : Nat} (_ : 2 ≤ r) : R.plc (cs.take r) = R.plc cs := rfl
theorem zp_take (cs : List Common) : R.zp (cs.take R.k) = R.zp cs := by
  unfold Par.zp; rw [k_plain R, List.drop_take, List.map_take, Nat.add_sub_cancel, rowOf_full]
theorem rounds_take (cs : List Common) : R.rounds (cs.take R.k) = R.rounds cs := by rw [rounds_eq, rounds_eq, zp_take]
theorem log_take (cs : List Common) : R.log (cs.take R.k) = toLog (R.plc cs) (R.rounds cs).flatten (R.zp cs) := by
  unfold Par.log; rw [rounds_take, zp_take, plc_take (by have := k_range (R := R); omega)]
include h in
theorem round_take (cs : List Common) (r : Nat) :
    (R.rounds (cs.take r)).getD (r - 1) [] = (R.rounds cs).getD (r - 1) [] := by
  rw [rounds_eq, rounds_eq]; unfold Par.zp
  rw [lens_eq, List.drop_take, List.map_take, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    (good_keygen realC).round_stable]

structure Prg (R : Par) (c0 : List Common) : Prop where
  reads : ∀ e ∈ (R.rounds c0).flatten, AvG (Used R) e.rel
  placed : Placed (Used R) (R.plc c0) R.nsm R.nP
  M_le : (((R.rounds c0).flatten.map Ent.sh).map (·.2)).sum ≤ 972 * R.M2
  first : ∀ e ∈ (R.rounds c0).getD 0 [], ∀ p, e.rel.Reads p → ∀ cs, R.plc cs p = R.plc c0 p
  lens : (R.rounds c0).map List.length = R.lens
include h in
theorem prg {t : RunSt} {c0 : List Common} (s : Struct R t c0) : Prg R c0 := by
  have g := good_keygen realC
  have f := keygen_fits realC (R.zp c0)
  have e : R.rounds c0 = ((keygen realC).run (R.zp c0) 0 (cnt3 0 0 0)).1 := rounds_eq R c0
  refine ⟨fun x hx => ?_, keygen_placed.1, ?_, fun x hx p hp cs => rfl, ?_⟩
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
    have := f.chain.reads (e ▸ hj)
    rw [(g.log _).1, keygen_counts.2.2.2] at this
    exact this
  · rw [e]; exact f.M_le
  · rw [e, lens_eq, ← (g.run (R.zp c0) 0).1]; simp [Function.comp_def]
theorem Prg.low {c0 : List Common} (g : Prg R c0) {p : Pl} (hp : Used R p) : LowP R (R.plc c0 p) := by
  have := g.placed.range p hp
  cases e : R.plc c0 p <;> rw [e] at this <;> exact this
theorem LowP.in {v : Val} (x : LowP R v) : InP R v := by
  cases v <;> simp only [LowP, InP, Par.c1] at * <;> omega
theorem Prg.log_low {c0 : List Common} (g : Prg R c0) {t : Nat} {v : Val}
    (hn : ((R.log (c0.take R.k)).rel t).Reads v) : LowP R v := by
  rw [log_take] at hn
  obtain ⟨x, hx, p, h1, rfl⟩ := toLog_reads hn
  exact g.low (g.reads x hx p h1)
theorem trueOn_log {c0 : List Common} {a : Val → FP} (x : TrueOn R c0 a) {t : Nat} (ht : t < (R.log (c0.take R.k)).R) :
    ((R.log (c0.take R.k)).rel t).eval a = R.zp c0 t := by
  rw [log_take] at ht ⊢
  have e := List.getElem?_eq_getElem (show t < (R.rounds c0).flatten.length from ht)
  rw [toLog_rel _ _ e, mapR_eval, x t _ e, Nat.zero_add]
theorem Prg.trueOn {c0 : List Common} (g : Prg R c0) {s : Pl → FP} {a : Val → FP} (e : ∀ p, Used R p → a (R.plc c0 p) = s p) :
    TrueOn R c0 a ↔ AllTrue s (R.rounds c0).flatten (R.zp c0) 0 := by
  have : ∀ (j : Nat) (x : Ent FP), (R.rounds c0).flatten[j]? = some x → x.rel.eval (fun p => a (R.plc c0 p)) = x.rel.eval s := fun j x hx =>
    Rel.eval_congr _ fun p hp => e p (g.reads x (List.mem_of_getElem? hx) p hp)
  exact ⟨fun y j x hx => (this j x hx).symm.trans (y j x hx), fun y j x hx => (this j x hx).trans (y j x hx)⟩
theorem Prg.liftV {c0 : List Common} (g : Prg R c0) (s : Pl → FP) (a : Val → FP) {p : Pl} (hp : Used R p) :
    liftV R c0 s a (R.plc c0 p) = s p := by
  have e : ∃ p', Used R p' ∧ R.plc c0 p' = R.plc c0 p := ⟨p, hp, rfl⟩
  unfold PE.liftV; rw [dif_pos e, g.placed.inj _ p (choose_spec e).1 hp (choose_spec e).2]
end

end E2E.PE
