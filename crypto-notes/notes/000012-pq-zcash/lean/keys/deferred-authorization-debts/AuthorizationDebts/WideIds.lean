import AuthorizationDebts.CheckedDumpsToDerivation
import AuthorizationDebts.AcceptedObjectItemsAuthority
/-! The wide ids wr, wc for the steps; rows => Ev.Ok. -/
namespace LedgerRules.RecursiveRows.WideDebts
open LedgerRules.ChainCircuits CompiledCircuits List LedgerRules.RecursiveRows.RecursiveSoundness
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {d : Nat} {alg : U} {X : Box W}
theorem kids_okDebt {r t : Nat → W} {x y us} {vk : Nat → Vars W U Bool} (v : valid o P Hs d alg X us) : ∀ l : List Nat, (∀ i ∈ l, (kdR P).Holds o (vk i) y [t i, r i, x] ∧ r i ∈ roots o P us 0) →
    let s := l.map (fun i => St.baseStep (.n k1 [r i] (RecursiveSoundness.rlW P (vk i) 0 0).w)) ++ us; valid o P Hs d alg X s ∧ (∀ z ∈ roots o P us 0, z ∈ roots o P s 0) ∧ ∀ i ∈ l, o.H DomainTagNumber.it [t i, x] ∈ roots o P s 0
  | [], _ => ⟨v, fun _ => id, nofun⟩
  | i :: l, h => by
    obtain ⟨⟨⟨a, -, b⟩, m⟩, h⟩ := forall_mem_cons.1 h; have ih := kids_okDebt v l h; simp only [kdR, cons.injEq] at b
    refine ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨contains_iff_mem.2 (ih.2.1 _ m), rfl⟩, ?_⟩, ih.1⟩, fun z n => .tail _ (ih.2.1 z n), forall_mem_cons.2 ⟨b.1 ▸ b.2.2.1 ▸ .head _, fun j n => .tail _ (ih.2.2 j n)⟩⟩
    rw [← b.2.1]; exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨rfl, Bool.and_eq_true_iff.2 ⟨kid_ok a rfl rfl, rfl⟩⟩, rfl⟩
theorem wide_okDebt {k m n e} {r t p q : Nat → W} {x y u z} {vk vs : Nat → Vars W U Bool} {vt vf} (c : m = 0 ∨ m = k ∧ 0 < k ∧ 0 < n) (hk : ∀ i ∈ range' 1 k, (kdR P).Holds o (vk i) y [t i, r i, x])
    (ht : (tpR k).Holds o vt y (u :: (range' 1 k).map t)) (hs : ∀ i < m, (slR n e).Holds o (vs i) y [p i, q i, u]) (hf : (fnR m).Holds o vf y (z :: x :: if m = 0 then [u] else (range m).flatMap fun i => [p i, q i])) :
    ∃ s : List (St W), stps o P s = [] ∧ ∀ us, valid o P Hs d alg X us → (∀ i ∈ range' 1 k, r i ∈ roots o P us 0) → valid o P Hs d alg X (s ++ us) ∧ z ∈ roots o P (s ++ us) 0 := by
  obtain ⟨-, -, ht⟩ := ht; obtain ⟨f1, -, hf⟩ := hf
  simp only [tpR, fnR, cons.injEq] at ht hf; obtain ⟨rfl, rfl, hf⟩ := hf
  let w : RecursiveRows.Wit W := ⟨vf.w 1, u, u, u, u, u, 0, (range' 1 k).map fun i => ⟨vt.w i, vf.w 1, 0, false, vt.b i, replicate (P.lgE + 2) (false, u), []⟩, (range' (k + 1) (k - 1)).map vt.b, vt.b 0, false, false,
    (range' 0 m).flatMap fun i => (sls n e).map (slW2 (vs i) e), (range' 0 m).map fun i => vf.w (2 + i), []⟩
  let g : RecursiveRows.Cfg := ⟨k, m * n, e, 0, 0, true⟩
  have top : (w.top o g).1 = u := by
    rw [← ht.1]; simp only [Wit.top, Wit.ts, Kid.val, w, g, topA, tree_val, ch_val, map_map, zip_map', Nat.lt_irrefl, false_and, ite_true, ite_false]; split <;> rfl
  have kd : ((((range' 1 k).map fun i => o.H DomainTagNumber.it [vt.w i, vf.w 1]).zip w.kids).all fun y => y.2.ok o P g w y.1) := by simp [w, g, zip_map', Kid.ok, unOk]
  have ok : w.ok o P g ((range' 1 k).map fun i => o.H DomainTagNumber.it [vt.w i, vf.w 1]) ∧ w.t o g = vf.w (2 + m) := by
    simp only [Wit.ok, Wit.t, kd, top]
    obtain rfl | ⟨rfl, c1, c2⟩ := c
    · simpa [g, w] using (cons.inj hf).1.symm
    have z : m * n ≠ 0 := Nat.ne_of_gt (Nat.mul_pos c1 c2)
    have j : ∀ l : List Nat, (l.flatMap fun i => [vf.w (2 + (i + 1)), vf.w (2 + i)]) = l.flatMap (fun i => [p i, q i]) → ∀ i ∈ l, vf.w (2 + (i + 1)) = p i ∧ vf.w (2 + i) = q i := fun l => by induction l <;> simp_all
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hf
    have hs' := fun i h => cons.inj (hs i h).2.2
    have := copies_ok (o := o) (s := fun i => (sls n e).map fun s => ((vs i).w s, (vs i).b s)) (y := fun i => vf.w (2 + i)) (n := n) (by simp [sls]) m 0 fun i h => by
      have h := Nat.zero_add m ▸ h; have a := j _ hf i (mem_range.2 h); simp only [a.1, a.2, ← (hs' i h).1, ← (cons.inj (hs' i h).2).1, ch_val]
    have f0 : vf.w (2 + 0) = zero o := by have := f1 _ (.head _); rw [show (m != 0) = true by simp; omega] at this; exact eq_of_beq this
    simp only [f0, Nat.zero_add] at this
    have cp : (w.cp o g).1 = vf.w (2 + m) ∧ (w.cp o g).2.1 := by simp only [Wit.cp, Wit.sv, w, g, Nat.mul_div_cancel_left _ c1, map_flatMap, map_map]; exact this
    have sl : w.slots.all (·.ok o true e u) := all_eq_true.2 (forall_mem_flatMap.2 fun i h => forall_mem_map.2 fun s a => by
      have h : i < m := by simpa using h
      exact (cons.inj (cons.inj (hs' i h).2).2).1 ▸ slD_ok fun _ b => (hs i h).1 _ (mem_flatMap.2 ⟨s, a, b⟩))
    simp only [cp.1, cp.2]; simp only [g, z, ite_false, Nat.lt_irrefl, show w.u = u from rfl, sl]; simp [w, sls, Function.comp_def, map_const']
  refine ⟨.baseStep (.n g _ w) :: _, ?_, fun us v h => have a := kids_okDebt v _ fun i m => ⟨hk i m, h i m⟩; ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨all_eq_true.2 (forall_mem_map.2 fun i m => contains_iff_mem.2 ?_), ok.1⟩, a.1⟩, ok.2 ▸ .head _⟩⟩
  · simp only [stps, flatMap_cons, flatMap_map, nil_append]; exact flatMap_eq_nil_iff.2 fun _ _ => rfl
  · rw [map_inj_left.1 ht.2 i m]; exact a.2.2 i m
end LedgerRules.RecursiveRows.WideDebts
namespace CompiledCircuits.FrameRows
open TowerField RowChecker Leaf LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.Safe LedgerRules.RecursiveRows.RecursiveSoundness
variable {Lg : Calls} {I : Inst} {x : Ob} {T : Array RowChecker.Row} {fd : RowChecker.Row → Nat}
/-- ROWS => Ev.Ok. m = the header that Check hashes; its root is H_it(tree, anchor); y has a stamp's id. The conclusion is LostHeader, or a preimage of the simulation trapdoor's public target, or the hypothesis of whole_debts. -/
theorem ev_ok {P Hs d alg X κ ka vr c p m y ls a row} {l : List ODebt} (on : ∀ c, P.off c = false) (g : ∀ x ∈ l, GoodRank I P Hs d alg X κ ka x) (k : Links (l.map (·.1))) (u : y ∈ l.map (·.1)) (e : kx (fV realC) 0 m.1 m.2 ka = d4 y.2 169)
    (i : κ (y.2 173) = 0) (r : decW (d4 (m : Nat × (Nat → K)).2 6) = WideDebts.it I.o (LedgerRules.RecursiveRows.parts I.o c ls).1 a) : let v : WideDebts.Ev W4 := ⟨ls, a, row, l.flatMap (·.2.2)⟩
    (∀ y ∈ p, y.2.2 = a) → (v.els I.o P p).map (·.1) ⊆ ls.flatten → (∀ y ∈ p, ∀ x, row y.1 = some x → vr x.1 x.2) →
    LostHeader ka m (l.map ODebt.two) ∨ (∃ z ∈ WideDebts.stps I.o P v.l, X.tf z.2.1) ∨ v.Ok I.o P Hs d alg X vr c p ∧ WideDebts.stps I.o P v.l = [] := fun h1 h2 h3 => (derivedDebt g k u e).imp_right fun z =>
  Classical.or_iff_not_imp_left.2 fun n => ⟨⟨z.1, h1, r ▸ i ▸ z.2, h2, h3⟩, List.eq_nil_iff_forall_not_mem.2 fun y m => n ⟨y, m, (WideDebts.stp_ok on z.1 y m).1⟩⟩
variable (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) (s : SatT Lg T x)
include hL s
theorem idW {n} (k : CompiledCircuits.check T x.1.cap (stmW x.1.g n) fd x.1.p x.1.L = true) : x.2 173 = x.1.g.id :=
  let ⟨z, u, _⟩ := check_sat hL (fun _ _ => []) s.1 s.2.1 k s.2.2; (u 4 _ rfl).trans ((xr_v ..).1 (z _ (.head _)))
theorem wide_appDebt {P Hs d alg X κ ns k m n e y u t p q a} (f : Frm x ns) (b : x.1.pub) (i : κ x.1.g.id = 0) (g : ∀ o ∈ x.1.g.ks, κ (x.σ o 0) = 0) (j : x.1.g.kids = k) (c : m = 0 ∨ m = k ∧ 0 < k ∧ 0 < n)
    (h : wideC P I.cv T fd x.1.cap k m n e x.1.F y u t p q a = true) : ∃ r, WideDebts.stps I.o P r = [] ∧ AppDebt I P Hs d alg X κ x 300 r := by
  simp only [wideC, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  let V := fun c => decW (mapD x.2 c)
  have h2 := relT hL s (tp_nat k) h2; have h4 := relT hL s (fn_nat m) h4
  rw [grpFlat, List.map_map, List.map_cons, List.map_map] at h2; rw [List.map_append, List.map_take, f.2.2] at h4
  obtain ⟨r, z, w⟩ := WideDebts.wide_okDebt (P := P) (vk := fun i => wit (a i).2 decW x.2) (Hs := Hs) (X := X) (d := d) (alg := alg) (r := fun i => decW (d4 (x.σ (1000 * i)) 6)) (t := V ∘ t) (p := V ∘ p) (q := V ∘ q) (x := V y) (u := V u) (z := decW (d4 (x.σ 0) 300)) c
    (fun i m => by
      have := relT hL s (kd_nat P) (h1 i m); have m := List.mem_range'_1.1 m; obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [List.map_append, List.map_append, List.map_take, List.map_drop, f.2.2, show 10 * (i + 1) - 6 = 10 * i + 4 by omega] at this
      have e := slotFlatMap (f := fun o => d4 (x.σ o) 6) (g := fun o => kx (fV realC) 0 (ln ns o) (x.σ o) x.1.g.ka) (a := (x.σ · 0)) (b := (x.σ · 1)) x.1.g.ks i (by simp [Cfg.ks]; omega)
      rw [show List.drop (10 * i + 4) _ = _ from rfl] at this; erw [e] at this; simp only [Cfg.ks, List.getElem_map, List.getElem_range] at this; rw [Nat.mul_succ]; exact this)
    h2 (fun i m => relT hL s (sl_nat n e) (h3 i (List.mem_range.2 m))) (by
      refine ⟨h4.1, h4.2.1, h4.2.2.trans (congrArg (_ :: ·) ?_)⟩
      refine (congrArg _ (grpFlat _ _)).trans ?_
      split <;> simp only [List.map_cons, List.map_nil, List.map_flatMap] <;> rfl)
  exact ⟨r, z, fun us v h => i ▸ w us v fun i m => have m := List.mem_range'_1.1 m; have n := List.mem_map.2 ⟨i - 1, List.mem_range.2 (by omega), by omega⟩; g (1000 * i) n ▸ h b _ n⟩
#print axioms wide_appDebt
#print axioms ev_ok
end CompiledCircuits.FrameRows
