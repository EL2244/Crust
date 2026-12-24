import ServiceJoin.CallLists
import ServiceJoin.OwnHistorySteps
namespace CompiledCircuits.FilledTables
open TowerField LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.Safe CompiledCircuits.FrameRows List
section
variable {o : LedgerRules.Ops W4} {P : Par} {E : ℕ → W4} {v : Vars W4 U Bool} {«D» : Cs W4}
theorem ev_ofJ : ∀ {p x}, evL o x p ⊆ D → CachedHistory.Ev o D x p
  | [], _, _ => trivial | _ :: _, _, h => ⟨h (.head _), ev_ofJ (cons_subset.1 h).2⟩
theorem full_ofJ {g} : ∀ {k i}, fullL o g k i ⊆ D → Full o D g k i
  | 0, _, _ => trivial | _ + 1, _, h => have z := append_subset.1 (cons_subset.1 h).2; ⟨h (.head _), full_ofJ z.1, full_ofJ z.2⟩
theorem page_ofJ {g} (h : pageL o g ⊆ D) : Page o 5 D g := have z := append_subset.1 h; ⟨full_ofJ z.1, fun _ l => z.2 (mem_map_of_mem (mem_range.2 l))⟩
theorem at8J {g : ℕ → Cs W4} (h : (range 8).flatMap g ⊆ D) {i} (l : i < 8) : g i ⊆ D := fun _ m => h (mem_flatMap.2 ⟨i, mem_range.2 l, m⟩)
end
end CompiledCircuits.FilledTables
/-! Join: the glue texts of hv, up, dv are natural; on values, with their calls in D, they give the steps hv, up, dv of the join. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.Jn
open CompiledCircuits List LedgerRules.RecursiveRows Safe CachedHistory CompiledCircuits.ListInstance CompiledCircuits.FilledTables
section
variable {W N B W' N' B' : Type} {f : Fn W N B W' N' B'} {A : Alg W N B} {A' : Alg W' N' B'} (h : Hom f A A') {E : Nat → W4} (v : Vars W N B)
def RgA.map (f : Fn W N B W' N' B') (r : RgA W N) : RgA W' N' := ⟨f.n r.lo, f.n r.x, f.n r.t, f.w r.ka, f.w r.L⟩
include h
theorem h1_hom (r : RgA W N) : f.w (r.h1 A) = (r.map f).h1 A' := by simp only [RgA.h1, sgA, h.H, h.n2, map_cons, map_nil, RgA.map]
theorem h2_hom (r : RgA W N) : f.w (r.h2 A) = (r.map f).h2 A' := by simp only [RgA.h2, unA, h.H, h.n2, map_cons, map_nil, RgA.map]
theorem vow_hom (r : RgA W N) : f.w (r.vow A) = (r.map f).vow A' := by simp only [RgA.vow, prA, h.H, map_cons, map_nil, h1_hom h, h2_hom h]
theorem wk_hom (o r) : ∀ n, wkA A' (CompiledCircuits.after f v) o (r.map f) n = (wkA A v o r n).map f
  | 0 => rfl | n+1 => by rw [wkA, wk_hom o r n]; simp only [wkA, RgA.map, h.add, h.bits, h.sel, h.H, h.n, map_cons, map_nil]; rfl
theorem fo_hom (b a w) : foA A' (f.b b) (a.map f) (w.map f) = (foA A b a w).map f := by simp only [foA, ← h1_hom h]; simp only [RgA.map, h.selN, h.lt, h.sel, prA, h.H, map_cons, map_nil]
theorem in_hom (n) : ∀ i, inA A' (CompiledCircuits.after f v) n i = Prod.map (Prod.map f.n (RgA.map f)) (RgA.map f) (inA A v n i)
  | 0 => by simp only [inA, Prod.map_apply, RgA.map, h.cN, h.z]; rfl
  | i+1 => by
    rw [inA, in_hom n i]; simp only [inA, Prod.map_apply, Prod.map_fst, Prod.map_snd, wk_hom h, show ∀ j, (CompiledCircuits.after f v).b j = f.b (v.b j) from fun _ => rfl, fo_hom h, ← h1_hom h]
    simp only [RgA.map, RgA.sel, h.selN, h.sel, h.cN]; rfl
theorem md_hom (n i) : mdA A' (CompiledCircuits.after f v) n i = (mdA A v n i).map f := by rw [mdA, in_hom h]; exact wk_hom h ..
theorem en_hom (n i) : enA A' (CompiledCircuits.after f v) n i = (enA A v n i).map f := by rw [enA, in_hom h, md_hom h]; exact fo_hom h ..
theorem pg_hom (g) : f.w (pgA A v g) = pgA A' (CompiledCircuits.after f v) fun i => f.w (g i) := by simp only [pgA, h.climb, full_hom h, pth_hom]
theorem dvT_hom : f.w (dvT A E v) = dvT A' E (CompiledCircuits.after f v) := by simp only [dvT, h.sel, cw_hom h]; rfl
end
variable (P : Par) (E : Nat → W4)
theorem hv_nat (n) : (hvR P E n).Natural := fun {_ _ _ _ _ _ f _ _} h v => have l := lf_hom (P := P) h v (v.w 4) n
  ⟨by show _ = mapC f _; simp only [hvR, hsA, mapC, map_cons, map_append, map_map, Chk.map, h.tt, h.z, ancOf_hom h, show (CompiledCircuits.after f v).w 4 = f.w (v.w 4) from rfl, l]
      exact congrArg _ (congrArg _ (congrArg₂ _ (map_congr_left fun i _ => by simp only [hvK, Function.comp, h.not]; rfl) rfl)), rfl,
   by simp only [hvR, hsA, hvF, sgA, prA, apply_ite f.w, h.H, map_cons, map_nil, pad_hom h, full_hom h, ancOf_hom h, h.sel, h.z, h.n2, pws_hom h]; rfl⟩
theorem up_nat : (upR E).Natural := fun {_ _ _ _ _ _ f _ _} h v =>
  ⟨by show _ = mapC f _; simp only [upR, upK, fA, prA, mapC, map_cons, map_nil, map_flatMap, Chk.map, h.tt, h.sel, h.z, h.climb, pg_hom h, dvT_hom h, pth_hom, h.Hb, h.H, h.n2, h.not, h.le]; rfl, rfl,
   by simp only [upR, upO, fA, prA, h.H, map_cons, map_nil, h.sel, pg_hom h, cr_hom h, h.Hb, h.n2, h.z]; rfl⟩
theorem dv_nat (n) : (dvR E n).Natural := fun {_ _ _ _ _ _ f _ _} h v =>
  ⟨by show _ = mapC f _; simp only [dvR, dvK, mapC, apply_ite f.b, map_cons, map_nil, map_flatMap, Chk.map, h.tt, h.sel, h.climb, pg_hom h, dvT_hom h, pth_hom, h.not, h.le, h.cN, vow_hom h, h2_hom h]
      exact congrArg _ (congrArg _ (congrArg (flatMap · _) (funext fun i => by simp only [dvK, in_hom h, md_hom h]; rfl))), rfl,
   by simp only [dvR, h.H, map_cons, map_nil, h.sel, h.z, pg_hom h, cr_hom h]
      exact congrArg (fun g => [_root_.LedgerRules.ChainCircuits.Alg.H _ 1025 [_, _, pgA _ _ g], _]) (funext fun i => by simp only [dvO, en_hom h, h.sel, vow_hom h]; rfl)⟩
variable {P E} {o : Ops W4} {D : Cs W4} {v : Vars W4 U Bool} {d : Nat} (hP : P.Ok) (hE : ∀ k ≤ 8, CachedHistory.cw (val o) E k = emp o k)
theorem pg_of {f g} (s : pgL o v f g ⊆ D) : Pg o 5 D f g (pgA (val o) v f) (pgA (val o) v g) := by
  simp only [pgL, append_subset] at s
  exact ⟨full_ofJ s.1, full_ofJ s.2.1, pth v 10 5, by simp [pth], by rw [pgA, full_val]; exact (ev_ofJ s.2.2.1).up, by rw [pgA, full_val]; exact (ev_ofJ s.2.2.2).up⟩
theorem at_of {x e t} (s : evL o x (pth v e 8) ⊆ D) (q : (val o).climb 1026 x (pth v e 8) = t) : At o 5 D t x := ⟨_, by simp [pth], q ▸ (ev_ofJ s).up⟩
theorem ok_iff : (∀ g x y : _, (Chk.eqW g x y : Chk W4 U Bool).ok = true ↔ (g = true → x = y)) ∧ (∀ g x y : _, (Chk.eqN g x y : Chk W4 U Bool).ok = true ↔ (g = true → x = y)) ∧ (∀ g x : _, (Chk.isT g x : Chk W4 U Bool).ok = true ↔ (g = true → x = true)) ∧
    (∀ x y, (val o).le x y = true ↔ x ≤ y) ∧ (∀ x, (val o).not x = true ↔ x = false) ∧ (val o).tt = true :=
  ⟨fun g _ _ => by cases g <;> simp [Chk.ok], fun g _ _ => by cases g <;> simp [Chk.ok], fun g _ => by cases g <;> simp [Chk.ok], by simp [Alg.le, val], by simp [val], rfl⟩
include hE
theorem up_step {y q} (h : (upR E).Holds o v y q) (k : Der o P true d 5 D (crA (val o) v 1)) (k' : Der o P true d 5 D (crA (val o) v 4)) (s : ListInstance.upL o v ⊆ D) : ∃ r, q = [r, crA (val o) v 1, crA (val o) v 4] ∧ Der o P true d 5 D r := by
  have a := h.1; have ⟨w, n, t, le, nt, tt⟩ := ok_iff (o := o)
  simp only [upR, upK, forall_mem_cons, forall_mem_flatMap, map_cons, map_nil, w, t, le, nt, tt, forall_const, dvT, hE 8 (Nat.le_refl _), mem_range] at a
  simp only [ListInstance.upL, cons_subset, append_subset] at s
  refine ⟨_, h.2.2.symm, .upS k k' s.1 s.2.1 (by rw [← a.1]; cases v.b 2 <;> cases v.b 0 <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)) (fun i z => ?_) (a.2.1 ▸ pg_of s.2.2.2.1 :) s.2.2.1⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, -⟩ := a.2.2 i z
  have s := at8J s.2.2.2.2 z; simp only [cons_subset] at s; obtain ⟨s1, s2, s3, s4, s5⟩ := s
  have im := fun x => at_of s5 (a4 x)
  simp only [upO, fA] at a5 a6 ⊢
  cases bn : v.b (20 + 16 * i + 5); cases ex : v.b (20 + 16 * i + 4); cases op : v.b (20 + 16 * i + 2); cases x : v.b (20 + 16 * i + 1); cases v.b (20 + 16 * i)
  · exact .drop
  · exact .keep
  · exact .take (im x)
  · replace a5 := a5 op; replace a6 := a6 op; replace im := im (a1 op)
    cases mg : v.b (20 + 16 * i + 3) <;> rw [mg] at a5 a6 s2 s3 s4
    · rw [← a8 mg] at s3 a6; exact .ap (a7 op) s2 s3 s4 a5 (a6 ▸ im :)
    · have e : pr (v.w (20 + 16 * i + 4)) (v.w (20 + 16 * i + 5)) = pp o (sg ..) (sg ..) := congrArg₂ pr ((a9 mg).trans a5.symm) ((b1 mg).trans a6.symm)
      exact .mg (a7 op) (cons_subset.2 ⟨(e ▸ s1 :), cons_subset.2 ⟨s2, cons_subset.2 ⟨s3, nofun⟩⟩⟩) (congrArg (CachedHistory.hc o) e :) s4 a5 (a6 ▸ im :)
  · exact b2 ex ▸ .ex s1 (b3 ex ▸ im (a2 ex) :)
  · exact .bn s1 (b5 bn) (b4 bn ▸ im (a3 bn))
omit hE in
theorem wk_of {e r} : ∀ n, wkL o P v e r n ⊆ D → Walk o P true D (rg r) n (rg (wkA (val o) v e r n))
  | 0, _ => .nil
  | n+1, s => by
    rw [wkL, range_succ, map_append, append_subset] at s
    have i := wk_of n s.1; rw [wkA]
    cases v.b (e + n)
    · exact .off (by rw [show (val o).add _ ((val o).bits [false]) = _ from UInt64.add_zero _]; exact i)
    · exact .on i (s.2 (.head _))
variable (o v) in
def aO (n : Nat) : Nat → Option (Jn.Rg W4) | 0 => none | i+1 => if v.b (at_ n (i+1)) then aO n i else some (rg (enA (val o) v n i))
omit hE in
theorem a_inv {n} : ∀ i, (∀ j < i, (rg (enA (val o) v n j)).f.cs o ⊆ D) → (inA (val o) v n i).1.1 = 1 → ∃ y, aO o v n i = some y ∧ (sg y.x y.t y.L).c o ∈ D ∧ (inA (val o) v n i).1.2 = ⟨y.lo, y.x, y.t, y.ka, CachedHistory.hc o ((sg y.x y.t y.L).c o)⟩
  | 0, _, e => nomatch e
  | i+1, s, e => by
    rw [inA] at e ⊢; rw [aO]
    cases g : v.b (at_ n (i+1)) <;> rw [g] at e
    · exact ⟨_, rfl, s i (by omega) (.tail _ (.head _)), rfl⟩
    · exact a_inv i (fun j l => s j (by omega)) e
theorem dv_step {n y q} (h : (dvR E n).Holds o v y q) (k : Der o P true d 5 D (crA (val o) v 4)) (s : dvL o P v n ⊆ D) : ∃ r, q = [r, crA (val o) v 4] ∧ Der o P true d 5 D r := by
  have a := h.1; have ⟨w, m, t, le, nt, tt⟩ := ok_iff (o := o)
  simp only [dvR, dvK, forall_mem_cons, forall_mem_flatMap, map_cons, map_nil, w, m, t, le, nt, tt, forall_const, mem_range] at a
  simp only [dvL, cons_subset, append_subset] at s
  have c := fun i z => at8J (i := i) s.2.2.2 z; simp only [cons_subset, append_subset] at c
  have ld : ∀ i < 8, Load o 5 D (dvT (val o) E v) (rg (ldA v (at_ n i))) := fun i z => by
    obtain ⟨a1, a2, a3, -⟩ := a.2.2 i z; obtain ⟨-, -, c1, -, c2, -⟩ := c i z
    cases x : v.b (at_ n i + 1)
    · exact .inr ⟨a3, .inr (a2 x).symm⟩
    · have := at_of c2 (a1 x); revert this; cases v.b (at_ n i + 2)
      · exact fun u => .inr ⟨a3, .inl ⟨c1 (.tail _ (.tail _ (.head _))), u⟩⟩
      · exact fun u => .inl ⟨c1, u⟩
  have fo : ∀ i < 8, Fold o D (aO o v n i) (rg (mdA (val o) v n i)) (rg (enA (val o) v n i)) := fun i z => by
    obtain ⟨-, -, -, a1, a2, a3, -⟩ := a.2.2 i z; obtain ⟨c1, c2, -⟩ := c i z
    rw [enA]; cases x : v.b (at_ n i + 3)
    · exact .inl rfl
    · obtain ⟨y, p, u, e⟩ := a_inv i (fun j l => (c j (by omega)).2.2.2.1) ((a1 x).trans a.2.1)
      rw [if_neg (by rintro rfl; cases p), le] at a3; rw [e] at a2 a3 c1 ⊢
      exact .inr ⟨y, p, a2 x, a3 x, cons_subset.2 ⟨c1, cons_subset.2 ⟨u, cons_subset.2 ⟨c2, nofun⟩⟩⟩, by simp only [foA, rg, Rg.fo, val, decide_eq_true_eq]; rfl⟩
  refine ⟨_, h.2.2.symm, .dvS (t := dvT (val o) E v) (n := n) (s := fun i => (aO o v n i, rg (enA (val o) v n i))) ?_ (fun i z => ?_) (fun i z => ?_) (a.1 ▸ pg_of s.2.2.1) s.2.1⟩
  · rw [dvT, hE 8 (Nat.le_refl _)]; cases v.b 1; exacts [.inl ⟨k, s.1⟩, .inr ⟨rfl, rfl, rfl⟩]
  · have wk := wk_of n (c i z).2.2.2.2.2
    cases i
    · obtain e | ⟨_, e, -⟩ := fo 0 z; exact ⟨rfl, _, ld 0 z, by show Walk _ _ _ _ _ _ (rg _); rw [e]; exact wk⟩; cases e
    · next i =>
      refine ⟨_, _, ?_, wk, fo _ z⟩
      have := ld _ z; simp only [aO, inA]; cases v.b (at_ n (i+1)); exacts [.inr ⟨rfl, this⟩, .inl ⟨rfl, rfl⟩]
  · rw [dvO]; cases v.b (at_ n i + 4); exacts [.inl rfl, .inr ⟨(c i z).2.2.2.1, rfl⟩]
include hP
theorem hv_step {n y q} (h : (hvR P E n).Holds o v y q) (k : ∀ j < 4, v.b (10 + 12 * j) = true → Srv o d D (v.n (10 + 12 * j)) (v.w (10 + 12 * j)) (v.w 1) (v.w (10 + 12 * (j+4)))) (s : hvL o P v n ⊆ D) :
    ∃ r, q = [r, o.H 1042 (v.w 1 :: pws (val o) v)] ∧ Der o P true d 5 D r := by
  have a := h.1; have ⟨w, m, t, le, nt, tt⟩ := ok_iff (o := o)
  simp only [hvR, hvK, forall_mem_cons, forall_mem_append, forall_mem_map, w, m, nt, tt, forall_const, mem_range] at a
  simp only [hvL, cons_subset, append_subset] at s
  refine ⟨_, h.2.2.symm, ?_⟩
  rw [full_val, pad_val hE _ _ (Nat.le_refl _)]
  refine .hvS s.1 ⟨_, s.2.2.1, show unlift o P (hsA (val o) P v) _ = _ from a.1 ▸ lf_ok hP _ _ a.2.2.2⟩ (fun j _ => ?_) (page_ofJ s.2.2.2.1) s.2.1
  simp only [hvF]; split
  · next z =>
    cases b : v.b (10 + 12 * j); exact .inl rfl
    refine .inr ⟨_, _, _, _, k j z b, fun _ u => s.2.2.2.2 (mem_flatMap.2 ⟨j, mem_range.2 z, u⟩), ?_⟩
    cases x : v.b (10 + 12 * j + 3); exacts [.inr ⟨a.2.2.1 j z x, rfl⟩, .inl rfl]
  · split; exacts [.inl a.2.1, .inl rfl]
end LedgerRules.ChainCircuits.Jn
