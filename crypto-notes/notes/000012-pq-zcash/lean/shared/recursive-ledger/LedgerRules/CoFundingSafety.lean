import LedgerRules.CoFundingDevice
import LedgerRules.WordEvents
/-! Shares: every press is funded by what it shows; every output, the cap and the payout of vbal are funded once; no sink. Any hash, up to a collision. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
def X (f : U × U × U → U) (l : Sh) : Int := (l.map fun y => ((f y).toNat : Int)).sum
theorem X_nn (f l) : 0 ≤ X f l := by unfold X; induction l <;> simp only [map_cons, sum_cons, map_nil, sum_nil] <;> omega
theorem X_of {α} (f) (lo : α → Nat) (l : Sh) (S : List α) (h : S.Pairwise fun a b => UInt64.ofNat (lo a) ≠ .ofNat (lo b)) :
    (S.map fun a => X f (l.of (lo a))).sum ≤ X f l := by
  induction S generalizing l with
  | nil => exact X_nn ..
  | cons a S ih =>
    have := ih (l.filter (·.1 != .ofNat (lo a))) h.of_cons
    rw [map_congr_left (g := fun b => X f (l.of (lo b))) fun b m => by
      rw [Sh.of, Sh.of, filter_filter]; congr 1; refine filter_congr fun y _ => ?_
      have := rel_of_pairwise_cons h m
      by_cases e : y.1 = .ofNat (lo b) <;> simp [e, this.symm]] at this
    have s : X f l = X f (l.of (lo a)) + X f (l.filter (·.1 != .ofNat (lo a))) := by
      clear this; unfold X Sh.of
      induction l with
      | nil => rfl
      | cons y l ih => by_cases e : y.1 = .ofNat (lo a) <;> simp [e] at ih ⊢ <;> omega
    simp only [map_cons, sum_cons]; omega
theorem sum_own {α} (own : α → Prop) (g k : α → Int) (v : Int) (S : List α) (p : S.Pairwise fun a b => ¬(own a ∧ own b))
    (kn : ∀ a, 0 ≤ k a) (h : ∀ a ∈ S, (own a → g a ≤ v) ∧ (¬own a → g a ≤ k a)) :
    ((∃ a ∈ S, own a) → (S.map g).sum ≤ (S.map k).sum + v) ∧ ((∀ a ∈ S, ¬own a) → (S.map g).sum ≤ (S.map k).sum) := by
  induction S with
  | nil => simp
  | cons a S ih =>
    have ih := ih p.of_cons fun b m => h b (.tail _ m); have ha := h a (.head _); have := kn a
    simp only [map_cons, sum_cons]
    refine ⟨fun ⟨b, m, w⟩ => ?_, fun n => by have := ha.2 (n a (.head _)); have := ih.2 fun b m => n b (.tail _ m); omega⟩
    by_cases e : own a
    · have := ha.1 e; have := ih.2 fun b m w => rel_of_pairwise_cons p m ⟨e, w⟩; omega
    · have := ha.2 e; have := ih.1 ⟨b, (mem_cons.1 m).resolve_left fun x => e (x ▸ w), w⟩; omega

variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {D : List (Call W)}
variable (o P) in
def fundC (F : FReq W) : List (Call W) := F.op.map (fun e => (DomainTagNumber.shr, shA o P e)) ++ F.tl.toList.flatMap fun t =>
  (DomainTagNumber.B, t.2.1) :: feeC o (kOf (val o) t.2.2.2.1 t.2.2.1) t.2.2.2.2.1 t.2.2.2.2.2 :: (DomainTagNumber.k, [t.2.2.2.1, t.2.2.1]) :: linkC o P t.1
variable (o P) in
/-- a run of signF under authority word p.1 -/
structure RanF (D : List (Call W)) (p : W × FReq W) : Prop where
  dev : ∃ ks, DevF o P D (p.2.q.tau.getD p.1) p.2.q ks
  calls : fundC o P p.2 ⊆ D
  cks : ∀ y ∈ p.2.cks o P, y.2 = true
variable (o P) in
/-- what press F pays into the note with commitment cm -/
def into (cm : W) (F : FReq W) : Int := (((F.pays o P).filter (·.1.cm o = cm)).map (·.2)).sum
def Apart (a b : W × FReq W) : Prop := ∀ k ∈ rng a.2.q, k ∉ rng b.2.q
variable (c : Cx o P D) {Au : Auth} {N : Slot o P Hs} {Sg : W × W → Prop} {z : WB W} {p p' : W × FReq W} {S : List (W × FReq W)}
include c
theorem Cx.ranF {chk sd F y} (h : ChainCircuits.signF o P Au chk sd F = some y) (k : devC N.sc (Au.au o sd) F.q ++ fundC o P F ⊆ D) :
    RanF o P D (Au.au o sd, F) ∧ y.1 = F.q.display o P ∧ ∀ s ∈ y.2, F.q.tau = none ∧ s = (Au.au o sd, F.q.msg o P) := by
  obtain ⟨a, b, d⟩ := c.signF (N := N) (Dp := y.1) (ss := y.2) (q := F.q) h (append_subset.1 k).1
  refine ⟨⟨⟨_, d⟩, (append_subset.1 k).2, fun y m => ?_⟩, a, b⟩
  unfold ChainCircuits.signF at h; split at h
  · next t => simpa [c.ok.on] using all_eq_true.1 t y (mem_append_right _ m)
  · cases h
theorem Cx.sh (r : RanF o P D p) (r' : RanF o P D p') {th l l'} (e : p.2.sh? o P th = some l) (e' : p'.2.sh? o P th = some l') : l = l' := by
  obtain ⟨a, f, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨b, f', rfl⟩ := Option.map_eq_some_iff.1 e'
  have := (c.nc.args (r.calls (mem_append_left _ (mem_map_of_mem (mem_of_find?_eq_some f))))
    (r'.calls (mem_append_left _ (mem_map_of_mem (mem_of_find?_eq_some f'))))
    ((beq_iff_eq.1 (find?_some f :)).trans (beq_iff_eq.1 (find?_some f' :)).symm)).2
  simp only [shA, uN_on c.ok.on, cons.injEq] at this
  exact map_injective_iff.2 (fun x y e => by have := c.num.pk e; exact Prod.ext this.1 (Prod.ext this.2.1 this.2.2.1)) this.2
/-- one word, one list: the holder pays the rest of v, the others their entries -/
theorem Cx.once (h : BOk Au N Sg D z) (rs : ∀ p ∈ S, RanF o P D p ∧ p.2.q.hd = z.b.toHd) (ap : S.Pairwise Apart) (f th j) (g : W × FReq W → Int)
    {v b : Int} (b0 : 0 ≤ b) (k : ∀ p ∈ S, g p = 0 ∧ (j ∈ rng p.2.q → b ≤ v) ∨ X f (p.2.sh o P th) ≤ b ∧
      if j ∈ rng p.2.q then ((p.2.sh? o P th).isSome || p.2.whole) ∧ g p = v - X f (p.2.sh o P th) else g p = X f ((p.2.sh o P th).of p.2.q.lo)) :
    ((∃ p ∈ S, j ∈ rng p.2.q) → (S.map g).sum ≤ v) ∧ ((∀ p ∈ S, j ∉ rng p.2.q) → (S.map g).sum ≤ b) := by
  obtain ⟨L, hb, pv, hL⟩ : ∃ L : Sh, X f L ≤ b ∧ (L = [] ∨ ∃ q ∈ S, q.2.sh? o P th = some L) ∧ ∀ p ∈ S, X f (p.2.sh o P th) ≤ b → ∀ l, p.2.sh? o P th = some l → l = L := by
    by_cases e : ∃ p ∈ S, X f (p.2.sh o P th) ≤ b ∧ ∃ l, p.2.sh? o P th = some l
    · obtain ⟨p, m, x, l, e⟩ := e
      exact ⟨l, by simpa [FReq.sh, e] using x, .inr ⟨p, m, e⟩, fun q n _ _ e' => c.sh (rs q n).1 (rs p m).1 e' e⟩
    · exact ⟨[], b0, .inl rfl, fun p m x l u => (e ⟨p, m, x, l, u⟩).elim⟩
  have lo : ∀ p ∈ S, p.2.q.lo ∈ rng p.2.q ∧ p.2.q.lo < z.c := fun p m => by
    obtain ⟨_, d⟩ := (rs p m).1.dev
    have r : p.2.q.lo ∈ rng p.2.q := mem_range'_1.2 (by have := length_pos_iff.2 d.raw.1; omega)
    exact ⟨r, (c.shownF h d (rs p m).2).sub _ r⟩
  have a := X_of f (·.2.q.lo) L S (ap.imp_of_mem fun {a b} ma mb r e => by
    have _ := (c.cells h).2; have := congrArg UInt64.toNat e; have x := lo a ma; have y := lo b mb
    simp only [UInt64.toNat_ofNat'] at this
    exact r _ x.1 ((show b.2.q.lo = a.2.q.lo by omega) ▸ y.1))
  have s := sum_own (j ∈ rng ·.2.q) g (fun a => X f (L.of a.2.q.lo)) (v - X f L) S (ap.imp fun r w => r _ w.1 w.2) (fun _ => X_nn ..) fun p m => by
    have := X_nn f (L.of p.2.q.lo)
    rcases k p m with ⟨e, w⟩ | ⟨x, e⟩
    · exact ⟨fun t => by have := w t; omega, fun _ => by omega⟩
    · have u := hL p m x
      refine ⟨fun t => ?_, fun t => ?_⟩
      · rw [if_pos t] at e; rw [e.2, FReq.sh]; cases el : p.2.sh? o P th with
        | some l => rw [u l el]; exact Int.le_refl _
        | none =>
          rcases pv with rfl | ⟨q, mq, eq⟩
          · exact Int.le_refl _
          have w := e.1; have := lo q mq
          simp only [el, FReq.whole, SReq.hi, (rs p m).2, Option.isSome_none, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at w
          refine (Pairwise.forall_of_forall_of_flip (R := fun a b => a ≠ b → Apart a b) (fun _ _ n => (n rfl).elim)
            (ap.imp fun {_ _} r _ => by exact r) (ap.imp fun {_ _} r => by exact fun _ k x y => r k y x) mq m (fun x => by rw [x, el] at eq; cases eq) _ this.1 (mem_range'_1.2 (by unfold WB.c at this; omega))).elim
      · rw [if_neg t] at e; rw [e, FReq.sh]; cases el : p.2.sh? o P th with
        | none => exact this
        | some l => rw [u l el]; exact Int.le_refl _
  exact ⟨fun e => by have := s.1 e; omega, fun e => by have := s.2 e; omega⟩
theorem Cx.at_ks (h : BOk Au N Sg D z) {j i th} {n : Note W} (a : At o P D z.b.As j i (o.H DomainTagNumber.ao [th, n.cm o])) (m : (DomainTagNumber.ao, [th, n.cm o]) ∈ D)
    (nc : noteC o n ⊆ D) : j < z.c ∧ (z.ks o P j)[i]? = some (.out (n.cm o) n.v) := by
  obtain ⟨l, as, a, b, d, e, g⟩ := a
  have lt : j < z.c := (List.getElem?_eq_some_iff.1 a).1
  obtain ⟨u, f⟩ := c.bodyO h lt
  exact ⟨lt, c.cond u b d e (by rw [← f, WB.A, getD_eq_getElem?_getD, a]; rfl) g ⟨⟨_, m, rfl⟩, _, _, nc (.head _), rfl⟩⟩
theorem Cx.outs_nd (h : BOk Au N Sg D z) : ((z.mv o P).outs.map (·.1)).Nodup := by
  simpa [WB.mv, Function.comp_def] using (nodup_append.1 ((h.words c).1 ▸ (h.loc c).1)).1
omit c in
theorem nd_sub {l m : List (W × Nat)} (s : l <+~ m) (n : (m.map (·.1)).Nodup) : (l.map (·.1)).Nodup :=
  let ⟨_, a, b⟩ := s; (a.map Prod.fst).nodup_iff.1 (.sublist (b.map Prod.fst) n)
variable (o P) in
def Ent (D : List (Call W)) (As : List W) (F : FReq W) (y : Note W × Int) (j i : Nat) (th : W) : Prop :=
  At o P D As j i (o.H DomainTagNumber.ao [th, y.1.cm o]) ∧ (DomainTagNumber.ao, [th, y.1.cm o]) ∈ D ∧ noteC o y.1 ⊆ D ∧ (F.sh o P th).x ≤ y.1.v.toNat ∧
    if j ∈ rng F.q then ((F.sh? o P th).isSome || F.whole) ∧ y.2 = y.1.v.toNat - (F.sh o P th).x else y.2 = ((F.sh o P th).of F.q.lo).x
omit c in
theorem RanF.ent (r : RanF o P D p) {y} (m : y ∈ p.2.pays o P) : ∃ j i th, Ent o P D p.2.q.hd.As p.2 y j i th := by
  obtain ⟨_, d⟩ := r.dev
  have k := r.cks; simp only [FReq.cks, forall_mem_cons, all_eq_true, decide_eq_true_eq, forall_mem_append, forall_mem_map] at k
  rcases mem_append.1 m with m0 | m0 <;> clear m <;> obtain ⟨a, m, rfl⟩ := mem_map.1 m0
  · obtain ⟨m1, t⟩ := mem_filter.1 m; obtain ⟨x, mx, ma⟩ := mem_flatMap.1 m1
    obtain ⟨j, ej⟩ := getElem?_of_mem mx; obtain ⟨i, ei⟩ := getElem?_of_mem ma
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at t
    obtain ⟨u, v, w⟩ := d.raw.2.2 j i x a ej ei t.1 t.2
    exact ⟨_, i, a.th, u, v, w, k.2.2.1.1 a m, by rw [if_pos (mem_rng.2 ⟨j, x, ej, rfl⟩)]; exact ⟨k.1 a m, rfl⟩⟩
  · obtain ⟨u, v, s, e, g⟩ := d.cond a m
    simp only [condC, cons_subset, append_subset] at s
    exact ⟨a.j, a.i, a.th, ⟨_, _, u, s.2.2.1, s.1, v, e⟩, s.2.1, s.2.2.2, k.2.2.1.2 a m,
      by rw [if_neg (by simp only [rng, SReq.hi, mem_range'_1] at *; omega)]⟩
theorem Cx.place (h : BOk Au N Sg D z) {F F' y y' j i th j' i' th'} (a : Ent o P D z.b.As F y j i th) (b : Ent o P D z.b.As F' y' j' i' th')
    (e : y.1.cm o = y'.1.cm o) : j = j' ∧ th = th' ∧ y.1.v = y'.1.v := by
  have u := c.at_ks h a.1 a.2.1 a.2.2.1; have v := c.at_ks h b.1 b.2.1 b.2.2.1
  have : (j, i) = (j', i') := Decidable.by_contra fun n => by
    have := subperm_fm (fun | .out c v => some (c, v.toNat) | _ => none) (pick (z.ks o P) (range z.c) [(j, i, y.1), (j', i', y'.1)] (·.1) (·.2.1)
      (fun x => .out (x.2.2.cm o) x.2.2.v) (by simpa using n) (by simp [u, v]))
    have nd := c.outs_nd h; rw [c.mv_outs h] at nd
    simpa [e] using nd_sub this nd
  cases this
  obtain ⟨l, as, a1, a2, a3, a4, a5⟩ := a.1; obtain ⟨l', as', b1, b2, b3, b4, b5⟩ := b.1
  cases c.link a2 b2 (Option.some.inj (a1.symm.trans b1))
  cases (c.nc.args a3 b3 (a4.symm.trans b4)).2
  exact ⟨rfl, (c.two a.2.1 b.2.1 (Option.some.inj (a5.symm.trans b5))).1, (Key.out.inj (Option.some.inj (u.2.symm.trans v.2))).2⟩
/-- what is shown as paid is made, at that value, once a screen -/
theorem Cx.pays (h : BOk Au N Sg D z) (r : RanF o P D p) (hd : p.2.q.hd = z.b.toHd) : (p.2.pays o P).map (svn o ·.1) <+~ (z.mv o P).outs := by
  obtain ⟨_, d⟩ := r.dev
  simpa [FReq.pays, FReq.outs, SReq.acts, Function.comp_def] using (c.shownF h d hd).conds
omit c in
theorem one_of {α} (k : α → W) (g : α → Int) (x : W) (l : List α) (n : (l.map k).Nodup) :
    ((l.filter (k · = x)).map g).sum = 0 ∨ ∃ y ∈ l, k y = x ∧ ((l.filter (k · = x)).map g).sum = g y := by
  induction l with
  | nil => exact .inl rfl
  | cons a l ih =>
    have n := nodup_cons.1 n
    by_cases e : k a = x
    · have : l.filter (k · = x) = [] := filter_eq_nil_iff.2 fun b m w => n.1 (e ▸ of_decide_eq_true w ▸ mem_map_of_mem m)
      exact .inr ⟨a, .head _, e, by simp [e, this]⟩
    · simp only [filter_cons, e, decide_false, Bool.false_eq_true, ite_false]
      exact (ih n.2).imp_right fun ⟨y, m, w⟩ => ⟨y, .tail _ m, w⟩
/-- FUNDED ONCE: presses on distinct ranges claim at most the value of any output -/
theorem Cx.out_once (h : BOk Au N Sg D z) (rs : ∀ p ∈ S, RanF o P D p ∧ p.2.q.hd = z.b.toHd) (ap : S.Pairwise Apart) {t} (m : t ∈ (z.mv o P).outs) :
    (S.map (into o P t.1 ·.2)).sum ≤ t.2 := by
  have k : ∀ p ∈ S, into o P t.1 p.2 = 0 ∨ ∃ y j i th, y.1.cm o = t.1 ∧ y.1.v.toNat = t.2 ∧ into o P t.1 p.2 = y.2 ∧ Ent o P D z.b.As p.2 y j i th := fun p u => by
    have s := c.pays h (rs p u).1 (rs p u).2
    refine (one_of (fun y : Note W × Int => y.1.cm o) (·.2) t.1 (p.2.pays o P) (by simpa [Function.comp_def, svn] using nd_sub s (c.outs_nd h))).imp_right fun ⟨y, my, e, w⟩ => ?_
    obtain ⟨j, i, th, g⟩ := (rs p u).1.ent my
    rw [(rs p u).2] at g
    exact ⟨y, j, i, th, e, congrArg Prod.snd (inj_on_of_nodup_map (c.outs_nd h) (s.subset (mem_map_of_mem my)) m e), w, g⟩
  by_cases e : ∃ F y j i th, y.1.cm o = t.1 ∧ Ent o P D z.b.As F y j i th
  · obtain ⟨F, y, j, i, th, e, g⟩ := e
    have := c.once h rs ap (·.2.1) th j (into o P t.1 ·.2) (v := t.2) (b := t.2) (by omega) fun p u =>
      (k p u).imp (⟨·, fun _ => Int.le_refl _⟩) fun ⟨y', j', i', th', e', v, w, g'⟩ => by
        obtain ⟨rfl, rfl, _⟩ := c.place h g g' (e.trans e'.symm)
        rw [w, ← v]; exact g'.2.2.2
    exact (Classical.em _).elim this.1 fun n => this.2 fun p u w => n ⟨p, u, w⟩
  · rw [map_congr_left (g := fun _ => 0) fun p u => (k p u).resolve_right fun ⟨y, j, i, th, a, _, _, g⟩ => e ⟨_, y, j, i, th, a, g⟩]; simp
/-- the fee note that a press holds or pays into is the bundle's: owner, value, cap -/
theorem Cx.fees (h : BOk Au N Sg D z) (r : RanF o P D p) (hd : p.2.q.hd = z.b.toHd) {f} (m : f ∈ p.2.fees) :
    z.fo (z.c - 1) = some (kOf (val o) f.2.1 f.1, f.2.2.1, f.2.2.2) ∧ (DomainTagNumber.k, [f.2.1, f.1]) ∈ D := by
  obtain ⟨_, d⟩ := r.dev
  rcases mem_append.1 m with m0 | m0 <;> clear m
  · have m := Option.mem_toList.1 m0; exact ⟨(c.shownF h d hd).fo f m, d.raw.2.1 f m⟩
  · obtain ⟨t, m, rfl⟩ := mem_map.1 m0
    have s : _ ⊆ D := fun _ y => r.calls (mem_append_right _ (mem_flatMap.2 ⟨t, m, y⟩))
    have k := r.cks; simp only [FReq.cks, forall_mem_cons, Option.mem_toList.1 m, Option.all_some, Bool.and_eq_true, beq_iff_eq, hd] at k
    obtain ⟨⟨⟨_, k1⟩, k2⟩, k3⟩ := k.2.2.2.2.2.1
    simp only [cons_subset] at s
    obtain ⟨⟨a, L, x, mb, q, _, _, g⟩, e⟩ := c.bodyO h (Nat.sub_lt (c.cells h).1 Nat.one_pos)
    rw [c.link s.2.2.2 a (by rw [← e, WB.A, getD_eq_getElem?_getD, WB.c, ← getLast?_eq_getElem?, k1]; rfl)] at k2
    rw [(c.nc.args s.1 mb (k2.symm.trans q)).2, getLast?_concat] at k3
    exact ⟨c.feeo g (show FeeO o P D x (some (_, _, _)) from ⟨s.2.1, Option.some.inj k3⟩), s.2.2.1⟩
omit c in
theorem le_sum {α} {f g : α → Int} {l : List α} (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a l ih => have := h a (.head _); have := ih fun b m => h b (.tail _ m); simp only [map_cons, sum_cons]; omega
/-- fee note and vbal are claimed once: at most w (the cap, without the holder), at most |vbal| -/
theorem Cx.tail_once (h : BOk Au N Sg D z) (rs : ∀ p ∈ S, RanF o P D p ∧ p.2.q.hd = z.b.toHd) (ap : S.Pairwise Apart) :
    let a : Int := (S.map fun p => (p.2.tail o P).1).sum; let v := toInt z.b.vbal
    ((∃ p ∈ S, p.2.q.fee.isSome) → a ≤ (z.vw (z.c - 1)).w.toNat) ∧
    ((∀ p ∈ S, p.2.q.fee = none) → a ≤ (z.vw (z.c - 1)).cap.toNat) ∧ (S.map fun p => sgn v (p.2.tail o P).2).sum ≤ v.natAbs := by
  have l : ∀ p ∈ S, p.2.q.fee.isSome ↔ z.c - 1 ∈ rng p.2.q := fun p m => by
    obtain ⟨_, d⟩ := (rs p m).1.dev; simpa [SReq.chg] using (c.shownF h d (rs p m).2).last
  obtain ⟨th, e⟩ : ∃ th, ∀ p ∈ S, ∀ f ∈ p.2.fees, f.2.1 = th ∧ f.2.2 = ((z.vw (z.c - 1)).w, (z.vw (z.c - 1)).cap) := by
    by_cases e : ∃ p ∈ S, ∃ f, f ∈ p.2.fees
    · obtain ⟨p, m, f, u⟩ := e
      refine ⟨f.2.1, fun q n g v => ?_⟩
      have a := c.fees h (rs p m).1 (rs p m).2 u; have b := c.fees h (rs q n).1 (rs q n).2 v
      refine ⟨(c.two b.2 a.2 (congrArg Prod.fst (Option.some.inj (b.1.symm.trans a.1)))).1, ?_⟩
      have := b.1; simp only [WB.fo, Nat.sub_add_cancel (c.cells h).1, ite_true] at this
      exact (congrArg Prod.snd (Option.some.inj this)).symm
    · exact ⟨zero o, fun p m f u => (e ⟨p, m, f, u⟩).elim⟩
  have k : ∀ p ∈ S, p.2.tail o P = (0, 0) ∧ z.c - 1 ∉ rng p.2.q ∨ ((p.2.sh o P th).x ≤ (z.vw (z.c - 1)).cap.toNat ∧ (p.2.sh o P th).y ≤ (toInt z.b.vbal).natAbs) ∧
      if z.c - 1 ∈ rng p.2.q then ((p.2.sh? o P th).isSome || p.2.whole) ∧ p.2.tail o P = ((z.vw (z.c - 1)).w.toNat - (p.2.sh o P th).x, toInt z.b.vbal - sgn (toInt z.b.vbal) (p.2.sh o P th).y)
      else p.2.tail o P = (((p.2.sh o P th).of p.2.q.lo).x, sgn (toInt z.b.vbal) ((p.2.sh o P th).of p.2.q.lo).y) := fun p m => by
    have k := (rs p m).1.cks; have e := e p m; have hd := (rs p m).2
    simp only [FReq.cks, forall_mem_cons, all_eq_true, decide_eq_true_eq, hd] at k
    obtain ⟨_, k1, _, k2, k3, _⟩ := k
    simp only [← l p m, FReq.tail, hd]; unfold FReq.fees at *
    cases ef : p.2.q.fee <;> cases et : p.2.tl <;> simp only [ef, et] at * <;> simp_all
  have a := c.once h rs ap (·.2.1) th (z.c - 1) (fun p => (p.2.tail o P).1) (v := (z.vw (z.c - 1)).w.toNat) (b := (z.vw (z.c - 1)).cap.toNat) (by omega)
    fun p m => (k p m).imp (fun x => ⟨by rw [x.1], (absurd · x.2)⟩) fun x => ⟨x.1.1, by have := x.2; split at this <;> simp_all [X, Sh.x]⟩
  have b := c.once h rs ap (·.2.2) th (z.c - 1) (fun p => sgn (toInt z.b.vbal) (p.2.tail o P).2) (v := (toInt z.b.vbal).natAbs) (b := (toInt z.b.vbal).natAbs) (by omega)
    fun p m => (k p m).imp (fun x => ⟨by simp [x.1, sgn], (absurd · x.2)⟩) fun x => ⟨x.1.2, by
      have := x.2; split at this <;> rename_i u
      · rw [if_pos u, this.2]; exact ⟨this.1, by simp only [X, Sh.y, sgn]; split <;> omega⟩
      · rw [if_neg u, this]; simp only [X, Sh.y, sgn]; split <;> omega⟩
  exact ⟨fun ⟨p, m, u⟩ => a.1 ⟨p, m, (l p m).1 u⟩, fun n => a.2 fun p m u => by have := (l p m).2 u; simp [n p m] at this,
    (Classical.em _).elim b.1 fun n => b.2 fun p u w => n ⟨p, u, w⟩⟩
omit c in
/-- FUNDED: a press's inputs are exactly what its screen says it pays; no amount on an output is negative; the lane's signer answers for vbal -/
theorem RanF.funded (r : RanF o P D p) : sumV (p.2.q.acts true) = p.2.paid o P ∧ (∀ y ∈ p.2.pays o P, 0 ≤ y.2) ∧ (p.2.ln → (p.2.tail o P).2 = toInt p.2.q.hd.vbal) := by
  have k := r.cks; simp only [FReq.cks, forall_mem_cons, beq_iff_eq] at k
  refine ⟨k.2.2.2.2.2.2.1, fun y m => ?_, fun l => by simpa [l] using k.2.2.2.2.2.2.2.1⟩
  obtain ⟨j, _, th, _, _, _, a, b⟩ := r.ent m
  split at b
  · omega
  · exact b ▸ X_nn ..
omit c in
theorem by_key {α} (k : α → W) (g : α → Int) (ts : List W) (n : ts.Nodup) (l : List α) (s : ∀ a ∈ l, k a ∈ ts) :
    (l.map g).sum = (ts.map fun t => ((l.filter (k · = t)).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    replace ih := ih fun b m => s b (.tail _ m); have m := s a (.head _)
    simp only [map_cons, sum_cons, ih]; clear ih s
    induction ts with
    | nil => cases m
    | cons t ts ih =>
      have n := nodup_cons.1 n
      by_cases e : k a = t
      · rw [map_cons, map_cons, map_congr_left (l := ts) (f := fun t => ((filter (k · = t) (a :: l)).map g).sum) fun u mu => by
          rw [filter_cons_of_neg (by simpa using fun w : k a = u => n.1 (e ▸ w ▸ mu))]]
        simp [e]; omega
      · have := ih n.2 ((mem_cons.1 m).resolve_left e); simp only [map_cons, sum_cons, filter_cons_of_neg (p := (k · = t)) (a := a) (by simpa using e)]; omega
variable (o P) in
def seen (S : List (W × FReq W)) (t : W × Nat) : Bool := S.any fun p => (p.2.pays o P).any fun y => y.1.cm o = t.1
/-- No sink: outputs on no screen, and fee note and vbal payout beyond what the presses pay, come from other inputs -/
theorem Cx.no_sink (h : BOk Au N Sg D z) (rs : ∀ p ∈ S, RanF o P D p ∧ p.2.q.hd = z.b.toHd) (ap : S.Pairwise Apart) :
    ((((z.mv o P).outs.filter (!seen o P S ·)).map (·.2)).sum : Nat) + (((z.vw (z.c - 1)).w.toNat : Int) - (S.map fun p => (p.2.tail o P).1).sum) +
      (toInt z.b.vbal - (S.map fun p => (p.2.tail o P).2).sum) ≤ sumV (z.mv o P).ins - (S.map fun p => sumV (p.2.q.acts true)).sum := by
  let ts := (z.mv o P).outs.filter (seen o P S)
  have a : ∀ R, R ⊆ S → (R.map fun p => sumV (p.2.q.acts true)).sum = (ts.map fun t => (R.map (into o P t.1 ·.2)).sum).sum +
      (R.map fun p => (p.2.tail o P).1).sum + (R.map fun p => (p.2.tail o P).2).sum := fun R s => by
    induction R with
    | nil => simp
    | cons p R ih =>
      have m := s (.head _)
      have := by_key (fun y : Note W × Int => y.1.cm o) (·.2) (ts.map (·.1)) (.sublist (filter_sublist.map _) (c.outs_nd h)) (p.2.pays o P) fun y my =>
        mem_map.2 ⟨svn o y.1, mem_filter.2 ⟨(c.pays h (rs p m).1 (rs p m).2).subset (mem_map_of_mem my),
          any_eq_true.2 ⟨p, m, any_eq_true.2 ⟨y, my, decide_eq_true rfl⟩⟩⟩, rfl⟩
      have u : ∀ (f g : W × Nat → Int) (l : List (W × Nat)), (l.map fun t => f t + g t).sum = (l.map f).sum + (l.map g).sum := fun f g l => by
        induction l <;> simp only [map_cons, sum_cons, map_nil, sum_nil] <;> omega
      simp only [map_cons, sum_cons, ih fun _ x => s (.tail _ x), (rs p m).1.funded.1, FReq.paid, this, map_map, Function.comp_def, u, into]; omega
  have b := le_sum (l := ts) fun t m => c.out_once h rs ap (mem_filter.1 m).1
  have d : ∀ l : List (W × Nat), (((l.map (·.2)).sum : Nat) : Int) = ((l.filter (seen o P S)).map fun t => (t.2 : Int)).sum + (((l.filter (!seen o P S ·)).map (·.2)).sum : Nat) := fun l => by
    induction l with
    | nil => rfl
    | cons t l ih => cases e : seen o P S t <;> simp [e] at ih ⊢ <;> omega
  have d := d (z.mv o P).outs; have k := h.bal c
  obtain ⟨_, _, b1, b2, _⟩ := h.chg c
  have sb : (z.chg o P).v.toNat = _ := UInt64.toNat_sub_of_le _ _ (UInt64.le_trans b1 b2)
  have := UInt64.le_iff_toNat_le.1 (UInt64.le_trans b1 b2)
  have e1 : sumV (z.mv o P).ins = (((z.sps o P).map (·.p.v.toNat)).sum : Nat) := by simp only [sumV_nat, WB.mv, map_map]; rfl
  have e2 : ((z.mv o P).outs.map (·.2)).sum = ((z.outs o P).map (·.p.v.toNat)).sum := by simp only [WB.mv, map_map]; rfl
  rw [a S (Subset.refl _)]; simp only [ts] at b ⊢; omega
/-- AUTHORITY: a spend needs a signature of its account; every run of signF on that message ran under it, on this body, and showed the note -/
theorem Cx.authF (h : BOk Au N Sg D z) {a} {K : PK W} (m : a ∈ z.sps o P) (kc : keyC o K ⊆ D) (pk : (a.note o P).pk = K.pk o P) :
    ∃ msg, Sg (K.au, msg) ∧ ∀ p, RanF o P D p → p.2.q.tau = none → p.2.q.msg o P = msg →
      p.1 = K.au ∧ p.2.q.hd = z.b.toHd ∧ a.note o P ∈ p.2.q.acts true ∧ ShownF o P z p.2.q :=
  let ⟨g, s, k⟩ := c.authorityF h m kc pk; ⟨g, s, fun p r t e => let ⟨_, d⟩ := r.dev; by simpa [t] using k _ _ _ d t e⟩
/-- any runs on one body thin out to runs on distinct ranges that cover the same cells -/
theorem Cx.thin (h : BOk Au N Sg D z) (rs : ∀ p ∈ S, RanF o P D p ∧ p.2.q.hd = z.b.toHd) :
    ∃ R, R <+ S ∧ R.Pairwise Apart ∧ ∀ p ∈ S, ∀ j ∈ rng p.2.q, ∃ r ∈ R, j ∈ rng r.2.q := by
  obtain ⟨R, s, n, k⟩ := tile (fun p : W × FReq W => rng p.2.q) S (fun _ _ => nodup_range') fun a m b m' j u v =>
    let ⟨_, d⟩ := (rs a m).1.dev; let ⟨_, d'⟩ := (rs b m').1.dev; c.rangesF h d d' (rs a m).2 (rs b m').2 u v
  exact ⟨R, s, (nodup_flatMap.1 n).2.imp fun r _ x y => r x y, fun p m j u => mem_flatMap.1 (k p m j u)⟩
/-- One screen: two bound runs on one range show the same gifts (words of payee, value, share, text) and the same part of fee note and vbal -/
theorem Cx.one_screen (h : BOk Au N Sg D z) (r : RanF o P D p) (r' : RanF o P D p') (hd : p.2.q.hd = z.b.toHd) (hd' : p'.2.q.hd = z.b.toHd)
    (e : p.2.q.lo = p'.2.q.lo) {ts ts'} (b : p.2.bound o P ts) (b' : p'.2.bound o P ts') (k : ∀ e ∈ p.2.op, (DomainTagNumber.gz, e.1 :: p.2.gw o P ts) ∈ D)
    (k' : ∀ e ∈ p'.2.op, (DomainTagNumber.gz, e.1 :: p'.2.gw o P ts') ∈ D) : p.2.gw o P ts = p'.2.gw o P ts' := by
  obtain ⟨_, d⟩ := r.dev; obtain ⟨_, d'⟩ := r'.dev
  simp only [FReq.bound, Option.any_eq_true, any_eq_true, beq_iff_eq, head?_eq_getElem?] at b b'
  obtain ⟨x, u, a, ma, v⟩ := b; obtain ⟨x', u', a', ma', v'⟩ := b'
  have l := (c.press_cellF h d hd u).2.2.2.2.trans (by rw [e, ← (c.press_cellF h d' hd' u').2.2.2.2])
  have al := (c.rk ((d.cell _ _ u).2.1 (.head _)) ((d'.cell _ _ u').2.1 (.head _)) l).1
  simp only [alOf, u_on c.ok.on] at al
  exact (cons.inj (c.nc.args (k a ma) (k' a' ma') (v.symm.trans ((c.two (d.cell _ _ u).2.2 (d'.cell _ _ u').2.2 al).1.trans v'))).2).2
/-- own outputs: one note, one amount, on all runs that are not whole -/
theorem Cx.own_same (h : BOk Au N Sg D z) (r : RanF o P D p) (r' : RanF o P D p') (hd : p.2.q.hd = z.b.toHd) (hd' : p'.2.q.hd = z.b.toHd)
    (w : p.2.whole = false) (w' : p'.2.whole = false) {a a'} (m : a ∈ p.2.outs) (m' : a' ∈ p'.2.outs) (e : a.nt.cm o = a'.nt.cm o) : p.2.sh o P a.th = p'.2.sh o P a'.th := by
  have k : ∀ {p : W × FReq W} {a}, RanF o P D p → p.2.q.hd = z.b.toHd → p.2.whole = false → a ∈ p.2.outs →
      (∃ l, p.2.sh? o P a.th = some l) ∧ ∃ j i, Ent o P D z.b.As ⟨{ p.2.q with cells := [] }, [], none, false⟩ (a.nt, 0) j i a.th := fun r hd w m => by
    obtain ⟨_, d⟩ := r.dev; have k := r.cks; simp only [FReq.cks, forall_mem_cons, all_eq_true, w, Bool.or_false] at k
    obtain ⟨m1, t⟩ := mem_filter.1 m; obtain ⟨x, mx, ma⟩ := mem_flatMap.1 m1
    obtain ⟨j, ej⟩ := getElem?_of_mem mx; obtain ⟨i, ei⟩ := getElem?_of_mem ma
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at t
    obtain ⟨u, v, g⟩ := d.raw.2.2 j i x _ ej ei t.1 t.2
    exact ⟨Option.isSome_iff_exists.1 (k.1 _ m), _, i, hd ▸ u, v, g, Int.natCast_nonneg _, rfl⟩
  obtain ⟨⟨l, u⟩, _, _, g⟩ := k r hd w m; obtain ⟨⟨l', u'⟩, _, _, g'⟩ := k r' hd' w' m'
  rw [FReq.sh, FReq.sh, u, u', c.sh r r' u ((c.place h g g' e).2.1 ▸ u')]
/-- and a whole run with no opening shows no gift: it pays its outputs, fee note and vbal in full -/
theorem Cx.whole_screen (h : BOk Au N Sg D z) (r : RanF o P D p) (hd : p.2.q.hd = z.b.toHd) (w : p.2.whole) (e : p.2.op = []) :
    p.2.pays o P = (p.2.q.acts false).map (fun n => (n, (n.v.toNat : Int))) ∧ p.2.tail o P = (((z.vw (z.c - 1)).w.toNat : Int), toInt z.b.vbal) := by
  obtain ⟨_, d⟩ := r.dev; have s := c.shownF h d hd; have l := (c.cells h).1
  simp only [FReq.whole, SReq.hi, Bool.and_eq_true, beq_iff_eq] at w
  have n : p.2.q.conds = [] := eq_nil_iff_forall_not_mem.2 fun x m => by
    have := (List.getElem?_eq_some_iff.1 (d.cond x m).1).1; have := (d.cond x m).2.2.2.2; unfold SReq.hi at this; omega
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 (show p.2.q.fee.isSome by
    simpa [SReq.chg] using s.last.2 (mem_range'_1.2 (by rw [hd] at w; unfold WB.c at *; omega)))
  have := s.fo f ef; simp only [WB.fo, Nat.sub_add_cancel l, ite_true, Option.some.injEq, Prod.mk.injEq] at this
  simp [FReq.pays, FReq.tail, FReq.outs, SReq.acts, FReq.sh, FReq.sh?, Sh.x, Sh.y, sgn, n, e, ef, hd, this]
/-- ACCOUNTS: a note of policy q moves only if max(1, t) places are bad or ran on this body under q's avk, on one range, seeing the note -/
theorem Cx.accountF {d} {Lg : List (W × W × FReq W)} {bad : W → Prop} {q : Quo W} {a} {K : PK W} (lg : ∀ x ∈ Lg, RanF o P D x.2 ∧ x.2.2.q.tau = none)
    (h : BOk Au N (SgQ o d 1 (fun y => bad y.1 ∨ ∃ x ∈ Lg, y = (x.1, x.2.2.q.msg o P)) D) D z) (m : a ∈ z.sps o P) (kc : keyC o K ⊆ D)
    (pk : (a.note o P).pk = K.pk o P) (pc : polQ o d 1 q ⊆ D) (au : q.au o d = K.au) : ∃ g, Met q fun k => bad k ∨ ∃ x ∈ Lg, x.1 = k ∧
      x.2.2.q.msg o P = g ∧ x.2.1 = K.au ∧ x.2.2.q.hd = z.b.toHd ∧ a.note o P ∈ x.2.2.q.acts true ∧ ShownF o P z x.2.2.q :=
  let ⟨g, s, k⟩ := c.authF h m kc pk
  ⟨g, (s q pc au).imp fun _ => Or.imp_right fun ⟨x, mx, y⟩ => ⟨x, mx, (congrArg Prod.fst y).symm, (congrArg Prod.snd y).symm,
    k _ (lg x mx).1 (lg x mx).2 (congrArg Prod.snd y).symm⟩⟩
omit c in
/-- with no gift (and the lane's signature in a deposit) signF refuses more than the solo signer: all the solo signer's safety theorems cover such presses -/
theorem signF_solo {chk sd y} {F : FReq W} (on : ∀ k, P.off k = false) (h : ChainCircuits.signF o P Au chk sd F = some y) (e : F.q.conds = []) (t : F.tl = none)
    (g : if F.q.fee.isSome then F.ln ∨ 0 ≤ toInt F.q.hd.vbal ∨ F.op = [] else F.q.hd.coin = 0) : ChainCircuits.sign o P Au chk sd F.q = some y := by
  unfold ChainCircuits.signF at h; split at h
  case isFalse => cases h
  rename_i k; rw [ChainCircuits.sign, if_pos, h]
  rw [all_append, Bool.and_eq_true] at k
  have n := all_eq_true.1 k.2 (_, _) (show (Ck.dNet, sumV (F.q.acts true) == F.paid o P) ∈ _ by simp [FReq.cks])
  have l := all_eq_true.1 k.2 (_, _) (show (Ck.slot 54, !F.ln || (F.tail o P).2 == toInt F.q.hd.vbal) ∈ _ by simp [FReq.cks])
  have s : ((F.pays o P).map (·.2)).sum ≤ sumV (F.q.acts false) := by
    simp only [FReq.pays, e, map_nil, append_nil, map_map, sumV, SReq.acts]
    exact le_sum fun a _ => by have := X_nn (·.2.1) (F.sh o P a.th); simp only [Function.comp_def, X, Sh.x] at *; omega
  have net : F.q.net o P ≤ if F.q.fee.isSome then toInt F.q.hd.vbal else 0 := by
    simp only [on, Bool.false_or, beq_iff_eq, FReq.paid, FReq.tail, t] at n l
    simp only [SReq.net, SReq.chg]
    cases ef : F.q.fee with
    | none => simp only [ef] at n; simp [sumV] at *; omega
    | some f => have := X_nn (·.2.1) (F.sh o P f.2.1); have := X_nn (·.2.2) (F.sh o P f.2.1); simp only [ef] at n l g
                have : 0 ≤ sgn (toInt F.q.hd.vbal) (F.sh o P f.2.1).y := g.elim (fun g => by simp [g] at l; omega) fun g =>
                  g.elim (fun g => by rwa [sgn, if_neg (by omega)]) fun g => by simp [FReq.sh, FReq.sh?, g, sgn, Sh.y]
                clear g; simp [sumV, X, Sh.x] at *; omega
  refine all_eq_true.2 fun y m => ?_
  by_cases w : (y.1 != .dNet && y.1 != .slot 5) = true
  · exact all_eq_true.1 k.1 y (mem_filter.2 ⟨m, w⟩)
  · simp only [SReq.cks, mem_cons, not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact (w rfl).elim | cases ef : F.q.fee <;> simp_all
omit c in
/-- and a whole, balanced request that the solo signer signs is signed alike, with no opening: the solo case, its bytes and theorems carry over -/
theorem signF_whole {chk sd y ln} {q : SReq W} (on : ∀ k, P.off k = false) (h : ChainCircuits.sign o P Au chk sd q = some y) (w : q.lo = 0 ∧ q.hi = q.hd.As.length)
    (f : q.fee.isSome) (n : q.net o P = toInt q.hd.vbal) : ChainCircuits.signF o P Au chk sd ⟨q, [], none, ln⟩ = some y := by
  unfold ChainCircuits.sign at h; split at h
  case isFalse => cases h
  rename_i k; rw [ChainCircuits.signF, if_pos, h]
  have e : q.conds = [] := by simpa [on, eq_nil_iff_forall_not_mem] using all_eq_true.1 k (.slot 5, q.conds.all fun _ => false) (by simp only [SReq.cks, mem_cons, true_or, or_true])
  obtain ⟨g, f⟩ := Option.isSome_iff_exists.1 f
  rw [all_append, Bool.and_eq_true]
  refine ⟨all_eq_true.2 fun y m => all_eq_true.1 k y (mem_filter.1 m).1, ?_⟩
  simp only [SReq.net, SReq.chg, f, sumV, SReq.acts, map_map, Function.comp_def] at n
  simp [FReq.cks, FReq.whole, FReq.sh, FReq.sh?, FReq.paid, FReq.pays, FReq.tail, FReq.outs, Sh.x, Sh.y, sgn, w, e, f, on, sumV, SReq.acts, Function.comp_def] at n ⊢
  omega
omit c in
/-- what the press adds to signF -/
theorem pressF_inv {d sd R one sole chk cd en ln own F x r} (on : ∀ k, P.off k = false) (h : pressF o P d sd R one sole chk cd en ln own F x = some r) :
    let F := { F with ln := ln.isSome || own }
    en = cd.tag o d sd ∧ (∃ dp ss, ChainCircuits.signF o P byWord (fun _ _ => true) (cd.avk o d sd) F = some (dp, ss) ∧ r.2.1 = ss.map fun y => (cd.key, y.2)) ∧ r.1.1 = F.q.display o P ∧
    r.1.2.1 = F.pays o P ∧ r.1.2.2.1 = F.tail o P ∧ r.1.2.2.2.1 = F.fees ∧
    r.1.2.2.2.2.1.length = (F.q.paid o P).length + F.q.conds.length + F.tl.toList.length ∧
    (∀ i y, r.1.2.2.2.2.1[i]? = some y → y.kept → i < (F.q.paid o P).length) ∧
    (F.fees ≠ [] → ∃ s, R.surplus o P F.q.hd x = some s ∧ r.1.2.2.2.2.2 = some (x, s) ∧ (0 < (F.tail o P).2 → (F.tail o P).2 ≠ toInt F.q.hd.vbal → x.all one ∧ s = 0)) ∧
    (if F.whole then F.op.isEmpty && (F.q.display o P).rest == 0 else cd.single || !F.ln && F.bound o P ((r.1.2.2.2.2.1.drop (F.q.paid o P).length).map fun y => o.H DomainTagNumber.gw [y.fp, y.text])) = true ∧
    (∀ m, r.2.2 = some m → F.ln ∧ x.isSome ∧ r.1.2.2.2.2.2.isSome ∧ m = F.q.hd.m o P) ∧ (F.ln → x.all sole) := by
  simp only [pressF, on, Card.ok, Bool.false_or, Bool.not_false, Bool.true_and] at h
  obtain ⟨_, g1, h⟩ := Option.bind_eq_some_iff.1 h
  have gd : ∀ {b : Bool} {u}, (guard (b = true) : Option Unit) = some u → b = true := fun {b _} h => by cases b; cases h; rfl
  have tx : ∀ (l : List (ChainCircuits.Shown W)) (f : Nat → ChainCircuits.Shown W → Bool), (l.mapIdx fun i y => { y with kept := f i y }).map (fun y => o.H DomainTagNumber.gw [y.fp, y.text]) = l.map fun y => o.H DomainTagNumber.gw [y.fp, y.text] :=
    fun l f => ext_getElem? fun i => by simp only [getElem?_map, getElem?_mapIdx]; cases l[i]? <;> rfl
  split at h <;> rename_i u <;> obtain ⟨s, g2, h⟩ := Option.bind_eq_some_iff.1 h <;> obtain ⟨_, g3, h⟩ := Option.bind_eq_some_iff.1 h <;>
    obtain ⟨ls, g4, h⟩ := Option.bind_eq_some_iff.1 h <;> obtain ⟨_, g5, h⟩ := Option.bind_eq_some_iff.1 h <;>
    obtain ⟨⟨Dp, ss⟩, g6, h⟩ := Option.bind_eq_some_iff.1 h <;> obtain ⟨_, g7, h⟩ := Option.bind_eq_some_iff.1 h <;> cases h <;>
    refine ⟨by simpa using (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (gd g1)).1).1, ⟨_, ss, g6, rfl⟩, rfl, rfl, rfl, rfl, by simpa using gd g5, fun i y e k => ?_, fun n => ?_,
      by rw [map_drop, tx, ← map_drop]; exact gd g7, fun m e => by simp at e; simpa using ⟨e.1.2, e.1.1.2, e.1.1.1, e.2.symm⟩,
      fun l => (Bool.or_eq_true_iff.1 (Bool.and_eq_true_iff.1 (gd g1)).2).resolve_left (by rw [show (ln.isSome || own) = true from l]; nofun)⟩
  any_goals rw [getElem?_mapIdx] at e; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e; simp at k; exact k.1.2
  · obtain ⟨t, a, rfl⟩ := Option.map_eq_some_iff.1 g2
    refine ⟨t, a, rfl, fun y y' => ?_⟩
    simpa using (Bool.or_eq_true_iff.1 (gd g3)).resolve_left fun w => by simp at w y y'; omega
  · simp at u; exact absurd u.1 n
omit c in
/-- The payout of vbal. A press that pays any of it shows the body's section; paid in part, the section is one payout of all vbal (law of 'one') -/
theorem pressF_pay {d sd R one sole chk cd en ln own F x r} (on : ∀ k, P.off k = false) (h : pressF o P d sd R one sole chk cd en ln own F x = some r)
    (law : ∀ y, one y → R.vin y = 0 ∧ ∀ m v, R.mints m v y = []) (p : r.1.2.2.1.2 ≠ 0) (v : F.q.hd.vbal ≠ 0) : ∃ y s, r.1.2.2.2.2.2 = some (some y, s) ∧ R.dig y = F.q.hd.lane ∧
      (0 < r.1.2.2.1.2 → r.1.2.2.1.2 ≠ toInt F.q.hd.vbal → one y ∧ (R.out y : Int) = toInt F.q.hd.vbal) := by
  obtain ⟨_, _, _, _, t, _, _, _, g, _⟩ := pressF_inv on h
  obtain ⟨s, a, b, g⟩ := g fun e => p (by
    simp only [FReq.fees, append_eq_nil_iff, map_eq_nil_iff, Option.toList_eq_nil_iff] at e; simp only [t, FReq.tail, e])
  cases x <;> simp only [Reads.surplus, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at a
  · exact absurd a.1.2 v
  · refine ⟨_, s, b, a.1.1.1.symm, fun u w => ?_⟩
    obtain ⟨k, rfl⟩ := g (t ▸ u) (t ▸ w); have l := law _ k
    exact ⟨k, by have := a.2; simp [l.1, l.2, worth] at this; omega⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.pressF_pay
#print axioms LedgerRules.Safe.Cx.no_sink
#print axioms LedgerRules.Safe.Cx.authF
#print axioms LedgerRules.Safe.Cx.tail_once
#print axioms LedgerRules.Safe.Cx.one_screen
#print axioms LedgerRules.Safe.Cx.accountF
#print axioms LedgerRules.Safe.Cx.whole_screen
#print axioms LedgerRules.ChainCircuits.rows_apart
#print axioms LedgerRules.Safe.Cx.own_same
#print axioms LedgerRules.Safe.signF_solo
#print axioms LedgerRules.Safe.signF_whole
#print axioms LedgerRules.Safe.pressF_inv
