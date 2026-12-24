import LedgerRules.RefusalTape
/-! The law of view and leak on fresh labels, refusals shown. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Law.RefusalLaw
open LedgerRules.Criterion List Classical
variable {W A : Type} [DecidableEq W] {lw : W → W → Bool} {l l' : Term → W} {Rd : Doc Term → Term → Prop} {s : Strat W A} {w w' : A → Ev × Nat}
  {No : Tape A → A → Doc Term → Prop} {Lq : List A → Prop}
theorem vis_der {n} {t : Tape A} (f : Fol Rd No s l n t) (x) (m : x ∈ t.vis) : Der (· ∈ (frame t.inp t.out).words) x :=
  let ⟨_, k⟩ := fol_der (S := fun x y => x ∈ (frame t.inp t.out).words ∧ x = y) f (fun x m => ⟨x, .base ⟨m, rfl⟩⟩) x m; k.diag
theorem doc_eq {n} {t t' : Tape A} (f : Fol Rd No s l n t) (h : Al t.doc t'.doc) (e : frame t.inp t.out = frame t'.inp t'.out) : t.doc = t'.doc :=
  ((oeq_pr h).mono fun a m b _ z => ((oeq_iff.1 h).2.1 _ _ _ _ (by
    obtain ⟨_, k⟩ := fol_der (S := fun x y => x ∈ (frame t.inp t.out).words ∧ x = y) f (fun x m => ⟨x, .base ⟨m, rfl⟩⟩) a m
    refine Cl.mono (fun a b ⟨m, z⟩ => .base ?_) k.diag
    subst z; unfold Z Tape.doc; rw [← e]; simp only [Doc.words]; rw [zip_append rfl]
    obtain ⟨i, u⟩ := getElem?_of_mem m; exact mem_append_left _ (mem_of_getElem? ((getElem?_zip_eq_some (z := (a, a))).2 ⟨u, u⟩))) (.base z)).1 rfl).eq
variable {D : Design} {accts : List Acct} {roles : List Role} {mde : Mode} {P : List Ev → Bool} {L : Leak}
variable (mde P L Lq w w') in
/-- ClB with the parse, along prefixes: G holds of alike good plays with one leak, passes to prefixes, and carries a move taken on the right to the left. -/
structure Link (G : Play D accts roles → Play D accts roles → Prop) : Prop where
  of : ∀ (t t' : Tape A) p q, On w t p → On w' t' q → t'.rq = t.rq → p.good mde P = true → q.good mde P = true → LeakEq (L roles p.x) (L roles q.x) → G p q
  pre : ∀ (t t' : Tape A) a d d' v v' p q p0 q0, G p q → t'.rq = t.rq → On w (t.push a d v) p → On w' (t'.push a d' v') q → p0.lt = p.lt → On w t p0 → q0.lt = q.lt → On w' t' q0 → G p0 q0
  ext : ∀ (t t' : Tape A) a d d' v p q (q1 : Play D accts roles), G p q → On w t p → On w' t' q → t'.rq = t.rq → Lq (t.rq ++ [a]) → q1.lt = q.lt → On w' (t'.push a d' v) q1 →
    (∃ z : Play D accts roles, ∀ x ∈ d.words, Der (· ∈ (z.seen 0).words) x) → OEq p.lt q.lt (p.seen 0 [d]) (q.seen 0 [d']) → ∃ v, ∃ p1 : Play D accts roles, p1.lt = p.lt ∧ On w (t.push a d v) p1
variable {Q G}
  (ok : RdOk Rd) (loc : Loc D accts roles mde P Rd) (tw : StrictTotal lw) {n : Nat} {t t' : Tape A} {p p' : Play D accts roles}
include ok loc
/-- a play alike to p is the run of the other world under every labelling that gives mates p's labels -/
theorem carry (tw : StrictTotal lw) (la : LocAll D accts roles Q Rd) (hq : ∀ r, Lq r → Q (acts w' r).1) (lk : Link (D := D) (accts := accts) (roles := roles) w w' Lq mde P L G)
    (gp : p.good mde P = true) (h : Run Rd Lq lw s w l n t p) (i : Inj l t.vis) (r : Play D accts roles) (g : r.good mde P = true)
    (a : r.act = (t.rq.map (w' · |>.1), t.rq.map (w' · |>.2))) (e : OEq p.lt r.lt (p.seen 0) (r.seen 0)) (le : LeakEq (L roles p.x) (L roles r.x)) :
    ∃ t' : Tape A, Al t.doc t'.doc ∧ frame t'.inp t'.out = r.seen 0 ∧ (∀ c, Coded c l → ∃ l', Coded c l' ∧ t'.vis.map l' = t.vis.map l) ∧
      ∀ l', t'.vis.map l' = t.vis.map l → t'.obs l' = t.obs l ∧ Inj l' t'.vis ∧
        ∃ q : Play D accts roles, Run Rd Lq lw s w' l' n t' q ∧ q.good mde P = true ∧ q.x = r.x := by
  obtain ⟨_, u, o⟩ := oeq_iff.1 e; have pr := oeq_pr e; have sn := h.2.2.seen 0; rw [drop_zero] at sn
  generalize Z (p.seen 0) (r.seen 0) = S at u o pr; rw [sn] at pr
  have := fol_der (S := S) h.2.1 fun x m => let ⟨y, _, z⟩ := pr.left x m; ⟨y, .base z⟩
  choose! f hf using this
  have fr : frame (t.map f).inp (t.map f).out = r.seen 0 := by
    show frame (map _ _) (map _ _) = _; rw [← frame_map]
    have : ∀ {d d'}, PR S d d' → (∀ x ∈ d.words, C2 S x (f x)) → dmap f d = d' := fun h => by
      induction h with
      | w z => exact fun k => congrArg _ ((u _ _ _ _ (k _ (.head _)) (.base z)).1 rfl)
      | cons _ _ x y => exact fun k => by simp only [dmap]; rw [x fun a m => k a (mem_append_left _ m), y fun a m => k a (mem_append_right _ m)]
      | set _ x => exact fun k => congrArg _ (x k)
      | _ => exact fun _ => rfl
    exact this pr fun x m => hf x (fr_vis m)
  refine ⟨t.map f, oeq_of u (fun _ _ _ _ _ _ => rfl) (doc_map f t ▸ pr_map hf), fr, fun c cd => ⟨fun y => l (back S y), fun x k => ?_, ?_⟩, fun l' k => ?_⟩
  · show l _ = _; rw [back_eq u (cst_self k)]; exact cd x k
  · rw [vis_map, map_map]; exact map_congr_left fun x m => congrArg l (back_eq u (hf x m))
  rw [vis_map, map_map, map_inj_left] at k
  have on : On w' (t.map f) r := on_of a fr.symm
  have ag : ∀ a b, a ∈ t.vis.map f → b ∈ t.vis.map f → ord lw l' a b = r.lt a b := fun a b x y => by
    rw [mem_map] at x y; obtain ⟨a, x, rfl⟩ := x; obtain ⟨b, y, rfl⟩ := y
    rw [← o _ _ _ _ (hf a x) (hf b y), h.1]; exact (ord_mate (l' := l') (a := f a) (b := f b) (k a x) (k b y) fun e => ⟨i a x b y e, congrArg f (i a x b y e)⟩).symm
  have fo := fol_map (l' := l') (No' := Ref D accts roles Lq w' (ord lw l')) (V := (· ∈ t.vis))
    (J := fun t0 => ∃ p0 r0 : Play D accts roles, p0.lt = p.lt ∧ r0.lt = r.lt ∧ On w t0 p0 ∧ On w' (t0.map f) r0 ∧ G p0 r0) ok u (fun x m => ⟨hf x m, k x m⟩)
    (fun _ _ => id) (fun t0 a d v ⟨p0, r0, e1, e2, o1, o2, z⟩ => by
      have o2 : On w' ((t0.map f).push a (dmap f d) (dmap f v)) r0 := by simpa [Tape.map, Tape.push] using o2
      obtain ⟨p1, x1, y1, _⟩ := on_pre o1; obtain ⟨r1, x2, y2, _⟩ := on_pre o2
      exact ⟨p1, r1, x1.trans e1, x2.trans e2, y1, y2, lk.pre t0 (t0.map f) _ _ _ _ _ _ _ _ _ z rfl o1 o2 x1 y1 x2 y2⟩)
    (fun t0 a d ⟨p0, r0, e1, e2, o1, o2, z⟩ hv rd no => ⟨no.1, fun ⟨v, q', e3, o3⟩ => no.2 (by
      have up : ∀ x, x ∈ (t0.map f).vis ∨ x ∈ (dmap f d).words → x ∈ t.vis.map f := fun x m => by
        rw [vis_map, dmap_words, ← mem_append, ← map_append, mem_map] at m; obtain ⟨y, m, rfl⟩ := m; exact mem_map_of_mem (hv y (mem_append.1 m))
      obtain ⟨v', q2, e4, o4⟩ := retake la o3 (hq _ no.1) r.ord rd fun a b x y => by rw [e3, ag a b (up a x) (up b y)]
      obtain ⟨v2, p1, e5, o5⟩ := lk.ext t0 _ a d _ _ p0 r0 q2 z o1 o2 rfl no.1 (e4.trans e2.symm) o4 ⟨p, fun x m => sn ▸ vis_der h.2.1 x (hv x (.inr m))⟩ (by
        rw [e1, e2, seen_more o1, seen_more o2]
        exact oeq_of u o (by simpa [frame_map, Tape.map] using pr_map (R := C2 S) (g := f) (d := frame (t0.inp ++ [d]) t0.out) fun x m => hf x (hv x (mem_fr1 m))))
      exact ⟨v2, p1, e5.trans (e1.trans h.1), o5⟩)⟩)
    h.2.1 ⟨p, r, rfl, rfl, h.2.2, on, lk.of _ _ _ _ h.2.2 on rfl gp g le⟩ fun _ => id
  obtain ⟨q, b1, b2, b3, b4, b5⟩ := loc.whole r g (ord_total tw l') (V := (· ∈ (t.map f).vis))
    (fun x m => m.elim (fun m => fr_vis (fr ▸ m)) fun m => fol_rd ok fo x (on.seen 1 ▸ m)) fun a b x y => ag a b (vis_map f t ▸ x) (vis_map f t ▸ y)
  refine ⟨?_, fun a x b y e => ?_, q, ⟨b1, fo, on_of (b2.trans a) (b5.trans fr.symm)⟩, b4, b3⟩
  · simp only [Tape.obs, doc_map, dmap_dmap]; exact congrArg _ (dmap_congr k)
  · rw [vis_map, mem_map] at x y; obtain ⟨a, x, rfl⟩ := x; obtain ⟨b, y, rfl⟩ := y
    exact congrArg f (i a x b y ((k a x).symm.trans (e.trans (k b y))))
/-- runs with one transcript whose frames are alike are alike in order too, after a rerun -/
theorem align (h : Run Rd Lq lw s w l n t p) (h' : Run Rd Lq lw s w' l' n t' p') (i : Inj l t.vis) (g : p'.good mde P = true) (ob : t.obs l = t'.obs l') (al : Al t.doc t'.doc) :
    ∃ r : Play D accts roles, r.act = p'.act ∧ r.x = p'.x ∧ r.good mde P = true ∧ OEq p.lt r.lt (p.seen 0) (r.seen 0) ∧ r.seen 0 = p'.seen 0 := by
  obtain ⟨_, u, _⟩ := oeq_iff.1 al; have pr := oeq_pr al
  have lb : ∀ a b, Z t.doc t'.doc a b → l' b = l a := fun a b m => by
    obtain ⟨j, e⟩ := getElem?_of_mem m; have e := getElem?_zip_eq_some.1 e
    have := congrArg (·.2.words[j]?) ob; simp only [Tape.obs, dmap_words, getElem?_map, e.1, e.2, Option.map_some] at this
    exact (Option.some.inj this).symm
  have sn := h.2.2.seen 0; have sn' := h'.2.2.seen 0; rw [drop_zero] at sn sn'
  obtain ⟨r, b1, b2, b3, b4, b5⟩ := loc.whole p' g (pull_ord p.ord (back (Z t.doc t'.doc))) (V := (· ∈ t'.vis))
    (fun x m => m.elim (fun m => fr_vis (sn' ▸ m)) fun m => fol_rd ok h'.2.1 x (h'.2.2.seen 1 ▸ m)) fun a b x y => by
      obtain ⟨a', x', x⟩ := pr.flip.left a x; obtain ⟨b', y', y⟩ := pr.flip.left b y
      rw [← pull_ord2 u _ _ _ _ (.base x) (.base y), h.1, h'.1]
      exact ord_mate (lb _ _ x) (lb _ _ y) fun e => ⟨i _ x' _ y' e, (u _ _ _ _ (.base x) (.base y)).1 (i _ x' _ y' e)⟩
  refine ⟨r, b2, b3, b4, oeq_of u (b1 ▸ pull_ord2 u) ?_, b5⟩
  rw [b5, sn, sn']; cases pr with | cons a _ => exact a.mono fun _ _ _ _ => .base
omit ok loc in
variable (D accts roles mde P L Rd lw s Lq) in
/-- the run of n steps is in the class, no two held words share a label, and the test E on transcript and leak says yes -/
def Win (w : A → Ev × Nat) (n : Nat) (E : List A × Doc W → Doc Nat → Prop) (M : Tape A → Play D accts roles → Prop) (l : Term → W) : Prop :=
  ∃ t p, Run Rd Lq lw s w l n t p ∧ p.good mde P = true ∧ Inj l t.vis ∧ M t p ∧ E (t.obs l) (L roles p.x)
/-- LAW. On fresh labels every test on transcript and leak holds for the right world at least as often as for matched runs of the left. -/
theorem law (tw : StrictTotal lw) (la : LocAll D accts roles Q Rd) (hq : ∀ r, Lq r → Q (acts w' r).1) (lk : Link (D := D) (accts := accts) (roles := roles) w w' Lq mde P L G)
    (wi : ∀ lt, Wire (D Term (symOps lt))) (cnt : CountBox D mde P L accts roles) {O} [Fintype O] {U c} {lab : O → Term → W}
    (cy : Cyl U lab) (cd : ∀ o, Coded c (lab o))
    (hU : ∀ v, v = w ∨ v = w' → ∀ l t (p : Play D accts roles), Coded c l → Run Rd Lq lw s v l n t p → p.good mde P = true → ∀ x ∈ t.vis, U x)
    (E : List A × Doc W → Doc Nat → Prop) (hE : ∀ o a b, LeakEq a b → E o a → E o b) :
    (Finset.univ.filter fun o => Win lw Rd s Lq D accts roles mde P L w n E (Matched mde P L w') (lab o)).card ≤
    (Finset.univ.filter fun o => Win lw Rd s Lq D accts roles mde P L w' n E (fun _ _ => True) (lab o)).card := by
  let I := {o // Win lw Rd s Lq D accts roles mde P L w n E (Matched mde P L w') (lab o)}
  choose T p ru gd ij ma ev using fun i : I => i.2
  choose q qa qg ql qo using ma
  choose f f1 f2 using fun i => cnt (p i) (q i) (gd i) (qg i) (ql i) (qo i)
  let R (i j : I) : Prop := (T i).obs (lab i.1) = (T j).obs (lab j.1) ∧ Al (T i).doc (T j).doc ∧ LeakEq (L roles (p i).x) (L roles (p j).x)
  have rf : ∀ i, R i i := fun i => ⟨rfl, .refl _, Obs.Iso.refl _⟩
  have sy : ∀ {i j}, R i j → R j i := fun h => ⟨h.1.symm, h.2.1.symm, Obs.Iso.symm h.2.2⟩
  have tr : ∀ {i j k}, R i j → R j k → R i k := fun h g => ⟨h.1.trans g.1, h.2.1.trans g.2.1, Obs.Iso.trans h.2.2 g.2.2⟩
  obtain ⟨ρ, r1, r2⟩ : ∃ ρ : I → I, (∀ i, R (ρ i) i) ∧ ∀ i j, R i j → ρ i = ρ j := ⟨fun i => choose (⟨i, rf i⟩ : ∃ j, R j i), fun i => choose_spec (⟨i, rf i⟩ : ∃ j, R j i), fun i j h => by
    have : (fun k => R k i) = fun k => R k j := funext fun k => propext ⟨fun a => tr a h, fun a => tr a (sy h)⟩
    simp only [this]⟩
  have fr : ∀ i, FrBox mde P L (p (ρ i)) (p (ρ i)) ((p i).seen 0) := fun i => by
    obtain ⟨r, a, b, c, d, e⟩ := align ok loc (ru (ρ i)) (ru i) (ij _) (gd i) (r1 i).1 (r1 i).2.1
    exact ⟨r, by rw [a, (ru i).2.2.1, (ru _).2.2.1, show (T (ρ i)).rq = (T i).rq from congrArg (·.1) (r1 i).1], c, b ▸ (r1 i).2.2, d, e⟩
  choose r ra rg rl ro rs using fun i => f1 (ρ i) _ (fr i)
  choose T' t1 t2 t3 t4 using fun i => carry (w' := w') ok loc tw la hq lk (gd _) (ru (ρ i)) (ij _) (r i) (rg i) ((ra i).trans (qa _)) (ro i) (rl i)
  have vs : ∀ {t t' : Tape A} {l l' : Term → W}, t.obs l = t'.obs l' → t.vis.map l = t'.vis.map l' := fun e => by
    simpa only [Tape.obs, Tape.vis, dmap_words] using congrArg (·.2.words) e
  refine by_keys (fun i => ((T i).obs (lab i.1), (T i).doc)) (fun i o => (T i).vis.map (lab o) = (T (ρ i)).vis.map (lab (ρ i).1))
    (fun i o => (T' i).vis.map (lab o) = (T (ρ i)).vis.map (lab (ρ i).1)) (fun i j e => ?_) (fun i => ?_) (fun i o e => ?_) fun i j o a b => ?_
  · have e := Prod.mk.inj e; rw [vs (r1 i).1, vs e.1]; unfold Tape.vis; rw [e.2]
  · obtain ⟨l', c1, c2⟩ := t3 i c (cd _); obtain ⟨_, _, z, z1, z2, _⟩ := t4 i l' c2
    unfold Tape.vis; convert cyl_al cy ((r1 i).2.1.symm.trans (t1 i)) (hU _ (.inl rfl) _ _ _ (cd _) (ru i) (gd i)) (hU _ (.inr rfl) _ _ _ c1 z1 z2) _
  · obtain ⟨x, y, z, z1, z2, z3⟩ := t4 i _ e
    exact ⟨_, z, z1, z2, y, trivial, x ▸ z3 ▸ hE _ _ _ (rl i) (ev _)⟩
  · obtain ⟨x, _, z, z1, _, z3⟩ := t4 i _ a; obtain ⟨x', _, z', z1', _, z3'⟩ := t4 j _ b
    obtain ⟨e1, e2, _⟩ := run_uniq wi z1 z1'
    have k : R (ρ i) (ρ j) := ⟨by rw [← x, ← x', e1], (t1 i).trans (e1 ▸ (t1 j).symm), Obs.Iso.trans (rl i) (by rw [← z3, e2, z3']; exact Obs.Iso.symm (rl j))⟩
    have k' : R i j := tr (sy (r1 i)) (tr k (r1 j))
    have e := r2 i j k'
    have d := f2 (ρ i) _ _ (fr i) (e ▸ fr j) (by rw [← rs i, ← t2 i, e1, t2 j, rs j, e])
    rw [(ru i).2.2.seen, (ru j).2.2.seen, drop_zero, drop_zero] at d
    exact Prod.ext k'.1 (doc_eq (ru i).2.1 k'.2.1 d)
#print axioms law
end LedgerRules.Law.RefusalLaw
