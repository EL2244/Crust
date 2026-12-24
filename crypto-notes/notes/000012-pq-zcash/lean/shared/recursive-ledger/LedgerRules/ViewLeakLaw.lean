import LedgerRules.RunsUnique
/-! Counted frames and the local rerun clause give the law of view and leak on fresh labels, for adaptive moves. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Law
open LedgerRules.Criterion List Classical
theorem by_keys {O κ : Type} [Fintype O] {E0 E1 : O → Prop} (k : {o // E0 o} → κ) (X Y : {o // E0 o} → O → Prop) (a : ∀ i j, k i = k j → X i j.1)
    (b : ∀ i, (Finset.univ.filter (X i)).card ≤ (Finset.univ.filter (Y i)).card) (c : ∀ i o, Y i o → E1 o) (d : ∀ i j o, Y i o → Y j o → k i = k j) :
    (Finset.univ.filter E0).card ≤ (Finset.univ.filter E1).card := by
  let R : Finset {o // E0 o} := Finset.univ.image fun i => choose (⟨i, rfl⟩ : ∃ j, k j = k i)
  have inj : ∀ i ∈ R, ∀ j ∈ R, k i = k j → i = j := by
    intro i m j m' e; obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 m; obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 m'
    rw [choose_spec (⟨i, rfl⟩ : ∃ j, k j = k i), choose_spec (⟨j, rfl⟩ : ∃ i, k i = k j)] at e
    simp only [e]
  calc _ ≤ (R.biUnion fun i => Finset.univ.filter (X i)).card := Finset.card_le_card fun o m => Finset.mem_biUnion.2
          ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨o, (Finset.mem_filter.1 m).2⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _,
            a _ ⟨o, _⟩ (choose_spec (⟨_, rfl⟩ : ∃ j, k j = k ⟨o, (Finset.mem_filter.1 m).2⟩))⟩⟩
    _ ≤ ∑ i ∈ R, (Finset.univ.filter (Y i)).card := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => b i)
    _ = (R.biUnion fun i => Finset.univ.filter (Y i)).card := (Finset.card_biUnion fun i m j m' n => Finset.disjoint_left.2 fun o u v =>
          n (inj i m j m' (d i j o (Finset.mem_filter.1 u).2 (Finset.mem_filter.1 v).2))).symm
    _ ≤ _ := Finset.card_le_card fun o m => let ⟨i, _, u⟩ := Finset.mem_biUnion.1 m; Finset.mem_filter.2 ⟨Finset.mem_univ _, c i o (Finset.mem_filter.1 u).2⟩
/-- alike for tests of equality -/
def Al (d e : Doc Term) : Prop := OEq (fun _ _ => false) (fun _ _ => false) d e
theorem Al.symm {d e} (h : Al d e) : Al e d := oeq_symm h
theorem Al.trans {d e f} (h : Al d e) (k : Al e f) : Al d f := ⟨h.1.trans k.1, fun r s a b => ⟨(h.2 r s a b).1.trans (k.2 r s a b).1, rfl⟩⟩
theorem Al.refl (d) : Al d d := ⟨rfl, fun _ _ _ _ => ⟨.rfl, rfl⟩⟩
theorem cst_self {S c} (k : cst c = true) : C2 S c c := by cases c <;> first | cases k; done | exact .num _ | exact .adv _
variable {W A : Type} [DecidableEq W] {lw : W → W → Bool} {l l' : Term → W} {Rd : Doc Term → Term → Prop} {s : Strat W A} {w w' : A → Ev × Nat}
theorem cyl_al {O} [Fintype O] {U} {lab : O → Term → W} (cy : Cyl U lab) {d e} (h : Al d e) (a : ∀ x ∈ d.words, U x) (b : ∀ x ∈ e.words, U x) (v) :
    (Finset.univ.filter fun o => d.words.map (lab o) = v).card ≤ (Finset.univ.filter fun o => e.words.map (lab o) = v).card := by
  obtain ⟨sk, u, _⟩ := oeq_iff.1 h; have ln := skel_len sk
  have := cy (d.words.zip e.words) v (fun y m => ⟨a _ (of_mem_zip m).1, b _ (of_mem_zip m).2⟩) (fun x m y m' => u _ _ _ _ (.base m) (.base m'))
    fun y m k => k.elim (fun k => ((u _ _ _ _ (.base m) (cst_self k)).1 rfl).symm) fun k => (u _ _ _ _ (.base m) (cst_self k)).2 rfl
  have m1 : ∀ o, (d.words.zip e.words).map (lab o ·.1) = d.words.map (lab o) := fun o => by
    conv => rhs; rw [← map_fst_zip (Nat.le_of_eq ln), map_map]
    rfl
  have m2 : ∀ o, (d.words.zip e.words).map (lab o ·.2) = e.words.map (lab o) := fun o => by
    conv => rhs; rw [← map_snd_zip (Nat.le_of_eq ln.symm), map_map]
    rfl
  simp only [m1, m2] at this; convert this
theorem ord_mate {x y a b} (p : l' a = l x) (q : l' b = l y) (i : l x = l y → x = y ∧ a = b) : ord lw l x y = ord lw l' a b := by
  unfold ord; rw [p, q]
  by_cases e : l x = l y
  · rw [(i e).1, (i e).2, ltOk.irrefl, ltOk.irrefl]
  · rw [beq_false_of_ne e]; rfl
theorem fr_vis {t : Tape A} {x} (m : x ∈ (frame t.inp t.out).words) : x ∈ t.vis := mem_append_left _ m
theorem doc_eq {n} {t t' : Tape A} (f : Fol Rd s l n t) (h : Al t.doc t'.doc) (e : frame t.inp t.out = frame t'.inp t'.out) : t.doc = t'.doc :=
  ((oeq_pr h).mono fun a m b _ z => ((oeq_iff.1 h).2.1 _ _ _ _ (by
    obtain ⟨_, k⟩ := fol_der (S := fun x y => x ∈ (frame t.inp t.out).words ∧ x = y) f (fun x m => ⟨x, .base ⟨m, rfl⟩⟩) a m
    refine Cl.mono (fun a b ⟨m, z⟩ => .base ?_) k.diag
    subst z; unfold Z Tape.doc; rw [← e]; simp only [Doc.words]; rw [zip_append rfl]
    obtain ⟨i, u⟩ := getElem?_of_mem m; exact mem_append_left _ (mem_of_getElem? ((getElem?_zip_eq_some (z := (a, a))).2 ⟨u, u⟩))) (.base z)).1 rfl).eq
variable {D : Design} {accts : List Acct} {roles : List Role} {mde : Mode} {P : List Ev → Bool} {L : Leak}
  (ok : RdOk Rd) (loc : Loc D accts roles mde P Rd) (tw : StrictTotal lw) {n : Nat} {t t' : Tape A} {p p' : Play D accts roles}
include ok loc
/-- a play alike to p is the run of the other world under every labelling that gives mates p's labels -/
theorem carry (tw : StrictTotal lw) (h : Run Rd lw s w l n t p) (i : Inj l t.vis) (r : Play D accts roles) (g : r.good mde P = true)
    (a : r.act = (t.rq.map (w' · |>.1), t.rq.map (w' · |>.2))) (e : OEq p.lt r.lt (p.seen 0) (r.seen 0)) :
    ∃ t' : Tape A, Al t.doc t'.doc ∧ frame t'.inp t'.out = r.seen 0 ∧ (∀ c, Coded c l → ∃ l', Coded c l' ∧ t'.vis.map l' = t.vis.map l) ∧
      ∀ l', t'.vis.map l' = t.vis.map l → t'.obs l' = t.obs l ∧ Inj l' t'.vis ∧
        ∃ q : Play D accts roles, Run Rd lw s w' l' n t' q ∧ q.good mde P = true ∧ q.x = r.x := by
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
  have fo := fol_map (l' := l') ok u h.2.1 fun x m => ⟨hf x m, k x m⟩
  have on : On w' (t.map f) r := on_of a fr.symm
  obtain ⟨q, b1, b2, b3, b4, b5⟩ := loc.whole r g (ord_total tw l') (V := (· ∈ (t.map f).vis))
    (fun x m => m.elim (fun m => fr_vis (fr ▸ m)) fun m => fol_rd ok fo x (on.seen 1 ▸ m)) fun a b x y => by
      rw [vis_map, mem_map] at x y; obtain ⟨a, x, rfl⟩ := x; obtain ⟨b, y, rfl⟩ := y
      rw [← o _ _ _ _ (hf a x) (hf b y), h.1]; exact (ord_mate (l' := l') (a := f a) (b := f b) (k a x) (k b y) fun e => ⟨i a x b y e, congrArg f (i a x b y e)⟩).symm
  refine ⟨?_, fun a x b y e => ?_, q, ⟨b1, fo, on_of (b2.trans a) (b5.trans fr.symm)⟩, b4, b3⟩
  · simp only [Tape.obs, doc_map, dmap_dmap]; exact congrArg _ (dmap_congr k)
  · rw [vis_map, mem_map] at x y; obtain ⟨a, x, rfl⟩ := x; obtain ⟨b, y, rfl⟩ := y
    exact congrArg f (i a x b y ((k a x).symm.trans (e.trans (k b y))))
/-- runs with one transcript whose frames are alike are alike in order too, after a rerun -/
theorem align (h : Run Rd lw s w l n t p) (h' : Run Rd lw s w' l' n t' p') (i : Inj l t.vis) (g : p'.good mde P = true) (ob : t.obs l = t'.obs l') (al : Al t.doc t'.doc) :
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
variable (D accts roles mde P L Rd lw s) in
/-- the run of n steps is in the class, no two held words share a label, and the test E on transcript and leak says yes -/
def Win (w : A → Ev × Nat) (n : Nat) (E : List A × Doc W → Doc Nat → Prop) (M : Tape A → Play D accts roles → Prop) (l : Term → W) : Prop :=
  ∃ t p, Run Rd lw s w l n t p ∧ p.good mde P = true ∧ Inj l t.vis ∧ M t p ∧ E (t.obs l) (L roles p.x)
/-- LAW. On fresh labels every test on transcript and leak holds for the right world at least as often as for matched runs of the left. -/
theorem law (tw : StrictTotal lw) (wi : ∀ lt, Wire (D Term (symOps lt))) (cnt : CountBox D mde P L accts roles) {O} [Fintype O] {U c} {lab : O → Term → W}
    (cy : Cyl U lab) (cd : ∀ o, Coded c (lab o))
    (hU : ∀ v, v = w ∨ v = w' → ∀ l t (p : Play D accts roles), Coded c l → Run Rd lw s v l n t p → p.good mde P = true → ∀ x ∈ t.vis, U x)
    (E : List A × Doc W → Doc Nat → Prop) (hE : ∀ o a b, LeakEq a b → E o a → E o b) :
    (Finset.univ.filter fun o => Win lw Rd s D accts roles mde P L w n E (Matched mde P L w') (lab o)).card ≤
    (Finset.univ.filter fun o => Win lw Rd s D accts roles mde P L w' n E (fun _ _ => True) (lab o)).card := by
  let I := {o // Win lw Rd s D accts roles mde P L w n E (Matched mde P L w') (lab o)}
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
  choose T' t1 t2 t3 t4 using fun i => carry (w' := w') ok loc tw (ru (ρ i)) (ij _) (r i) (rg i) ((ra i).trans (qa _)) (ro i)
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
end LedgerRules.Law
