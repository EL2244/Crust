import LedgerRules.ByteWordMachine
import LedgerRules.SlotSortingCores
/-! The law for designs whose clauses hold under orders with a least and a greatest word: ties at the ends are broken for 0 and all-ones. -/
set_option linter.unusedSectionVars false
open Classical in
/-- in the class, under an order with ends -/
noncomputable def LedgerRules.Play.gdE {D a r} (p : LedgerRules.Play D a r) (mde : LedgerRules.Mode) (P : List LedgerRules.Ev → Bool) : Bool := p.good mde P && decide (LedgerRules.PassiveSlot.ends p.lt)
namespace LedgerRules.Law.EndedOrderLaw
open LedgerRules.Criterion LedgerRules.Criterion.TwoOrders LedgerRules.PassiveSlot List Classical
theorem gdE_iff {D a r mde P} {p : Play D a r} : p.gdE mde P = true ↔ p.good mde P = true ∧ ends p.lt := by simp [Play.gdE]
def topT : Term := ChainCircuits.oneQuad (ChainCircuits.val symOps)
def key (a : Term) : Nat := if a = .num 0 then 0 else if a = topT then 2 else 1
section
variable {W A : Type} [DecidableEq W]
/-- byte order, with 0 first and all-ones last -/
def ord (lw : W → W → Bool) (l : Term → W) (a b : Term) : Bool := decide (key a < key b) || (key a == key b && (lw (l a) (l b) || (l a == l b && Term.lt a b)))
variable {D : Design} {accts : List Acct} {roles : List Role}
/-- the experiment: n steps of s against the machine, words in the order of their labels -/
def Run (Rd : Doc Term → Term → Prop) (lw : W → W → Bool) (s : Strat W A) (w : A → Ev × Nat) (l : Term → W) (n : Nat) (t : Tape A) (p : Play D accts roles) : Prop :=
  p.lt = ord lw l ∧ Fol Rd s l n t ∧ On w t p
variable (D) (mde : Mode) (P : List Ev → Bool) (L : Leak) (accts roles)
/-- Local, strong form: only the order of words seen or written before the last answer, and of Rd, decides more than the order in sets. -/
def Loc (Rd : Doc Term → Term → Prop) : Prop := ∀ (p : Play D accts roles) (lt : Term → Term → Bool), p.gdE mde P = true → StrictTotal lt → ends lt →
  (∀ a b, (a ∈ (p.seen 1).words ∨ Rd (p.seen 1) a) → (b ∈ (p.seen 1).words ∨ Rd (p.seen 1) b) → lt a b = p.lt a b) →
  ∃ q : Play D accts roles, q.lt = lt ∧ q.act = p.act ∧ q.x = p.x ∧ q.gdE mde P = true ∧ q.seen 1 = p.seen 1 ∧
    ∀ o, StrictTotal o → q.w.view.map (·.wire o) = p.w.view.map (·.wire o)
variable {D accts roles}
/-- a premise of the privacy clauses: the other world's requests have a play in the class, alike before the last answer, with the same leak -/
def Matched (w' : A → Ev × Nat) (t : Tape A) (p : Play D accts roles) : Prop := ∃ q : Play D accts roles,
  q.act = (t.rq.map (w' · |>.1), t.rq.map (w' · |>.2)) ∧ q.gdE mde P = true ∧ LeakEq (L roles p.x) (L roles q.x) ∧ OEq p.lt q.lt (p.seen 1) (q.seen 1)
def Fr (p q : Play D accts roles) (d : Doc Term) : Prop :=
  ∃ r : Play D accts roles, r.act = q.act ∧ r.gdE mde P = true ∧ LeakEq (L roles p.x) (L roles r.x) ∧ OEq p.lt r.lt (p.seen 0) (r.seen 0) ∧ r.seen 0 = d
end
def CountAt (D : Design) (mde : Mode) (P : List Ev → Bool) (L : Leak) (accts : List Acct) (roles : List Role) : Prop := ∀ (p q : Play D accts roles),
  p.gdE mde P = true → q.gdE mde P = true → LeakEq (L roles p.x) (L roles q.x) → OEq p.lt q.lt (p.seen 1) (q.seen 1) →
  ∃ f : Doc Term → Doc Term, (∀ d, Fr mde P L p p d → Fr mde P L p q (f d)) ∧ ∀ d e, Fr mde P L p p d → Fr mde P L p p e → f d = f e → d = e
theorem count_of {D mde P L a r} (h : CountAtO D ends mde P L a r) (u : ∀ p q : Play D a r, p.gdE mde P = true → q.act = p.act → ends q.lt → q.x = p.x) : CountAt D mde P L a r := fun p q g g' l e =>
  let ⟨f, b, c⟩ := h p q (gdE_iff.1 g).2 (gdE_iff.1 g').2 (gdE_iff.1 g).1 (gdE_iff.1 g').1 l e
  have k : ∀ d, Fr mde P L p p d → FrO ends mde P L p p d := fun _ ⟨r, x, y, _, z⟩ => ⟨r, (gdE_iff.1 y).2, x, (gdE_iff.1 y).1, congrArg _ (u p r g x (gdE_iff.1 y).2), z⟩
  ⟨f, fun d m => let ⟨r, o, x, y, z, v⟩ := b d (k d m); ⟨r, x, gdE_iff.2 ⟨y, o⟩, z ▸ l, v⟩, fun d e m n => c d e (k d m) (k e n)⟩
variable {W A : Type} [DecidableEq W] {lw : W → W → Bool} {l l' : Term → W} {Rd : Doc Term → Term → Prop} {s : Strat W A} {w w' : A → Ev × Nat}
theorem ord_total (t : StrictTotal lw) (f : Term → W) : StrictTotal (ord lw f) := by
  have k := Law.ord_total t f
  have e : ∀ a b, ord lw f a b = true ↔ key a < key b ∨ key a = key b ∧ Law.ord lw f a b = true := fun a b => by simp [ord, Law.ord]
  refine ⟨fun a => Bool.eq_false_iff.2 fun h => ?_, fun a b c => ?_, fun a b => ?_⟩
  · rw [e, k.1] at h; simp at h
  · simp only [e]; rintro (x | ⟨x, x'⟩) (y | ⟨y, y'⟩)
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inr ⟨x.trans y, k.2.1 _ _ _ x' y'⟩
  · simp only [e]; rcases Nat.lt_trichotomy (key a) (key b) with x | x | x
    · exact .inr (.inl (.inl x))
    · exact (k.2.2 a b).imp_right (·.imp (.inr ⟨x, ·⟩) (.inr ⟨x.symm, ·⟩))
    · exact .inr (.inr (.inl x))
theorem top_ne : topT ≠ .num 0 := by decide
theorem ord_ends (f : Term → W) : ends (ord lw f) := fun x => ⟨fun n => by
    have n : x ≠ .num 0 := n
    show ord lw f (.num 0) x = true; simp only [ord, key, n, ite_true, ite_false]; split <;> rfl,
  fun n => by
    rw [show ChainCircuits.oneQuad (ChainCircuits.val (symOps (ord lw f))) = topT from rfl] at n ⊢
    have : key x < key topT := by simp only [key, n, top_ne, ite_true, ite_false]; split <;> omega
    exact Bool.or_eq_true_iff.2 (.inl (decide_eq_true this))⟩
theorem key_mate {S a b} (u : BiU S) (c : C2 S a b) : key b = key a := by
  have x := u _ _ _ _ c (.num 0); have y : a = topT ↔ b = topT := u _ _ _ _ c (.num _); simp only [key, x, y]
theorem ord_mate {x y a b} (p : l' a = l x) (q : l' b = l y) (k1 : key a = key x) (k2 : key b = key y) (i : l x = l y → x = y ∧ a = b) : ord lw l x y = ord lw l' a b := by
  have := Law.ord_mate (lw := lw) p q i; unfold Law.ord at this; unfold ord; rw [this, k1, k2]
section
variable {D : Design} {accts : List Acct} {roles : List Role}
theorem run_pre {n t} {p : Play D accts roles} (h : Run Rd lw s w l (n + 1) t p) : ∃ t', ∃ q : Play D accts roles, Run Rd lw s w l n t' q ∧ t'.vis ⊆ t.vis := by
  obtain ⟨e, f, o⟩ := h
  cases f with
  | ask f _ _ => exact ⟨_, p, ⟨e, f, o⟩, fun _ => vis_ask⟩
  | mv v f _ _ _ => obtain ⟨q, a, b, _⟩ := on_pre o; exact ⟨_, q, ⟨a.trans e, f, b⟩, fun _ => vis_mv⟩
theorem run_uniq (wi : ∀ lt, Wire (D Term (symOps lt))) : ∀ {n t t'} {p q : Play D accts roles}, Run Rd lw s w l n t p → Run Rd lw s w l n t' q →
    t = t' ∧ p.x = q.x ∧ ∀ mde P, p.gdE mde P = q.gdE mde P := by
  have fin : ∀ {t t' : Tape A} {p q : Play D accts roles}, p.lt = q.lt → On w t p → On w t' q → t.rq = t'.rq → t.inp = t'.inp → t.asks = t'.asks →
      t = t' ∧ p.x = q.x ∧ ∀ mde P, p.gdE mde P = q.gdE mde P := fun {t t' p q} e a b x y z => by
    have := det wi p q e (by rw [a.1, b.1, x]) (by rw [a.2.1, b.2.1, y])
    refine ⟨?_, this.1, fun c P => by unfold Play.gdE; rw [this.2.2, e]⟩
    have o : t.out = t'.out := by rw [← a.2.2, ← b.2.2, this.2.1, e]
    cases t; cases t'; simp_all
  intro n; induction n with
  | zero => rintro _ _ p q ⟨e, f, o⟩ ⟨e', f', o'⟩; cases f; cases f'; exact fin (e.trans e'.symm) o o' rfl rfl rfl
  | succ n ih =>
    rintro _ _ p q ⟨e, f, o⟩ ⟨e', f', o'⟩
    cases f with
    | ask f k _ =>
      cases f' with
      | ask f' k' _ => cases (ih ⟨e, f, o⟩ ⟨e', f', o'⟩).1; cases k.symm.trans k'; exact fin (e.trans e'.symm) o o' rfl rfl rfl
      | mv _ f' k' _ _ => obtain ⟨_, a, b, _⟩ := on_pre o'; cases (ih ⟨e, f, o⟩ ⟨a.trans e', f', b⟩).1; cases k.symm.trans k'
    | mv _ f k _ _ =>
      obtain ⟨_, a0, b0, _⟩ := on_pre o
      cases f' with
      | ask f' k' _ => cases (ih ⟨a0.trans e, f, b0⟩ ⟨e', f', o'⟩).1; cases k.symm.trans k'
      | mv _ f' k' _ _ =>
        obtain ⟨_, a, b, _⟩ := on_pre o'; cases (ih ⟨a0.trans e, f, b0⟩ ⟨a.trans e', f', b⟩).1; cases k.symm.trans k'
        exact fin (e.trans e'.symm) o o' rfl rfl rfl
/-- Loc for the whole view -/
theorem Loc.whole {mde P} (h : Loc D accts roles mde P Rd) (p : Play D accts roles) {lt} (g : p.gdE mde P = true) (o : StrictTotal lt) (oe : ends lt) {V : Term → Prop}
    (a : ∀ x, x ∈ (p.seen 0).words ∨ Rd (p.seen 1) x → V x) (e : ∀ a b, V a → V b → lt a b = p.lt a b) :
    ∃ q : Play D accts roles, q.lt = lt ∧ q.act = p.act ∧ q.x = p.x ∧ q.gdE mde P = true ∧ q.seen 0 = p.seen 0 := by
  have sub : ∀ x, x ∈ (p.seen 1).words ∨ Rd (p.seen 1) x → V x := fun x m => a x (m.imp_left fun m => by
    simp only [Play.seen, Doc.words, mem_append, wl] at m ⊢
    exact m.imp_right fun ⟨d, u, z⟩ => let ⟨y, v, k⟩ := mem_map.1 u; ⟨d, mem_map.2 ⟨y, mem_of_mem_drop v, k⟩, z⟩)
  obtain ⟨q, rfl, b, c, d, f, k⟩ := h p lt g o oe fun x y u v => e x y (sub x u) (sub y v)
  refine ⟨q, rfl, b, c, d, ?_⟩
  have vw : ∀ d ∈ p.w.view, ∀ x ∈ d.words, V x := fun d m x u => a x (.inl (mem_append_right _ (wl.2 ⟨_, mem_map_of_mem m, mem_wire.2 u⟩)))
  unfold Play.seen at f ⊢; rw [(Doc.cons.inj f).1, drop_zero, drop_zero, k _ o]
  exact congrArg _ (congrArg _ (map_congr_left fun d m => wire_congr fun x u y v => e x y (vw d m x u) (vw d m y v)))
end
variable {D : Design} {accts : List Acct} {roles : List Role} {mde : Mode} {P : List Ev → Bool} {L : Leak}
  (ok : RdOk Rd) (loc : Loc D accts roles mde P Rd) (tw : StrictTotal lw) {n : Nat} {t t' : Tape A} {p p' : Play D accts roles}
include ok loc
/-- a play alike to p is the run of the other world under every labelling that gives mates p's labels -/
theorem carry (tw : StrictTotal lw) (h : Run Rd lw s w l n t p) (i : Inj l t.vis) (r : Play D accts roles) (g : r.gdE mde P = true)
    (a : r.act = (t.rq.map (w' · |>.1), t.rq.map (w' · |>.2))) (e : OEq p.lt r.lt (p.seen 0) (r.seen 0)) :
    ∃ t' : Tape A, Al t.doc t'.doc ∧ frame t'.inp t'.out = r.seen 0 ∧ (∀ c, Coded c l → ∃ l', Coded c l' ∧ t'.vis.map l' = t.vis.map l) ∧
      ∀ l', t'.vis.map l' = t.vis.map l → t'.obs l' = t.obs l ∧ Inj l' t'.vis ∧
        ∃ q : Play D accts roles, Run Rd lw s w' l' n t' q ∧ q.gdE mde P = true ∧ q.x = r.x := by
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
  obtain ⟨q, b1, b2, b3, b4, b5⟩ := loc.whole r g (ord_total tw l') (ord_ends l') (V := (· ∈ (t.map f).vis))
    (fun x m => m.elim (fun m => fr_vis (fr ▸ m)) fun m => fol_rd ok fo x (on.seen 1 ▸ m)) fun a b x y => by
      rw [vis_map, mem_map] at x y; obtain ⟨a, x, rfl⟩ := x; obtain ⟨b, y, rfl⟩ := y
      rw [← o _ _ _ _ (hf a x) (hf b y), h.1]; exact (ord_mate (l' := l') (a := f a) (b := f b) (k a x) (k b y) (key_mate u (hf a x)) (key_mate u (hf b y)) fun e => ⟨i a x b y e, congrArg f (i a x b y e)⟩).symm
  refine ⟨?_, fun a x b y e => ?_, q, ⟨b1, fo, on_of (b2.trans a) (b5.trans fr.symm)⟩, b4, b3⟩
  · simp only [Tape.obs, doc_map, dmap_dmap]; exact congrArg _ (dmap_congr k)
  · rw [vis_map, mem_map] at x y; obtain ⟨a, x, rfl⟩ := x; obtain ⟨b, y, rfl⟩ := y
    exact congrArg f (i a x b y ((k a x).symm.trans (e.trans (k b y))))
/-- runs with one transcript whose frames are alike are alike in order too, after a rerun -/
theorem align (h : Run Rd lw s w l n t p) (h' : Run Rd lw s w' l' n t' p') (i : Inj l t.vis) (g : p'.gdE mde P = true) (ob : t.obs l = t'.obs l') (al : Al t.doc t'.doc) :
    ∃ r : Play D accts roles, r.act = p'.act ∧ r.x = p'.x ∧ r.gdE mde P = true ∧ OEq p.lt r.lt (p.seen 0) (r.seen 0) ∧ r.seen 0 = p'.seen 0 := by
  obtain ⟨_, u, _⟩ := oeq_iff.1 al; have pr := oeq_pr al
  have lb : ∀ a b, Z t.doc t'.doc a b → l' b = l a := fun a b m => by
    obtain ⟨j, e⟩ := getElem?_of_mem m; have e := getElem?_zip_eq_some.1 e
    have := congrArg (·.2.words[j]?) ob; simp only [Tape.obs, dmap_words, getElem?_map, e.1, e.2, Option.map_some] at this
    exact (Option.some.inj this).symm
  have sn := h.2.2.seen 0; have sn' := h'.2.2.seen 0; rw [drop_zero] at sn sn'
  obtain ⟨r, b1, b2, b3, b4, b5⟩ := loc.whole p' g (pull_ord p.ord (back (Z t.doc t'.doc))) (keeps_ends _ _ u (h.1 ▸ ord_ends l)) (V := (· ∈ t'.vis))
    (fun x m => m.elim (fun m => fr_vis (sn' ▸ m)) fun m => fol_rd ok h'.2.1 x (h'.2.2.seen 1 ▸ m)) fun a b x y => by
      obtain ⟨a', x', x⟩ := pr.flip.left a x; obtain ⟨b', y', y⟩ := pr.flip.left b y
      rw [← pull_ord2 u _ _ _ _ (.base x) (.base y), h.1, h'.1]
      exact ord_mate (lb _ _ x) (lb _ _ y) (key_mate u (.base x)) (key_mate u (.base y)) fun e => ⟨i _ x' _ y' e, (u _ _ _ _ (.base x) (.base y)).1 (i _ x' _ y' e)⟩
  refine ⟨r, b2, b3, b4, oeq_of u (b1 ▸ pull_ord2 u) ?_, b5⟩
  rw [b5, sn, sn']; cases pr with | cons a _ => exact a.mono fun _ _ _ _ => .base
omit ok loc in
variable (D accts roles mde P L Rd lw s) in
/-- the run of n steps is in the class, no two held words share a label, and the test E on transcript and leak says yes -/
def Win (w : A → Ev × Nat) (n : Nat) (E : List A × Doc W → Doc Nat → Prop) (M : Tape A → Play D accts roles → Prop) (l : Term → W) : Prop :=
  ∃ t p, Run Rd lw s w l n t p ∧ p.gdE mde P = true ∧ Inj l t.vis ∧ M t p ∧ E (t.obs l) (L roles p.x)
/-- LAW. On fresh labels every test on transcript and leak holds for the right world at least as often as for matched runs of the left. -/
theorem law (tw : StrictTotal lw) (wi : ∀ lt, Wire (D Term (symOps lt))) (cnt : CountAt D mde P L accts roles) {O} [Fintype O] {U c} {lab : O → Term → W}
    (cy : Cyl U lab) (cd : ∀ o, Coded c (lab o))
    (hU : ∀ v, v = w ∨ v = w' → ∀ l t (p : Play D accts roles), Coded c l → Run Rd lw s v l n t p → p.gdE mde P = true → ∀ x ∈ t.vis, U x)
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
  have fr : ∀ i, Fr mde P L (p (ρ i)) (p (ρ i)) ((p i).seen 0) := fun i => by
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
end LedgerRules.Law.EndedOrderLaw
