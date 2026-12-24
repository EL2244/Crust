import LedgerRules.PlanInvariant
/-! Typed closure: the design hashes records of at most aK places; packed numbers sit at the places ty; elsewhere a number is below 2^64 or the parameter word. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.TypedClosure
open List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Q : W → Prop}
def aK : Nat := 262144
/-- place j of a record of tag t and n places holds a number; 66 is the tag of a history file's record -/
def ty (t n j : Nat) : Bool := (t == DomainTagNumber.f || t == DomainTagNumber.msg || t == DomainTagNumber.al || t == 66) && j == 1 || t == DomainTagNumber.L && j == 2 || t == DomainTagNumber.m && j ≤ 2 || t == DomainTagNumber.u && j == 0 ||
  t == DomainTagNumber.dig && 3 ≤ n && (j == 1 || j == 2 || j == 6 || j == 7)
abbrev pl (t : Nat) : Prop := t < 256 ∧ t ∉ [DomainTagNumber.f, DomainTagNumber.msg, DomainTagNumber.al, 66, DomainTagNumber.L, DomainTagNumber.m, DomainTagNumber.u, DomainTagNumber.dig]
macro "tg" : tactic => `(tactic| first | assumption | decide | ((repeat' split) <;> decide))
def Nm (o : Ops W) (x : W) : Prop := ∃ k : Nat, k < 2 ^ 256 ∧ x = o.num k
def Plc (o : Ops W) (Q : W → Prop) (t n : Nat) : Nat → List W → Prop
  | _, [] => True | j, x :: r => (bif ty t n j then Nm o x else Q x) ∧ Plc o Q t n (j + 1) r
structure Closed (o : Ops W) (P : Par) (Q : W → Prop) : Prop where
  H : ∀ t xs, t < 256 → xs.length ≤ aK → Plc o Q t xs.length 0 xs → Q (o.H t xs)
  num : ∀ k : Nat, k < 2 ^ 64 → Q (o.num k)
  par : Q ((val o).pk P.branch P.pid P.win P.MAX)
theorem plc_of {t n} : ∀ {xs j}, (∀ i, j ≤ i → ty t n i = false) → AllQ Q xs → Plc o Q t n j xs
  | [], _, _, _ => trivial | x :: r, j, h, k => ⟨by rw [h j (Nat.le_refl _)]; exact k x (.head _), plc_of (fun i l => h i (by omega)) fun y m => k y (.tail _ m)⟩
theorem plc_small (c : Closed o P Q) {t n} : ∀ {l : List Nat} {j}, (∀ i ∈ l, i < 2 ^ 64) → Plc o Q t n j (l.map fun i : Nat => o.num i)
  | [], _, _ => trivial
  | x :: r, j, h => ⟨by have := h x (.head _); cases ty t n j; exact c.num _ this; exact ⟨x, by omega, rfl⟩, plc_small c fun i m => h i (.tail _ m)⟩
theorem digArgs {a b d e f g h i r} (ha : Q a) (hb : Nm o b) (hd : Nm o d) (he : Q e) (hf : Q f) (hg : Q g) (hh : Nm o h) (hi : Nm o i) (hr : AllQ Q r) :
    Plc o Q DomainTagNumber.dig (a :: b :: d :: e :: f :: g :: h :: i :: r).length 0 (a :: b :: d :: e :: f :: g :: h :: i :: r) := by
  have := plc_of (o := o) (t := DomainTagNumber.dig) (n := r.length + 8) (j := 8) (fun i l => by simp [ty]; omega) hr
  simp [Plc, ty, DomainTagNumber.dig, DomainTagNumber.m, DomainTagNumber.u, *]
theorem nm_pk (a b d e) : Nm o ((val o).pk a b d e) := ⟨_, by
  have := a.toNat_lt; have := b.toNat_lt; have := d.toNat_lt; have := e.toNat_lt; unfold limbs; omega, rfl⟩
theorem nm_u {k x} (h : Nm o x) : Nm o (u (val o) P k x) := by unfold ChainCircuits.u; split; exact nm_pk ..; exact h
theorem len_chunks {α} {C n} {l k : List α} (m : k ∈ chunks C n l) : k.length ≤ C := by
  induction n generalizing l with
  | zero => cases m
  | succ n ih => exact (mem_cons.1 m).elim (· ▸ length_take_le ..) ih
theorem le_sum {α} (f : α → Nat) {y} : ∀ {l : List α}, y ∈ l → (f y : Int) ≤ (l.map fun y => (f y : Int)).sum := by
  have p : ∀ l : List α, 0 ≤ (l.map fun y => (f y : Int)).sum := fun l => by induction l; simp; simp only [map_cons, sum_cons]; omega
  intro l m; induction m with
  | head r => have := p r; simp only [map_cons, sum_cons]; omega
  | tail _ _ i => simp only [map_cons, sum_cons]; omega
theorem len3 {α β} (f : α → List β) (h : ∀ a, (f a).length = 3) (l : List α) : (l.flatMap f).length = 3 * l.length := by
  induction l with | nil => rfl | cons a l i => simp only [flatMap_cons, length_append, h, i, length_cons]; omega
def ID (d : Draft W) : Prop := d.acts.length ≤ 2 ^ 16 ∧ d.hd.coin < 2 ^ 256 ∧ ∀ y, some y ∈ d.acts → y.1.sp = true → y.2.2.2.1 < 2 ^ 64
def IC (x : Cell W) : Prop := x.blinds.length ≤ 120 ∧ x.acts.length ≤ 60
/-- sizes that an honest plan keeps -/
def IP (p : Plan W) : Prop := ID p.dr ∧ p.q.hd.coin < 2 ^ 256 ∧ (∀ x ∈ p.q.cells, IC x) ∧ ∀ j, p.Key j → j < 2 ^ 64
theorem draft_id (hP : P.Ok) {live ks x} {q : Req (Note W) W} {z d} (e : draft o P live ks x q z = some d) (i : ∀ y ∈ q.ins, y.1.2 < 2 ^ 64) : ID d := by
  refine (and_assoc.1 ⟨?_, fun y m s => let ⟨t, a, _, _, b⟩ := draft_key e m s; b ▸ i t a⟩)
  obtain ⟨_, gd, e⟩ := Option.bind_eq_some_iff.1 e
  replace gd := guard_ok gd; simp only [Bool.and_eq_true, decide_eq_true_eq, length_nil] at gd
  have := gd.1.1.1.1.1.1.1.2; have := hP.sum.2
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at e
  split at e <;> obtain ⟨gr, hg, e⟩ := Option.bind_eq_some_iff.1 e <;> cases e <;> exact ⟨by simp; omega, gd.1.1.2⟩
theorem close_perm {Au low} {d : Draft W} {ord p} (e : d.close o P Au low ord = some p) : ord ~ range d.acts.length :=
  let ⟨_, g, _⟩ := Option.bind_eq_some_iff.1 e; isPerm_iff.1 (guard_ok g)
theorem cells_ic (hP : P.Ok) {co : Nat → W} {rho x1 fee} : ∀ {ls j s ow}, (∀ l ∈ ls, l.length ≤ P.C) → ∀ x ∈ mkCells P co rho x1 fee j s ow ls, IC x
  | [], _, _, _, _ => nofun
  | l :: r, _, _, _, h => forall_mem_cons.2 ⟨by have := h l (.head _); have := hP.C.2; simp [IC]; omega, cells_ic hP fun l m => h l (.tail _ m)⟩
theorem close_ip (hP : P.Ok) {Au low} {d : Draft W} {ord p} (e : d.close o P Au low ord = some p) (i : ID d) : IP p := by
  refine and_assoc.1 (and_assoc.1 ⟨?_, fun j k => let ⟨y, a, b, c⟩ := close_key e k; c ▸ i.2.2 y a b⟩)
  obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨pv, g, e⟩ := Option.bind_eq_some_iff.1 e
  cases e; exact ⟨⟨i, i.2.1⟩, cells_ic hP fun _ => len_chunks⟩
namespace Closed
variable (c : Closed o P Q)
include c
theorem n (a) : Q ((val o).n a) := c.num _ (by have := a.toNat_lt; simp [limbs, val]; omega)
theorem zero : Q (zero o) := c.n _
theorem Hp {t xs} (x : AllQ Q xs) (l : xs.length ≤ aK) (g : pl t := by tg) : Q (o.H t xs) := c.H _ _ g.1 l (plc_of (fun i _ => by
  have := g.2; simp only [mem_cons, not_or, not_mem_nil] at this; simp [ty, this]) x)
theorem h1 {t a} (x : Q a) (g : pl t := by tg) : Q (o.H t [a]) := c.Hp (by simpa using x) (by simp [aK])
theorem h2 {t a b} (x : Q a) (y : Q b) (g : pl t := by tg) : Q (o.H t [a, b]) := c.Hp (by simp [x, y]) (by simp [aK])
theorem h3 {t a b d} (x : Q a) (y : Q b) (z : Q d) (g : pl t := by tg) : Q (o.H t [a, b, d]) := c.Hp (by simp [x, y, z]) (by simp [aK])
theorem h4 {t a b d e} (x : Q a) (y : Q b) (z : Q d) (v : Q e) (g : pl t := by tg) : Q (o.H t [a, b, d, e]) := c.Hp (by simp [x, y, z, v]) (by simp [aK])
theorem u {k x} (h : Q x) : Q (u (val o) P k x) := by unfold ChainCircuits.u; split; exact c.zero; exact h
theorem getD {l : List W} (h : AllQ Q l) (i) : Q (l.getD i (ChainCircuits.zero o)) := by
  rw [getD_eq_getElem?_getD]; cases e : l[i]? with
  | none => exact c.zero
  | some x => exact h x (mem_of_getElem? e)
theorem root (t d) {xs : List W} (h : AllQ Q xs) (g : pl t := by tg) : Q (root o t d xs) := by
  induction d generalizing xs with
  | zero => cases xs with | nil => exact c.zero | cons a r => exact h a (.head _)
  | succ d ih => cases xs with
    | nil => exact c.zero
    | cons a r => exact c.h2 (ih fun x m => h x (mem_of_mem_take m)) (ih fun x m => h x (mem_of_mem_drop m))
theorem push (t) {f : Fr W} {x} (h : FrQ Q f) (g : Q x) (z : pl t := by tg) : FrQ Q (f.push o t x) := by
  induction f generalizing x with
  | nil => exact h
  | cons a r ih => cases a with
    | none => intro y m; rcases mem_cons.1 m with e | m; cases e; exact g; exact h y (.tail _ m)
    | some l =>
      intro y m; rcases mem_cons.1 m with e | m; cases e
      exact ih (fun y m => h y (.tail _ m)) (c.h2 (h l (.head _)) g) y m
theorem froot (t) {f : Fr W} (h : FrQ Q f) (z : pl t := by tg) : Q (f.root o t) := by
  have : ∀ a : Option W, (∀ x, a = some x → Q x) → Q ((f.foldl (Fr.up o t) a).getD (ChainCircuits.zero o)) := by
    induction f with
    | nil => intro a k; cases a with | none => exact c.zero | some x => exact k x rfl
    | cons y r ih =>
      refine fun a k => ih (fun x m => h x (.tail _ m)) _ fun x e => ?_
      cases a <;> cases y <;> cases e
      · exact c.h2 (h _ (.head _)) c.zero
      · exact c.h2 (k _ rfl) c.zero
      · exact c.h2 (h _ (.head _)) (k _ rfl)
  exact this none nofun
theorem word {an : Anc W} (k : AncQ Q an) : Q (an.word o P) := c.h4 (c.n _) k.1 k.2.1 k.2.2
theorem spW {as n} (x : Q (ChainCircuits.root o DomainTagNumber.sp (P.lgE + 1) (oldOf o P as n))) (y : AllQ Q (spOf o P as n)) : Q (spW o P as n) := by
  unfold ChainCircuits.spW; split; exact c.zero; exact c.h2 x (c.root _ _ y)
theorem cm {n : Note W} (h : DQ Q (dNote n)) : Q (n.cm o) := let ⟨a, b, d⟩ := dq_note.1 h; c.h3 (c.h2 d a) b (c.n _)
theorem mkOf {a b d e} (x : Q a) (y : Q b) (z : Q d) (v : Q e) : Q (mkOf (val o) P a b d e) := c.h4 (c.u x) y z (c.u v)
theorem hu (b : Hd W) (k : b.coin < 2 ^ 256) : Q (b.u o) := by
  unfold Hd.u; split; exact c.zero; exact c.H _ _ (by decide) (by simp [aK]) ⟨⟨_, k, rfl⟩, trivial⟩
theorem m {b : Hd W} (h : DQ Q (dHd b)) (k : b.coin < 2 ^ 256) : Q (b.m o P) := by
  obtain ⟨a, b, d⟩ := dq_hd.1 h
  exact c.H _ _ (by decide) (by simp [aK]) ⟨nm_pk .., nm_pk .., nm_u ⟨_, k, rfl⟩, c.u a, c.u (c.root _ _ (forall_mem_map.2 fun l m =>
    c.Hp (fun x q => d x (mem_chunks m q)) (Nat.le_trans (len_chunks m) (by decide)))), c.root _ _ b, trivial⟩
theorem hn {t a b} (x : Q a) (y : Nm o b) (g : t < 256 ∧ ty t 2 0 = false ∧ ty t 2 1 = true := by decide) : Q (o.H t [a, b]) :=
  c.H _ _ g.1 (by simp [aK]) (by simp [Plc, g, x, y])
theorem rest {l : Link W U Bool} (h : DQ Q (dLink l)) : Q (l.rest (val o) P) ∧ Q (l.cell (val o) P) :=
  let ⟨a, b, d⟩ := dq_link.1 h; have r : Q (l.rest (val o) P) := c.H _ _ (by decide) (by simp [aK]) ⟨b, c.u d, nm_pk .., trivial⟩; ⟨r, c.h2 a r⟩
theorem vfact {b : Body W} {anc} (h : DQ Q (dBody b)) (a : Q anc) (z : b.coin < 2 ^ 256) (k) : DQ Q (dFact (.v (b.vpub o P anc k))) := by
  obtain ⟨h, f, g⟩ := dq_body.1 h
  have s := c.getD (dq_hd.1 h).2.1
  refine dq_vfact.2 ⟨?_, forall_mem_map.2 fun i _ => ?_⟩
  · simp only [AllQ, forall_mem_cons]
    exact ⟨a, s _, s _, c.hu _ z, by simp only [Body.vpub]; split; exact f; exact c.zero, nofun⟩
  · split
    · next e => exact g _ (mem_of_getElem? e)
    · exact ⟨c.zero, c.zero⟩
theorem draft (hP : P.Ok) {live ks x} {q : Req (Note W) W} {z d} (e : draft o P live ks x q z = some d) (hz : Q z)
    (k : Q (ks (0, 0)).au ∧ Q (ks (0, 0)).hk) (i : ∀ y ∈ q.ins, DQ Q (dNote y.2) ∧ Q (ks y.1).bl ∧ y.1.2 < 2 ^ 64)
    (t : ∀ y ∈ q.outs, Q y.1 ∧ Q y.2.2) (g : Q q.chg) (m : AllQ Q q.memo) : DQ Q (dDraft d) ∧ ID d := by
  refine (and_iff_left_of_imp fun _ => draft_id hP e fun y m => (i y m).2.2).2 ?_
  obtain ⟨_, gd, e⟩ := Option.bind_eq_some_iff.1 e
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at e
  generalize hv : o.H DomainTagNumber.ck _ = ck at e
  replace gd := guard_ok gd; simp only [Bool.and_eq_true, decide_eq_true_eq, all_eq_true, length_nil] at gd
  have s2 := hP.sum.2; have mx := P.MAX.toNat_lt
  have vl : ∀ y ∈ q.outs, y.2.1 < 2 ^ 64 := fun y m => by
    by_cases f : sumV (q.ins.map (·.2)) - q.pub ≤ P.MAX.toNat
    · have := le_sum (l := q.outs) (·.2.1) m; have := beq_iff_eq.1 gd.1.1.1.1.1.1.1.1.1.1.1; omega
    · have := gd.1.1.1.1.1.1.2 y (mem_filter.2 ⟨m, by simp [f]⟩); omega
  have hk : Q ck := hv ▸ c.h3 k.2 hz (c.H _ _ (by decide) (by
      have := gd.1.1.1.1.1.1.1.2; have := len3 (fun y : W × Nat × W => [y.1, o.num y.2.1, y.2.2]) (fun _ => rfl) q.outs
      simp only [parW, length_append, length_cons, length_nil, length_map, aK]; omega) (by
    simp only [parW, cons_append, nil_append, map_nil]
    refine digArgs c.par (nm_pk ..) (nm_pk ..) (c.H _ _ (by decide) (by simp [aK]) ⟨k.1, c.zero, trivial⟩) (c.Hp m (Nat.le_trans gd.2 (by decide))) g ⟨_, gd.1.1.2, rfl⟩ (nm_pk ..) ?_
    simp only [AllQ, forall_mem_cons, forall_mem_append, forall_mem_map, forall_mem_flatMap]
    exact ⟨c.n _, fun y q => c.cm (i y q).1, fun y q => ⟨(t y q).1, c.num _ (vl y q), (t y q).2, nofun⟩⟩))
  have co : ∀ j, Q (o.H DomainTagNumber.co [ck, (val o).n j]) := fun _ => c.h2 hk (c.n _)
  split at e <;> obtain ⟨gr, hg, e⟩ := Option.bind_eq_some_iff.1 e <;> cases e
  case' isTrue =>
    have hg : Q gr := by
      obtain ⟨y, q, rfl⟩ := Option.map_eq_some_iff.1 hg
      exact c.cm (i _ (mem_of_head? q)).1
  case' isFalse => have hg : Q gr := Option.some.inj hg ▸ c.hu _ gd.1.1.2
  all_goals
    have r := c.h2 (t := DomainTagNumber.r) (co (.ofNat 0)) hg
    refine dq_draft.2 ⟨dq_hd.2 ⟨c.zero, nofun, m⟩, by simp only [AllQ, forall_mem_cons]; exact ⟨hk, k.1, co _, hg, r, g, nofun⟩,
      nofun, fun y my => ?_⟩
    simp only [map_nil, append_nil, mem_append, mem_map] at my
    rcases my with ⟨u, my, e⟩ | ⟨u, my, e⟩
    · cases e; have := i _ (fst_mem_of_mem_zipIdx my); exact ⟨dq_act.2 ⟨this.1, co _, nofun⟩, this.2.1, c.zero⟩
    · split at e <;> cases e
      have := t _ (fst_mem_of_mem_zipIdx my); have p := c.u (P := P) (k := .i_psi) (c.h2 (t := DomainTagNumber.pad) (c.u (P := P) (k := .i_pad_rho) r) (co (.ofNat (4 * u.2 + 2))))
      exact ⟨dq_act.2 ⟨dq_note.2 ⟨this.1, p, c.h2 this.2 p⟩, co _, nofun⟩, co _, co _⟩
theorem chg {q : SReq W} (h : DQ Q (dSReq q)) {n} (e : q.chg o P = some n) (f) : DQ Q (dNote (atFee n f)) := by
  obtain ⟨g, e1, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨x, l, e⟩ := Option.bind_eq_some_iff.1 e1
  have := (dq_cell.1 (h.req.2 x (mem_of_getLast? l))).2.2.2 g e
  exact dq_note.2 ⟨this.1, c.u (c.getD (dq_hd.1 h.req.1).2.1 _), this.2⟩
variable (hv : P.vt = .empty) (hP : P.Ok)
include hv hP
theorem link {x : Cell W} {au} (h : DQ Q (dCell x)) (a : Q au) (z : IC x) (lo hi) : Q (alOf o P x.z lo hi) ∧ DQ Q (dLink (x.link o P au lo hi)) := by
  obtain ⟨h1, h2, h3, h4⟩ := dq_cell.1 h
  have al : Q (alOf o P x.z lo hi) := c.hn h3.1 (nm_u (nm_pk ..))
  refine ⟨al, dq_link.2 ⟨c.Hp (forall_mem_cons.2 ⟨al, forall_mem_map.2 (forall_mem_map.2 fun b m => c.u (c.h2 a (h2 b m)))⟩) (by have := z.1; simp [aK]; omega),
    c.Hp ?_ (by have := z.2; have := hP.C.2; simp [Cell.as, aK]; omega), h3.2⟩⟩
  refine forall_mem_append.2 ⟨forall_mem_append.2 ⟨forall_mem_map.2 fun y m => ?_, fun _ m => eq_of_mem_replicate m ▸ c.zero⟩,
    forall_mem_singleton.2 ?_⟩
  · obtain ⟨k1, k2, k3⟩ := dq_act.1 (h1 _ (fst_mem_of_mem_zipIdx m))
    unfold Act.a; split
    · rw [hv]; exact c.zero
    · exact c.h2 k2 (c.u (c.cm k1))
  · split
    · next f e => exact c.hn (c.u (c.h2 (h4 f e).2 (h4 f e).1)) (nm_pk ..)
    · exact c.zero
theorem close {low} {d : Draft W} {ord p} (e : d.close o P box low ord = some p) (h : DQ Q (dDraft d)) (id : ID d) : DQ Q (dPlan p) := by
  have ic := (close_ip hP e id).2.2.1; have pm := close_perm e
  obtain ⟨ls, s, au, tau, h1, h2, h3, h4, e⟩ := close_inv e
  obtain ⟨k1, k2, k3, k4⟩ := dq_draft.1 h
  have k2' := k2
  simp only [AllQ, forall_mem_cons] at k2'
  obtain ⟨ck, da, _, _, rho, chg, _⟩ := k2'
  have rc : ∀ x, Q x → Q (d.rc.getD x) := fun x q => by cases e : d.rc; exact q; exact k3 _ e
  generalize hc : (fun i : Nat => o.H DomainTagNumber.co _) = co at *
  have cq : ∀ i, Q (co i) := fun i => hc ▸ c.h3 ck (c.H _ _ (by decide) (by have := pm.length_eq; have := id.1; simp [aK] at *; omega)
    ⟨by simpa [ty, DomainTagNumber.dig, DomainTagNumber.m, DomainTagNumber.u] using rc _ ck, plc_small c fun _ m => by have := mem_range.1 (pm.subset m); have := id.1; omega⟩) (c.n _)
  have a : Q au := h2.elim (· ▸ c.h1 (c.h1 (cq 2))) (· ▸ da)
  generalize hl : mkCells P _ _ _ _ _ _ _ _ = cells at *
  have cl : ∀ x ∈ cells, DQ Q (dCell x) := fun x m => by
    obtain ⟨l, m⟩ := zip_of_mem mkCells_len (hl ▸ m)
    obtain ⟨a1, a2, ⟨_, a3⟩, a4, a5⟩ := mkCells_zip m
    have i := fun y q => k4 y (h1 l (of_mem_zip m).2 y q)
    exact dq_cell.2 ⟨a1 ▸ forall_mem_map.2 fun y q => (i y q).1, fun b q => (a2 b q).elim
      (forall_mem_map.2 (fun y q => (i y q).2.1) b) fun ⟨_, e⟩ => e ▸ cq _, ⟨a3 ▸ cq _, a4 ▸ rho⟩,
      fun f e => Option.some.inj (a5 f e) ▸ ⟨chg, rc _ (cq 0)⟩⟩
  have lk := (forall_mem_map (P := fun l => DQ Q (dLink l))).2 fun x m => (c.link hv hP (cl x m) a (ic x (by rw [e]; exact m)) 0 (.ofNat cells.length)).2
  have k1 := dq_hd.1 k1
  rw [e]
  refine dq_plan.2 ⟨dq_draft.2 ⟨dq_hd.2 ⟨k1.1, k1.2.1, nofun⟩, k2, k3, k4⟩, ?_, ⟨a, cq 2⟩,
    forall_mem_map.2 fun l m => forall_mem_map.2 fun y q => (k4 y (h1 l m y q)).2.2, lk _ h4⟩
  simp only [dSReq, dq_list, forall_mem_cons, dq_n, dq_ws, dq_dl, Option.mem_toList]
  exact ⟨dq_hd.2 ⟨k1.1, forall_mem_map.2 fun l m => (c.rest (lk l m)).2, k1.2.2⟩, trivial, fun x e => h3 x e ▸ a, cl, nofun, nofun⟩
omit hP in
theorem pair {two K} {p : Pos W U Bool} {rho} (h : PosQ Q p) (r : Q rho) (e) :
    Q (p.key (val o) P e).2.1 ∧ Q (p.g0 (val o) P (ChainCircuits.hGap P two K) rho e) ∧ Q (p.g1 (val o) P (ChainCircuits.hGap P two K) rho e) := by
  obtain ⟨h, v⟩ := h
  simp only [AllQ, forall_mem_cons] at h
  obtain ⟨a, x, _, f, t, _⟩ := h
  have sel : ∀ {b u w}, Q u → Q w → Q ((val o).sel b u w) := fun {b _ _} u w => by cases b; exact w; exact u
  obtain ⟨v1, v2, v3⟩ : Q (P.vt.g (val o) p.o e p.row).1 ∧ Q (P.vt.g (val o) p.o e p.row).2 ∧ Q (P.vt.key (val o) p.o e p.row).2.1 := hv ▸ ⟨c.zero, c.zero, c.zero⟩
  have k : Q (p.key (val o) P e).2.1 := sel v3 (c.mkOf x a t f)
  have y : Q (p.y (val o) P rho) := c.h2 (sel (c.u a) (c.u r)) (sel (c.h1 x) x)
  exact ⟨k, sel (c.h3 k c.zero (c.n _)) (sel v1 (c.h3 (sel (c.h2 t y) f) (sel f (c.u y)) (c.n _))), sel (c.h3 k c.zero (c.n _)) (sel v2 y)⟩
end Closed
section
variable {two : Bool} {K : Nat} (c : Closed o P Q)
include c
theorem gapsY {l : List W} (h : AllQ Q l) : ∀ g ∈ gaps o (sortW o l), Q g.1 ∧ Q g.2 := fun g m =>
  have s := fun x q => h x ((sortW_perm o l).subset q)
  ⟨(mem_cons.1 (of_mem_zip m).1).elim (· ▸ c.zero) (s _), (mem_append.1 (of_mem_zip m).2).elim (s _) (mem_singleton.1 · ▸ c.zero)⟩
theorem leavesY {l : List W} (h : AllQ Q l) : AllQ Q (gapLeaves o l) :=
  forall_mem_map.2 fun g m => c.h2 (gapsY c h g m).1 (gapsY c h g m).2
theorem stateY {vs s} (r : Run o P (hGap P two K) vs s) (h : ViewQ Q vs) : AllQ Q ((hGap P two K).doc s).words := by
    induction r with
    | nil => exact winQ.2 (by simp [hGap, Fr.new])
    | snoc _ _ e ih =>
      simp only [ViewQ, acts, flatMap_append, forall_mem_append, flatMap_cons, flatMap_nil, append_nil] at h
      obtain ⟨s1, e1, e⟩ := bind_ok.1 e
      obtain ⟨⟨a0, a1, a2⟩, a3, a4⟩ := winQ.1 (fileQ e1 h.2 (ih h.1))
      have p0 := c.push DomainTagNumber.hn a3 (c.root DomainTagNumber.hn P.dF (leavesY c a0))
      have p1 := c.push DomainTagNumber.hn a3 (c.root DomainTagNumber.hn P.dF (leavesY c a1))
      cases e
      refine winQ.2 ?_
      split <;> refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> (repeat' split) <;> first | assumption | simp
theorem ancY {a : Arch W ((hGap P two K).S W)} (h : ArchOk o P (hGap P two K) a) (lv : ∀ l ∈ a.leaves, AllQ Q l) (vw : ViewQ Q a.views) (n : Nat) : ∀ an, a.ancs[n]? = some an → AncQ Q an := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro an e
    obtain ⟨_, e1, ⟨sn, r, e2⟩, e3⟩ := h.spec.anc.opn n an e
    have k : ∀ w, w ∈ oldOf o P a.ancs n ∨ w ∈ spOf o P a.ancs n → Q w := fun w m =>
      let ⟨n', l, an', e', q⟩ := mem_sp h.spec.anc m; q ▸ c.word (ih n' l an' e')
    refine ⟨e1 ▸ c.root _ _ ?_, e2 ▸ c.froot _ (winQ.1 (stateY c r (vw.take n))).2.2,
      e3 ▸ c.spW (c.root _ _ fun w m => k w (.inl m)) fun w m => k w (.inr m)⟩
    rw [map_take, h.root]; exact fun x m => forall_mem_map.2 (fun l m => c.root _ _ (lv l m)) x (mem_of_mem_take m)
end
theorem pos_memY {x : Cell W} {au e nk hx find ps} (h : x.pos o P au e nk hx find = some ps) : ∀ y ∈ ps,
    (y.path = noPath o P ∨ (y.leaf (val o) P x.rho e).1 = true ∧ find (y.leaf (val o) P x.rho e).2 = some y.path) ∧
    ∀ {Q}, Closed o P Q → DQ Q (dCell x) → Q au → (∀ t ∈ hx, Q t.1) →
      (∀ (i : Nat) a t, x.acts[i]? = some a → hx[i]? = some t → a.sp = true → Q (nk t.2.1)) → PosQ Q y := fun y m => by
  obtain ⟨⟨bl, i⟩, mb, h⟩ := mapM_mem h y m
  have k : ∀ p : Pos W U Bool, (if (p.leaf (val o) P x.rho e).1 then (find (p.leaf (val o) P x.rho e).2).map ({ p with path := · })
      else some p) = some y → (p.path = noPath o P → y.path = noPath o P ∨ (y.leaf (val o) P x.rho e).1 = true ∧
        find (y.leaf (val o) P x.rho e).2 = some y.path) ∧ ∀ Q, PosQ Q p → PosQ Q y := fun p h => by
    split at h
    · next l => obtain ⟨q, f, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨fun _ => .inr ⟨l, f⟩, fun _ => id⟩
    · cases h; exact ⟨.inl, fun _ => id⟩
  refine ⟨(k _ h).1 (by split <;> rfl), fun {Q} c d a t n => (k _ h).2 Q ?_⟩
  obtain ⟨d1, d2, _⟩ := dq_cell.1 d
  have h := c.h2 (t := DomainTagNumber.ow) a (d2 _ (fst_mem_of_mem_zipIdx mb))
  have nr : DQ Q (dRow (noRow o P)) := dq_row.2 ⟨fun _ m => eq_of_mem_replicate m ▸ c.zero, fun _ m => eq_of_mem_replicate m ▸ c.zero⟩
  simp only [PosQ, AllQ, forall_mem_cons]
  split
  · next a y e1 e2 =>
    obtain ⟨k1, k2, k3⟩ := dq_act.1 (d1 _ (mem_of_getElem? e1)); obtain ⟨j1, j2, j3⟩ := dq_note.1 k1
    refine ⟨⟨h, ?_, k2, ?_, ?_, nofun⟩, by cases e : a.vr; exact nr; exact k3 _ e⟩ <;> dsimp only <;> split
    · exact n i a y e1 e2 ‹_›
    · exact t _ (mem_of_getElem? e2)
    · exact j2
    · exact c.h2 j3 j1
    · exact j3
    · exact c.zero
  · exact ⟨⟨h, c.zero, c.zero, c.zero, c.zero, nofun⟩, nr⟩
theorem wits_memY {p : Plan W} {nk an find hist sig ws} (h : p.wits o P nk an find hist sig = some ws) : ∀ w ∈ ws,
    (w.1.e = .ofNat (P.x an.n) ∧ w.1.rt = an.rt ∧ w.1.hr = an.hr ∧ w.1.sp = an.sp) ∧
    hist (w.1.pos.map (·.key (val o) P w.1.e)) = some w.1.hist ∧
    (∀ y ∈ w.1.pos, y.path = noPath o P ∨
      (y.leaf (val o) P w.1.rho w.1.e).1 = true ∧ find (y.leaf (val o) P w.1.rho w.1.e).2 = some y.path) ∧
    ∀ {Q}, Closed o P Q → P.vt = .empty → P.Ok → IP p → DQ Q (dPlan p) →
      (RowsQ Q sig → DQ Q (dWit (.s w.2))) ∧ ((∀ j, p.Key j → Q (nk j)) → OwnQ Q w.1) := fun w m => by
  obtain ⟨⟨⟨x, hx, lk, pv⟩, i⟩, mz, h⟩ := mapM_mem h w m
  obtain ⟨ps, e1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨rows, e2, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, e2, fun y m => (pos_memY e1 y m).1, fun {Q} c hv hP ip d => ?_⟩
  obtain ⟨d1, d2, d3, d4, d5⟩ := dq_plan.1 d
  obtain ⟨j, ej⟩ := getElem?_of_mem (fst_mem_of_mem_zipIdx mz)
  simp only [getElem?_zip_eq_some] at ej
  obtain ⟨j1, j2, j3, j4⟩ := ej
  have dc := d2.req.2 x (mem_of_getElem? j1)
  have lks := (forall_mem_map (P := fun l => DQ Q (dLink l))).2 fun x m => (c.link hv hP (d2.req.2 x m) d3.1 (ip.2.2.1 x m) (.ofNat p.q.lo) (.ofNat p.q.hi)).2
  have al := (c.link hv hP dc d3.1 (ip.2.2.1 x (mem_of_getElem? j1)) (.ofNat p.q.lo) (.ofNat p.q.hi)).1
  obtain ⟨_, c2, c3, c4⟩ := dq_cell.1 dc
  have dr := (dq_draft.1 d1).2.1
  refine ⟨fun s => ?_, fun k => ⟨?_, fun y m => (pos_memY e1 y m).2 c dc d3.1 (d4 _ (mem_of_getElem? j2)) fun i a t a1 a2 a3 =>
    k _ ⟨(x, hx), mem_of_getElem? (getElem?_zip_eq_some.2 ⟨j1, j2⟩), i, a, t, a1, a2, a3, rfl⟩,
    (mem_cons.1 (mem_of_getElem? j4)).elim (· ▸ d5) (lks _)⟩⟩
  · simp only [dWit, dq_tup, forall_mem_cons, dq_ws, dq_dn, dq_dl, dq_row]
    exact ⟨⟨d3.1, al, (c.rest (lks _ (mem_of_getElem? j3))).1, nofun⟩, c2, trivial, trivial, s, nofun⟩
  · simp only [AllQ, forall_mem_cons]
    refine ⟨al, c3.2, by split; exact dr _ (by simp); exact c.zero, by split; exact dr _ (by simp); exact c.zero, ?_, nofun⟩
    cases e : x.fee with
    | none => exact c.h2 c.zero c.zero
    | some f => exact c.h2 (c4 f e).2 (c4 f e).1
theorem bodyY {two K} (c : Closed o P Q) (hv : P.vt = .empty) (hP : P.Ok) {p : Plan W} {nk an find hist sig ws} (h : p.wits o P nk an find hist sig = some ws) (ip : IP p) (d : DQ Q (dPlan p)) (k : ∀ j, p.Key j → Q (nk j)) (x fee) : DQ Q (dBody (p.body o P (hGap P two K) x fee ws)) := by
  have r := (dq_plan.1 d).2.1
  refine dq_body.2 ⟨r.req.1, ?_, fun g m => ?_⟩
  · simp only [Plan.body]; cases e : p.q.chg o P with
    | none => exact c.zero
    | some n => exact c.cm (c.chg r e fee)
  · obtain ⟨w, mw, m⟩ := mem_flatMap.1 (mem_of_mem_take m)
    obtain ⟨y, my, rfl⟩ := mem_map.1 m
    have := ((wits_memY h w mw).2.2.2 c hv hP ip d).2 k
    exact (c.pair hv (this.2.1 y my) (this.1 _ (by simp)) _).2
end LedgerRules.ChainCircuits.TypedClosure
