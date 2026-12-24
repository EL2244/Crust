import Model.PA.Inv
namespace E2E.PA
open Lean.Grind MM Fields Classical Skel
attribute [local irreducible] wShift pickPts whC gPt selOf

variable {h h' : VH} {q : VQ} {a : VA} {E : Env}

theorem Ext.refl (h : VH) : Ext h h := ⟨fun _ x => x, List.prefix_refl _, fun _ _ x => x⟩
theorem Ext.trans {h'' : VH} (a : Ext h h') (b : Ext h' h'') : Ext h h'' :=
  ⟨fun x y => b.mem x (a.mem x y), a.pars.trans b.pars, fun x y z => b.tbl x y (a.tbl x y z)⟩
theorem pars_new (R : Par) : VH.pars ((.new R, a) :: h) = h.pars ++ [R] := by
  simp [VH.pars, List.filterMap_append]
theorem pars_other (hq : ∀ R, q ≠ .new R) : VH.pars ((q, a) :: h) = h.pars := by
  cases q <;> first | exact absurd rfl (hq _) | simp [VH.pars, List.filterMap_append]
theorem pars_prefix : h.pars <+: VH.pars ((q, a) :: h) := by
  by_cases e : ∃ R, q = .new R
  · obtain ⟨R, rfl⟩ := e; rw [pars_new]; exact List.prefix_append _ _
  · rw [pars_other fun R x => e ⟨R, x⟩]; exact List.prefix_refl _
theorem tbl_hash (x : Bytes) (y : Y) : VH.tbl ((.hash x, .y y) :: h) = (x, y) :: h.tbl := rfl
theorem tbl_other (e : ¬ ∃ x y, q = .hash x ∧ a = .y y) : VH.tbl ((q, a) :: h) = h.tbl := by
  cases q <;> cases a <;> first | rfl | exact absurd ⟨_, _, rfl, rfl⟩ e
theorem ext_cons (hs : SaneStep h q a) : Ext h ((q, a) :: h) := by
  refine ⟨fun _ x => List.mem_cons_of_mem _ x, pars_prefix, fun x y hx => ?_⟩
  by_cases e : ∃ x y, q = .hash x ∧ a = .y y
  · obtain ⟨x', y', rfl, rfl⟩ := e
    obtain ⟨z, hz, hc⟩ := hs
    cases hz
    rw [tbl_hash, look]
    split
    · next e => subst e; rw [hc y hx]
    · exact hx
  · rw [tbl_other e]; exact hx
theorem prefix_get {α : Type} {l l' : List α} (p : l <+: l') {n : Nat} {x : α} (e : l[n]? = some x) : l'[n]? = some x := by
  obtain ⟨r, rfl⟩ := p
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
theorem Ext.par (e : Ext h h') {n : Nat} {R : Par} (x : h.pars[n]? = some R) : h'.pars[n]? = some R := prefix_get e.pars x
theorem Ext.passed (e : Ext h h') {n i cs} (x : h.Passed n i cs) : h'.Passed n i cs :=
  let ⟨a, b, c, y⟩ := x; ⟨a, b, c, e.mem _ y⟩
theorem Ext.joined (e : Ext h h') {n i s} (x : h.Joined n i s) : h'.Joined n i s := let ⟨a, b, c, y⟩ := x; ⟨a, b, c, e.mem _ y⟩
theorem Ext.stored (e : Ext h h') {n i p k d} (x : h.Stored n i p k d) : h'.Stored n i p k d := let ⟨a, y⟩ := x; ⟨a, e.mem _ y⟩
theorem Ext.formed (e : Ext h h') {n i w v} (x : h.Formed n i w v) : h'.Formed n i w v := e.mem _ x
theorem Ext.all (e : Ext h h') {R n w v} (x : h.All R n w v) : h'.All R n w v := fun j hj => e.formed (x j hj)
theorem Ext.parent (e : Ext h h') {n m k d} (x : h.Parent n m k d) : h'.Parent n m k d :=
  let ⟨i, p, j, a, b⟩ := x; ⟨i, p, j, e.joined a, e.stored b⟩
theorem Ext.root (e : Ext h h') {n m} (x : h.Root n m) : h'.Root n m := by
  induction x with
  | self a b => exact .self (e.par a) b
  | step a _ ih => exact .step (e.parent a) ih
theorem Ext.mu (e : Ext h h') {k M μ} (x : Mu h k M μ) : Mu h' k M μ := let ⟨tr, a, b⟩ := x; ⟨tr, e.tbl _ _ a, e.tbl _ _ b⟩
theorem Ext.code (e : Ext h h') {R n cs c} (x : CodeOk h R n cs c) : CodeOk h' R n cs c :=
  ⟨fun a => ⟨(x.1 a).1, fun b => let ⟨i, I, j, y, f, m⟩ := (x.1 a).2 b; ⟨i, I, j, y, e.formed f, m⟩⟩, x.2⟩
theorem filterMap_congr' {α β : Type} {l : List α} {f g : α → Option β} (e : ∀ x ∈ l, f x = g x) :
    l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.filterMap_cons, List.filterMap_cons, e x List.mem_cons_self, ih fun y hy => e y (List.mem_cons_of_mem _ hy)]

def IsPass (q : VQ) (a : VA) (n : Nat) : Prop := ∃ i x o cs f, q = .reply n i x ∧ a = .out (.pass o cs f)
def Bounded (h : VH) : Prop := ∀ n i x a, (VQ.reply n i x, a) ∈ h → n < h.pars.length

noncomputable def sel (ps : List Par) (k : Kind) (x : VQ × VA) : Option Nat :=
  match x with
  | (.reply n _ _, .out (.pass ..)) => if (ps[n]?).map (·.kind) = some k then some n else none
  | _ => none
theorem firsts_eq (h : VH) (k : Kind) : h.firsts k = (h.reverse.filterMap (sel h.pars k)).eraseDups := rfl
theorem sel_none {ps k} (hp : ∀ n, ¬ IsPass q a n) : sel ps k (q, a) = none := by
  unfold sel
  split
  · next e => cases e; exact absurd ⟨_, _, _, _, _, rfl, rfl⟩ (hp _)
  · rfl
theorem sel_some {ps k x n} (e : sel ps k x = some n) : IsPass x.1 x.2 n ∧ (ps[n]?).map (·.kind) = some k := by
  unfold sel at e
  split at e
  · split at e
    · next c => cases e; exact ⟨⟨_, _, _, _, _, rfl, rfl⟩, c⟩
    · cases e
  · cases e
theorem sel_pass {ps k n} (hp : IsPass q a n) : sel ps k (q, a) = if (ps[n]?).map (·.kind) = some k then some n else none := by
  obtain ⟨i, x, o, cs, f, rfl, rfl⟩ := hp; rfl
theorem sel_prefix {ps ps' : List Par} (p : ps <+: ps') {k x} (hb : ∀ n, IsPass x.1 x.2 n → n < ps.length) :
    sel ps' k x = sel ps k x := by
  obtain ⟨q, a⟩ := x
  by_cases e : ∃ n, IsPass q a n
  · obtain ⟨n, e⟩ := e
    obtain ⟨r, rfl⟩ := p
    rw [sel_pass e, sel_pass e, List.getElem?_append_left (hb n e)]
  · rw [sel_none fun n x => e ⟨n, x⟩, sel_none fun n x => e ⟨n, x⟩]
theorem mem_firsts_iff {k n} : n ∈ h.firsts k ↔ ∃ x ∈ h, sel h.pars k x = some n := by
  rw [firsts_eq, List.mem_eraseDups, List.mem_filterMap]
  simp only [List.mem_reverse]
theorem Bounded.firsts (hb : Bounded h) {k n} (x : n ∈ h.firsts k) : n < h.pars.length := by
  obtain ⟨⟨q, a⟩, hx, e⟩ := mem_firsts_iff.1 x
  obtain ⟨i, y, o, cs, f, rfl, rfl⟩ := (sel_some e).1
  exact hb _ _ _ _ hx
theorem firsts_other (hb : Bounded h) (hp : ∀ n, ¬ IsPass q a n) (k : Kind) : VH.firsts ((q, a) :: h) k = h.firsts k := by
  rw [firsts_eq, firsts_eq, List.reverse_cons, List.filterMap_append, List.filterMap_cons, sel_none hp]
  simp only [List.filterMap_nil, List.append_nil]
  congr 1
  refine filterMap_congr' fun x hx => sel_prefix pars_prefix fun n e => ?_
  obtain ⟨q', a'⟩ := x
  obtain ⟨i, y, o, cs, f, rfl, rfl⟩ := e
  exact hb _ _ _ _ (List.mem_reverse.1 hx)
theorem blocks_other (hb : Bounded h) (hp : ∀ n, ¬ IsPass q a n) : VH.blocks ((q, a) :: h) = h.blocks := by
  unfold VH.blocks
  rw [firsts_other hb hp]
  congr 1
  refine List.map_congr_left fun n hn => ?_
  obtain ⟨r, e⟩ := pars_prefix (h := h) (q := q) (a := a)
  rw [← e, List.getElem?_append_left (hb.firsts hn)]
theorem IsPass.pars {n} (hp : IsPass q a n) : VH.pars ((q, a) :: h) = h.pars := by
  obtain ⟨i, x, o, cs, f, rfl, rfl⟩ := hp; exact pars_other fun _ e => by cases e
theorem eraseDups_snoc (l : List Nat) (n : Nat) :
    (l ++ [n]).eraseDups = if n ∉ l.eraseDups then l.eraseDups ++ [n] else l.eraseDups := by
  rw [List.eraseDups_append]
  by_cases e : n ∈ l <;> simp [List.removeAll, e, List.eraseDups_cons, List.mem_eraseDups]
theorem firsts_pass {n : Nat} {R : Par} (hp : IsPass q a n) (hR : h.pars[n]? = some R) (k : Kind) :
    VH.firsts ((q, a) :: h) k = if R.kind = k ∧ n ∉ h.firsts k then h.firsts k ++ [n] else h.firsts k := by
  rw [firsts_eq, firsts_eq, hp.pars, List.reverse_cons, List.filterMap_append, List.filterMap_cons, sel_pass hp, hR]
  by_cases e : R.kind = k
  · simp only [Option.map_some, e, if_true, List.filterMap_nil, true_and, eraseDups_snoc]
  · simp [e]
theorem blocks_pass {n : Nat} {R : Par} (hp : IsPass q a n) (hR : h.pars[n]? = some R) :
    VH.blocks ((q, a) :: h) = if R.kind = .batch ∧ n ∉ h.firsts .batch then h.blocks + R.K / 4 else h.blocks := by
  unfold VH.blocks
  rw [firsts_pass hp hR, hp.pars]
  split
  · simp [hR]
  · rfl
theorem mem_firsts {n i cs} {R : Par} (hp : h.Passed n i cs) (hR : h.pars[n]? = some R) : n ∈ h.firsts R.kind := by
  obtain ⟨x, o, f, e⟩ := hp
  exact mem_firsts_iff.2 ⟨_, e, by rw [sel_pass ⟨_, _, _, _, _, rfl, rfl⟩, hR]; simp⟩

def Traced {α : Type} : Prog Bytes Y α → Table Bytes Y → α → Prop
  | .ret y, _, x => x = y
  | .ask b k, τ, x => ∃ y, look τ b = some y ∧ Traced (k y) τ x
  | .coin _ k, τ, x => ∃ b, Traced (k b) τ x
theorem safe_liftV {α : Type} {cap : Caps} (J : VH → Prop) (legal : ∀ h x, J h → Legal E h cap (.hash x))
    (keep : ∀ h x y, J h → SaneStep h (.hash x) (.y y) → J ((.hash x, .y y) :: h)) (T : Prog Bytes Y α) (h : VH) (hJ : J h) :
    Safe E cap (liftV T) h fun x h' => J h' ∧ Ext h h' ∧ Traced T h'.tbl x := by
  induction T generalizing h with
  | ret x => exact ⟨hJ, .refl h, rfl⟩
  | ask b k ih =>
    unfold liftV
    refine And.intro (legal h b hJ) fun a ha => ?_
    obtain ⟨y, rfl, hy⟩ := id ha
    exact (ih y _ (keep h b y hJ ha)).mono fun x h' H =>
      ⟨H.1, (ext_cons ha).trans H.2.1, y, H.2.1.tbl _ _ (by rw [tbl_hash, look, if_pos rfl]), H.2.2⟩
  | coin d k ih => exact fun b _ => (ih b h hJ).mono fun x h' H => ⟨H.1, H.2.1, b, H.2.2⟩
theorem traced_bind {α β : Type} {T : Prog Bytes Y α} {f : α → Prog Bytes Y β} {τ x} (H : Traced (T.bind f) τ x) :
    ∃ y, Traced T τ y ∧ Traced (f y) τ x := by
  induction T with
  | ret y => exact ⟨y, rfl, H⟩
  | ask b k ih => obtain ⟨y, a, H⟩ := H; obtain ⟨z, c, d⟩ := ih y H; exact ⟨z, ⟨y, a, c⟩, d⟩
  | coin d k ih => obtain ⟨y, H⟩ := H; obtain ⟨z, c, d⟩ := ih y H; exact ⟨z, ⟨y, c⟩, d⟩
theorem traced_mu {k M μ} (x : Traced (muProg k M) h.tbl μ) : Mu h k M μ := by
  obtain ⟨tr, a, y, b, rfl⟩ := x
  exact ⟨tr, a, b⟩
theorem traced_askAll {τ} {l : List Bytes} {ys} (x : Traced (askAll l) τ ys) : l.map (look τ) = ys.map some := by
  induction l generalizing ys with
  | nil => cases x; rfl
  | cons b l ih =>
    obtain ⟨y, a, x⟩ := traced_bind x
    obtain ⟨r, c, x⟩ := traced_bind x
    cases x
    obtain ⟨y', a, e⟩ := a
    cases e
    rw [List.map_cons, List.map_cons, a, ih c]
theorem traced_pickSeed {τ A μ ψ l o} (x : Traced (pickSeed E A μ ψ l) τ o) : o.length = l.length ∧
    ∀ (j : Nat) w y, l[j]? = some w → o[j]? = some y → ∃ d ys, look τ (gPt ψ w.2) = some d ∧
      (pickPts A μ (wShift A w.1 d)).map (look τ) = List.map some ys ∧ selOf E (pickPts A μ (wShift A w.1 d)) ys = y := by
  induction l generalizing o with
  | nil => cases x; exact ⟨rfl, fun _ _ _ z => nomatch z⟩
  | cons w l ih =>
    obtain ⟨d, a, x⟩ := traced_bind x
    obtain ⟨y, b, x⟩ := traced_bind x
    obtain ⟨r, c, x⟩ := traced_bind x
    cases x
    obtain ⟨d', a, e⟩ := a
    cases e
    obtain ⟨c1, c2⟩ := ih c
    refine ⟨by simp [c1], fun j w' y' p q => ?_⟩
    cases j with
    | zero => cases p; cases q; exact ⟨_, _, a, traced_askAll b, rfl⟩
    | succ j => exact c2 j w' y' p q
theorem mapM_id {α : Type} {o : List (Option α)} {l : List α} (e : o.mapM id = some l) : o = l.map some := by
  induction o generalizing l with
  | nil => cases e; rfl
  | cons x o ih =>
    rw [List.mapM_cons] at e
    cases x with
    | none => cases e
    | some x =>
      cases c : o.mapM id with
      | none => rw [c] at e; cases e
      | some r => rw [c] at e; cases e; rw [ih c]; rfl
theorem traced_picksOf {A R cs wh μ ψ I L} (x : Traced (picksOf E A R cs wh μ ψ I) h.tbl (some L)) :
    ∃ o, seedTab E h A μ ψ ((nonces I).map (wFull A R cs wh)) o ∧ L = flatP o := by
  obtain ⟨o, a, x⟩ := traced_bind x
  obtain ⟨a1, a2⟩ := traced_pickSeed a
  have x : some L = (o.mapM id).map flatP := x
  cases c : o.mapM id with
  | none => rw [c] at x; cases x
  | some r =>
    rw [c] at x; cases x
    cases mapM_id c
    refine ⟨r, ⟨by simpa using a1, fun j w y p q => ?_⟩, rfl⟩
    exact a2 j (w, j) (some y) (by rw [List.getElem?_zipIdx, p]; simp) (by rw [List.getElem?_map, q]; rfl)

end E2E.PA
