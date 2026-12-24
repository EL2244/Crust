import ServiceJoin.TaggedHashChains
/-! Join, relations. Leaves un, sg, and P([sg], [f]) = 'implies'; Fr = what a step may conclude from its children's trees; Der; truth from plain collisions (NC D). -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.Jn
open Safe PrunedWindows CachedHistory
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (cv : Bool) (d dp : Nat) (D : List (Call W))
abbrev un (l t : U) (k : W) : Un W := ⟨l, t, k, false⟩
abbrev sg (l t : U) (k : W) : Un W := ⟨l, t, k, true⟩
def pr (p q : W) : Call W := (1046, [p, q])
def pp (f g : Un W) : Call W := pr (hc o (f.c o)) (hc o (g.c o))
inductive Ft (W : Type) | lf (u : Un W) | im (x t : U) (L : W) (u : Un W)
def Ft.c : Ft W → Call W | lf u => u.c o | im x t L u => pp o (sg x t L) u
def Ft.cs (f : Ft W) : List (Call W) := f.c o :: match f with | lf _ => [] | im x t L u => [(sg x t L).c o, u.c o]
def Ft.h (f : Ft W) : W := hc o (f.c o)
/-- ap, mg (up); lu, new, stp, fo (dv: they read a key and no file) -/
inductive Rule : List (Ft W) → Ft W → Prop
  | ap {l m l' t k} : l' ≤ m → Rule [.lf (un l m k), .lf (un l' t k)] (.lf (un l t k))
  | mg {l m l' t a b} : l' ≤ m → (Ft.im l m a (sg l' t b)).cs o ⊆ D → Rule [.lf (sg l m a), .lf (sg l' t b)] (.lf (sg l t (hc o (pp o (sg l m a) (sg l' t b)))))
  | lu {x l t k L} : x ≤ t → Rule [.lf (un l t k)] (.im x t L (un l t k))
  | new {x t k L} : x ≤ t → Rule [] (.im x t L (un t t k))
  | stp {x l t k L} : dj L (finOf (val o) P cv k t) ∈ D → Rule [.im x t L (un l t k)] (.im x (t + 1) (hc o (dj L (finOf (val o) P cv k t))) (un l (t + 1) k))
  | fo {x l t k L x' l' t' L'} : x ≤ t → (Ft.im x t L (sg x' t' L')).cs o ⊆ D → Rule [.im x t L (un l t k), .im x' t' L' (un l' t' k)] (.im x t' (hc o (pp o (sg x t L) (sg x' t' L'))) (un (if t < l' then l' else l) t' k))
/-- S: roots read; G: facts from the step's own child; Fr: known facts (left) and nodes by height (right) -/
inductive Fr (S : W → Prop) (G : Ft W → Prop) : Ft W ⊕ Nat × W → Prop
  | src {t} : S t → Fr S G (.inr (3 + dp, t))
  | lft {k a b} : ca a b ∈ D → Fr S G (.inr (k+1, hc o (ca a b))) → Fr S G (.inr (k, a))
  | rgt {k a b} : ca a b ∈ D → Fr S G (.inr (k+1, hc o (ca a b))) → Fr S G (.inr (k, b))
  | nod {k a b} : ca a b ∈ D → Fr S G (.inr (k, a)) → Fr S G (.inr (k, b)) → Fr S G (.inr (k+1, hc o (ca a b)))
  | em {k} : k ≤ 3 + dp → Fr S G (.inr (k, emp o k))
  | get {f : Ft W} : f.cs o ⊆ D → Fr S G (.inr (0, f.h o)) → Fr S G (.inl f)
  | put {f : Ft W} : f.cs o ⊆ D → Fr S G (.inl f) → Fr S G (.inr (0, f.h o))
  | mp {p q} : pr p q ∈ D → Fr S G (.inr (0, hc o (pr p q))) → Fr S G (.inr (0, p)) → Fr S G (.inr (0, q))
  | own {f} : G f → Fr S G (.inl f)
  | by {l f} : Rule o P cv D l f → (∀ g ∈ l, Fr S G (.inl g)) → Fr S G (.inl f)
/-- what a child on hr attests at index e -/
def Own (hr : W) (e : U) : Ft W → Prop
  | .lf ⟨l, t, k, false⟩ => t = e ∧ ∃ ports, Kid o P cv d D hr ports false ∧ ∃ r ∈ ports, r.b (val o) 0 = true ∧ l = r.n (val o) 0 ∧ k = r.w (val o) 0
  | .lf ⟨l, t, x, true⟩ => t = e ∧ ∃ i, Srv o d D l i hr x
  | .im l lo i u => ∃ x, u = sg l e x ∧ Srv o d D lo i hr x
inductive Der : W → Prop
  | hs {e rt hr sp a0 t} : ChainCircuits.ancC o e rt hr sp ∈ D → Lifts o P D a0 (ancOf (val o) P e rt hr sp) → Fr o P cv dp D (fun _ => False) (Own o P cv d D hr e) (.inr (3 + dp, t)) →
      cr a0 (ancOf (val o) P e rt hr sp) t ∈ D → Der (hc o (cr a0 (ancOf (val o) P e rt hr sp) t))
  | st {t} : Fr o P cv dp D (fun _ => False) (fun _ => False) (.inr (3 + dp, t)) → cr (zero o) (zero o) t ∈ D → Der (hc o (cr (zero o) (zero o) t))
  | up {n0 n1 tn o0 o1 t a0 t'} : Der (hc o (cr n0 n1 tn)) → Der (hc o (cr o0 o1 t)) → cr n0 n1 tn ∈ D → cr o0 o1 t ∈ D → o1 = n1 ∨ o1 = n0 ∨ o1 = zero o → a0 = n1 ∨ a0 = o0 →
      Fr o P cv dp D (fun x => x = tn ∨ x = t) (fun _ => False) (.inr (3 + dp, t')) → cr a0 n1 t' ∈ D → Der (hc o (cr a0 n1 t'))
def Val (anc : W) (e : U) (ports : Rows W) : Prop := ∃ o0 o1 t, Der o P cv d dp D (hc o (cr o0 o1 t)) ∧ cr o0 o1 t ∈ D ∧ Lifts o P D o1 anc ∧
  ∀ r ∈ ports, r.b (val o) 0 = true → ∃ lo, lo ≤ r.n (val o) 0 ∧ Under o dp D ⟨lo, e, r.w (val o) 0, false⟩ t
variable (files : Nat → List W)
/-- L digests words that miss files l..t-1 -/
inductive Chn : Nat → Nat → W → Prop
  | emp {l t L} : t ≤ l → Chn l t L
  | dn {l w a g} : Chn l w a → Gp o files g w → dj a g ∈ D → Chn l (w+1) (hc o (dj a g))
  | mg {l m l' t : U} {a b} : l' ≤ m → (Ft.im l m a (sg l' t b)).cs o ⊆ D → Chn l.toNat m.toNat a → Chn l'.toNat t.toNat b → Chn l.toNat t.toNat (hc o (pp o (sg l m a) (sg l' t b)))
def TrU (u : Un W) : Prop := if u.sv then Chn o D files u.lo.toNat u.te.toNat u.ka else Span o P cv files u.ka u.lo.toNat u.te.toNat
def Tru : Ft W → Prop
  | .lf u => TrU o P cv D files u | .im x t L u => (Chn o D files x.toNat t.toNat L → TrU o P cv D files u) ∧ (u.sv = false → Span o P cv files u.ka u.lo.toNat x.toNat)
inductive Tr : Nat → W → Prop
  | z : Tr 0 (zero o)
  | f {f : Ft W} : f.cs o ⊆ D → Tru o P cv D files f → Tr 0 (f.h o)
  | n {k a b} : ca a b ∈ D → Tr k a → Tr k b → Tr (k+1) (hc o (ca a b))
variable {o P cv d dp D files} {S : W → Prop} {G : Ft W → Prop}
local notation "FR" => Fr o P cv dp D S G
theorem Fr.st {k x s} (m : st x s ∈ D) (h : FR (.inr (k+1, hc o (st x s)))) : FR (.inr (k, x)) ∧ ∀ y, st y s ∈ D → FR (.inr (k, y)) → FR (.inr (k+1, hc o (st y s))) := by
  unfold CachedHistory.st at *; cases e : s.1 <;> simp only [e, ite_true, Bool.false_eq_true, ite_false] at *
  · exact ⟨h.lft m, fun y a b => .nod a b (h.rgt m)⟩
  · exact ⟨h.rgt m, fun y a b => .nod a (h.lft m) b⟩
theorem Fr.up : ∀ (p : Path W Bool) {k x t}, Up o D x p t → FR (.inr (k + p.length, t)) → FR (.inr (k, x)) ∧ ∀ y t', Up o D y p t' → FR (.inr (k, y)) → FR (.inr (k + p.length, t'))
  | [], _, _, _, e, h => ⟨e ▸ h, fun _ _ e h => e ▸ h⟩
  | s :: p, k, x, t, e, h => by
    have q : k + (s :: p).length = k + 1 + p.length := by simp; omega
    rw [q] at h ⊢
    have a := Fr.up p e.2 h; have b := Fr.st e.1 a.1
    exact ⟨b.1, fun y t' e' h' => a.2 _ _ e'.2 (b.2 y e'.1 h')⟩
theorem Fr.full {f} : ∀ k i, Full o D f k i → (FR (.inr (k, full o f k i)) ↔ ∀ j, i * 2^k ≤ j → j < (i+1) * 2^k → FR (.inr (0, f j)))
  | 0, i, _ => ⟨fun h j a b => (show i = j by omega) ▸ h, fun h => h i (by omega) (by omega)⟩
  | k+1, i, e => by
    have a := Fr.full k _ e.2.1; have b := Fr.full k _ e.2.2
    have p : i * 2^(k+1) = 2*i * 2^k := by rw [Nat.pow_succ]; ac_rfl
    have q : (i+1) * 2^(k+1) = (2*i+1+1) * 2^k := by rw [Nat.pow_succ, show 2*i+1+1 = (i+1)*2 by omega]; ac_rfl
    have l1 : 2*i * 2^k ≤ (2*i+1) * 2^k := Nat.mul_le_mul_right _ (by omega)
    have l2 : (2*i+1) * 2^k ≤ (2*i+1+1) * 2^k := Nat.mul_le_mul_right _ (by omega)
    rw [p, q]
    exact ⟨fun h j x y => (Nat.lt_or_ge j ((2*i+1) * 2^k)).elim (a.1 (h.lft e.1) j x) fun z => b.1 (h.rgt e.1) j z y,
      fun h => .nod e.1 (a.2 fun j x y => h j x (by omega)) (b.2 fun j x y => h j (by omega) y)⟩
theorem Fr.nil : FR (.inr (0, zero o)) := .em (k := 0) (Nat.zero_le _)
theorem Fr.page {f} (p : Page o dp D f) (t : ∀ j < 8, FR (.inr (0, f j))) : ∀ l ≤ dp, FR (.inr (3 + l, pad o (CachedHistory.full o f 3 0) l))
  | 0, _ => (Fr.full 3 0 p.1).2 fun j _ y => t j y
  | l+1, a => .nod (p.2 l a) (Fr.page p t l (by omega)) (.em (k := 3 + l) (by omega))
theorem Fr.under {f t} (u : Under o dp D f t) (h : S t) : FR (.inr (0, hc o (f.c o))) := let ⟨_, p, l, e⟩ := u; (Fr.up p e (by rw [Nat.zero_add, l]; exact .src h)).1
theorem Fr.by1 {a f} (r : Rule o P cv D [a] f) (x : FR (.inl a)) : FR (.inl f) := .by r (List.forall_mem_singleton.2 x)
theorem Fr.by2 {a b f} (r : Rule o P cv D [a, b] f) (x : FR (.inl a)) (y : FR (.inl b)) : FR (.inl f) := .by r (List.forall_mem_cons.2 ⟨x, List.forall_mem_singleton.2 y⟩)
/-- a page of 8 of a known tree is replaced -/
theorem Fr.swap {u v p t t'} (fu : Full o D u 3 0) (fv : Full o D v 3 0) (l : p.length = dp) (a : Up o D (CachedHistory.full o u 3 0) p t) (b : Up o D (CachedHistory.full o v 3 0) p t') (h : FR (.inr (3 + dp, t)))
    (s : (∀ i < 8, FR (.inr (0, u i))) → ∀ i < 8, FR (.inr (0, v i))) : FR (.inr (3 + dp, t')) := by
  subst l; have z := Fr.up p a h; exact z.2 _ _ b ((Fr.full 3 0 fv).2 fun j _ y => s (fun i q => (Fr.full 3 0 fu).1 z.1 i (Nat.zero_le _) q) j y)
/-- the cache's hs is a step -/
theorem Der.hs0 {e rt hr sp a0} {ports : Rows W} {f} (k : Kid o P cv d D hr ports false) (c : ChainCircuits.ancC o e rt hr sp ∈ D) (l : Lifts o P D a0 (ancOf (val o) P e rt hr sp))
    (s : ∀ j < 8, ∃ r ∈ ports, (port o e false r).c o ∈ D ∧ f j = if r.b (val o) 0 then hc o ((port o e false r).c o) else zero o) (p : Page o dp D f)
    (m : cr a0 (ancOf (val o) P e rt hr sp) (pad o (full o f 3 0) dp) ∈ D) : Der o P cv d dp D (hc o (cr a0 (ancOf (val o) P e rt hr sp) (pad o (full o f 3 0) dp))) :=
  .hs c l (.page p (fun j z => by
    obtain ⟨r, u, v, w⟩ := s j z; rw [w]; split
    · exact .put (f := .lf (un _ e _)) (List.cons_subset.2 ⟨v, nofun⟩) (.own ⟨rfl, _, k, r, u, ‹_›, rfl, rfl⟩)
    · exact .nil) _ (Nat.le_refl _)) m
variable (hP : P.Ok) (ho : Gap.Ord o.lt) (hn : Safe.NumInj o) (en : Ends o) (nc : NC o.H (zero o) D)
local notation "TR" => Tr o P cv D files
include nc
theorem Tr.opn {k a b} (m : ca a b ∈ D) (h : TR (k+1) (hc o (ca a b))) : TR k a ∧ TR k b := by
  generalize e : hc o (ca a b) = y at h
  cases h with | n m' p q => have := (nc.args m m' e).2; simp only [List.cons.injEq] at this; exact ⟨this.1 ▸ p, this.2.1 ▸ q⟩
include hn
theorem un_inj {f g : Un W} (a : f.c o ∈ D) (b : g.c o ∈ D) (e : hc o (f.c o) = hc o (g.c o)) : f = g := by
  have ⟨p, q⟩ := nc.args a b e; simp only [List.cons.injEq] at q; have r := hn.n2 q.1
  obtain ⟨_, _, _, _ | _⟩ := f <;> obtain ⟨_, _, _, _ | _⟩ := g <;> simp_all
omit nc hn in
theorem un_pr {f : Un W} : (f.c o).1 ≠ 1046 := by unfold Un.c; split <;> simp
theorem Ft.inj {f g : Ft W} (a : f.cs o ⊆ D) (b : g.cs o ⊆ D) (e : f.h o = g.h o) : f = g := by
  have ⟨p, q⟩ := nc.args (a (.head _)) (b (.head _)) e
  cases f <;> cases g <;> simp only [Ft.cs, List.cons_subset] at a b
  · rw [un_inj hn nc a.1 b.1 e]
  · exact (un_pr p).elim
  · exact (un_pr p.symm).elim
  · have z := List.cons.inj q; cases un_inj hn nc a.2.1 b.2.1 z.1; rw [un_inj hn nc a.2.2.1 b.2.2.1 (List.cons.inj z.2).1]
theorem Tr.leaf {f : Ft W} (m : f.cs o ⊆ D) (i : TR 0 (f.h o)) : Tru o P cv D files f := by
  generalize e : f.h o = y at i
  cases i with | z => exact (nc.ne (m (.head _)) e).elim | f m' t => exact Ft.inj hn nc m m' e ▸ t
/-- Extend and bind: modus ponens on leaves -/
theorem Tr.mp {p q} (m : pr p q ∈ D) (i : TR 0 (hc o (pr p q))) (j : TR 0 p) : TR 0 q := by
  generalize e : hc o _ = y at i
  cases i with
  | z => exact (nc.ne m e).elim
  | @f g c t =>
    have ⟨a, b⟩ := nc.args m (c (.head _)) e
    cases g; exact (un_pr a.symm).elim
    cases b; simp only [Ft.cs, List.cons_subset] at c
    exact .f (f := .lf _) (List.cons_subset.2 c.2.2) (t.1 (Tr.leaf hn nc (f := .lf (sg ..)) (List.cons_subset.2 ⟨c.2.1, nofun⟩) j))
theorem Rule.tru {l f} (r : Rule o P cv D l f) (h : ∀ g ∈ l, Tru o P cv D files g) : Tru o P cv D files f := by
  have le := @UInt64.le_iff_toNat_le
  cases r <;> simp only [List.forall_mem_cons, Tru, TrU, ite_true, Bool.false_eq_true, ite_false, forall_const, le] at *
  · next m _ _ _ a => exact fun w x y => (Nat.lt_or_ge w m.toNat).elim (h.1 w x) fun z => h.2.1 w (by omega) y
  · next c a => exact .mg (UInt64.le_iff_toNat_le.2 a) c h.1 h.2.1
  · exact ⟨fun _ => h.1, fun w a b => h.1 w a (by omega)⟩
  · exact ⟨fun _ _ _ _ => by omega, fun _ _ _ => by omega⟩
  · next x _ t _ _ m =>
    refine ⟨fun c w a b => ?_, h.1.2⟩
    have q : (t + 1).toNat = t.toNat + 1 := by have := t.toNat_lt; rw [UInt64.toNat_add] at b ⊢; simp at b ⊢; omega
    generalize x.toNat = x at *; generalize (t + 1).toNat = s at *; generalize e : hc o _ = y at c
    cases c with
    | emp => exact h.1.2 w a (by omega)
    | dn c g m' =>
      cases (nc.args m m' e).2; cases q
      exact if z : w = t.toNat then by rw [z, UInt64.ofNat_toNat]; exact g else h.1.1 c w a (by omega)
    | mg _ m' => cases (nc.args m (m' (.head _)) e).1
  · next x l t k _ _ l' s _ m a =>
    have lo : ∀ w, (if t < l' then l' else l).toNat ≤ w → (w < t.toNat → l.toNat ≤ w) ∧ (t.toNat ≤ w → l'.toNat ≤ w) := fun w => by split <;> rename_i z <;> rw [UInt64.lt_iff_toNat_lt] at z <;> omega
    refine ⟨fun c w p q => ?_, fun w p q => h.1.2 w ((lo w p).1 (by omega)) q⟩
    generalize ex : x.toNat = x1 at c; generalize es : s.toNat = s1 at c; generalize e : hc o _ = y at c
    cases c with
    | emp => exact h.1.2 w ((lo w p).1 (by omega)) (by omega)
    | dn _ _ m' => cases (nc.args (m (.head _)) m' e).1
    | mg _ m' u v => cases Ft.inj hn nc m m' e; exact (Nat.lt_or_ge w t.toNat).elim (fun z => h.1.1 u w ((lo w p).1 z) z) fun z => h.2.1.1 v w ((lo w p).2 z) q
theorem Fr.tr (eD : ∀ k < 3 + dp, ca (emp o k) (emp o k) ∈ D) (s : ∀ t, S t → TR (3 + dp) t) (g : ∀ f, G f → Tru o P cv D files f) {x} (h : FR x) : x.elim (Tru o P cv D files) fun y => TR y.1 y.2 := by
  induction h with
  | src a => exact s _ a
  | lft m _ i => exact (Tr.opn nc m i).1
  | rgt m _ i => exact (Tr.opn nc m i).2
  | nod m _ _ i j => exact .n m i j
  | @em k l => induction k with | zero => exact .z | succ k i => exact .n (eD k l) (i (by omega)) (i (by omega))
  | get m _ i => exact Tr.leaf hn nc m i
  | mp m _ _ i j => exact Tr.mp hn nc m i j
  | put m _ i => exact .f m i
  | own a => exact g _ a
  | «by» r _ i => exact r.tru hn nc i
omit nc hn in
theorem Ch.chn {l lo i n x} (h : Ch o D (Gp o files) lo i n x) (c : Chn o D files l lo i) : Chn o D files l n x := by
  induction h with | bot => exact c | up _ g m i => exact .dn i g m
include hP ho en
theorem Own.tru {x f} (x64 : x < 2^64) (c2 : filesCQuad o false files x ⊆ D) (h : Own o P cv d D (chQuad o false files x) (.ofNat x) f) : Tru o P cv D files f := by
  have s : ∀ {l lo i y}, Srv o d D lo i (chQuad o false files x) y → Chn o D files l lo.toNat i → Chn o D files l (UInt64.ofNat x).toNat y := fun s => by
    obtain ⟨n, rfl, sp⟩ := s.ch ho hn en nc c2 x (Nat.le_refl _) rfl; have ln := sp.le
    simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt x64, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ln x64)]; exact sp.chn
  obtain ⟨_, _, _, _ | _⟩ | _ := f
  · obtain ⟨rfl, _, k, r, m, t, rfl, rfl⟩ := h; exact k.tr hP ho hn en nc x64 c2 m t
  · obtain ⟨rfl, _, k⟩ := h; exact s k (.emp (Nat.le_refl _))
  · obtain ⟨_, rfl, k⟩ := h; exact ⟨s k, nofun⟩
end LedgerRules.ChainCircuits.Jn
