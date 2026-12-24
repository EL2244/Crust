import LedgerRules.QuadSlotDuties
import LedgerRules.LiveNode
/-! Cached history over the child: hs, up, bd, val as relations on opened words.
    A val leaf at an anchor of the chain has a witness of V for hQuad with enough rows. D holds every call made; NC D: no collision, no preimage of 0.
    Tag 1044 stands for the service child's step, the BLAKE3 keyed hash of g | w under key: NC counts collisions over key and message. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.CachedHistory
open Safe PrunedWindows
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (cv : Bool) (d dp : Nat) (D : List (Call W))
structure Un (W : Type) where
  (lo te : U)
  ka : W
  sv : Bool := false
def Un.c (f : Un W) : Call W := (if f.sv then 1028 else 1027, [(val o).n2 f.lo f.te, f.ka])
def hc (c : Call W) : W := o.H c.1 c.2
def ca (a b : W) : Call W := (1026, [a, b])
def cr (a0 a t : W) : Call W := (1025, [a0, a, t])
def full (f : Nat → W) : Nat → Nat → W | 0, i => f i | k+1, i => hc o (ca (full f k (2*i)) (full f k (2*i+1)))
def Full (f : Nat → W) : Nat → Nat → Prop
  | 0, _ => True | k+1, i => ca (full o f k (2*i)) (full o f k (2*i+1)) ∈ D ∧ Full f k (2*i) ∧ Full f k (2*i+1)
def st (x : W) (s : Bool × W) : Call W := if s.1 then ca s.2 x else ca x s.2
/-- an evaluated climb from x to t -/
def Up : W → Path W Bool → W → Prop | x, [], t => x = t | x, s :: p, t => st x s ∈ D ∧ Up (hc o (st x s)) p t
def emp : Nat → W | 0 => zero o | k+1 => hc o (ca (emp k) (emp k))
def pad (t : W) : Nat → W | 0 => t | l+1 => hc o (ca (pad t l) (emp o (3+l)))
def Under (f : Un W) (t : W) : Prop := f.c o ∈ D ∧ ∃ p : Path W Bool, p.length = 3 + dp ∧ Up o D (hc o (f.c o)) p t
def Lifts (a0 a : W) : Prop := ∃ ls, liftC o ls ⊆ D ∧ unlift o P a ls = some a0
def port (e : U) (sv : Bool) (r : Row W U Bool) : Un W := ⟨r.n (val o) 0, e, r.w (val o) 0, sv⟩
def dg (k g : W) (w : U) : Call W := (1044, [k, g, (val o).n w])
/-- a run of the service child: link, key; lo and out of its last row -/
inductive Srv (lo : U) (out : W) : W → W → Prop
  | one {c k g} {r : Row W U Bool} : r.OkLink o d g c → r.Pass o d → rowCQuad o d r ⊆ D → dg o k g (r.n (val o) 1) ∈ D → lo = r.n (val o) 0 → out = hc o (dg o k g (r.n (val o) 1)) → Srv lo out c k
  | more {c k g} {r : Row W U Bool} : r.OkLink o d g c → r.Pass o d → rowCQuad o d r ⊆ D → dg o k g (r.n (val o) 1) ∈ D → Srv lo out (r.w (val o) 0) (hc o (dg o k g (r.n (val o) 1))) → Srv lo out c k
/-- what the child attests on its ports -/
def Kid (hr : W) (ports : Rows W) : Bool → Prop
  | false => ∃ rs, P.ok (innerQuad (val o) P cv d hr ports rs) = true ∧ rowsC o d rs ⊆ D
  | true => ∀ r ∈ ports, r.b (val o) 0 = true → ∃ k, Srv o d D (r.n (val o) 0) (r.w (val o) 0) hr k
def bch (k ka : W) (te : U) : Nat → W | 0 => k | n+1 => let w := te - .ofNat (n+1); hc o (dg o (bch k ka te n) (finOf (val o) P cv ka w) w)
/-- lane of bd: n values rebuilt from ka meet an sg fact -/
def Lane (t v : W) : Prop := v = zero o ∨ ∃ k ka te, ∃ n < 2^32, let y : Un W := ⟨te - .ofNat n, te, ka, false⟩
  (∀ i < n, dg o (bch o P cv k ka te i) (finOf (val o) P cv ka (te - .ofNat (i+1))) (te - .ofNat (i+1)) ∈ D) ∧ Under o dp D ⟨y.lo, te, bch o P cv k ka te n, true⟩ t ∧ y.c o ∈ D ∧ v = hc o (y.c o)
def Page (f : Nat → W) : Prop := Full o D f 3 0 ∧ ∀ l < dp, ca (pad o (full o f 3 0) l) (emp o (3+l)) ∈ D
/-- slot of a page: old leaf u, new leaf v, tree t of the new cache -/
def Slot (t u v : W) : Prop := ∃ (ld im : Bool) (r : Un W) (lo te : U), let y : Un W := ⟨r.lo, if im then te else r.te, r.ka, r.sv⟩
  r.c o ∈ D ∧ y.c o ∈ D ∧ (ld → hc o (r.c o) = u) ∧ (im → Under o dp D ⟨lo, te, r.ka, r.sv⟩ t) ∧ (ld → im → lo ≤ r.te ∧ r.sv = false) ∧ (ld = false → im → lo = r.lo) ∧
  v = if ld || im then hc o (y.c o) else zero o
inductive Der : W → Prop
  | hs {sv e rt hr sp a0} {ports : Rows W} {f} : Kid o P cv d D hr ports sv → ChainCircuits.ancC o e rt hr sp ∈ D → Lifts o P D a0 (ancOf (val o) P e rt hr sp) →
      (∀ j < 8, ∃ r ∈ ports, (port o e sv r).c o ∈ D ∧ f j = if r.b (val o) 0 then hc o ((port o e sv r).c o) else zero o) → Page o dp D f →
      cr a0 (ancOf (val o) P e rt hr sp) (pad o (full o f 3 0) dp) ∈ D → Der (hc o (cr a0 (ancOf (val o) P e rt hr sp) (pad o (full o f 3 0) dp)))
  | bd {o0 o1 t f} : Der (hc o (cr o0 o1 t)) → cr o0 o1 t ∈ D → (∀ j < 8, Lane o P cv dp D t (f j)) → Page o dp D f → cr o0 o1 (pad o (full o f 3 0) dp) ∈ D →
      Der (hc o (cr o0 o1 (pad o (full o f 3 0) dp)))
  | up {n0 n1 tn o0 o1 t t'} {same start : Bool} {u v} {p : Path W Bool} : Der (hc o (cr n0 n1 tn)) → Der (hc o (cr o0 o1 t)) → cr n0 n1 tn ∈ D → cr o0 o1 t ∈ D →
      (if same then n1 else n0) = o1 → (∀ i < 8, Slot o dp D tn (u i) (v i)) → Full o D u 3 0 → Full o D v 3 0 → p.length = dp →
      Up o D (full o u 3 0) p (if start then emp o (3 + dp) else t) → Up o D (full o v 3 0) p t' → cr (if start then n1 else o0) n1 t' ∈ D →
      Der (hc o (cr (if start then n1 else o0) n1 t'))
/-- val: the cache lifts to V's anchor; each port in use has a fact that ends at V's index -/
def Val (anc : W) (e : U) (ports : Rows W) : Prop := ∃ o0 o1 t, Der o P cv d dp D (hc o (cr o0 o1 t)) ∧ cr o0 o1 t ∈ D ∧ Lifts o P D o1 anc ∧
  ∀ r ∈ ports, r.b (val o) 0 = true → ∃ lo, lo ≤ r.n (val o) 0 ∧ Under o dp D ⟨lo, e, r.w (val o) 0, false⟩ t

/-- the slot of V without the child: the text of (CompiledCircuits.cutQuad P false cv d m R).out -/
def outQuad (m : Nat) : Hist := { hQuad P false cv d m 0 with chk := fun A _ x ps rs => outerQuad A false cv x (rs.take m) (ps.zip (rs.drop m)) }
variable (files : Nat → List W)
def Gp (g : W) (w : Nat) : Prop := g ∉ files w ∧ o.lt (zero o) g = true ∧ o.lt g (oneQuad (val o)) = true
def Span (ka : W) (a b : Nat) : Prop := ∀ w, a ≤ w → w < b → Gp o files (finOf (val o) P cv ka (.ofNat w)) w
inductive Chn (te : Nat) : Nat → W → Prop
  | top {k} : Chn te te k
  | dn {w k g} : Chn te (w+1) k → w < te → Gp o files g w → dg o k g (.ofNat w) ∈ D → Chn te w (hc o (dg o k g (.ofNat w)))
def Tru (f : Un W) : Prop := if f.sv then Chn o D files f.te.toNat f.lo.toNat f.ka else Span o P cv files f.ka f.lo.toNat f.te.toNat
inductive Tr : Nat → W → Prop
  | z : Tr 0 (zero o)
  | f {f : Un W} : f.c o ∈ D → Tru o P cv D files f → Tr 0 (hc o (f.c o))
  | n {k a b} : ca a b ∈ D → Tr k a → Tr k b → Tr (k+1) (hc o (ca a b))
variable {o P cv d dp D files} (hP : P.Ok) (ho : Gap.Ord o.lt) (hn : Safe.NumInj o) (en : Ends o) (nc : NC o.H (zero o) D)
local notation "TR" => Tr o P cv D files
section
include nc
theorem Tr.opn {k a b} (m : ca a b ∈ D) (h : TR (k+1) (hc o (ca a b))) : TR k a ∧ TR k b := by
  generalize e : hc o (ca a b) = y at h
  cases h with | n m' p q => have := (nc.args m m' e).2; simp only [List.cons.injEq] at this; exact ⟨this.1 ▸ p, this.2.1 ▸ q⟩
theorem Tr.st {k x s} (m : st x s ∈ D) (h : TR (k+1) (hc o (st x s))) : TR k x ∧ ∀ y, st y s ∈ D → TR k y → TR (k+1) (hc o (st y s)) := by
  unfold CachedHistory.st at *; cases e : s.1 <;> simp only [e, ite_true, Bool.false_eq_true, ite_false] at * <;> have := Tr.opn nc m h
  · exact ⟨this.1, fun y a b => .n a b this.2⟩
  · exact ⟨this.2, fun y a b => .n a this.1 b⟩
theorem Tr.up : ∀ (p : Path W Bool) {k x t}, Up o D x p t → TR (k + p.length) t → TR k x ∧ ∀ y t', Up o D y p t' → TR k y → TR (k + p.length) t'
  | [], _, _, _, e, h => ⟨e ▸ h, fun _ _ e h => e ▸ h⟩
  | s :: p, k, x, t, e, h => by
    have q : k + (s :: p).length = k + 1 + p.length := by simp; omega
    rw [q] at h ⊢
    have a := Tr.up p e.2 h; have b := Tr.st nc e.1 a.1
    exact ⟨b.1, fun y t' e' h' => a.2 _ _ e'.2 (b.2 y e'.1 h')⟩
theorem Tr.full {f} : ∀ k i, Full o D f k i → (TR k (full o f k i) ↔ ∀ j, i * 2^k ≤ j → j < (i+1) * 2^k → TR 0 (f j))
  | 0, i, _ => ⟨fun h j a b => (show i = j by omega) ▸ h, fun h => h i (by omega) (by omega)⟩
  | k+1, i, e => by
    have a := Tr.full k _ e.2.1; have b := Tr.full k _ e.2.2
    have p : i * 2^(k+1) = 2*i * 2^k := by rw [Nat.pow_succ]; ac_rfl
    have q : (i+1) * 2^(k+1) = (2*i+1+1) * 2^k := by rw [Nat.pow_succ, show 2*i+1+1 = (i+1)*2 by omega]; ac_rfl
    have l1 : 2*i * 2^k ≤ (2*i+1) * 2^k := Nat.mul_le_mul_right _ (by omega)
    have l2 : (2*i+1) * 2^k ≤ (2*i+1+1) * 2^k := Nat.mul_le_mul_right _ (by omega)
    rw [p, q]
    exact ⟨fun h j x y => (Nat.lt_or_ge j ((2*i+1) * 2^k)).elim (a.1 (Tr.opn nc e.1 h).1 j x) fun z => b.1 (Tr.opn nc e.1 h).2 j z y,
      fun h => .n e.1 (a.2 fun j x y => h j x (by omega)) (b.2 fun j x y => h j (by omega) y)⟩
include hn
theorem Tr.leaf {f : Un W} (m : f.c o ∈ D) (h : TR 0 (hc o (f.c o))) : Tru o P cv D files f := by
  generalize e : hc o (f.c o) = y at h
  cases h with
  | z => exact (nc.ne m e).elim
  | @f g m' s =>
    have ⟨a, b⟩ := nc.args m m' e; simp only [List.cons.injEq] at b; have q := hn.n2 b.1
    have : f.sv = g.sv := by revert a; cases f.sv <;> cases g.sv <;> simp
    unfold Tru; rw [q.1, q.2, b.2.1, this]; exact s
theorem Under.tr {f t} (u : Under o dp D f t) (h : TR (3 + dp) t) : Tru o P cv D files f :=
  let ⟨m, p, l, e⟩ := u; Tr.leaf hn nc m (Tr.up nc p e (by rwa [Nat.zero_add, l])).1
theorem Slot.tr {t u v} (s : Slot o dp D t u v) (ht : TR (3 + dp) t) (hu : TR 0 u) : TR 0 v := by
  obtain ⟨ld, im, r, lo, te, a, b, c, e, f, g, rfl⟩ := s
  cases ld <;> cases im <;> simp only [Bool.or_self, Bool.or_true, Bool.true_or, ite_true, Bool.false_eq_true, ite_false, forall_const] at *
  · exact .z
  · exact .f b (g ▸ Under.tr hn nc e ht)
  · exact c ▸ hu
  · have p := Tr.leaf hn nc a (c ▸ hu); have q := Under.tr hn nc e ht
    refine .f b ?_
    simp only [Tru, f.2, Bool.false_eq_true, ite_false] at p q ⊢
    exact fun w x y => (Nat.lt_or_ge w r.te.toNat).elim (p w x) fun z => q w (Nat.le_trans (UInt64.le_iff_toNat_le.1 f.1) z) y
theorem Chn.bind {k ka te t w L} (h : Chn o D files t w L) : ∀ n, w + n = t → L = bch o P cv k ka te n →
    (∀ i < n, dg o (bch o P cv k ka te i) (finOf (val o) P cv ka (te - .ofNat (i+1))) (te - .ofNat (i+1)) ∈ D) → Span o P cv files ka w t := by
  induction h with
  | top => exact fun _ _ _ _ _ a b => by omega
  | @dn w _ _ _ l g m ih =>
    intro n e q c
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have q := (nc.args m (c n (by omega)) q).2; simp only [List.cons.injEq] at q
    exact fun y a b => if z : y = w then z ▸ hn.n q.2.2.1 ▸ q.2.1 ▸ g else ih n (by omega) q.1 (fun i h => c i (by omega)) y (by omega) b
theorem Lane.tr {t v} (s : Lane o P cv dp D t v) (ht : TR (3 + dp) t) : TR 0 v := by
  obtain rfl | ⟨k, ka, te, n, l, c, u, m, rfl⟩ := s
  · exact .z
  · refine .f m fun w a b => Chn.bind hn nc (u.tr hn nc ht) n ?_ rfl c w a b
    have := te.toNat_lt
    simp only [UInt64.toNat_sub, UInt64.toNat_ofNat'] at a b ⊢; omega
end
theorem Tr.emp (h : ∀ k < 3 + dp, ca (emp o k) (emp o k) ∈ D) : ∀ k ≤ 3 + dp, TR k (emp o k)
  | 0, _ => .z | k+1, l => .n (h k l) (Tr.emp h k (by omega)) (Tr.emp h k (by omega))
include nc in
theorem Page.tr {f} (h : ∀ k < 3 + dp, ca (emp o k) (emp o k) ∈ D) (p : Page o dp D f) (t : ∀ j < 8, TR 0 (f j)) : ∀ l ≤ dp, TR (3 + l) (pad o (full o f 3 0) l)
  | 0, _ => (Tr.full nc 3 0 p.1).2 fun j _ y => t j y
  | l+1, a => .n (p.2 l a) (Page.tr h p t l (by omega)) (Tr.emp h (3 + l) (by omega))
include ho en in
theorem ends {a g b : W} (p : o.lt a g = true) (q : o.lt g b = true) : o.lt (zero o) g = true ∧ o.lt g (oneQuad (val o)) = true := by
  refine ⟨(en g).1 fun e => ?_, (en g).2 fun e => ?_⟩
  · subst e; by_cases z : a = zero o
    · rw [z, ho.irr] at p; cases p
    · have := ho.tr _ _ _ ((en a).1 z) p; rw [ho.irr] at this; cases this
  · subst e; by_cases z : b = oneQuad (val o)
    · rw [z, ho.irr] at q; cases q
    · have := ho.tr _ _ _ q ((en b).2 z); rw [ho.irr] at this; cases this
include ho hn en nc
theorem row_at {n0 n g} {r : Row W U Bool} (c2 : filesCQuad o false files n0 ⊆ D) (le : n ≤ n0) (c1 : rowCQuad o d r ⊆ D) (ps : r.Pass o d) (k : r.OkLink o d g (chQuad o false files n)) :
    ∃ w, n = w + 1 ∧ r.w (val o) 0 = chQuad o false files w ∧ r.n (val o) 0 = .ofNat w ∧ r.n (val o) 1 = .ofNat w ∧ Gp o files g w := by
  have l := k.link
  cases n with
  | zero => rw [chQuad] at l; exact (nc.ne (c1 (.head _)) l.symm).elim
  | succ n =>
    have c3 := fun y m' => c2 (List.mem_flatMap.2 ⟨n, List.mem_range.2 le, (m' : y ∈ _)⟩)
    rw [chQuad] at l
    have l := (nc.args (c3 _ (.head _)) (c1 (.head _)) l).2
    simp only [List.cons.injEq] at l
    have e := Safe.NumInj.pk hn l.2.1
    obtain ⟨p, h⟩ := downQuad o d nc (fun y m' => c3 y (.tail _ m')) (fun l h => c1 (.tail _ (List.mem_map.2 ⟨l, List.mem_range.2 h, rfl⟩))) ps k.up d (Nat.le_refl _) _ 0 (Nat.le_refl _) l.2.2.symm
    obtain ⟨j, g0, g1⟩ := gap_four o h
    exact ⟨n, rfl, l.1.symm, e.2.1.symm, e.1.symm, fun m' => seqQuad_excl o ho (sortW_sorted o ho _) (g0 ▸ k.lo) (g1 ▸ k.hi) ((sortW_perm o _).mem_iff.2 m'), ends ho en k.lo k.hi⟩
theorem Srv.chn {n0 lo out c k} (c2 : filesCQuad o false files n0 ⊆ D) (h : Srv o d D lo out c k) :
    ∀ n ≤ n0, c = chQuad o false files n → Chn o D files n0 n k → ∃ w ≤ n0, lo = .ofNat w ∧ Chn o D files n0 w out := by
  induction h with
  | one k p c m a b => intro n le e t; obtain ⟨w, rfl, _, x, y, g⟩ := row_at ho hn en nc c2 le c p (e ▸ k); exact ⟨w, by omega, a.trans x, b ▸ y ▸ .dn t le g (y ▸ m)⟩
  | more k p c m _ ih => intro n le e t; obtain ⟨w, rfl, z, _, y, g⟩ := row_at ho hn en nc c2 le c p (e ▸ k); exact ih w (by omega) z (y ▸ .dn t le g (y ▸ m))
include hP
theorem runs {n0} (c2 : filesCQuad o false files n0 ⊆ D) : ∀ (rs : Rows W) lv pv k, rowsC o d rs ⊆ D →
    (lv = true → ∃ n ≤ n0, pv = chQuad o false files n ∧ Span o P cv files k n n0) → P.ok (runsQuad (val o) P cv d (chQuad o false files n0) lv pv k rs) = true →
    ∀ r ∈ rs, r.b (val o) 0 = true → ∃ n ≤ n0, r.n (val o) 0 = .ofNat n ∧ Span o P cv files (r.ka (val o) d) n n0
  | [], _, _, _, _, _, _ => nofun
  | r :: rs, lv, pv, k, c1, i, ok => by
    obtain ⟨a, b, c⟩ := (runsQuad_cons o cv d hP ..).1 ok
    obtain ⟨b1, b2⟩ := (rowQuad_ok o cv d hP ..).1 b
    simp only [rowsC, List.flatMap_cons, List.append_subset] at c1
    have rd : ∀ n ≤ n0, Span o P cv files (r.ka (val o) d) n n0 → r.OkLink o d (finOf (val o) P cv (r.ka (val o) d) (r.n (val o) 1)) (chQuad o false files n) →
        ∃ n' ≤ n0, r.w (val o) 0 = chQuad o false files n' ∧ r.n (val o) 0 = .ofNat n' ∧ Span o P cv files (r.ka (val o) d) n' n0 := fun n le s k => by
      obtain ⟨w, rfl, x, y, z, g⟩ := row_at ho hn en nc c2 le c1.1 b2 k
      exact ⟨w, by omega, x, y, fun v p q => if e : v = w then e ▸ z ▸ g else s v (by omega) q⟩
    have me := fun t => show ∃ n' ≤ n0, _ ∧ _ ∧ _ from by
      have b1 := b1 t
      cases g : r.go (val o) d <;> rw [g] at b1
      · exact rd _ (Nat.le_refl _) (fun w p q => by omega) b1
      · obtain ⟨n, le, rfl, u⟩ := i (a g).1
        exact rd n le ((a g).2 ▸ u) b1
    exact List.forall_mem_cons.2 ⟨fun t => (me t).imp fun _ h => ⟨h.1, h.2.2⟩,
      runs c2 rs _ _ _ c1.2 (fun t => (me t).imp fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩) c⟩
theorem Kid.tr {x sv ports r} (x64 : x < 2^64) (c2 : filesCQuad o false files x ⊆ D) (h : Kid o P cv d D (chQuad o false files x) ports sv) (m : r ∈ ports) (t : r.b (val o) 0 = true) :
    Tru o P cv D files (port o (.ofNat x) sv r) := by
  cases sv
  · obtain ⟨rs, ok, c1⟩ := h
    obtain ⟨a, b⟩ := (innerQuad_iff o cv d hP ..).1 ok
    obtain ⟨i, hi⟩ := List.getElem?_of_mem m
    have b := b (r, i) (List.mk_mem_zipIdx_iff_getElem?.2 hi)
    obtain ⟨z, mz, ex⟩ := b.1 t
    obtain ⟨u, v, w⟩ := b.2 z mz ex
    obtain ⟨n, ln, e, sp⟩ := runs hP ho hn en nc c2 rs false _ _ c1 nofun a.2 z mz u
    simp only [Tru, port, ← w, ← v, e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt x64, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ln x64)]; exact sp
  · obtain ⟨k, s⟩ := h r m t
    obtain ⟨n, ln, e, sp⟩ := s.chn ho hn en nc c2 x (Nat.le_refl _) rfl .top
    simp only [Tru, port, e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt x64, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ln x64)]; exact sp
omit hP hn en nc in
theorem run_some {m ka b j} : ∀ n go, Span o P cv files ka b n → ∃ rs, runQuad o P false cv d m files ka b j go n = some rs
  | 0, _, _ => ⟨[], by rw [runQuad]⟩
  | w+1, go, h => by
    rw [runQuad]; split
    · exact ⟨[], rfl⟩
    · obtain ⟨t, ht⟩ := run_some (m := m) (j := j) w true fun v a c => h v a (by omega)
      have ⟨b1, b2, b3⟩ := h w (by omega) (by omega)
      simp only
      rw [if_pos (by exact seqQuad_find o ho b3 _ _ (fun m => b1 ((sortW_perm o _).mem_iff.1 m)) b2), show nxt false w = w from rfl, ht]
      exact ⟨_, rfl⟩
omit hP hn en nc in
theorem pool_some {m n} : ∀ (l : List ((Bool × W × U) × Nat)), (∀ p ∈ l, p.1.1 = true → Span o P cv files (kaOf (val o) cv p.1.2.1) p.1.2.2.toNat n) →
    ∃ rs, poolQuad o P false cv d m files n l = some rs
  | [], _ => ⟨[], rfl⟩
  | p :: l, h => by
    obtain ⟨t, ht⟩ := pool_some (m := m) l fun q a => h q (.tail _ a)
    cases s : p.1.1
    · exact ⟨t, by simp [poolQuad, s, ht]⟩
    · obtain ⟨a, ha⟩ := run_some ho (d := d) (m := m) (j := p.2) n false (h p (.head _) s)
      exact ⟨a ++ t, by simp [poolQuad, s, ht, ha]⟩
variable {m K vs s as} (rn : Run o P (hQuad P false cv d m K) vs s) (an : Ancs o P (hQuad P false cv d m K) vs as) (aD : ancsC o P as ⊆ D)
  (fD : filesCQuad o false (setOf P false vs) (P.x vs.length) ⊆ D) (eD : ∀ k < 3 + dp, ca (emp o k) (emp o k) ∈ D)
variable (o P as) in
def Can (a : W) : Prop := ∃ n : Nat, ∃ y : Anc W, as[n]? = some y ∧ a = y.word o P
include rn an aD
omit ho en in
theorem Can.opn {e rt hr sp} (h : Can o P as (ancOf (val o) P e rt hr sp)) (c : ChainCircuits.ancC o e rt hr sp ∈ D) :
    ∃ x ≤ P.x vs.length, x < 2 ^ (P.dH - P.lgE) ∧ e = .ofNat x ∧ hr = chQuad o false (setOf P false vs) x := by
  obtain ⟨n, y, a, q⟩ := h
  rw [Anc.word, ancOf_eq hP, ancOf_eq hP] at q
  have q := (nc.args c (aD (List.mem_flatMap.2 ⟨y, List.mem_of_getElem? a, .head _⟩)) q).2
  simp only [List.cons.injEq] at q
  obtain ⟨rfl, _, ⟨sn, r, e⟩, _⟩ := an.opn n y a
  have le : y.n ≤ vs.length := by have := (List.getElem?_eq_some_iff.1 a).1; have := an.len; omega
  obtain ⟨w, r0, _, _⟩ := runQuad_hist o (two := false) hP nofun rn
  have i := run_inv o false hP r0
  obtain ⟨_, _, _, j⟩ := runQuad_hist o (two := false) hP nofun r
  have xm : P.x y.n ≤ P.x vs.length := P.x_mono le
  refine ⟨_, xm, Nat.lt_of_le_of_lt xm (x_lt hP i.len), hn.n q.1, q.2.2.1.trans (e.trans (j.cur.trans ?_))⟩
  rw [List.length_take, Nat.min_eq_left le]
  exact chQuad_congr o _ fun z l => set_stable false hP i.fit le (Nat.lt_of_lt_of_le l (x_shut false _))
omit ho hn en rn in
theorem Can.low {a0 a} (h : Can o P as a) (l : Lifts o P D a0 a) (z : a0 ≠ zero o) : Can o P as a0 :=
  let ⟨_, _, e, q⟩ := h; let ⟨_, c, u⟩ := l; let ⟨n, _, y, a, b⟩ := unlift_sound hP nc an aD z c e (q ▸ u); ⟨n, y, a, b⟩
include fD eD
/-- a derived cache is true at any anchor of the chain -/
theorem Der.tr {r} (h : Der o P cv d dp D r) : ∀ {a0 a t}, cr a0 a t ∈ D → r = hc o (cr a0 a t) →
    a ≠ zero o ∧ (Can o P as a → (a0 ≠ zero o → Can o P as a0) ∧ Tr o P cv D (setOf P false vs) (3 + dp) t) := by
  induction h with
  | @hs sv e rt hr sp a0 ports f kd c l pt pg m =>
    intro _ _ _ m' q
    have q := (nc.args m m' q).2; simp only [List.cons.injEq] at q
    obtain ⟨rfl, rfl, rfl, _⟩ := q
    refine ⟨ancOf_eq hP e rt hr sp ▸ nc.ne c, fun k => ⟨k.low hP nc an aD l, ?_⟩⟩
    obtain ⟨x, le, lt, rfl, rfl⟩ := k.opn hP hn nc rn an aD c
    have x64 : x < 2 ^ 64 := Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by omega) (by have := hP.d; omega))
    refine pg.tr nc eD (fun j y => ?_) _ (Nat.le_refl _)
    obtain ⟨r, mr, rc, e⟩ := pt j y
    rw [e]; split
    · next t => exact .f rc (kd.tr hP ho hn en nc x64 (fun _ y => fD (filesCQuad_mono o le y)) mr t)
    · exact .z
  | bd _ mo ln pg m i =>
    intro _ _ _ m' q
    have q := (nc.args m m' q).2; simp only [List.cons.injEq] at q
    obtain ⟨rfl, rfl, rfl, _⟩ := q
    exact (i mo rfl).imp_right fun i k => (i k).imp_right fun t => pg.tr nc eD (fun j y => (ln j y).tr hn nc t) _ (Nat.le_refl _)
  | @up n0 n1 tn o0 o1 t t' same start u v p _ _ mn mo e sl fu fv lp uo un m i1 i2 =>
    intro _ _ _ m' q
    have q := (nc.args m m' q).2; simp only [List.cons.injEq] at q
    obtain ⟨rfl, rfl, rfl, _⟩ := q
    obtain ⟨z1, i1⟩ := i1 mn rfl; obtain ⟨z2, i2⟩ := i2 mo rfl
    refine ⟨z1, fun k => ?_⟩
    have i1 := i1 k
    have i2 := i2 (by cases same <;> cases e <;> first | exact k | exact i1.1 z2)
    have a := Tr.up nc p uo (k := 3) (by rw [lp]; cases start <;> first | exact i2.2 | exact Tr.emp eD _ (Nat.le_refl _))
    exact ⟨by cases start <;> first | exact i2.1 | exact fun _ => k, lp ▸ a.2 _ _ un ((Tr.full nc 3 0 fv).2 fun j x y => (sl j y).tr hn nc i1.2 ((Tr.full nc 3 0 fu).1 a.1 j x y))⟩
/-- THEOREM: V's outer part and val, at an anchor of the chain, give rows that pass hQuad's check, for every large R; they are the built rows, so their calls are known -/
theorem val_rows (fit : ∀ y, (setOf P false vs y).length / 3 < 4^(d+1)) (hm : P.C ≤ m) (hw : P.dH - P.lgE ≤ 24) {e rt hr sp} {ps : Ps W} {ports picks : Rows W}
    (k : Can o P as (ancOf (val o) P e rt hr sp)) (c : ChainCircuits.ancC o e rt hr sp ∈ D) (l : ps.length = P.C) (l' : picks.length = P.C)
    (ok : P.ok (outerQuad (val o) false cv e ports (ps.zip picks)) = true) (v : Val o P cv d dp D (ancOf (val o) P e rt hr sp) e ports) :
    ∃ R0, ∀ R ≥ R0, ∃ rows, buildQuad o P false cv d m R (setOf P false vs) e.toNat ps = some rows ∧ rows.map Row.shape = (hQuad P false cv d m R).shape ∧ P.ok (chkQuad (val o) P false cv d m hr e ps rows) = true := by
  obtain ⟨o0, o1, t, dr, mc, lf, un⟩ := v
  obtain ⟨z, tr⟩ := dr.tr hP ho hn en nc rn an aD fD eD mc rfl
  have tr := (tr (k.low hP nc an aD lf z)).2
  obtain ⟨x, _, lt, rfl, rfl⟩ := k.opn hP hn nc rn an aD c
  have x24 : x ≤ 2 ^ 24 := Nat.le_trans (Nat.le_of_lt lt) (Nat.pow_le_pow_right (by omega) hw)
  rw [outerQuad_iff o false cv hP (by omega)] at ok
  obtain ⟨rs, e⟩ := pool_some ho (d := d) (m := m) (n := x) (files := setOf P false vs) (cv := cv) (P := P) ps.zipIdx fun p mp s w a b => by
    have hi := List.mk_mem_zipIdx_iff_getElem?.1 mp
    have il := (List.getElem?_eq_some_iff.1 hi).1
    have := ok _ (List.mem_of_getElem? (List.getElem?_zip_eq_some (z := (_, _)).2 ⟨hi, List.getElem?_eq_getElem (by omega)⟩))
    obtain ⟨y, my, t⟩ := this.1 (by simp only [owesQuad, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨s, Nat.lt_of_le_of_lt a b⟩)
    obtain ⟨u1, u2, u3⟩ := this.2 y my t
    obtain ⟨lo, le, u⟩ := un y.1 (List.fst_mem_of_mem_zipIdx my) u1
    exact u2 ▸ u.tr hn nc tr w (Nat.le_trans (UInt64.le_iff_toNat_le.1 le) (Nat.le_trans u3 a)) (by simp only [UInt64.toNat_ofNat']; omega)
  refine ⟨rs.length, fun R h => ?_⟩
  obtain ⟨_, b⟩ : ∃ y, buildQuad o P false cv d m R (setOf P false vs) x ps = some y := ⟨_, by simp only [buildQuad, e, Option.bind_some]; exact if_pos h⟩
  exact ⟨_, by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact b, buildQuad_ok o false cv d m hP fit x24 l hm b⟩
/-- COROLLARY: the relation of V without the child, and val, give the model's R a witness -/
theorem val_R (fit : ∀ y, (setOf P false vs y).length / 3 < 4^(d+1)) (hm : P.C ≤ m) (hw : P.dH - P.lgE ≤ 24) (Au) {x : VPub W U Bool} {w : VWit W U Bool}
    (k : Can o P as x.anc) (c : ChainCircuits.ancC o w.e w.rt w.hr w.sp ∈ D) (l : x.g.length = P.C) (sh : w.shape P (outQuad P cv d m) = true)
    (ok : P.ok (V (val o) P (outQuad P cv d m) x w) = true) (v : Val o P cv d dp D x.anc w.e (w.hist.take m)) :
    ∃ R0, ∀ R ≥ R0, ∃ rows, (∃ ps, buildQuad o P false cv d m R (setOf P false vs) w.e.toNat ps = some rows) ∧ ChainCircuits.R o P (hQuad P false cv d m R) Au (.v x) (.v [] { w with hist := rows }) = some [] := by
  simp only [VWit.shape, outQuad, hQuad, Bool.and_eq_true, beq_iff_eq, List.replicate_zero, List.append_nil] at sh
  have lh : w.hist.length = m + P.C := by simpa using congrArg List.length sh.2
  rw [V, ok_appQ, Bool.and_eq_true] at ok
  have a : x.anc = ancOf (val o) P w.e w.rt w.hr w.sp := by
    have := List.all_eq_true.1 ok.1 _ (.head _); simpa [hP.on, Chk.ok, Alg.tt, show (val o).cB true = true from rfl] using this
  obtain ⟨R0, h⟩ := val_rows hP ho hn en nc rn an aD fD eD fit hm hw (a ▸ k) c (by simp [VPub.on, l, sh.1.1]) (by simp [lh]) ok.2 (a ▸ v)
  refine ⟨R0, fun R g => (h R g).imp fun rows ⟨b, h⟩ => ⟨⟨_, b⟩, ?_⟩⟩
  have : P.ok (V (val o) P (hQuad P false cv d m R) { x with anc := x.anc } { w with hist := rows }) = true := by
    rw [V, ok_appQ, Bool.and_eq_true]; exact ⟨ok.1, h.2⟩
  simp only [ChainCircuits.R, unlift, Option.bind_some, this, VWit.shape, l, sh.1.1, sh.1.2, h.1, BEq.rfl, Bool.and_self, ite_true]
end LedgerRules.ChainCircuits.CachedHistory
#print axioms LedgerRules.ChainCircuits.CachedHistory.val_R
