import RecursiveVerifier.PathSoundness
import RecursiveNode.TruthSoundness
/-! The capped recursive design, path form: what ONE opened object does for an aim. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows.CappedTexts
open LedgerRules.ChainCircuits LedgerRules.Safe List LedgerRules.RecursiveRows.RecursiveSoundness
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (d : Nat) (alg : U) (r : Nat) {Θ : Type} (sg : Θ → W → W → Bool)
def no (_ _ : W) : Bool := false
/-- true words, for the hash signer -/
abbrev Et (s : W → W → Bool) (us : List (Step W)) (D : Cs W) : W → W → Prop := RecursiveSoundness.El o P us D (Signed o P Hs s d alg D r) (Xk o us D (Signed o P Hs s d alg D r) s d alg no no)
/-- an opened object. θ is what is learnt below rank 0 (history rows, signatures shown); calls, root and children do not read it -/
structure Vw (W Θ : Type) where
  base : Θ → List (Step W)
  fine : Θ → Prop
  calls : Cs W
  root : W
  kids : List W
/-- an aim: tree, anchor, the call whose value is sought -/
abbrev Am (W : Type) := W × W × Call W
def wt (a : Am W) : Nat := if a.2.2.1 = DomainTagNumber.DS then 8 else 1
def Am.top (a : Am W) : W := o.H DomainTagNumber.it [a.1, a.2.1]
def Shown (D : Cs W) (a : Am W) : Prop := (DomainTagNumber.it, [a.1, a.2.1]) ∈ D ∧ a.2.2 ∈ D ∧ (∀ g, a.2.2.1 ≠ tg g) ∧ Below o D (hc o a.2.2) a.1
/-- if the aims as come true, so does a -/
def Gives (x : Vw W Θ) (D : Cs W) (as : List (Am W)) (a : Am W) : Prop := ∀ θ vs D', x.fine θ → x.base θ ⊆ vs → D ⊆ D' → RecursiveRows.Cx o P Hs box vs D' →
  (∀ b ∈ as, Et o P Hs d alg r (sg θ) vs D' b.2.1 (hc o b.2.2)) → Et o P Hs d alg r (sg θ) vs D' a.2.1 (hc o a.2.2)
def Local (x : Vw W Θ) : Prop := (∀ θ, (∀ s ∈ x.base θ, s.calls o ⊆ x.calls) ∧ (x.fine θ → ∀ y w, .v y w ∈ x.base θ → (R o P Hs box (.v y) (.v [] w)).isSome)) ∧
  ∀ D a, NC o.H (zero o) D → x.calls ⊆ D → x.root = a.top o → Shown o D a → ∃ as : List (Am W), (as.map wt).sum ≤ wt a ∧ (∀ b ∈ as, b.top o ∈ x.kids ∧ Shown o D b) ∧ Gives o P Hs d alg r sg x D as a
/-- seal, imp, dn -/
def wrapV (z : W) : Vw W Θ := ⟨fun _ => [], fun _ => True, [], z, [z]⟩
/-- pay; w θ differ in history rows only -/
def payV (y : VPub W U Bool) (w0 : VWit W U Bool) (w : Θ → VWit W U Bool) : Vw W Θ :=
  ⟨fun θ => [.v y (w θ)], fun θ => (R o P Hs box (.v y) (.v [] (w θ))).isSome, (Step.v y w0).calls o, (Step.v y w0).root o, []⟩
def lif (k : W × RecursiveRows.Wit W) : Step W := .n k1 [k.1] k.2
/-- a node that lifts its children to x and rearranges their trees into u by the calls C -/
def reV (ks : List (W × RecursiveRows.Wit W)) (x u : W) (C : Cs W) : Vw W Θ := ⟨fun _ => ks.map lif, fun _ => True, (DomainTagNumber.it, [u, x]) :: C ++ (ks.map lif).flatMap (·.calls o), o.H DomainTagNumber.it [u, x], ks.map (·.1)⟩
/-- a row's pair and the pair at the ports of its file -/
abbrev Pr (W : Type) := (W × W) × W × W
def prC (l : List (Pr W)) : Cs W := l.flatMap fun p => [(1033, [p.1.1, p.1.2]), (1033, [p.2.1, p.2.2])]
def Tied (l : List (Pr W)) : Prop := ∀ p ∈ l, o.H 1033 [p.1.1, p.1.2] = o.H 1033 [p.2.1, p.2.2]
def nlV (w : Gw W) (y : U × U) (l : List (Pr W)) : Vw W Θ := ⟨fun _ => [], fun θ => ∀ p ∈ l, sg θ p.2.1 p.2.2, (StStep.g w y).own o d alg ++ prC l, (StStep.g w y).root o, []⟩
def levz : List W → List Bool → Bool
  | _ :: b :: r, j => (j.headD false || b == zero o) && levz r j.tail
  | _, _ => true
def treez : Nat → List W → List Bool → Bool
  | n + 1, a :: b :: r, j => let y := level o false false (a :: b :: r) j; levz o (a :: b :: r) j && treez n y.1 y.2.1
  | _, _, _ => true
/-- further ok words (on, need, mask) join (need, mask) -/
def joins (t : U) : List (Bool × U × U) → U → U → Option (U × U)
  | [], n, l => some (n, l)
  | (a, m, k) :: s, n, l => if !a || decide (t - m ≤ n) && l.toNat &&& k.toNat == 0 then joins t s (if a then n - (t - m) else n) (if a then .ofNat (l.toNat ||| k.toNat) else l) else none
structure RlCap (W : Type) extends Rl W where
  ex : List ((Bool × U × U) × W)
  jx : List Bool
def RlCap.okc (w : RlCap W) (x : (Bool × U × U) × W) : Call W := okC o x.1.2.1 x.1.2.2 w.g.msg w.g.au
def RlCap.all (w : RlCap W) : List ((Bool × U × U) × W) := ((true, w.g.need, w.g.last), w.t) :: w.ex
def RlCap.oks (w : RlCap W) : List W := w.all.map fun x => if x.1.1 then hc o (w.okc o x) else x.2
def RlCap.core (s : W → W → Bool) (w : RlCap W) : Option (U × U) := let g := w.g; let p := g.au == hc o (polC o d alg g.t g.kr g.hv)
  if (!g.on || g.x == (tree o false false 8 (w.oks o) w.jx).1) && treez o 8 (w.oks o) w.jx && w.ex.length == 7 && (g.on || decide (1 ≤ g.t) && p) && w.ex.all (fun x => !x.1.1 || g.on && p) && (!g.rs.any (·.1) || p)
  then (joins g.t (w.ex.map (·.1)) (if g.on then g.need else g.t) (if g.on then g.last else 0)).bind fun y => RecursiveSoundness.rows o s d g.kr g.msg g.rs y.1 y.2 else none
def RlCap.ok (s : W → W → Bool) (w : RlCap W) (kid : W) (y : U × U) : Bool := w.w.ok o P k1 [kid] && (w.w.t o k1 == w.t && w.w.x == w.x) && w.s0.ok o true 5 w.t && w.s1.ok o true 5 w.t && w.g.x == w.s0.v &&
  w.core o d alg s == some y && (w.inn o).1 == w.s1.v && w.lv.all fun x => !x.m && (R o P Hs box (.s x.y) (.s x.w)).isSome && (!x.e || y.1 == 0 && w.g.au == x.w.au && w.g.msg == x.w.msg (val o) P x.y)
def rlCapV (kid : W) (w : RlCap W) (y : U × U) (l : List (Pr W)) : Vw W Θ := let s := StStep.r kid w.toRl y
  ⟨fun _ => s.base, fun θ => ∀ p ∈ l, sg θ p.2.1 p.2.2, s.calls o d alg ++ ((tree o false false 8 (w.oks o) w.jx).2 ++ (w.all.map (w.okc o) ++ prC l)), s.root o, [kid]⟩
variable {o P Hs d alg r sg} {D D' : Cs W} {a : Am W}
theorem Shown.mono (s : D ⊆ D') (h : Shown o D a) : Shown o D' a := ⟨s h.1, s h.2.1, h.2.2.1, h.2.2.2.trans .refl s⟩
theorem Shown.atom (h : Shown o D a) : Atom o D (hc o a.2.2) := ⟨_, h.2.1, rfl, h.2.2.1⟩
theorem wrap_local (z : W) : Local o P Hs d alg r sg (wrapV z) := ⟨fun _ => ⟨nofun, fun _ _ _ => nofun⟩, fun _ a _ _ e h =>
  ⟨[a], by simp, forall_mem_singleton.2 ⟨e ▸ .head _, h⟩, fun _ _ _ _ _ _ _ t => t a (.head _)⟩⟩
theorem pay_local {y w0} {w : Θ → VWit W U Bool} (e : ∀ θ, (Step.v y (w θ)).calls o = (Step.v y w0).calls o) : Local o P Hs d alg r sg (payV o P Hs y w0 w) := by
  refine ⟨fun θ => ⟨forall_mem_singleton.2 (e θ ▸ Subset.refl _), fun f _ _ m => by cases mem_singleton.1 m; exact f⟩, fun D ⟨t, b, k⟩ nc s q h => ⟨[], Nat.zero_le _, nofun, fun θ vs D' _ m _ _ _ => ?_⟩⟩
  cases (nc.args (s (.head _)) h.1 q).2
  rw [atom_eq nc ⟨dvC o y, s (.tail _ (.head _)), rfl, fun g => by cases g <;> simp [dvC, tg, DomainTagNumber.DV, tsn, tls]⟩ h.2.2.2]
  exact .v (m (.head _)) (nil_subset _) rfl
/-- through a lifted child -/
theorem via {z c} {w : RecursiveRows.Wit W} (nc : NC o.H (zero o) D) (s : w.calls o k1 ⊆ D) (k : w.ok o P k1 [z]) (m : c ∈ D) (g : ∀ g, c.1 ≠ tg g) (b : Below o D (hc o c) (w.t o k1)) :
    ∃ u : Am W, u.2.2 = c ∧ u.top o = z ∧ Shown o D u ∧ ∀ vs D' Sg X, lif (z, w) ∈ vs → RecursiveRows.Cx o P Hs box vs D' → RecursiveSoundness.El o P vs D' Sg X u.2.1 (hc o c) → RecursiveSoundness.El o P vs D' Sg X w.x (hc o c) := by
  obtain ⟨q, mq, bq, eq, cq, lq⟩ := step nc s k ⟨c, m, rfl, g⟩ b
  refine ⟨(q.2.t, q.2.ctx, c), rfl, eq.symm.trans (mem_singleton.1 (of_mem_zip mq).1), ⟨cq, m, g, bq⟩, fun vs D' _ _ i cx el => ?_⟩
  obtain e | e | e := lq
  · exact e ▸ el
  · exact RecursiveSoundness.El.free cx (e ▸ el)
  · exact el.lift (mem_flatMap.2 ⟨_, i, mem_map_of_mem (of_mem_zip mq).2⟩) e
theorem re_local {ks : List (W × RecursiveRows.Wit W)} {x u C} (h : ∀ k ∈ ks, k.2.ok o P k1 [k.1] ∧ k.2.x = x) (q : ∀ D Q, Cl o D Q → C ⊆ D → (∀ k ∈ ks, Q (k.2.t o k1)) → Q u) : Local o P Hs d alg r sg (reV o ks x u C) := by
  have sub : ∀ s ∈ ks.map lif, s.calls o ⊆ (reV (Θ := Θ) o ks x u C).calls := fun s m _ z => mem_append_right _ (mem_flatMap.2 ⟨s, m, z⟩)
  refine ⟨fun θ => ⟨sub, fun _ _ _ m => by obtain ⟨_, -, e⟩ := mem_map.1 m; cases e⟩, fun D ⟨t, b, c⟩ nc s e p => ?_⟩
  cases (nc.args (s (.head _)) p.1 e).2
  obtain ⟨k, m, z⟩ : ∃ k ∈ ks, Below o D (hc o c) (k.2.t o k1) :=
    Classical.byContradiction fun n => q D _ (off nc p.atom) (fun _ z => s (.tail _ (mem_append_left _ z))) (fun k m b => n ⟨k, m, b⟩) p.2.2.2
  obtain ⟨y, y1, y2, y3, y4⟩ := via (Hs := Hs) nc (Subset.trans (sub _ (mem_map_of_mem m)) s) (h k m).1 p.2.1 p.2.2.1 z
  refine ⟨[y], by simp [wt, y1], forall_mem_singleton.2 ⟨y2 ▸ mem_map_of_mem m, y3⟩, fun θ vs D' _ i _ cx t => ?_⟩
  exact (h k m).2 ▸ y4 vs D' _ _ (i (mem_map_of_mem m)) cx (y1 ▸ t y (.head _))
theorem tied {l : List (Pr W)} {s : W → W → Bool} (nc : NC o.H (zero o) D) (t : Tied o l) (c : prC l ⊆ D) (f : ∀ p ∈ l, s p.2.1 p.2.2) : ∀ p ∈ l, s p.1.1 p.1.2 := fun p m => by
  have := (nc.args (c (mem_flatMap.2 ⟨p, m, .head _⟩)) (c (mem_flatMap.2 ⟨p, m, .tail _ (.head _)⟩)) (t p m)).2
  simp only [cons.injEq, and_true] at this; rw [this.1, this.2]; exact f p m
section
variable {Q : W → Prop} (c : Cl o D Q)
include c
theorem level_z : ∀ l j, (level o false false l j).2.2 ⊆ D → levz o l j → (∀ x ∈ (level o false false l j).1, Q x) → ∀ x ∈ l, Q x
  | p :: q :: l, j, s, z, h => by
    simp only [level, levz, cons_subset, forall_mem_cons, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at *
    refine and_assoc.1 ⟨?_, level_z l _ s.2 z.2 h.2⟩
    have h := h.1; split at h
    · exact c.op false s.1 h
    · exact ⟨h, z.1.resolve_left ‹_› ▸ c.z⟩
  | [_], _, _, _, h => h
  | [], _, _, _, _ => nofun
omit c in
theorem level_len : ∀ (l : List W) j, 2 * (level o false false l j).1.length ≤ l.length + 1
  | _ :: _ :: l, j => by have := level_len l j.tail; simp only [level, length_cons]; omega
  | [_], _ => Nat.le_refl _
  | [], _ => Nat.zero_le _
theorem tree_z : ∀ n l j, l.length ≤ n + 1 → (tree o false false n l j).2 ⊆ D → treez o n l j → Q (tree o false false n l j).1 → ∀ x ∈ l, Q x
  | n + 1, p :: q :: l, j, e, s, z, h => by
    simp only [tree, treez, append_subset, Bool.and_eq_true] at *
    exact level_z c _ _ s.1 z.1 (tree_z n _ _ (by have := level_len (o := o) (p :: q :: l) j; simp only [length_cons] at *; omega) s.2 z.2 h)
  | 0, [], _, _, _, _, _ | _ + 1, [], _, _, _, _, _ => nofun
  | 0, [_], _, _, _, _, h | _ + 1, [_], _, _, _, _, h => forall_mem_singleton.2 h
  | 0, _ :: _ :: _, _, e, _, _, _ => by simp at e
theorem level_im : ∀ l r j, Imp Q l r → (level o false false l j).2.2 ⊆ D → (level o false false r j).2.2 ⊆ D →
    Imp Q (level o false false l j).1 (level o false false r j).1 ∧ (level o false false l j).2.1 = (level o false false r j).2.1
  | [], [], _, _, _, _ => ⟨trivial, rfl⟩
  | [_], [_], _, h, _, _ => ⟨h, rfl⟩
  | _ :: _ :: l, _ :: _ :: r, j, h, p, q => by
    have i := level_im l r j.tail h.2.2 (cons_subset.1 p).2 (cons_subset.1 q).2
    refine ⟨⟨?_, i.1⟩, i.2⟩; split
    · exact fun e => have e := c.op false (p (.head _)) e; c.up false (h.1 e.1) (h.2.1 e.2) (q (.head _))
    · exact h.1
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => h.elim
  | [_], _ :: _ :: _, _, h, _, _ | _ :: _ :: _, [_], _, h, _, _ => h.2.elim
theorem tree_im : ∀ n l r j, Imp Q l r → (tree o false false n l j).2 ⊆ D → (tree o false false n r j).2 ⊆ D → Q (tree o false false n l j).1 → Q (tree o false false n r j).1
  | n + 1, _ :: _ :: _, _ :: _ :: _, j, h, p, q => by
    simp only [tree, append_subset] at p q ⊢
    have i := level_im c _ _ j h p.1 q.1
    rw [← i.2] at q ⊢; exact tree_im n _ _ _ i.1 p.2 q.2
  | 0, [], [], _, _, _, _ | _ + 1, [], [], _, _, _, _ => id
  | 0, _ :: _, _ :: _, _, h, _, _ | _ + 1, [_], [_], _, h, _, _ => h.1
  | _, [], _ :: _, _, h, _, _ | _, _ :: _, [], _, h, _, _ => h.elim
  | _ + 1, [_], _ :: _ :: _, _, h, _, _ | _ + 1, _ :: _ :: _, [_], _, h, _, _ => h.2.elim
end
theorem mrg {β} {f : β → U} (s : List β) (p : (s.map f).Pairwise (· < ·)) : ∀ s' : List β, (s'.map f).Pairwise (· < ·) → (∀ x ∈ s', ∀ y ∈ s, f y ≠ f x) →
    ∃ u : List β, (u.map f).Pairwise (· < ·) ∧ u.length = s.length + s'.length ∧ ∀ x ∈ u, x ∈ s ∨ x ∈ s'
  | [], _, _ => ⟨s, p, rfl, fun _ => .inl⟩
  | y :: s', q, n => by
    obtain ⟨u, u1, u2, u3⟩ := mrg s p s' (pairwise_cons.1 q).2 fun x m => n x (.tail _ m)
    obtain ⟨v, v1, v2, v3⟩ := ins (f := f) y u u1 fun x m => (u3 x m).elim (n y (.head _) x) fun m e => UInt64.lt_irrefl _ (e ▸ (pairwise_cons.1 q).1 _ (mem_map_of_mem m))
    exact ⟨v, v1, by rw [v2, u2]; rfl, fun x m => (v3 x m).elim (fun e => .inr (e ▸ .head _)) fun m => (u3 x m).imp_right (.tail _)⟩
theorem joins_ok {s kr msg y} {t : U} : ∀ ex n l u, joins t ex n l = some y → (∀ x ∈ ex, x.1 → ∃ v, t.toNat = x.2.1.toNat + v.length ∧ RecursiveSoundness.Good o s d D kr msg x.2.2 v) → RecursiveSoundness.Good o s d D kr msg l u →
    ∃ v, RecursiveSoundness.Good o s d D kr msg y.2 v ∧ n.toNat + u.length = y.1.toNat + v.length
  | [], _, _, u, e, _, g => by cases e; exact ⟨u, g, rfl⟩
  | (a, m, k) :: ex, n, l, u, e, h, g => by
    simp only [joins, Option.ite_none_right_eq_some] at e
    have h' := (forall_mem_cons.1 h).2
    cases a
    · exact joins_ok ex _ _ u e.2 h' g
    obtain ⟨v, v1, v2⟩ := h _ (.head _) rfl
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ite_true] at e v1 v2
    obtain ⟨z, z1, z2, z3⟩ := mrg (f := (·.place (val o))) u g.1 v v2.1 fun x p y q e' => by
      have a := (g.2 y q).2.2.2; have b := (v2.2 x p).2.2.2; rw [show y.place (val o) = _ from e'] at a
      have := Nat.testBit_and l.toNat k.toNat (x.place (val o)).toNat; rw [e.1.2, a, b] at this; simp at this
    have q : (UInt64.ofNat (l.toNat ||| k.toNat)).toNat = l.toNat ||| k.toNat := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.or_lt_two_pow l.toNat_lt k.toNat_lt)]
    obtain ⟨w, w1, w2⟩ := joins_ok ex _ _ z e.2 h' ⟨z1, fun x i => by
      rw [q, Nat.testBit_or]
      exact (z3 x i).elim (fun i => let ⟨a, b, c, e⟩ := g.2 x i; ⟨a, b, c, by simp [e]⟩) fun i => let ⟨a, b, c, e⟩ := v2.2 x i; ⟨a, b, c, by simp [e]⟩⟩
    refine ⟨w, w1, ?_⟩
    have p : m ≤ t := UInt64.le_iff_toNat_le.2 (by omega)
    have e1 := UInt64.le_iff_toNat_le.1 e.1.1
    rw [UInt64.toNat_sub_of_le _ _ e.1.1] at w2; rw [UInt64.toNat_sub_of_le _ _ p] at w2 e1; omega
variable (hd : d < 64) (nj : ChainCircuits.NumInj o)
include nj in
theorem ok_read {s vs b n l m u} (c : RecursiveRows.Cx o P Hs box vs D) (i : okC o n l m u ∈ D) (h : Et o P Hs d alg r s vs D b (hc o (okC o n l m u))) : RecursiveSoundness.OkT o s d alg D n l m u := by
  obtain ⟨_, _, _, -, -, -, q⟩ | ⟨_, _, -, -, q⟩ | ⟨_ | _, _, _, -, -, q⟩ | ⟨-, ⟨n, l, m, a, q, p3⟩ | ⟨_, _, q, -⟩ | ⟨_, _, q, -⟩⟩ := h.read c i rfl <;> cases (Prod.mk.inj q).1
  simp only [okC, Prod.mk.injEq, cons.injEq, true_and, and_true] at q
  obtain ⟨rfl, rfl, -⟩ := nj.pk q.1; obtain ⟨-, rfl, rfl⟩ := q; exact p3
include hd nj
theorem core8_ok {s y} {w : RlCap W} (nc : NC o.H (zero o) D) (c : coreC o d alg w.g ⊆ D) (e : w.core o d alg s = some y) (h : w.g.on → ∀ x ∈ w.all, x.1.1 → RecursiveSoundness.OkT o s d alg D x.1.2.1 x.1.2.2 w.g.msg w.g.au) :
    RecursiveSoundness.OkT o s d alg D y.1 y.2 w.g.msg w.g.au := by
  simp only [RlCap.core, coreC, cons_subset, Option.ite_none_right_eq_some, Bool.and_eq_true, Option.bind_eq_some_iff, all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at c e
  obtain ⟨⟨⟨⟨-, e1⟩, e2⟩, e3⟩, z, e4, e5⟩ := e
  have pol : ∀ {t kr hv t' kr' hv'}, polC o d alg t kr hv ∈ D → polC o d alg t' kr' hv' ∈ D → hc o (polC o d alg t kr hv) = hc o (polC o d alg t' kr' hv') → t = t' ∧ kr = kr' := fun a b q => by
    have := (nc.args a b q).2; simp only [cons.injEq] at this; exact ⟨(nj.pk this.1).1, this.2.1⟩
  obtain ⟨t, kr, hv, u, a, b, k, f, g⟩ : RecursiveSoundness.OkT o s d alg D (if w.g.on then w.g.need else w.g.t) (if w.g.on then w.g.last else 0) w.g.msg w.g.au := by
    cases q : w.g.on
    · have := e1.resolve_left (by simp [q]); exact ⟨_, _, _, [], this.2, c.2.1, this.1, rfl, .nil, nofun⟩
    · exact h q _ (.head _) rfl
  obtain ⟨v, v1, v2⟩ := joins_ok _ _ _ u e4 (forall_mem_map.2 fun x m i => by
    have := (e2 x m).resolve_left (by simp [i])
    obtain ⟨t', kr', _, v, a', b', -, f', g'⟩ := h this.1 x (.tail _ m) i
    exact ⟨v, (pol b' c.2.1 (a'.symm.trans this.2)).1 ▸ f', (pol b' b (a'.symm.trans a)).2 ▸ g'⟩) g
  obtain i | i := e3
  · cases RecursiveSoundness.rows_idle _ _ _ i e5; exact ⟨t, kr, hv, v, a, b, k, f.trans v2, v1⟩
  cases (pol b c.2.1 (a.symm.trans i)).2
  obtain ⟨q, g, f'⟩ := RecursiveSoundness.rows_ok hd _ _ _ v e5 c.2.2 v1
  exact ⟨t, _, hv, q, a, b, k, (f.trans v2).trans f', g⟩
theorem nl_local {w : Gw W} {y l} (n : w.nul = true) (x : w.x = zero o) (t : Tied o l) (h : ∀ s : W → W → Bool, (∀ p ∈ l, s p.1.1 p.1.2) → core o s d alg w = some y) : Local o P Hs d alg r sg (nlV o d alg sg w y l) := by
  refine ⟨fun θ => ⟨nofun, fun _ _ _ => nofun⟩, fun D ⟨u, b, k⟩ nc s e p => ⟨[], Nat.zero_le _, nofun, fun θ vs D' f _ i cx _ => ?_⟩⟩
  simp only [nlV, StStep.own, StStep.root, cons_append, cons_subset, append_subset] at s e
  split at e
  · exact (nc.nz _ p.1 e.symm).elim
  cases (nc.args s.2.2.1 p.1 e).2
  rw [atom_eq nc ⟨_, s.2.1, rfl, fun g => by cases g <;> simp [Gw.out, okC, tg, tsn, tls]⟩ p.2.2.2]
  obtain ⟨t, kr, hv, u, a, b, p, e, g⟩ := core_ok (a := w.ca) (Sg := Signed o P Hs (sg θ) d alg D' r) (lk := no) (rr := no) cx hd nj (Subset.trans s.2.2.2.1 i) (h _ (tied nc t s.2.2.2.2 f)) fun _ => x ▸ .z
  refine .k (i s.2.1) (.head _) (.inl ⟨_, _, _, _, rfl, t, kr, hv, u, a, b, p, e, g.1, fun r n => ?_⟩)
  obtain ⟨p, q, x, y⟩ := g.2 r n
  refine ⟨p, q, x, ?_⟩
  split
  · rw [show (0 - 1 : U).toNat = 2 ^ 64 - 1 from rfl, Nat.testBit_two_pow_sub_one]; exact decide_eq_true (bit_lt y)
  · exact y
omit hd nj in
theorem pick {α β} {S : α → β → Prop} {T : β → Prop} : ∀ l : List α, (∀ a ∈ l, ∃ b, T b ∧ S a b) → ∃ m : List β, m.length = l.length ∧ (∀ b ∈ m, T b) ∧ ∀ a ∈ l, ∃ b ∈ m, S a b
  | [], _ => ⟨[], rfl, nofun, nofun⟩
  | a :: l, h => let ⟨b, p, q⟩ := h a (.head _); let ⟨m, i, j, k⟩ := pick l fun a m => h a (.tail _ m)
    ⟨b :: m, congrArg (· + 1) i, forall_mem_cons.2 ⟨p, j⟩, forall_mem_cons.2 ⟨⟨b, .head _, q⟩, fun a u => let ⟨c, v, w⟩ := k a u; ⟨c, .tail _ v, w⟩⟩⟩
/-- rl: the aim lies below the child's tree, or it is an S item signed here on at most 8 ok words below that tree -/
theorem rlCap_local {kid y l} {w : RlCap W} (hr : 2 ^ d ≤ r ∧ r < 2 ^ 64) (t : Tied o l) (h : ∀ s : W → W → Bool, (∀ p ∈ l, s p.1.1 p.1.2) → w.ok o P Hs d alg s kid y) : Local o P Hs d alg r sg (rlCapV o d alg sg kid w y l) := by
  have sub : ∀ s ∈ (StStep.r kid w.toRl y).base, s.calls o ⊆ (rlCapV o d alg sg kid w y l).calls := fun s m _ z => mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨s, m, z⟩))
  refine ⟨fun θ => ⟨sub, fun _ _ _ m => by simp [rlCapV, StStep.base] at m⟩, fun D ⟨u, b, c⟩ nc s e p => ?_⟩
  have k := h (fun _ _ => true) fun _ _ => rfl
  have s0 := Subset.trans (sub _ (.head _)) s
  have s1 := fun (x : Lf W) m e => Subset.trans (sub (.s x.y x.w) (.tail _ (mem_map_of_mem (f := fun x : Lf W => Step.s x.y x.w) (mem_filter.2 ⟨m, e⟩)))) s
  simp only [rlCapV, StStep.calls, StStep.own, StStep.root, RlCap.ok, Bool.and_eq_true, beq_iff_eq, cons_append, cons_subset, append_subset, all_eq_true] at k s e
  obtain ⟨⟨⟨⟨⟨⟨⟨k1, k2, k2'⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩ := k; obtain ⟨-, q2, ⟨⟨⟨⟨⟨⟨q3, q4⟩, q5⟩, q6⟩, q7⟩, q8⟩, -⟩, q9, q10, q11⟩ := s
  cases (nc.args q2 p.1 e).2
  by_cases z : Below o D (hc o c) w.t
  · obtain ⟨x, y1, y2, y3, y4⟩ := via (Hs := Hs) nc s0 k1 p.2.1 p.2.2.1 (k2 ▸ z)
    exact ⟨[x], by simp [wt, y1], forall_mem_singleton.2 ⟨y2 ▸ .head _, y3⟩, fun θ vs D' _ i _ cx t => (k2' ▸ y4 vs D' _ _ (i (.head _)) cx (y1 ▸ t x (.head _)) : RecursiveSoundness.El o P vs D' _ _ w.x _)⟩
  have cl := off nc p.atom
  obtain ⟨x, m, xe, xb⟩ : ∃ x ∈ w.lv, x.e = true ∧ Below o D (hc o c) (x.it o) := Classical.byContradiction fun n =>
    tree_im cl _ _ _ _ (imp_map _ fun x m g => by
      unfold Lf.out; split
      · have i := fun b => n ⟨x, m, ‹_›, b⟩; exact Q_ite (Q := fun t => ¬ Below o D (hc o c) t) i (cl.up false g i (q8 (mem_flatMap.2 ⟨_, m, .head _⟩)))
      · exact g) q6 q7 (k7 ▸ slot_q cl k4 q4 z :) p.2.2.2
  have xm : x.m = false := by simpa using (k8 x m).1.1
  rw [Lf.it, xm] at xb
  have dc := s1 x m xe (.tail _ (.head _))
  have ec := atom_eq nc ⟨dsC o x.y, dc, rfl, fun g => by cases g <;> simp [dsC, tg, DomainTagNumber.DS, tsn, tls]⟩ xb
  cases nc.inj _ p.2.1 _ dc ec
  have k6' := k6
  simp only [RlCap.core, Option.ite_none_right_eq_some, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at k6'
  obtain ⟨⟨⟨⟨⟨⟨j1, j2⟩, j3⟩, -⟩, -⟩, -⟩, -⟩ := k6'
  obtain ⟨as, a1, a2, a3⟩ := pick (T := fun b : Am W => wt b = 1 ∧ b.top o = kid ∧ Shown o D b) (S := fun z b => b.2.2 = w.okc o z ∧ ∀ vs D' Sg X, lif (kid, w.w) ∈ vs → RecursiveRows.Cx o P Hs box vs D' →
      RecursiveSoundness.El o P vs D' Sg X b.2.1 (hc o (w.okc o z)) → RecursiveSoundness.El o P vs D' Sg X w.w.x (hc o (w.okc o z))) (w.all.filter fun z => w.g.on && z.1.1) fun z i => by
    obtain ⟨i, j⟩ := mem_filter.1 i; obtain ⟨on, j⟩ := Bool.and_eq_true_iff.1 j
    have g : ∀ g, (w.okc o z).1 ≠ tg g := fun g => by cases g <;> simp [RlCap.okc, okC, tg, tsn, tls]
    have n := q10 (mem_map_of_mem i); have cl := off nc ⟨_, n, rfl, g⟩
    obtain ⟨b, y1, y2, y3, y4⟩ := via (Hs := Hs) nc s0 k1 n g (k2 ▸ Classical.byContradiction fun f => tree_z cl 8 _ _ (by simp [RlCap.oks, RlCap.all, j3]) q9 j2
      (j1.resolve_left (by simp [on]) ▸ k5 ▸ slot_q cl k3 q3 f) _ (mem_map_of_mem i) (by rw [ite_eq_left j]; exact .refl))
    exact ⟨b, ⟨by simp +decide [wt, y1, RlCap.okc, okC], y2, y3⟩, y1, y4⟩
  refine ⟨as, ?_, fun b i => ⟨(a2 b i).2.1 ▸ .head _, (a2 b i).2.2⟩, fun θ vs D' f i j cx tr => ?_⟩
  · rw [map_congr_left (g := fun _ => 1) fun b i => (a2 b i).1]
    have := length_filter_le (fun z : (Bool × U × U) × W => w.g.on && z.1.1) w.all
    simp [map_const', wt, RlCap.all, j3, a1] at this ⊢; omega
  have k := h _ (tied nc t q11 f)
  simp only [RlCap.ok, Bool.and_eq_true, beq_iff_eq] at k
  have g := core8_ok hd nj cx.nc (Subset.trans q5 j) k.1.1.2 fun on z u v => by
    obtain ⟨b, b1, b2, b3⟩ := a3 z (mem_filter.2 ⟨u, by simp [on, v]⟩)
    exact ok_read nj cx (j (q10 (mem_map_of_mem u))) (b3 vs D' _ _ (i (.head _)) cx (b2 ▸ tr b b1))
  have q := (k8 x m).2; simp only [xe, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at q
  obtain ⟨_, u, v⟩ := okt_signed hd (q.1.1 ▸ g) (k8 x m).1.2 q.1.2 q.2
  exact .s (i (.tail _ (mem_map_of_mem (f := fun x : Lf W => Step.s x.y x.w) (mem_filter.2 ⟨m, xe⟩)))) (v r (Nat.le_trans u hr.1) hr.2)
end LedgerRules.RecursiveRows.CappedTexts
#print axioms LedgerRules.RecursiveRows.CappedTexts.re_local
#print axioms LedgerRules.RecursiveRows.CappedTexts.nl_local
#print axioms LedgerRules.RecursiveRows.CappedTexts.rlCap_local
