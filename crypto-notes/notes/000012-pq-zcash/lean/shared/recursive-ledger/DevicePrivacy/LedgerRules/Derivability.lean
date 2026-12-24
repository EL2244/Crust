import DevicePrivacy.LedgerRules.StateSize
import LedgerRules.LiveHist
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Derivability. Q is any set of words closed under hashing and numbers (what a party can write). -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace DevicePrivacy.LedgerRules.ChainCircuits
open List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Q : W → Prop}

@[simp] abbrev AllQ (Q : W → Prop) (l : List W) : Prop := ∀ x ∈ l, Q x
@[simp] abbrev PathQ (Q : W → Prop) (p : Path W Bool) : Prop := ∀ s ∈ p, Q s.2
@[simp] abbrev FrQ (Q : W → Prop) (f : Fr W) : Prop := ∀ x, some x ∈ f → Q x
abbrev ViewQ (Q : W → Prop) (vs : List (View W)) : Prop := ∀ g ∈ acts vs, Q g.2.1 ∧ Q g.2.2
abbrev RowsQ (Q : W → Prop) (rs : Rows W) : Prop := ∀ r ∈ rs, AllQ Q r.ws ∧ PathQ Q r.path
structure Closed (o : Ops W) (Q : W → Prop) : Prop where
  H : ∀ t xs, AllQ Q xs → Q (o.H t xs)
  num : ∀ k, Q (o.num k)

theorem upF_take (f : W → W → W) (z) (xs : List W) (i) (h : i ≤ xs.length) :
    AppendTrees.upF f (xs.take i) = (AppendTrees.up f z xs).take (i / 2) := by
  match xs, i with
  | _, 0 => simp [AppendTrees.upF]
  | [], _ + 1 => simp at h
  | _ :: _, 1 => simp [AppendTrees.upF]
  | [_], _ + 2 => simp at h
  | a :: b :: r, i + 2 =>
    rw [show (i + 2) / 2 = i / 2 + 1 by omega]
    simp only [take_succ_cons, AppendTrees.upF, AppendTrees.up, upF_take f z r i (by simpa using h)]
/-- the left siblings of position i are the frontier of the first i leaves -/
theorem left_iff (t d) (xs : List W) (i) (h : i ≤ xs.length) :
    (∀ s ∈ AppendTrees.path (nd o t) (zero o) d xs i, s.1 = true → Q s.2) ↔ FrQ Q (frOf o t d (xs.take i)) := by
  induction d generalizing xs i with
  | zero => simp [AppendTrees.path, eq_nil_of_length_eq_zero (frOf_length o t 0 _)]
  | succ d ih =>
    rw [AppendTrees.path, forall_mem_cons, ih _ _ (by simp; omega), frOf_succ, upF_take _ (zero o) _ _ h, AppendTrees.odd_eq, length_take,
      Nat.min_eq_left h]
    simp only [FrQ, mem_cons, or_imp, forall_and]
    refine and_congr_left fun _ => ?_
    by_cases c : i % 2 = 1
    · have l : i - 1 < xs.length := by omega
      simp [c, AppendTrees.sib, getElem?_take, show i - 1 < i by omega, getElem?_eq_getElem l]
    · simp [c]

/-- the frontier at the last multiple of 2^k is part of the frontier -/
theorem fr_floor (t k d) (xs : List W) (m) (h : m ≤ xs.length) (f : FrQ Q (frOf o t d (xs.take m))) :
    FrQ Q (frOf o t d (xs.take (m / 2 ^ k * 2 ^ k))) := by
  induction k generalizing d xs m with
  | zero => simpa using f
  | succ k ih => cases d with
    | zero => simp [eq_nil_of_length_eq_zero (frOf_length o t 0 _)]
    | succ d =>
      have l := Nat.div_mul_le_self m (2 ^ (k + 1))
      have e : m / 2 ^ (k + 1) * 2 ^ (k + 1) = 2 * (m / 2 / 2 ^ k * 2 ^ k) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ', Nat.mul_left_comm]
      rw [frOf_succ, upF_take _ (zero o) _ _ (by omega)] at f ⊢
      rw [AppendTrees.odd_eq, if_neg (by simp; omega), e, Nat.mul_div_cancel_left _ (by omega)]
      intro x q; rcases mem_cons.1 q with q | q; cases q
      exact ih d _ _ (by simp; omega) (fun x q => f x (.tail _ q)) x q

namespace Closed
variable (c : Closed o Q)
include c
theorem pk (a b d e) : Q ((val o).pk a b d e) := c.num _
theorem n2 (a b) : Q ((val o).n2 a b) := c.num _
theorem n (a) : Q ((val o).n a) := c.num _
theorem zero : Q (zero o) := c.num _
theorem h1 {t a} (x : Q a) : Q (o.H t [a]) := c.H _ _ (by simpa using x)
theorem h2 {t a b} (x : Q a) (y : Q b) : Q (o.H t [a, b]) := c.H _ _ (by simp [x, y])
theorem h3 {t a b d} (x : Q a) (y : Q b) (z : Q d) : Q (o.H t [a, b, d]) := c.H _ _ (by simp [x, y, z])
theorem h4 {t a b d e} (x : Q a) (y : Q b) (z : Q d) (v : Q e) : Q (o.H t [a, b, d, e]) := c.H _ _ (by simp [x, y, z, v])
theorem u {k x} (h : Q x) : Q (u (val o) P k x) := by unfold ChainCircuits.u; split; exact c.zero; exact h
theorem getD {l : List W} (h : AllQ Q l) (i) : Q (l.getD i (ChainCircuits.zero o)) := by
  rw [getD_eq_getElem?_getD]; cases e : l[i]? with
  | none => exact c.zero
  | some x => exact h x (mem_of_getElem? e)
theorem root (t d) {xs : List W} (h : AllQ Q xs) : Q (root o t d xs) := by
  induction d generalizing xs with
  | zero => cases xs with | nil => exact c.zero | cons a r => exact h a (.head _)
  | succ d ih => cases xs with
    | nil => exact c.zero
    | cons a r => exact c.h2 (ih fun x m => h x (mem_of_mem_take m)) (ih fun x m => h x (mem_of_mem_drop m))
theorem pathOf (t d) {xs : List W} (h : AllQ Q xs) (i) : PathQ Q (pathOf o t d xs i) := by
  induction d generalizing xs i with
  | zero => simp [ChainCircuits.pathOf]
  | succ d ih =>
    have a := fun x (m : x ∈ xs.take (2 ^ d)) => h x (mem_of_mem_take m)
    have b := fun x (m : x ∈ xs.drop (2 ^ d)) => h x (mem_of_mem_drop m)
    unfold ChainCircuits.pathOf; split
    · exact forall_mem_append.2 ⟨ih a _, by simpa using c.root t d b⟩
    · exact forall_mem_append.2 ⟨ih b _, by simpa using c.root t d a⟩
theorem push (t) {f : Fr W} {x} (h : FrQ Q f) (g : Q x) : FrQ Q (f.push o t x) := by
  induction f generalizing x with
  | nil => exact h
  | cons a r ih => cases a with
    | none => intro y m; rcases mem_cons.1 m with e | m; cases e; exact g; exact h y (.tail _ m)
    | some l =>
      intro y m; rcases mem_cons.1 m with e | m; cases e
      exact ih (fun y m => h y (.tail _ m)) (c.h2 (h l (.head _)) g) y m
theorem frOf_app (t d) {xs ys : List W} (h : FrQ Q (frOf o t d xs)) (g : AllQ Q ys) : FrQ Q (frOf o t d (xs ++ ys)) := by
  induction ys generalizing xs with
  | nil => simpa using h
  | cons y r ih =>
    rw [append_cons]; exact ih (by rw [frOf_snoc]; exact c.push t h (g y (.head _))) fun x m => g x (.tail _ m)
theorem frOf (t d) {xs : List W} (g : AllQ Q xs) : FrQ Q (frOf o t d xs) :=
  c.frOf_app t d (xs := []) (by simp [ChainCircuits.frOf, Fr.new]) g
theorem froot (t) {f : Fr W} (h : FrQ Q f) : Q (f.root o t) := by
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
theorem up (t) {xs : List W} (h : AllQ Q xs) : AllQ Q (AppendTrees.up (nd o t) (ChainCircuits.zero o) xs) := by
  match xs with
  | [] => simp [AppendTrees.up]
  | [a] => simpa [AppendTrees.up] using c.h2 (t := t) (h a (.head _)) c.zero
  | a :: b :: r =>
    exact forall_mem_cons.2 ⟨c.h2 (h a (.head _)) (h b (.tail _ (.head _))), up t fun x m => h x (.tail _ (.tail _ m))⟩
/-- a path is its left siblings and what the later leaves give -/
theorem right (t d) {xs : List W} {i} (l : ∀ s ∈ AppendTrees.path (nd o t) (ChainCircuits.zero o) d xs i, s.1 = true → Q s.2)
    (r : AllQ Q (xs.drop (i + 1))) : PathQ Q (AppendTrees.path (nd o t) (ChainCircuits.zero o) d xs i) := by
  induction d generalizing xs i with
  | zero => simp [AppendTrees.path]
  | succ d ih =>
    rw [AppendTrees.path] at l ⊢
    refine forall_mem_cons.2 ⟨?_, ih (fun s m => l s (.tail _ m)) ?_⟩
    · by_cases k : i % 2 = 1
      · exact l _ (.head _) (by simp [k])
      · simpa [AppendTrees.sib, k, getD_drop] using c.getD r 0
    · rw [← AppendTrees.up_drop]
      exact c.up t fun x m => r x (by
        rw [show 2 * (i / 2 + 1) = i + 1 + (2 * (i / 2 + 1) - (i + 1)) by omega, ← drop_drop] at m; exact mem_of_mem_drop m)
/-- from the frontier after m leaves and the leaves since: every later root and every later path -/
theorem since (t d) {xs : List W} {m} (f : FrQ Q (ChainCircuits.frOf o t d (xs.take m))) (r : AllQ Q (xs.drop m)) {n} (l : m ≤ n) (k : n < 2 ^ d) :
    Q (ChainCircuits.root o t d (xs.take n)) ∧ (n ≤ xs.length → PathQ Q (ChainCircuits.pathOf o t d xs n)) := by
  have g : FrQ Q (ChainCircuits.frOf o t d (xs.take n)) := by
    rw [show n = m + (n - m) by omega, take_add]; exact c.frOf_app t d f fun x q => r x (mem_of_mem_take q)
  refine ⟨by rw [← frOf_root _ _ _ _ (by simp; omega)]; exact c.froot t g, fun h => ?_⟩
  rw [pathOf_eq _ _ _ _ _ k]
  exact c.right t d ((left_iff t d xs n h).2 g) fun x q => r x (by
    rw [show n + 1 = m + (n + 1 - m) by omega, ← drop_drop] at q; exact mem_of_mem_drop q)
theorem anc {e rt hr sp} (a : Q rt) (b : Q hr) (d : Q sp) : Q (ancOf (val o) P e rt hr sp) := c.h4 (c.n _) a b d
end Closed

variable (o P Hs) in
/-- what the history slot owes to derivability -/
structure PubLaw : Prop where
  nf : ∀ {Q}, Closed o Q → ∀ {mk} j, Q mk → Q (Hs.Nf (val o) mk j)
  root : ∀ {Q}, Closed o Q → ∀ {s}, AllQ Q (Hs.doc s).words → Q (Hs.root o s)
  state : ∀ {Q}, Closed o Q → ∀ {vs s}, Run o P Hs vs s → ViewQ Q vs → AllQ Q (Hs.doc s).words
  /-- one history root an index -/
  same : ∀ {s t v s'}, Hs.step o s t v = .ok s' → P.x (t + 1) = P.x t → Hs.root o s' = Hs.root o s
  build : ∀ {Q}, Closed o Q → ∀ {vs ps rows}, ViewQ Q vs → (∀ p ∈ ps, p.1 = true → Q p.2.1) →
    Hs.build o vs ps = some rows → RowsQ Q rows
  store : ∀ {Q}, Closed o Q → ∀ {vs}, ViewQ Q vs → ∀ y ∈ Hs.store o vs, AllQ Q y.2
  pub : ∀ {Q}, Closed o Q → ∀ {vs}, ViewQ Q vs → ∀ j, AllQ Q (Hs.pub o vs j)

theorem words_list (l : List (Doc W)) : (Doc.list l).words = l.flatMap Doc.words := by
  induction l <;> simp [Doc.list, Doc.words, *]
theorem words_ws (l : List W) : (Doc.ws l).words = l := by
  rw [Doc.ws, words_list]; induction l <;> simp [Doc.words, *]
theorem words_fr {f : Fr W} : AllQ Q f.doc.words ↔ FrQ Q f := by
  simp only [Fr.doc, words_list, AllQ, FrQ, mem_flatMap, mem_map]
  exact ⟨fun h x m => h x ⟨_, ⟨_, m, rfl⟩, by simp [words_ws]⟩, fun h x ⟨_, ⟨a, m, e⟩, q⟩ => by
    subst e; rw [words_ws] at q; exact h x (Option.mem_toList.1 q ▸ m)⟩
theorem stQ_iff {X} {f : X → Doc W} {s : St W X} : AllQ Q (dSt f s).words ↔
    FrQ Q s.fr ∧ FrQ Q s.spf ∧ (∀ y ∈ s.ancs, Q y.2) ∧ AllQ Q (f s.hs).words ∧ AllQ Q s.last := by
  simp only [dSt, dl, words_list, flatMap_cons, flatMap_nil, words_ws, forall_mem_append, ← words_fr, append_nil, Doc.words,
    nil_append, flatMap_map, AllQ, flatMap_singleton', ← map_eq_flatMap, forall_mem_map]
theorem getDQ {ls : List (List W)} (h : ∀ l ∈ ls, AllQ Q l) (i) : AllQ Q (ls.getD i []) := by
  rw [getD_eq_getElem?_getD]; cases q : ls[i]? with
  | none => simp
  | some l => exact h l (mem_of_getElem? q)
theorem ViewQ.take {vs : List (View W)} (h : ViewQ Q vs) (n) : ViewQ Q (vs.take n) := fun g m =>
  let ⟨v, mv, q⟩ := mem_flatMap.1 m; h g (mem_flatMap.2 ⟨v, mem_of_mem_take mv, q⟩)

section
variable {two : Bool} {K : Nat} (c : Closed o Q)
include c
omit c in
theorem setQ {vs : List (View W)} (h : ViewQ Q vs) (w) : AllQ Q (setOf P two vs w) := fun y m => by
  obtain ⟨⟨v, t⟩, mv, m⟩ := mem_flatMap.1 (mem_reverse.1 m)
  obtain ⟨g, mg, e⟩ := mem_filterMap.1 m
  have := h g (mem_flatMap.2 ⟨v, fst_mem_of_mem_zipIdx mv, mg⟩)
  (repeat' split at e) <;> cases e <;> simp [this]
theorem gapsQ {l : List W} (h : AllQ Q l) : ∀ g ∈ gaps o (sortW o l), Q g.1 ∧ Q g.2 := fun g m =>
  have s := fun x q => h x ((sortW_perm o l).subset q)
  ⟨(mem_cons.1 (of_mem_zip m).1).elim (· ▸ c.zero) (s _), (mem_append.1 (of_mem_zip m).2).elim (s _) (mem_singleton.1 · ▸ c.zero)⟩
theorem leavesQ {l : List W} (h : AllQ Q l) : AllQ Q (gapLeaves o l) :=
  forall_mem_map.2 fun g m => c.h2 (gapsQ c h g m).1 (gapsQ c h g m).2
theorem rootsQ {fs : List (List W)} (h : ∀ l ∈ fs, AllQ Q l) : AllQ Q (fs.map (fileRoot o P)) :=
  forall_mem_map.2 fun l m => c.root _ _ (leavesQ c (h l m))
theorem idleQ : AllQ Q (idleRow o P).ws ∧ PathQ Q (idleRow o P).path :=
  ⟨by simp [idleRow, c.zero], fun s m => (eq_of_mem_replicate m) ▸ c.zero⟩
omit c in
theorem winQ {s : Win W} : AllQ Q ((hGap P two K).doc s).words ↔
    (AllQ Q s.s0 ∧ AllQ Q s.s1 ∧ AllQ Q s.s2) ∧ FrQ Q s.shut ∧ FrQ Q s.cur := by
  simp only [hGap, words_list, flatMap_cons, flatMap_nil, words_ws, forall_mem_append, ← words_fr, append_nil, and_assoc]
omit c in
theorem fileQ {t} {l : List (Nat × W × W)} {s s' : Win W} (e : l.foldlM (Win.file P two t) s = .ok s')
    (h : ∀ g ∈ l, Q g.2.1 ∧ Q g.2.2) (a : AllQ Q ((hGap P two K).doc s).words) : AllQ Q ((hGap P two K).doc s').words := by
  induction l generalizing s with
  | nil => cases e; exact a
  | cons g r ih =>
    rw [foldlM_cons] at e
    obtain ⟨s1, e1, e⟩ := bind_ok.1 e
    refine ih e (fun g m => h g (.tail _ m)) ?_
    have g := h g (.head _); rw [winQ] at a ⊢
    unfold Win.file at e1
    split at e1 <;> obtain ⟨_, _, e1⟩ := bind_ok.1 e1 <;> obtain ⟨_, _, e1⟩ := bind_ok.1 e1 <;> cases e1 <;>
      refine ⟨?_, a.2⟩ <;> cases two <;> simp only [forall_mem_cons, g, true_and, ite_true, Bool.false_eq_true, ite_false] <;> exact a.1
end
theorem mapM_mem {α β} {f : α → Option β} {l : List α} {r} (h : l.mapM f = some r) : ∀ b ∈ r, ∃ a ∈ l, f a = some b := by
  induction l generalizing r with
  | nil => cases h; simp
  | cons a l ih =>
    simp only [mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, e, r, h, rfl⟩ := h
    exact forall_mem_cons.2 ⟨⟨a, .head _, e⟩, fun b m => let ⟨a, ma, e⟩ := ih h b m; ⟨a, .tail _ ma, e⟩⟩
theorem hGap_pub (two K) : PubLaw o P (hGap P two K) where
  nf c _ _ h := c.h3 h c.zero (c.n _)
  root c s h := c.froot _ (winQ.1 h).2.2
  state c vs s r h := by
    induction r with
    | nil => exact winQ.2 (by simp [hGap, Fr.new])
    | snoc _ _ e ih =>
      simp only [ViewQ, acts, flatMap_append, forall_mem_append, flatMap_cons, flatMap_nil, append_nil] at h
      obtain ⟨s1, e1, e⟩ := bind_ok.1 e
      obtain ⟨⟨a0, a1, a2⟩, a3, a4⟩ := winQ.1 (fileQ e1 h.2 (ih h.1))
      have p0 := c.push DomainTagNumber.hn a3 (c.root DomainTagNumber.hn P.dF (leavesQ c a0))
      have p1 := c.push DomainTagNumber.hn a3 (c.root DomainTagNumber.hn P.dF (leavesQ c a1))
      cases e
      refine winQ.2 ?_
      split <;> refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> (repeat' split) <;> first | assumption | simp
  same := fun {s : Win W} {t v _} e0 x => by
    obtain ⟨s1, e1, e⟩ := bind_ok.1 e0
    have q : P.turn t = false := by have := (P.x_turn t).1; cases q : P.turn t; rfl; simp [q] at this; omega
    have k : s1.cur = s.cur := by
      clear e e0; generalize v.pairs = l at e1
      induction l generalizing s with
      | nil => cases e1; rfl
      | cons g r ih =>
        rw [foldlM_cons] at e1
        obtain ⟨s2, e2, e1⟩ := bind_ok.1 e1
        rw [ih e1]; unfold Win.file at e2
        split at e2 <;> obtain ⟨_, _, e2⟩ := bind_ok.1 e2 <;> obtain ⟨_, _, e2⟩ := bind_ok.1 e2 <;> cases e2 <;> rfl
    cases e
    show Fr.root o _ (Win.cur (ite _ _ _)) = Fr.root o _ s.cur
    split <;> simp [q, k]
  build c vs ps rows h k e := by
    obtain ⟨rs, e1, _, rfl⟩ := (gapBuild_iff o P two).1 (hGap_build o P two K vs ps ▸ e)
    have fs := forall_mem_map.2 fun w (_ : w ∈ range (P.x vs.length - two.toNat)) => setQ (P := P) (two := two) h w
    refine forall_mem_append.2 ⟨fun r m => ?_, fun r m => eq_of_mem_replicate m ▸ idleQ c⟩
    obtain ⟨a, ma, e2⟩ := mapM_mem e1 r m
    obtain ⟨j, g, _, e3, rfl⟩ := (gapRead_iff o P two).1 e2
    have l := getDQ fs a.2.2
    have := gapsQ c l g (mem_of_getElem? e3)
    exact ⟨by simpa [rowAt, this] using k _ (mem_asks two ma).1 rfl,
      forall_mem_append.2 ⟨c.pathOf _ _ (leavesQ c l) _, c.pathOf _ _ (rootsQ c fs) _⟩⟩
  pub c vs h j := by
    simp only [hGap]; split
    · exact forall_mem_singleton.2 (c.root _ _ (leavesQ c (setQ h _)))
    · simp
  store c vs h y m := by
    have fs := forall_mem_map.2 fun w (_ : w ∈ range (P.x vs.length - two.toNat)) => setQ (P := P) (two := two) h w
    obtain ⟨⟨l, w⟩, ml, m⟩ := mem_flatMap.1 m
    obtain ⟨⟨g, j⟩, mg, rfl⟩ := mem_map.1 m
    have l := fs l (fst_mem_of_mem_zipIdx ml)
    have := gapsQ c l g (fst_mem_of_mem_zipIdx mg)
    exact forall_mem_cons.2 ⟨this.1, forall_mem_cons.2 ⟨this.2, forall_mem_map.2
      (forall_mem_append.2 ⟨c.pathOf _ _ (leavesQ c l) _, c.pathOf _ _ (rootsQ c fs) _⟩)⟩⟩

/-! Archives. -/
abbrev AncQ (Q : W → Prop) (an : Anc W) : Prop := Q an.rt ∧ Q an.hr ∧ Q an.sp
abbrev LiftQ (Q : W → Prop) (l : LWit W U Bool) : Prop := AllQ Q [l.low, l.rt, l.hr, l.sp] ∧ PathQ Q l.path
variable {a : Arch W (Hs.S W)} (c : Closed o Q) (pl : PubLaw o P Hs) (h : ArchOk o P Hs a)
include c
theorem Closed.word {an : Anc W} (k : AncQ Q an) : Q (an.word o P) := c.anc k.1 k.2.1 k.2.2
theorem Closed.spW {as n} (x : Q (ChainCircuits.root o DomainTagNumber.sp (P.lgE + 1) (oldOf o P as n))) (y : AllQ Q (spOf o P as n)) : Q (spW o P as n) := by
  unfold ChainCircuits.spW; split; exact c.zero; exact c.h2 x (c.root _ _ y)
/-- what a lift is made of -/
theorem Closed.lift {n0 n l an} (g : a.lift o P n0 n = some l) (e : a.ancs[n]? = some an) (k : AncQ Q an)
    (x : Q (ChainCircuits.root o DomainTagNumber.sp (P.lgE + 1) (oldOf o P a.ancs n))) (y : AllQ Q (spOf o P a.ancs n))
    (z : P.x n0 + 1 = P.x n → AllQ Q (oldOf o P a.ancs n)) : LiftQ Q l := by
  unfold Arch.lift at g
  by_cases q : P.x n0 = P.x n <;> simp only [e, q, ite_true, ite_false, bind, Option.bind_some, Option.bind_eq_some_iff, pure,
    Option.some.injEq] at g <;> obtain ⟨i, f, b, e', rfl⟩ := g <;> have m := mem_of_getElem? e'
  · exact ⟨by simpa [k] using y _ (mem_map_of_mem m), forall_mem_append.2 ⟨c.pathOf _ _ y _, forall_mem_singleton.2 x⟩⟩
  · obtain ⟨_, pi, _⟩ := findIdx?_eq_some_iff_getElem.1 f
    rw [(List.getElem?_eq_some_iff.1 e').2] at pi
    have z := z (of_decide_eq_true pi ▸ of_decide_eq_true (mem_filter.1 m).2)
    exact ⟨by simpa [k] using z _ (mem_map_of_mem m), forall_mem_append.2 ⟨c.pathOf _ _ z _, forall_mem_singleton.2 (c.root _ _ y)⟩⟩
include h
omit c in
theorem ArchOk.find_eq {n x p} (e : a.find o P n x = some p) : ∃ i < n, i < a.leaves.length ∧ a.leaves.findIdx (·.contains x) = i ∧
    p = pathOf o DomainTagNumber.nd P.dI (a.leaves.getD i []) ((a.leaves.getD i []).idxOf x) ++
      pathOf o DomainTagNumber.nd P.dH ((a.leaves.take n).map (ChainCircuits.root o DomainTagNumber.nd P.dI)) i := by
  simp only [Arch.find, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at e
  obtain ⟨i, f, rfl⟩ := e
  obtain ⟨l, p, q⟩ := findIdx?_eq_some_iff_getElem.1 f
  have l' : i < n ∧ i < a.leaves.length := by simpa [Nat.lt_min] using l
  refine ⟨i, l'.1, l'.2, (findIdx_eq l'.2).2 ⟨by simpa using p, fun j lj => by simpa using q j lj⟩, by rw [map_take, h.root, map_take]⟩
section
variable (lv : ∀ l ∈ a.leaves, AllQ Q l) (vw : ViewQ Q a.views)
include lv
theorem ArchOk.findQ {n x p} (e : a.find o P n x = some p) : PathQ Q p := by
  obtain ⟨i, _, _, _, rfl⟩ := h.find_eq e
  exact forall_mem_append.2 ⟨c.pathOf _ _ (getDQ lv i) _,
    c.pathOf _ _ (forall_mem_map.2 fun l m => c.root _ _ (lv l (mem_of_mem_take m))) _⟩
include pl vw
/-- From the words of all blocks: every anchor, -/
theorem ArchOk.ancQ (n : Nat) : ∀ an, a.ancs[n]? = some an → AncQ Q an := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro an e
    obtain ⟨_, e1, ⟨sn, r, e2⟩, e3⟩ := h.spec.anc.opn n an e
    have k : ∀ w, w ∈ oldOf o P a.ancs n ∨ w ∈ spOf o P a.ancs n → Q w := fun w m =>
      let ⟨n', l, an', e', q⟩ := mem_sp h.spec.anc m; q ▸ c.word (ih n' l an' e')
    refine ⟨e1 ▸ c.root _ _ ?_, e2 ▸ pl.root c (pl.state c r (vw.take n)),
      e3 ▸ c.spW (c.root _ _ fun w m => k w (.inl m)) fun w m => k w (.inr m)⟩
    rw [map_take, h.root]; exact fun x m => forall_mem_map.2 (fun l m => c.root _ _ (lv l m)) x (mem_of_mem_take m)
theorem ArchOk.wordQ {y} (m : y ∈ a.ancs) : Q (y.word o P) := c.word (h.ancQ c pl lv vw _ y (h.spec.anc.idx m))
/-- every lift, -/
theorem ArchOk.liftQ {n0 n l} (g : a.lift o P n0 n = some l) : LiftQ Q l := by
  obtain ⟨an, e, _⟩ := Option.bind_eq_some_iff.1 g
  have k : AllQ Q (oldOf o P a.ancs n) := forall_mem_map.2 fun y m => h.wordQ c pl lv vw (mem_filter.1 m).1
  exact c.lift g e (h.ancQ c pl lv vw n an e) (c.root _ _ k)
    (forall_mem_map.2 fun y m => h.wordQ c pl lv vw (mem_of_mem_take (mem_filter.1 m).1)) fun _ => k
/-- and the state. -/
theorem ArchOk.stQ : AllQ Q (dSt Hs.doc a.st).words := by
  have r : AllQ Q (a.views.map (·.root)) := h.root ▸ forall_mem_map.2 fun l m => c.root _ _ (lv l m)
  have k : ∀ p, AllQ Q ((a.ancs.filter p).map (·.word o P)) := fun _ =>
    forall_mem_map.2 fun y m => h.wordQ c pl lv vw (mem_filter.1 m).1
  refine stQ_iff.2 ⟨h.spec.fr ▸ c.frOf _ _ r, fun x m => ?_, fun y m => ?_, pl.state c h.spec.run vw, ?_⟩
  · rw [h.spec.spf] at m
    exact (mem_append.1 m).elim (c.frOf _ _ (k _) x) fun m => Option.some.inj (mem_singleton.1 m) ▸ c.root _ _ (k _)
  · obtain ⟨⟨an, e, q⟩, _⟩ := h.spec.known.1 m; exact q ▸ h.wordQ c pl lv vw (mem_of_getElem? e)
  · rw [h.spec.last]; split; simp
    refine forall_mem_append.2 ⟨fun x m => c.frOf DomainTagNumber.nd P.dH (fun y q => r y ?_) x (by simpa using m), fun x m => ?_⟩
    · exact mem_of_mem_take q
    · obtain ⟨an, e, q⟩ := mem_flatMap.1 m
      exact forall_mem_cons.2 ⟨(h.ancQ c pl lv vw _ an (Option.mem_toList.1 e)).2.1, forall_mem_singleton.2 (c.root _ _ (k _))⟩ x q
end

/-! What a pruned node can write: it holds the state and the leaves since the first block of epoch x, x the tip's index. -/
omit c in
theorem ArchOk.hr_same (pl : PubLaw o P Hs) {n n' an an'} (e : a.ancs[n]? = some an) (e' : a.ancs[n']? = some an')
    (l : n ≤ n') (x : P.x n = P.x n') : an.hr = an'.hr := by
  induction l generalizing an' with
  | refl => rw [Option.some.inj (e.symm.trans e')]
  | @step m l ih =>
    have le := h.spec.anc.le e'; have := h.spec.anc.len
    have em := getElem?_eq_getElem (show m < a.ancs.length by omega)
    have x1 := P.x_mono l; have x2 := P.x_mono (Nat.le_succ m)
    obtain ⟨_, _, ⟨s1, r1, q1⟩, _⟩ := h.spec.anc.opn _ _ em
    obtain ⟨_, _, ⟨s2, r2, q2⟩, _⟩ := h.spec.anc.opn _ _ e'
    rw [ih em (by omega), q1, q2]
    generalize g : take m.succ a.views = vs at r2
    cases r2 with
    | nil => have := congrArg length g; rw [length_take, length_nil] at this; omega
    | @snoc vs _ _ _ r _ st =>
      have ln : vs.length = m := by have := congrArg length g; simp at this; omega
      have : take m a.views = vs := by
        rw [← take_left' (l₂ := _) ln, ← g, take_take, Nat.min_eq_left (Nat.le_succ m)]
      rw [r1.det r this]; exact (pl.same st (by rw [ln]; exact Nat.le_antisymm (x ▸ x1) x2)).symm
variable (hP : P.Ok) (law : Sound o P Hs) (st : AllQ Q (dSt Hs.doc a.st).words)
  (rc : ∀ l ∈ a.leaves.drop (P.x a.views.length * P.E), AllQ Q l)
include hP st
omit c in
theorem ArchOk.seamQ : FrQ Q (frOf o DomainTagNumber.nd P.dH ((a.views.map (·.root)).take (P.x a.views.length * P.E))) := by
  have k := (stQ_iff.1 st).2.2.2.2
  rw [h.spec.last, h.spec.n] at k; split at k
  · next z => simp [z, frOf, Fr.new]
  · next z =>
    have := P.x_lo a.views.length; have := Nat.mul_pos (Nat.pos_of_ne_zero z) P.E_pos; have lg := hP.lag
    have f := fr_floor (o := o) (Q := Q) DomainTagNumber.nd P.lgE P.dH (a.views.map (·.root)) (P.x a.views.length * P.E + P.lag) (by simp; omega)
      fun x m => k x (mem_append_left _ (by simpa using m))
    rwa [show 2 ^ P.lgE = P.E from rfl, Nat.mul_comm (P.x _) P.E, Nat.mul_add_div P.E_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero] at f
omit c hP in
theorem ArchOk.heldQ {y} (m : y ∈ a.ancs) (l : a.views.length ≤ Hs.exp (P.x y.n)) : Q (y.word o P) :=
  (stQ_iff.1 st).2.2.1 (y.n, _) (h.spec.known.2 ⟨⟨y, h.spec.anc.idx m, rfl⟩, l⟩)
include rc
theorem ArchOk.rootsP : AllQ Q ((a.views.map (·.root)).drop (P.x a.views.length * P.E)) := by
  rw [h.root, ← map_drop]; exact forall_mem_map.2 fun l m => c.root _ _ (rc l m)
/-- the path of a leaf first filed in epoch x or later -/
theorem ArchOk.findP {n x p} (e : a.find o P n x = some p) (b : P.x a.views.length ≤ a.born P x) : PathQ Q p := by
  obtain ⟨i, l1, l2, f, rfl⟩ := h.find_eq e
  have li : P.x a.views.length * P.E ≤ i := (Nat.le_div_iff_mul_le P.E_pos).1 (f ▸ b)
  have ln : a.views.length = a.leaves.length := by simpa using congrArg length h.root
  have := h.spec.room; have := h.spec.n
  refine forall_mem_append.2 ⟨c.pathOf _ _ (rc _ ?_) _, ?_⟩
  · rw [getD_eq_getElem?_getD, getElem?_eq_getElem l2]
    exact mem_of_getElem? (i := i - P.x a.views.length * P.E) (by rw [getElem?_drop]; simp [li, l2])
  · rw [map_take, ← h.root]
    refine (c.since _ _ (m := P.x a.views.length * P.E) ?_ (fun x m => h.rootsP c hP st rc x ?_) li (by omega)).2 (by simp; omega)
    · rw [take_take, Nat.min_eq_left (by omega)]; exact h.seamQ hP st
    · rw [drop_take] at m; exact mem_of_mem_take m
include pl law
/-- the opening of a live anchor from block x E on: all of index x, the last lag + 1 of index x - 1 -/
theorem ArchOk.ancP {n an} (e : a.ancs[n]? = some an) (l : P.x a.views.length * P.E ≤ n) (lv : a.views.length ≤ Hs.exp (P.x n)) :
    AncQ Q an ∧ Q (ChainCircuits.root o DomainTagNumber.sp (P.lgE + 1) (oldOf o P a.ancs n)) ∧ AllQ Q (spOf o P a.ancs n) := by
  obtain ⟨_, s2, _, s4, s5⟩ := stQ_iff.1 st
  obtain ⟨_, e1, _, e3⟩ := h.spec.anc.opn n an e
  have le := h.spec.anc.le e; have := h.spec.room; have hn := h.spec.n
  have y : AllQ Q (spOf o P a.ancs n) := forall_mem_map.2 fun y m =>
    h.heldQ st (mem_of_mem_take (mem_filter.1 m).1) (of_decide_eq_true (mem_filter.1 m).2 ▸ lv)
  have k : Q an.hr ∧ Q (ChainCircuits.root o DomainTagNumber.sp (P.lgE + 1) (oldOf o P a.ancs n)) := by
    by_cases x : P.x n = P.x a.views.length
    · obtain ⟨t, et, _, q⟩ := h.spec.tip
      exact ⟨by rw [h.hr_same pl e et (by omega) (hn ▸ x), q]; exact pl.root c s4,
        s2 _ (by rw [h.spec.spf, oldOf, oldOf, x, ← hn]; exact mem_append_right _ (.head _))⟩
    · have := P.x_mono le; have := P.x_lo a.views.length; have := h.spec.anc.len; have lg := hP.lag
      have u := Nat.mul_le_mul_right P.E (show P.x n + 1 ≤ P.x a.views.length by omega)
      have := P.x_hi n; have := P.E_pos; rw [Nat.add_mul] at *
      have et := getElem?_eq_getElem (show P.x a.views.length * P.E + P.lag < a.ancs.length by omega)
      have x' : P.x n = P.x (P.x a.views.length * P.E + P.lag) := Nat.le_antisymm (P.x_mono (by omega)) (by
        have v := P.x_lo (P.x a.views.length * P.E + P.lag)
        have : P.x a.views.length < P.x n + 2 := Nat.lt_of_mul_lt_mul_right (a := P.E) (by rw [Nat.add_mul]; omega)
        have : P.x (P.x a.views.length * P.E + P.lag) < P.x a.views.length := Nat.lt_of_mul_lt_mul_right (a := P.E) (by omega)
        omega)
      rw [h.spec.last, hn, if_neg (by omega), et] at s5
      exact ⟨h.hr_same pl e et (by omega) x' ▸ s5 _ (by simp), s5 _ (by simp [oldOf, x', (h.spec.anc.opn _ _ et).1])⟩
  refine ⟨⟨?_, k.1, e3 ▸ c.spW k.2 y⟩, k.2, y⟩
  rw [e1, map_take]; exact (c.since _ _ (h.seamQ hP st) (h.rootsP c hP st rc) l (by omega)).1
/-- lifts from any live anchor to any anchor from block x E on -/
theorem ArchOk.liftP {n0 n l} (g : a.lift o P n0 n = some l) (ln : P.x a.views.length * P.E ≤ n)
    (lv : a.views.length ≤ Hs.exp (P.x n0)) : LiftQ Q l ∧ ∀ an, a.ancs[n]? = some an → Q (an.word o P) := by
  obtain ⟨_, an, _, e, lt, _⟩ := lift_valid hP h.spec.anc g
  obtain ⟨k, x, y⟩ := h.ancP c pl hP law st rc e ln (Nat.le_trans lv (law.mono (P.x_mono (Nat.le_of_lt lt))))
  exact ⟨c.lift g e k x y fun q => forall_mem_map.2 fun y m => h.heldQ st (mem_filter.1 m).1 (by
    have := of_decide_eq_true (mem_filter.1 m).2; rwa [show P.x y.n = P.x n0 by omega]),
    fun _ e' => Option.some.inj (e.symm.trans e') ▸ c.word k⟩
end DevicePrivacy.LedgerRules.ChainCircuits
