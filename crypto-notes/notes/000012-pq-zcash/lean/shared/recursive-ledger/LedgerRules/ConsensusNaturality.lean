import LedgerRules.HostileMoveNaturality
import LedgerRules.Wallet
/-! Consensus and the archive are natural too: verdicts, states and anchors are functions of the words of blocks. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace LedgerRules.Priv
open LedgerRules.ChainCircuits
variable {W W' : Type} {o : Ops W} {o' : Ops W'} {f : W → W'}
def mapB (f : W → W') (b : Body W) : Body W' :=
  ⟨⟨b.n, b.As.map f, b.vbal, b.branch, b.till, b.coin, f b.lane, b.memo.map f⟩, b.x, b.pairs.map (Prod.map f f), b.fee, f b.cmF⟩
def mapE (f : W → W') (y : Body W × Nat × W) : Body W' × Nat × W' := (mapB f y.1, y.2.1, f y.2.2)
def mapBlk (f : W → W') (b : Blk W) : Blk W' := b.map (·.map (mapE f))
def mapFr (f : W → W') (x : Fr W) : Fr W' := x.map (·.map f)
def mapV (f : W → W') (v : View W) : View W' := ⟨v.pairs.map (Prod.map id (Prod.map f f)), f v.root⟩
def mapSt (f : W → W') (g : X → X') (s : St W X) : St W' X' := ⟨s.n, mapFr f s.fr, mapFr f s.spf, s.ancs.map (Prod.map id f), g s.hs, s.last.map f⟩
def mapWin (f : W → W') (s : Win W) : Win W' := ⟨s.s0.map f, s.s1.map f, s.s2.map f, mapFr f s.shut, mapFr f s.cur⟩
variable [DecidableEq W] [DecidableEq W'] (h : OH o o' f) {P : Par}
include h
theorem zero_nat : zero o' = f (zero o) := h.hom.z.symm
theorem mem_nat (l : List W) (x : W) : (l.map f).contains (f x) = l.contains x := by
  induction l with | nil => rfl | cons a r ih => simp only [List.map_cons, List.contains_cons, ih, beq_map h]
theorem root_nat (t : Nat) : ∀ d (l : List W), root o' t d (l.map f) = f (root o t d l)
  | 0, [] | _ + 1, [] => by simp only [List.map_nil, root, zero_nat h]
  | 0, _ :: _ => rfl
  | d + 1, a :: r => by
    have e1 := root_nat t d ((a :: r).take (2 ^ d)); have e2 := root_nat t d ((a :: r).drop (2 ^ d))
    simp only [List.map_take, List.map_drop, List.map_cons] at e1 e2
    simp only [List.map_cons, root, e1, e2, h.H, List.map_nil]
theorem push_nat (t : Nat) : ∀ (x : Fr W) (a : W), Fr.push o' t (mapFr f x) (f a) = mapFr f (Fr.push o t x a)
  | [], _ => rfl | none :: _, _ => rfl
  | some l :: r, a => by
    have := push_nat t r (o.H t [l, a]); simp only [h.H, List.map_cons, List.map_nil, mapFr] at this
    simp only [mapFr, List.map_cons, Option.map_some, Fr.push, this, Option.map_none]
theorem froot_nat (t : Nat) (x : Fr W) : Fr.root o' t (mapFr f x) = f (Fr.root o t x) := by
  have : ∀ a, (mapFr f x).foldl (Fr.up o' t) (Option.map f a) = (x.foldl (Fr.up o t) a).map f := by
    induction x with
    | nil => intro a; rfl
    | cons b r ih => intro a; rw [List.foldl_cons, ← ih]; cases a <;> cases b <;> simp [mapFr, Fr.up, h.H, zero_nat h]
  have e := this none
  simp only [Option.map_none] at e; simp only [Fr.root, e]; cases x.foldl (Fr.up o t) none <;> simp [zero_nat h]
theorem sort_nat (l : List W) : sortW o' (l.map f) = (sortW o l).map f := by
  have : ∀ x (l : List W), insW o' (f x) (l.map f) = (insW o x l).map f := fun x l => by
    induction l with | nil => rfl | cons a r ih => simp only [List.map_cons, insW, ← h.lt]; split <;> simp [ih]
  induction l with | nil => rfl | cons a r ih => simp only [sortW, List.map_cons, List.foldr_cons] at ih ⊢; rw [ih, this]
theorem file_nat (l : List W) : fileRoot o' P (l.map f) = f (fileRoot o P l) := by
  have : gaps o' ((sortW o l).map f) = (gaps o (sortW o l)).map (Prod.map f f) := by
    simp only [gaps, zero_nat h, ← List.zip_map, List.map_cons, List.map_append, List.map_nil]
  simp only [fileRoot, gapLeaves, sort_nat h, this, ← root_nat h, List.map_map]; congr 2; funext g; simp [h.H]
theorem step_nat (two : Bool) (s : Win W) (t : Nat) (v : View W) :
    Win.step o' P two (mapWin f s) t (mapV f v) = (Win.step o P two s t v).map (mapWin f) := by
  have one : ∀ (s : Win W) g, Win.file P two t (mapWin f s) (Prod.map id (Prod.map f f) g) = (Win.file P two t s g).map (mapWin f) := by
    intro s g
    simp only [Win.file, mapWin, Prod.map, id, mem_nat h, need]
    split <;> split <;> (try split) <;> (try rfl) <;> cases two <;> rfl
  have all : ∀ (l : List (Nat × W × W)) (s : Win W), (l.map (Prod.map id (Prod.map f f))).foldlM (Win.file P two t) (mapWin f s) =
      (l.foldlM (Win.file P two t) s).map (mapWin f) := fun l => by
    induction l with
    | nil => intro s; rfl
    | cons g r ih => intro s; simp only [List.map_cons, List.foldlM_cons, one]; cases Win.file P two t s g <;> simp [Except.map, bind, Except.bind, ih]
  simp only [Win.step, mapV, all]
  cases v.pairs.foldlM (Win.file P two t) s with
  | error e => rfl
  | ok s =>
    have a := push_nat h DomainTagNumber.hn s.shut (fileRoot o P s.s0); have b := push_nat h DomainTagNumber.hn s.shut (fileRoot o P s.s1)
    simp only [Except.map, bind, Except.bind, pure, Except.pure, mapWin, file_nat h, a, b]
    congr 1; split <;> cases two <;> cases drops P _ t <;> cases P.turn t <;> simp
theorem leaves_nat (b : Blk W) : (mapBlk f b).leaves = b.leaves.map f := by
  simp only [Blk.leaves, mapBlk, ← List.map_flatten, List.flatMap_map, List.map_flatMap]; congr 1; funext y; simp [Body.leaves, mapE, mapB]
theorem view_nat (b : Blk W) (ms : List W) : (mapBlk f b).view o' P (ms.map f) = mapV f (b.view o P ms) := by
  simp only [Blk.view, mapV, leaves_nat h, ← List.map_append, root_nat h]; congr 1
  simp only [mapBlk, ← List.map_flatten, List.flatMap_map, List.map_flatMap]; congr 1; funext y; simp [mapE, mapB]
theorem cks_nat {g : X → X'} (e) (s : St W X) (y) : (mapSt f g s).cks P e (mapE f y) = s.cks P e y := by
  have a : ((mapB f y.1).cmF :: (mapB f y.1).pairs.flatMap fun g => [g.1, g.2]) = (y.1.cmF :: y.1.pairs.flatMap fun g => [g.1, g.2]).map f := by
    simp [mapB, List.flatMap_map, List.map_flatMap]
  have n : ∀ l : List W, (l.map f).Nodup ↔ l.Nodup := fun l => by
    simp only [List.Nodup, List.pairwise_map]; exact ⟨List.Pairwise.imp fun q e => q (congrArg f e), List.Pairwise.imp fun q e => q (h.inj _ _ e)⟩
  have k : (s.ancs.map (Prod.map id f)).contains (y.2.1, f y.2.2) = s.ancs.contains y.2 := by
    induction s.ancs with
    | nil => rfl
    | cons a r ih => simp only [List.map_cons, List.contains_cons, ih]; congr 1; show (_ && _) = (_ && _); simp only [Prod.map, id, beq_map h]
  simp only [St.cks, mapE, mapSt, a, n, k]; simp only [mapB, Hd.short, List.length_map]; rfl
theorem sp_nat (g : X → X') (s : St W X) : (mapSt f g s).sp o' P = mapFr f (s.sp o P) := by
  have := froot_nat h DomainTagNumber.sp (s.spf.take (P.lgE + 1)); simp only [mapFr, List.map_take] at this
  simp only [St.sp, mapSt, mapFr, this]; split <;> simp [Fr.new]
theorem apply_nat (two K) (s : St W (Win W)) (b : Blk W) (ms : List W) :
    apply o' P (hGap P two K) (mapSt f (mapWin f) s) (mapBlk f b) (ms.map f) = (apply o P (hGap P two K) s b ms).map (mapSt f (mapWin f)) := by
  have one : (mapBlk f b).all Pack.one = b.all Pack.one := by
    simp only [mapBlk, List.all_map]; congr 1; funext k
    simp only [Function.comp, Pack.one, List.all_map, List.head?_map]; congr 1; funext y
    cases k.head? with
    | none => rfl
    | some z => show (_ && _) = (_ && _); simp only [mapE, beq_map h]
  have ck : (mapBlk f b).flatten.flatMap ((mapSt f (mapWin f) s).cks P (P.exp two)) = b.flatten.flatMap (s.cks P (P.exp two)) := by
    simp only [mapBlk, ← List.map_flatten, List.flatMap_map, cks_nat h]
  have sp := sp_nat h (P := P) (mapWin f) s
  have st := step_nat h (P := P) two s.hs s.n (b.view o P ms)
  have len : ((mapBlk f b).leaves ++ ms.map f).length = (b.leaves ++ ms).length := by simp [leaves_nat h]
  have an := fun e a b c => (ancOf_hom (P := P) h.hom e a b c).symm
  have bm : ∀ {α β γ : Type} (x : Except Ck α) (k : α → Except Ck γ) (k0 : α → Except Ck β) (g : β → γ),
      (∀ a, k a = (k0 a).map g) → (x >>= k) = (x >>= k0).map g := fun x _ _ _ e => by cases x; rfl; exact e _
  unfold apply; dsimp only [hGap]; rw [len, one, ck, sp, view_nat h]
  refine bm _ _ _ _ fun _ => bm _ _ _ _ fun _ => bm _ _ _ _ fun _ => ?_
  dsimp only [mapSt]; rw [st]
  cases Win.step o P two s.hs s.n (b.view o P ms); rfl
  simp only [Except.map, bind, Except.bind, pure, Except.pure, mapV, mapWin, mapSt, push_nat h, froot_nat h, fn, id] at an ⊢
  simp only [an, push_nat h, List.map_cons, List.filter_map, Prod.map, id]
  congr 2; split <;> simp [mapFr, List.filterMap_map, List.map_filterMap, List.getLast?_map]
  cases s.spf.getLast? with | none => rfl | some z => cases z <;> rfl
def mapAn (f : W → W') (a : Anc W) : Anc W' := ⟨a.n, f a.rt, f a.hr, f a.sp⟩
def mapAr (f : W → W') (a : Arch W (Win W)) : Arch W' (Win W') :=
  ⟨mapSt f (mapWin f) a.st, a.leaves.map (·.map f), a.views.map (mapV f), a.ancs.map (mapAn f)⟩
theorem arch_nat (two K) (ch : List (Blk W)) : arch o' P (hGap P two K) (ch.map (mapBlk f)) = mapAr f (arch o P (hGap P two K) ch) := by
  have nw : ∀ d, (Fr.new d : Fr W') = mapFr f (Fr.new d) := fun d => by simp [Fr.new, mapFr]
  induction ch with
  | nil =>
    have an := fun e a b c => (ancOf_hom (P := P) h.hom e a b c).symm
    have e : (Fr.new (P.lgE + 1) ++ [some (f (zero o))] : Fr W') = mapFr f (Fr.new (P.lgE + 1) ++ [some (zero o)]) := by simp [Fr.new, mapFr]
    simp only [fn, id] at an
    simp only [arch, List.map_nil, List.foldr_nil, Arch.init, genesis, hGap, mapAr, mapSt, mapWin, mapAn, zero_nat h, e, List.map_cons, Prod.map, id]
    rw [nw P.dH, nw (P.dH - P.lgE), froot_nat h, an, push_nat h]
  | cons b r ih =>
    have a := apply_nat h (P := P) two K (arch o P (hGap P two K) r).st b []
    have v := view_nat h (P := P) b []
    have sp := sp_nat h (P := P) (mapWin f) (arch o P (hGap P two K) r).st
    simp only [arch, List.map_cons, List.foldr_cons, List.map_nil] at ih a v sp ⊢
    rw [ih]; generalize List.foldr _ _ r = A at a sp ⊢
    unfold Arch.push; dsimp only [mapAr]; erw [a, sp]
    cases apply o P (hGap P two K) A.st b [] with
    | error e => rfl
    | ok s => simp only [Except.map, v, leaves_nat h, List.map_append, List.map_cons, List.map_nil, List.append_nil, mapAn, hGap, ← froot_nat h]; rfl
#print axioms arch_nat
end LedgerRules.Priv
