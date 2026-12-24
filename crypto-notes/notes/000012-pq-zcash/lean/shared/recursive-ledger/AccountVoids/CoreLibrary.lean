import AccountVoids.TermsToWords
/-! The library functions that the machine and the core use. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.LiteralVoids.TermBytesModel
variable [S : Src] {α γ ε : Type} {β δ ζ : Tgt → Type} [Mp α β] [Mp γ δ] [Mp ε ζ]
abbrev F1 (g : α → γ) (g' : ∀ t, β t → δ t) : Prop := ∀ x, R (g x) fun t => g' t (mp t x)
theorem CoreTerms.ite {c c'} {d : Decidable c} {d' : ∀ t, Decidable (c' t)} {x y : α} {x' y'} (h : R c c') (a : R x x') (b : R y y') :
    R (@_root_.ite _ c d x y) fun t => @_root_.ite _ (c' t) (d' t) (x' t) (y' t) := by
  by_cases k : c
  · exact (Box.and h a).mono fun t z => by have e : c' t = c := z.1; simp only [if_pos k, if_pos (e ▸ k : c' t)]; exact z.2
  · exact (Box.and h b).mono fun t z => by have e : c' t = c := z.1; simp only [if_neg k, if_neg (e ▸ k : ¬ c' t)]; exact z.2
theorem CoreTerms.Decidable.decide {c c'} {d : Decidable c} {d' : ∀ t, Decidable (c' t)} (h : R c c') : R (@_root_.Decidable.decide c d) fun t => @_root_.Decidable.decide (c' t) (d' t) :=
  Box.mono h fun t z => decide_eq_decide.2 (Eq.to_iff z)
theorem CoreTerms.guard {c c'} {d : Decidable c} {d' : ∀ t, Decidable (c' t)} (h : R c c') : R (@_root_.guard Option _ c d) fun t => @_root_.guard Option _ (c' t) (d' t) :=
  CoreTerms.ite h .cst .cst
theorem LibMirrorModel.Eq [Inj α] {a b : α} : R (a = b) fun t => mp t a = mp t b := (Inj.inj a b).mono fun _ z => propext ⟨z, congrArg _⟩
theorem LibMirrorModel.BEq.beq [Inj α] {i : BEq α} {i' : ∀ t, BEq (β t)} [@LawfulBEq α i] [∀ t, @LawfulBEq (β t) (i' t)] {a b : α} : R (i.beq a b) fun t => (i' t).beq (mp t a) (mp t b) :=
  (Inj.inj a b).mono fun t z => Bool.eq_iff_iff.2 (by show _ ↔ (a == b) = true; rw [beq_iff_eq, beq_iff_eq]; exact ⟨z, congrArg _⟩)
theorem tau_tag {g} (h : Tag g) (xs) : tau g xs = xs := by
  simp only [Tag, Bool.and_eq_true, bne_iff_ne] at h; exact (if_neg h.1).trans (if_neg h.2)
theorem hash {g xs ys} (h : tau g xs = ys) : R (S.o.H g xs) fun t => t.o.H g (mp t ys) := .all fun t => h ▸ (t.hH g xs).symm
theorem LibMirrorModel.LedgerRules.Ops.H {g xs} (h : Tag g) : R (S.o.H g xs) fun t => t.o.H g (mp t xs) := hash (tau_tag h xs)
theorem LibMirrorModel.LedgerRules.Ops.num {k} : R (S.o.num k) fun t => t.o.num k := .all fun t => (t.hn k).symm
theorem LibMirrorModel.LedgerRules.Ops.lt {a b} : R (S.o.lt a b) fun t => t.o.lt (mp t a) (mp t b) := ⟨[(a, b)], fun _ g => (g _ (.head _)).2⟩
theorem LibMirrorModel.Bind.bind {x : Option α} {g : α → Option γ} {g' : ∀ t : Tgt, (β t) → Option (δ t)} (h : ∀ y, x = some y → R (g y) fun t => g' t (mp t y)) : R (x >>= g) fun t => mp t x >>= g' t := by
  cases x; exact .all fun _ => rfl; exact h _ rfl
theorem LibMirrorModel.Bind.bind_2 {x : Except ChainCircuits.Ck α} {g : α → Except ChainCircuits.Ck γ} {g' : ∀ t : Tgt, (β t) → Except ChainCircuits.Ck (δ t)} (h : ∀ x, R (g x) fun t => g' t (mp t x)) : R (x >>= g) fun t => mp t x >>= g' t := by
  cases x; exact .all fun _ => rfl; exact h _
theorem LibMirrorModel.Pure.pure {x : α} : R (pure x : Option α) fun t => pure (mp t x) := .all fun _ => rfl
theorem LibMirrorModel.Pure.pure_2 {x : α} : R (_root_.Pure.pure x : Except ChainCircuits.Ck α) fun t => _root_.Pure.pure (mp t x) := .all fun _ => rfl
theorem LibMirrorModel.HOrElse.hOrElse {x : Option α} {g : Unit → Option α} {g' : ∀ t, Unit → Option (β t)} (h : R (g ()) fun t => g' t ()) :
    R (_root_.HOrElse.hOrElse x g) fun t => _root_.HOrElse.hOrElse (mp t x) (g' t) := by cases x; exact h; exact .all fun _ => rfl
theorem LibMirrorModel.HAppend.hAppend {a b : List α} : R (a ++ b) fun t => mp t a ++ mp t b := .all fun _ => List.map_append.symm
theorem LibMirrorModel.GetElem?.getElem? {a : List α} {i : Nat} : R a[i]? fun t => (mp t a)[i]? := .all fun _ => List.getElem?_map
namespace LibMirrorModel.List
variable {l m : List α} {n : Nat} {a : α}
theorem length : R l.length fun t => (mp t l).length := .all fun _ => _root_.List.length_map _
theorem take : R (l.take n) fun t => (mp t l).take n := .all fun _ => _root_.List.map_take.symm
theorem drop : R (l.drop n) fun t => (mp t l).drop n := .all fun _ => _root_.List.map_drop.symm
theorem reverse : R l.reverse fun t => (mp t l).reverse := .all fun _ => _root_.List.map_reverse.symm
theorem getLast? : R l.getLast? fun t => (mp t l).getLast? := .all fun _ => _root_.List.getLast?_map
theorem replicate : R (_root_.List.replicate n a) fun t => _root_.List.replicate n (mp t a) := .all fun _ => _root_.List.map_replicate.symm
theorem set : R (l.set n a) fun t => (mp t l).set n (mp t a) := .all fun _ => _root_.List.map_set.symm
theorem flatten {l : List (List α)} : R l.flatten fun t => (mp t l).flatten := .all fun _ => _root_.List.map_flatten.symm
theorem zip {m : List γ} : R (l.zip m) fun t => (mp t l).zip (mp t m) := .all fun _ => _root_.List.zip_map
theorem zipIdx : R (l.zipIdx n) fun t => (mp t l).zipIdx n := .all fun _ => _root_.List.zipIdx_map
theorem map {g : α → γ} {g' : ∀ t : Tgt, (β t) → (δ t)} (h : ∀ x, R (g x) fun t => g' t (mp t x)) : R (l.map g) fun t => (mp t l).map (g' t) := by ind l
theorem filter {g : α → Bool} {g' : ∀ t : Tgt, (β t) → Bool} (h : ∀ x, R (g x) fun t => g' t (mp t x)) : R (l.filter g) fun t => (mp t l).filter (g' t) := by ind l
theorem filterMap {g : α → Option γ} {g' : ∀ t : Tgt, (β t) → Option (δ t)} (h : ∀ x, R (g x) fun t => g' t (mp t x)) : R (l.filterMap g) fun t => (mp t l).filterMap (g' t) := by ind l
theorem all {g : α → Bool} {g' : ∀ t : Tgt, (β t) → Bool} (h : ∀ x, R (g x) fun t => g' t (mp t x)) : R (l.all g) fun t => (mp t l).all (g' t) := by ind l
theorem any {g : α → Bool} {g' : ∀ t : Tgt, (β t) → Bool} (h : ∀ x, R (g x) fun t => g' t (mp t x)) : R (l.any g) fun t => (mp t l).any (g' t) := by ind l
theorem find? {g : α → Bool} {g' : ∀ t : Tgt, (β t) → Bool} (h : ∀ x, R (g x) fun t => g' t (mp t x)) : R (l.find? g) fun t => (mp t l).find? (g' t) := by ind l
theorem findIdx {g : α → Bool} {g' : ∀ t : Tgt, (β t) → Bool} (h : ∀ x, R (g x) fun t => g' t (mp t x)) : R (l.findIdx g) fun t => (mp t l).findIdx (g' t) :=
  (Box.list h l).mono fun t z => by
    show (l.map _).findIdx _ = l.findIdx g; induction l with
    | nil => rfl
    | cons a l ih => simp only [_root_.List.map_cons, _root_.List.findIdx_cons]; rw [ih fun x m => z x (.tail _ m), show g' t (mp t a) = g a from z a (.head _)]
theorem findIdx? {g : α → Bool} {g' : ∀ t : Tgt, (β t) → Bool} (h : ∀ x, R (g x) fun t => g' t (mp t x)) : R (l.findIdx? g) fun t => (mp t l).findIdx? (g' t) :=
  (Box.list h l).mono fun t z => by
    rw [Cst.eq t (l.findIdx? g)]; show (l.map _).findIdx? _ = l.findIdx? g; induction l with
    | nil => rfl
    | cons a l ih => simp only [_root_.List.map_cons, _root_.List.findIdx?_cons]; rw [ih fun x m => z x (.tail _ m), show g' t (mp t a) = g a from z a (.head _)]
theorem foldl {g : γ → α → γ} {g' : ∀ t : Tgt, (δ t) → (β t) → (δ t)} (h : ∀ y x, R (g y x) fun t => g' t (mp t y) (mp t x)) : ∀ {i}, R (l.foldl g i) fun t => (mp t l).foldl (g' t) (mp t i) := by ind l
theorem foldr {g : α → γ → γ} {g' : ∀ t : Tgt, (β t) → (δ t) → (δ t)} (h : ∀ x y, R (g x y) fun t => g' t (mp t x) (mp t y)) {i} : R (l.foldr g i) fun t => (mp t l).foldr (g' t) (mp t i) := by ind l
theorem foldlM {g : γ → α → Option γ} {g' : ∀ t : Tgt, (δ t) → (β t) → Option (δ t)} (h : ∀ y x, R (g y x) fun t => g' t (mp t y) (mp t x)) : ∀ {i}, R (l.foldlM g i) fun t => (mp t l).foldlM (g' t) (mp t i) := by ind l
theorem foldlM_2 {g : γ → α → Except ChainCircuits.Ck γ} {g' : ∀ t : Tgt, (δ t) → (β t) → Except ChainCircuits.Ck (δ t)} (h : ∀ y x, R (g y x) fun t => g' t (mp t y) (mp t x)) : ∀ {i}, R (l.foldlM g i) fun t => (mp t l).foldlM (g' t) (mp t i) := by ind l
theorem mapM {g : α → Option γ} {g' : ∀ t : Tgt, (β t) → Option (δ t)} (h : ∀ x, R (g x) fun t => g' t (mp t x)) : R (l.mapM g) fun t => (mp t l).mapM (g' t) := by
  induction l with
  | nil => exact .all fun _ => rfl
  | cons a l ih => show R _ fun t => (mp t a :: mp t l).mapM _; simp only [_root_.List.mapM_cons]; par
theorem mergeSort {g : α → α → Bool} {g' : ∀ t : Tgt, (β t) → (β t) → Bool} (h : ∀ x y, R (g x y) fun t => g' t (mp t x) (mp t y)) : R (l.mergeSort g) fun t => (mp t l).mergeSort (g' t) :=
  (Box.list (fun x => Box.list (h x) l) l).mono fun t z => (_root_.List.map_mergeSort fun a u b v => (z a u b v).symm).symm
variable [Inj α] {i : BEq α} {i' : ∀ t, BEq (β t)} [@LawfulBEq α i] [∀ t, @LawfulBEq (β t) (i' t)]
theorem elem : R (l.elem a) fun t => (mp t l).elem (mp t a) := by ind l
theorem erase : R (l.erase a) fun t => (mp t l).erase (mp t a) := by ind l
theorem lookup {l : List (α × γ)} : R (l.lookup a) fun t => (mp t l).lookup (mp t a) := by
  induction l with | nil => exact .all fun _ => rfl | cons x l ih => cases x; unf; par
theorem eraseDupsBy.loop {g : α → α → Bool} {g' : ∀ t : Tgt, (β t) → (β t) → Bool} (h : ∀ x y, R (g x y) fun t => g' t (mp t x) (mp t y)) :
    ∀ {m}, R (_root_.List.eraseDupsBy.loop g l m) fun t => _root_.List.eraseDupsBy.loop (g' t) (mp t l) (mp t m) := by ind l
theorem eraseDups : R l.eraseDups fun t => (mp t l).eraseDups := by unf; unf; par
theorem Nodup : R l.Nodup fun t => (mp t l).Nodup := (Box.list (fun x => Box.list (Inj.inj x) l) l).mono fun t z => propext
  ⟨fun h => (_root_.List.pairwise_map.1 h).imp fun n e => n (congrArg _ e), fun h => _root_.List.pairwise_map.2 (h.imp_of_mem fun u v n e => n (z _ u _ v e))⟩
end LibMirrorModel.List
namespace LibMirrorModel.LedgerRules.Doc
variable {d e : LedgerRules.Doc Term}
theorem list {l : List (LedgerRules.Doc Term)} : R (LedgerRules.Doc.list l) fun t => LedgerRules.Doc.list (mp t l) := by ind l
theorem words : R d.words fun t => (mp t d).words := by ind d
theorem size : R d.size fun t => (mp t d).size := by ind d
theorem toList : R d.toList fun t => (mp t d).toList := by ind d
variable {g : Term → Term → Bool} {g' : ∀ t : Tgt, t.W → t.W → Bool} (h : ∀ x y, R (g x y) fun t => g' t (mp t x) (mp t y))
include h
theorem cmp : ∀ {e}, R (d.cmp g e) fun t => (mp t d).cmp (g' t) (mp t e) := by
  induction d <;> intro e <;> cases e <;> unf <;> par
theorem wire : R (d.wire g) fun t => (mp t d).wire (g' t) := by ind d
end LibMirrorModel.LedgerRules.Doc
end LedgerRules.LiteralVoids.TermBytesModel
