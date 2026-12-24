import RangeKeys.Statement.HashedRoot
import RangeKeys.Proof.ListsRoot
import RangeKeys.Proof.HashedTop
/-! # The game with digests as a leaf -/
set_option exponentiation.threshold 600
noncomputable section
namespace RangeKeys.HashedRoot
open Common NilasRoot RangeKeys.Lists RangeKeys.Hashed RangeKeys.FullRoot Classical Finset Function
open scoped ENNReal BigOperators
variable {G : Setting} {B : Hashed.Book G} {X : Full.Dealing G} {Q α β σ : Type} {R : Q → Type}

/-! ## Coins in a table -/
def hashH (x : Bytes) : Hashed.Code B X Out := call (Sum.inl (Full.Point.h x))
def nameH (x : Name B) : Hashed.Code B X Dig := call (Sum.inr x)
theorem kept_bind (p : Hashed.Code B X α) (f : α → Hashed.Code B X β) (T) :
    kept (p >>= f) T = kept p T >>= fun r => kept (f r.1) r.2 := by
  simp only [kept, Common.via_bind, serve_seq]
theorem kept_hash (p : P α) (T) : kept (p.via hashH : Hashed.Code B X α) T = (·, T) <$> onH p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (Sum.inl x)) (funext ih)
theorem kept_name (x : Name B) (T) : kept (nameH (X := X) x) T = (·, T) <$> (call (Q := (Opens B X).Z) (R := (Opens B X).V) (Sum.inr (Sum.inr x))) := rfl
theorem kept_serve (h : (x : Q) → σ → Hashed.Code B X (R x × σ)) (p : Prog Q R α) (s : σ) (T) :
    kept (p.serve h s) T = (fun r => ((r.1, r.2.1), r.2.2)) <$>
      p.serve (fun x (u : σ × Drawn (bare G) (bareDealing X)) => (fun r => (r.1.1, r.1.2, r.2)) <$> kept (h x u.1) u.2) (s, T) := by
  rw [kept, Common.via_serve, serve_serve_pair]; rfl
def spot : Hashed.Point B X → (Opens B X).Z ⊕ Coin (bare G)
  | .inl (.h x) => .inl (.inl x) | .inl (.g e op) => .inl (.inr (.inl (.inl (e, op))))
  | .inl (.draw e σ) => .inl (.inr (.inl (.inr (e, σ)))) | .inl (.seed e) => .inr (.seed e) | .inl (.coef e) => .inr (.coef e)
  | .inl (.mask κ i) => .inr (.mask κ i) | .inr x => .inl (.inr (.inr x))
def value : (z : Hashed.Point B X) → Two (Opens B X).V (Coin.Ans (bareDealing X)) (spot z) → z.Ans
  | .inl (.h _) => id | .inl (.g ..) => id | .inl (.draw ..) => id | .inl (.seed _) => id | .inl (.coef _) => id
  | .inl (.mask ..) => id | .inr _ => id
theorem lazy_kept (p : Hashed.Code B X α) :
    lazy (Opens B X).ν (Prod.fst <$> kept p fun _ => none) (fun _ => none) = lazy Hashed.Point.law p fun _ => none := by
  rw [kept, lazy_keeps, show place (B := B) (X := X) = fun z => value z <$> call (spot z) from funext fun z => by
      rcases z with (_ | _ | _ | _ | _ | _) | _ <;> rfl,
    lazy_relabel Hashed.Point.law _ spot value ?_ (fun z => by rcases z with (_ | _ | _ | _ | _ | _) | _ <;> exact PMF.map_id _)]
  · congr 1; funext z; rcases z with (_ | _ | _ | _ | _ | _) | _ <;> rfl
  · intro x y e
    rcases x with (_ | _ | _ | _ | _ | _) | _ <;> rcases y with (_ | _ | _ | _ | _ | _) | _ <;> simp_all [spot]

/-! ## The law -/
def moveOf : (Opens B X).Z ⊕ (leaf B X).Q → Hashed.Move B X
  | .inl (.inl x) => .hash x | .inl (.inr (.inl (.inl z))) => .commit z.1 z.2 | .inl (.inr (.inl (.inr z))) => .draw z.1 z.2
  | .inl (.inr (.inr x)) => .name x | .inr x => x.1
def replyOf : (x : (Opens B X).Z ⊕ (leaf B X).Q) → (moveOf x).Reply → Two (Opens B X).V (leaf B X).R x
  | .inl (.inl _) => id | .inl (.inr (.inl (.inl _))) => id | .inl (.inr (.inl (.inr _))) => id | .inl (.inr (.inr _)) => id
  | .inr _ => id
def forgedOf (a : Rho × Mat) (o : Card B × Root.Signed) : Hashed.Forgery B :=
  output a o.1 (o.1.list.elim id fun _ => default) o.2
theorem asHashed_eq (A : (leaf B X).Adversary (Card B × Root.Signed)) :
    asHashed A = fun i => forgedOf i.1 <$> (A i).via fun x => replyOf x <$> call (moveOf x) :=
  funext fun i => congrArg (fun g => _ <$> (A i).via g) (funext fun
    | .inl (.inl _) => rfl | .inl (.inr (.inl (.inl _))) => rfl | .inl (.inr (.inl (.inr _))) => rfl
    | .inl (.inr (.inr _)) => rfl | .inr _ => rfl)
abbrev Keyring (B : Hashed.Book G) := Fin B.n → G.Γ.PK × G.Γ.SK
def answerO (a : Rho × Mat) (k : Keyring B) (x : (Opens B X).Z ⊕ (leaf B X).Q) (s : Hashed.State B) :
    Hashed.Code B X (Two (Opens B X).V (leaf B X).R x × Hashed.State B) :=
  (fun r => (replyOf x r.1, r.2)) <$> (Hashed.host a (moveOf x) s).via (Hashed.below fun j => (k j).2)
def whole (A : (leaf B X).Adversary (Card B × Root.Signed))
    (last : Rho × Mat → Keyring B → Card B × Root.Signed → Hashed.State B → Hashed.Code B X Prop) : Hashed.Code B X Prop := do
  let a ← sample (unif (Rho × Mat)); let k ← (each B.n fun _ => G.Γ.keygen).via hashH
  let r ← (A (a, fun i => (k i).1)).serve (answerO a k) .empty
  last a k r.1 r.2
/-- The leaf's last test. -/
def lastP (a : Rho × Mat) (k : Keyring B) (o : Card B × Root.Signed) (s : Hashed.State B) : Hashed.Code B X Prop := do
  let d ← nameH (.list o.1.list)
  let v ← (each G.D fun i => G.Γ.verify (o.1.keys (o.1.who i)) (B.str d o.1.pk o.1.terms) (o.1.vouches i)).via hashH
  if ∀ i, v i then (fun ok => ok ∧ o.1.Own (fun j => (k j).1) ∧ Faulty (X := X) o.1 o.2 ((a, k), s, fun _ => none)) <$>
      (Root.testSigned a ⟨o.1.rho, o.1.t1, o.1.terms⟩ o.2).via hashH
  else pure False
/-- The game's last test. -/
def lastG (a : Rho × Mat) (k : Keyring B) (o : Card B × Root.Signed) (s : Hashed.State B) : Hashed.Code B X Prop := do
  let d ← nameH (.list (.inl (forgedOf a o).L))
  let ok ← (Hashed.passes a (fun j => (k j).1) (forgedOf a o) d).via hashH
  pure ((ok ∧ #(s.held a (forgedOf a o)) < (forgedOf a o).sigs.length) ∨ s.clash)
theorem onH_eq (p : P α) : (Hashed.onH p : Hashed.Code B X α) = p.via hashH := rfl
theorem chance_eq (A : (leaf B X).Adversary (Card B × Root.Signed)) :
    Hashed.chance (asHashed A) = (lazy Hashed.Point.law (whole A lastG) (fun _ => none) True).toReal := by
  rw [Hashed.chance]
  congr 3
  simp only [Hashed.game, whole, onH_eq, ← via_each, asHashed_eq, Common.serve_map, Common.via_map, bind_map_left, lastG]
  refine congrArg _ (funext fun a => congrArg _ (funext fun k => ?_))
  rw [Common.serve_via, Common.via_serve]
  congr 2
  funext x s
  simp only [Common.serve_map, serve_call, Common.via_map, answerO]
theorem last_eq (a : Rho × Mat) (k : Keyring B) (o : Card B × Root.Signed) (s : Hashed.State B) (T) :
    ((leaf B X).check o.1 >>= fun x => x.elim (pure False) fun f => do
      pure ((← (leaf B X).passes f o.2 ((a, k), s, T)) ∧ (leaf B X).unapproved o.1 f o.2 ((a, k), s, T))) =
      Prod.fst <$> kept (lastP a k o s) T := by
  simp only [lastP, testCard, kept_bind, kept_name, kept_hash, lidOf, onH, bind_map_left, _root_.map_bind,
    LawfulMonad.bind_assoc, pure_bind]
  refine congrArg _ (funext fun d => congrArg _ (funext fun v => ?_))
  split
  · simp only [Option.elim, kept, Common.via_map, Common.serve_map, bind_pure_comp]
    change _ = Prod.fst <$> (_ <$> kept ((Root.testSigned a ⟨o.1.rho, o.1.t1, o.1.terms⟩ o.2).via hashH) T)
    rw [kept_hash, Functor.map_map, Functor.map_map]
    rfl
  · rfl
theorem forge_eq (A) : (leaf B X).forge A = (lazy Hashed.Point.law (whole A lastP) (fun _ => none) True).toReal := by
  rw [← lazy_kept, Leaf.forge, Challenger.adv, pr_lazy, win_lazy]
  congr 3
  simp only [whole, kept_bind, kept_hash, kept_serve, _root_.map_bind, bind_map_left, LawfulMonad.bind_assoc, pure_bind]
  refine congrArg (Prog.draw _) (funext fun a => ?_)
  simp only [FullRoot.ret_bind, FullRoot.via_ret, FullRoot.serve_ret]
  refine congrArg (Prog.bind (onH (each B.n fun _ => G.Γ.keygen))) (funext fun k => ?_)
  show (A _).serve (leaf B X).answer ((a, k), .empty, fun _ => none) >>= _ = _
  rw [serve_image (fun u : Hashed.State B × Drawn (bare G) (bareDealing X) => ((a, k), u)) (H := (leaf B X).answer)
    (h := fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> kept (answerO a k x u.1) u.2), bind_map_left]
  · exact congrArg _ (funext fun r => last_eq a k r.1 r.2.1 r.2.2)
  · rintro ((y | (z | z) | z) | x) u
    iterate 4 rfl
    simp only [answerO, kept, Common.via_map, Common.serve_map, Functor.map_map]
    rfl
theorem fixed_hashH (g : (z : Hashed.Point B X) → z.Ans) (p : P α) : fixed g (p.via hashH) = fixed (fun x => g (.inl (.h x))) p :=
  fixed_via' g hashH _ (fun _ => rfl) p
theorem fixed_nameH (g : (z : Hashed.Point B X) → z.Ans) (x : Name B) : fixed g (nameH x) = PMF.pure (g (.inr x)) := rfl
theorem forgedOf_who (a : Rho × Mat) (o : Card B × Root.Signed) : (forgedOf a o).who = o.1.who := rfl
theorem forgedOf_vouches (a : Rho × Mat) (o : Card B × Root.Signed) : (forgedOf a o).vouches = o.1.vouches := rfl
theorem last_le (hE : Encoded B) (g : (z : Hashed.Point B X) → z.Ans) (a : Rho × Mat) (k : Keyring B) (o) (s : Hashed.State B) :
    mean (fixed g (lastP a k o s)) ind ≤ mean (fixed g (lastG a k o s)) ind := by
  obtain ⟨c, sg⟩ := o
  by_cases hl : c.Own fun j => (k j).1
  swap
  · refine le_trans (mean_le _ fun x hx => ?_) zero_le
    refine (ind_neg (RangeKeys.fixed_leaves g (P := Not) ?_ x hx)).le
    refine RangeKeys.leaves_any _ fun _ => RangeKeys.leaves_any _ fun _ => ?_
    split
    · exact RangeKeys.leaves_map _ fun _ x => hl x.2.1
    · exact id
  obtain ⟨L, hL, sound, keys⟩ := hl
  have fL : (forgedOf a (c, sg)).L = L := by simp [forgedOf, output, hL]
  set d := g (.inr (.list (.inl L)))
  have e : B.str d c.pk c.terms = B.str d (forgedOf a (c, sg)).pk (forgedOf a (c, sg)).terms := hE _ _ _ _ rfl
  simp only [lastP, lastG, hL, fL, fixed_nameH, Hop.fixed_bind, fixed_hashH, Hashed.passes, Hop.fixed_pure, PMF.bind_bind,
    PMF.pure_bind, mean_bind, mean_pure, forgedOf_who, forgedOf_vouches]
  have := ListsRoot.each_implies (fun x => g (.inl (.h x)))
    (f := fun i => G.Γ.verify (c.keys (c.who i)) (B.str d c.pk c.terms) (c.vouches i))
    (f' := fun i => (L.1 (c.who i)).elim (pure True) fun j =>
      G.Γ.verify (k j).1 (B.str d (forgedOf a (c, sg)).pk (forgedOf a (c, sg)).terms) (c.vouches i)) fun i => by
        cases hj : L.1 (c.who i) with
        | none => exact Coupled.of_forall _ fun y hy _ _ => ((PMF.mem_support_pure_iff True y).1 hy).symm ▸ trivial
        | some j =>
          rw [Option.elim_some, keys _ _ hj, e]
          all_goals exact coupled_weaken (Coupled.refl _) fun _ _ e h => e ▸ h
  refine le_of_le_of_eq (this _ _ (fun _ => mean_le_one _ ind_le_one) fun v v' hv => ?_) (by rw [one_mul, add_zero])
  split
  · rename_i all
    simp only [Hop.fixed_map, fixed_hashH, Root.testSigned, Hop.fixed_bind, Hop.fixed_pure, mean_bind, mean_pure, mean_map]
    refine mean_mono _ fun ok _ => ind_mono fun x => ?_
    obtain ⟨L', hL', held⟩ := x.2.2
    obtain rfl : L' = L := Sum.inl.inj (hL'.symm.trans hL)
    have fo : forgedOf a (c, sg) = output a c L' sg := by simp [forgedOf, hL']
    exact .inl ⟨⟨sound, fun i => hv i (all i), fun r => if_pos r, x.1⟩, by rw [fo]; exact held⟩
  · exact (mean_pure ..).le.trans (ind_false.le.trans zero_le)
theorem forge_le (hE : Encoded B) (A) : (leaf B X).forge A ≤ Hashed.chance (asHashed A) := by
  rw [forge_eq, chance_eq, ← mean_ind_true, ← mean_ind_true]
  refine ENNReal.toReal_mono (mean_ne_top _ ind_le_one) (averaged _ _ _ _ _ _ _ ind ind fun g => ?_)
  show mean _ _ ≤ mean _ _
  simp only [whole, Hop.fixed_bind, mean_bind]
  exact mean_mono _ fun a _ => mean_mono _ fun k _ => mean_mono _ fun r _ => last_le hE _ a k r.1 r.2

/-! ## The counts -/
variable {E : Fin G.f ↪ Party G} {w : ℕ}
/-- The points that are calls of an oracle. -/
def loudH : Hashed.Point B X → Bool | .inl z => loudF z | .inr _ => true
theorem calls_kept {p : Hashed.Code B X α} {n : ℕ} (h : p.Calls loudH n) (T) : (kept p T).Calls (fun _ => true) n := by
  refine (Prog.Calls.serve (o := Sum.isLeft) (k := 1) (fun x T => ?_)
    ((Prog.Calls.via (k := 1) (fun z => ?_) h).mono (one_mul n).le) T).mono (one_mul n).le
  · rcases x with x | x
    · exact .map (.call_one _)
    · rw [keeps]; split
      · trivial
      · exact .map (.sample _ _)
  · rcases z with (_ | _ | _ | _ | _ | _) | _ <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem calls_onH' {p : P α} {n : ℕ} (h : p.Calls (fun _ => true) n) : (onH p : (Opens B X).Code α).Calls (fun _ => true) n :=
  (Prog.Calls.via (k := 1) (fun _ => .call_one _) h).mono (one_mul n).le
theorem loud_onH {p : P α} {n : ℕ} (h : p.Calls (fun _ => true) n) : (Hashed.onH p : Hashed.Code B X α).Calls loudH n :=
  (Prog.Calls.via (k := 1) (fun _ => .call_one _) h).mono (one_mul n).le
theorem lots_below (sk : Fin B.n → G.Γ.SK) (p : Full.Code (bare G) (bareDealing X) α) :
    (lots (B := B) p).via (Hashed.below sk) = p.via fun z => call (Sum.inl z) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (Sum.inl x)) (funext ih)
theorem loud_lots (sk : Fin B.n → G.Γ.SK) (p : Full.Code (bare G) (bareDealing X) α) {n : ℕ} (h : p.Calls loudF n) :
    ((lots (B := B) p).via (Hashed.below sk) : Hashed.Code B X α).Calls loudH n := by
  rw [lots_below]
  exact (Prog.Calls.via (o := loudF) (o' := loudH) (k := 1) (g := fun z => call (Sum.inl z))
    (fun z => (Prog.Calls.call (o := loudH) (Sum.inl z)).mono (by simp [loudH])) h).mono (one_mul n).le
theorem host_loud (hB : B.Fit E w) (a : Rho × Mat) (sk) (x : Hashed.Move B X) (hx : ¬ x.isHash) (s : Hashed.State B) :
    ((Hashed.host a x s).via (Hashed.below sk)).Calls loudH (stepCalls B w) := by
  have hw : 1 + w ≤ stepCalls B w := by unfold stepCalls; nlinarith
  have signed (j) (m) : (Hashed.below (X := X) sk (Sum.inr (j, m))).Calls loudH w := loud_onH (hB.base.calls.2.1 ..)
  have one (y) : ((Hashed.named (X := X) y).via (Hashed.below sk)).Calls loudH 1 := ⟨le_rfl, fun _ => trivial⟩
  cases x with
  | hash _ => exact absurd rfl hx
  | commit _ _ => exact absurd rfl hx
  | draw _ _ => exact absurd rfl hx
  | name _ => exact absurd rfl hx
  | «open» y =>
    simp only [Hashed.host, Common.via_bind]
    refine Prog.Calls.bind_le (a := 1) (b := 1) (one _) (fun _ => Prog.Calls.bind_le (a := 1) (b := 0) (one _)
      (fun _ => Prog.Calls.pure _ 0) le_rfl) ?_
    unfold stepCalls; omega
  | turn κ S t =>
    simp only [Hashed.host]; split
    · rw [Common.via_map]
      refine .map ((loud_lots _ _ (ListsRoot.common_loud (Y := pool B fun _ => ∅) (X := bareDealing X) (B.inner κ S)
        (full_loud (G := (B.inner κ S).on) (X := dealing (bareDealing X) (B.inner κ S)) (w := 0) hB.base.size.1
        (fun _ _ => Prog.Calls.pure _ 0) a _ _ ?_ _))).mono ?_)
      · cases t <;> exact Bool.false_ne_true
      · unfold stepCalls FullRoot.stepCalls; simp; omega
    · trivial
  | vouch κ i pk =>
    simp only [Hashed.host]; split
    · split
      · rw [Common.via_map]
        exact .map (Prog.Calls.bind_le (a := 1) (one _) (fun _ => .map (signed ..)) hw)
      · trivial
    · trivial
  | other j y pk terms =>
    simp only [Hashed.host]; split
    · rw [Common.via_map]
      exact .map (Prog.Calls.bind_le (a := 1) (one _) (fun _ => .map (signed ..)) hw)
    · trivial
  | sign j m =>
    simp only [Hashed.host]; split
    · rw [Common.via_map, Common.via_call]; exact .map ((signed ..).mono (le_trans (by omega) hw))
    · trivial
theorem works_leaf (hB : B.Fit E w) (all : Bool) (c : (Opens B X).Z → Bool) : (leaf B X).Works all c (stepCalls B w) := by
  have any {γ} {p : (Opens B X).Code γ} (h : p.Calls (fun _ => true) (stepCalls B w)) : Within all c p (stepCalls B w) := by
    have := ends_of_all (h.of_le (o₁ := c) fun _ _ => rfl) (NilasRoot.leaves_true _)
    cases all
    exacts [within_iff.2 this.weak, within_iff.2 this]
  have hw : B.n * w ≤ stepCalls B w := by unfold stepCalls; nlinarith
  refine ⟨fun _ => True, any (.sample_bind fun _ => .bind_le (b := 0) (calls_onH' (.each fun _ => hB.base.calls.1))
    (fun _ => trivial) hw), fun x s _ => any (.map (calls_kept (host_loud hB _ _ x.1 x.2 _) _))⟩
theorem test_fields (c : Card B) : Leaves (fun o => ∀ f ∈ o, f.rho = c.rho ∧ f.t1 = c.t1 ∧ f.terms = c.terms) (testCard (X := X) c) := by
  refine RangeKeys.leaves_any _ fun d => RangeKeys.leaves_any _ fun v f hf => ?_
  split at hf
  · obtain rfl := Option.some.inj hf; exact ⟨rfl, rfl, rfl⟩
  · cases hf
theorem hashedLeaf : HashedLeaf := fun _ _ _ => ⟨forge_le, fun _ _ hB => works_leaf hB _ _, test_fields⟩

/-! ## Under a root -/
theorem ends_asHashed {A : (leaf B X).Adversary (Card B × Root.Signed)} {i k m} (o : Hashed.Move B X → Bool)
    (h : Ends true (fun x => o (moveOf x)) (A i) k (·.2.sigs.length ≤ m)) :
    (asHashed A i).Calls o k ∧ Leaves (·.sigs.length ≤ m) (asHashed A i) := by
  rw [asHashed_eq]
  refine Ends.onAll ((h.via fun _ => ?_).map fun _ h => h)
  exact ⟨le_rfl, fun _ => trivial⟩
/-- The output map of `asHashed` reads the input, so the gains pass through a layer that keeps the input. -/
def translate (B : Hashed.Book G) (X : Full.Dealing G) : Layer (leaf B X).I (Two (Opens B X).V (leaf B X).R) (Card B × Root.Signed)
    ((Rho × Mat) × (Fin B.n → G.Γ.PK)) (Hashed.Move.Reply (B := B) (X := X)) (Hashed.Forgery B) where
  σ := Rho × Mat
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i, i.1)
  host x a := .ask (.inl (moveOf x)) fun r => .ret (replyOf x r, a)
  last o a := pure (forgedOf a o)
theorem translate_run (A : (leaf B X).Adversary (Card B × Root.Signed)) : (translate B X).run A = asHashed A := by
  rw [asHashed_eq]; funext i
  show Prod.fst <$> ((A i).serve (translate B X).host i.1 >>= fun r => pure (forgedOf r.2 r.1)).serve _ _ = _
  induction A i with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (moveOf x)) (funext fun r => ih _)
theorem hash_moveOf : (fun x => (moveOf (B := B) (X := X) x).isHash) = Sum.isLeft := funext fun
  | .inl (.inl _) => rfl | .inl (.inr (.inl (.inl _))) => rfl | .inl (.inr (.inl (.inr _))) => rfl
  | .inl (.inr (.inr _)) => rfl | .inr x => by simpa [moveOf] using x.2
theorem own_translate (p : Prog _ (Two (Opens B X).V (leaf B X).R) (Card B × Root.Signed)) (a) :
    (translate B X).Mine Sum.isLeft (onBelow Hashed.Move.isHash) p a 0 := by
  induction p with
  | ret o => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih =>
    rw [Layer.Mine]; split
    · exact ih
    · rename_i h
      have : (moveOf x).isHash = false := (congrFun hash_moveOf x).trans (by simpa using h)
      refine ⟨(congrArg Bool.toNat this).le, fun r => ?_⟩
      show (translate B X).Mine _ _ (k (replyOf x r)) a (0 - _)
      rw [Nat.zero_sub]; exact ih _
theorem bounds_asHashed {A : (leaf B X).Adversary (Card B × Root.Signed)} {v : Rules} (h : v.Bounds Sum.isLeft A) :
    v.Bounds Hashed.Move.isHash (asHashed A) := by
  have := Hop.rulesPass _ _ _ _ _ _ _ _ (translate B X) Sum.isLeft Hashed.Move.isHash id (fun x a hx =>
    ⟨.ask (.inl (moveOf x)) fun r => .ret (replyOf x r), rfl, fun k => ⟨(congrFun hash_moveOf x).trans hx, le_rfl, fun _ => trivial⟩⟩)
    ⟨(0, 0)⟩ A v 0 (fun i => own_translate (A i) i.1) h
  rw [translate_run] at this
  simpa [Rules.under, Gains.under] using this
theorem noDraw_check (h : ∀ pk m s, NoDraw (G.Γ.verify pk m s)) (c : Card B) : NoDraw (testCard (X := X) c) :=
  Hop.noDraw_bind (Hop.noDraw_call _) fun _ => Hop.noDraw_bind (NilasRoot.noDraw_via (Hop.noDraw_each fun _ => h ..)
    fun _ => Hop.noDraw_call _) fun _ => Hop.noDraw_pure _
theorem bytes_injective : Injective Fields.bytes := by
  rintro ⟨d, r, t, m⟩ ⟨d', r', t', m'⟩ e
  have e : List.ofFn d ++ PK.encode ⟨r, 0, t⟩ ++ m = List.ofFn d' ++ PK.encode ⟨r', 0, t'⟩ ++ m' := e
  obtain ⟨e₁, e₃⟩ := List.append_inj e (by simp only [List.length_append, List.length_ofFn, PK.length_encode])
  obtain ⟨e₁, e₂⟩ := List.append_inj e₁ (by simp only [List.length_ofFn])
  obtain ⟨a, b⟩ := PK.encode_inj e₂
  simp only at a b; rw [List.ofFn_injective e₁, a, b, e₃]
/-- Passes meet the policy, and the approvers' input holds the keys of the game. -/
def Known {Z₀ root holds} (s : (under B X Z₀ root holds).game.σ) : Prop :=
  (∀ u ∈ s.1.passes, holds s.1.input u.move u.cert) ∧ s.1.input.2.2 = fun i => (s.2.2.1.2 i).1
theorem both_keys {Z₀ root holds} (y) (t) :
    Leaves (fun r => r.2.2.1 = t.2.1) (both (Y := under B X Z₀ root holds) y t) := by
  rcases y with z | x | x
  · exact NilasRoot.leaves_all _ fun _ => rfl
  · exact NilasRoot.leaves_all _ fun _ => rfl
  · have : Leaves (fun r => r.2.1 = t.2.1) ((leaf B X).host x t.2) := NilasRoot.leaves_all _ fun _ => rfl
    exact NilasRoot.leaves_map (NilasRoot.leaves_via this _)
theorem answer_known {Z₀ root holds} (x) (s : (under B X Z₀ root holds).game.σ) (k : Known s) :
    Leaves (fun r => Known r.2) ((under B X Z₀ root holds).game.answer x s) := by
  rcases x with z | x
  · exact NilasRoot.leaves_all _ fun _ => k
  · refine NilasRoot.leaves_map (leaves_mono (leaves_and (leaves_serve (Root.desk_known x s.1 k.1) both s.2)
      (leaves_serve_inv (I := fun t => t.2.1 = s.2.2.1) (fun y t ht => leaves_mono (both_keys y t) fun _ e => e.trans ht) _ rfl))
      fun r hr => ?_)
    exact ⟨hr.1.1 ▸ hr.1.2, by rw [hr.1.1, hr.2]; exact k.2⟩
theorem misled_le {Z₀ root holds} (own : OwnLists (B := B) (X := X) holds) (A) :
    misled (B := B) (X := X) (Z₀ := Z₀) (root := root) A ≤ (under B X Z₀ root holds).broken A := by
  rw [misled, Join.broken, Challenger.adv, Challenger.adv, pr_lazy, pr_lazy]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (Ladder.win_le_one ..)) ?_
  refine Ladder.win_bind_mono _ _ _ fun y hy => Ladder.win_bind_mono _ _ _ fun r hr => ?_
  have f₁ : Leaves (fun b => b.1.2 = fun i => (b.2.1.2 i).1) (leaf B X).first :=
    RangeKeys.leaves_any _ fun _ => RangeKeys.leaves_any _ fun _ => (rfl : _ = _)
  have f₂ : Leaves (fun y => Known y.2) (under B X Z₀ root holds).game.first :=
    NilasRoot.leaves_bind (NilasRoot.leaves_true _) fun a _ => NilasRoot.leaves_bind (NilasRoot.leaves_via f₁ _)
      fun b hb => And.intro (fun _ c => absurd c List.not_mem_nil) hb
  have k₀ : Known y.1.2 := leaves_support f₂ _ _ y hy
  have k : Known r.1.2 := leaves_support (leaves_serve_inv answer_known _ k₀) _ _ r hr
  unfold accepted
  cases (under B X Z₀ root holds).read r.1.1.1.m with
  | none => exact le_rfl
  | some f =>
    refine Ladder.win_bind_mono _ _ _ fun v _ => Ladder.win_bind_mono _ _ _ fun w _ => win_le_pure _ (p := pure _) (fun x => ⟨x.1, x.2.1,
      x.2.2.imp_right fun ⟨u, hu, e, e', b⟩ => ⟨u, hu, e, e', ?_, b⟩⟩) _ _
    have := own _ _ _ (e ▸ k.1 u hu) (let ⟨L, hL, _⟩ := b; ⟨L, hL⟩)
    rw [k.2] at this; exact this
theorem underRoot : UnderRoot := by
  intro G B X E w Z₀ root holds hB hE nd J
  have ok : J.Ok := plainFormat _ _ _ _ _ _ _ _ bytes_injective (noDraw_check nd)
  have ha (i x c m) : Ends true (fun _ => true) (approves (Y := J) i x c m) (G.D * w + 1) fun _ => True := by
    unfold approves; split_ifs
    · refine Ends.bind (b := 0) (ends_of_all ?_ (NilasRoot.leaves_true _)) ?_
      · exact Prog.Calls.bind_le (a := 1) (b := G.D * w) (Prog.Calls.call_one _) (fun _ =>
          .bind (b := 0) (calls_onH' (.each fun _ => hB.base.calls.2.2 ..)) fun _ => .pure _ 0) (by omega)
      · rintro (_ | f) - <;> trivial
    · trivial
  refine ⟨ok, fun all own w₀ hr => ⟨hr, works_leaf hB _ _, fun i x c m => ?_⟩, fun A => ?_⟩
  · cases all
    exacts [within_iff.2 (ha i x c m).weak, within_iff.2 (ha i x c m)]
  intro A'
  have main : J.broken A ≤ J.rootTerm A + Hashed.chance A' :=
    (composes J ok A).trans (add_le_add_right (forge_le hE _) _)
  refine ⟨fun own => misled_le own A, main, ?_⟩
  intro n m w₀ ⟨I, f₀, h₀⟩ hA
  simp only [within_iff] at f₀ h₀
  have moves (i) := ends_asHashed (k := n) (m := m) (i := i) (A := (toLeaf J Prod.fst fun o _ => o.2).run A) (!·.isHash) <| by
    rw [show (fun x => !(moveOf (B := B) (X := X) x).isHash) = Sum.elim (fun _ => false) fun _ => true from funext fun
      | .inl (.inl _) => rfl | .inl (.inr (.inl (.inl _))) => rfl | .inl (.inr (.inl (.inr _))) => rfl
      | .inl (.inr (.inr _)) => rfl | .inr x => by simpa [moveOf] using x.2]
    refine Ends.mono (calls_run (toLeaf J Prod.fst fun o _ => o.2) (w := 0) (w' := 0) (o := Move.toLeaf fun _ => true)
      (o' := fun _ => false) (fun _ => True) (fun _ => (silent _ _).map fun _ h => h) ?_ (fun _ _ h => h)
      (fun i => ⟨ends_of_all ((hA i).1.of_le ?_) (hA i).2, (ends_none _).mono (Nat.zero_le 0)⟩) i) (by simp)
    · rintro ((z | z | z) | x) s j
      iterate 3 exact ⟨le_rfl, fun _ => j⟩
      exact (leaf_moves _ _ _ x s).mono (Nat.le_add_right ..)
    · rintro (z | x | x | x) h <;> simp_all [Move.toLeaf]
  have asks : Hashed.Asks A' n m := ⟨fun i => (moves i).1.law, fun i => (moves i).2⟩
  refine ⟨asks, fun k hq i => (ends_asHashed (m := m) _ ?_).1.law, fun v hv => ?_⟩
  · rw [hash_moveOf]
    refine Ends.mono (calls_run (toLeaf J Prod.fst fun o _ => o.2) (w := w₀ + (G.D * w + 1)) (w' := w₀) (I ·.2)
      (fun _ => (ends_above (fun _ => le_rfl) (fun _ => le_rfl) f₀).map fun _ h => h) ?_ (fun _ _ h => h)
      (fun i => ⟨ends_of_all (hq i) (hA i).2, ends_of_all (hA i).1 (NilasRoot.leaves_true _)⟩) i) (by nlinarith)
    rintro ((z | z | z) | x) s j
    · exact ⟨le_rfl, fun _ => j⟩
    · exact ⟨Nat.zero_le _, fun _ => j⟩
    · exact ⟨le_rfl, fun _ => j⟩
    · exact (leaf_calls _ _ (own := false) ha h₀ x s j).mono (by simp)
  · obtain ⟨j, t⟩ := root.start
    obtain ⟨i, -⟩ := (leaf B X).start
    have hN : Sends Sum.isLeft A n := fun i => ((hA i).1.of_le (by rintro (_ | _) <;> simp)).law
    exact bounds_asHashed (A := (toLeaf J Prod.fst fun o _ => o.2).run A) (Hop.rulesPass _ _ _ _ _ _ _ _ _ _ _ _ (profile_leaf _ _)
      ⟨(⟨(j, i), []⟩, t)⟩ A v _ ((Hop.Pass.owns _ _ _ _ _ _ _ _ _ _ _ A n hN).1 _ _ (steps_leaf _ _ (own := false)
        (fun i x c m => (ha i x c m).weak) f₀.weak fun x s j => (h₀ x s j).weak)) hv)
theorem unforgeable (hR : UnderRoot) (hU : Lazy.Unforgeable) : Unforgeable := by
  intro G B X c E w Z₀ root holds hB hX hE nd own W eS μ fit J A n m w₀ v hw hA hv hp A' v₁ v₂
  obtain ⟨-, -, h⟩ := hR G B X E w Z₀ root holds hB hE nd
  obtain ⟨mis, main, rest⟩ := h A
  obtain ⟨asks, -, bounds⟩ := rest n m w₀ hw hA
  have top : misled A ≤ J.rootTerm A + Hashed.chance A' := (mis own).trans main
  have b := hU.2.2 G B X c E w hB hX W eS μ fit A' n m v₁ asks (bounds v hv) fun _ _ => hp _ _
  linarith
theorem atRows (hR : UnderRoot) (h1 : Hashed.AtRows) (h2 : Hashed.TightAtRows) : AtRows := by
  intro G B X c E w Z₀ root holds hB hX hE nd own row hrow most J A k n m w₀ t hw hA A' ht ht'
  obtain ⟨-, -, h⟩ := hR G B X E w Z₀ root holds hB hE nd
  obtain ⟨mis, main, rest⟩ := h A
  obtain ⟨asks, calls, -⟩ := rest n m w₀ hw fun i => (hA i).2
  have top : misled A ≤ J.rootTerm A + Hashed.chance A' := (mis own).trans main
  have b1 := h1 G B X c E w hB hX row hrow most A' _ n m t asks (calls k fun i => (hA i).1) ht ht'
  have b2 := h2 G B X c E w hB hX row hrow most A' _ n m t asks (calls k fun i => (hA i).1) ht ht'
  constructor <;> linarith
theorem stockMeets : StockMeets := fun _ _ _ e _ _ _ _ h => by simp only [e, h]
end RangeKeys.HashedRoot
