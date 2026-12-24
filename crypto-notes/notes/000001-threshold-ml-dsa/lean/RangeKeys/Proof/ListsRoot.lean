import RangeKeys.Statement.ListsRoot
import RangeKeys.Proof.FullRoot
/-! # The game with lists as a leaf -/
noncomputable section
namespace RangeKeys.ListsRoot
open Common NilasRoot RangeKeys.Lists RangeKeys.FullRoot Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Y : Pool G} {X : Full.Dealing G} {α β σ : Type}

/-! ## The law -/
abbrev Ring (Y : Pool G) := Fin Y.n → G.Γ.PK × G.Γ.SK
def moveOf : (Open G X).Z ⊕ (leaf Y X).Q → Lists.Move Y X
  | .inl (.inl x) => .hash x | .inl (.inr (.inl z)) => .commit z.1 z.2 | .inl (.inr (.inr z)) => .draw z.1 z.2
  | .inr x => x.1
def replyOf : (x : (Open G X).Z ⊕ (leaf Y X).Q) → (moveOf x).Reply → Two (Open G X).V (leaf Y X).R x
  | .inl (.inl _) => id | .inl (.inr (.inl _)) => id | .inl (.inr (.inr _)) => id | .inr _ => id
def forgedOf (a : Rho × Mat) (o : Card Y × Root.Signed) : Lists.Forgery Y := output a o.1 o.1.fields o.2
theorem asLists_eq (B : (leaf Y X).Adversary (Card Y × Root.Signed)) :
    asLists B = fun i => forgedOf i.1 <$> (B i).via fun x => replyOf x <$> call (moveOf x) :=
  funext fun i => congrArg (fun g => _ <$> (B i).via g) (funext fun
    | .inl (.inl _) => rfl | .inl (.inr (.inl _)) => rfl | .inl (.inr (.inr _)) => rfl | .inr _ => rfl)
def answerO (a : Rho × Mat) (k : Ring Y) (x : (Open G X).Z ⊕ (leaf Y X).Q) (s : Lists.State Y) :
    Full.Code G X (Two (Open G X).V (leaf Y X).R x × Lists.State Y) :=
  (fun r => (replyOf x r.1, r.2)) <$> (Lists.host a (moveOf x) s).via (Lists.below fun j => (k j).2)
def whole (B : (leaf Y X).Adversary (Card Y × Root.Signed))
    (last : Rho × Mat → Ring Y → Card Y × Root.Signed → Lists.State Y → P Prop) : Full.Code G X Prop := do
  let a ← sample (unif (Rho × Mat)); let k ← (each Y.n fun _ => G.Γ.keygen).via hashF
  let r ← (B (a, fun i => (k i).1)).serve (answerO a k) .empty
  (last a k r.1 r.2).via hashF
/-- The leaf's last test. -/
def lastP (a : Rho × Mat) (k : Ring Y) (o : Card Y × Root.Signed) (s : Lists.State Y) : P Prop :=
  testCard o.1 >>= fun x => x.elim (pure False) fun f => Root.testSigned a f.plain o.2 >>= fun ok =>
    pure (ok ∧ o.1.Own (fun j => (k j).1) ∧ #(s.held a (output a o.1 f o.2)) < o.2.sigs.length)
/-- The game's last test. -/
def lastG (a : Rho × Mat) (k : Ring Y) (o : Card Y × Root.Signed) (s : Lists.State Y) : P Prop :=
  (fun ok => ok ∧ #(s.held a (forgedOf a o)) < (forgedOf a o).sigs.length) <$> Lists.passes a (fun i => (k i).1) (forgedOf a o)
theorem forge_eq (B) : (leaf Y X).forge B = (lazy Full.Point.law (whole B lastP) (fun _ => none) True).toReal := by
  rw [← lazy_kept, Leaf.forge, Challenger.adv, pr_lazy, win_lazy]
  congr 3
  simp only [whole, kept_bind, kept_hash, kept_serve, _root_.map_bind, bind_map_left, LawfulMonad.bind_assoc, pure_bind,
    Functor.map_map, id_map']
  refine congrArg (Prog.draw _) (funext fun a => ?_)
  simp only [ret_bind, via_ret, serve_ret]
  refine congrArg (Prog.bind (FullRoot.onH (each Y.n fun _ => G.Γ.keygen))) (funext fun k => ?_)
  show (B _).serve (leaf Y X).answer ((a, k), .empty, fun _ => none) >>= _ = _
  rw [serve_image (fun u : Lists.State Y × Drawn G X => ((a, k), u)) (H := (leaf Y X).answer)
    (h := fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> kept (answerO a k x u.1) u.2), bind_map_left]
  · refine congrArg _ (funext fun r => ?_)
    rw [lastP]
    refine Eq.trans (congrArg _ (funext ?_)) (Common.via_bind ..).symm
    rintro (_ | f)
    · rfl
    · rw [Option.elim_some, Option.elim_some, Common.via_bind]; rfl
  · rintro ((y | z | z) | x) u
    iterate 3 rfl
    simp only [answerO, kept, Common.via_map, Common.serve_map, Functor.map_map]
    rfl
theorem chance_eq (B : (leaf Y X).Adversary (Card Y × Root.Signed)) :
    Lists.chance (asLists B) = (lazy Full.Point.law (whole B lastG) (fun _ => none) True).toReal := by
  rw [Lists.chance]
  congr 3
  simp only [Lists.game, whole, via_each, asLists_eq, Common.serve_map, Common.via_map, bind_map_left, lastG, bind_pure_comp]
  refine congrArg _ (funext fun a => congrArg _ (funext fun k => ?_))
  rw [Common.serve_via, Common.via_serve]
  congr 2
  funext x s
  simp only [Common.serve_map, serve_call, Common.via_map, answerO]
theorem each_implies {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {n : ℕ} {f f' : Fin n → Prog Z V Prop}
    (h : ∀ i, Coupled (fun x y => x → y) 1 0 (fixed g (f i)) (fixed g (f' i))) :
    Coupled (fun v v' => ∀ i, v i → v' i) 1 0 (fixed g (each n f)) (fixed g (each n f')) := by
  induction n with
  | zero => exact Coupled.pure fun i => i.elim0
  | succ n ih =>
    simp only [each_succ, Hop.fixed_bind, Hop.fixed_pure]
    simpa using (h 0).bind fun x x' e => (ih fun i => h i.succ).bind fun v v' e' =>
      Coupled.pure (Rel := fun v v' : Fin (n + 1) → Prop => ∀ i, v i → v' i) (a := Fin.cons x v) (b := Fin.cons x' v')
        (Fin.cases e e')
theorem last_le (hE : Encoded Y) (g : Bytes → Out) (a) (k : Ring Y) (o) (s : Lists.State Y) :
    mean (fixed g (lastP a k o s)) ind ≤ mean (fixed g (lastG a k o s)) ind := by
  obtain ⟨c, sg⟩ := o
  by_cases hl : c.Own fun j => (k j).1
  swap
  · refine le_trans (mean_le _ fun x hx => ?_) zero_le
    refine (ind_neg (RangeKeys.fixed_leaves g (P := Not) ?_ x hx)).le
    refine RangeKeys.leaves_any _ ?_
    rintro (_ | f)
    · exact id
    · exact RangeKeys.leaves_any _ fun _ x => hl x.2.1
  have e : c.fields.bytes = Y.str (forgedOf a (c, sg)).L (forgedOf a (c, sg)).pk := hE _ _ _ rfl
  simp only [lastP, lastG, testCard, Lists.passes, Hop.fixed_bind, Hop.fixed_map, Hop.fixed_pure, PMF.bind_bind, PMF.pure_bind,
    mean_bind, mean_map]
  have := each_implies g
    (f := fun i => G.Γ.verify (c.keys (c.who i)) c.fields.bytes (c.vouches i))
    (f' := fun i => (c.L.1 (c.who i)).elim (pure True) fun j =>
      G.Γ.verify (k j).1 (Y.str (forgedOf a (c, sg)).L (forgedOf a (c, sg)).pk) (c.vouches i)) fun i => by
        cases hj : c.L.1 (c.who i) with
        | none => exact Coupled.of_forall _ fun y hy _ _ => ((PMF.mem_support_pure_iff True y).1 hy).symm ▸ trivial
        | some j => rw [Option.elim_some, hl.2 _ _ hj, e]; exact coupled_weaken (Coupled.refl _) fun _ _ e h => e ▸ h
  refine le_of_le_of_eq (this _ _ (fun _ => mean_le_one _ ind_le_one) fun v v' hv => ?_) (by rw [one_mul, add_zero]; rfl)
  split
  · rename_i all
    simp only [Option.elim_some, Root.testSigned, Hop.fixed_bind, Hop.fixed_pure, PMF.bind_bind, PMF.pure_bind, mean_bind, mean_pure]
    refine mean_mono _ fun ok _ => ind_mono fun x => ?_
    exact ⟨⟨hl.1, fun i => hv i (all i), fun r => if_pos r, x.1⟩, x.2.2⟩
  · exact (mean_pure ..).le.trans (ind_false.le.trans zero_le)
theorem forge_le (hE : Encoded Y) (B) : (leaf Y X).forge B ≤ Lists.chance (asLists B) := by
  rw [forge_eq, chance_eq, ← mean_ind_true, ← mean_ind_true]
  refine ENNReal.toReal_mono (mean_ne_top _ ind_le_one) (averaged _ _ _ _ _ _ _ ind ind fun g => ?_)
  show mean _ _ ≤ mean _ _
  simp only [whole, Hop.fixed_bind, mean_bind, fixed_hashF]
  exact mean_mono _ fun a _ => mean_mono _ fun k _ => mean_mono _ fun r _ => last_le hE _ a k r.1 r.2

/-! ## The counts -/
variable {E : Fin G.f ↪ Party G} {w : ℕ}
theorem loud_onH {p : P α} {n : ℕ} (h : p.Calls (fun _ => true) n) : (Lists.onH p : Full.Code G X α).Calls loudF n :=
  (Prog.Calls.via (k := 1) (fun _ => .call_one _) h).mono (one_mul n).le
theorem up_below (sk : Fin Y.n → G.Γ.SK) (p : Full.Code G X α) : (up (Y := Y) p).via (Lists.below sk) = p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem common_loud (L : Listing Y) {p : Full.Code L.on (dealing X L) α} {n : ℕ} (h : p.Calls loudF n) :
    (p.via (common L) : Full.Code G X α).Calls loudF n :=
  (Prog.Calls.via (k := 1) (fun z => by cases z <;> exact ⟨le_rfl, fun _ => trivial⟩) h).mono (one_mul n).le
theorem host_loud (hY : Y.Fit E w) (a : Rho × Mat) (sk) (x : Lists.Move Y X) (hx : ¬ x.isHash) (s : Lists.State Y) :
    ((Lists.host a x s).via (Lists.below sk)).Calls loudF (stepCalls Y w) := by
  cases x with
  | hash _ => exact absurd rfl hx
  | commit _ _ => exact absurd rfl hx
  | draw _ _ => exact absurd rfl hx
  | «open» κ L => trivial
  | turn L κ t =>
    simp only [Lists.host]; split
    · rw [Common.via_map, up_below]
      refine .map ((common_loud L (full_loud (G := L.on) (w := 0) hY.base.size.1 (fun _ _ => trivial) a _ _ ?_ _)).mono ?_)
      · cases t <;> exact Bool.false_ne_true
      · unfold stepCalls FullRoot.stepCalls; simp
    · trivial
  | sign j m =>
    simp only [Lists.host]; split
    · rw [Common.via_map]
      refine .map (Prog.Calls.bind_le (b := 0) (loud_onH (hY.base.calls.2.1 ..)) (fun _ => trivial) ?_)
      unfold stepCalls; nlinarith
    · trivial
theorem works_leaf (hY : Y.Fit E w) (all : Bool) (c : (Open G X).Z → Bool) : (leaf Y X).Works all c (stepCalls Y w) := by
  have any {γ} {p : (Open G X).Code γ} (h : p.Calls (fun _ => true) (stepCalls Y w)) : Within all c p (stepCalls Y w) := by
    have := ends_of_all (h.of_le (o₁ := c) fun _ _ => rfl) (NilasRoot.leaves_true _)
    cases all
    exacts [within_iff.2 this.weak, within_iff.2 this]
  have hw : Y.n * w ≤ stepCalls Y w := by unfold stepCalls; nlinarith
  refine ⟨fun _ => True, any (.sample_bind fun _ => .bind_le (b := 0) (calls_onH (.each fun _ => hY.base.calls.1))
    (fun _ => trivial) hw), fun x s _ => any (.map (calls_keptF (host_loud hY _ _ x.1 x.2 _) _))⟩
theorem test_fields (c : Card Y) : Leaves (fun o => ∀ f ∈ o, f = c.fields) (testCard c) := by
  refine RangeKeys.leaves_any _ fun v f hf => ?_
  split at hf
  · exact (Option.some.inj hf).symm
  · cases hf
theorem listsLeaf : ListsLeaf := fun _ _ _ => ⟨forge_le, fun _ _ hY => works_leaf hY _ _, test_fields⟩

/-! ## Under a root -/
theorem ends_asLists {B : (leaf Y X).Adversary (Card Y × Root.Signed)} {i k m} (o : Lists.Move Y X → Bool)
    (h : Ends true (fun x => o (moveOf x)) (B i) k (·.2.sigs.length ≤ m)) :
    (asLists B i).Calls o k ∧ Leaves (·.sigs.length ≤ m) (asLists B i) := by
  rw [asLists_eq]
  refine Ends.onAll ((h.via fun _ => ?_).map fun _ h => h)
  exact ⟨le_rfl, fun _ => trivial⟩
/-- The output map of `asLists` reads the input, so the gains pass through a layer that keeps the input. -/
def translate (Y : Pool G) (X : Full.Dealing G) : Layer (leaf Y X).I (Two (Open G X).V (leaf Y X).R) (Card Y × Root.Signed)
    ((Rho × Mat) × (Fin Y.n → G.Γ.PK)) (Lists.Move.Reply (Y := Y) (X := X)) (Lists.Forgery Y) where
  σ := Rho × Mat
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i, i.1)
  host x a := .ask (.inl (moveOf x)) fun r => .ret (replyOf x r, a)
  last o a := pure (forgedOf a o)
theorem translate_run (B : (leaf Y X).Adversary (Card Y × Root.Signed)) : (translate Y X).run B = asLists B := by
  rw [asLists_eq]; funext i
  show Prod.fst <$> ((B i).serve (translate Y X).host i.1 >>= fun r => pure (forgedOf r.2 r.1)).serve _ _ = _
  induction B i with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (moveOf x)) (funext fun r => ih _)
theorem hash_moveOf : (fun x => (moveOf (Y := Y) (X := X) x).isHash) = Sum.isLeft := funext fun
  | .inl (.inl _) => rfl | .inl (.inr (.inl _)) => rfl | .inl (.inr (.inr _)) => rfl | .inr x => by simpa [moveOf] using x.2
theorem own_translate (p : Prog _ (Two (Open G X).V (leaf Y X).R) (Card Y × Root.Signed)) (a) :
    (translate Y X).Mine Sum.isLeft (onBelow Lists.Move.isHash) p a 0 := by
  induction p with
  | ret o => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih =>
    rw [Layer.Mine]; split
    · exact ih
    · rename_i h
      have : (moveOf x).isHash = false := (congrFun hash_moveOf x).trans (by simpa using h)
      refine ⟨(congrArg Bool.toNat this).le, fun r => ?_⟩
      show (translate Y X).Mine _ _ (k (replyOf x r)) a (0 - _)
      rw [Nat.zero_sub]; exact ih _
theorem bounds_asLists {B : (leaf Y X).Adversary (Card Y × Root.Signed)} {v : Rules} (h : v.Bounds Sum.isLeft B) :
    v.Bounds Lists.Move.isHash (asLists B) := by
  have := Hop.rulesPass _ _ _ _ _ _ _ _ (translate Y X) Sum.isLeft Lists.Move.isHash id (fun x a hx =>
    ⟨.ask (.inl (moveOf x)) fun r => .ret (replyOf x r), rfl, fun k => ⟨(congrFun hash_moveOf x).trans hx, le_rfl, fun _ => trivial⟩⟩)
    ⟨(0, 0)⟩ B v 0 (fun i => own_translate (B i) i.1) h
  rw [translate_run] at this
  simpa [Rules.under, Gains.under] using this
theorem noDraw_check (h : ∀ pk m s, NoDraw (G.Γ.verify pk m s)) (c : Card Y) :
    NoDraw (FullRoot.onH (testCard c) : (Open G X).Code _) :=
  NilasRoot.noDraw_via (p := testCard c) (Hop.noDraw_bind (Hop.noDraw_each fun _ => h ..) fun _ => Hop.noDraw_pure _)
    fun _ => Hop.noDraw_call _
theorem bytes_injective (hY : Y.Fit E w) : Injective (Fields.bytes (Y := Y)) := by
  rintro ⟨L, r, t⟩ ⟨L', r', t'⟩ e
  obtain ⟨e₁, e₂⟩ := hY.names _ _ _ _ e
  obtain ⟨a, b⟩ := PK.encode_inj e₂
  simp only at e₁ a b; rw [e₁, a, b]
/-- Passes meet the policy, and the approvers' input holds the keys of the game. -/
def Known {Z₀ root holds} (s : (under Y X Z₀ root holds).game.σ) : Prop :=
  (∀ u ∈ s.1.passes, holds s.1.input u.move u.cert) ∧ s.1.input.2.2 = fun i => (s.2.2.1.2 i).1
theorem both_keys {Z₀ root holds} (y) (t) :
    Leaves (fun r => r.2.2.1 = t.2.1) (both (Y := under Y X Z₀ root holds) y t) := by
  rcases y with z | x | x
  · exact NilasRoot.leaves_all _ fun _ => rfl
  · exact NilasRoot.leaves_all _ fun _ => rfl
  · have : Leaves (fun r => r.2.1 = t.2.1) ((leaf Y X).host x t.2) := NilasRoot.leaves_all _ fun _ => rfl
    exact NilasRoot.leaves_map (NilasRoot.leaves_via this _)
theorem answer_known {Z₀ root holds} (x) (s : (under Y X Z₀ root holds).game.σ) (k : Known s) :
    Leaves (fun r => Known r.2) ((under Y X Z₀ root holds).game.answer x s) := by
  rcases x with z | x
  · exact NilasRoot.leaves_all _ fun _ => k
  · refine NilasRoot.leaves_map (leaves_mono (leaves_and (leaves_serve (Root.desk_known x s.1 k.1) both s.2)
      (leaves_serve_inv (I := fun t => t.2.1 = s.2.2.1) (fun y t ht => leaves_mono (both_keys y t) fun _ e => e.trans ht) _ rfl))
      fun r hr => ?_)
    exact ⟨hr.1.1 ▸ hr.1.2, by rw [hr.1.1, hr.2]; exact k.2⟩
theorem misled_le {Z₀ root holds} (own : OwnLists (Y := Y) (X := X) holds) (A) :
    misled (Y := Y) (X := X) (Z₀ := Z₀) (root := root) A ≤ (under Y X Z₀ root holds).broken A := by
  rw [misled, Join.broken, Challenger.adv, Challenger.adv, pr_lazy, pr_lazy]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (Ladder.win_le_one ..)) ?_
  refine Ladder.win_bind_mono _ _ _ fun y hy => Ladder.win_bind_mono _ _ _ fun r hr => ?_
  have f₁ : Leaves (fun b => b.1.2 = fun i => (b.2.1.2 i).1) (leaf Y X).first :=
    RangeKeys.leaves_any _ fun _ => RangeKeys.leaves_any _ fun _ => (rfl : _ = _)
  have f₂ : Leaves (fun y => Known y.2) (under Y X Z₀ root holds).game.first :=
    NilasRoot.leaves_bind (NilasRoot.leaves_true _) fun a _ => NilasRoot.leaves_bind (NilasRoot.leaves_via f₁ _)
      fun b hb => And.intro (fun _ c => absurd c List.not_mem_nil) hb
  have k₀ : Known y.1.2 := leaves_support f₂ _ _ y hy
  have k : Known r.1.2 := leaves_support (leaves_serve_inv answer_known _ k₀) _ _ r hr
  unfold accepted
  cases (under Y X Z₀ root holds).read r.1.1.1.m with
  | none => exact le_rfl
  | some f =>
    refine Ladder.win_bind_mono _ _ _ fun v _ => Ladder.win_bind_mono _ _ _ fun w _ => win_le_pure _ (p := pure _) (fun x => ⟨x.1, x.2.1,
      x.2.2.imp_right fun ⟨u, hu, e, e', b⟩ => ⟨u, hu, e, e', ?_, b⟩⟩) _ _
    have := own _ _ _ (e ▸ k.1 u hu)
    rw [k.2] at this; exact this
theorem underRoot (hU : Lists.Unforgeable) (hT : Tight.ListsRules) : UnderRoot := by
  intro G Y X E w Z₀ root holds hY hX hE nd J
  have hG := hY.base
  have ok : J.Ok := plainFormat _ _ _ _ _ _ _ _ (bytes_injective hY) (noDraw_check nd)
  have ha (i x c m) : Ends true (fun _ => true) (approves (Y := J) i x c m) (G.D * w) fun _ => True := by
    unfold approves; split_ifs
    · refine Ends.bind (b := 0) (ends_of_all (calls_onH ?_) (NilasRoot.leaves_true _)) ?_
      · exact .bind (b := 0) (.each fun _ => hG.calls.2.2 ..) fun _ => .pure _ 0
      · rintro (_ | f) - <;> trivial
    · trivial
  refine ⟨ok, fun all own w₀ hr => ⟨hr, works_leaf hY _ _, fun i x c m => ?_⟩, fun A => ?_⟩
  · cases all
    exacts [within_iff.2 (ha i x c m).weak, within_iff.2 (ha i x c m)]
  intro B
  have main : J.broken A ≤ J.rootTerm A + Lists.chance B :=
    (composes J ok A).trans (add_le_add_right (forge_le hE _) _)
  refine ⟨fun own => misled_le own A, main, ?_⟩
  intro n m w₀ ⟨I, f₀, h₀⟩ hA
  simp only [within_iff] at f₀ h₀
  have moves (i) := ends_asLists (k := n) (m := m) (i := i) (B := (toLeaf J Prod.fst fun o _ => o.2).run A) (!·.isHash) <| by
    rw [show (fun x => !(moveOf (Y := Y) (X := X) x).isHash) = Sum.elim (fun _ => false) fun _ => true from funext fun
      | .inl (.inl _) => rfl | .inl (.inr (.inl _)) => rfl | .inl (.inr (.inr _)) => rfl | .inr x => by simpa [moveOf] using x.2]
    refine Ends.mono (calls_run (toLeaf J Prod.fst fun o _ => o.2) (w := 0) (w' := 0) (o := Move.toLeaf fun _ => true)
      (o' := fun _ => false) (fun _ => True) (fun _ => (silent _ _).map fun _ h => h) ?_ (fun _ _ h => h)
      (fun i => ⟨ends_of_all ((hA i).1.of_le ?_) (hA i).2, (ends_none _).mono (Nat.zero_le 0)⟩) i) (by simp)
    · rintro ((z | z | z) | x) s j
      iterate 3 exact ⟨le_rfl, fun _ => j⟩
      exact (leaf_moves _ _ _ x s).mono (Nat.le_add_right ..)
    · rintro (z | x | x | x) h <;> simp_all [Move.toLeaf]
  have asks : Lists.Asks B n m := ⟨fun i => (moves i).1.law, fun i => (moves i).2⟩
  refine ⟨asks, fun k hq i => (ends_asLists (m := m) _ ?_).1.law, fun v hv => ?_⟩
  · rw [hash_moveOf]
    refine Ends.mono (calls_run (toLeaf J Prod.fst fun o _ => o.2) (w := w₀ + G.D * w) (w' := w₀) (I ·.2)
      (fun _ => (ends_above (fun _ => le_rfl) (fun _ => le_rfl) f₀).map fun _ h => h) ?_ (fun _ _ h => h)
      (fun i => ⟨ends_of_all (hq i) (hA i).2, ends_of_all (hA i).1 (NilasRoot.leaves_true _)⟩) i) (by nlinarith)
    rintro ((z | z | z) | x) s j
    · exact ⟨le_rfl, fun _ => j⟩
    · exact ⟨Nat.zero_le _, fun _ => j⟩
    · exact ⟨le_rfl, fun _ => j⟩
    · exact (leaf_calls _ _ (own := false) ha h₀ x s j).mono (by simp)
  · obtain ⟨j, t⟩ := root.start
    obtain ⟨i, -⟩ := (leaf Y X).start
    have hN : Sends Sum.isLeft A n := fun i => ((hA i).1.of_le (by rintro (_ | _) <;> simp)).law
    have b := bounds_asLists (B := (toLeaf J Prod.fst fun o _ => o.2).run A) (Hop.rulesPass _ _ _ _ _ _ _ _ _ _ _ _ (profile_leaf _ _)
      ⟨(⟨(j, i), []⟩, t)⟩ A v _ ((Hop.Pass.owns _ _ _ _ _ _ _ _ _ _ _ A n hN).1 _ _ (steps_leaf _ _ (own := false)
        (fun i x c m => (ha i x c m).weak) f₀.weak fun x s j => (h₀ x s j).weak)) hv)
    exact ⟨b, fun W eS μ fit => ⟨main.trans (add_le_add_right (hU G Y X E w hY hX W eS μ fit B n m _ asks b) _),
      fun σ0 sp => main.trans (add_le_add_right (hT G Y X E w hY hX W σ0 eS μ fit sp B n m _ asks b) _)⟩⟩
theorem atRows (hR : UnderRoot) (h1 : Lists.AtRows) (h2 : Tight.ListsAtRows) : AtRows := by
  intro G Y X E w Z₀ root holds hY hX hE nd own row hrow most J A k n m w₀ hw hA B c outer
  obtain ⟨-, -, h⟩ := hR G Y X E w Z₀ root holds hY hX hE nd
  obtain ⟨mis, main, rest⟩ := h A
  obtain ⟨asks, calls, -⟩ := rest n m w₀ hw fun i => (hA i).2
  have top : misled A ≤ J.rootTerm A + Lists.chance B := (mis own).trans main
  intro hc
  have b1 := h1 G Y X E w hY hX row hrow most B _ n m asks (calls k fun i => (hA i).1) hc
  have b2 := h2 G Y X E w hY hX row hrow most B _ n m asks (calls k fun i => (hA i).1) hc
  simp only [outer]; constructor <;> linarith
theorem stockMeets : StockMeets := fun _ _ _ _ e _ _ _ h => by simp only [e, h]
end RangeKeys.ListsRoot
