import RangeKeys.Statement.Root
import RangeKeys.Proof.GuardsCount
import RangeKeys.Proof.GuessEval
import RangeKeys.Proof.OuterFixed
import NilasRoot.Proof.Nilas
/-! # The game of range keys as a leaf -/
noncomputable section
namespace RangeKeys.Root
open Common NilasRoot Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q α β σ : Type} {R : Q → Type}

/-! ## Coins in a table -/
theorem kept_bind (p : O G α) (f : α → O G β) (T) : kept (p >>= f) T = kept p T >>= fun r => kept (f r.1) r.2 := by
  simp only [kept, Common.via_bind, serve_seq]
theorem kept_hash (p : P α) (T) : kept (p.via hash : O G α) T = (·, T) <$> onH p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (Sum.inl x)) (funext ih)
theorem kept_serve (h : (x : Q) → σ → O G (R x × σ)) (p : Prog Q R α) (s : σ) (T) :
    kept (p.serve h s) T = (fun r => ((r.1, r.2.1), r.2.2)) <$>
      p.serve (fun x (u : σ × Drawn G) => (fun r => (r.1.1, r.1.2, r.2)) <$> kept (h x u.1) u.2) (s, T) := by
  rw [kept, Common.via_serve, serve_serve_pair]; rfl
def spot : Point G → (Open G).Z ⊕ Label G | .h x => .inl (.inl x) | .g e op => .inl (.inr (e, op)) | .coins e => .inr e
def value : (z : Point G) → Two (Open G).V (fun _ => Coins G) (spot z) → z.Ans | .h _ => id | .g .. => id | .coins _ => id
theorem lazy_kept (p : O G α) :
    lazy (Open G).ν (Prod.fst <$> kept p fun _ => none) (fun _ => none) = lazy Point.law p fun _ => none := by
  rw [kept, lazy_keeps, show place (G := G) = fun z => value z <$> call (spot z) from funext fun z => by cases z <;> rfl,
    lazy_relabel Point.law _ spot value ?_ (fun z => by cases z <;> exact PMF.map_id _)]
  · congr 1; funext z; cases z <;> rfl
  · intro x y e; cases x <;> cases y <;> simp_all [spot]

/-! ## The law -/
def moveOf : (Open G).Z ⊕ (leaf G).Q → Move G | .inl (.inl x) => .hash x | .inl (.inr z) => .commit z.1 z.2 | .inr x => x.1
def replyOf : (x : (Open G).Z ⊕ (leaf G).Q) → (moveOf x).Reply → Two (Open G).V (leaf G).R x
  | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id
def forged (a : Rho × Mat) (o : Card G × Signed) : Forgery G :=
  ⟨Fields.key ⟨o.1.rho, o.1.t1, o.1.terms⟩ a o.2, o.1.terms, o.1.who, o.1.vouches, o.2.msg, o.2.sigs⟩
theorem asRange_eq (B : (leaf G).Adversary (Card G × Signed)) :
    asRange B = fun i => forged i.1 <$> (B i).via fun x => replyOf x <$> call (moveOf x) :=
  funext fun i => congrArg (fun g => _ <$> (B i).via g) (funext fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl)
/-- The leaf's answers, on the points of the game. -/
def answerO (a : Rho × Mat) (k : Pairs G) (x : (Open G).Z ⊕ (leaf G).Q) (s : State G) :
    O G (Two (Open G).V (leaf G).R x × State G) :=
  (fun r => (replyOf x r.1, r.2)) <$> (host a (moveOf x) s).via (below a.2 fun i => (k i).2)
/-- The leaf's last test. -/
def lastP (a : Rho × Mat) (k : Pairs G) (o : Card G × Signed) (s : State G) : P Prop :=
  testCard o.1 >>= fun x => x.elim (pure False) fun f => testSigned a f o.2 >>= fun ok =>
    pure (ok ∧ (leaf G).unapproved o.1 f o.2 ((a, k), s, fun _ => none))
def whole (B : (leaf G).Adversary (Card G × Signed)) (last : Rho × Mat → Pairs G → Card G × Signed → State G → P Prop) : O G Prop := do
  let a ← sample (unif (Rho × Mat)); let k ← (each G.N fun _ => G.Γ.keygen).via hash
  let r ← (B (a, fun i => (k i).1)).serve (answerO a k) .empty
  (last a k r.1 r.2).via hash
theorem forge_eq (B) : (leaf G).forge B = (lazy Point.law (whole B lastP) (fun _ => none) True).toReal := by
  rw [← lazy_kept, Leaf.forge, Challenger.adv, pr_lazy, win_lazy]
  congr 3
  simp only [whole, kept_bind, kept_hash, kept_serve, _root_.map_bind, bind_map_left, LawfulMonad.bind_assoc, pure_bind,
    Functor.map_map, id_map']
  refine congrArg (Prog.draw _) (funext fun a => congrArg (Prog.bind (onH (each G.N fun _ => G.Γ.keygen))) (funext fun k => ?_))
  show (B _).serve (leaf G).answer ((a, k), .empty, fun _ => none) >>= _ = _
  rw [serve_image (fun u : State G × Drawn G => ((a, k), u)) (H := (leaf G).answer)
    (h := fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> kept (answerO a k x u.1) u.2), bind_map_left]
  · refine congrArg _ (funext fun r => ?_)
    rw [lastP]
    refine Eq.trans (congrArg _ (funext ?_)) (Common.via_bind ..).symm
    rintro (_ | f)
    · rfl
    · rw [Option.elim_some, Option.elim_some, Common.via_bind]; rfl
  · rintro ((y | z) | x) u
    iterate 2 rfl
    simp only [answerO, kept, Common.via_map, Common.serve_map, Functor.map_map]
    rfl
/-- The game's last test. -/
def lastG (a : Rho × Mat) (k : Pairs G) (o : Card G × Signed) (s : State G) : P Prop :=
  (fun ok => Ending.Broken ⟨a, fun i => (k i).1, forged a o, ok, s⟩) <$> passes a (fun i => (k i).1) (forged a o)
theorem chance_eq (B : (leaf G).Adversary (Card G × Signed)) : chance (asRange B) Ending.Broken = (lazy Point.law (whole B lastG) (fun _ => none) True).toReal := by
  rw [chance]
  congr 3
  simp only [game, play, whole, _root_.map_bind, via_each, asRange_eq, Common.serve_map, Common.via_map,
    bind_map_left, lastG, bind_pure_comp, Functor.map_map]
  refine congrArg _ (funext fun a => congrArg _ (funext fun k => ?_))
  rw [Common.serve_via, Common.via_serve]
  congr 2
  funext x s
  simp only [Common.serve_map, serve_call, Common.via_map, answerO]
theorem each_coupled {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {n : ℕ} {S : Fin n → Prop} {f f' : Fin n → Prog Z V α}
    (h : ∀ i, S i → f i = f' i) :
    Coupled (fun v v' => ∀ i, S i → v i = v' i) 1 0 (fixed g (each n f)) (fixed g (each n f')) := by
  induction n with
  | zero => exact Coupled.pure fun i => i.elim0
  | succ n ih =>
    have one : Coupled (fun x x' => S 0 → x = x') 1 0 (fixed g (f 0)) (fixed g (f' 0)) := by
      by_cases c : S 0
      · rw [h 0 c]; exact coupled_weaken (Coupled.refl _) fun _ _ e _ => e
      · exact Coupled.of_forall _ fun _ _ _ x => absurd x c
    simp only [each_succ, Hop.fixed_bind, Hop.fixed_pure]
    simpa using one.bind fun x x' e => (ih (S := fun i => S i.succ) fun i => h i.succ).bind fun v v' e' =>
      Coupled.pure (Rel := fun v v' : Fin (n + 1) → α => ∀ i, S i → v i = v' i) (a := Fin.cons x v) (b := Fin.cons x' v')
        (Fin.cases e e')
theorem last_le (hE : Encoded G) (g : Bytes → Out) (a k o) (s : State G) :
    mean (fixed g (lastP a k o s)) ind ≤ mean (fixed g (lastG a k o s)) ind := by
  obtain ⟨c, sg⟩ := o
  by_cases hl : ∀ i, c.who i ∉ G.C → c.list (c.who i) = (k (c.who i)).1
  swap
  · refine le_trans (mean_le _ fun x hx => ?_) zero_le
    refine (ind_neg (RangeKeys.fixed_leaves g (P := Not) ?_ x hx)).le
    refine RangeKeys.leaves_any _ ?_
    rintro (_ | f)
    · exact id
    · exact RangeKeys.leaves_any _ fun _ x => hl x.2.1
  have e : G.str ⟨c.rho, 0, c.t1⟩ c.terms = G.str (forged a (c, sg)).pk c.terms := hE _ _ _ rfl
  simp only [lastP, lastG, testCard, passes, Hop.fixed_bind, Hop.fixed_map, Hop.fixed_pure, PMF.bind_bind, PMF.pure_bind,
    mean_bind, mean_map]
  have := each_coupled g (S := fun i => c.who i ∉ G.C)
    (f := fun i => G.Γ.verify (c.list (c.who i)) (G.str ⟨c.rho, 0, c.t1⟩ c.terms) (c.vouches i))
    (f' := fun i => G.Γ.verify (k (c.who i)).1 (G.str (forged a (c, sg)).pk c.terms) (c.vouches i)) fun i hi => by rw [hl i hi, e]
  refine le_of_le_of_eq (this _ _ (fun _ => mean_le_one _ ind_le_one) fun v v' hv => ?_) (by rw [one_mul, add_zero]; rfl)
  split
  · rename_i all
    simp only [Option.elim_some, testSigned, Hop.fixed_bind, Hop.fixed_pure, PMF.bind_bind, PMF.pure_bind, mean_bind, mean_pure]
    refine mean_mono _ fun ok _ => ind_mono fun x => ?_
    have y : (∀ i, c.who i ∉ G.C → v' i) ∧ ((forged a (c, sg)).pk.rho = a.1 → (forged a (c, sg)).pk.A = a.2) ∧ _ :=
      ⟨fun i hi => hv i hi ▸ all i, fun r => if_pos r, x.1⟩
    exact x.2.2.imp (And.intro y) (And.intro y)
  · exact (mean_pure ..).le.trans (ind_false.le.trans zero_le)
theorem fixed_hash (g : (z : Point G) → z.Ans) (p : P α) : fixed g (p.via hash) = fixed (fun x => g (.h x)) p :=
  fixed_via' g hash _ (fun _ => rfl) p
theorem forge_le (hE : Encoded G) (B) : (leaf G).forge B ≤ chance (asRange B) Ending.Broken := by
  rw [forge_eq, chance_eq, ← mean_ind_true, ← mean_ind_true]
  refine ENNReal.toReal_mono (mean_ne_top _ ind_le_one) (averaged _ _ _ _ _ _ _ ind ind fun g => ?_)
  show mean _ _ ≤ mean _ _
  simp only [whole, Hop.fixed_bind, mean_bind, fixed_hash]
  exact mean_mono _ fun a _ => mean_mono _ fun k _ => mean_mono _ fun r _ => last_le hE _ a k r.1 r.2

/-! ## The counts -/
theorem calls_of_spent {Q' : Type} {R' : Q' → Type} {c : Q → ℕ} {o : Q' → Bool} {g : (x : Q) → Prog Q' R' (R x)}
    (hg : ∀ x, (g x).Calls o (c x)) {p : Prog Q R α} {n : ℕ} (h : p.Spent c n) : (p.via g).Calls o n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact (hg x).bind_le (fun r => ih r (h.2 r)) (by have := h.1; omega)
/-- The points that are calls of an oracle. -/
def loud : Point G → Bool | .coins _ => false | _ => true
theorem calls_kept {p : O G α} {n : ℕ} (h : p.Calls loud n) (T) : (kept p T).Calls (fun _ => true) n := by
  refine (Prog.Calls.serve (o := Sum.isLeft) (k := 1) (fun x T => ?_)
    ((Prog.Calls.via (k := 1) (fun z => ?_) h).mono (one_mul n).le) T).mono (one_mul n).le
  · rcases x with x | x
    · exact .map (.call_one _)
    · rw [keeps]; split
      · trivial
      · exact .map (.sample _ _)
  · cases z <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem calls_onH {p : P α} {n : ℕ} (h : p.Calls (fun _ => true) n) : (onH p : (Open G).Code α).Calls (fun _ => true) n :=
  (Prog.Calls.via (k := 1) (fun _ => .call_one _) h).mono (one_mul n).le
variable {E : Fin G.f ↪ Party G} {w : ℕ}
theorem calls_below (hG : G.Fit E w) (A : Mat) (sk) (x) : (below (G := G) A sk x).Calls loud (Guard.cost w x) := by
  have coin (e : Label G) : (coins e).Calls loud 0 := .call_zero rfl 0
  have sh (κ l π v) : (shares (G := G) κ l π v).Calls loud 0 :=
    (Prog.Calls.each fun _ => .ite (.pure _ 0) (.map (coin _))).mono (by simp)
  rcases x with y | y
  · cases y with
    | hash x => exact .call_one _
    | commit e op => exact .call_one _
    | test e op => exact .map ((Prog.Calls.call_one _).mono one_le_two)
    | sealed e => exact .bind_le (coin e) (fun _ => .bind (b := 0) (.call_one _) fun _ => .pure _ 0) le_rfl
    | points e => exact .map (coin e)
    | spare e l => exact .map ((coin e).mono (Nat.zero_le _))
    | openings κ π v l => exact .map ((sh ..).mono (Nat.zero_le _))
    | response κ π v l c => exact .bind (b := 0) (sh ..) fun _ => .bind (b := 0) (sh ..) fun _ => .pure _ 0
  · exact (Prog.Calls.via (k := 1) (fun _ => .call_one _) (hG.calls.2.1 ..)).mono (one_mul w).le
theorem works_leaf (hG : G.Fit E w) (all : Bool) (c : (Open G).Z → Bool) : (leaf G).Works all c (stepCalls G w) := by
  have any {γ} {p : (Open G).Code γ} (h : p.Calls (fun _ => true) (stepCalls G w)) : Within all c p (stepCalls G w) := by
    have := ends_of_all (h.of_le (o₁ := c) fun _ _ => rfl) (NilasRoot.leaves_true _)
    cases all
    exacts [within_iff.2 this.weak, within_iff.2 this]
  refine ⟨fun _ => True, any (.sample_bind fun _ => .bind_le (b := 0) (calls_onH (.each fun _ => hG.calls.1))
    (fun _ => trivial) (by unfold stepCalls; omega)), fun x s _ => any (.map (calls_kept ?_ _))⟩
  exact calls_of_spent (calls_below hG _ _) (Guard.host_spent hG.size.1 w _ _ _)
theorem rangeLeaf : RangeLeaf := fun _ =>
  ⟨forge_le, fun _ _ hG => ⟨works_leaf hG _ _, fun c => hG.some_honest c.who.injective⟩⟩

/-! ## Under a root -/
theorem bytes_injective (h : Dig) : Injective (Fields.bytes h) := by
  rintro ⟨r, t, x⟩ ⟨r', t', x'⟩ e
  simp only [Fields.bytes, List.append_assoc, List.append_cancel_left_eq] at e
  obtain ⟨e₁, e₂⟩ := List.append_inj e (by simp [PK.length_encode])
  obtain ⟨a, b⟩ := PK.encode_inj e₁
  simp only at a b; rw [a, b, e₂]
theorem noDraw_check (h : ∀ pk m s, NoDraw (G.Γ.verify pk m s)) (c : Card G) : NoDraw (onH (testCard c) : (Open G).Code _) :=
  NilasRoot.noDraw_via (p := testCard c) (Hop.noDraw_bind (Hop.noDraw_each fun _ => h ..) fun _ => Hop.noDraw_pure _)
    fun _ => Hop.noDraw_call _
theorem ends_asRange {B : (leaf G).Adversary (Card G × Signed)} {i k m} (o : Move G → Bool)
    (h : Ends true (fun x => o (moveOf x)) (B i) k (·.2.sigs.length ≤ m)) :
    (asRange B i).Calls o k ∧ Leaves (·.sigs.length ≤ m) (asRange B i) := by
  rw [asRange_eq]
  refine Ends.onAll ((h.via fun _ => ?_).map fun _ h => h)
  exact ⟨le_rfl, fun _ => trivial⟩
/-- The output map of `asRange` reads the input, so the gains pass through a layer that keeps the input. -/
def translate (G : Setting) : Layer (leaf G).I (Two (Open G).V (leaf G).R) (Card G × Signed) ((Rho × Mat) × Keys G)
    (Move.Reply (G := G)) (Forgery G) where
  σ := Rho × Mat
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i, i.1)
  host x a := .ask (.inl (moveOf x)) fun r => .ret (replyOf x r, a)
  last o a := pure (forged a o)
theorem translate_run (B : (leaf G).Adversary (Card G × Signed)) : (translate G).run B = asRange B := by
  rw [asRange_eq]; funext i
  show Prod.fst <$> ((B i).serve (translate G).host i.1 >>= fun r => pure (forged r.2 r.1)).serve _ _ = _
  induction B i with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (moveOf x)) (funext fun r => ih _)
theorem hash_moveOf : (fun x => (moveOf (G := G) x).isHash) = Sum.isLeft := funext fun
  | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr x => by simpa [moveOf] using x.2
theorem own_translate (p : Prog _ (Two (Open G).V (leaf G).R) (Card G × Signed)) (a) :
    (translate G).Mine Sum.isLeft (onBelow Move.isHash) p a 0 := by
  induction p with
  | ret o => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih =>
    rw [Layer.Mine]; split
    · exact ih
    · rename_i h
      have : (moveOf x).isHash = false := (congrFun hash_moveOf x).trans (by simpa using h)
      refine ⟨(congrArg Bool.toNat this).le, fun r => ?_⟩
      show (translate G).Mine _ _ (k (replyOf x r)) a (0 - _)
      rw [Nat.zero_sub]; exact ih _
theorem bounds_asRange {B : (leaf G).Adversary (Card G × Signed)} {v : Rules} (h : v.Bounds Sum.isLeft B) :
    v.Bounds Move.isHash (asRange B) := by
  have := Hop.rulesPass _ _ _ _ _ _ _ _ (translate G) Sum.isLeft Move.isHash id (fun x a hx =>
    ⟨.ask (.inl (moveOf x)) fun r => .ret (replyOf x r), rfl, fun k => ⟨(congrFun hash_moveOf x).trans hx, le_rfl, fun _ => trivial⟩⟩)
    ⟨(0, 0)⟩ B v 0 (fun i => own_translate (B i) i.1) h
  rw [translate_run] at this
  simpa [Rules.under, Gains.under] using this
/-- Passes meet the policy, and the approvers' input holds the keys of the game. -/
def Known {h Z₀ root holds} (s : (under G h Z₀ root holds).game.σ) : Prop :=
  (∀ u ∈ s.1.passes, holds s.1.input u.move u.cert) ∧ s.1.input.2.2 = fun i => (s.2.2.1.2 i).1
theorem both_keys {h Z₀ root holds} (y) (t) :
    Leaves (fun r => r.2.2.1 = t.2.1) (both (Y := under G h Z₀ root holds) y t) := by
  rcases y with z | x | x
  · exact NilasRoot.leaves_all _ fun _ => rfl
  · exact NilasRoot.leaves_all _ fun _ => rfl
  · have : Leaves (fun r => r.2.1 = t.2.1) ((leaf G).host x t.2) := NilasRoot.leaves_all _ fun _ => rfl
    exact NilasRoot.leaves_map (NilasRoot.leaves_via this _)
theorem desk_known {Y : Join} (x : NilasRoot.Move Y) (u : Desk Y) (hu : ∀ p ∈ u.passes, Y.holds u.input p.move p.cert) :
    Leaves (fun r => r.2.input = u.input ∧ ∀ p ∈ r.2.passes, Y.holds u.input p.move p.cert) (desk x u) := by
  cases x with
  | root x => rw [desk]; split; exacts [NilasRoot.leaves_all _ fun _ => ⟨rfl, hu⟩, ⟨rfl, hu⟩]
  | leaf x => exact NilasRoot.leaves_all _ fun _ => ⟨rfl, hu⟩
  | approve x c =>
    rw [desk]
    cases Y.root.names x with
    | none => exact ⟨rfl, hu⟩
    | some n =>
      refine NilasRoot.leaves_bind (P := fun o => o ≠ none → Y.holds u.input x c) (NilasRoot.leaves_via ?_ _) ?_
      · unfold approves; split
        exacts [leaves_mono (NilasRoot.leaves_true _) fun _ _ _ => ‹_›, fun c => (c rfl).elim]
      · rintro (_ | f) ho
        · exact ⟨rfl, hu⟩
        · refine NilasRoot.leaves_all _ fun r => ?_
          dsimp only; split
          · exact ⟨rfl, fun p hp => (List.mem_cons.1 hp).elim (fun e => e ▸ ho (Option.some_ne_none f)) (hu p)⟩
          · exact ⟨rfl, hu⟩
theorem answer_known {h Z₀ root holds} (x) (s : (under G h Z₀ root holds).game.σ) (k : Known s) :
    Leaves (fun r => Known r.2) ((under G h Z₀ root holds).game.answer x s) := by
  rcases x with z | x
  · exact NilasRoot.leaves_all _ fun _ => k
  · refine NilasRoot.leaves_map (leaves_mono (leaves_and (leaves_serve (desk_known x s.1 k.1) both s.2)
      (leaves_serve_inv (I := fun t => t.2.1 = s.2.2.1) (fun y t ht => leaves_mono (both_keys y t) fun _ e => e.trans ht) _ rfl))
      fun r hr => ?_)
    exact ⟨hr.1.1 ▸ hr.1.2, by rw [hr.1.1, hr.2]; exact k.2⟩
theorem misled_le {h Z₀ root holds} (own : OwnList holds) (A) : misled (G := G) (h := h) (Z₀ := Z₀) (root := root) A ≤
    (under G h Z₀ root holds).broken A := by
  rw [misled, Join.broken, Challenger.adv, Challenger.adv, pr_lazy, pr_lazy]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (Ladder.win_le_one ..)) ?_
  refine Ladder.win_bind_mono _ _ _ fun y hy => Ladder.win_bind_mono _ _ _ fun r hr => ?_
  have f₁ : Leaves (fun b => b.1.2 = fun i => (b.2.1.2 i).1) (leaf G).first :=
    RangeKeys.leaves_any _ fun _ => RangeKeys.leaves_any _ fun _ => (rfl : _ = _)
  have f₂ : Leaves (fun y => Known y.2) (under G h Z₀ root holds).game.first :=
    NilasRoot.leaves_bind (NilasRoot.leaves_true _) fun a _ => NilasRoot.leaves_bind (NilasRoot.leaves_via f₁ _)
      fun b hb => And.intro (fun _ c => absurd c List.not_mem_nil) hb
  have k₀ : Known y.1.2 := leaves_support f₂ _ _ y hy
  have k : Known r.1.2 := leaves_support (leaves_serve_inv answer_known _ k₀) _ _ r hr
  unfold accepted
  cases (under G h Z₀ root holds).read r.1.1.1.m with
  | none => exact le_rfl
  | some f =>
    refine Ladder.win_bind_mono _ _ _ fun v _ => Ladder.win_bind_mono _ _ _ fun w _ => win_le_pure _ (p := pure _) (fun x => ⟨x.1, x.2.1,
      x.2.2.imp_right fun ⟨u, hu, e, e', b⟩ => ⟨u, hu, e, e', fun i hi => ?_, b⟩⟩) _ _
    exact (own _ _ _ (e ▸ k.1 u hu) _ hi).trans (congrFun k.2 _)
theorem underRoot (hU : Binds) : UnderRoot := by
  intro G E w h Z₀ root holds hG hE nd Y
  have ok : Y.Ok := plainFormat _ _ _ _ _ _ _ _ (bytes_injective h) (noDraw_check nd)
  have ha (i x c m) : Ends true (fun _ => true) (approves (Y := Y) i x c m) (G.D * w) fun _ => True := by
    unfold approves; split_ifs
    · refine Ends.bind (b := 0) (ends_of_all (calls_onH ?_) (NilasRoot.leaves_true _)) ?_
      · exact .bind (b := 0) (.each fun _ => hG.calls.2.2 ..) fun _ => .pure _ 0
      · rintro (_ | f) - <;> trivial
    · trivial
  refine ⟨ok, fun all own w₀ hr => ⟨hr, works_leaf hG _ _, fun i x c m => ?_⟩, fun A => ?_⟩
  · cases all
    exacts [within_iff.2 (ha i x c m).weak, within_iff.2 (ha i x c m)]
  intro B
  have main : Y.broken A ≤ Y.rootTerm A + chance B Ending.Broken :=
    (composes Y ok A).trans (add_le_add_right (forge_le hE _) _)
  refine ⟨fun own => misled_le own A, main, ?_⟩
  intro n m w₀ ⟨J, f₀, h₀⟩ hA
  simp only [within_iff] at f₀ h₀
  have moves (i) := ends_asRange (k := n) (m := m) (i := i) (B := (toLeaf Y Prod.fst fun o _ => o.2).run A) (!·.isHash) <| by
    rw [show (fun x => !(moveOf (G := G) x).isHash) = Sum.elim (fun _ => false) fun _ => true from funext fun
      | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr x => by simpa [moveOf] using x.2]
    refine Ends.mono (calls_run (toLeaf Y Prod.fst fun o _ => o.2) (w := 0) (w' := 0) (o := Move.toLeaf fun _ => true)
      (o' := fun _ => false) (fun _ => True) (fun _ => (silent _ _).map fun _ h => h) ?_ (fun _ _ h => h)
      (fun i => ⟨ends_of_all ((hA i).1.of_le ?_) (hA i).2, (ends_none _).mono (Nat.zero_le 0)⟩) i) (by simp)
    · rintro ((z | z | z) | x) s j
      iterate 3 exact ⟨le_rfl, fun _ => j⟩
      exact (leaf_moves _ _ _ x s).mono (Nat.le_add_right ..)
    · rintro (z | x | x | x) h <;> simp_all [Move.toLeaf]
  have asks : Asks B n m := ⟨fun i => (moves i).1.law, fun i => (moves i).2⟩
  refine ⟨asks, fun k hq i => (ends_asRange (m := m) _ ?_).1.law, fun v hv => ?_⟩
  · rw [hash_moveOf]
    refine Ends.mono (calls_run (toLeaf Y Prod.fst fun o _ => o.2) (w := w₀ + G.D * w) (w' := w₀) (J ·.2)
      (fun _ => (ends_above (fun _ => le_rfl) (fun _ => le_rfl) f₀).map fun _ h => h) ?_ (fun _ _ h => h)
      (fun i => ⟨ends_of_all (hq i) (hA i).2, ends_of_all (hA i).1 (NilasRoot.leaves_true _)⟩) i) (by nlinarith)
    rintro ((z | z | z) | x) s j
    · exact ⟨le_rfl, fun _ => j⟩
    · exact ⟨Nat.zero_le _, fun _ => j⟩
    · exact ⟨le_rfl, fun _ => j⟩
    · exact (leaf_calls _ _ (own := false) ha h₀ x s j).mono (by simp)
  · obtain ⟨j, t⟩ := root.start
    obtain ⟨i, -⟩ := (leaf G).start
    have hN : Sends Sum.isLeft A n := fun i => ((hA i).1.of_le (by rintro (_ | _) <;> simp)).law
    have b := bounds_asRange (B := (toLeaf Y Prod.fst fun o _ => o.2).run A) (Hop.rulesPass _ _ _ _ _ _ _ _ _ _ _ _ (profile_leaf _ _)
      ⟨(⟨(j, i), []⟩, t)⟩ A v _ ((Hop.Pass.owns _ _ _ _ _ _ _ _ _ _ _ A n hN).1 _ _ (steps_leaf _ _ (own := false)
        (fun i x c m => (ha i x c m).weak) f₀.weak fun x s j => (h₀ x s j).weak)) hv)
    exact ⟨b, fun W eS μ fit => main.trans (add_le_add_right ((hU.2.1 G E w hG B).2 W eS μ fit n m _ asks b) _)⟩
theorem stockMeets : StockMeets :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ => trivial, fun _ _ e _ _ _ h => by simp only [e, h]⟩
end RangeKeys.Root
