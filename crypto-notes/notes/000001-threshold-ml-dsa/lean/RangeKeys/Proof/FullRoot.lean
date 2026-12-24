import RangeKeys.Statement.FullRoot
import RangeKeys.Proof.Root
import RangeKeys.Proof.QuantumCount
import RangeKeys.Proof.FullMore
/-! # The game with seeds as a leaf -/
noncomputable section
namespace RangeKeys.FullRoot
open Common NilasRoot RangeKeys.Root Classical Finset Function
open scoped ENNReal
variable {G : Setting} {X : Full.Dealing G} {Q α β σ : Type} {R : Q → Type}

/-! ## Coins in a table -/
def hashF (x : Bytes) : Full.Code G X Out := Full.read (.h x)
theorem kept_bind (p : Full.Code G X α) (f : α → Full.Code G X β) (T) :
    kept (p >>= f) T = kept p T >>= fun r => kept (f r.1) r.2 := by
  simp only [kept, Common.via_bind, serve_seq]
theorem kept_hash (p : P α) (T) : kept (p.via hashF : Full.Code G X α) T = (·, T) <$> onH p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (Sum.inl x)) (funext ih)
theorem kept_serve (h : (x : Q) → σ → Full.Code G X (R x × σ)) (p : Prog Q R α) (s : σ) (T) :
    kept (p.serve h s) T = (fun r => ((r.1, r.2.1), r.2.2)) <$>
      p.serve (fun x (u : σ × Drawn G X) => (fun r => (r.1.1, r.1.2, r.2)) <$> kept (h x u.1) u.2) (s, T) := by
  rw [kept, Common.via_serve, serve_serve_pair]; rfl
def spot : Full.Point G X → (Open G X).Z ⊕ Coin G
  | .h x => .inl (.inl x) | .g e op => .inl (.inr (.inl (e, op))) | .draw e σ => .inl (.inr (.inr (e, σ)))
  | .seed e => .inr (.seed e) | .coef e => .inr (.coef e) | .mask κ i => .inr (.mask κ i)
def value : (z : Full.Point G X) → Two (Open G X).V (Coin.Ans X) (spot z) → z.Ans
  | .h _ => id | .g .. => id | .draw .. => id | .seed _ => id | .coef _ => id | .mask .. => id
theorem lazy_kept (p : Full.Code G X α) :
    lazy (Open G X).ν (Prod.fst <$> kept p fun _ => none) (fun _ => none) = lazy Full.Point.law p fun _ => none := by
  rw [kept, lazy_keeps, show place (G := G) (X := X) = fun z => value z <$> call (spot z) from funext fun z => by cases z <;> rfl,
    lazy_relabel Full.Point.law _ spot value ?_ (fun z => by cases z <;> exact PMF.map_id _)]
  · congr 1; funext z; rcases z with (_ | _ | _) | _ <;> rfl
  · intro x y e; cases x <;> cases y <;> simp_all [spot]

instance countableFull : ∀ z : Full.Point G X, Countable z.Ans
  | .h _ | .g .. | .draw .. | .seed _ | .coef _ | .mask .. => by dsimp only [Full.Point.Ans]; infer_instance

/-! ## The law -/
def moveOf : (Open G X).Z ⊕ (leaf G X).Q → Full.Move G X
  | .inl (.inl x) => .base (.hash x) | .inl (.inr (.inl z)) => .base (.commit z.1 z.2) | .inl (.inr (.inr z)) => .draw z.1 z.2
  | .inr x => x.1
def replyOf : (x : (Open G X).Z ⊕ (leaf G X).Q) → (moveOf x).Reply → Two (Open G X).V (leaf G X).R x
  | .inl (.inl _) => id | .inl (.inr (.inl _)) => id | .inl (.inr (.inr _)) => id | .inr _ => id
theorem asFull_eq (B : (leaf G X).Adversary (Card G × Root.Signed)) :
    asFull B = fun i => forged i.1 <$> (B i).via fun x => replyOf x <$> call (moveOf x) :=
  funext fun i => congrArg (fun g => _ <$> (B i).via g) (funext fun
    | .inl (.inl _) => rfl | .inl (.inr (.inl _)) => rfl | .inl (.inr (.inr _)) => rfl | .inr _ => rfl)
def answerO (a : Rho × Mat) (k : Pairs G) (x : (Open G X).Z ⊕ (leaf G X).Q) (s : Full.State G) :
    Full.Code G X (Two (Open G X).V (leaf G X).R x × Full.State G) :=
  (fun r => (replyOf x r.1, r.2)) <$> Full.host a (fun i => (k i).2) (moveOf x) s
def whole (B : (leaf G X).Adversary (Card G × Root.Signed))
    (last : Rho × Mat → Pairs G → Card G × Root.Signed → State G → P Prop) : Full.Code G X Prop := do
  let a ← sample (unif (Rho × Mat)); let k ← (each G.N fun _ => G.Γ.keygen).via hashF
  let r ← (B (a, fun i => (k i).1)).serve (answerO a k) (.empty, ∅)
  (last a k r.1 r.2.1).via hashF
theorem ret_bind {Q' : Type} {R' : Q' → Type} (a : α) (k : α → Prog Q' R' β) : (Prog.ret a).bind k = k a := rfl
theorem via_ret {Q' Q'' : Type} {R' : Q' → Type} {R'' : Q'' → Type} (a : α) (g : (x : Q') → Prog Q'' R'' (R' x)) :
    (Prog.ret a : Prog Q' R' α).via g = .ret a := rfl
theorem serve_ret {Q' Q'' : Type} {R' : Q' → Type} {R'' : Q'' → Type} (a : α) (h : (x : Q') → σ → Prog Q'' R'' (R' x × σ)) (s : σ) :
    (Prog.ret a : Prog Q' R' α).serve h s = .ret (a, s) := rfl
theorem forge_eq (B) : (leaf G X).forge B = (lazy Full.Point.law (whole B lastP) (fun _ => none) True).toReal := by
  rw [← lazy_kept, Leaf.forge, Challenger.adv, pr_lazy, win_lazy]
  congr 3
  simp only [whole, kept_bind, kept_hash, kept_serve, _root_.map_bind, bind_map_left, LawfulMonad.bind_assoc, pure_bind,
    Functor.map_map, id_map']
  refine congrArg (Prog.draw _) (funext fun a => ?_)
  simp only [ret_bind, via_ret, serve_ret]
  refine congrArg (Prog.bind (onH (each G.N fun _ => G.Γ.keygen))) (funext fun k => ?_)
  show (B _).serve (leaf G X).answer ((a, k), (.empty, ∅), fun _ => none) >>= _ = _
  rw [serve_image (fun u : Full.State G × Drawn G X => ((a, k), u)) (H := (leaf G X).answer)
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
theorem chance_eq (B : (leaf G X).Adversary (Card G × Root.Signed)) :
    Full.chance (asFull B) Ending.Broken = (lazy Full.Point.law (whole B lastG) (fun _ => none) True).toReal := by
  rw [Full.chance]
  congr 3
  simp only [Full.game, whole, _root_.map_bind, via_each, asFull_eq, Common.serve_map, Common.via_map,
    bind_map_left, lastG, bind_pure_comp, Functor.map_map]
  refine congrArg _ (funext fun a => congrArg _ (funext fun k => ?_))
  have e : (fun x s => Prog.serve (Full.host a fun i => (k i).2) (replyOf x <$> call (moveOf x)) s) = answerO (X := X) a k := by
    funext x s; simp only [Common.serve_map, serve_call, answerO]
  rw [Common.serve_via, e]; rfl
theorem fixed_hashF (g : (z : Full.Point G X) → z.Ans) (p : P α) : fixed g (p.via hashF) = fixed (fun x => g (.h x)) p :=
  fixed_via' g hashF _ (fun _ => rfl) p
theorem forge_le (hE : Encoded G) (B) : (leaf G X).forge B ≤ Full.chance (asFull B) Ending.Broken := by
  rw [forge_eq, chance_eq, ← mean_ind_true, ← mean_ind_true]
  refine ENNReal.toReal_mono (mean_ne_top _ ind_le_one) (averaged _ _ _ _ _ _ _ ind ind fun g => ?_)
  show mean _ _ ≤ mean _ _
  simp only [whole, Hop.fixed_bind, mean_bind, fixed_hashF]
  exact mean_mono _ fun a _ => mean_mono _ fun k _ => mean_mono _ fun r _ => last_le hE _ a k r.1 r.2.1

/-! ## The counts -/
/-- The points that are calls of an oracle. -/
def loudF : Full.Point G X → Bool | .h _ | .g .. | .draw .. => true | _ => false
theorem calls_keptF {p : Full.Code G X α} {n : ℕ} (h : p.Calls loudF n) (T) : (kept p T).Calls (fun _ => true) n := by
  refine (Prog.Calls.serve (o := Sum.isLeft) (k := 1) (fun x T => ?_)
    ((Prog.Calls.via (k := 1) (fun z => ?_) h).mono (one_mul n).le) T).mono (one_mul n).le
  · rcases x with x | x
    · exact .map (.call_one _)
    · rw [keeps]; split
      · trivial
      · exact .map (.sample _ _)
  · cases z <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem calls_onH {p : P α} {n : ℕ} (h : p.Calls (fun _ => true) n) : (onH p : (Open G X).Code α).Calls (fun _ => true) n :=
  (Prog.Calls.via (k := 1) (fun _ => .call_one _) h).mono (one_mul n).le
theorem route_loud (z : RangeKeys.Point G) : (Full.route (X := X) z).Calls loudF 1 := by
  cases z with
  | h x => exact .call_one _
  | g e op => exact .call_one _
  | coins e =>
    exact .bind_le (b := 1) (.call_zero rfl 0) (fun _ => .bind_le (b := 0) (.call_one _) (fun _ =>
      .bind_le (b := 0) (.call_zero rfl 0) (fun _ => .pure _ 0) le_rfl) le_rfl) le_rfl
theorem real_all (A : Mat) (y : Need G) : (real A y).Calls (fun _ => true) (Solver.price 1 0 2 y) := by
  have sh (κ l) (π : Plan G) (w) : (shares κ l π w).Calls (fun _ => true) G.D :=
    (Prog.Calls.each fun _ => .ite ((Prog.Calls.pure _ 0).mono (Nat.zero_le 1)) (.map (.call_one _))).mono (by simp)
  cases y with
  | hash x => exact .call_one _
  | commit e op => exact (Prog.Calls.call_one _).mono (by simp [Solver.price])
  | test e op => exact .map ((Prog.Calls.call_one _).mono (by simp [Solver.price]))
  | sealed e => exact .bind_le (.call_one _) (fun _ => .bind (.call_one _) fun _ => .pure _ 0) (by simp [Solver.price])
  | points e => exact .map ((Prog.Calls.call_one _).mono (by simp [Solver.price]))
  | spare e l => exact .map ((Prog.Calls.call_one _).mono (by simp [Solver.price]))
  | openings κ π w l => exact .map ((sh ..).mono (by simp only [Solver.price]; omega))
  | response κ π v l c => exact .bind_le (sh ..) (fun _ => .bind (sh ..) fun _ => .pure _ 0) (by simp only [Solver.price]; omega)
variable {E : Fin G.f ↪ Party G} {w : ℕ}
theorem base_loud (hN : 1 ≤ G.N) (hs : ∀ k m, (G.Γ.sign k m).Calls (fun _ => true) w) (a : Rho × Mat) (sk) (x : RangeKeys.Move G) (hx : ¬ x.isHash) (s : State G) :
    (((host a x s).via (below a.2 sk)).via Full.route : Full.Code G X _).Calls loudF (8 * G.N * G.Λ + 6 + w) := by
  have e : (8 * G.N * G.Λ + 6 + w) = (4 * G.N * G.Λ + 2) * 2 + 2 * 1 + 0 + w := by ring
  refine (Prog.Calls.via (k := 1) (o := fun _ => true) (fun z => (route_loud z).mono (by simp)) (Root.calls_of_spent (fun y => ?_) (e ▸ Solver.host_price hN 1 0 2 w a hx s))).mono
    (by omega)
  rcases y with y | y
  · exact real_all a.2 y
  · exact Prog.Calls.via (k := 1) (fun _ => .call_one _) (hs ..) |>.mono (by simp)
theorem full_loud (hN : 1 ≤ G.N) (hs : ∀ k m, (G.Γ.sign k m).Calls (fun _ => true) w) (a : Rho × Mat) (sk) (x : Full.Move G X) (hx : ¬ x.isHash) (s : Full.State G) :
    (Full.host a sk x s).Calls loudF (stepCalls G w) := by
  have l1 : 8 * G.N * G.Λ + 6 + w ≤ stepCalls G w := by
    have := Nat.le_mul_of_pos_left w hN; unfold stepCalls; omega
  have l2 : G.Λ ≤ stepCalls G w := by unfold stepCalls; nlinarith
  have quiet (z : Full.Point G X) (h : loudF z = false) : (Full.read z).Calls loudF 0 := .call_zero h 0
  cases x with
  | base y => exact .map (base_loud hN hs a sk y hx s.1 |>.mono l1)
  | draw e σ => exact absurd rfl hx
  | points κ i =>
    simp only [Full.host]; split
    · exact .bind_le (b := 0) (RangeKeys.Count.quiet_each fun _ => quiet _ rfl) (fun _ =>
        .bind_le (b := 0) (quiet _ rfl) (fun _ => .pure _ 0) le_rfl) (Nat.zero_le _)
    · trivial
  | seeds κ l =>
    simp only [Full.host]; split
    · split
      · refine .map ((RangeKeys.Count.quiet_each fun _ => RangeKeys.Count.quiet_each fun _ => ?_).mono (Nat.zero_le _))
        split
        · exact .map (quiet _ rfl)
        · trivial
      · trivial
    · trivial
  | scores κ i φ =>
    simp only [Full.host]; split
    · refine Prog.Calls.mono ?_ l2
      refine Prog.Calls.bind_le (a := 0) (b := G.Λ) (RangeKeys.Count.quiet_each fun _ => quiet _ rfl) (fun _ => ?_) (by simp)
      refine Prog.Calls.bind_le (a := G.Λ) (b := 0) ((Prog.Calls.each (n := G.Λ) (f := fun b => Full.route (X := X) (.coins (κ, i, b))) fun _ => route_loud _).mono (by simp)) (fun _ => ?_) (by simp)
      exact Prog.Calls.bind_le (a := 0) (b := 0) (quiet _ rfl) (fun _ => Prog.Calls.pure _ 0) (le_refl _)
    · trivial
theorem works_leaf (hG : G.Fit E w) (all : Bool) (c : (Open G X).Z → Bool) : (leaf G X).Works all c (stepCalls G w) := by
  have any {γ} {p : (Open G X).Code γ} (h : p.Calls (fun _ => true) (stepCalls G w)) : Within all c p (stepCalls G w) := by
    have := ends_of_all (h.of_le (o₁ := c) fun _ _ => rfl) (NilasRoot.leaves_true _)
    cases all
    exacts [within_iff.2 this.weak, within_iff.2 this]
  have hw : G.N * w ≤ stepCalls G w := by unfold stepCalls; omega
  refine ⟨fun _ => True, any (.sample_bind fun _ => .bind_le (b := 0) (calls_onH (.each fun _ => hG.calls.1))
    (fun _ => trivial) hw), fun x s _ => any (.map (calls_keptF (full_loud hG.size.1 hG.calls.2.1 _ _ x.1 x.2 _) _))⟩
theorem fullLeaf : FullLeaf := fun _ _ => ⟨forge_le, fun _ _ hG => works_leaf hG _ _⟩

/-! ## Under a root -/
theorem ends_asFull {B : (leaf G X).Adversary (Card G × Root.Signed)} {i k m} (o : Full.Move G X → Bool)
    (h : Ends true (fun x => o (moveOf x)) (B i) k (·.2.sigs.length ≤ m)) :
    (asFull B i).Calls o k ∧ Leaves (·.sigs.length ≤ m) (asFull B i) := by
  rw [asFull_eq]
  refine Ends.onAll ((h.via fun _ => ?_).map fun _ h => h)
  exact ⟨le_rfl, fun _ => trivial⟩
/-- The output map of `asFull` reads the input, so the gains pass through a layer that keeps the input. -/
def translate (G : Setting) (X : Full.Dealing G) : Layer (leaf G X).I (Two (Open G X).V (leaf G X).R) (Card G × Root.Signed)
    ((Rho × Mat) × Keys G) (Full.Move.Reply (G := G) (X := X)) (Forgery G) where
  σ := Rho × Mat
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i, i.1)
  host x a := .ask (.inl (moveOf x)) fun r => .ret (replyOf x r, a)
  last o a := pure (forged a o)
theorem translate_run (B : (leaf G X).Adversary (Card G × Root.Signed)) : (translate G X).run B = asFull B := by
  rw [asFull_eq]; funext i
  show Prod.fst <$> ((B i).serve (translate G X).host i.1 >>= fun r => pure (forged r.2 r.1)).serve _ _ = _
  induction B i with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (moveOf x)) (funext fun r => ih _)
theorem hash_moveOf : (fun x => (moveOf (G := G) (X := X) x).isHash) = Sum.isLeft := funext fun
  | .inl (.inl _) => rfl | .inl (.inr (.inl _)) => rfl | .inl (.inr (.inr _)) => rfl | .inr x => by simpa [moveOf] using x.2
theorem own_translate (p : Prog _ (Two (Open G X).V (leaf G X).R) (Card G × Root.Signed)) (a) :
    (translate G X).Mine Sum.isLeft (onBelow Full.Move.isHash) p a 0 := by
  induction p with
  | ret o => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih =>
    rw [Layer.Mine]; split
    · exact ih
    · rename_i h
      have : (moveOf x).isHash = false := (congrFun hash_moveOf x).trans (by simpa using h)
      refine ⟨(congrArg Bool.toNat this).le, fun r => ?_⟩
      show (translate G X).Mine _ _ (k (replyOf x r)) a (0 - _)
      rw [Nat.zero_sub]; exact ih _
theorem bounds_asFull {B : (leaf G X).Adversary (Card G × Root.Signed)} {v : Rules} (h : v.Bounds Sum.isLeft B) :
    v.Bounds Full.Move.isHash (asFull B) := by
  have := Hop.rulesPass _ _ _ _ _ _ _ _ (translate G X) Sum.isLeft Full.Move.isHash id (fun x a hx =>
    ⟨.ask (.inl (moveOf x)) fun r => .ret (replyOf x r), rfl, fun k => ⟨(congrFun hash_moveOf x).trans hx, le_rfl, fun _ => trivial⟩⟩)
    ⟨(0, 0)⟩ B v 0 (fun i => own_translate (B i) i.1) h
  rw [translate_run] at this
  simpa [Rules.under, Gains.under] using this
theorem noDraw_checkF (h : ∀ pk m s, NoDraw (G.Γ.verify pk m s)) (c : Card G) : NoDraw (onH (testCard c) : (Open G X).Code _) :=
  NilasRoot.noDraw_via (p := testCard c) (Hop.noDraw_bind (Hop.noDraw_each fun _ => h ..) fun _ => Hop.noDraw_pure _)
    fun _ => Hop.noDraw_call _
/-- Passes meet the policy, and the approvers' input holds the keys of the game. -/
def Known {h Z₀ root holds} (s : (under G X h Z₀ root holds).game.σ) : Prop :=
  (∀ u ∈ s.1.passes, holds s.1.input u.move u.cert) ∧ s.1.input.2.2 = fun i => (s.2.2.1.2 i).1
theorem both_keys {h Z₀ root holds} (y) (t) :
    Leaves (fun r => r.2.2.1 = t.2.1) (both (Y := under G X h Z₀ root holds) y t) := by
  rcases y with z | x | x
  · exact NilasRoot.leaves_all _ fun _ => rfl
  · exact NilasRoot.leaves_all _ fun _ => rfl
  · have : Leaves (fun r => r.2.1 = t.2.1) ((leaf G X).host x t.2) := NilasRoot.leaves_all _ fun _ => rfl
    exact NilasRoot.leaves_map (NilasRoot.leaves_via this _)
theorem answer_known {h Z₀ root holds} (x) (s : (under G X h Z₀ root holds).game.σ) (k : Known s) :
    Leaves (fun r => Known r.2) ((under G X h Z₀ root holds).game.answer x s) := by
  rcases x with z | x
  · exact NilasRoot.leaves_all _ fun _ => k
  · refine NilasRoot.leaves_map (leaves_mono (leaves_and (leaves_serve (desk_known x s.1 k.1) both s.2)
      (leaves_serve_inv (I := fun t => t.2.1 = s.2.2.1) (fun y t ht => leaves_mono (both_keys y t) fun _ e => e.trans ht) _ rfl))
      fun r hr => ?_)
    exact ⟨hr.1.1 ▸ hr.1.2, by rw [hr.1.1, hr.2]; exact k.2⟩
theorem misled_le {h Z₀ root holds} (own : OwnList (G := G) holds) (A) :
    misled (G := G) (X := X) (h := h) (Z₀ := Z₀) (root := root) A ≤ (under G X h Z₀ root holds).broken A := by
  rw [misled, Join.broken, Challenger.adv, Challenger.adv, pr_lazy, pr_lazy]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (Ladder.win_le_one ..)) ?_
  refine Ladder.win_bind_mono _ _ _ fun y hy => Ladder.win_bind_mono _ _ _ fun r hr => ?_
  have f₁ : Leaves (fun b => b.1.2 = fun i => (b.2.1.2 i).1) (leaf G X).first :=
    RangeKeys.leaves_any _ fun _ => RangeKeys.leaves_any _ fun _ => (rfl : _ = _)
  have f₂ : Leaves (fun y => Known y.2) (under G X h Z₀ root holds).game.first :=
    NilasRoot.leaves_bind (NilasRoot.leaves_true _) fun a _ => NilasRoot.leaves_bind (NilasRoot.leaves_via f₁ _)
      fun b hb => And.intro (fun _ c => absurd c List.not_mem_nil) hb
  have k₀ : Known y.1.2 := leaves_support f₂ _ _ y hy
  have k : Known r.1.2 := leaves_support (leaves_serve_inv answer_known _ k₀) _ _ r hr
  unfold accepted
  cases (under G X h Z₀ root holds).read r.1.1.1.m with
  | none => exact le_rfl
  | some f =>
    refine Ladder.win_bind_mono _ _ _ fun v _ => Ladder.win_bind_mono _ _ _ fun w _ => win_le_pure _ (p := pure _) (fun x => ⟨x.1, x.2.1,
      x.2.2.imp_right fun ⟨u, hu, e, e', b⟩ => ⟨u, hu, e, e', fun i hi => ?_, b⟩⟩) _ _
    exact (own _ _ _ (e ▸ k.1 u hu) _ hi).trans (congrFun k.2 _)
theorem underRoot (hU : Binds) : UnderRoot := by
  intro G X E w h Z₀ root holds hG hX hE nd Y
  have ok : Y.Ok := plainFormat _ _ _ _ _ _ _ _ (bytes_injective h) (noDraw_checkF nd)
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
  have main : Y.broken A ≤ Y.rootTerm A + Full.chance B Ending.Broken :=
    (composes Y ok A).trans (add_le_add_right (forge_le hE _) _)
  refine ⟨fun own => misled_le own A, main, ?_⟩
  intro n m w₀ ⟨J, f₀, h₀⟩ hA
  simp only [within_iff] at f₀ h₀
  have moves (i) := ends_asFull (k := n) (m := m) (i := i) (B := (toLeaf Y Prod.fst fun o _ => o.2).run A) (!·.isHash) <| by
    rw [show (fun x => !(moveOf (G := G) (X := X) x).isHash) = Sum.elim (fun _ => false) fun _ => true from funext fun
      | .inl (.inl _) => rfl | .inl (.inr (.inl _)) => rfl | .inl (.inr (.inr _)) => rfl | .inr x => by simpa [moveOf] using x.2]
    refine Ends.mono (calls_run (toLeaf Y Prod.fst fun o _ => o.2) (w := 0) (w' := 0) (o := Move.toLeaf fun _ => true)
      (o' := fun _ => false) (fun _ => True) (fun _ => (silent _ _).map fun _ h => h) ?_ (fun _ _ h => h)
      (fun i => ⟨ends_of_all ((hA i).1.of_le ?_) (hA i).2, (ends_none _).mono (Nat.zero_le 0)⟩) i) (by simp)
    · rintro ((z | z | z) | x) s j
      iterate 3 exact ⟨le_rfl, fun _ => j⟩
      exact (leaf_moves _ _ _ x s).mono (Nat.le_add_right ..)
    · rintro (z | x | x | x) h <;> simp_all [Move.toLeaf]
  have asks : Full.Asks B n m := ⟨fun i => (moves i).1.law, fun i => (moves i).2⟩
  refine ⟨asks, fun k hq i => (ends_asFull (m := m) _ ?_).1.law, fun v hv => ?_⟩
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
    obtain ⟨i, -⟩ := (leaf G X).start
    have hN : Sends Sum.isLeft A n := fun i => ((hA i).1.of_le (by rintro (_ | _) <;> simp)).law
    have b := bounds_asFull (B := (toLeaf Y Prod.fst fun o _ => o.2).run A) (Hop.rulesPass _ _ _ _ _ _ _ _ _ _ _ _ (profile_leaf _ _)
      ⟨(⟨(j, i), []⟩, t)⟩ A v _ ((Hop.Pass.owns _ _ _ _ _ _ _ _ _ _ _ A n hN).1 _ _ (steps_leaf _ _ (own := false)
        (fun i x c m => (ha i x c m).weak) f₀.weak fun x s j => (h₀ x s j).weak)) hv)
    exact ⟨b, fun W eS μ fit => main.trans (add_le_add_right (Full.le_lift hG hX asks b
      ((hU.2.1 G E w hG _).2 W eS μ fit n m _ (Full.toBase_asks E asks) (Full.toBase_bounds asks b))) _)⟩
end RangeKeys.FullRoot
