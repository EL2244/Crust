import NilasRoot.Statement.Nilas
import Nilas.Proof.Steps.Chance
import NilasRoot.Proof.Roots
import NilasRoot.Proof.Quantum
import Common.Tools.Encoding
import Common.Tools.Calls
import Nilas.Proof.Calls
/-! # Nilas's game as a leaf -/
noncomputable section
namespace NilasRoot
open Classical Function Common
open Nilas (Params Point Committee Terms Vouch State Certificate G hashH onH vouchContext)
variable {α β IK : Type} {b : ℕ} (P : Params) (I : SigScheme Bytes fun _ => Out)

/-! ## The certificate string fixes its fields -/
theorem le_inj {k n n' : ℕ} (h : n < 256 ^ k) (h' : n' < 256 ^ k) (e : Nilas.le k n = Nilas.le k n') : n = n' :=
  Digits.eq_of_digits h h' fun j hj => by
    simpa [Fin.ext_iff] using congrFun (List.ofFn_injective e) ⟨j, hj⟩
theorem bytes_injective : Injective Fields.bytes := by
  rintro ⟨h, r, t, ⟨x, y, f⟩, fit⟩ ⟨h', r', t', ⟨x', y', f'⟩, fit'⟩ e
  simp only [Fields.bytes, Terms.bytes, List.append_assoc] at e fit fit'
  obtain ⟨e₁, e⟩ := List.append_inj e (by simp)
  obtain ⟨e₂, e⟩ := List.append_inj e (by simp [PK.length_encode])
  obtain ⟨e₃, e⟩ := List.append_inj e (by simp [Nilas.le])
  obtain ⟨e₄, e⟩ := List.append_inj e (by simp [Nilas.le])
  obtain ⟨-, e₅⟩ := List.append_inj e (by simp [Nilas.le])
  obtain ⟨a, b⟩ := PK.encode_inj e₂
  obtain rfl := List.ofFn_injective e₁
  obtain rfl := le_inj (k := 8) (by omega) (by omega) e₃
  obtain rfl := le_inj (k := 8) (by omega) (by omega) e₄
  simp only at a b; subst a b e₅; rfl

/-! ## Programs with no draw -/
theorem noDraw_mapM {Q γ : Type} {R : Q → Type} {f : γ → Prog Q R α} (h : ∀ x, NoDraw (f x)) (l : List γ) : NoDraw (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [List.mapM_cons]; exact noDraw_bind (h x) fun _ => noDraw_bind ih fun _ => trivial
theorem noDraw_check (h : ∀ pk m s, NoDraw (I.verify pk m s)) (c) : NoDraw ((testVouches P I c).via place) := by
  refine noDraw_via ?_ fun x => by cases x <;> exact fun _ => trivial
  unfold testVouches; split_ifs
  · refine noDraw_bind (p := G _) (fun _ => trivial) fun d => noDraw_bind (noDraw_mapM (fun x => ?_) _) fun _ => trivial
    split
    · exact noDraw_via (h ..) fun _ _ => trivial
    · trivial
  · trivial

/-! ## The law -/
def spot : Point IK b → (sharedH.sum (labelled IK b)).Z
  | .h y => .inl y | .list L => .inr ⟨.list L, nofun⟩ | .share h i o => .inr ⟨.share h i o, nofun⟩
  | .key h S d s τ => .inr ⟨.key h S d s τ, nofun⟩ | .turn k => .inr ⟨.turn k, nofun⟩
  | .nonce k i o => .inr ⟨.nonce k i o, nofun⟩ | .spin k m s d => .inr ⟨.spin k m s d, nofun⟩
def value : (x : Point IK b) → (sharedH.sum (labelled IK b)).V (spot x) → x.Ans
  | .h _ => id | .list _ => id | .share .. => id | .key .. => id | .turn _ => id | .nonce .. => id | .spin .. => id
theorem lazy_place (p : Nilas.Code IK b α) :
    lazy (sharedH.sum (labelled IK b)).ν (p.via place) (fun _ => none) = lazy Point.law p fun _ => none := by
  rw [show place (IK := IK) (b := b) = fun x => value x <$> call (spot x) from funext fun x => by cases x <;> rfl]
  refine lazy_relabel _ _ spot value ?_ (fun x => by cases x <;> exact PMF.map_id _) p _
  intro x y e; cases x <;> cases y <;> simp_all [spot]
variable {n : ℕ}
/-- The leaf's answers, on the points of Nilas's game. -/
def answerR : (x : (sharedH.sum (labelled I.PK P.b)).Z ⊕ (nilasLeaf P I n).Q) → Held P I →
    Nilas.Code I.PK P.b (Two (sharedH.sum (labelled I.PK P.b)).V (nilasLeaf P I n).R x × Held P I)
  | .inl (.inl y), s => .ask (.h y) fun v => .ret (v, s)
  | .inl (.inr x), s => .ask x.1 fun v => .ret (v, s)
  | .inr x, s => (fun r => (r.1, s.1, r.2)) <$> (Nilas.host P I s.1.1 x.1 s.2).via (Nilas.signing P I s.1.2)
theorem answer_place (x s) : (nilasLeaf P I n).answer x s = (answerR P I x s).via place := by
  rcases x with (y | ⟨x, hx⟩) | x
  · rfl
  · cases x with
    | h y => exact absurd rfl (hx y)
    | _ => rfl
  · exact (via_map ..).symm
theorem last_le (a keys) (g : State P I) (c : Vouched I) (s : Signed) (T) :
    Ladder.win (ans Point.law) (testVouches P I c >>= fun o => o.elim (pure False) fun f => testSigned P I a f s >>= fun ok =>
      pure (ok ∧ (nilasLeaf P I n).unapproved c f s ((a, keys), g))) T ≤
    Ladder.win (ans Point.law) (Nilas.Verified.wins P I a ⟨c.L, ⟨c.S, c.rho, s.A, c.t1, c.terms, c.vouches⟩, s.now, s.ctx, s.M, s.sigs⟩ g) T := by
  unfold testVouches; split_ifs with h
  swap
  · exact (Ladder.win_eq_zero _ (leaves_support (P := Not) id _ _)).trans_le zero_le
  rw [Nilas.Verified.wins, Nilas.verifier, if_neg (not_not.2 ⟨h.1.2.2.1, h.1.2.2.2.2.2⟩), LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  refine Ladder.win_bind_mono _ _ _ fun d hd => ?_
  dsimp only
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  refine Ladder.win_bind_mono _ _ _ fun vs hv => ?_
  rw [LawfulMonad.pure_bind]
  have D := (decides_run Point.law (p := G (.list c.L)) (fun _ => trivial) T d hd).mono (extends_run _ _ _ vs hv)
  split_ifs with v
  swap
  · exact (Ladder.win_eq_zero _ (leaves_support (P := Not) id _ _)).trans_le zero_le
  rw [Option.elim_some, testSigned, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  refine Ladder.win_bind_mono _ _ _ fun ss hs => ?_
  rw [LawfulMonad.pure_bind, LawfulMonad.pure_bind, win_lazy _ (G _ >>= _), (D.mono (extends_run _ _ _ ss hs)).lazy, ← win_lazy]
  refine win_le_pure _ (p := pure _) ?_ _ _
  rintro ⟨⟨t₁, t₂, t₃, t₄, t₅⟩, u⟩
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, -, h₇, h₈⟩ := id h
  exact ⟨⟨⟨h₁, h₂, h₃, h₄, h₅, h₆, v⟩, ⟨t₁, t₂, h₇, h₈⟩, t₃, t₅⟩, t₄, u⟩
/-- The leaf's last test, on the points of Nilas's game. -/
def lastR (o : Vouched I × Signed) (s : Held P I) : Nilas.Code I.PK P.b Prop :=
  testVouches P I o.1 >>= fun x => x.elim (pure False) fun f => testSigned P I s.1.1 f o.2 >>= fun ok =>
    pure (ok ∧ (nilasLeaf P I n).unapproved o.1 f o.2 s)
theorem forge_le (B) : (nilasLeaf P I n).forge B ≤ Nilas.chance P I n (asNilas P I B) := by
  refine le_trans ?_ (Nilas.Steps.chance_le P I n _)
  have e : (nilasLeaf P I n).forge B = (Env.random (sharedH.sum (labelled I.PK P.b)).ν).Pr (Prog.via place
      (start P I n >>= fun y => (B y.1).serve (answerR P I) y.2 >>= fun r => lastR (n := n) P I r.1 r.2)) := by
    rw [via_bind, Leaf.forge, Challenger.adv]
    refine congrArg _ (congrArg (Bind.bind ((start P I n).via place)) (funext fun y => ?_))
    rw [via_bind, via_serve, ← show (nilasLeaf P I n).answer = _ from funext fun x => funext (answer_place P I x)]
    refine congrArg _ (funext fun r => ?_)
    rw [lastR, via_bind]
    refine congrArg _ (funext ?_)
    rintro (_ | f)
    · rfl
    · rw [Option.elim_some, Option.elim_some, via_bind]; rfl
  rw [e, pr_lazy, win_lazy, lazy_place, Nilas.Verified.chance]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [← win_lazy, ← win_lazy]
  simp only [Nilas.Verified.game, start, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine Ladder.win_bind_mono _ _ _ fun a _ => Ladder.win_bind_mono _ _ _ fun k _ => ?_
  rw [asNilas, serve_map, via_map, bind_map_left, serve_route, via_serve,
    serve_image (fun g : State P I => ((a.1, List.ofFn k.1), g)) (H := answerR P I), bind_map_left]
  · exact Ladder.win_bind_mono _ _ _ fun r _ => last_le P I ..
  · rintro ((y | x) | x) g
    iterate 2 rfl
    exact congrArg (fun p => _ <$> Prog.via _ p) (Ladder.bind_ret _).symm

/-! ## The counts -/
theorem calls_mapM {Q γ : Type} {R : Q → Type} {o : Q → Bool} {f : γ → Prog Q R α} {k : ℕ} (h : ∀ x, (f x).Calls o k)
    (l : List γ) : (l.mapM f).Calls o (l.length * k) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    rw [List.mapM_cons]
    exact (h x).bind_le (fun _ => ih.bind fun _ => .pure _ 0) (by simp [Nat.succ_mul, Nat.add_comm])
theorem calls_check {qI : ℕ} (h : Nilas.Bounded I qI) (c) : (testVouches P I c).Calls (fun _ => true) (1 + P.T * qI) := by
  unfold testVouches; split_ifs with t
  · refine (Prog.Calls.call_one _).bind fun d => (calls_mapM (k := qI) (fun x => ?_) _).bind_le (fun _ => .pure _ 0) ?_
    · split
      · exact (Prog.Calls.via (k := 1) (fun _ => Prog.Calls.call_one _) (h.2.2 ..)).mono (by simp)
      · trivial
    · simp [t.1.2.2.1, t.1.2.2.2.2.2]
  · trivial
def moveOf : (sharedH.sum (labelled I.PK P.b)).Z ⊕ (nilasLeaf P I n).Q → Nilas.Move P I
  | .inl (.inl y) => .point (.h y) | .inl (.inr x) => .point x.1 | .inr x => x.1
def replyOf : (x : (sharedH.sum (labelled I.PK P.b)).Z ⊕ (nilasLeaf P I n).Q) → (moveOf P I x).Reply →
    Two (sharedH.sum (labelled I.PK P.b)).V (nilasLeaf P I n).R x
  | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id
theorem asNilas_eq (B) : asNilas P I (n := n) B = fun i => (fun (c, s) => ⟨c.L, ⟨c.S, c.rho, s.A, c.t1, c.terms, c.vouches⟩,
    s.now, s.ctx, s.M, s.sigs⟩) <$> (B i).via fun x => replyOf P I x <$> call (moveOf P I x) :=
  funext fun i => congrArg (fun g => _ <$> (B i).via g) (funext fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl)
theorem ends_asNilas {B : (nilasLeaf P I n).Adversary (Vouched I × Signed)} {i k w} (o : Nilas.Move P I → Bool)
    (h : Ends true (fun x => o (moveOf P I x)) (B i) k (·.2.sigs.length ≤ w)) :
    (asNilas P I B i).Calls o k ∧ Leaves (·.sigs.length ≤ w) (asNilas P I B i) := by
  rw [asNilas_eq]
  refine Ends.onAll ((h.via fun _ => ?_).map fun _ h => h)
  exact ⟨le_rfl, fun _ => trivial⟩
theorem works_leaf {qI : ℕ} (hI : Nilas.Bounded I qI) (all : Bool) (c : (sharedH.sum (labelled I.PK P.b)).Z → Bool) {k w : ℕ}
    (m : Nilas.Plan.Marks (fun x => c (spot x)) 1 k k) (l : (n + 1) * qI + Nilas.Plan.cost P.T 1 k k ≤ w) :
    (nilasLeaf P I n).Works all c w := by
  have up {γ} {p : Nilas.Code I.PK P.b γ} {a} (h : p.Calls (fun x => c (spot x)) a) : Ends true c (p.via place) a fun _ => True :=
    (ends_of_all h (leaves_true _)).via fun x => by cases x <;> exact ⟨le_rfl, fun _ => trivial⟩
  have any {γ} {p : (sharedH.sum (labelled I.PK P.b)).Code γ} (h : Ends true c p w fun _ => True) : Within all c p w := by
    cases all
    exacts [within_iff.2 h.weak, within_iff.2 h]
  refine ⟨fun _ => True, any ((up (a := n * (1 * qI)) ?_).mono (by nlinarith)), fun x s _ =>
    any (((up (Nilas.Plan.calls_host m hI _ _ x.2 _)).map fun _ h => h).mono (by nlinarith))⟩
  exact Prog.Calls.sample_bind fun _ => Prog.Calls.bind_le (b := 0) (Prog.Calls.each fun _ => Nilas.Plan.calls_onH m hI.1)
    (fun _ => trivial) le_rfl
theorem nilasLeaf_holds : NilasLeaf := by
  refine fun P I n => ⟨forge_le P I, fun qI hI => ⟨works_leaf P I hI _ _ (k := 0) ?_ (by simp [Nilas.Plan.cost]),
    works_leaf P I hI _ _ (Nilas.Plan.Marks.all _) (by simp [Nilas.Plan.cost]; omega)⟩, fun c g => ?_⟩
  · constructor <;> intros <;> simp [spot]
  · intro Sound hl hp hr hc
    by_contra n
    refine absurd (Finset.card_le_card (s := c.S.toFinset) fun j hj => ?_) (not_le.2 (hc.trans_eq ?_))
    · have hj := List.mem_toFinset.1 hj
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 (hr j hj), fun s => n ⟨j, hj, s⟩⟩
    · rw [List.toFinset_card_of_nodup (hp.imp ne_of_lt), hl]
/-- Nilas's game with another test of certificates and another rule for what is unapproved. -/
abbrev leafWith (n : ℕ) (chk : Vouched I → (sharedH.sum (labelled I.PK P.b)).Code (Option Fields))
    (un : Vouched I → Fields → Signed → Held P I → Prop) : Leaf (sharedH.sum (labelled I.PK P.b)) :=
  { nilasLeaf P I n with check := chk, unapproved := un }
/-- The claim for any such test with at most `a qI` calls, and any format whose approver forms the string with no call. -/
theorem under_check (chk un) (a : ℕ → ℕ) (hc : ∀ qI, Nilas.Bounded I qI → ∀ c, (chk c).Calls (fun _ => true) (a qI))
    (le : ∀ B, (leafWith P I n chk un).forge B ≤ Nilas.chance P I n (asNilas P I B))
    (Z₀ : Oracles) (root : Root (sharedH.sum Z₀))
    (holds : root.I × (nilasLeaf P I n).I → root.Q → Vouched I → Prop)
    (forms : root.Q → Fields → Bytes → Prop) (View : Type) (view : Fields → View) (read verify free) :
    let Y : Join := ⟨sharedH, Z₀, labelled I.PK P.b, root, leafWith P I n chk un, holds, fun x f m => pure (forms x f m), View, view,
      read, verify, free⟩
    Y.Ok → (∀ all own w₀ qI, Nilas.Bounded I qI → root.toChallenger.Works all (own || ·.isLeft) w₀ →
      Y.Costs all w₀ ((n + 1) * qI + P.T + 5) (a qI) own) ∧
    ∀ A : Y.game.Adversary (Output Y × Vouched I), let B := asNilas P I ((toLeaf Y Prod.fst fun o _ => o.2).run A)
    Y.broken A ≤ Y.rootTerm A + Nilas.chance P I n B ∧
    ∀ N U w w₀ qI, Nilas.Bounded I qI → root.toChallenger.Works true Sum.isLeft w₀ →
      (∀ i, (A i).Calls Sum.isRight N ∧ (A i).Calls (Move.toLeaf (Y := Y) (·.1.isOffer)) U ∧
        Leaves (·.1.signed.sigs.length ≤ w) (A i)) →
      Nilas.Moves P I B N U w ∧
      (∀ q, (∀ i, (A i).Calls Sum.isLeft q) → Nilas.Counted P I B (q + (w₀ + (a qI)) * (N + 1)) N U w) ∧
      ∀ v : Rules, v.Bounds Sum.isLeft A →
        (v.under (max · 1) ((w₀ + (a qI)) * (N + 2))).Bounds Nilas.Move.isOracle B := by
  intro Y ok
  have ha' (qI) (hI : Nilas.Bounded I qI) (i x c m) :
      Ends true (fun _ => true) (approves (Y := Y) i x c m) (a qI) fun _ => True := by
    unfold approves; split_ifs
    · refine Ends.bind (b := 0) (ends_of_all ?_ (leaves_true _)) ?_
      · exact hc qI hI c
      · rintro (_ | f) - <;> trivial
    · trivial
  refine ⟨fun all own w₀ qI hI h => ⟨h, works_leaf P I (n := n) hI _ _ (Nilas.Plan.Marks.all _) (by simp [Nilas.Plan.cost]; omega),
    fun i x c m => ?_⟩, fun A => ⟨(composes Y ok A).trans (add_le_add_right (le _) _), ?_⟩⟩
  · cases all
    exacts [within_iff.2 (ha' qI hI i x c m).weak, within_iff.2 (ha' qI hI i x c m)]
  intro N U w w₀ qI hI ⟨J, f₀, h₀⟩ hA
  simp only [within_iff] at f₀ h₀
  have ha := ha' qI hI
  have oracle : (fun x => (moveOf P I (n := n) x).isOracle) = Sum.isLeft := funext fun
    | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr x => by simpa [moveOf] using x.2
  have moves (p : Nilas.Move P I → Bool) (hp : ∀ x, p (.point x) = false) (k)
      (h : ∀ i, (A i).Calls (Move.toLeaf (Y := Y) fun x => p x.1) k) (i) := ends_asNilas P I (k := k) (w := w) (i := i)
      (B := (toLeaf Y Prod.fst fun o _ => o.2).run A) p <| by
    rw [show (fun x => p (moveOf P I (n := n) x)) = Sum.elim (fun _ => false) fun x => p x.1 from funext fun
      | .inl (.inl _) => hp _ | .inl (.inr _) => hp _ | .inr _ => rfl]
    refine Ends.mono (calls_run (toLeaf Y Prod.fst fun o _ => o.2) (w := 0) (w' := 0) (o' := fun _ => false) (fun _ => True)
      (fun _ => (silent _ _).map fun _ h => h) ?_ (fun _ _ h => h)
      (fun i => ⟨ends_of_all (h i) (hA i).2.2, (ends_none _).mono (Nat.zero_le 0)⟩) i) (by simp)
    rintro ((z | z | z) | x) s j
    iterate 3 exact ⟨le_rfl, fun _ => j⟩
    exact (leaf_moves _ _ _ x s).mono (Nat.le_add_right ..)
  have m₁ := moves (!·.isOracle) (fun _ => rfl) N fun i =>
    (hA i).1.of_le (by rintro (z | x | x | x) h <;> simp_all [Move.toLeaf])
  have m₂ := moves (·.isOffer) (fun _ => rfl) U fun i => (hA i).2.1
  refine ⟨fun i => ⟨(m₁ i).1, (m₂ i).1, (m₂ i).2⟩, fun q hq i => ⟨(ends_asNilas P I (w := w) _ ?_).1, (m₁ i).1, (m₂ i).1, (m₂ i).2⟩,
    fun v hv => ?_⟩
  · rw [oracle]
    refine Ends.mono (calls_run (toLeaf Y Prod.fst fun o _ => o.2) (w := w₀ + (a qI)) (w' := w₀) (J ·.2)
      (fun _ => (ends_above (fun _ => le_rfl) (fun _ => le_rfl) f₀).map fun _ h => h) ?_ (fun _ _ h => h)
      (fun i => ⟨ends_of_all (hq i) (hA i).2.2, ends_of_all (hA i).1 (leaves_true _)⟩) i) (by nlinarith)
    rintro ((z | z | z) | x) s j
    · exact ⟨le_rfl, fun _ => j⟩
    · exact ⟨Nat.zero_le _, fun _ => j⟩
    · exact ⟨le_rfl, fun _ => j⟩
    · exact (leaf_calls _ _ (own := false) ha h₀ x s j).mono (by simp)
  · obtain ⟨j, t⟩ := root.start
    obtain ⟨i, -⟩ := (nilasLeaf P I n).start
    have hN : Sends Sum.isLeft A N := fun i => ((hA i).1.of_le (by rintro (_ | _) <;> simp)).law
    show Rules.Bounds _ _ (asNilas P I _)
    rw [asNilas_eq]
    exact (bounds_renamed (moveOf P I) (replyOf P I) _ (congrFun oracle) _).2 _ (Hop.rulesPass _ _ _ _ _ _ _ _ _ _ _ _ (profile_leaf _ _)
      ⟨(⟨(j, i), []⟩, t)⟩ A v _ ((Hop.Pass.owns _ _ _ _ _ _ _ _ _ _ _ A N hN).1 _ _ (steps_leaf _ _ (own := false)
        (fun i x c m => (ha i x c m).weak) f₀.weak fun x s j => (h₀ x s j).weak)) hv)
/-- The claim for any format whose approver forms the string with no call. -/
theorem under_any (Z₀ : Oracles) (root : Root (sharedH.sum Z₀))
    (holds : root.I × (nilasLeaf P I n).I → root.Q → Vouched I → Prop)
    (forms : root.Q → Fields → Bytes → Prop) (View : Type) (view : Fields → View) (read verify free) :
    let Y : Join := ⟨sharedH, Z₀, labelled I.PK P.b, root, nilasLeaf P I n, holds, fun x f m => pure (forms x f m), View, view,
      read, verify, free⟩
    Y.Ok → (∀ all own w₀ qI, Nilas.Bounded I qI → root.toChallenger.Works all (own || ·.isLeft) w₀ →
      Y.Costs all w₀ ((n + 1) * qI + P.T + 5) (1 + P.T * qI) own) ∧
    ∀ A : Y.game.Adversary (Output Y × Vouched I), let B := asNilas P I ((toLeaf Y Prod.fst fun o _ => o.2).run A)
    Y.broken A ≤ Y.rootTerm A + Nilas.chance P I n B ∧
    ∀ N U w w₀ qI, Nilas.Bounded I qI → root.toChallenger.Works true Sum.isLeft w₀ →
      (∀ i, (A i).Calls Sum.isRight N ∧ (A i).Calls (Move.toLeaf (Y := Y) (·.1.isOffer)) U ∧
        Leaves (·.1.signed.sigs.length ≤ w) (A i)) →
      Nilas.Moves P I B N U w ∧
      (∀ q, (∀ i, (A i).Calls Sum.isLeft q) → Nilas.Counted P I B (q + (w₀ + (1 + P.T * qI)) * (N + 1)) N U w) ∧
      ∀ v : Rules, v.Bounds Sum.isLeft A →
        (v.under (max · 1) ((w₀ + (1 + P.T * qI)) * (N + 2))).Bounds Nilas.Move.isOracle B :=
  under_check P I _ _ (fun qI => 1 + P.T * qI) (fun _ hI c => (Prog.Calls.via (k := 1)
    (fun x => by cases x <;> exact Prog.Calls.call_one _) (calls_check P I hI c)).mono (by simp)) (forge_le P I) Z₀ root holds forms View view
    read verify free
theorem underRoot : UnderRoot := fun P I _ _ _ _ nd =>
  have ok := plainFormat _ _ _ _ _ _ _ _ bytes_injective (noDraw_check P I nd)
  ⟨ok, under_any P I _ _ _ _ _ _ _ _ _ ok⟩
end NilasRoot
