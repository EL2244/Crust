import Refine.NilasRoot.Statement.Stock
import Refine.NilasRoot.Proof.Game.Rules
import Refine.Nilas.Proof.Game.Ready
import NilasRoot.Proof.Quantum
/-! # The reductions under a root, as quantum programs -/
noncomputable section
namespace Refine.NilasRoot.Code
open Common Common.Hop Refine.Nilas.Code ShortLived ShortLived.Layers
open _root_.NilasRoot (Root Join sharedH toLeaf toRoot relabel run_relabel moveOf replyOf asNilas_eq Ends within_iff)
open _root_.Nilas.Layers (uniform_point kinds_point)

section General
variable {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type}
theorem ends_both {c c' : Q → Bool} {p : Prog Q R α} {a b : ℕ} {P : α → Prop} (h : Ends false c p a P)
    (h' : Ends false c' p b fun _ => True) : Ends false c' p b P := by
  induction p generalizing a b with
  | ret x => exact h
  | draw l k ih => exact fun y hy => ih y (h y hy) (h' y hy)
  | ask x k ih => exact ⟨h'.1, fun r => ih r (h.2 r) (h'.2 r)⟩
theorem calls_up_all {o : Q → Bool} {p : Prog Q R α} {m : ℕ} (h : Law.Calls o p m) : Law.Calls (Sum.elim o fun _ => true) (up p) m := by
  induction p generalizing m with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem shaped_last {L : Layer I R α I' R' α'} {o o'} {d : L.σ → T} {fits : T → Prop} {c w j}
    (h : Hop.Shaped L o o' (fun s => ((), (), (), d s)) (fun t => fits t.2.2.2) c w j False) : Hop.Shaped L o o' d fits c w j False :=
  let ⟨ans, Inv, r, s, f, _⟩ := h
  ⟨fun t => ans ((), (), (), t), Inv, ⟨r.1, fun _ => r.2 _⟩, s, f, False.elim⟩
theorem right_thrice {G Z₂ Z₁ Z₀ Z β σ₁ σ₂ σ₃ σ₄ : Type} {RG : G → Type} {V₂ : Z₂ → Type} {V₁ : Z₁ → Type} {V₀ : Z₀ → Type} {V : Z → Type}
    (p : Prog (G ⊕ Z) (Two RG V) β) (s₁ : σ₁) (s₂ : σ₂) (s₃ : σ₃) (s₄ : σ₄) : (fun r => (r.1.1, r.1.2, r.2)) <$>
      Prog.bind (right (V₀ := V₂) ((fun r => (r.1.1, r.1.2, r.2)) <$> Prog.bind (right (V₀ := V₁) ((fun r => (r.1.1, r.1.2, r.2)) <$>
        Prog.bind (right (V₀ := V₀) ((·, s₄) <$> p)) fun r => Prog.ret ((r.1, s₃), r.2))) fun r => Prog.ret ((r.1, s₂), r.2)))
        (fun r => Prog.ret ((r.1, s₁), r.2)) = (·, s₁, s₂, s₃, s₄) <$> right (right (right p)) := by
  induction p with
  | ret x => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
  | ask y k ih => cases y <;> exact congrArg (Prog.ask _) (funext ih)
end General

theorem above_leaf {J : Join} {β : Type} (out : β → _root_.NilasRoot.Output J) (pick) {w₀ w₁ w : ℕ} (h : J.Costs false w₀ w₁ w true)
    (j : ℕ) : ShapedAbove (toLeaf J out pick) Sum.isLeft Sum.isLeft (fun _ => ()) (fun _ : Unit => True) (max · 1) (w₀ + w) 1 j False := by
  simp only [Join.Costs, _root_.NilasRoot.Challenger.Works, within_iff] at h
  obtain ⟨⟨K, f, hh⟩, -, ha⟩ := h
  have e : (onBelow fun y : (J.S.sum J.Z₁).Z ⊕ J.leaf.Q => !y.isLeft : _ ⊕ J.Z₀.Z → Bool) =
      _root_.NilasRoot.below (Sum.elim (fun _ => false) fun _ => true) := by
    funext x; rcases x with (y | y) | z <;> rfl
  let ans (_ : Unit) : (x : J.all.Z ⊕ J.game.Q) → Prog (((J.S.sum J.Z₁).Z ⊕ J.leaf.Q) ⊕ J.Z₀.Z)
      (Two (Two (J.S.sum J.Z₁).V J.leaf.R) J.Z₀.V) (Two J.all.V J.game.R x) := fun
    | .inl (.inl z) => .ask (.inl (.inl (.inl z))) .ret | .inl (.inr (.inl z)) => .ask (.inr z) .ret
    | .inl (.inr (.inr z)) => .ask (.inl (.inl (.inr z))) .ret
    | .inr (.root _) => pure none | .inr (.approve ..) => pure none | .inr (.leaf x) => .ask (.inl (.inr x)) .ret
  refine ⟨ans, (K ·.2), ⟨?_, ?_⟩, _root_.NilasRoot.steps_leaf out pick (own := true) ha f hh,
    ⟨fun _ => _root_.NilasRoot.spends ?_, fun x s hx k => _root_.NilasRoot.spends ?_, fun _ _ _ => trivial⟩,
    fun _ _ => trivial, False.elim⟩
  · rintro _ ((z | z | z) | x) h <;> first | rfl | exact nomatch h
  · rintro _ ((z | z | z) | x) k h
    exacts [⟨rfl, le_max_left .., fun _ => trivial⟩, ⟨le_max_right .., fun _ => trivial⟩, ⟨rfl, le_max_left .., fun _ => trivial⟩,
      nomatch h]
  · rw [e]
    exact Ends.map (P := (K ·.2)) (ends_both (_root_.NilasRoot.ends_above (c := fun _ => true) (fun _ => by simp) (fun _ => by simp) f)
      ((_root_.NilasRoot.silent _ _).mono (Nat.zero_le _))) fun _ h => h
  · rcases x with z | x
    · exact absurd rfl hx
    · rw [e]
      exact ends_both (_root_.NilasRoot.leaf_calls out pick ha hh x s k)
        ((_root_.NilasRoot.leaf_moves out pick _ x s).mono (Bool.toNat_le _))

variable {Y : Setting} {Z₀ : _root_.NilasRoot.Oracles} {root : Root (sharedH.sum Z₀)} {n qI : ℕ} {C : Calls Y}
  (F : Face Y root) (W : Tester C.toOutside)
/-- The routine of the first step: each oracle call is handed on. -/
def handed (_ : Unit) : (x : Move Y root) → Prog (_ ⊕ Empty) (Two (Two (join F n).all.V (join F n).game.R) Nothing) x.Reply
  | .own z => up (send F (.inl (.inr (.inl z))))
  | .leaf (.point z) => up (oracles F (call z))
  | .leaf (.offer ..) => pure none | .leaf (.open ..) => pure none | .leaf (.commit _) => pure none | .leaf (.finish ..) => pure none
  | .leaf (.reveal ..) => pure none | .leaf (.answer ..) => pure none | .leaf (.other ..) => pure none
  | .leaf (.corrupt _) => pure none | .root .. => pure none | .approve .. => pure none
theorem above_join (hV : ∀ a k m σ, (W.V a k m σ).Calls (fun _ => true) qI) (j : ℕ) :
    ShapedAbove (layer' (n := n) F W) Move.isOracle Sum.isLeft (fun _ => ()) (fun _ : Unit => True) id (1 + 128 * qI) 1 j False := by
  refine ⟨handed F, fun _ => True, ⟨fun s x hx => ?_, fun _ x k hx => ?_⟩,
    ⟨fun i => trivial, fun x s hx _ => spends_of (P := fun _ => True) (calls_up_all ?_) (leaves_true _), fun _ _ _ => trivial⟩,
    ⟨fun i => trivial, fun x s hx _ => spends_of (P := fun _ => True) (calls_up ?_) (leaves_true _), fun _ _ _ => trivial⟩,
    fun _ _ => trivial, False.elim⟩
  · rcases x with z | x | _ | _ <;> try cases hx
    · rfl
    · cases x <;> cases hx
      next z => cases z <;> rfl
  · rcases x with z | x | _ | _ <;> try cases hx
    · exact ⟨rfl, le_rfl, fun _ => trivial⟩
    · cases x <;> cases hx
      next z => cases z <;> exact ⟨rfl, le_rfl, fun _ => trivial⟩
  · have c := (relay_oracle (n := n) F W hV s.2 x s.1).map (f := fun v => (v.1, v.2, s.2))
    rw [if_neg hx] at c
    exact c.law
  · exact ((calls_relay (n := n) F W hV (fun x => !x.isLeft) (!·.isOracle) (!·.isOracle) (j := 0) (k := 1) (fun _ => rfl) (fun _ _ => rfl)
      (fun x h => by simpa using h) (relay_calls _ _ (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
      (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)) (fun _ => le_rfl)
      (fun _ _ => le_rfl) s.2 x s.1).mono (b := 1) (by cases x <;> simp [Bool.toNat_le])).map.law
/-- The renaming of calls into the moves of Nilas's game. -/
abbrev renamed (Y : Setting) (n : ℕ) := relabel (I := (Rho × Mat) × List Bytes) (moveOf Y.P Y.I (n := n)) (replyOf Y.P Y.I)
  (fun (x : _root_.NilasRoot.Vouched Y.I × _root_.NilasRoot.Signed) =>
    (⟨x.1.L, ⟨x.1.S, x.1.rho, x.2.A, x.1.t1, x.1.terms, x.1.vouches⟩, x.2.now, x.2.ctx, x.2.M, x.2.sigs⟩ : Nilas.Output Y.I))
theorem above_renamed (j : ℕ) :
    ShapedAbove (renamed Y n) Sum.isLeft Nilas.Move.isOracle (fun _ => ()) (fun _ : Unit => True) id 0 1 j False := by
  refine ⟨fun _ x => .ask (.inl (moveOf Y.P Y.I x)) fun r => .ret (replyOf Y.P Y.I x r), fun _ => True,
    ⟨fun _ _ _ => rfl, ?_⟩, ⟨fun _ => trivial, ?_, fun _ _ _ => trivial⟩,
    ⟨fun _ => trivial, fun x _ _ _ => ⟨Bool.toNat_le _, fun _ => trivial⟩, fun _ _ _ => trivial⟩, fun _ _ => trivial, False.elim⟩
  · rintro _ ((y | y) | x) k h
    exacts [⟨rfl, le_rfl, fun _ => trivial⟩, ⟨rfl, le_rfl, fun _ => trivial⟩, nomatch h]
  · rintro (y | x) _ h _
    · exact absurd rfl h
    · exact ⟨by simpa [moveOf] using x.2, fun _ => trivial⟩
theorem small_root {kinds₀ : List Type} (u : Uniform Z₀.ν kinds₀) : Hop.Small (Move.isOracle (Y := Y) (root := root)) Move.Reply := by
  obtain ⟨M, h⟩ := Widen.small_of_uniform (ν := Common.laws Z₀.ν (Nilas.Point.law (IK := Bytes) (b := Y.P.b))) (kinds := kinds₀ ++ Nilas.kinds Y.P)
    ⟨fun z => by cases z; exacts [u.1 _, uniform_point (P := Y.P) (I := Y.I) _],
      fun z => by cases z; exacts [List.mem_append_left _ (u.2 _), List.mem_append_right _ (kinds_point (P := Y.P) (I := Y.I) _)]⟩
  refine ⟨M, fun x hx => ?_⟩
  rcases x with z | x | _ | _ <;> try cases hx
  · exact h (.inl z) rfl
  · cases x <;> cases hx
    next z => exact h (.inr z) rfl

variable {kinds₀ : List Type} {w₀ w₁ : ℕ} (hV : ∀ a k m σ, (W.V a k m σ).Calls (fun _ => true) qI) (u : Uniform Z₀.ν kinds₀)
  (costs : (join F n).Costs false w₀ w₁ (1 + 128 * qI) true)
include hV u costs
theorem solves_of {I' Q α' T Z : Type} [Nonempty α'] {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {o' : Q → Bool}
    {S : Nilas.Adversary Y.P Y.I → I' → Prog Q R α'} {fits : T → Prop} {route k w} (h : Nilas.Ready.Prepared ν o' S fits route k w) :
    Solves F C W n kinds₀ ν o' S fits route k ((2 * w₀ + 3 * (1 + 128 * qI)) * k + 8 * w) := by
  obtain ⟨σ, first, host, last, data, c, pin, hk, s, hS, hc, un, sm⟩ := h
  let L : Layer _ (Nilas.Move.Reply (P := Y.P) (I := Y.I)) (Nilas.Output Y.I) I' R α' := ⟨σ, Z, V, ν, first, host, last⟩
  let M := toLeaf (join F n) (β := _root_.NilasRoot.Output (join F n) × _root_.NilasRoot.Vouched Y.I) Prod.fst fun o _ => o.2
  have all := shaped_last ((Hop.Shaped.comp hk (above_join (n := n) F W hV k) (Hop.Shaped.comp hk (above_leaf Prod.fst (fun o _ => o.2) costs k)
    (Hop.Shaped.comp (L := renamed Y n) hk (above_renamed k) s))).mono (w' := (2 * w₀ + 3 * (1 + 128 * qI)) * k + 8 * w)
    (fits' := fun t : Unit × Unit × Unit × T => fits t.2.2.2)
    (by simp only [id, hc, max_eq_right hk, max_eq_left hk]; exact le_of_eq (by ring)) fun _ h => h.2.2.2)
  obtain ⟨ans, r⟩ := all.reduction (F := fun A => S (toNilas F W C.mat n A)) (kinds := kinds₀ ++ Nilas.kinds Y.P) (m := 2 * k)
    (fun A => by
      rw [composes, composes, composes, run_layer', hS, toNilas, asNilas_eq]
      exact congrArg _ (run_relabel ..).symm)
    (by simp only [id, hc, max_eq_left hk])
    ⟨fun z => by rcases z with z | z | z | z; exacts [z.elim, u.1 z, z.elim, un.1 z],
      fun z => by rcases z with z | z | z | z; exacts [z.elim, List.mem_append_left _ (u.2 z), z.elim, List.mem_append_right _ (un.2 z)]⟩
    (small_root u) sm (.inl le_rfl)
  refine ⟨_, _, _, _, _, ans, fun x t => ?_, fun z t => rfl, r⟩
  have e : ((layer' (n := n) F W).comp (M.comp ((renamed Y n).comp L))).host (.leaf (.point x)) t = (fun r => (r.1.1, r.1.2, r.2)) <$>
      Prog.bind (right ((fun r => (r.1.1, r.1.2, r.2)) <$> Prog.bind (right ((fun r => (r.1.1, r.1.2, r.2)) <$>
        Prog.bind (right (host (.point x) t.2.2.2)) fun r => Prog.ret ((r.1, t.2.2.1), r.2))) fun r => Prog.ret ((r.1, t.2.1), r.2)))
        fun r => Prog.ret ((r.1, t.1), r.2) := by cases x <;> rfl
  refine e.trans ?_
  rw [pin]
  exact right_thrice ..
theorem root_forger (aux : F.Aux) : ForgesRoot F C W n (1 + 128 * qI + 2 * (w₁ + (1 + 128 * qI))) := by
  let M := toRoot (join F n) (β := _root_.NilasRoot.Output (join F n) × _root_.NilasRoot.Vouched Y.I) Prod.fst
  simp only [Join.Costs, _root_.NilasRoot.Challenger.Works, within_iff] at costs
  obtain ⟨-, ⟨K, f, hh⟩, ha⟩ := costs
  obtain ⟨i, s⟩ := (join F n).leaf.start
  obtain ⟨j, t⟩ := root.start
  have one : Hop.Shaped M Sum.isLeft Sum.isLeft (fun _ => ()) (fun _ : Unit => True) (max · 1) (w₁ + (1 + 128 * qI)) 1 False := by
    refine ⟨fun _ x => Prod.fst <$> M.host x (⟨(j, i), []⟩, s), (K ·.2), ⟨?_, ?_⟩,
      _root_.NilasRoot.steps_root Prod.fst (own := true) ha f hh, fun _ _ => trivial, False.elim⟩
    · rintro _ ((z | z | z) | x) h <;> first | rfl | exact nomatch h
    · rintro _ ((z | z | z) | x) k h
      exacts [⟨rfl, le_max_left .., fun _ => trivial⟩, ⟨rfl, le_max_left .., fun _ => trivial⟩, ⟨le_max_right .., fun _ => trivial⟩,
        nomatch h]
  obtain ⟨ans, Inv, r, st, -⟩ := (Hop.Shaped.comp le_rfl (above_join (n := n) F W hV 1) one).mono
    (w' := 1 + 128 * qI + 2 * (w₁ + (1 + 128 * qI))) (fits' := fun _ => True) (by simp) fun _ _ => trivial
  have fw : Forwards ((layer' (n := n) F W).comp M) Move.isOracle Sum.isLeft := fun x s hx => by
    rcases x with z | x | _ | _ <;> try cases hx
    · exact .inr ⟨.inl (.inl (.inr z)), rfl, rfl, rfl⟩
    · cases x <;> cases hx
      next z =>
        cases z with
        | h y => exact .inr ⟨.inl (.inl (.inl y)), rfl, rfl, rfl⟩
        | _ => exact .inr ⟨.inr (.inr _), rfl, rfl, rfl⟩
  obtain ⟨N, small⟩ := Widen.small_of_uniform (ν := Common.laws (fun _ : Bytes => unif Out) Z₀.ν) (kinds := Out :: kinds₀)
    ⟨fun z => by cases z; exacts [⟨_, inferInstance, rfl⟩, u.1 _], fun z => by cases z; exacts [.head _, .tail _ (u.2 _)]⟩
  have ne : Nonempty (root.Key × Bytes × root.Witness) := ⟨F.key aux, [], F.wit aux [] ⟨[], 0, fun _ => false⟩⟩
  obtain ⟨ans', red⟩ := Hop.Shaped.reduction (L := (layer' (n := n) F W).comp M) (data := fun _ => ()) (fits := fun _ => True) (adds := False)
    (F := fun A : Adversary F => M.run (toJoin F W C.mat A)) (kinds := Nilas.kinds Y.P) (m := 1)
    ⟨fun _ => ans ((), ()), Inv, ⟨r.1, fun _ => r.2 _⟩, st, fun _ _ => trivial, False.elim⟩
    (fun A => by rw [composes, run_layer']) rfl
    ⟨fun z => by rcases z with z | z; exacts [z.elim, uniform_point (P := Y.P) (I := Y.I) z.1], fun z => by rcases z with z | z; exacts [z.elim, kinds_point (P := Y.P) (I := Y.I) z.1]⟩
    (small_root u) ⟨N, fun x hx => by rcases x with z | x; exacts [small z rfl, nomatch hx]⟩ (.inr (.inr ⟨fw, le_rfl⟩))
  refine ⟨_, _, _, _, ans', fun _ _ => rfl, fun _ _ => rfl, ?_, red⟩
  rintro ⟨x, hx⟩ s
  cases x <;> first | exact absurd rfl (hx _) | rfl
omit hV u costs in
open Nilas.Ready in
theorem solvers : Solvers := by
  intro Y Z₀ root F C W kinds₀ Ws n U w w₀ qI nd hI hV u hw test m own
  have costs := (joinCosts Y Z₀ root F C W n nd).2.1 false true w₀ qI hI hw
  have one {I' Q α' T Z : Type} [Nonempty α'] {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {o' : Q → Bool}
      {S : Nilas.Adversary Y.P Y.I → I' → Prog Q R α'} {fits : T → Prop} {route w} (h : Prepared ν o' S fits route 1 w) :
      Solves F C W n kinds₀ ν o' S fits route 1 (own + 8 * w) := (mul_one own).symm ▸ solves_of F W hV u costs h
  exact ⟨root_forger F W hV u costs, one (around_msis hI w), fun v =>
    ⟨solves_of F W hV u costs (around_lattice hI U v (by omega) (toKey_eq Ws w) (fun i => (calls_keyFix Ws i).mono (by simp; omega))
      fun i out st => (calls_keyEnd w i out st).mono (by omega)),
    solves_of F W hV u costs (around_lattice hI U v (by omega) (toSis_eq Ws w) (fun i => (calls_sisFix Ws i).mono (by simp; omega))
      fun i out st => (calls_sisEnd w i out st).mono (by omega))⟩,
    fun Λ G p => ⟨one (around_forgers hI Λ G p).1, solves_of F W hV u costs (around_forgers hI Λ G p).2⟩⟩
end Refine.NilasRoot.Code
