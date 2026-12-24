import Sylvanite.Proof.Math.Quantum.ThinLinks
import Sylvanite.Proof.Math.Quantum.AlgAdv
/-! The extractor needs to compress the Merkle tree only: links and challenge classes are part of
the analysis. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk
open Quantum Quantum.Piece
open Sylvanite.Comp hiding pure
variable {St Tab Wit Coins Msg Part Leaf X D Lk Q₂ Y α σ : Type} {R₂ : Q₂ → Type}
  {RY : Y → Type} [Fintype X] [Nonempty X] [Fintype D] [Inhabited D] [DecidableEq D]
  [Fintype Lk] [DecidableEq Lk] [Inhabited Lk] [DecidableEq (QL St Msg Leaf D Lk)]
  [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]
  [DecidableEq (Q St Msg Leaf D)] [DecidableEq (Tree Leaf D)]
  {M : Reg (Q St Msg Leaf D ⊕ Q₂)} {DT : Finset (Tree Leaf D)}
  {P : Iop St Tab Coins Msg Part Leaf X} {Rel : St → Tab → Prop}
  {ε : ℕ → ℝ≥0∞} {a : ℕ} (r : Rbr P Rel ε a) (K : Rules St Tab Leaf D) (wit : St → Tab → Wit)

section Classical
variable {T Z β : Type} {RT : T → Type} {RZ : Z → Type} {N : Reg T}

/-- Games that also read a second function. -/
abbrev GameZ (RT : T → Type) (N : Reg T) (β : Type) (RZ : Z → Type) :=
  Comp (CX RT N β ⊕ Z) (SumR CR RZ)

def fixZ (H : ∀ z, RZ z) : ∀ x : CX RT N β ⊕ Z, GameX RT N β (SumR CR RZ x)
  | .inl x => ask x
  | .inr z => pure (H z)

theorem fixZ_liftL (H : ∀ z, RZ z) (c : GameX RT N β α) : (liftL c).subst (fixZ H) = c := by
  rw [liftL, subst_subst]
  induction c with
  | pure a => rfl
  | query x k ih => exact congrArg (Comp.query x) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

theorem fixZ_liftR (H : ∀ z, RZ z) (c : Comp Z RZ α) :
    (liftR c).subst (fixZ (N := N) (RT := RT) (β := β) H) = c.subst fun z => pure (H z) := by
  rw [liftR, subst_subst]; rfl

theorem subst_simE {U V V' : Type} {RU : U → Type} {RV : V → Type} {RV' : V' → Type}
    (h : ∀ u, σ → Comp V RV (Option (RU u × σ))) (k : ∀ v, Comp V' RV' (RV v)) (c : Comp U RU α) (s) :
    (c.simE h s).subst k = c.simE (fun u s => (h u s).subst k) s := by
  induction c generalizing s with
  | pure a => rfl
  | sample p c ih => exact congrArg (Comp.sample p) (funext fun b => ih b s)
  | query u c ih =>
    refine (subst_bind _ _ _).trans (congrArg _ (funext ?_))
    rintro (_ | o)
    · rfl
    · exact ih ..

variable [DecidableEq T] [∀ t, Fintype (RT t)] [∀ t, Nonempty (RT t)]

/-- The value of such a game is an expectation under a classical program that reads the function. -/
theorem xval_fixZ (c : GameZ RT N β RZ α) (f : α → ℝ≥0∞) :
    ∃ C : Comp Z RZ (Option α), ∀ H,
      xval (c.subst (fixZ H)) f [] (start _ _) = Ex (C.eval H) (·.elim 0 f) := by
  refine ⟨Option.map Prod.fst <$> den (fun e => e.elim) (alg (D₂ := ∅) (R₂ := NoR) c []).run, fun H => ?_⟩
  have h := ex_alg (D₂ := ∅) (R₂ := NoR) (fun e => e.elim) (fun y (u : Unit) => PMF.pure (H y, u))
    c [] () fun o => f o.1
  rw [eval_eq_run, ex_map] at h
  rw [eval_map, ex_map]
  refine Eq.trans ?_ (h.symm.trans (ex_congr _ fun o _ => by cases o <;> rfl))
  rw [xval, sim_subst]
  refine (wp_sim_state Prod.fst (coBy fun y (u : Unit) => PMF.pure (H y, u))
    (fun x t => (fixZ H x).sim coX t) (fun x s f ψ => ?_) c ([], ()) (Quantum.out fun o => f o.1) _).symm
  rcases x with x | y
  · exact (wp_map ..).trans (wp_sim_query coX x .pure s.1 f ψ).symm
  · refine (wp_map ..).trans ?_
    rw [wp_coin, ex_pure]; rfl

theorem subst_readAll {V : Type} {RV : V → Type} [DecidableEq Z] [∀ z, Nonempty (RZ z)]
    (H : ∀ z, RZ z) (l : List Z) : ∃ H', (readAll ask l).subst (fun z => (pure (H z) : Comp V RV _)) =
      pure H' ∧ ∀ z ∈ l, H' z = H z := by
  induction l with
  | nil => exact ⟨_, rfl, nofun⟩
  | cons z l ih =>
    obtain ⟨H', e, h⟩ := ih
    refine ⟨Function.update H' z (H z), ?_, fun x hx => ?_⟩
    · simp only [readAll, subst_bind, subst_ask, e]; rfl
    · by_cases ex : x = z
      · subst ex; simp
      · rw [Function.update_of_ne ex]; exact h x ((List.mem_cons.1 hx).resolve_left ex)

end Classical

/-- `treeAt` with the other answers read. -/
def treeZ {N : Reg (Tree Leaf D)} :
    ∀ q, GameZ (TreeR Leaf D) N Tab (Ans St Msg Leaf D X) (Ans St Msg Leaf D X q)
  | .inl h => (treeOf (.inl h)).elim (liftR (ask (R := Ans St Msg Leaf D X) (.inl h)))
      fun t => liftL (callX (.inl (.inr (.ask t))))
  | .inr x => liftR (ask (R := Ans St Msg Leaf D X) (.inr x))

theorem fixZ_treeZ {N : Reg (Tree Leaf D)} (H : ∀ q, Ans St Msg Leaf D X q) (c : Comp _ _ α) :
    (c.subst (treeZ (Tab := Tab) (N := N))).subst (fixZ H) = readsX (c.subst (treeAt H)) := by
  rw [readsX, subst_subst, subst_subst]
  congr 1
  funext q
  rcases q with q | q
  swap; · rfl
  simp only [treeZ, treeAt]
  cases treeOf (.inl q : Q St Msg Leaf D) <;> rfl

/-- `tgame` with the rest of the proof system's oracle read when it is needed. -/
noncomputable def tread (hD : TreeDom M DT) (H₂ : ∀ q, R₂ q) (g : ∀ y, σ → PMF (RY y × σ)) :
    ∀ x : XQry M R₂ Part X Y, σ → GameZ (TreeR Leaf D) (treeReg M DT) Tab (Ans St Msg Leaf D X)
      (Option (XAns RY (Option Wit) x × σ))
  | .inl (.query q), s => liftR (readAll ask M.left.D.toList) >>= fun H =>
      liftL (tgame r K wit hD H H₂ g (.inl (.query q)) s)
  | .inr (.inl (.inl q)), s => (fun a => some (a, s)) <$> (ask q).subst treeZ
  | .inr (.inr (.inl v)), s => (ver P v).subst treeZ >>= fun b =>
      if b then liftR (chalsM romOracle v.1 v.2) >>= fun xs => liftL
        ((fun W => if K.test v.1 W then some (some (wit v.1 W), s) else none) <$>
          callX (.inr (extT r K v xs)))
      else pure (some (none, s))
  | x, s => liftL (tgame r K wit hD (fun _ => Classical.arbitrary _) H₂ g x s)

theorem fixZ_tread (hD : TreeDom M DT) (H₂ : ∀ q, R₂ q) (g : ∀ y, σ → PMF (RY y × σ)) (H x s) :
    (tread r K wit hD H₂ g x s).subst (fixZ H) = tgame r K wit hD H H₂ g x s := by
  rcases x with (I | q) | (q | q) | v | y
  case inl.query =>
    obtain ⟨H', e, h⟩ := subst_readAll (V := CX (TreeR Leaf D) (treeReg M DT) Tab) (RV := CR) H
      M.left.D.toList
    have : treeQuery hD q H' H₂ = treeQuery hD q H H₂ := by
      unfold treeQuery
      congr 1
      refine funext fun G => Equiv.ext fun w => q.reads _ _ w fun c ec => ?_
      have := q.dom _ _ ec
      rcases c with c | _
      exacts [withTree_congr (fun _ _ => rfl) (h _ (by simpa using this)), rfl]
    rw [tread, subst_bind, fixZ_liftR, e]
    exact (fixZ_liftL ..).trans (congrArg (fun q' => (fun j => some (j, s)) <$>
      callX (β := Tab) (.inl (.inl (.query q')))) this)
  case inr.inl.inl => rw [tread, subst_map, fixZ_treeZ, subst_ask]; rfl
  case inr.inr.inl =>
    rw [tread, subst_bind, fixZ_treeZ]
    refine congrArg _ (funext ?_)
    rintro (_ | _)
    · rfl
    let S : Merkle.Sim (Comp _ (Ans St Msg Leaf D X)) Id :=
      { rel := fun c a => c.subst (fun z => (pure (H z) : GameX (TreeR Leaf D) (treeReg M DT) Tab _)) =
          pure a
        pure := fun _ => rfl
        bind := fun h₁ h₂ => by rw [subst_bind, h₁]; exact h₂ _ }
    have hO : Oracle.Rel S romOracle (idO H) := ⟨fun _ => rfl, fun _ => rfl⟩
    have : S.rel (chalsM romOracle v.1 v.2) (chalsM (idO H) v.1 v.2) :=
      S.bind (hO.hash _) fun _ => S.bind (hO.hash _) fun _ => S.bind (hO.replay ..) fun _ => S.pure _
    simp only [if_true, subst_bind, fixZ_liftR, fixZ_liftL]
    rw [show _ = pure _ from this]
    rfl
  all_goals exact fixZ_liftL ..

/-- On the runs in which extraction succeeds, the extractor on the linked oracle has the law of
the game on the tree, averaged over the rest of the proof system's oracle. -/
theorem mean_tgame (hr : r.Narrow) (hD : TreeDom M DT) {H₂ : ∀ q, R₂ q}
    {hash : ∀ q, Comp (Q₂ ⊕ Y) (SumR R₂ RY) (R₂ q)} {g : ∀ y, σ → PMF (SumR R₂ RY y × σ)}
    (hh : ∀ q s, (hash q).run g s = PMF.pure (H₂ q, s))
    (h₁ : ∀ q s, g (.inl q) s = PMF.pure (H₂ q, s))
    (A : Comp (XQry M R₂ Part X Y) (XAns RY (Option Wit)) α) (s : σ) {v : α × σ → ℝ≥0∞}
    (hv : ∀ a, v a ≤ 1) :
    Mean (fun H => wp ((A.simE (tgame r K wit hD H H₂ fun y => g (.inr y)) s).sim coX [])
        (Quantum.out fun o => o.1.elim 0 v) (start _ _))
      (Ex ((den hash (A.sim (xstep (Lk := Lk) r K wit) ([], true))).run g s)
        fun o => if o.1.2.2 then v (o.1.1, o.2) else 0) := by
  have hv' : ∀ o : Option (α × σ), o.elim 0 v ≤ 1 := by rintro (_ | o) <;> simp [hv]
  have hv'' : ∀ o : Option (Option (α × σ)), o.elim 0 (·.elim 0 v) ≤ 1 := by
    rintro (_ | o) <;> simp [hv']
  obtain ⟨C, hC⟩ := xval_fixZ (A.simE (tread r K wit hD H₂ fun y => g (.inr y)) s) (·.elim 0 v)
  simp only [subst_simE, fixZ_tread] at hC
  have m := (parts_simE (parts_game (Lk := Lk) r K wit hr hD H₂ fun y => g (.inr y)) A s).mean
    (fun t => rfl) hv'
  simp only [start_unl (M := M), xval_lgame, hC] at m
  have m' := mean_out (C.subst (linkQ (Lk := Lk))) hv'' []
  rw [out_linkQ C shows_nil] at m'
  have e := m.unique (m'.congr fun H => by
    rw [Log.overlay_nil, eval_subst_of (shown H) H _ (val_linkQ H)])
  rw [ex_den]
  erw [wp_xrun r K wit hh h₁ A v s [] (start _ _), e]
  exact (mean_out C hv'' []).congr fun H => (hC H).symm

end Sylvanite.Nizk
