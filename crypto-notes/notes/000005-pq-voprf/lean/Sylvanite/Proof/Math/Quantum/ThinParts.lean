import Sylvanite.Proof.Math.Quantum.ThinX
/-! The game on the linked oracle with everything but the tree fixed. -/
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

variable (St Msg Leaf D X) in
/-- The tree's inputs inside the proof system's oracle. -/
def treePiece : Piece (TreeR Leaf D) (Ans St Msg Leaf D X) where
  ι t := .inl (ofTree t)
  e _ := .refl D
  dec := treeOf
  dec_iff _ t := ⟨fun h => (ofTree_treeOf h).symm, fun h => h ▸ treeOf_ofTree t⟩
  join := withTree
  join_in _ _ t := by simp only [withTree, treeOf_ofTree]; rfl
  join_out _ _ q h := by
    rcases q with q | q
    exacts [by simp only [withTree, h]; rfl, rfl]

theorem treeAt_out {H : ∀ q, Ans St Msg Leaf D X q} {q : Q St Msg Leaf D} (h : treeOf q = none) :
    treeAt H q = pure (H q) := by
  rcases q with q | q
  exacts [by simp only [treeAt, h]; rfl, rfl]

theorem parts_reads {M : Reg (Q St Msg Leaf D)} {hD β γ} (p : Comp _ (Ans St Msg Leaf D X) γ) :
    (treePiece St Msg Leaf X D).Parts (M := M) (DT := DT) (β := β) hD (readsX p)
      fun H => readsX (p.subst (treeAt H)) := by
  induction p with
  | pure a => exact .pure a
  | sample p k ih => exact .sample p _ _ ih
  | query q k ih =>
    cases e : treeOf q with
    | some t =>
      obtain rfl := ofTree_treeOf e
      simp only [subst_query, treeAt, e]
      exact Parts.askIn (E := treePiece St Msg Leaf X D) t _ _ ih
    | none =>
      simp only [subst_query, treeAt_out e]
      exact .askOut _ _ (fun r H => readsX ((k r).subst (treeAt H))) e ih

theorem parts_simE {Q T Z β : Type} {R : Q → Type} {RT : T → Type} {RZ : Z → Type} {E : Piece RT R}
    {M : Reg Q} {DT hD} {h : ∀ z, σ → GameX R M β (Option (RZ z × σ))}
    {h' : (∀ q, R q) → ∀ z, σ → GameX RT (reg M DT) β (Option (RZ z × σ))}
    (hh : ∀ z s, E.Parts hD (h z s) (h' · z s)) (c : Comp Z RZ α) (s) :
    E.Parts hD (c.simE h s) fun H => c.simE (h' H) s := by
  induction c generalizing s with
  | pure a => exact .pure _
  | sample p k ih => exact .sample p _ _ fun b => ih b s
  | query z k ih =>
    refine (hh z s).bind (f' := fun o H => o.elim (.pure none) fun o => (k o.1).simE (h' H) o.2) ?_
    rintro (_ | o)
    · exact .pure _
    · exact ih ..

theorem resolve_tree {St' Msg' : Type} (pn pl) {H : HTab St Msg Leaf D} {H' : HTab St' Msg' Leaf D}
    (hl : ∀ i < 2 ^ 32, ∀ v, H (.leaf i v) = H' (.leaf i v))
    (hn : ∀ i < 2 ^ 32, ∀ a b, H (.node i a b) = H' (.node i a b)) {n} (h31 : n ≤ 31) (rt) :
    ∀ i < 2 ^ n, resolve pn pl H n rt i = resolve pn pl H' n rt i := by
  have hx : ∀ i < 2 ^ 32, expect pn H rt i = expect pn H' rt i := fun i hi => by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      rw [expect, expect.eq_1 pn H']
      split_ifs with h
      · rfl
      all_goals simp only [ih (i / 2) (by omega) (by omega), hn (i / 2) (by omega)]
  intro i hi
  have : 2 ^ n ≤ 2 ^ 31 := Nat.pow_le_pow_right two_pos h31
  have b : 2 ^ n + i < 2 ^ 32 := by omega
  simp only [resolve, hx _ b, hl _ b]

theorem link_dom (hD : TreeDom M DT) (t) : t ∈ DT ↔
    (treePiece St (Lk × Msg) Leaf (X × Lk) D).ι t ∈ (linkReg Lk M.left).D := by
  rw [hD t]
  refine ⟨fun h => Finset.mem_biUnion.2 ⟨.inl (ofTree t), by simpa using h, ?_⟩, fun h => ?_⟩
  · rcases t with _ | _ <;> simp [treePiece, ofTree, HQ.lift]
  · obtain ⟨x, hx, h⟩ := Finset.mem_biUnion.1 h
    rcases x with (_ | _ | _ | _ | _) | _ <;> rcases t with _ | _ <;>
      simp_all [treePiece, ofTree, HQ.lift, needs]

/-- One call on the tree, the rest of the linked oracle being `H`. -/
noncomputable def lgame (hD : TreeDom M DT) (H₂ : ∀ q, R₂ q) (g : ∀ y, σ → PMF (RY y × σ))
    (H : ∀ q, AL St Msg Leaf D X Lk q) : ∀ x : XQry M R₂ Part X Y, σ →
    GameX (TreeR Leaf D) (reg (linkReg Lk M.left) DT) Tab (Option (XAns RY (Option Wit) x × σ))
  | .inl (.act I), s => (fun j => some (j, s)) <$>
      callX (.inl (.inl (.act (M := reg (linkReg Lk M.left) DT) (I.first _))))
  | .inl (.query q), s => (fun j => some (j, s)) <$> (do
      callX (.inl (.inl (.query (Piece.query _ (link_dom hD) (step₁ (q.left H₂)) H))))
      callX (.inl (.inl (.query (Piece.query _ (link_dom hD) (step₂ (q.left H₂)) H))))
      callX (.inl (.inl (.query (Piece.query _ (link_dom hD) (step₃ (q.left H₂)) H)))))
  | .inr (.inl (.inl q)), s => (fun a => some (a, s)) <$> readsX ((linkQ q).subst (treeAt H))
  | .inr (.inl (.inr q)), s => pure (some (H₂ q, s))
  | .inr (.inr (.inl v)), s => (fun o : Bool × Option Tab =>
      if o.1 == o.2.isSome then some (o.2.map (wit v.1), s) else none) <$>
      (readsX (((verL Lk P v).sim logger []).subst (treeAt H)) >>= fun o =>
        if o.1 then (fun w => (true, if K.test v.1 w then some w else none)) <$>
          callX (.inr (extT r K v (chals (logOracle o.2).link v.1 v.2)))
        else pure (false, none))
  | .inr (.inr (.inr y)), s => some <$> coin (g y s)

theorem parts_game (hr : r.Narrow) (hD : TreeDom M DT) (H₂ : ∀ q, R₂ q) (g : ∀ y, σ → PMF (RY y × σ)) (x s) :
    (treePiece St (Lk × Msg) Leaf (X × Lk) D).Parts (link_dom hD) (xgame Lk r K wit H₂ g x s)
      (lgame r K wit hD H₂ g · x s) := by
  rcases x with (I | q) | (q | q) | v | y
  · exact .act _ _ _ fun _ => .pure _
  · have one : ∀ q, (treePiece St (Lk × Msg) Leaf (X × Lk) D).Parts (β := Tab) (link_dom hD)
        (callX (.inl (.inl (.query q)))) fun H =>
        callX (.inl (.inl (.query (Piece.query _ (link_dom hD) q H)))) :=
      fun q => .query q _ (fun u _ => .pure u) (.pure _)
    exact ((one _).bind fun _ => (one _).bind fun _ => one _).map _
  · exact (parts_reads _).map _
  · exact .pure _
  · refine Parts.map ((parts_reads _).bind (f' := fun (o : Bool × NLog St (Lk × Msg) Leaf D (X × Lk)) _ =>
      if o.1 then (fun w => (true, if K.test v.1 w then some w else none)) <$>
        callX (.inr (extT r K v (chals (logOracle o.2).link v.1 v.2))) else pure (false, none)) ?_) _
    rintro ⟨_ | _, l⟩
    · exact .pure _
    · refine .meas _ _ _ _ (fun p => ?_) fun _ => .pure _
      refine hr.2 _ _ _ _ _ (resolve_tree _ _ (fun i hi _ => ?_) (fun i hi _ _ => ?_) hr.1 _) <;>
        simp only [treeTab, treeOf, dif_pos hi, Option.bind_some] <;>
        exact (congrFun Option.map_id _).symm
  · exact .sample _ _ _ fun _ => .pure _

end Sylvanite.Nizk
