import Graupel.Adaptive.Whole.Proof.MirrorOuterReal
import Graupel.Moves.Proof.StorePlan
import Graupel.Proof.Resharing.OutBase
/-! # Across resharing under adaptive corruption: the real game as one run on the random oracles -/
noncomputable section
namespace Graupel.Reshare.Moves.Outside
open Classical Finset Function Common Common.Threshold Common.Hop
open Common (Game avg avg_pure)
open Graupel.Falls.Mirror (pr_eq pure_le)
open Graupel.Proof.Text (map_twice map_then then_map then_assoc pure_then via_twice serve_const serve_kept lazy_of_fixed)
open Graupel.Reshare.AfterKeygen (dealing)
open Graupel.Tamper.Release (Test)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {CT α : Type} (F : Prims E L kem.CT) (S : Source)
attribute [local irreducible] Tamper.Short rings

instance : ∀ x : PrfIn CT, Countable x.Ans := by
  intro x; cases x <;> first | infer_instance | (rename_i d _; cases d <;> infer_instance)
instance : ∀ z : Query CT, Countable z.Ans := by rintro (_ | _) <;> infer_instance
/-- A call of an oracle of the static game. -/
def up (z : Oracles) : Prog (Query CT) Query.Ans z.Ans := call (R := Query.Ans) (.inl z)
/-- What the last step reads: the validity of the signature, its μ, and the values μ of the messages ms. -/
abbrev Read := Prop × Bytes × List Bytes
def hashing (x : Bytes) : Prog Oracles Oracles.Ans Out := call (Sum.inl (Oracle.H x))
def reading (pk : PK) (ms : List Bytes) (f : Bytes × Sig) : Prog Oracles Oracles.Ans Read :=
  accepts hashing 55 pk f.1 f.2 >>= fun ok => digest hashing pk f.1 >>= fun own => ms.mapM (digest hashing pk) >>= fun os =>
    pure (ok, own, os)
variable (L) in
/-- The dealer, on the oracles of this game. -/
def dealer' : Prog (Query CT) Query.Ans (Keys × (Party → RQ)) := (dealing L).via fun z => up (.inl z)
/-- The dealer's public key and shares, and the state of the game. -/
abbrev Real := (PK × (Party → RQ)) × Play F
def begun (k : (Seat L → kem.EK) × (Seat L → Ring kem)) (d : Keys × (Party → RQ)) : Real F :=
  ((d.1.table.pk, d.2), ⟨false, false, d.1, none, ⟨⟨(d.1.table, k.1), []⟩, first F k d.1.table 0 d.2, k.1, ∅⟩, [], []⟩)
def opening : Prog (Query kem.CT) Query.Ans ((Table × (Seat L → kem.EK)) × Real F) :=
  closed (rings L kem) >>= fun k => (fun d => ((fill 0 d.1.table, k.1), begun F k d)) <$> dealer' L
def hosting (test : Test E) (y : Call F S) (s : Real F) : Prog (Query kem.CT) Query.Ans (Replies F S y × Real F) :=
  (fun r => (r.1, s.1, r.2)) <$> answer F S test s.1.2 y s.2
def closing (f : Bytes × Sig) (s : Real F) : Prog (Query kem.CT) Query.Ans Read :=
  (reading s.1.1 (others F s.2.g.log f.1) f).via up
/-- The game whose verdict is the event P. -/
def event (test : Test E) (P : Bytes × Sig → Real F → Read → Prop) : Game (Table × (Seat L → kem.EK)) (Replies F S) (Bytes × Sig) :=
  .on Query.law (opening F) (hosting F S test) fun f s => (fun r => decide (P f s r)) <$> closing F f s
/-- A win, where new reads the record and the log. -/
def Forged (new : List (Release.Entry L) → Log (scheme F) → Bytes → Prop) (f : Bytes × Sig) (s : Real F) (r : Read) : Prop :=
  s.2.changed ∧ Short s.2.κ ∧ (∀ h ∈ s.2.handle, h ∉ s.2.formed) ∧ Fit s.2.g.log ∧ r.1 ∧ new s.2.record s.2.g.log f.1
/-- The game's step, with the list of keys read. -/
theorem answer_step (i r x) (g : Config (scheme F)) : (model F).answer (.step i r x) g = if Steps F g.log i r x then
    let roll := Roll.after g.log.Corrupt g.shared (.inr (told x)); let m : Machine E L kem × List (Machine E L kem) := g.state i
    sample (PMF.pure ()) >>= fun _ => (fun y => (some (y.1.1, notes m.1.1.table.pk y.1.1),
      ⟨g.log.add (.step i r x y.1.1 (notes m.1.1.table.pk y.1.1)), update g.state i ((y.1.2, y.2), m.1 :: m.2), roll⟩)) <$>
      ((knowing F roll.1 m.1.1).step r x).serve (answers F roll.1 i.2) m.1.2 else pure (none, g) := by
  have link {β : Type} (p : Prog (Query kem.CT) Query.Ans β) (bad z) :
      (onOracles p).serve ((scheme F).link bad i) z = (·, z) <$> p := by
    rw [onOracles, Proof.Text.serve_via, serve_kept (r := call) fun _ => rfl, via_self]
  rw [Model.answer]
  refine if_congr Iff.rfl (congrArg _ (funext fun _ => ?_)) rfl
  show ((onOracles _).serve _ _ >>= _) = _
  erw [link, map_then, map_then]
  refine bind_congr fun a => congrArg (fun u => pure (_, (⟨_, u, _⟩ : Config (scheme F)))) ?_
  congr; exact Subsingleton.elim ..
variable {S} (A : Adversary F S)
theorem chance_le (test new) : chance F S test new A ≤ (event F S test (Forged F new)).chance A := by
  rw [chance, pr_eq, event, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  simp only [play, opening, then_map, map_then, then_assoc, fixed_bind, bind_true]
  refine avg_le_avg fun k _ => avg_le_avg fun d _ => ?_
  have e := serve_const (fun c : PK × (Party → RQ) => answer F S test c.2) (begun F k d).1 (A (fill 0 d.1.table, k.1)) (begun F k d).2
  erw [e, fixed_map, avg_map]
  refine avg_le_avg fun r _ => ?_
  have v : (accepts hashing 55 d.1.table.pk r.1.1 r.1.2).via (up (CT := kem.CT)) = (scheme F).verify r.2.g.log.pub d.1.table.pk r.1.1 r.1.2 := rfl
  simp only [comp_apply, closing, reading, Hop.via_bind, then_map, fixed_bind, bind_true, map_twice, begun, v]
  rw [fixed_map, map_true]
  exact avg_le_avg fun b _ => (avg_const ..).ge.trans (avg_le_avg fun _ _ => (avg_const ..).ge.trans
    (avg_le_avg fun _ _ => (avg_pure _ indB).symm.trans_le ((avg_true _).trans_le (pure_le id))))
theorem event_split (test) {P P₁ P₂ : Bytes × Sig → Real F → Read → Prop} (h : ∀ f s r, P f s r → P₁ f s r ∨ P₂ f s r) :
    (event F S test P).chance A ≤ (event F S test P₁).chance A + (event F S test P₂).chance A := by
  have e (P) : event F S test P = { event F S test fun _ _ _ => True with
      last := fun f (s : Real F) => (fun r => decide (P r.1 r.2.1 r.2.2)) <$> lower ((f, s, ·) <$> closing F f s) } := by
    unfold event Game.on; congr 1; funext f s
    refine Eq.trans (congrArg lower ?_) (Hop.via_map ..)
    rw [map_twice]
  rw [e P, e P₁, e P₂]
  exact splits _ _ _ _ (event F S test fun _ _ _ => True) A _ (fun f (s : Real F) => lower ((f, s, ·) <$> closing F f s)) _ _ _
    fun r u => by simpa using h _ _ _ (by simpa using u)
end Graupel.Reshare.Moves.Outside
