import RobustTools.Proof.BatchToEngineOpen
import RobustTools.Proof.WordsFoul
/-! From the parties to the first world. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
namespace Engine
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching} {α : Type} {w : E.tallies.Table}

theorem keeps_done {y : Hy E} (b : y.bad) (p : Prog (Ask₁ E) (Ans₁ E) (α × E.Sim × Prop)) : Leaves (·.2.bad) (doneH up₁ y p) :=
  leaves_seq _ fun _ => leaves_bind (P := fun z : Lay E => y.flag → z.2) (leaves_seq _ fun _ => leaves_seq _ fun _ => .inl)
    fun _ h => b.imp h .inl

theorem keeps_first : Keeps bad₁ (first X M w) where
  fix _ _ _ b := leaves_map (leaves_seq _ fun _ => leaves_map (keeps_done b _) fun _ => id) fun _ => id
  draw _ _ b := leaves_map (keeps_done b _) fun _ => id
  start _ _ _ _ b := leaves_map (keeps_done b _) fun _ => id
  go _ _ _ b := leaves_map (keeps_done b _) fun _ => id
  reply _ _ _ _ b := leaves_map (keeps_done b _) fun _ => id
  entry _ _ _ _ _ _ b := leaves_bind (keeps_done b _) fun _ h => leaves_seq _ fun _ => leaves_seq _ fun _ => h
  finish _ _ _ b := leaves_map (leaves_map (keeps_done b _) fun _ => id) fun _ => id
  shows _ _ _ _ _ b := leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_map (keeps_done b _) fun _ => id

theorem follows_first (ok : Fine E X M) : Follows (hostL E) (below X M) (Rel X M w) bad₁ Dead hashL hashL' (parties X hashL)
    (fun z => up₁ (.hash z)) hash₁ (first X M w) where
  hash z _ := same_hash z
  hash' z _ := same_hash' z
  result _ _ _ := same_result
  fix a b _ s x' s' := act_fix a b x' s s'
  draw _ _ s x' s' := act_draw x' s s'
  start _ a b _ s x' s' := act_start a b x' s s'
  go _ _ _ s x' s' := act_go x' s s'
  reply _ _ e _ s x' s' := act_reply e x' s s'
  entry m _ _ c u _ s x' s' := act_entry ok m c u x' s s'
  finish _ _ _ s x' s' := act_finish ok x' s s'
  shows m _ _ u _ s x' s' := upto_shows ok m u x' s s'
  pads _ r g u _ s x' s' := pads_eq r g u x' s s'

theorem rel_first (t : G.Table) {k : E.Marks} (fit : Fits k w) :
    Rel X M w ⟨(t, k), none, 0, fun _ => none, fun _ _ => none, fun _ _ => none, fun _ _ _ _ => none⟩ (fun _ => none, fun _ => none)
      (hyFirst E, ()) (((realFirst t, Tape.first), .start), fun _ => none) :=
  ⟨⟨⟨fit, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, nofun, nofun, nofun, nofun, nofun⟩, rfl⟩, rfl, Tape.first,
    (Sim₀, Vault.first (Classical.arbitrary _), Tape.first), Ghost.first, t, Inv.first _, rfl, rfl⟩

/-- The table of tallies, from the streams of the parties and further pieces that no entry reads. -/
def toTable : E.Marks × (G.Dg → E.tallies.Blinds) →+ E.tallies.Table where
  toFun z := (z.1.1, fun b => if b.2 then z.1.2 b.1 G.plus else z.2 b.1)
  map_zero' := Prod.ext rfl (funext fun b => by dsimp only; split_ifs <;> rfl)
  map_add' z z' := Prod.ext rfl (funext fun b => by simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply]; split_ifs <;> rfl)

theorem law_of_onto {H W : Type} [Fintype H] {f : ℕ} (T : Tallying H f) [Fintype W] [AddGroup W] (φ : W →+ T.Table) (onto : Surjective φ) :
    (unif W).map φ = tableLaw T := by
  rw [Table.unif_map_hom (test := fun _ => True) φ fun d => ⟨fun _ => onto d, fun _ => trivial⟩]
  exact given_all _ fun _ => trivial
theorem table_law : (unif (E.Marks × (G.Dg → E.tallies.Blinds))).map toTable = tableLaw E.tallies :=
  law_of_onto E.tallies toTable fun d => ⟨((d.1, fun n _ => d.2 (n, true)), fun n => d.2 (n, false)),
    Prod.ext rfl (funext fun ⟨n, b⟩ => by cases b <;> rfl)⟩
end Engine
open Engine

theorem hopEngine : HopEngine := by
  intro G _ E X M ok α A g hg
  rw [world₁, ← table_law, mean_map, mean_unif_prod, Extra.real, mean_bind, mean_unif_prod, mean_comm]
  refine mean_mono _ fun k _ => ?_
  refine le_trans (le_of_eq (mean_const _ _).symm) (mean_mono _ fun e _ => mean_mono _ fun t _ => ?_)
  refine le_trans (le_of_eq ?_) (run_front (follows_first ok) keeps_first False A (rel_first t ⟨rfl, fun _ => rfl⟩) hg)
  rw [Env.mean_law]
  simp only [Extra.beside, oracle, Env.random, mean_map, mean_pure, mean_lawWith_map, mean_lawWith_serve]
  rfl

end RobustTools.Proof.Batch
