import Refine.MoulinBlock.Proof.BoxesMet
/-! # Premises of the claims, proved of the translated code -/
namespace Refine.MoulinBlock.Laws
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_mpc moulin_block Refine.MoulinUnaided.Wire Refine.MoulinBlock.Met
open _root_.MoulinBlock.Engine (Setup Scene)

/-- On the crate's tables and at a seat of the model's layout, a program that has run its rounds, of which programs_refine gives
Weighs, and has shed its shares any number of times, returns the model's weights and value on the streams of each toss. -/
theorem weighed [moulin_unaided.Ext] (wide : Wide) {c t} (e : tables.Tables.new eighteen c = ok t) {G : Setup} {D : Scene G} {j σ} (S : Sits D j σ)
    {p p' seen} (w : Weighs .block p seen) (h : Relation.ReflTransGen (fun a b => program.Program.shed a = ok b) p p') (H toss) :
    Engine.Weighed H D p' toss (read seen) := fun _ =>
  have few := (Prog.built wide e).2.1.small
  spec_mono (w wide _ p' h) fun _ hr => ⟨holding_of (S.cts ▸ few.1) (S.count ▸ few.2) ⟨S.cts.symm, S.count.symm⟩ hr.1, hr.2⟩
end Refine.MoulinBlock.Laws
