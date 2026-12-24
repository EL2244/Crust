import Refine.MoulinMajorityFull.Proof.LinkSendTags
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def spotTest (H : Here G) (x : Cut G) (p : (MoulinMajority.Field G × Party G) × Bytes) : Bool :=
  match p.1.1 with
  | .echo w .. => !decide (p.2 = tagFrom H w p.1.2 (x.bytes p.1.2))
  | .batched w _ => !decide (p.2.drop (p.2.length - 32) = tagFrom H w p.1.2 (p.2.take (p.2.length - 32)))
  | _ => false

theorem spoiled_yields (H : Here G) (x : Cut G) :
    Yields X.toTables (H.spoiled x) ((x.ps.filter (spotTest H x)).map (·.1.2)).toFinset := by
  intro l
  unfold Here.spoiled
  refine endsP_map (endsP_filterM _ (spotTest H x) x.ps l fun p _ l => ?_) _
  obtain ⟨⟨f, j⟩, y⟩ := p
  cases f <;> simp only [spotTest, Here.tag] <;> first
    | exact endsP_pure _ _
    | exact endsP_map (endsP_map (endsP_query (ends_fn _ _)) _) _

theorem yields_unique {α : Type} {p : Prg α} {a b : α} (ha : Yields X.toTables p a) (hb : Yields X.toTables p b) : a = b := by
  have e1 := (ha ⟨[], none, [], none, none, false⟩).1
  have e2 := (hb ⟨[], none, [], none, none, false⟩).1
  rw [e1] at e2
  simpa using e2

theorem spoiled_eq (H : Here G) (x : Cut G) {bad : Finset (Party G)} (hbad : Yields X.toTables (H.spoiled x) bad) :
    bad = ((x.ps.filter (spotTest H x)).map (·.1.2)).toFinset :=
  yields_unique hbad (spoiled_yields H x)
end Refine.MoulinMajorityFull
