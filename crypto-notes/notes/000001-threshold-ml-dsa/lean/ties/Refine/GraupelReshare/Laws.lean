import Refine.GraupelReshare.Proof.Hash
import Refine.GraupelReshare.Statement.Sha
/-! # Laws that the claims on graupel-reshare take, for the crates' own calls -/
noncomputable section
namespace Refine.GraupelReshare.Laws
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel
variable {E : Evaluator} {L : Line} (F : Prims E L Capsule) (τ : Published → Digest) (K : graupel_reshare.Ext)

/-- If the hash of a loaded table is τ of its published part, the crate's key id is the model's hash of the group. -/
theorem key_id {Eng : Type} (load : Table → graupel.table.Table Eng) (loaded : ∀ t, dig (load t).hash = τ t.toPublished)
    (std : Hash.StandardHash τ fun x => F.hash (.inr x)) (t : Table) (g : graupel.key.GroupKey) (x : Slice U8)
    (key : bytes g.public_key.val = t.pk.encode) (table : g.table = (load t).hash) (whole : bytes x.val = groupBytes g) :
    (Hash.own K).hash_key_id x ⦃ d =>
      dig d = F.hash (.inr (.group t.toPublished g.threshold.val g.parties.val (dig g.handle))) ⦄ :=
  Hash.group_id τ _ std g x _ key (table ▸ loaded t) whole

/-- On a dealt group key, whose handle is the hash of its table, the crate's key id is the model's hash under both names. -/
theorem dealt_id (std : Sha.Standard F τ) (pub : Published) (g : graupel.key.GroupKey) (x : Slice U8)
    (key : bytes g.public_key.val = Hash.keyBytes pub) (table : dig g.table = τ pub) (handle : g.handle = g.table)
    (whole : bytes x.val = groupBytes g) :
    (Hash.own K).hash_key_id x ⦃ d => dig d = F.hash (.inl (.sharing pub g.threshold.val g.parties.val)) ∧
      dig d = F.hash (.inr (.group pub g.threshold.val g.parties.val (τ pub))) ⦄ :=
  spec_mono (Hash.group_id τ _ std.2.1 g x pub key table whole) fun d hd => by
    rw [handle, table] at hd
    exact ⟨hd.trans (std.2.2 pub _ _ (by scalar_tac) (by scalar_tac)).symm, hd⟩
end Refine.GraupelReshare.Laws
