import Glaze.Game.Quantum.Proof.Sessions.HopsDesks
/-! # The keys of hidden pairs stay hidden -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Desks
open Common hiding Vec box
open Common.Hop Function Classical
open Common.Hop.Moment (rest)
open JointTest.Quantum.Proof (Forwards)
open scoped ENNReal
variable {Γ : Setting} {U : Finset (Party Γ.ρ)}

abbrev KeyCall (U : Finset (Party Γ.ρ)) := Keyed.Call (H := Hid U) (X := Dig × ℕ) B32 fun _ _ => True
abbrev KeyReply : KeyCall U → Type := Keyed.Call.Reply (fun _ => Response) _
abbrev KeyCell (U : Finset (Party Γ.ρ)) := Keyed.Cell B32 (Hid U) (Dig × ℕ)
abbrev KeyAns : Cel U ⊕ KeyCell U → Type := Two Cel.Ans (Keyed.Cell.Ans fun _ => Response)
/-- Masks go to the box, and the other cells are private. -/
def toKeys : (z : Cel U) → Prog (KeyCall U ⊕ Cel U) (Two KeyReply Cel.Ans) z.Ans
  | .mask key x => call (R := Two KeyReply Cel.Ans) (.inl (.ask key x))
  | .veil h x => call (R := Two KeyReply Cel.Ans) (.inl (.eval h x trivial))
  | z => call (R := Two KeyReply Cel.Ans) (.inr z)
def keyEarly : Cel U ⊕ Hid U → Cel U ⊕ KeyCell U
  | .inl (.mask key x) => .inr (.base key x) | .inr h => .inr (.name h) | .inl z => .inl z
def keyEarly' : (z : Cel U ⊕ Hid U) → KeyAns (keyEarly z) → Two Cel.Ans (fun _ => B32) z
  | .inl (.sown ..), y | .inl (.content _), y | .inl (.mask ..), y | .inl (.veil ..), y | .inl (.seed _), y | .inl (.own _), y | .inr _, y => y
def keyLate : Cel U → Cel U ⊕ KeyCell U
  | .mask key x => .inr (.base key x) | .veil h x => .inr (.own h x) | z => .inl z
def keyLate' : (z : Cel U) → KeyAns (keyLate z) → z.Ans
  | .sown .., y | .content _, y | .mask .., y | .veil .., y | .seed _, y | .own _, y => y
theorem embeds_keyEarly : Embeds (laws Cel.law fun _ => Common.unif B32)
    (laws Cel.law (Keyed.Cell.law fun _ => Common.unif Response)) (keyEarly (U := U)) keyEarly' where
  inj := by rintro ((_ | _ | _ | _ | _ | _) | _) ((_ | _ | _ | _ | _ | _) | _) e <;> simp_all [keyEarly]
  law := by rintro ((_ | _ | _ | _ | _ | _) | _) <;> exact PMF.map_id _
theorem embeds_keyLate : Embeds Cel.law (laws Cel.law (Keyed.Cell.law fun _ => Common.unif Response)) (keyLate (U := U)) keyLate' where
  inj := by rintro (_ | _ | _ | _ | _ | _) (_ | _ | _ | _ | _ | _) e <;> simp_all [keyLate]
  law := by rintro (_ | _ | _ | _ | _ | _) <;> exact PMF.map_id _
theorem forwards₂ : Forwards Desk.isAsk Cel.open (host₂ U) := by
  rintro (z | _ | _ | _ | _ | _) s hx <;> try cases hx
  exact .inr ⟨cellOf z, partOf z, open_cellOf z, by cases z <;> rfl⟩
theorem card_B32 : (Fintype.card B32 : ℝ) = 2 ^ 256 := by
  have : Fintype.card B32 = 256 ^ 32 := by simp [B32]
  rw [this]; norm_num
theorem card_hid : Fintype.card (Hid U) = (Uᶜ.card).choose 2 := by
  rw [Fintype.card_subtype, ← Finset.card_product_filter_lt]
  congr 1; ext p; simp [and_comm]
theorem keys_near (U) (D : Caller (Desk.Ans (Γ := Γ))) (v : Gains) (w : ℕ) (b : v.Bounds Desk.isAsk D) (c : Sess.Costs Desk.cost (D ()) w) :
    let m := Uᶜ.card
    Near (desk₁ U D) (desk₂ U D) (v.hideX 1 w (m.choose 2 / 2 ^ 256)) (v.hideE 1 w (m.choose 2 / 2 ^ 256) + m.choose 2 ^ 2 / 2 ^ 257) := by
  have := keys B32 (Hid U) (Dig × ℕ) (fun _ => Response) (fun _ _ => True) (fun _ => Common.unif Response) ((Uᶜ.card).choose 2) _ _
    (fun _ => by simp [card_hid]) <| bounds_layer (ν₀ := Cel.law) (s := ()) (ok := fun _ => True) (r := toKeys) (k := (· matches .mask ..))
    (forwards₂ (U := U)) (by
      rintro (⟨a, sd⟩ | x | ⟨key, x⟩ | _ | _ | _) hz <;> try cases hz
      exacts [⟨.inr (.sown a sd), id, by simp, rfl⟩, ⟨.inr (.content x), id, by simp, rfl⟩, ⟨.inl (.ask key x), id, by simp, rfl⟩])
    (by
      rintro (_ | z | _ | _ | ⟨i, l, ct, n⟩ | _) s hx
      · cases hx rfl
      · cases z <;> exact ⟨Bool.toNat_le _, fun _ => trivial⟩
      · exact ⟨le_of_eq_of_le rfl zero_le, fun _ => ⟨le_of_eq_of_le rfl zero_le, fun _ => trivial⟩⟩
      · exact ⟨le_rfl, fun _ => trivial⟩
      · simp only [host₂, still, base]; split_ifs
        exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
      · trivial)
    (by rintro (_ | _ | _ | _ | _ | _) <;> exact ⟨le_rfl, fun _ => trivial⟩) c b
  rw [Keyed.early, Keyed.late, through_still embeds_keyEarly keying (by rintro (_ | _ | _ | _ | _ | _) <;> rfl) trivial,
    through_still embeds_keyLate call (by rintro (_ | _ | _ | _ | _ | _) <;> rfl) trivial, card_hid, card_B32] at this
  simp only [via_self, Gains.under, max_self, zero_add, one_mul] at this
  rw [← pow_succ'] at this
  exact_mod_cast this
end Glaze.Game.Quantum.Sessions.Desks
