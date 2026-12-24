import KeyMoves.Bytes.Proof.CoreFlatTr

/-! # What one move of the translator spends -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {o : Act (On T) → Bool} {κ : ℕ} (G : Scene F)

theorem costs_mend (v x y) : Costs o κ (Tr.mend G v x y) x.strings.length := by
  simp only [Tr.mend]; split
  · rename_i part _ _ _
    refine .elim _ (.pure _) fun r => .last ((Costs.mapM (w := fun g => (part g).keys.length) _ fun g => .map (costs_uncover ..)).mono
      ((sum_filter_le ..).trans ?_)) fun _ => .pure _
    simp only [Act.strings, List.length_flatMap, List.length_map, le_refl]
  · rename_i a _ _ a'
    split
    · refine .ite _ (.last ((Costs.mapM (w := fun z : (ℕ × Cell (On T) × Wrap (On T)) × ℕ × Cell (On T) × Wrap (On T) => z.1.2.2.keys.length) _
        fun z => ?_).mono ((sum_zip_le a.cells a'.cells fun y => y.2.2.keys.length).trans ?_)) fun _ => .pure _) (.pure _)
      · split
        exacts [.ite _ (.map (costs_uncover ..)) (.pure _), .pure _]
      · simp only [sum_add_const, Act.strings, Answer.strings, List.length_append, List.length_flatMap, List.length_cons, List.length_map, add_comm _ 1]
        omega
    · exact .pure _
  · exact .elim _ (.pure _) fun _ => .free (costs_macKey ..) fun _ => (Costs.last (.note [] [] [_]) fun _ => .pure _).mono (by simp [Act.strings, Request.strings])
  · exact .pure _
variable (ho : Mark o)
include ho
theorem mend_mark (v x y) : Leaves (fun y' => (o y').toNat ≤ (o y).toNat) (Tr.mend G v x y) := by
  simp only [Tr.mend]; split
  · cases (v.state.place _).runs _
    exacts [le_rfl, leaves_seq (leaves_any _) fun _ _ => by simp [Leaves, pure, ho.roots]]
  · split
    · split
      exacts [leaves_seq (leaves_any _) fun _ _ => by simp [Leaves, pure, ho.file], le_rfl]
    · exact le_rfl
  · cases val 0 (State.member G.D v.state _)
    exacts [le_rfl, leaves_seq (leaves_any _) fun _ _ => leaves_seq (leaves_any _) fun _ _ => le_rfl]
  · exact le_rfl
theorem costs_form (s s' x) : Costs o κ (Tr.form G s s' x) 1 := by
  cases x
  case invite =>
    exact .elim _ (.pure _) fun _ => .zero <| .free (.mapZero _ fun _ => .elim _ (.pure _) fun _ => .free (costs_get ..) fun _ => .free (costs_get ..) fun _ =>
      .free (costs_get ..) fun _ => .pure _) fun _ => .free (costs_get ..) fun _ => .pure _
  case openCoins => exact .elim _ (.pure _) fun _ => .ite _ (.pure _) (.zero (.map (.read _)))
  case disclose | complain | showSeed => exact .zero (.mapZero _ fun _ => costs_bitsOf ..)
  case send => exact .elim _ (.pure _) fun _ => .free (.mapZero _ fun _ => .map (costs_bytes G ho _)) fun _ => .free (costs_macs ..) fun _ => .pure _
  case roots =>
    refine .elim _ (.pure _) fun r => ?_
    split
    exacts [.free (.mapZero _ fun _ => costs_digest ..) fun _ => .free (.mapZero _ fun _ => costs_get ..) fun _ =>
      .free (.mapZero _ fun _ => costs_get ..) fun _ => .pure _, .pure _]
  case deal => exact .elim _ (.pure _) fun _ => .zero (.map (costs_get ..))
  case bind => exact .free (.mapZero _ fun _ => costs_get ..) fun _ => .free (costs_macs ..) fun _ => .pure _
  case ask => exact .elim _ (.pure _) fun _ => .free (costs_get ..) fun _ => .free (costs_get ..) fun _ => .pure _
  case answer =>
    refine .elim _ (.pure _) fun w => ?_
    split
    exacts [.free (.mapZero _ fun _ => costs_bytes G ho _) fun _ => .free (costs_macKey ..) fun _ =>
      .free (costs_get ..) fun _ => .free (.mapZero _ fun _ => costs_get ..) fun _ => .pure _, .pure _]
  case drawSalt => exact .zero (.map (costs_get ..))
  all_goals exact .zero (costs_macs ..)
theorem costs_string (v x) : Costs o κ (Tr.string G v x) (4 + x.strings.length) := by
  cases x
  case prf | mac => exact (costs_label ..).bind fun _ => .zero (.map (costs_get ..))
  case cell => exact (Costs.last (.note [_] [] []) fun _ => .free (.act (ho.openSeal _)) fun _ => .map (costs_get ..)).mono (by simp [Ora.strings])
  case pad =>
    refine (Costs.last (.note [_] [] []) fun b => ?_).mono (by simp [Ora.strings])
    split
    exacts [.free (.act (ho.unwrap _)) fun _ => .free (costs_get ..) fun _ => .free (costs_bitsOf ..) fun _ => .pure _, .map (costs_get ..)]
  all_goals exact (Costs.last (.note _ [] []) fun _ => .map (costs_get ..)).mono (by simp)
/-- The marked acts of a move, where a read of weights counts `w`. -/
def marked (o : Act (On T) → Bool) (w : ℕ) : @Move T → ℕ | .act x _ => (o x).toNat | .weights _ => w | _ => 0
theorem move_flat {w : ℕ} (hw : ∀ a e, (o (.weights a e)).toNat ≤ w) (ha : ∀ (b : Book F) s x, o (b.act G s x) = o x) (m v) :
    Flat (fun _ => True) (price o κ) (Tr.move G m v) (κ * Move.weight m + marked o w m) := by
  cases m
  case act x ev =>
    simp only [Tr.move]; split; swap; · trivial
    refine Flat.mono (n := κ * x.strings.length + (κ * 0 + (κ * (256 + x.strings.length) + (κ * x.strings.length + ((o x).toNat + κ * 1))))) ?_
      (by simp only [Move.weight, marked]; nlinarith [Nat.zero_le (κ * x.strings.length), Nat.zero_le κ])
    refine ((Costs.note _ [] []).mono (by simp)).out.bind fun b => (costs_needs ..).out.bind fun l =>
      ((Costs.mapM (w := fun _ => 1) _ fun _ => costs_passes ..).mono (by simp)).out.bind fun ok =>
      (costs_mend ..).out.bind_of (mend_mark G ho ..) fun y hy => ?_
    split; swap; · trivial
    refine Flat.bind (p := Tr.act y) ⟨trivial, ha b _ x ▸ hy, fun _ => trivial⟩ fun r => Costs.out ?_
    split
    exacts [.pure _, .last (costs_form G ho ..) fun _ => .free (costs_signs ..) fun _ => .free (.act (ho.look ..)) fun _ => .pure _]
  case str x => cases x <;> first | trivial | exact (costs_string G ho v _).map.out
  case val => exact (Costs.last (costs_label ..) fun _ => .map (costs_value G ho ..)).out
  case weights d =>
    refine ((Costs.note [_] [] []).mono (m := 4) (by simp)).out.bind fun b => Flat.bind (m := 0) ?_ fun _ => trivial
    unfold Tr.weights; split
    exacts [Flat.bind (m := 0) (p := Tr.act _) ⟨trivial, hw .., fun _ => trivial⟩ fun _ => trivial,
      Flat.bind (m := 0) (p := Tr.read _) ⟨trivial, Nat.zero_le _, fun _ => trivial⟩ fun _ => trivial]
  case check => exact ((Costs.last (.note _ [] []) fun _ => .map (costs_check ..)).mono (by simp [Move.weight])).out

end KeyMoves.Bytes
