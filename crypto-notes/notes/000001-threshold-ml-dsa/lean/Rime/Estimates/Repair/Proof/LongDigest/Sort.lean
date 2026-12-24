import Common.Hops.Proof.LastLayer
import Rime.Estimates.Repair.Proof.LongDigest.Plan
open Common.Hop Common.Hop.Last
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Cd
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {Γ α : Type} {n : ℕ}
abbrev Under (T : Signer G) := Prog (Dealt.Call T ⊕ Spot G ⊕ Low₀ T) (Two Dealt.Call.Reply (Two Spot.Ans (Below T)))
def thru (ld : Party G) (d : Data G) : (z : Ora T ⊕ Spot G) → Under T (Two Ora.Ans Spot.Ans z)
  | .inl z => right (answerOf ld d z) | .inr z => call (Sum.inr (Sum.inl z))
theorem readsOf_ora (ld : Party G) (d : Opened G × Data G) (z : Ora T) :
    readsOf ld d (.ora z) = right ((reads d.1 z).via (thru ld d.2)) := rfl
def spotCode (code : (β : Type) → β → Γ) : (z : Spot G) → z.Ans → Γ
  | .inl (.inr c), m => code Coin (glue c.2 m)
  | z, r => code z.Ans r
def lowCode (code : (β : Type) → β → Γ) : (z : Low₀ T) → Below T z → Γ
  | .inr (.pad _ j d), y => code (Dig × (Fin (dealtBy j).length → Wide)) (d, y)
  | z, r => code (Below T z) r
variable [AddCommGroup Γ] {enc' : (y : Dealt.Call T) → y.Reply → Γ} {spot : (z : Spot G) → z.Ans → Γ} {low : (z : Low₀ T) → Below T z → Γ}
theorem ends_low (e : α → Γ) {p : Low T α} (h : Hop.Ends (fun _ => true) low (e <$> p) n) :
    Hop.Ends (onSide fun _ => true) (codes enc' (codes spot low)) (e <$> (right (side p) : Under T α)) n := by
  have m (p : Low T α) : e <$> (right (side p) : Under T α) = right (side (e <$> p)) := by
    rw [side, side, Hop.via_map, right_map]
  rw [m]
  generalize e <$> p = q at h
  induction q generalizing n with
  | ret a => trivial
  | draw q k ih => exact h
  | ask z k ih =>
    have := h.2
    refine ⟨rfl, ?_⟩
    split_ifs at this ⊢ with c
    · exact this.imp fun b e r => (congrArg (fun p => (right (side p) : Under T Γ)) (e r)).trans rfl
    · exact ⟨this.1, fun r => ih r (this.2 r)⟩
theorem ends_one {Q : Type} {R : Q → Type} {o : Q → Bool} {enc : (x : Q) → R x → Γ} (z : Q) (h : o z) (e : R z → Γ) :
    Hop.Ends o enc (e <$> (call z : Prog Q R _)) 2 := ⟨h, (if_neg (by omega)).mpr ⟨by omega, fun _ => trivial⟩⟩
theorem ends_read (code : (β : Type) → β → Γ) (ld : Party G) (s : Box' T) (x : Repair.Point G) (hx : ∀ V c, x ≠ .rho V c) :
    Hop.Ends (fun _ => true) (lowCode code) (code x.Ans <$> read ld 13 s x) 2 := by
  have image (V j x) : Hop.Ends (fun _ => true) (lowCode code) (code (Point.image V j x).Ans <$> readImage (T := T) 13 V j x) 2 :=
    ⟨rfl, (if_neg (by omega)).mpr ⟨by omega, fun r => ends_add rfl le_rfl 0 fun y => congrArg Prog.ret (zero_add _).symm⟩⟩
  cases x
  case rho => exact (hx _ _ rfl).elim
  case image V j x =>
    rw [read]
    split
    · split_ifs
      exacts [trivial, ends_one _ rfl _, image ..]
    · exact image ..
  case coin => rw [read]; split_ifs <;> exact ends_one _ rfl _
  case dealDigest => rw [read, readHid]; split_ifs <;> exact ends_one _ rfl _
  case pieceKey => rw [read, readHid]; split_ifs <;> exact ends_one _ rfl _
  case partyKey => rw [read, readHid]; split_ifs <;> exact ends_one _ rfl _
  all_goals exact ends_one _ rfl _
theorem ends_reads {code : (β : Type) → β → Γ} (h : Xors Γ code) (ld : Party G) (d : Opened G × Data G) (x : Repair.Point G) :
    Hop.Ends (onSide fun _ => true) (codes enc' (codes (spotCode code) (lowCode code)))
      (code x.Ans <$> (reads (T := T) d.1 (.h x)).via (thru ld d.2)) 2 := by
  have pass (x : Repair.Point G) (hx : ∀ V c, x ≠ .rho V c) : Hop.Ends (onSide fun _ => true) (codes enc' (codes (spotCode code) (lowCode code)))
      (code x.Ans <$> (ora (T := T) (.h x)).via (thru ld d.2)) 2 := by
    rw [ora, via_call]; exact ends_low _ (ends_read code ld _ x hx)
  have one (b a) : Hop.Ends (onSide fun _ => true) (codes enc' (codes (spotCode code) (lowCode code)))
      (code (Key × Dig) <$> (row (T := T) b a).via (thru ld d.2)) 2 :=
    ends_one (Q := Dealt.Call T ⊕ Spot G ⊕ Low₀ T) (.inr (.inl (.inr (b, a)))) rfl _
  cases x
  case coin p j c =>
    rw [reads]; split
    · exact pass _ nofun
    · refine ⟨rfl, (if_neg (by omega)).mpr ⟨by omega, fun y => ?_⟩⟩
      obtain ⟨b, hb⟩ := h y c
      exact ends_add rfl le_rfl b fun m => congrArg Prog.ret (hb m)
  case rho V c =>
    rcases d.1 with _ | ⟨a, r⟩ <;> rw [reads]
    · exact one ..
    · split_ifs
      exacts [one .., trivial, one ..]
  all_goals exact pass _ nofun
theorem sorts : Sorts := fun G T ld j hj Γ _ code h => by
  refine ⟨codes (fun e => e.elim) (codes (spotCode code) (lowCode code)), fun u z one => ?_, fun t x hx => ?_⟩
  · rcases z with e | ((z | z) | z) | z | z
    · exact e.elim
    · exact one
    · exact fun a b e => LeftInverse.injective (drop_glue z.2) (u (.ora (.h (.coin 0 ld 0))) rfl e)
    · exact one
    · exact one
    · cases z
      case pad V i d => exact fun a b e => congrArg Prod.snd (u (.ora (.h (.image V i 0))) rfl (a₁ := (d, a)) (a₂ := (d, b)) e)
      all_goals exact one
  cases x <;> try cases hx
  rename_i z
  cases z
  case s x => exact .inl ⟨.s x, id, rfl, rfl, fun _ => rfl⟩
  case f y => exact .inl ⟨.f y, id, rfl, rfl, fun _ => rfl⟩
  all_goals
    refine .inr (ends_mono ?_ hj)
    rw [readsOf_ora, ← right_map]
    refine ends_right (a := fun _ => false) ?_
  · exact ends_reads h ld t _
  · rw [reads, ora, via_call]
    · refine ends_low _ ?_
      rw [ask]; split_ifs
      exacts [trivial, ends_one _ rfl _]
    all_goals nofun
end Rime.Estimates.Repair.Still.Keygen.Cd
