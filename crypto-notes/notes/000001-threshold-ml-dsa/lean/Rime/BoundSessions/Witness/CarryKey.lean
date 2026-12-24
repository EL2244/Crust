import Rime.BoundSessions.Model.Game
import Rime.BoundSessions.Proof.HashBytes.OrderStep
import Rime.Witness.Live.KeyEval
namespace Rime.BoundSessions.Encoding
export Rime.Encoding (role)
end Rime.BoundSessions.Encoding
namespace Rime.BoundSessions.Model
export Rime.Model (Tests setting)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Whole
export Rime.Whole (Sizes above_len hide_lt keys_len led_lt num_lt parts_len parties_len sent_lt xor_lt)
end Rime.BoundSessions.Whole
noncomputable section
namespace Rime.BoundSessions.Model.Wit
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Encoding Rime.BoundSessions.Whole
variable {ρ : Row} {W : World ρ.n} {C : Coding (signer ρ W)}
variable (S : C.Sound) (z : Sizes C.w) {p : Description (setting ρ W)} (h : p.name.length < 256) (e : Tests) (x : Key) (i : Party (setting ρ W))
theorem small_four (few : (setting ρ W).n ≤ 5) (j : Party (setting ρ W)) {l : List Seed} (e : l.length = fourLength j) :
    Whole.Small (.entry (.ofFour l : Entry (setting ρ W))) := by
  have a : (dealers j).length ≤ (Rime.below j).length := List.length_filter_le ..
  have b : (Rime.below j).length < (List.finRange (setting ρ W).n).length :=
    List.length_filter_lt_length_iff_exists.2 ⟨j, List.mem_finRange j, by simp⟩
  have c : l.length ≤ 5 := by rw [e, fourLength]; rw [List.length_finRange] at b; split <;> omega
  have s := sized_ofFour (G := setting ρ W) c
  unfold Entry.ofFour at s ⊢
  dsimp only at s ⊢
  split_ifs at s ⊢
  exacts [s, ⟨s, nofun⟩, s]
include S z
theorem tidy_sign (c m r) : Tidy C (identitySign x c m r) fun _ => True :=
  tidy_then (tidy_H S z (x := .identity _) trivial) fun _ => tidy_need _
include h
theorem tidy_round1 : Tidy C (round1 p x i) fun r => Shaped r.2 :=
  tidy_then (tidy_H S z (x := .description _) h) fun _ => tidy_then (tidy_sample _) fun _ => tidy_then (tidy_H S z (x := .run ..) trivial) fun _ =>
    tidy_then (tidy_H S z (x := .draw _ _ .role) trivial) fun _ => tidy_then (tidy_H S z (x := .draw _ _ .nonce) trivial) fun _ =>
    tidy_then (tidy_H S z (x := .dealDraw ..) trivial) fun _ => tidy_then (tidy_H S z (x := .coin ..) trivial) fun _ =>
    tidy_then (tidy_mapM fun j _ => tidy_bind (tidy_payload S z _ i j) fun _ e => tidy_H S z (x := .dealDigest ..) e) fun _ => tidy_pure trivial
theorem tidy_first (σ rs mine a) : Tidy C (round e p x i (.one σ rs mine) (.one a)) fun r => ∀ a ∈ r.2, Shaped a := by
  have n := num_lt z.few
  simp only [round]
  refine tidy_then (tidy_H S z (x := .description _) h) fun pid => tidy_tested fun t => ?_
  have tail : Tidy C (do
      let vw₁ ← view pid 1 fun j => .one (a j)
      let m : SecondEntry (setting ρ W) := ⟨(W.kem.gen (← H (.draw σ vw₁ .kem))).1, ← H (.dealDraw rs .coin)⟩
      let s ← identitySign x "round" (← H (.round vw₁ 2 (number i) (← H (.entry (.two m))))) (← H (.draw σ vw₁ .sig))
      pure (Message.two (m, s), some (Run.two σ rs vw₁ a (m, s)))) fun r => ∀ a ∈ r.2, Shaped a :=
    tidy_then (tidy_view S z _ (by omega) fun j => (t.2 j).trans_lt (above_len z.few j)) fun _ =>
    tidy_then (tidy_H S z (x := .draw _ _ .kem) trivial) fun _ =>
    tidy_then (tidy_H S z (x := .dealDraw ..) trivial) fun _ => tidy_then (tidy_H S z (x := .entry (.two _)) trivial) fun _ =>
    tidy_then (tidy_H S z (x := .round ..) ⟨by omega, n i⟩) fun _ => tidy_then (tidy_H S z (x := .draw _ _ .sig) trivial) fun _ =>
    tidy_then (tidy_sign S z ..) fun _ => tidy_pure (by rintro _ ⟨⟩; trivial)
  exact tidy_ite (tidy_then (tidy_all fun _ _ => tidy_all fun _ _ =>
    tidy_then (tidy_H S z (x := .dealDigest ..) (by simp [Whole.Small])) fun _ => tidy_any _) fun _ => tail) tail
theorem tidy_second (σ rs V e₁ mine a) : Tidy C (round e p x i (.two σ rs V e₁ mine) (.two a)) fun r => ∀ a ∈ r.2, Shaped a := by
  have n := num_lt z.few
  simp only [round]
  repeat' first
    | with_reducible first
      | exact tidy_pure trivial | exact tidy_any _ | exact tidy_expand _ | exact tidy_piece S z .. | exact tidy_keyId S z ..
      | exact tidy_mono (tidy_payload S z ..) fun _ _ => trivial
      | apply tidy_then | apply tidy_ite | apply tidy_mapM | apply tidy_all | intro _
    | exact tidy_pure (by rintro _ ⟨⟩; trivial)
    | exact tidy_view S z _ (by omega) fun _ => trivial
    | refine tidy_H S z ?_; first | trivial | exact h | exact n _ | exact ⟨by omega, n _⟩ | exact ⟨n _, n _⟩ | exact hide_lt z.few ..
theorem tidy_third (σ rs V V' e₁ rho sid k mine a parcel) :
    Tidy C (round e p x i (.three σ rs V V' e₁ rho sid k mine) (.three a parcel)) fun r => ∀ a ∈ r.2, Shaped a := by
  have n := num_lt z.few
  simp only [round]
  refine tidy_then (tidy_H S z (x := .description _) h) fun _ => tidy_tested fun t => tidy_then (tidy_H S z (x := .draw _ _ .kem) trivial) fun _ =>
    tidy_then (tidy_mapM fun j m => tidy_then (tidy_H S z (x := .pair ..) ⟨n _, n _⟩) fun _ =>
      tidy_then (tidy_H S z (x := .tag ..) ?_) fun _ => tidy_then (tidy_any _) fun _ => tidy_then (tidy_H S z (x := .pad _) trivial) fun _ =>
      tidy_then (tidy_H S z (x := .dealDigest ..) (hide_lt z.few ..)) fun _ => tidy_then (tidy_any _) fun _ =>
      tidy_then (tidy_H S z (x := .give _) trivial) fun _ => tidy_pure trivial) fun got =>
    tidy_then (tidy_view S z _ (by omega) fun j => ?_) fun _ => tidy_ite
      (tidy_then (tidy_pure trivial) fun _ => tidy_then (tidy_mapM fun _ _ => tidy_H S z (x := .lock ..) trivial) fun _ =>
        tidy_pure (by rintro _ ⟨⟩; exact fun j => (t.2.2 j).2.1))
      (tidy_then (tidy_H S z (x := .dealDraw ..) trivial) fun _ => tidy_then (tidy_mapM fun _ _ => tidy_H S z (x := .lock ..) trivial) fun _ =>
        tidy_then (tidy_pure trivial) fun _ => tidy_then (tidy_mapM fun _ _ => tidy_H S z (x := .lock ..) trivial) fun _ =>
        tidy_pure (by rintro _ ⟨⟩; exact fun j => (t.2.2 j).2.1))
  · have := sent_lt z.few j i; have := t.2.1 j m; show _ < _; omega
  · have u := above_len z.few j; have b := led_lt z.few j; obtain ⟨t₁, ⟨c, d⟩, f⟩ := t.2.2 j
    have k (y) (m : y ∈ (a j).images) : dealtBy j ≠ [] ∧ y.2.length = (dealtBy j).length := by
      rw [Option.mem_def.1 m] at f; split_ifs at f with l
      · cases f
      · exact ⟨l, Option.some.inj f⟩
    exact ⟨⟨by rw [t₁]; exact u, by rw [t₁]; exact c, d, fun y m l => (k y m).1 (List.length_eq_zero_iff.1 (by rw [← (k y m).2, l]; rfl))⟩,
      fun y m => by have := (k y m).2; omega⟩
theorem tidy_fourth (σ rs V V' rho sid e₃ k got mine a) (l : ∀ j, Listed j (ThirdEntry.pairIds (e₃ j)) (e₃ j).sessionKey) :
    Tidy C (round e p x i (.four σ rs V V' rho sid e₃ k got mine) (.four a)) fun r => ∀ a ∈ r.2, Shaped a := by
  have n := num_lt z.few
  simp only [round]
  refine tidy_tested fun t => tidy_then (tidy_mapM fun _ _ => tidy_elim (tidy_pure trivial) fun _ =>
      tidy_then (tidy_H S z (x := .image ..) trivial) fun _ => tidy_then (tidy_any _) fun _ => tidy_pure trivial) fun _ =>
    tidy_then (tidy_any _) fun _ => tidy_then (tidy_view S z _ (by omega) fun j => small_four z.few j (t.2 j)) fun _ =>
    tidy_then (tidy_H S z (x := .description _) h) fun _ => tidy_then (tidy_H S z (x := .publicValues _) l) fun _ =>
    tidy_then (tidy_H S z (x := .group ..) trivial) fun _ =>
    tidy_bind (tidy_length fun _ _ => tidy_H S z (x := .pairKey _) trivial) fun κ hk =>
    tidy_bind (tidy_length fun c _ => by
      split
      · exact tidy_ite (tidy_H S z (x := .dealDraw ..) trivial) (tidy_pure trivial)
      · exact tidy_fail) fun y hy => tidy_then (tidy_H S z (x := .dealDraw ..) trivial) fun _ =>
      tidy_then (tidy_H S z (x := .mac ..) ⟨n _, ?_⟩) fun _ => tidy_then (tidy_H S z (x := .box ..) trivial) fun _ =>
      tidy_then (tidy_unbox S z _ _ (n _) _) fun _ => tidy_then (tidy_discard (tidy_load S z ..)) fun _ => tidy_then (tidy_any _) fun _ =>
      tidy_then (tidy_H S z (x := .certify ..) ⟨n _, (xor_lt z.few ..).trans (by norm_num)⟩) fun _ =>
      tidy_then (tidy_H S z (x := .draw _ _ .sig) trivial) fun _ => tidy_then (tidy_sign S z ..) fun _ => tidy_pure (by rintro _ ⟨⟩)
  have : (held i).length ≤ 32 := (List.length_filter_le ..).trans (parts_len z.few)
  have : (others i).length ≤ (parties (setting ρ W)).length := List.length_filter_le ..
  have := this.trans ((parties_len (G := setting ρ W)).trans_le z.few)
  simp only [keys_len, List.length_append, List.length_cons]; omega
theorem tidy_round {a : Run (setting ρ W)} (s : Shaped a) (r) : Tidy C (round e p x i a r) fun r => ∀ a ∈ r.2, Shaped a := by
  cases a <;> cases r <;> first
    | exact tidy_fail | exact tidy_first S z h .. | exact tidy_second S z h .. | exact tidy_third S z h ..
    | exact tidy_fourth S z h _ _ _ _ _ _ _ _ _ _ _ _ _ _ s
end Rime.BoundSessions.Model.Wit
