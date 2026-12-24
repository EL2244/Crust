import RobustTables.Witness.Signs.Ends
import RobustTables.Witness.Rows
import RobustTables.Proof.Sound.CleanForms
import MoulinTables.Proof.Honest.Pass
import MoulinTables.Proof.Coin.Tail
import MoulinTables.Proof.Known
import MoulinTables.Proof.Verdict
import MoulinTables.Proof.Shifts
import MoulinTables.Proof.TableBounds
import MoulinTables.Witness.Key

/-! # The coordinator signs after an event

The claims on progress speak of blame and of sound ends, and also hold for code that never signs. Here the code of the coordinator signs with a chance of one half or more,
after silent cheaters have ended its first batch. The key has the zero matrix and the zero secret, members draw zero noise, and the hash gives one admitted challenge at
`w₁ = 0`. So the format always holds, and the chance is that of the verdict. It is no rate for keys and noise of proofs/frazil-robust.md. The verifier then
accepts any short `z`, nobody is named, no dispute, (Z1) or (Z2) runs, and the sampler is not that of `InNumbers`. It shows that the code reaches the signed end after an event. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm Rows Signs
open MoulinCores (Chal bits)
open scoped ENNReal
variable {p : Profile} {d : MoulinTables.Chains} {X : Firm p}

/-- **Three steps of the rule sign after an event.** Let `Progress` hold. Take a setting that meets `Met` with `f ≤ 8` and 11 or more digits, one or more cheaters that name zeros and
answer nothing, a cap of 72 or more attempts, lists of 3 to 15 positions, a key with zero matrix and zero secret, the sampler that gives zero, and a function for `H` with one admitted
challenge at `w₁ = 0`. With a chance of at least 0.53 the books then end with one event, which made all cheaters late, and one list, which holders outside the corrupt set have
signed with a signature that the stock verifier accepts. -/
theorem signs_after_event_of (hP : Progress) (h : Met p d X) (hf : p.f ≤ 8) (hr : 11 ≤ X.digits) {C C' : Finset p.Party} (fine : X.Fine C C' (bits 256)) (hC : C.Nonempty)
    {Q k : ℕ} (hQ : 72 ≤ Q) (k1 : 1 ≤ k) (k5 : k ≤ 5) (msg : Books p → Bytes) {key : Key} (hA : key.1.2 = 0) (hs : key.2 = 0) {H : Bytes → Out} {c : Chal}
    (adm : Admitted c) (hc : ∀ B, sampleInBall (H (MoulinCores.commitment H key.pub.pk (msg B) 0)) = c) :
    .ofReal 0.53 ≤ (ends C (mute X) C' Q H (fun _ => pure 0) key (rule X k msg) 3).toOuterMeasure {r | Signed C H key r.1.1} := by
  set law := ends C (mute X) C' Q H (fun _ => pure 0) key (rule X k msg) 3
  have hk : KeyTest key.2 := by rw [hs]; simp [KeyTest, gram, cross, MoulinCores.sideSquares, Negacyclic.mul, Negacyclic.elt]
  have short : size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4 := by rw [hs]; exact ⟨size_zero.trans_le (by norm_num), size_zero.trans_le (by norm_num)⟩
  have hT : p.T₂ ≤ 25 := by
    have a := card_le_univ (p.narrow 0 0); have b := h.ok.holders.1
    rw [(h.ok.profile.panels 0).2, Fintype.card_fin] at a; omega
  have many : p.T ≤ #({} : Books p).active := enough_active h.ok (C := ∅) (Nat.zero_le _) (by simp)
  have first : rule X k msg {} = .batch (fresh X {}) 1 := if_neg fun e => e.2.2 rfl
  have three := ends_three (Q := Q) h.laid hC C' H (fun _ => pure 0) hk first (first ▸ rule_admitted h.laid k1 k5 msg {} many fun _ => show 0 + 36 ≤ Q by omega)
    (by rw [(fresh_mem h.laid many).2]; simp [Books.active])
  set b := second X C (fresh X {})
  obtain ⟨-, calls, slip, -⟩ := progress_met h hf C ((card_le_card fine.sub).trans fine.card.le) (mute X) (fun _ _ => ⟨trivial, trivial, trivial⟩) Q k msg (n := 3) (by norm_num)
  have unsound := (hP p X C C' (mute X) Q _ H (fun _ => pure 0) key _ 3 _ _ _ fine calls).trans (ENNReal.ofReal_le_ofReal slip.le)
  have audited := audited_le (Q := Q) h.laid (fun B b a e => (rule_batches (k := k) h.laid msg B b a e).2.1) (b := b) (a := 36 * b) (by simp [h.laid.attempts]) C C' (mute X) H
    (fun _ => pure 0) key 3
  have refused := refused_le (X := X) (a := 36 * b) (κ := 128 * b) C C' Q (passRate_of (verdict coinTail knownErrors) knownErrors shifts tableBounds) h.ok.profile
    short.1 short.2 hk (hc {} ▸ fit_sampleInBall _ (hc {} ▸ adm)) H (fun _ => pure 0) (rule X k msg) 3
  rw [← mean_ind] at unsound ⊢
  have fails : mean law (fun r => ind (¬ Signed C H key r.1.1)) ≤ .ofReal (bits 61) + 36⁻¹ + .ofReal 0.44 := by
    refine le_trans (mean_mono _ fun r hr' => ?_) ((mean_add ..).trans_le (add_le_add ((mean_add ..).trans_le (add_le_add unsound audited)) refused))
    by_cases no : Signed C H key r.1.1
    · rw [ind_neg (not_not.2 no)]; exact zero_le
    rw [ind_pos no]
    by_cases sound : Sound C (rule X k msg) H key r.1.1 r.1.2 r.2.1 r.2.2
    swap; · rw [ind_pos sound, add_assoc]; exact le_self_add
    rcases sound_three cleanForms h fine hr hT hA hs hQ k1 k5 adm hc sound (three r hr') (ends_calm h.ok C C' _ Q H _ 3 r hr') with e | e | ⟨e, w, fail⟩
    · exact (no e).elim
    · rw [ind_pos e]; exact le_add_right le_add_self
    · have made (y) (hy : y ∈ X.items b) := ends_made H _ _ 3 r hr' y ⟨b, e, hy⟩
      rw [refusal_made ⟨made _ (by simp [h.laid.items]) nofun, made _ (by simp [h.laid.items]) nofun⟩ w, ind_pos fail]
      exact le_add_self
  have all := (mean_ind_add_not law fun r => Signed C H key r.1.1).ge.trans (add_le_add_right fails _)
  have tiny : bits 61 ≤ 1 / 2 ^ 20 := Honest.bits_le (by norm_num)
  have sum : ENNReal.ofReal (bits 61) + 36⁻¹ + .ofReal 0.44 ≤ .ofReal 0.47 := by
    rw [show (36⁻¹ : ℝ≥0∞) = .ofReal 36⁻¹ by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num, ← ENNReal.ofReal_add (Honest.bits_pos _).le (by norm_num),
      ← ENNReal.ofReal_add (add_nonneg (Honest.bits_pos _).le (by norm_num)) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num at tiny ⊢; linarith)
  refine (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := 0.47))).1 (le_trans ?_ (all.trans (add_le_add_right sum _)))
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-- **On both rows the coordinator signs after an event.** Among 4 holders with 11 digits and among 25 with 12 digits, beside each set of 1 to `f` silent
cheaters, three steps of the rule with lists of three positions end with one event and a signed list with a chance of at least 0.53, under the zero key, zero noise and a constant hash. -/
def SignsAfterEvent : Prop := ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)], ∃ (p : Profile) (d : MoulinTables.Chains) (X : Firm p),
    (p.N, p.f, p.T₁, p.T₂, X.digits) = x ∧ Met p d X ∧ ∃ o : Out, ∀ C : Finset p.Party, C.Nonempty → #C ≤ p.f → ∃ C', X.Fine C C' (bits 256) ∧ ∀ msg : Books p → Bytes,
      .ofReal 0.53 ≤ (ends C (mute X) C' 72 (fun _ => o) (fun _ => pure 0) (0, 0) (rule X 1 msg) 3).toOuterMeasure {r | Signed C (fun _ => o) (0, 0) r.1.1}
theorem rows_sign_after_event_of (hP : Progress) : SignsAfterEvent := by
  intro x hx
  obtain ⟨p, d, X, e, h⟩ := premises_met x hx
  have ⟨hf, hr⟩ : p.f ≤ 8 ∧ 11 ≤ X.digits := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp only [Prod.mk.injEq] at e <;> omega
  refine ⟨p, d, X, e, h, MoulinTables.Witness.answer, fun C ne hC => (h.sets C hC).imp fun C' fine => ⟨fine, fun msg => ?_⟩⟩
  exact signs_after_event_of hP h hf hr fine ne le_rfl le_rfl (by norm_num) msg rfl rfl MoulinTables.Witness.answer_admitted.2 fun _ => rfl

end RobustTables.Witness
