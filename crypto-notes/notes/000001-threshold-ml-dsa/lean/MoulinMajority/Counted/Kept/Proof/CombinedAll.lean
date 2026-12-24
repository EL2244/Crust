import MoulinMajority.Counted.Kept.Proof.CombinedTop
import MoulinMajority.Counted.Kept.Proof.OneRows
import MoulinMajority.Counted.Kept.Proof.Stub
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Kept.Combined

theorem kem_ans {c : ℕ → ℕ} (h : Wider kemRows c) : KemAns c := by
  obtain ⟨C, s, a, p, H⟩ := kem_links
  exact ⟨_, a, p, C, s.trans (by norm_num), fun G Q' _ R' _ x E y _ _ => ⟨(H G Q' R' E y 0 _).1,
    fun t => links_of ((H G Q' R' E y 0 _).2 t) h (Nat.zero_le _) fun _ _ _ => rfl⟩⟩
theorem key_ans {c : ℕ → ℕ} (h : Wider keyRows c) : KeyAns c := by
  obtain ⟨C, s, a, p, H⟩ := key_links
  exact ⟨_, a, p, fun b l l' => ⟨C, s.trans (by norm_num), fun G x E y _ _ sh rho A set v hb r => ⟨(H G E y b sh rho A set v l l' r).1,
    fun t => links_of ((H G E y b sh rho A set v l l' r).2 t) h hb fun _ _ _ => rfl⟩⟩⟩
theorem sis_ans {c : ℕ → ℕ} (h : Wider sisRows c) : SisAns c := by
  obtain ⟨C, s, a, p, H⟩ := sis_links
  exact ⟨_, a, p, fun b l l' => ⟨C, s.trans (by norm_num), fun G x E y _ _ sh rho A set v hb r => ⟨(H G E y b sh rho A set v l l' r).1,
    fun t => links_of ((H G E y b sh rho A set v l l' r).2 t) h hb fun _ _ _ => rfl⟩⟩⟩
namespace Numbers
theorem parts : Kem c ∧ Key c ∧ Sis c :=
  parts_at (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (kem_ans (by decide +kernel)) (key_ans (by decide +kernel)) (sis_ans (by decide +kernel))
theorem claims : Claims := ⟨claims_of c parts.1 parts.2.1 parts.2.2, rows⟩
end Numbers
end MoulinMajority.Counted.Kept.Combined
