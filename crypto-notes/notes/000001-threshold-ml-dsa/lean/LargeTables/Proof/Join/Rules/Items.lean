import LargeTables.Proof.Join.Rules.Basic

/-! # The programs of attempts and kits meet the rules -/
noncomputable section
namespace LargeTables.Run.Rules
open Common Finset Function Classical SeedEngine LargeTables.Setting Frame
variable {p : Profile} {F : Frame p} {L : F.Layout} {r n : ℕ} {kid : Option F.Dg}

theorem made_ite {β : Type} {c : Prop} [Decidable c] {a b : β} (h : (if c then some a else none) = some b) : c ∧ a = b := by
  split_ifs at h with e; exact ⟨e, Option.some.inj h⟩
theorem has_spot {a : F.Index} (h : a.val < n) : Has n (F.spot a).1 := ⟨a, h, rfl⟩

theorem elim_le (e : Entry) : Sum.elim (fun _ => 17) (fun _ => 16) e ≤ 17 := by cases e <;> simp
theorem le_elim (e : Entry) : 1 ≤ Sum.elim (fun _ => 17) (fun _ => 16) e := by cases e <;> simp

section Attempts
variable (ok : F.Ok) {i : F.Set'} (hi : Has n i)
include ok hi
theorem sign_early (e) (hr : 2 < r) : Early (ρ := .bit) ((F.attempts kid n).program L) r (.sign i e) :=
  early_source ok (if_pos hi) (.inl rfl) nofun (by
    show Program.liftRound _ _ < r
    rw [liftRound_eq (s := F.attempts kid n) (ρ := .short) (l := .sign i e) (if_pos hi)]; exact hr)
theorem wide_line (e) (hr : 2 < r) (v) (hv : ∀ g, v = .inr g → F.wide.gates.layer g + 2 < r) : LineOk ((F.attempts kid n).program L) r (wideWire i e v) := by
  rcases v with (_ | b) | g
  · exact line_wire (sign_early ok hi _ hr)
  · exact line_wire (early_source ok (ρ := .bit) (x := .wideIn i e b) (if_pos hi) (.inl rfl) nofun (by show 1 < r; omega))
  · exact line_wire (early_gate ok (ρ := .bit) (x := .wideGate i e g) (if_pos hi) (.inl rfl) (hv g rfl))
theorem narrow_line (e) (hr : 2 < r) (v) (hv : ∀ g, v = .inr g → F.narrow.gates.layer g + 2 < r) :
    LineOk ((F.attempts kid n).program L) r (narrowWire i e v) := by
  rcases v with (_ | b) | g
  · exact line_wire (sign_early ok hi _ hr)
  · exact line_wire (early_source ok (ρ := .bit) (x := .narrowIn i e b) (if_pos hi) (.inl rfl) nofun (by show 1 < r; omega))
  · exact line_wire (early_gate ok (ρ := .bit) (x := .narrowGate i e g) (if_pos hi) (.inl rfl) (hv g rfl))
end Attempts

theorem sane_attempts (ok : F.Ok) (kid : Option F.Dg) (n : ℕ) (L : F.Layout) : ((F.attempts kid n).program L).Sane := by
  have lw := ok.circuits.1.1; have ln := ok.circuits.2.1.1; have dS := down_short ok
  have dep : ((F.attempts kid n).program L).depth = max F.wide.gates.depth F.narrow.gates.depth + 5 := rfl
  refine sane_of ok (by show 2 ≤ _ + 5; omega) (fun ρ x h m o e => ?_) fun ρ l u e => ?_
  · cases ρ <;> cases x <;> (try cases e)
    case bit.wideIn | bit.narrowIn | bit.toss | bit.blind | res.mu => obtain ⟨-, ⟨⟩⟩ := made_ite e; exact ⟨by simp [attempts], trivial⟩
    case bit.wideGate i a g =>
      obtain ⟨hi, ⟨⟩⟩ := made_ite e; have := lw g
      refine ⟨by simp [attempts], .inl rfl, by omega, by rw [dep]; omega, reads_quad this.2.2 fun v hv => wide_line ok hi _ (by omega) v ?_⟩
      rintro g' rfl; exact Nat.add_lt_add_right hv 2
    case bit.narrowGate i a g =>
      obtain ⟨hi, ⟨⟩⟩ := made_ite e; have := ln g
      refine ⟨by simp [attempts], .inl rfl, by omega, by rw [dep]; omega, reads_quad this.2.2 fun v hv => narrow_line ok hi _ (by omega) v ?_⟩
      rintro g' rfl; exact Nat.add_lt_add_right hv 2
    case bit.sign i a =>
      obtain ⟨hi, ⟨⟩⟩ := made_ite e
      exact ⟨by simp [attempts], .inl rfl, by rw [liftRound_eq (s := F.attempts kid n) (ρ := .short) (l := .sign i a) (if_pos hi)]; nofun⟩
    case short.key.refl a => exact ⟨by simp [attempts], by cases kid <;> rfl⟩
    case short.x i a =>
      rcases a with a | a <;> obtain ⟨hi, ⟨⟩⟩ := made_ite e <;> refine ⟨by simp [attempts], .inl rfl, by omega, by rw [dep]; omega, fun t ht => ?_⟩
      · rcases List.mem_cons.1 ht with rfl | ht
        · exact reads_lifted (if_pos hi) nofun (by show 2 < _; omega) (by show _ ^ (F.downS.n - 17) ∣ _; rw [dS]; simp)
        · obtain ⟨b, -, rfl⟩ := List.mem_map.1 ht
          exact reads_lifted (if_pos hi) nofun (by show _ + 3 < _; omega) (by
            show _ ^ (F.downS.n - (17 - b.val)) ∣ _; rw [dS, show 17 - (17 - b.val) = b.val by omega])
      · rcases List.mem_cons.1 ht with rfl | ht
        · exact reads_lifted (if_pos hi) nofun (by show 2 < _; omega) (by show _ ^ (F.downS.n - 16) ∣ _; rw [dS]; exact ⟨-31, by norm_num⟩)
        · obtain ⟨b, -, rfl⟩ := List.mem_map.1 ht
          exact reads_lifted (if_pos hi) nofun (by show _ + 3 < _; omega) (by
            show _ ^ (F.downS.n - (16 - b.val)) ∣ _; rw [dS, show 17 - (16 - b.val) = b.val + 1 by omega])
    case short.u.refl k =>
      refine ⟨by simp [attempts], by omega, le_rfl, fun a l hl => ?_⟩
      obtain ⟨y, hy, e1, e2⟩ := named_eq hl
      rw [e2, ← e1]
      refine ⟨reads_star (fun e => line_wire ?_) (fun e => line_wire ?_) _ _ _, .inr ⟨rfl, by simp only [pos]⟩⟩
      · rcases e with e | e
        · exact early_gate ok (ρ := .short) (x := .x _ (.inl e)) (if_pos (has_spot hy.1)) (.inl rfl) (by omega)
        · exact early_gate ok (ρ := .short) (x := .x _ (.inr e)) (if_pos (has_spot hy.1)) (.inl rfl) (by omega)
      · exact early_source ok (ρ := .short) (x := .key e) rfl (.inr (.inl rfl)) (by cases kid <;> nofun) (by cases kid <;> (show 0 < _; omega))
  · cases ρ <;> (try exact l.elim) <;> cases l <;> (try cases e) <;> obtain ⟨hi, ⟨⟩⟩ := made_ite e <;>
      refine ⟨by simp [attempts], by simp [attempts], ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (rintro φ ⟨⟩; done)
      | (rintro φ ⟨⟩; exact reads_quad (quad_all _) fun v _ => wide_line ok hi _ (by show 2 < _ + 3; omega) v fun g _ => by
          have := lw g; show _ < _ + 3; omega)
      | (rintro φ ⟨⟩; exact reads_quad (quad_all _) fun v _ => narrow_line ok hi _ (by show 2 < _ + 3; omega) v fun g _ => by
          have := ln g; show _ < _ + 3; omega)
      | (show _ ≤ F.downS.n; rw [dS]; first | (dsimp only; omega) | exact elim_le _)
      | (show _ ≤ max _ _ + 5; dsimp only; omega)
      | (dsimp only; omega)
      | exact le_elim _

section Kits
variable (ok : F.Ok) {i : F.Set'} (hi : Has n i)
include ok hi
theorem toss_line (hr : F.kit.toss.depth + 1 < r) (v) : LineOk ((F.kits n).program L) r (tossWire i v) := by
  rcases v with b | g
  · exact line_wire (early_source ok (ρ := .bit) (x := .coinIn i b) (if_pos hi) (.inl rfl) nofun (by show 1 < r; omega))
  · exact line_wire (early_gate ok (ρ := .bit) (x := .tossGate i g) (if_pos hi) (.inl rfl) (by have := ok.circuits.2.2.1.layered.1 g; omega))
theorem cell_line (hr : F.kit.toss.depth + 2 < r) (v) (hv : ∀ g, v = .inr g → F.kit.toss.depth + F.kit.cells.layer g + 2 < r) :
    LineOk ((F.kits n).program L) r (cellWire i v) := by
  rcases v with (b | k) | g
  · exact line_wire (early_source ok (ρ := .bit) (x := .cell i b) (if_pos hi) (.inl rfl) nofun (by
      show Program.liftRound _ _ < r
      rw [liftRound_eq (s := F.kits n) (ρ := .long) (l := .o i _) (if_pos hi)]; show 2 < r; omega))
  · exact line_lin (T := fun _ => True) (fun _ _ => trivial) fun v _ => toss_line ok hi (by omega) v
  · exact line_wire (early_gate ok (ρ := .bit) (x := .cellGate i g) (if_pos hi) (.inl rfl) (hv g rfl))
end Kits

theorem sane_kits (ok : F.Ok) (n : ℕ) (L : F.Layout) : ((F.kits n).program L).Sane := by
  obtain ⟨lt, lc⟩ := ok.circuits.2.2.1.layered; have dL := down_long ok
  have dep : ((F.kits n).program L).depth = F.kit.toss.depth + F.kit.cells.depth + 3 := rfl
  refine sane_of ok (by show 2 ≤ _ + 3; omega) (fun ρ x h m o e => ?_) fun ρ l u e => ?_
  · cases ρ <;> cases x <;> (try cases e)
    case bit.coinIn | long.cover => obtain ⟨-, ⟨⟩⟩ := made_ite e; exact ⟨by simp [kits], trivial⟩
    case bit.tossGate i g =>
      obtain ⟨hi, ⟨⟩⟩ := made_ite e; have := lt g
      refine ⟨by simp [kits], .inl rfl, by omega, by rw [dep]; omega, reads_quad this.2.2 fun v hv => ?_⟩
      rcases v with b | g'
      · exact line_wire (early_source ok (ρ := .bit) (x := .coinIn i b) (if_pos hi) (.inl rfl) nofun (by show 1 < _; omega))
      · exact line_wire (early_gate ok (ρ := .bit) (x := .tossGate i g') (if_pos hi) (.inl rfl) (Nat.add_lt_add_right hv 1))
    case bit.cell i b =>
      obtain ⟨hi, ⟨⟩⟩ := made_ite e
      exact ⟨by simp [kits], .inl rfl, by rw [liftRound_eq (s := F.kits n) (ρ := .long) (l := .o i _) (if_pos hi)]; nofun⟩
    case bit.cellGate i g =>
      obtain ⟨hi, ⟨⟩⟩ := made_ite e; have := lc g
      refine ⟨by simp [kits], .inl rfl, by omega, by rw [dep]; omega, reads_quad this.2.2 fun v hv => cell_line ok hi (by omega) v ?_⟩
      rintro g' rfl; have : F.kit.cells.layer g' < F.kit.cells.layer g := hv; omega
    case bit.verdict a j =>
      obtain ⟨ha, ⟨⟩⟩ := made_ite e
      refine ⟨by simp [kits], by omega, le_rfl, fun b l hl => ?_⟩
      obtain ⟨rfl, rfl⟩ := once_eq hl
      refine ⟨fun t ht => ?_, .inl ⟨.inr rfl, rfl⟩⟩
      obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
      exact reads_quad (quad_all _) (fun v _ => cell_line ok (has_spot ha) (by omega) v fun g _ => by have := lc g; omega) t' ht'
    case long.rho.refl k =>
      refine ⟨by simp [kits], by omega, by rw [dep]; omega, fun b l hl => ?_⟩
      obtain ⟨a, ha, rfl, rfl⟩ := named_eq hl
      refine ⟨fun t ht => ?_, .inr ⟨rfl, rfl⟩⟩
      have hi := has_spot ha.1
      obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
      simp only [List.mem_append, List.mem_map] at ht'
      rcases ht' with (⟨b, -, rfl⟩ | ⟨b, -, rfl⟩) | ⟨b, -, rfl⟩
      · exact reads_lifted (if_pos hi) nofun (by show 2 < _; omega) (by
          show _ ^ (F.downL.n - (64 - b.val)) ∣ _; rw [dL, show 64 - (64 - b.val) = b.val by omega])
      · exact reads_lifted (if_pos hi) nofun (by show 2 < _; omega) (by
          show _ ^ (F.downL.n - (42 - b.val)) ∣ _; rw [dL, show 64 - (42 - b.val) = 22 + b.val by omega]; exact (dvd_neg).2 dvd_rfl)
      · exact reads_lifted (if_pos hi) nofun (by show _ + 2 < _; omega) (by
          show _ ^ (F.downL.n - (22 - b.val)) ∣ _; rw [dL, show 64 - (22 - b.val) = 42 + b.val by omega]; exact (dvd_neg).2 dvd_rfl)
  · cases ρ <;> (try exact l.elim) <;> cases l <;> (try cases e) <;> obtain ⟨hi, ⟨⟩⟩ := made_ite e <;>
      refine ⟨by simp [kits], by simp [kits], ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (rintro φ ⟨⟩; done)
      | (rintro φ ⟨⟩; exact reads_quad (quad_all _) fun v _ => toss_line ok hi (by show _ < _ + 2; omega) v)
      | (show _ ≤ F.downL.n; rw [dL]; dsimp only; omega)
      | (show _ ≤ _ + _ + 3; dsimp only; omega)
      | (dsimp only; omega)

end LargeTables.Run.Rules
