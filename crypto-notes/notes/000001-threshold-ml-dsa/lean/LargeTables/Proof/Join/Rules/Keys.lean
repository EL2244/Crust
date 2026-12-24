import LargeTables.Proof.Join.Rules.Items

/-! # The programs of key generation meet the rules -/
noncomputable section
namespace LargeTables.Run.Rules
open Common Finset Function Classical SeedEngine LargeTables.Setting Frame
variable {p : Profile} {F : Frame p} {L : F.Layout} {r : ℕ}

theorem feed_within {ρ : Rg} {h} (z : F.Within ρ 0 h) (row) {g : F.setting.Priv →+ F.σ → (F.kind ρ).P} (hg : ∀ a, F.Within ρ (g a) h) (j a) :
    F.Within ρ (F.feed row g j a) h := by
  unfold feed; split_ifs
  exacts [hg a, z]
theorem key_line (ok : F.Ok) (t) (hr : 1 < r) (v) (hv : ∀ g, v = .inr g → F.key.gates.layer g + 1 < r) : LineOk (F.firstBatch.program L) r (F.keyWire t v) := by
  rcases v with b | g
  · exact line_wire (early_source ok (ρ := .bit) (x := .keyIn t b) rfl (.inl rfl) nofun hr)
  · exact line_wire (early_gate ok (ρ := .bit) (x := .keyGate t g) rfl (.inl rfl) (hv g rfl))

theorem sane_first (ok : F.Ok) (L : F.Layout) : (F.firstBatch.program L).Sane := by
  have lk := ok.circuits.2.2.2.1.1; have dL := down_long ok
  have dep : (F.firstBatch.program L).depth = F.key.gates.depth + 6 := rfl
  have eq (e) {r} (h : F.key.gates.depth + 4 < r) (c) : LineOk (ρ := .long) (F.firstBatch.program L) r (wire (.equal e) c) :=
    line_wire (early_sums ok (ρ := .long) (x := .equal e) rfl (.inr (.inl rfl)) h)
  have gr (k) {r} (h : F.key.gates.depth + 5 < r) : LineOk (ρ := .long) (F.firstBatch.program L) r (wire (.gramEq k)) :=
    line_wire (early_sums ok (ρ := .long) (x := .gramEq k) rfl (.inr (.inl rfl)) h)
  refine sane_of ok (by show 2 ≤ _ + 6; omega) (fun ρ x h m o e => ?_) fun ρ l u e => ?_
  · cases ρ <;> cases x <;> cases e <;> refine ⟨by simp [firstBatch], ?_⟩
    case bit.keyIn.refl | bit.seed.refl => trivial
    case bit.keyGate.refl t g =>
      have := lk g
      refine ⟨.inl rfl, by omega, by rw [dep]; omega, reads_quad this.2.2 fun v hv => key_line ok t (by omega) v ?_⟩
      rintro g' rfl; exact Nat.add_lt_add_right hv 1
    case bit.maskBit.refl b => exact ⟨.inl rfl, by rw [liftRound_eq (s := F.firstBatch) (ρ := .long) (l := .mask b) rfl]; nofun⟩
    case long.packed.refl t =>
      refine ⟨.inl rfl, by omega, by rw [dep]; omega, fun a ha => ?_⟩
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
      exact reads_lifted rfl nofun (by show _ + 2 < _; omega) (by
        show _ ^ (F.downL.n - (64 - b.val)) ∣ _; rw [dL, show 64 - (64 - b.val) = b.val by omega])
    case long.equal.refl e =>
      refine ⟨by omega, by rw [dep]; omega, fun a l hl => ?_⟩
      obtain ⟨rfl, rfl⟩ := once_eq hl
      refine ⟨fun t ht => ?_, .inl ⟨.inl rfl, rfl⟩⟩
      obtain rfl := List.mem_singleton.1 ht
      exact reads_prod (line_wire (early_gate ok (ρ := .long) (x := .packed _) rfl (.inl rfl) (by omega))) line_one _
    case long.gramEq.refl k =>
      refine ⟨by omega, by rw [dep]; omega, fun a l hl => ?_⟩
      obtain ⟨e1, e2⟩ := once_eq hl
      rw [e1, e2]
      exact ⟨reads_star (fun e => eq e (by omega) _) (fun e => eq e (by omega) _) _ _ _, .inl ⟨.inl rfl, rfl⟩⟩
    case long.gram.refl k =>
      refine ⟨by omega, le_rfl, fun a l hl => ?_⟩
      obtain ⟨rfl, rfl⟩ := once_eq hl
      refine ⟨fun t ht => ?_, .inl ⟨.inr rfl, rfl⟩⟩
      obtain rfl := List.mem_singleton.1 ht
      exact reads_prod (gr k (by omega)) line_one _
    case long.squares.refl =>
      refine ⟨by omega, le_rfl, fun a l hl => ?_⟩
      obtain ⟨rfl, rfl⟩ := once_eq hl
      refine ⟨fun t ht => ?_, .inl ⟨.inr rfl, rfl⟩⟩
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 ht
      exact reads_prod (gr k (by omega)) (gr k (by omega)) _
    case long.masks.refl =>
      refine ⟨by omega, by rw [dep]; omega, fun a l hl => ?_⟩
      obtain ⟨i, -, rfl, rfl⟩ := named_eq hl
      refine ⟨fun t ht => ?_, .inr ⟨rfl, rfl⟩⟩
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 ht
      exact reads_lifted rfl nofun (by show 2 < _; omega) (by
        show _ ^ (F.downL.n - (64 - b.val)) ∣ _; rw [dL, show 64 - (64 - b.val) = b.val by omega])
    case long.r.refl t => exact feed_within (ρ := .long) (fun _ => ⟨0, (map_zero _).symm⟩) _ fun a s => ⟨_, rfl⟩
    case long.m.refl k => exact feed_within (F := F) (ρ := .long) (h := .plain) ⟨0, fun _ => (map_zero _).symm⟩ _ fun a => ⟨_, fun _ => rfl⟩
    case res.r.refl t b =>
      exact feed_within (ρ := .res) (fun _ => ⟨0, (map_zero _).symm⟩) _ fun a s => (Over.inn_res ok _).imp fun _ e => e.symm
    case res.m.refl k => exact feed_within (F := F) (ρ := .res) (h := .plain) ⟨0, fun _ => (map_zero _).symm⟩ _ fun a => ⟨_, fun _ => rfl⟩
  · cases ρ <;> (try exact l.elim) <;> cases l <;> cases e <;> refine ⟨by simp [firstBatch], by simp [firstBatch], ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (rintro φ ⟨⟩; done)
      | (rintro φ ⟨⟩; exact reads_quad (quad_all _) fun v _ => key_line ok _ (by show 1 < _ + 2; omega) v fun g _ => by
          have := lk g; show _ < _ + 2; omega)
      | (show _ ≤ F.downL.n; rw [dL]; dsimp only; omega)
      | (show _ ≤ _ + 6; dsimp only; omega)
      | (dsimp only; omega)

theorem sane_second (ok : F.Ok) (g o) (L : F.Layout) : ((F.secondBatch g o).program L).Sane := by
  have lc := ok.circuits.2.2.2.2.1
  have dep : ((F.secondBatch g o).program L).depth = F.compare.gates.depth + 3 := rfl
  refine sane_of ok (by show 2 ≤ _ + 3; omega) (fun ρ x h m o e => ?_) fun ρ l u e => ?_
  · cases ρ <;> cases x <;> (try cases e)
    case bit.maskBit.refl | res.r.refl => exact ⟨by simp [secondBatch], rfl⟩
    case bit.bound.refl | res.opened.refl | res.select.refl => exact ⟨by simp [secondBatch], .inl rfl, rfl⟩
    case bit.compareGate.refl x =>
      have := lc x
      refine ⟨by simp [secondBatch], .inl rfl, by omega, by rw [dep]; omega, reads_quad this.2.2 fun v hv => ?_⟩
      rcases v with (b | y) | x'
      · exact line_wire (early_source ok (ρ := .bit) (x := .maskBit b) rfl (.inl rfl) nofun (by show 0 < _; omega))
      · exact line_wire (early_source ok (ρ := .bit) (x := .bound y) rfl (.inl rfl) nofun (by show 0 < _; omega))
      · exact line_wire (early_gate ok (ρ := .bit) (x := .compareGate x') rfl (.inl rfl) (Nat.add_lt_add_right hv 1))
    case res.copy.refl e =>
      refine ⟨by simp [secondBatch], le_rfl, by rw [dep]; omega, fun a l hl => ?_⟩
      obtain ⟨rfl, rfl⟩ := once_eq hl
      refine ⟨fun t ht => ?_, .inl ⟨.inl rfl, rfl⟩⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact reads_prod (line_wire (early_source ok (ρ := .res) (x := .opened _ _) (a := .known _) rfl (.inl rfl) nofun (by show 0 < 2; omega))) line_one _
      · exact reads_prod (line_wire (early_source ok (ρ := .res) (x := .r _ _) (a := .carried ..) rfl (.inl rfl) nofun (by show 0 < 2; omega))) line_one _
    case res.turn ς i =>
      obtain ⟨-, ⟨⟩⟩ := made_ite e
      refine ⟨by simp [secondBatch], .inr rfl, by omega, by rw [dep]; omega, fun t ht => ?_⟩
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 ht
      refine reads_prod (fun u hu => ?_) (line_wire (early_sums ok (ρ := .res) (x := .copy _) rfl (.inr (.inl rfl)) (by omega))) _
      obtain rfl := List.mem_singleton.1 hu
      exact early_source ok (ρ := .res) (x := .select s) (a := .known _) rfl (.inl rfl) nofun (by show 0 < 3; omega)
  · cases ρ <;> (try exact l.elim) <;> cases e

end LargeTables.Run.Rules
