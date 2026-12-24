import Model.PB.Supp
namespace E2E.PB
open Skel Skel.Dist Skel.Prog Classical MM
attribute [local irreducible] unifT unifNat draws wideL keyLaw

theorem unifNat_mass {n : Nat} (h : 0 < n) : (unifNat n).mass = 1 := by
  unfold unifNat; exact mass_unif (List.ne_nil_of_length_pos (by rw [List.length_range]; exact h))
theorem draws_mass {γ : Type} {d : Dist γ} (h : d.mass = 1) (a : γ) (n : Nat) : (draws d a n).mass = 1 := by
  unfold draws; exact prodF_mass _ (fun _ => h) _
theorem map_mass {γ δ : Type} (d : Dist γ) (f : γ → δ) : (d.map f).mass = d.mass := by simp [mass]
theorem unifY_mass : (unifT Y).mass = 1 := by unfold unifT; exact mass_unif univY_ne
theorem E_one {γ : Type} {d : Dist γ} (h : d.mass = 1) (c : Rat) : d.E (fun _ => c) = c := by rw [E_const, h]; grind
theorem keyLaw_mass : keyLaw.mass = 1 := by unfold keyLaw; exact draws_mass (by rw [map_mass]; exact unifNat_mass (by decide)) _ _
theorem fkey_mass : fkey.mass = 1 := by
  unfold mass fkey
  simp only [E_bind, E_map]
  rw [E_one (draws_mass (unifNat_mass (by decide)) _ _), E_one keyLaw_mass]

theorem lawK_mean (w0 : Nat → Int) (a : Sec) (G : New → Rat) :
    fkey.E (fun k => (lawK k w0 a).E G) = (keyDraw.map fun d => (newK a w0 d, leadK a w0 d, fun _ => 0)).E G := by
  unfold fkey keyDraw lawK
  simp only [E_bind, E_map]

theorem keep_nk (s : SSt) (n i R ω y) : (keep s n i R ω y).2.nk = s.nk := by
  unfold keep; split <;> rfl

theorem act1_cases (j : Nat) (s : SSt) (n : Nat) (x : RunIn) : (∀ k, act1 (some k) j s n x = act1 none j s n x) ∨
    (s.nk = j ∧ ∀ G : VA × SSt → Rat, fkey.E (fun k => (act1 (some k) j s n x).E G) = (act1 none j s n x).E G ∧
      ∀ k r, (act1 k j s n x).Supp r → r.2.nk = j + 1) := by
  unfold act1
  split
  · exact Or.inl fun _ => rfl
  · rename_i R ω t fx _
    by_cases h1 : R.kind = .reshare
    · exact Or.inl fun _ => by simp only [h1, if_true]
    · simp only [h1, if_false]
      split
      · rename_i o cs first hr _
        by_cases h2 : R.kind = .keygen
        · simp only [h2, if_true]
          by_cases h3 : s.nk = j
          · refine Or.inr ⟨h3, fun G => ⟨?_, fun k r hs => ?_⟩⟩
            · simp only [h3, if_true, E_map]
              unfold Par.stepKB
              simp only [hr]
              split
              · simp only [E_map]; rw [lawK_mean]; unfold Par.fresh; rw [if_pos h2]
              · simp only [E_zero_dist, E_zero]
            · cases k with
              | none => obtain ⟨y, _, rfl⟩ := supp_map hs; rw [keep_nk, h3]
              | some k => simp only [h3, if_true] at hs; obtain ⟨y, _, rfl⟩ := supp_map hs; rw [keep_nk]
          · exact Or.inl fun _ => by simp only [h3, if_false]
        · exact Or.inl fun _ => by simp only [h2, if_false]
      · exact Or.inl fun _ => rfl

theorem act1_nk (k : Option FKey) (j : Nat) (s : SSt) (n : Nat) (x : RunIn) {r} (h : (act1 k j s n x).Supp r) :
    s.nk ≤ r.2.nk := by
  unfold act1 at h
  split at h
  · exact (supp_zero h).elim
  · dsimp only at h
    repeat' split at h
    all_goals (obtain ⟨y, _, rfl⟩ := supp_map h; rw [keep_nk]; try exact Nat.le_succ _)
    all_goals exact Nat.le_refl _

theorem core1_cases (E : Env) (j : Nat) (s : SSt) (q : VQ) :
    (∃ s' n x, s'.nk = s.nk ∧ ∀ k, core1 E k j s q = ofD (act1 k j s' n x)) ∨
    ((∀ k, core1 E (some k) j s q = core1 E none j s q) ∧ ∀ τ r, ((core1 E none j s q).run lz τ).Supp r → r.1.2.nk = s.nk) := by
  cases q with
  | join n i l kn src =>
    exact Or.inl ⟨{ s with v := { s.v with key := upd2 s.v.key n i (loadKey s src) } }, _, _, rfl, fun _ => rfl⟩
  | reply n i x => exact Or.inl ⟨_, _, _, rfl, fun _ => rfl⟩
  | fin n i => exact Or.inl ⟨_, _, _, rfl, fun _ => rfl⟩
  | peek n i l kn => exact Or.inl ⟨_, _, _, rfl, fun _ => rfl⟩
  | hash x => exact Or.inr ⟨fun _ => rfl, fun τ r h => by obtain ⟨y, _, rfl⟩ := supp_pmap h; rfl⟩
  | new R => exact Or.inr ⟨fun _ => rfl, fun τ r h => by obtain ⟨y, _, e⟩ := supp_map (supp_ofD h).1; rw [e]⟩
  | form n i w => exact Or.inr ⟨fun _ => rfl, fun τ r h => by rw [supp_ret h]⟩
  | store n i p k d => exact Or.inr ⟨fun _ => rfl, fun τ r h => by rw [supp_ret h]⟩
  | encResp n i I l c => exact Or.inr ⟨fun _ => rfl, fun τ r h => by obtain ⟨y, _, rfl⟩ := supp_pmap h; rfl⟩
  | forge n k M σ => exact Or.inr ⟨fun _ => rfl, fun τ r h => by obtain ⟨y, _, rfl⟩ := supp_pmap h; rfl⟩
  | guess n p g => exact Or.inr ⟨fun _ => rfl, fun τ r h => by rw [supp_ret h]⟩

variable (E : Env) (cap : Caps) (j : Nat) {α : Type} (g : VH × SSt → Tb → Rat)

theorem val_late (k : FKey) (T : Prog VQ VA α) (s : VH × SSt) (τ : Tb) (h : j < s.2.nk) :
    val (guarded E cap (core1 E (some k) j)) g T s τ = val (guarded E cap (core1 E none j)) g T s τ := by
  induction T generalizing s τ with
  | ret x => rw [val_ret, val_ret]
  | coin d c ih => rw [val_coin, val_coin]; exact E_congr _ fun b => ih b s τ h
  | ask q c ih =>
    rw [val_ask, val_ask, ex_guarded, ex_guarded]
    split
    · rcases core1_cases E j s.2 q with ⟨s', n, x, e, hc⟩ | ⟨hc, hn⟩
      · rw [hc, hc, ex_ofD, ex_ofD]
        rcases act1_cases j s' n x with a | a
        · rw [a]; exact E_congr_supp fun r hr => ih _ _ _ (by have := act1_nk _ _ _ _ _ hr; show j < r.2.nk; omega)
        · omega
      · rw [hc]; exact E_congr_supp fun r hr => ih _ _ _ (by have := hn τ r hr; show j < r.1.2.nk; omega)
    · rfl

theorem val_early (T : Prog VQ VA α) (s : VH × SSt) (τ : Tb) :
    val (guarded E cap (core1 E none j)) g T s τ = fkey.E fun k => val (guarded E cap (core1 E (some k) j)) g T s τ := by
  induction T generalizing s τ with
  | ret x => simp only [val_ret]; rw [E_one fkey_mass]
  | coin d c ih => simp only [val_coin, ih]; exact E_comm _ _ _
  | ask q c ih =>
    simp only [val_ask, ex_guarded]
    split
    · rcases core1_cases E j s.2 q with ⟨s', n, x, e, hc⟩ | ⟨hc, hn⟩
      · simp only [hc, ex_ofD]
        rcases act1_cases j s' n x with a | a
        · simp only [a, ih]; exact E_comm _ _ _
        · rw [← (a.2 _).1]
          exact E_congr _ fun k => E_congr_supp fun r hr =>
            (val_late E cap j g k _ _ _ (by have := (a.2 fun _ => 0).2 _ r hr; show j < r.2.nk; omega)).symm
      · simp only [hc, ih]; exact E_comm _ _ _
    · rw [E_zero]

end E2E.PB
