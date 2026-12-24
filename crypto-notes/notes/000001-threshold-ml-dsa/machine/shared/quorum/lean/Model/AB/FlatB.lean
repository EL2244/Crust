import Model.AB.Gen
/-! The key of the target may be drawn first. -/
namespace E2E.AB.Fl
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E.AD E2E.AL
open E2E.PB (PH Tb lz ex ofD kept lawK ex_ofD ex_map E_one fkey_mass lawK_mean supp_pmap supp_ofD supp_ret)
attribute [local irreducible] unifT fkey lawK keyDraw FitS Par.step

noncomputable def lawOf (k : FKey) : LR → List Common → Dist New := fun b cs => lawK k b.w0 (b.a0 cs)
theorem pass_mean (s : VS) (kg : s.1.R.kind = .keygen) (i o cs f) (G : RunOut × VS → Rat) :
    fkey.E (fun k => (passV (lawOf k) s i o cs f).E G) = (passV lawV s i o cs f).E G := by
  unfold passV
  dsimp only
  split
  · exact E_one fkey_mass _
  simp only [if_neg (show ¬ s.1.R.kind = .reshare by rw [kg]; nofun), E_map]
  split
  · exact E_one fkey_mass _
  split
  · simp only [E_bind, lawOf, lawV]
    rw [lawK_mean]; unfold Par.fresh; rw [if_pos kg]; rfl
  · exact E_one fkey_mass _
theorem mode_R (s : VS) (x : RunIn) : (mode (load s x) x).1.R = s.1.R := by
  have a : (load s x).1 = s.1 := by unfold load; split; split; rfl; rfl; rfl
  rw [← a]; unfold mode; dsimp only
  split
  · rfl
  · split <;> rfl
theorem act_mean (s : VS) (kg : s.1.R.kind = .keygen) (x : RunIn) (G : RunOut × VS → Rat) :
    fkey.E (fun k => (actV (lawOf k) s x).E G) = (actV lawV s x).E G := by
  unfold actV
  split
  · exact E_one fkey_mass _
  dsimp only
  split
  · exact pass_mean (_, _) (by exact (congrArg Par.kind (mode_R s x)).trans kg) ..
  · exact E_one fkey_mass _
attribute [local irreducible] actV
theorem act1_cases (j : Nat) (s : S1) (n : Nat) (x : RunIn) : (∀ k, act1 (some k) j s n x = act1 none j s n x) ∨
    (s.nk = j ∧ (∀ G : VA × S1 → Rat, fkey.E (fun k => (act1 (some k) j s n x).E G) = (act1 none j s n x).E G) ∧
      ∀ k r, (act1 k j s n x).Supp r → r.2.nk = j + 1) := by
  unfold act1
  split
  · exact .inl fun _ => rfl
  rename_i r _
  by_cases c : First r.1 x ∧ s.nk = j
  · refine .inr ⟨c.2, fun G => ?_, fun k y hs => ?_⟩
    · simp only [if_pos c, E_map]; exact act_mean r c.1.1 x _
    · obtain ⟨y, _, rfl⟩ := supp_map hs
      show (if _ then _ else _) = _
      rw [if_pos c.1, c.2]
  · exact .inl fun _ => by simp only [if_neg c]
theorem act1_nk {k j} {s : S1} {n x r} (h : (act1 k j s n x).Supp r) : s.nk ≤ r.2.nk := by
  unfold act1 at h
  split at h
  · exact (PB.supp_zero h).elim
  · obtain ⟨y, _, rfl⟩ := supp_map h
    show _ ≤ (if _ then _ else _)
    split
    · exact Nat.le_succ _
    · exact Nat.le_refl _

variable (X : Explain) (G : End) (E : Env) (nC : Nat) (cap : Caps) (j : Nat) {α : Type} (g : VHA × S1 → Tb → Rat)
theorem core1_cases (s : S1) (q : VQA) :
    (∃ (s' : S1) (n : Nat) (x : RunIn), s'.nk = s.nk ∧ ∀ k, core1 X G E k j s q = (ofD (act1 k j s' n x)).map fun r => (.a r.1, r.2)) ∨
    ((∀ k, core1 X G E (some k) j s q = core1 X G E none j s q) ∧
      ∀ τ r, ((core1 X G E none j s q).run lz τ).Supp r → r.1.2.nk = s.nk) := by
  cases q with
  | corruption pl ps => exact .inr ⟨fun _ => rfl, fun τ r h => by rw [supp_ret h]⟩
  | q x N =>
    have two : ∀ {β : Type} {P : PH β} {φ : β → VA} {τ r}, (((P.map fun b => (φ b, s)).map fun r => (VAA.a r.1, r.2)).run lz τ).Supp r →
        r.1.2.nk = s.nk := fun h => by obtain ⟨y, h1, rfl⟩ := supp_pmap h; obtain ⟨y, _, rfl⟩ := supp_pmap h1; rfl
    cases x with
    | join n i l kn src => exact .inl ⟨s.join n i src, _, _, rfl, fun _ => rfl⟩
    | reply n i x => exact .inl ⟨_, _, _, rfl, fun _ => rfl⟩
    | fin n i => exact .inl ⟨_, _, _, rfl, fun _ => rfl⟩
    | peek n i l kn => exact .inl ⟨_, _, _, rfl, fun _ => rfl⟩
    | hash x => exact .inr ⟨fun _ => rfl, fun τ r h => two h⟩
    | encResp n i I c => exact .inr ⟨fun _ => rfl, fun τ r h => two h⟩
    | forge n k M σ => exact .inr ⟨fun _ => rfl, fun τ r h => two h⟩
    | new R => exact .inr ⟨fun _ => rfl, fun τ r h => by
        obtain ⟨y, h1, rfl⟩ := supp_pmap h
        obtain ⟨z, _, e⟩ := supp_map (supp_ofD h1).1
        show y.1.2.nk = _
        rw [e]⟩
    | form n i w => exact .inr ⟨fun _ => rfl, fun τ r h => by rw [supp_ret h]⟩
    | store n i p k d => exact .inr ⟨fun _ => rfl, fun τ r h => by rw [supp_ret h]; rfl⟩
    | guess n p g => exact .inr ⟨fun _ => rfl, fun τ r h => by rw [supp_ret h]⟩
theorem val_late (k : FKey) (T : Prog VQA VAA α) (s : VHA × S1) (τ : Tb) (h : j < s.2.nk) :
    val (guarded G E nC cap (core1 X G E (some k) j)) g T s τ = val (guarded G E nC cap (core1 X G E none j)) g T s τ := by
  induction T generalizing s τ with
  | ret x => rw [val_ret, val_ret]
  | coin d c ih => rw [val_coin, val_coin]; exact E_congr _ fun b => ih b s τ h
  | ask q c ih =>
    rw [val_ask, val_ask, ex_guarded, ex_guarded]
    split
    · rcases core1_cases X G E j s.2 q with ⟨s', n, x, e, hc⟩ | ⟨hc, hn⟩
      · rw [hc, hc, ex_map, ex_map, ex_ofD, ex_ofD]
        rcases act1_cases j s' n x with a | a
        · rw [a]; exact E_congr_supp fun r hr => ih _ _ _ (by have := act1_nk hr; show j < r.2.nk; omega)
        · omega
      · rw [hc]; exact E_congr_supp fun r hr => ih _ _ _ (by have := hn τ r hr; show j < r.1.2.nk; omega)
    · rfl
theorem early (T : Prog VQA VAA α) (s : VHA × S1) (τ : Tb) : val (guarded G E nC cap (core1 X G E none j)) g T s τ =
    fkey.E fun k => val (guarded G E nC cap (core1 X G E (some k) j)) g T s τ := by
  induction T generalizing s τ with
  | ret x => simp only [val_ret]; rw [E_one fkey_mass]
  | coin d c ih => simp only [val_coin, ih]; exact E_comm _ _ _
  | ask q c ih =>
    simp only [val_ask, ex_guarded]
    split
    · rcases core1_cases X G E j s.2 q with ⟨s', n, x, e, hc⟩ | ⟨hc, hn⟩
      · simp only [hc, ex_map, ex_ofD]
        rcases act1_cases j s' n x with a | a
        · simp only [a, ih]; exact E_comm _ _ _
        · rw [← a.2.1]
          exact E_congr _ fun k => E_congr_supp fun r hr =>
            (val_late X G E nC cap j g k _ _ _ (by have := a.2.2 _ r hr; show j < r.2.nk; omega)).symm
      · simp only [hc, ih]; exact E_comm _ _ _
    · rw [E_zero]

end E2E.AB.Fl
