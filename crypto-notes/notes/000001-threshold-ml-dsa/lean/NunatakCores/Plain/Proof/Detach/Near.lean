import NunatakCores.Plain.Proof.Detach.Record
import NunatakCores.Proof.Detach.Near
/-! # On `E_k` nothing reads the masks of attempt `k` -/
noncomputable section
namespace NunatakCores.Plain
open Classical Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {ω : Widths} {Q k : ℕ} {s : Seen p} {x : Ask p} {V V' : Vault p}

/-- An entry that draws the difference first, and then the rest from `L`. -/
def lawEntry (copies : Bool) (L : Start p → Vec 6 Fq → PMF (Draw p)) : Entry p := fun σ a π V =>
  (unif (Vec 6 Fq)).bind fun o => (L σ o).map fun x => (o, V.put copies a π x)
/-- Two draws agree up to their masks. -/
def Alike (x x' : Draw p) : Prop := x.items = x'.items ∧ x.dither = x'.dither
/-- The two vaults agree up to the masks of attempt `k`. -/
def Near (k : ℕ) (s : Seen p) (V V' : Vault p) : Prop :=
  V' = { V with masks := V'.masks } ∧ ∀ a, (s.tries a).number ≠ some k → V.masks a = V'.masks a
theorem Near.note (r : x.Shows) (hx : ∀ a π, x ≠ .enter a π) (n : Near k s V V') : Near k (s.note x r) V V' :=
  ⟨n.1, fun a ha => n.2 a (by rwa [← (Seen.note_static r (hx a)).1])⟩
theorem Near.enter {a π} (o : Vec 6 Fq) (n : Near k s V V') {U U' : Vault p} {m m' : Pair} (e : U' = { U with masks := U'.masks })
    (h : U.masks = update V.masks a m) (h' : U'.masks = update V'.masks a m') (hm : s.count ≠ k → m = m') :
    Near k (s.note (.enter a π) o) U U' := by
  refine ⟨e, fun a' ha => ?_⟩
  rw [h, h']
  by_cases f : a' = a
  · subst f; rw [update_self, update_self]; exact hm fun e => ha (by simp [Seen.note, e])
  · rw [update_of_ne f, update_of_ne f]
    exact n.2 a' (by rwa [← (Seen.note_static (s := s) (x := .enter a π) o (a := a') fun _ e' => f (by cases e'; rfl)).1])

/-- **Entries whose draws are alike give one chance on `E_k`.** -/
theorem value_near (g : Bytes → Out) (key : Key) (copies : Bool) {L L' : Start p → Vec 6 Fq → PMF (Draw p)}
    (hL : ∀ σ o, Coupled Alike 1 0 (L σ o) (L' σ o)) {α : Type} (D : Asker p α) {F : α × Seen p → ℝ≥0∞} (one : ∀ r, F r ≤ 1) :
    value ω Q (answer ω g key (mix ω key.1.2 k (lawEntry copies L))) {} D (onLost k F) ≤
      value ω Q (answer ω g key (mix ω key.1.2 k (lawEntry copies L'))) {} D (onLost k F) := by
  refine value_le (Rel := Near k) (Doom := Seen.Whole k) (fun x s r _ h d => d.note h r) ?_ ⟨rfl, fun _ _ => rfl⟩ D
    (fun r => mul_le_one' (one r) (ind_le_one _)) fun a s w d => by rw [onLost, ind_neg (d.not_lost w), mul_zero]
  intro x s V V' w h n d
  obtain ⟨M, rfl⟩ : ∃ M, V' = { V with masks := M } := ⟨_, n.1⟩
  have still {x : Ask p} (hx : ∀ a π, x ≠ .enter a π) (r : x.Shows) {U : Vault p} (e : U.masks = V.masks := by rfl) :
      (s.note x r).Whole k ∨ r = r ∧ Near k (s.note x r) U { U with masks := M } :=
    .inr ⟨rfl, rfl, fun a ha => e ▸ (n.note r hx).2 a ha⟩
  have draw {a : Name} (e : (s.tries a).number ≠ some k) : s.draw { V with masks := M } a = s.draw V a := by
    simp only [Seen.draw, n.2 a e]; rfl
  cases x with
  | nonce m v v' U => exact .map ((Coupled.refl _).mono (by rintro y _ rfl; exact still (by nofun) _) le_rfl le_rfl)
  | early m v => exact .map ((Coupled.refl _).mono (by rintro y _ rfl; exact still (by nofun) _) le_rfl le_rfl)
  | block b v => exact .map ((Coupled.refl _).mono (by rintro y _ rfl; exact still (by nofun) _) le_rfl le_rfl)
  | arc m v U =>
    rw [direct_arc, direct_arc]
    split_ifs
    · exact .pure (still (by nofun) _)
    · exact .map ((Coupled.refl _).mono (by rintro y _ rfl; exact still (by nofun) _) le_rfl le_rfl)
  | enter a π =>
    rw [direct_enter, direct_enter]
    simp only [mix]
    split_ifs with h1 h2
    · exact .map ((Coupled.refl _).mono (by rintro y _ rfl; exact .inr ⟨rfl, n.enter _ rfl rfl rfl fun _ => rfl⟩) le_rfl le_rfl)
    · have := (Coupled.refl (unif (Vec 6 Fq))).bind (k₂ := 1) (ε₂ := 0)
        (f := fun o => (L (s.start π) o).map fun x => (o, V.put copies a π x))
        (f' := fun o => (L' (s.start π) o).map fun x => (o, Vault.put copies { V with masks := M } a π x))
        (Rel₂ := fun r r' => (s.note (.enter a π) r.1).Whole k ∨ r.1 = r'.1 ∧ Near k (s.note (.enter a π) r.1) r.2 r'.2) ?_
      · rw [one_mul, add_zero] at this; exact this
      rintro o _ rfl
      refine .map ((hL _ o).mono ?_ le_rfl le_rfl)
      rintro ⟨X, m, u⟩ ⟨_, m', _⟩ ⟨rfl, rfl⟩
      cases copies <;> exact .inr ⟨rfl, n.enter _ rfl rfl rfl fun e => absurd h2 e⟩
    · exact .map ((Coupled.refl _).mono (by rintro y _ rfl; exact .inr ⟨rfl, n.enter _ rfl rfl rfl fun _ => rfl⟩) le_rfl le_rfl)
  | showNonce m => exact .pure (still (by nofun) _)
  | showBlock b => exact .pure (still (by nofun) _)
  | spoil a =>
    by_cases e : (s.tries a).number = some k
    · exact .pure (.inl ⟨a, e, .inr fun y hy => if_pos hy⟩)
    · rw [direct_spoil, direct_spoil, draw e]; exact .pure (still (by nofun) _)
  | settle a msg ρ => exact .pure (still (by nofun) _)
  | low a b c => exact .map ((Coupled.refl _).mono (by rintro y _ rfl; exact still (by nofun) _) le_rfl le_rfl)
  | resp a c => exact .map ((Coupled.refl _).mono (by rintro y _ rfl; exact still (by nofun) _) le_rfl le_rfl)
  | release a =>
    obtain ⟨c, hc, all⟩ := id h
    rw [direct_release, direct_release, draw fun e => d ⟨a, e, .inl ⟨c, hc, all⟩⟩]
    exact .pure (still (by nofun) _)
end NunatakCores.Plain
