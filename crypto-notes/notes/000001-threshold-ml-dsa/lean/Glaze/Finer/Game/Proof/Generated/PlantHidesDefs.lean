import Glaze.Finer.Game.Proof.Generated.PlantHidesTools
-- A copy of `Glaze.Game.Proof.Generated.PlantHidesDefs` for cells of 11 bits and more signers.
/-! # Hidden seeds and keys: how the states of the levels 2 and 3 are tied -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Hiding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {ρ : Row} {Γ : Setting} {R : ℕ} {σ α β : Type}

/-! ## Secrets and the points that name them -/
/-- The seed of a piece, or the noise key of a group. -/
abbrev Slot (ρ : Row) := PieceSet ρ ⊕ Finset (Party ρ)
/-- The secrets of level 2, on each view. -/
abbrev Names (ρ : Row) := Entries ρ × Slot ρ → B32
abbrev Seeds (ρ : Row) := Entries ρ × PieceSet ρ → B32
def front (ω : Names ρ) : Seeds ρ := fun c => ω (c.1, .inl c.2)
section Core
variable (C : Finset (Party ρ)) (R₀ : ℕ)
/-- A piece that `C` lacks and that all parties of `G` hold. -/
def pick (G : Finset (Party ρ)) : Option (PieceSet ρ) := anyOf fun U => C ⊆ U.1 ∧ Disjoint U.1 G
/-- The secret that a point asks about. -/
def key : Ora₅ ρ → Option (Slot ρ × B32)
  | .digest _ U s | .piece s _ U => if C ⊆ U.1 then some (.inl U, s) else none
  | .noiseKey G s => (pick C G).bind fun U => (s U).map (.inl U, ·)
  | .pairKey a b s _ => (pick C {a, b}).bind fun U => (s U).map (.inl U, ·)
  | .noise x _ G => if Disjoint C G then some (.inr G, x) else none
  | _ => none
/-- Groups with a noise and pairs that hold no party of `C` share a piece that `C` lacks. -/
structure Fit : Prop where
  noise : Seeding.Lacks C
  pair : ∀ a ∉ C, ∀ b ∉ C, ∃ U : PieceSet ρ, C ⊆ U.1 ∧ Disjoint U.1 {a, b}
/-- The seeds of level 2. -/
def reseed (s₀ : Seeds ρ) (v : Entries ρ) (s : SeedList ρ) : SeedList ρ := fun U => (s U).map fun x => if C ⊆ U.1 then s₀ (v, U) else x
/-- The parts of a state in which the levels differ. -/
structure Side (ρ : Row) where
  table : Tab (Ora₅.Ans (ρ := ρ))
  mail : Entries ρ × PieceSet ρ × Party ρ → Option B32
  got : Entries ρ × Party ρ → Option (SeedList ρ)
  opened : Entries ρ → Party ρ → Option (B32 × SeedList ρ)
  seeds : Party ρ × ℕ → SeedList ρ
/-- The parts of a state of level 3 that the proof reads. -/
structure Core (ρ : Row) extends Side ρ where
  hidden : Entries ρ × PieceSet ρ → Option Dig
  pieces : Entries ρ × PieceSet ρ → Option Pair
  noises : Entries ρ × Finset (Party ρ) → Option Pair
  pairs : Entries ρ × Party ρ × Party ρ → Option B32
  owner : Entries ρ × Party ρ → Option ℕ
  coins : Entries ρ → Party ρ → B32
  numbered : Entries ρ → Prop
  tosses : Party ρ → ℕ
  sent : Party ρ × ℕ → Option Dig
/-- The secrets that were drawn. -/
def act (c : Core ρ) : Set (Entries ρ × Slot ρ) := {x | match x.2 with
  | .inl U => C ⊆ U.1 ∧ ∃ d, Deals d U ∧ c.owner (x.1, d) ≠ none
  | .inr G => c.noises (x.1, G) ≠ none}
/-- The strings that the public table asked about. -/
def asked (c : Core ρ) : Set (Slot ρ × B32) := {k | ∃ z, c.table z ≠ none ∧ key C z = some k}
def Named (ω : Names ρ) (A : Set (Entries ρ × Slot ρ)) (v : Entries ρ) (z : Ora₅ ρ) : Prop := ∃ s, (v, s) ∈ A ∧ key C z = some (s, ω (v, s))
def Salted (c : Core ρ) (v : Entries ρ) (salt : Dig) : Prop := ∃ rho, c.table (.salt v (c.coins v)) = some (salt, rho)
/-- The cell of level 3 that stands for the point on the view `v` holds nothing. -/
def Blank (c : Core ρ) (v : Entries ρ) : Ora₅ ρ → Prop
  | .digest v' U _ => v' = v ∧ c.hidden (v, U) = none
  | .piece _ _ U => c.pieces (v, U) = none
  | .noiseKey G _ | .noise _ _ G => c.noises (v, G) = none
  | .pairKey a b _ _ => c.pairs (v, a, b) = none
  | _ => False
/-- The values that the table of level 2 holds for the cells of level 3. -/
def Owes (ω : Names ρ) (c : Core ρ) : (z : Ora₅ ρ) → z.Ans → Prop
  | .digest v U s, a => c.hidden (v, U) = some a ∧ s = ω (v, .inl U)
  | .piece s salt U, a => ∃ v, c.pieces (v, U) = some a ∧ s = ω (v, .inl U) ∧ Salted c v salt
  | .noiseKey G s, a => ∃ v, c.noises (v, G) ≠ none ∧ a = ω (v, .inr G) ∧
      ∃ i ∈ G, ∃ s', c.got (v, i) = some s' ∧ s = among (reseed C (front ω) v s') G
  | .noise x salt G, a => ∃ v, c.noises (v, G) = some a ∧ x = ω (v, .inr G) ∧ Salted c v salt
  | .pairKey a b s salt, k => ∃ v, c.pairs (v, a, b) = some k ∧ Salted c v salt ∧
      ∃ i ∈ ({a, b} : Finset (Party ρ)), ∃ s', c.got (v, i) = some s' ∧ s = among (reseed C (front ω) v s') {a, b}
  | _, _ => False
/-- The table `T` of level 2, beside the state `c` of level 3. -/
structure Tabs (ω : Names ρ) (A : Set (Entries ρ × Slot ρ)) (c : Core ρ) (T : Tab (Ora₅.Ans (ρ := ρ))) : Prop where
  pub : ∀ z, (∀ v, ¬ Named C ω A v z) → T z = c.table z
  inj : ∀ v v' s, (v, s) ∈ A → (v', s) ∈ A → ω (v, s) = ω (v', s) → v = v'
  blank : ∀ v z, Named C ω A v z → Blank c v z → T z = none
  full : ∀ z a, Owes C ω c z a → T z = some a
/-- The seeds in the state of level 2. -/
structure Holds (s₀ : Seeds ρ) (c : Core ρ) (p : Side ρ) : Prop where
  mail : ∀ v U l, p.mail (v, U, l) = (c.mail (v, U, l)).map fun x => if C ⊆ U.1 then s₀ (v, U) else x
  got : ∀ v i, p.got (v, i) = (c.got (v, i)).map (reseed C s₀ v)
  opened : ∀ v i, (p.opened v i).map Prod.fst = (c.opened v i).map Prod.fst
  seeds : ∀ v i run s, c.owner (v, i) = some run → c.got (v, i) = some s → p.seeds (i, run) = reseed C s₀ v s
/-- Party `i` has read its seeds, and the other honest parties have read the same. -/
def Agreed (c : Core ρ) (v : Entries ρ) (i : Party ρ) : Prop :=
  ∃ s, c.got (v, i) = some s ∧ ∀ l ∉ C, ∀ U : PieceSet ρ, i ∉ U.1 → l ∉ U.1 → (c.got (v, l)).map (· U) = some (s U)
def Ripe (c : Core ρ) (v : Entries ρ) : Prop := c.numbered v ∧ ∃ salt, Salted c v salt
structure Good (c : Core ρ) : Prop where
  tosses : ∀ i, c.tosses i ≤ R₀ ∧ {run | c.sent (i, run) ≠ none}.encard ≤ c.tosses i
  owner : ∀ v i run, c.owner (v, i) = some run → c.sent (i, run) ≠ none ∧ ∀ v', c.owner (v', i) = some run → v' = v
  got : ∀ v i s, c.got (v, i) = some s → (∀ run, c.owner (v, i) = some run → c.seeds (i, run) = s) ∧ (∀ U, s U = none ↔ i ∈ U.1) ∧
    (∀ l ∉ C, c.owner (v, l) ≠ none) ∧ ∀ U, C ⊆ U.1 → i ∉ U.1 → s U = c.mail (v, U, i)
  mail : ∀ v U l x, C ⊆ U.1 → c.mail (v, U, l) = some x →
    l ∉ U.1 ∧ (v, .inl U) ∈ act C c ∧ ∀ l' x', c.mail (v, U, l') = some x' → x' = x
  opened : ∀ v i, c.opened v i ≠ none → Agreed C c v i
  numbered : ∀ v, c.numbered v → ∀ i ∉ C, c.opened v i ≠ none
  hidden : ∀ v U, c.hidden (v, U) ≠ none → (v, .inl U) ∈ act C c
  pieces : ∀ v U, c.pieces (v, U) ≠ none → Ripe c v ∧ (v, .inl U) ∈ act C c
  noises : ∀ v G, c.noises (v, G) ≠ none → Ripe c v ∧ Disjoint C G ∧ G ≠ ∅
  pairs : ∀ v a b, c.pairs (v, a, b) ≠ none → Ripe c v
/-- All that ties the levels, with the secrets `A` that were drawn and a bound `K` on the strings that were asked. -/
structure Tie (ω : Names ρ) (A : Set (Entries ρ × Slot ρ)) (K : Set (Slot ρ × B32)) (c : Core ρ) (p : Side ρ) : Prop where
  tabs : Tabs C ω A c p.table
  holds : Holds C (front ω) c p
  good : Good C R₀ c
  act : act C c = A
  asked : asked C c ⊆ K
end Core

/-! ## States of the machine -/
def core (m : Mach Γ R) : Core Γ.ρ :=
  ⟨⟨m.table, m.board.mail, m.got, m.opened, fun x => (m.secrets x).seeds⟩, m.hidden, m.pieces, m.noises, m.pairs, m.owner, m.coins,
    (m.number · ≠ none), m.tosses, m.sent⟩
/-- The state of level 2 that agrees with `u` short of the parts in `p`. -/
def lower (u : Mach Γ R) (p : Side Γ.ρ) : Mach Γ R :=
  { u with
    table := p.table, board := { u.board with mail := p.mail }, got := p.got, opened := p.opened
    secrets := fun x => { u.secrets x with seeds := p.seeds x }
    hidden := fun _ => none, pieces := fun _ => none, noises := fun _ => none, pairs := fun _ => none }
variable (test : Pair → Prop) (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr R₀ : ℕ)
/-- The state `m` of level 2 with the secrets `ω` stands beside the state `u` of level 3. -/
def Near (ω : Names Γ.ρ) (m u : Mach Γ R) : Prop :=
  ∃ p, m = lower u p ∧ Tabs C ω (act C (core u)) (core u) p.table ∧ Holds C (front ω) (core u) p
def Close (ω : Names Γ.ρ) (A : Set (Entries Γ.ρ × Slot Γ.ρ)) (K : Set (Slot Γ.ρ × B32)) (m u : Mach Γ R) : Prop :=
  ∃ p, m = lower u p ∧ Tie C R₀ ω A K (core u) p
/-- The largest value at level 2. -/
def best (ω : Names Γ.ρ) (u : Mach Γ R) (f : Mach Γ R → ℝ≥0∞) : ℝ≥0∞ := ⨆ m, ⨆ _ : Near C ω m u, f m
/-- What the calls to come and the secrets to come can cost. -/
def left (q : ℕ) (u : Mach Γ R) : ℝ≥0∞ := pot R₀ q (act C (core u)) (asked C (core u))
/-- The values of the rest of a run at the levels 2 and 3. The code at level 2 may hold the seeds. -/
structure Ahead (J : β → Core Γ.ρ → Prop) (q : ℕ) (F : Seeds Γ.ρ → (β × Mach Γ R) × σ → ℝ≥0∞) (F' : (β × Mach Γ R) × σ → ℝ≥0∞) : Prop where
  one : ∀ s r, F s r ≤ 1
  le : ∀ a u h ν, J a (core u) → Good C R₀ (core u) → Flat ν (act C (core u)) →
    mean ν (fun ω => best C ω u fun m => F (front ω) ((a, m), h)) ≤ F' ((a, u), h) + left C R₀ q u
/-- A call that comes in order. -/
def go (k : ℕ) (X : Fin R → Full Γ) (y : Inner Γ) (m : Mach Γ R) : OnHash Γ (y.Ans × Mach Γ R) :=
  (fun r => (r.1, r.2.after y r.1)) <$> answer test C k X y (m.before C y)
def Step (y : Inner Γ) : Prop := ∀ (R : ℕ) (σ : Type) (H : Writing.Host Γ σ) (X : Fin R → Full Γ) q F F',
  Ahead C R₀ (fun _ _ => True) q (fun _ => F) F' → (∀ r, r.1.2.stop → F r = 0) → ∀ u h ν, u.Allows C n Qr R₀ y → Good C R₀ (core u) →
  Flat ν (act C (core u)) → mean ν (fun ω => best C ω u fun m => mean (lawWith H (go test C 2 X y m) h) F) ≤
    mean (lawWith H (go test C 3 X y u) h) F' + left C R₀ (q + cost y) u
/-- A call that draws no secret and asks about none. -/
def Follows (y : Inner Γ) : Prop := ∀ (R : ℕ) (X : Fin R → Full Γ) ω A K m u, u.Allows C n Qr R₀ y → Close C R₀ ω A K m u →
  Tracks (Both (Close C R₀ ω A K)) (go test C 2 X y m) (go test C 3 X y u)

variable {test C n Qr R₀}
theorem Near.close {ω} {m u : Mach Γ R} (h : Near C ω m u) (g : Good C R₀ (core u)) {K} (k : asked C (core u) ⊆ K) :
    Close C R₀ ω (act C (core u)) K m u := let ⟨p, e, a, b⟩ := h; ⟨p, e, a, b, g, rfl, k⟩
theorem le_best {ω} {m u : Mach Γ R} (h : Near C ω m u) (f) : f m ≤ best C ω u f := le_iSup₂_of_le m h le_rfl
theorem best_le {ω} {u : Mach Γ R} {f e} (h : ∀ m, Near C ω m u → f m ≤ e) : best C ω u f ≤ e := iSup₂_le h
/-- One step. Level 2 draws `x`, which gives the new secrets. Short of the event `Bad`, it then follows level 3. -/
theorem step_le {X : Type} (ξ : PMF X) (new : Names Γ.ρ → X → Names Γ.ρ) (Bad : Names Γ.ρ → X → Prop) (A K) {J q F F'}
    (ahead : Ahead (β := β) (R := R) C R₀ J q F F') {H : Writing.Host Γ σ} {h : σ} {u : Mach Γ R} {ν e}
    {P : Seeds Γ.ρ → Mach Γ R → OnHash Γ (β × Mach Γ R)} {P'} (P₁ : Names Γ.ρ → X → Mach Γ R → OnHash Γ (β × Mach Γ R))
    (draw : ∀ ω m, Near C ω m u → mean (lawWith H (P (front ω) m) h) (F (front ω)) ≤
      mean ξ fun x => mean (lawWith H (P₁ ω x m) h) (F (front ω)))
    (same : ∀ ω x, F (front (new ω x)) = F (front ω))
    (track : ∀ ω m x, Near C ω m u → ¬ Bad ω x →
      Tracks (fun r r' => Both (Close C R₀ (new ω x) A K) r r' ∧ J r'.1 (core r'.2)) (P₁ ω x m) P')
    (flat : Flat (ν.bind fun ω => ξ.map (new ω)) A) (pay : mean ν (fun ω => mean ξ fun x => ind (Bad ω x)) + pot R₀ q A K ≤ e) :
    mean ν (fun ω => best C ω u fun m => mean (lawWith H (P (front ω) m) h) (F (front ω))) ≤ mean (lawWith H P' h) F' + e := by
  let G (ω : Names Γ.ρ) (r : (β × Mach Γ R) × σ) :=
    if J r.1.1 (core r.1.2) ∧ Good C R₀ (core r.1.2) ∧ act C (core r.1.2) = A ∧ asked C (core r.1.2) ⊆ K then
      best C ω r.1.2 fun m => F (front ω) ((r.1.1, m), r.2) else 0
  calc _ ≤ mean ν fun ω => mean ξ (fun x => mean (lawWith H P' h) (G (new ω x))) + mean ξ fun x => ind (Bad ω x) := by
        refine mean_mono _ fun ω _ => best_le fun m near => (draw ω m near).trans ?_
        refine mean_le_add_bad _ (fun _ => mean_le_one _ (ahead.one _)) fun x _ b => track ω m x near b σ H h _ _ ?_
        rintro ⟨a, m'⟩ ⟨a', u'⟩ s ⟨⟨rfl, p, e, c⟩, j⟩
        simp only [G, if_pos (⟨j, c.good, c.act, c.asked⟩ : _ ∧ _ ∧ _ ∧ _), same]
        exact le_best ⟨p, e, c.act ▸ c.tabs, c.holds⟩ fun m => F (front ω) ((a, m), s)
    _ ≤ mean (lawWith H P' h) F' + pot R₀ q A K + mean ν fun ω => mean ξ fun x => ind (Bad ω x) := by
        rw [mean_add]
        refine add_le_add_left ?_ _
        simp only [mean_comm ξ (lawWith H P' h), mean_comm ν (lawWith H P' h)]
        rw [← mean_add_const]
        refine mean_mono _ fun r _ => ?_
        simp only [G]; split
        · next c =>
          have := ahead.le r.1.1 r.1.2 r.2 _ c.1 c.2.1 (c.2.2.1 ▸ flat)
          simp only [mean_bind, mean_map] at this
          exact this.trans (add_le_add_right (c.2.2.1 ▸ pot_mono le_rfl c.2.2.2) _)
        · simp
    _ ≤ _ := by rw [add_assoc, add_comm (pot ..)]; exact add_le_add_right pay _
/-- A step that draws no secret. -/
theorem step_le' (Bad : Names Γ.ρ → Prop) (K) {J q F F'} (ahead : Ahead (β := β) (R := R) C R₀ J q F F') {H : Writing.Host Γ σ} {h : σ}
    {u : Mach Γ R} {ν e} {P : Seeds Γ.ρ → Mach Γ R → OnHash Γ (β × Mach Γ R)} {P'} (track : ∀ ω m, Near C ω m u → ¬ Bad ω →
      Tracks (fun r r' => Both (Close C R₀ ω (act C (core u)) K) r r' ∧ J r'.1 (core r'.2)) (P (front ω) m) P')
    (flat : Flat ν (act C (core u))) (pay : mean ν (fun ω => ind (Bad ω)) + pot R₀ q (act C (core u)) K ≤ e) :
    mean ν (fun ω => best C ω u fun m => mean (lawWith H (P (front ω) m) h) (F (front ω))) ≤ mean (lawWith H P' h) F' + e :=
  step_le (PMF.pure ()) (fun ω _ => ω) (fun ω _ => Bad ω) _ K ahead (fun ω _ => P (front ω)) (fun _ _ _ => (Eq.ge (mean_pure ..)))
    (fun _ _ => rfl) (fun ω m _ => track ω m) (by simpa [PMF.pure_map] using flat) (by simpa using pay)
theorem Follows.step {y} (h : Follows test C n Qr R₀ y) : Step test C n Qr R₀ y := fun R _ _ X _ _ _ ahead _ u _ _ al good flat =>
  step_le' (fun _ => False) _ ahead (P := fun _ => go test C 2 X y)
    (fun ω m near _ => (h R X ω _ _ m u al (near.close good le_rfl)).mono fun _ _ e => ⟨e, trivial⟩) flat
    (by simpa [left] using pot_mono (Nat.le_add_right ..) le_rfl)

end Glaze.Game.Generated.Plant.Hiding
