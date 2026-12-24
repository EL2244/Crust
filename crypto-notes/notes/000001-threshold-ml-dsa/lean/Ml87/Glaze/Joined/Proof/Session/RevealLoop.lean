import Ml87.Glaze.Joined.Proof.Session.StepsOps
import Ml87.Glaze.Joined.Proof.Session.SaneReveal
-- A copy of `Glaze.Joined.Proof.Session.RevealLoop` at the constants of ML-DSA-87.
/-! # Sessions: the attempts of a block at Reveal -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ) (g : Bytes → Out) (N : Test.Counts) (d : Deal Γ.ρ) (a : Rho × Mat)
  (K K' : Party Γ.ρ → Party Γ.ρ → B32)

/-- The same pads are read from two tables that agree on the points of `Rd`. -/
theorem pads_read {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (Rd : Ora Γ → Prop) {id b n} (S : Finset (Party Γ.ρ))
    (seeds : Party Γ.ρ → B32) (hS : ∀ l ∈ S, Rd (.cellPad id l b (seeds l) n)) (T : Table Γ) (s : Sim Γ) (u : σ)
    (e : ∀ y, Rd y → s.table y = T y) :
    Coupled (fun r r' => ∃ tb, r'.1.2 = { s with table := tb } ∧ r'.2 = u ∧ (∀ y, Rd y → tb y = r.2 y) ∧
        (∀ y, ¬ Rd y → r.2 y = T y ∧ tb y = s.table y) ∧ ∀ y, T y ≠ none → r.2 y = T y) 1 0
      (lawWith (tabled g) (forMembers S 0 fun l => call (R := Hashes Γ) (.inr (.cellPad id l b (seeds l) n))) T)
      (lawWith h ((forMembers (M := Prog (Ora Γ) Ora.Ans) S 0 fun l => call (Ora.cellPad id l b (seeds l) n)).serve Sim.ora s) u) := by
  rw [lawWith_served]
  refine coupled_map_right (coupled_each _ _ (fun _ (T' : Table Γ) (v : Sim Γ × σ) => ∃ tb, v.1 = { s with table := tb } ∧ v.2 = u ∧ (∀ y, Rd y → tb y = T' y) ∧
    (∀ y, ¬ Rd y → T' y = T y ∧ tb y = s.table y) ∧ ∀ y, T y ≠ none → T' y = T y) ?_ ⟨_, rfl, rfl, e, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩)
  rintro l - T' ⟨_, _⟩ - ⟨tb, rfl, rfl, h1, h2, h3⟩
  split_ifs with c
  · rw [lawWith_call, lawWith_call, under, sim_ora g, PMF.map_comp]
    refine coupled_map_right ((tabled_same g (h1 _ (hS l c))).mono ?_ le_rfl le_rfl)
    rintro ⟨v, _⟩ ⟨_, _⟩ ⟨k0, k, k1, k2⟩
    dsimp only at k0 k k1 k2; subst k0 k1 k2
    refine ⟨_, rfl, rfl, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩ <;> dsimp only
    · by_cases e : y = .cellPad id l b (seeds l) n
      · subst e; rw [update_self, update_self]
      · rw [update_of_ne e, update_of_ne e]; exact h1 y hy
    · have e : y ≠ .cellPad id l b (seeds l) n := fun e => hy (e ▸ hS l c)
      rw [update_of_ne e, update_of_ne e]; exact h2 y hy
    · by_cases e : y = .cellPad id l b (seeds l) n
      · subst e; rw [update_self, ← h3 _ hy]; exact (k.resolve_left fun k => hy ((h3 _ hy).symm.trans k)).symm
      · rw [update_of_ne e]; exact h3 y hy
  · exact Coupled.pure ⟨tb, rfl, rfl, h1, h2, h3⟩
variable (i : Party Γ.ρ) (id : Sid) (b : ℕ) (q : Pool Γ) (ω : Party Γ.ρ → Spin Γ.R) (sd : B32) (padded : Block Γ (Pad 11)) (last : Option (Closing Γ))
/-- The early reads for one attempt. -/
def earlyAt (n : Fin q.order.K) : OnHashes Γ Unit := (steering last n).elim (pure ()) fun x =>
  (fun _ => ()) <$> forMembers (q.set.erase i) 0 fun l => call (R := Hashes Γ) (.inr (.cellPad id l b (x.2.2 l) n))
/-- The pads of the other members that a closing view reads. -/
def Read (y : Ora Γ) : Prop := ∃ x ∈ last, ∃ l ∈ q.set.erase i, ∃ n, y = .cellPad id l b (x.2.2 l) n
variable {U Z} (T₀ : Table Γ) (s₀ : Sim Γ) (c₀ : Core U Z) (y₀ : (Γ.test U Z).Head × (ℕ → (Γ.test U Z).Slot)) (t₀ : Track Γ) (st₀ : Stock Γ)
/-- The two states after the attempts of `D` are opened. -/
def Opened (D : Set (Fin q.order.K)) (T : Table Γ) (s : Sim Γ) (u : (Core U Z × Track Γ) × Stock Γ) : Prop :=
  ∃ tb z l, s = { s₀ with table := tb } ∧ u.2 = st₀ ∧ u.1.1 = (reslot c₀.1 (place id b) y₀.1 z, l) ∧ (∀ y, Read i id b q last y → tb y = T y) ∧
    (∀ y, ¬ Read i id b q last y → T y = T₀ y) ∧
    (∀ y, T₀ y ≠ none → T y = T₀ y) ∧ (∀ y, ¬ Read i id b q last y → (∀ n ∈ D, y ≠ .cellPad id i b sd n) → tb y = s₀.table y) ∧
    (∀ n ∈ D, tb (.cellPad id i b sd n) = T₀ (.cellPad id i b sd n)) ∧ (u.1.2.read = t₀.read ∧ u.1.2.dealt = t₀.dealt) ∧
    (∀ x, (∀ n ∈ D, x ≠ .draw id (q.order.number b n) i) → u.1.2.law x = t₀.law x) ∧ Grown c₀ u.1.1 ∧ (∀ n ∉ D, z n = y₀.2 n) ∧
    (∀ n ∈ D, ∀ y, st₀ (.draw id (q.order.number b n) i) = some (.drawn y) → (z n).drawn i = some ((ω i).at n, y)) ∧ Counted (reslot c₀.1 (place id b) y₀.1 z) l
variable {i id b q ω sd padded last T₀ s₀ c₀ y₀ t₀ st₀}
theorem opened_step (hi : i ∈ q.set \ U.1) (team : y₀.1.team.set = q.set ∧ y₀.1.team.order = q.order)
    (room : ∀ z l (n : Fin q.order.K), Counted (reslot c₀.1 (place id b) y₀.1 z) l → (z n).closed = none → l.length < N.a)
    (ready : ∀ n : Fin q.order.K, ∃ y, (y₀.2 n).images i = none ∧ (y₀.2 n).drawn i = none ∧ (last ≠ none → (y₀.2 n).closed = none) ∧
      st₀ (.draw id (q.order.number b n) i) = some (.drawn y) ∧ t₀.law (.draw id (q.order.number b n) i) = some (drawLaw d a q.set q.order i ((ω i).at n)) ∧
      T₀ (.cellPad id i b sd n) = some (padded n - cells (image a.2 y.2)))
    (n D T s u) (hD : n ∉ D) (h : Opened i id b q ω sd last T₀ s₀ c₀ y₀ t₀ st₀ D T s u) :
    Coupled (fun r r' => Opened i id b q ω sd last T₀ s₀ c₀ y₀ t₀ st₀ (insert n D) r.2 r'.1 r'.2) 1 0
      (lawWith (tabled g) (earlyAt i id b q last n) T) (lawWith (lowHost U Z g N d a) (midOpening U Z i id b q ω sd padded last s n) u) := by
  obtain ⟨⟨c, t⟩, st⟩ := u
  obtain ⟨tb, z, l, rfl, rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  dsimp only at h6 h7 h8
  obtain ⟨y, r4, r5, r7, r8, r9, r10⟩ := ready n
  have zn := h9 n hD
  rw [← zn] at r4 r5 r7
  have other {n' : Fin q.order.K} (h : n' ≠ n) : q.order.number b n' ≠ q.order.number b n := fun e => h (q.order.number_fin_inj e).2
  have law : t.law (.draw id (q.order.number b n) i) = some (drawLaw d a y₀.1.team.set y₀.1.team.order i ((ω i).at n)) :=
    (h7 _ fun n' hn e => other (fun e => hD (e ▸ hn)) (Name.draw.inj e).2.1.symm).trans (by rw [team.1, team.2]; exact r9)
  have own (n') : ¬ Read i id b q last (.cellPad id i b sd n') := by
    rintro ⟨x, -, l, hl, n, e⟩; cases e; exact (mem_erase.1 hl).1 rfl
  have done (T' tb' z' x l') (hx : x.isRelease = false) (g1 : ∀ y, Read i id b q last y → tb' y = T' y) (g2 : ∀ y, ¬ Read i id b q last y → T' y = T y ∧ tb' y = tb y)
      (g3 : ∀ y, T y ≠ none → T' y = T y) (g4 : z'.drawn = ((z n).opened a.2 i ((ω i).at n) y).drawn) (g5 : z'.scores = (z n).scores)
      (g6 : Counted (reslot c₀.1 (place id b) y₀.1 (update z n z')) l') :
      Opened i id b q ω sd last T₀ s₀ c₀ y₀ t₀ st (insert n D) T'
        { s₀ with table := update tb' (.cellPad id i b sd n) (some (padded n - cells (image a.2 y.2))) }
        (((acted (reslot c₀.1 (place id b) y₀.1 z) (place id b) n y₀.1 z x z', l'), { t with law := update t.law (.draw id (q.order.number b n) i) none }), st) := by
    refine ⟨_, update z n z', l', rfl, rfl, by rw [acted_reslot hx], fun x hx => ?_, fun x hx => (g2 x hx).1.trans (h2 x hx), fun x hx => ?_, fun x hx k => ?_,
      fun n' hn => ?_, h6, fun x hx => ?_, h8.trans (Grown.acted _ reslot_on ?_), fun n' hn => ?_, fun n' hn y' k2 => ?_, g6⟩
    · rw [update_of_ne (by rintro rfl; exact own n hx)]; exact g1 x hx
    · rw [g3 x (by rwa [h3 x hx]), h3 x hx]
    · rw [update_of_ne (k n (by simp)), (g2 x hx).2]; exact h4 x hx fun n' hn => k n' (.inr hn)
    · by_cases e : n' = n
      · subst e; rw [update_self, r10]
      · rw [update_of_ne fun c => e (Fin.ext (Ora.cellPad.inj c).2.2.2.2), (g2 _ (own n')).2]; exact h5 n' (hn.resolve_left e)
    · exact (update_of_ne (hx n (by simp)) ..).trans (h7 x fun n' hn => hx n' (.inr hn))
    · rw [g4, g5]; simp only [Test.Slot.opened]
      exact ⟨fun l y e => (update_off fun c => by rw [c, r5] at e; cases e).trans e, fun _ _ h => h⟩
    · exact (update_of_ne (fun e => hn (.inl (Fin.ext e))) ..).trans (h9 n' fun c => hn (.inr c))
    · by_cases e : n' = n
      · subst e; cases r8.symm.trans k2
        rw [update_self, g4]; simp only [Test.Slot.opened]; exact update_on
      · rw [update_of_ne fun c => e (Fin.ext c)]; exact h10 n' (hn.resolve_left e) y' k2
  have crew : i ∈ (Γ.test U Z).crew y₀.1.team := by show i ∈ y₀.1.team.set \ U.1; rwa [team.1]
  have lt : (n : ℕ) < y₀.1.team.order.K := by rw [team.2]; exact n.2
  simp only [midOpening, earlyAt]
  rcases hs : steering last n with _ | ⟨msg, sum, seeds⟩ <;> simp only [steering] at hs <;> simp only [steering, hs]
  · simp only [Option.elim_none, bind_map_left, low, lawWith_call_seq, lawWith_pure]
    erw [low_draw U Z g N d a _ t st reslot_on lt ⟨crew, r4⟩ law r8]
    rw [PMF.pure_bind]
    exact Coupled.pure (done T tb _ _ _ rfl h1 (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl rfl (h11.update fun e => e))
  · obtain ⟨v, rfl, hv⟩ := Option.bind_eq_some_iff.1 hs
    obtain ⟨sum', -, e6⟩ := Option.map_eq_some_iff.1 hv
    obtain rfl : v.2.2 = seeds := (Prod.mk.inj (Prod.mk.inj e6).2).2
    simp only [Option.elim_some, bind_assoc, bind_map_left, lawWith_map, lawWith_seq]
    refine coupled_bind (f := PMF.pure ∘ _) (pads_read g (lowHost U Z g N d a) (Read i id b q (some v)) (q.set.erase i) v.2.2
      (fun l hl => ⟨_, rfl, l, hl, n, rfl⟩) T { s₀ with table := tb } _ h1) ?_
    rintro ⟨_, T'⟩ ⟨⟨pads, _⟩, _⟩ ⟨tb', rfl, rfl, g1, g2, g3⟩
    obtain ⟨x, hx⟩ := low_last U Z g N d a (reslot c₀.1 (place id b) y₀.1 z, l) t st (msg := msg) (shift := sum - ∑ l ∈ q.set.erase i, pads l - padded n) reslot_on lt
      ⟨crew, r4, r7 nofun⟩ (room z l n h11 (r7 nofun)) law r8
    simp only [low, lawWith_call]
    erw [hx]
    rw [PMF.pure_bind]
    exact Coupled.pure (done T' tb' _ _ _ rfl g1 g2 g3 rfl rfl (h11.cons _ lt (r7 nofun) nofun))

end Glaze.Game.Joined.Sess
