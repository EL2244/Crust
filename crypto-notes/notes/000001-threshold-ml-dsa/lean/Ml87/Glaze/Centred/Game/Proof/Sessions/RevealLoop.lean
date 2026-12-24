import Ml87.Glaze.Centred.Game.Proof.Sessions.StepsOps
-- A copy of `Glaze.Centred.Game.Proof.Sessions.RevealLoop` at the constants of ML-DSA-87.
/-! # Sessions: the attempts of a block at Reveal -/
noncomputable section
namespace Glaze.Game.Sess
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
variable (i : Party Γ.ρ) (id : B32) (b : ℕ) (q : Pool Γ) (sd : B32) (padded : Block Γ (Pad 11))
  (last : Option (View Γ × (Party Γ.ρ → B32)))
/-- The early reads for one attempt. -/
def earlyAt (n : Fin q.order.K) : OnHashes Γ Unit := last.elim (pure ()) fun x => if q.twists (q.order.number b n) = none then pure () else
  (fun _ => ()) <$> forMembers (q.set.erase i) 0 fun l => call (R := Hashes Γ) (.inr (.cellPad id l b (x.2 l) n))
/-- The pads of the other members that a closing view reads. -/
def Read (y : Ora Γ) : Prop := ∃ x ∈ last, ∃ l ∈ q.set.erase i, ∃ n, y = .cellPad id l b (x.2 l) n
variable {U Z} (T₀ : Table Γ) (s₀ : Sim Γ) (c₀ : Core U Z) (t₀ : Track Γ) (st₀ : Stock Γ)
/-- The two states after the attempts of `D` are opened. -/
def Opened (D : Set (Fin q.order.K)) (T : Table Γ) (s : Sim Γ) (u : (Core U Z × Track Γ) × Stock Γ) : Prop :=
  ∃ tb, s = { s₀ with table := tb } ∧ u.2 = st₀ ∧ (∀ y, Read i id b q last y → tb y = T y) ∧ (∀ y, ¬ Read i id b q last y → T y = T₀ y) ∧
    (∀ y, T₀ y ≠ none → T y = T₀ y) ∧ (∀ y, ¬ Read i id b q last y → (∀ n ∈ D, y ≠ .cellPad id i b sd n) → tb y = s₀.table y) ∧
    (∀ n ∈ D, tb (.cellPad id i b sd n) = T₀ (.cellPad id i b sd n)) ∧ u.1.2.read = t₀.read ∧
    (∀ x, (∀ n ∈ D, x ≠ .draw id (q.order.number b n) i) → u.1.2.law x = t₀.law x) ∧ Grown c₀ u.1.1 ∧
    (∀ n ∉ D, slotAt s₀ u.1.1 id (q.order.number b n) = slotAt s₀ c₀ id (q.order.number b n)) ∧
    (∀ n ∈ D, ∀ ω y, q.twists (q.order.number b n) = some ω → st₀ (.draw id (q.order.number b n) i) = some (.drawn y) →
      ∃ z ∈ slotAt s₀ u.1.1 id (q.order.number b n), z.drawn i = some (ω i, y)) ∧
    (∀ m, u.1.1.1.1 m ≠ none → m < N.a) ∧ ∃ F : Finset ℕ, u.1.1.2.length = #F ∧ ∀ m ∈ F, ∃ z ∈ u.1.1.1.1 m, z.closed ≠ none
variable {i id b q sd padded last T₀ s₀ c₀ t₀ st₀}
theorem opened_step (hi : i ∈ q.set \ U.1)
    (ready : ∀ n : Fin q.order.K, ∃ ω z y, q.twists (q.order.number b n) = some ω ∧ slotAt s₀ c₀ id (q.order.number b n) = some z ∧
      (z.team.set = q.set ∧ z.team.order = q.order) ∧ z.images i = none ∧ z.drawn i = none ∧ z.tossed ≠ none ∧ (last ≠ none → z.closed = none) ∧
      st₀ (.draw id (q.order.number b n) i) = some (.drawn y) ∧ t₀.law (.draw id (q.order.number b n) i) = some (drawLaw d a q.set q.order i (ω i)) ∧
      T₀ (.cellPad id i b sd n) = some (padded n - cellsAt q.order.rules.ten (image a.2 y.2)))
    (n D T s u) (hD : n ∉ D) (h : Opened N i id b q sd last T₀ s₀ c₀ t₀ st₀ D T s u) :
    Coupled (fun r r' => Opened N i id b q sd last T₀ s₀ c₀ t₀ st₀ (insert n D) r.2 r'.1 r'.2) 1 0
      (lawWith (tabled g) (earlyAt i id b q last n) T) (lawWith (lowHost U Z g N d a) (midOpening U Z i id b q sd padded last s n) u) := by
  obtain ⟨⟨c, t⟩, st⟩ := u
  obtain ⟨tb, rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, F, hF, h12⟩ := h
  dsimp only at h6 h7 h8 h9 h10 h11 hF h12
  obtain ⟨ω, z, y, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := ready n
  have hz : c.1.1 (s₀.place id (q.order.number b n)) = some z := (h9 n hD).trans r2
  have other {n' : Fin q.order.K} (h : n' ≠ n) : q.order.number b n' ≠ q.order.number b n := fun e => h (Fin.ext (number_right e))
  have law : t.law (.draw id (q.order.number b n) i) = some (drawLaw d a z.team.set z.team.order i (ω i)) :=
    (h7 _ fun n' hn e => other (fun e => hD (e ▸ hn)) (Name.draw.inj e).2.1.symm).trans (by rw [r3.1, r3.2]; exact r9)
  have own (n') : ¬ Read i id b q last (.cellPad id i b sd n') := by
    rintro ⟨x, -, l, hl, n, e⟩; cases e; exact (mem_erase.1 hl).1 rfl
  have done (T' tb' z' k l) (g1 : ∀ y, Read i id b q last y → tb' y = T' y) (g2 : ∀ y, ¬ Read i id b q last y → T' y = T y ∧ tb' y = tb y)
      (g3 : ∀ y, T y ≠ none → T' y = T y) (g4 : z'.drawn = (z.opened a.2 i (ω i) y).drawn) (g5 : z'.scores = z.scores)
      (g6 : ∃ F : Finset ℕ, l.length = #F ∧ ∀ m ∈ F, ∃ z ∈ update c.1.1 (s₀.place id (q.order.number b n)) (some z') m, z.closed ≠ none) :
      Opened N i id b q sd last T₀ s₀ c₀ t₀ st (insert n D) T'
        { s₀ with table := update tb' (.cellPad id i b sd n) (some (padded n - cellsAt q.order.rules.ten (image a.2 y.2))) }
        ((((update c.1.1 (s₀.place id (q.order.number b n)) (some z'), k), l), { t with law := update t.law (.draw id (q.order.number b n) i) none }), st) := by
    have place {n' : Fin q.order.K} (h : n' ≠ n) : s₀.place id (q.order.number b n') ≠ s₀.place id (q.order.number b n) := fun e =>
      other h (Nat.add_left_cancel e)
    refine ⟨_, rfl, rfl, fun x hx => ?_, fun x hx => (g2 x hx).1.trans (h2 x hx), fun x hx => ?_, fun x hx k => ?_, fun n' hn => ?_, h6,
      fun x hx => ?_, h8.trans (Grown.update _ _ fun z₁ e => ?_), fun n' hn => ?_, fun n' hn ω' y' k1 k2 => ?_, fun m hm => ?_, g6⟩
    · rw [update_of_ne (by rintro rfl; exact own n hx)]; exact g1 x hx
    · rw [g3 x (by rwa [h3 x hx]), h3 x hx]
    · rw [update_of_ne (k n (by simp)), (g2 x hx).2]; exact h4 x hx fun n' hn => k n' (.inr hn)
    · by_cases e : n' = n
      · subst e; rw [update_self, r10]
      · rw [update_of_ne fun c => e (Fin.ext (Ora.cellPad.inj c).2.2.2.2), (g2 _ (own n')).2]; exact h5 n' (hn.resolve_left e)
    · exact (update_of_ne (hx n (by simp)) ..).trans (h7 x fun n' hn => hx n' (.inr hn))
    · cases hz.symm.trans e
      rw [g4, g5]; simp only [Test.Slot.opened]
      exact ⟨fun l y e => (update_off fun c => by rw [c, r5] at e; cases e).trans e, fun _ _ h => h⟩
    · exact (update_of_ne (place fun e => hn (.inl e)) ..).trans (h9 n' fun c => hn (.inr c))
    · by_cases e : n' = n
      · subst e; cases r1.symm.trans k1; cases r8.symm.trans k2
        exact ⟨z', update_self .., by rw [g4]; simp only [Test.Slot.opened]; exact update_on⟩
      · obtain ⟨z₁, k3, k4⟩ := h10 n' (hn.resolve_left e) ω' y' k1 k2
        exact ⟨z₁, (update_of_ne (place e) ..).trans k3, k4⟩
    · by_cases e : m = s₀.place id (q.order.number b n)
      · exact h11 m (by rw [e, hz]; simp)
      · exact h11 m (by dsimp only at hm; rwa [update_of_ne e] at hm)
  have crew : i ∈ (Γ.test U Z).crew z.team := by show i ∈ z.team.set \ U.1; rwa [r3.1]
  simp only [midOpening, r1, earlyAt]
  rcases last with _ | ⟨v, seeds⟩
  · simp only [Option.elim_none, bind_map_left, low, lawWith_call_seq, lawWith_pure]
    erw [low_draw U Z g N d a c t st hz ⟨crew, r4⟩ law r8]
    rw [PMF.pure_bind]
    refine Coupled.pure (done T tb _ _ _ h1 (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl rfl ⟨F, hF, fun m hm => ?_⟩)
    obtain ⟨z₁, k1, k2⟩ := h12 m hm
    by_cases e : m = s₀.place id (q.order.number b n)
    · subst e; cases hz.symm.trans k1; exact ⟨_, update_self .., k2⟩
    · exact ⟨z₁, (update_of_ne e ..).trans k1, k2⟩
  · have out : s₀.place id (q.order.number b n) ∉ F := fun c => by
      obtain ⟨z₁, k1, k2⟩ := h12 _ c; cases hz.symm.trans k1; exact k2 (r7 nofun)
    have room : c.2.length < N.a := by
      have : insert (s₀.place id (q.order.number b n)) F ⊆ range N.a := fun m hm => mem_range.2 (h11 m (by
        rcases mem_insert.1 hm with rfl | hm
        · rw [hz]; simp
        · obtain ⟨z₁, k1, -⟩ := h12 m hm; rw [k1]; simp))
      have := card_le_card this; rw [card_insert_of_notMem out, card_range] at this; omega
    simp only [Option.elim_some, reduceCtorEq, if_false, bind_assoc, bind_map_left, lawWith_map, lawWith_seq]
    refine coupled_bind (f := PMF.pure ∘ _) (pads_read g (lowHost U Z g N d a) (Read i id b q (some (v, seeds))) (q.set.erase i) seeds
      (fun l hl => ⟨_, rfl, l, hl, n, rfl⟩) T { s₀ with table := tb } ((c, t), st) h1) ?_
    rintro ⟨_, T'⟩ ⟨⟨pads, _⟩, _⟩ ⟨tb', rfl, rfl, g1, g2, g3⟩
    obtain ⟨x, hx⟩ := low_last U Z g N d a c t st (msg := v.msg) (shift := v.sums n -
      ∑ l ∈ q.set.erase i, trim q.order.rules.ten (pads l) - trim q.order.rules.ten (padded n)) hz
      ⟨crew, r4, r6, r7 nofun⟩ room law r8
    simp only [low, lawWith_call]
    erw [hx]
    rw [PMF.pure_bind]
    refine Coupled.pure (done T' tb' _ _ _ g1 g2 g3 rfl rfl ⟨insert (s₀.place id (q.order.number b n)) F, ?_, fun m hm => ?_⟩)
    · rw [card_insert_of_notMem out, List.length_cons, hF]
    · by_cases e : m = s₀.place id (q.order.number b n)
      · subst e; exact ⟨_, update_self .., nofun⟩
      · obtain ⟨z₁, k1, k2⟩ := h12 m ((mem_insert.1 hm).resolve_left e)
        exact ⟨z₁, (update_of_ne e ..).trans k1, k2⟩

end Glaze.Game.Sess
