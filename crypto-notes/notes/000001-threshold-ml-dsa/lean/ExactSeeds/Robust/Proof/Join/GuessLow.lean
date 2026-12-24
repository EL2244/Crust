import ExactSeeds.SlotBatch.Proof.Joined.GuessLow
import ExactSeeds.Robust.Proof.Join.GuessCalls
import ExactSeeds.Robust.Proof.Join.MissLayers
/-! # Below the simulator of batches, only a call of the chain adds an entry of the chain to the table -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Guess
open Classical Function Common Setup
open RobustTools (Extra)
open SeedEngine.Setting (User Both)
open SlotBatch.Joined.Proof.Guess
open Miss (Upper middle beside layers_eq)
open Common.Prog.Calls hiding none
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}
section Base
variable {Q : Type} {R : Q → Type} (back : J.Back h Q R) (ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop)
theorem answers_near (z : J.E.Hash) (d : J.Table × (J.E.Dg → Option (J.Offer h))) :
    Leaves (fun r => Near (chains z).toNat d.1 r.2.1) (answers back ends z d) := by
  unfold answers
  split
  exacts [leaves_pure (near_graded.refl ..), leaves_map (leaves_all (fun _ => near_update ..) _)]
theorem served_near {α : Type} {p : Prog J.E.Hash (SeedEngine.Setting.Hash.Ans J.E) α} {n : ℕ} (hp : p.Calls chains n)
    (d : J.Table × (J.E.Dg → Option (J.Offer h))) : Leaves (fun r => Near n d.1 r.2.1) (p.serve (answers back ends) d) :=
  Graded.serve (Gr := fun n (d d' : J.Table × (J.E.Dg → Option (J.Offer h))) => Near n d.1 d'.1)
    ⟨fun _ _ => near_graded.refl .., near_graded.trans⟩ (answers_near back ends) hp d
theorem base_near (want : Option J.E.Dg) (c : J.E.User ⊕ SlotBatch.Prep.Ask J.E (J.ρ h)) (d : J.Desk h) :
    Leaves (fun r => Near (lowChains c).toNat d.table r.2.table) (base back ends want c d) := by
  obtain ⟨⟨s, v⟩, T, offers, went⟩ := d
  have prep (c : SlotBatch.Prep.Ask J.E (J.ρ h)) (hc : ∀ rid z named gives, c ≠ .draw rid z named gives)
      (x : SlotBatch.Prep.State J.E (J.ρ h)) :=
    served_near back ends (preparing_calls (B := J.D.batch) J.matching J.π.reading J.D.A c x hc) (T, offers)
  rcases c with c | c
  · exact leaves_map (served_near back ends (user_calls J.X c s).map (T, offers))
  · cases c with
    | draw rid z named gives =>
      unfold Setup.base; dsimp only
      split
      · split
        exacts [leaves_any fun _ => leaves_any fun _ => leaves_pure (near_graded.refl ..), leaves_pure (near_graded.refl ..)]
      · exact leaves_pure (near_graded.refl ..)
    | spoil rid =>
      unfold Setup.base; dsimp only
      split
      · split
        exacts [leaves_any fun _ => leaves_map (prep (.spoil rid) (by simp) _), leaves_map (prep (.spoil rid) (by simp) _)]
      · exact leaves_map (prep (.spoil rid) (by simp) _)
    | hash z => exact leaves_map (prep (.hash z) (by simp) (s, v))
    | fix k => exact leaves_map (prep (.fix k) (by simp) (s, v))
    | points => exact leaves_map (prep .points (by simp) (s, v))
    | go i n => exact leaves_map (prep (.go i n) (by simp) (s, v))
    | look => exact leaves_map (prep .look (by simp) (s, v))
    | take i n => exact leaves_map (prep (.take i n) (by simp) (s, v))
    | judge i n o => exact leaves_map (prep (.judge i n o) (by simp) (s, v))
end Base

/-- The state below the simulator of batches. -/
abbrev Below (J : Setup Γ G) (h : J.D.Sound) := (J.Pages h × (J.extra.Hash → Option J.E.Dg)) × J.Desk h × Flags J
/-- The marks on the coin stay, and the tables differ in at most `n` entries of the chain. -/
def Calm (n : ℕ) (d d' : J.Desk h × Flags J) : Prop :=
  d'.2.guessed = d.2.guessed ∧ d'.2.tested = d.2.tested ∧ Near n d.1.table d'.1.table
theorem calm_graded : Graded (Calm (h := h)) where
  refl _ _ := ⟨rfl, rfl, near_graded.refl ..⟩
  trans a b := ⟨b.1.trans a.1, b.2.1.trans a.2.1, near_graded.trans a.2.2 b.2.2⟩
variable (ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop) (want : Option J.E.Dg)
theorem marked_calm (c : J.E.User ⊕ SlotBatch.Prep.Ask J.E (J.ρ h)) (d : J.Desk h × Flags J) :
    Leaves (fun r => Calm (lowChains c).toNat d r.2) (marked ends want c d) :=
  leaves_map (leaves_mono (base_near _ ends want c d.1) fun _ hr => ⟨rfl, rfl, hr⟩)
theorem middle_calls (x : J.E.Both) (pages : J.Pages h) : (middle x pages).Calls lowChains (bothChains x).toNat := by
  rcases x with c | c
  · exact (call_zero rfl 0).map
  · have := via (k := 1) (o := askChains) (o' := lowChains)
      (g := fun y => Common.call (R := Two (User.Ans J.E) (SlotBatch.Prep.Ask.Ans (ρ := J.ρ h))) (.inr y))
      (fun y => by rw [one_mul]; exact call (o := lowChains) (R := Two (User.Ans J.E) (SlotBatch.Prep.Ask.Ans (ρ := J.ρ h))) (.inr y))
      (simulator_calls (J.link h) J.π.reading J.D.A J.matching c pages)
    rwa [one_mul] at this
/-- A call of the chain, among the calls of the order of acts. -/
def upChains : J.E.Both ⊕ J.extra.Hash → Bool | .inl c => bothChains c | _ => false
theorem beside_calls (x : J.E.Both ⊕ J.extra.Hash) (u : J.Pages h × (J.extra.Hash → Option J.E.Dg)) :
    (beside x u).Calls lowChains (upChains x).toNat := by
  rcases x with c | z
  · exact (middle_calls c u.1).map
  · refine Prog.Calls.map ?_
    simp only [keeps]
    split
    exacts [pure _ _, (sample _ _).map]
theorem up_calls (c : J.E.Both) : (Miss.up c).Calls upChains (bothChains c).toNat := call (o := upChains) (R := Upper J) (.inl c)
theorem down_calls (z : J.extra.Hash) : (Miss.down z).Calls upChains 0 := call_zero rfl 0
/-- All that stands below the simulator of batches, as one host. -/
def below (x : J.E.Both ⊕ J.extra.Hash) (u : Below J h) : PMF (Upper J x × Below J h) :=
  LowerBounds.Exact.law ((fun r => (r.1.1, r.1.2, r.2)) <$> (beside x u.1).serve (marked ends want) u.2)
theorem below_calm (x : J.E.Both ⊕ J.extra.Hash) (u : Below J h) :
    ∀ r ∈ (below ends want x u).support, Calm (upChains x).toNat u.2 r.2.2 :=
  law_leaves (leaves_map (calm_graded.serve (marked_calm ends want) (beside_calls x u.1) u.2))
theorem run_calm {α : Type} {p : Prog _ (Upper J) α} {n : ℕ} (hp : p.Calls upChains n) (u : Below J h) :
    ∀ r ∈ (lawWith (below ends want) p u).support, Calm n u.2 r.2.2 :=
  Graded.run (Gr := fun n (u u' : Below J h) => Calm n u.2 u'.2) ⟨fun _ _ => calm_graded.refl .., calm_graded.trans⟩
    (below_calm ends want) hp u
theorem mean_watch (c : J.extra.Call) (w : J.Inner' h × Flags J) (F : Extra.Call.Ans J.extra c × J.Inner' h × Flags J → ℝ≥0∞) :
    mean (LowerBounds.Exact.law (watch c w)) F =
      mean (lawWith (below (Ends w.1.desk.state.1 w.1.pages) (wanted w.1.sim.2 c)) (Miss.order c w.1.sim)
        ((w.1.pages, w.1.tape), w.1.desk, w.2)) fun r =>
        let w' : J.Inner' h := ⟨r.1.2, r.2.1.1, r.2.2.1, r.2.1.2⟩
        F (r.1.1, w', r.2.2.2.top c w.1 w') := by
  unfold watch below
  rw [layers_eq, serve_serve_pair, ← law_serve]
  simp only [LowerBounds.Exact.law, Env.law_map, mean_map]
end ExactSeeds.Robust.Join.Proof.Guess
