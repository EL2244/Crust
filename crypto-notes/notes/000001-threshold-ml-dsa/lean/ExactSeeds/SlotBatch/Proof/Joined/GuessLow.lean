import ExactSeeds.SlotBatch.Proof.Joined.GuessSim
/-! # Below the simulator of the engine, only a call of the chain adds an entry of the chain to the table -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Guess
open Classical Function Common SeedEngine.Setting Setup
open Common.Prog.Calls hiding none
open SlotRuns (Engine)
open scoped ENNReal

section Engine
variable {G : SeedEngine.Setting} [G.Chosen]
/-- The tables differ in at most `n` entries of the chain. -/
def Near (n : ℕ) (T T' : (z : G.Hash) → Option (Hash.Ans G z)) : Prop :=
  ∃ N : Set (ℕ × G.Dg × G.Str), N.encard ≤ n ∧ ∀ r g e, (r, g, e) ∉ N → T' (.chain r g e) = T (.chain r g e)
theorem near_graded : Graded (Near (G := G)) where
  refl _ _ := ⟨∅, by simp, fun _ _ _ _ => rfl⟩
  trans := fun ⟨N, hN, e⟩ ⟨N', hN', e'⟩ => ⟨N ∪ N', (Set.encard_union_le ..).trans (by push_cast; gcongr),
    fun r g x h => (e' r g x fun i => h (.inr i)).trans (e r g x fun i => h (.inl i))⟩
theorem near_update (T : (z : G.Hash) → Option (Hash.Ans G z)) (z : G.Hash) (v : Option (Hash.Ans G z)) :
    Near (chains z).toNat T (update T z v) := by
  cases z with
  | chain r g e => exact ⟨{(r, g, e)}, by simp [chains], fun r' g' e' h => update_of_ne (by simpa using h) ..⟩
  | _ => exact ⟨∅, by simp, fun _ _ _ _ => update_of_ne (by simp) ..⟩
theorem user_calls (X : G.Profile) (c : G.User) (s : G.Func) : (user X c s).Calls chains 0 := by
  cases c with
  | draw i => exact ite (sample _ _).map (pure _ _)
  | start i x priv =>
    unfold user; dsimp only; split
    exacts [pure _ _, ite (bind_le (b := 0) (call_zero rfl 0) (fun _ => pure _ _) le_rfl) (pure _ _)]
  | _ => exact pure _ _
theorem adversary_calls (M : G.Program → G.Matching) (c : G.Adv) (s : G.Func) (hc : ∀ z, c ≠ .hash z) :
    (adversary M c s).Calls (fun _ => true) 0 := by
  cases c with
  | hash z => exact absurd rfl (hc z)
  | enter i n e offset =>
    unfold adversary; dsimp only
    repeat' split
    all_goals first | exact pure _ _ | exact (sample _ _).map
  | _ => exact pure _ _

variable {N : ℕ} {B : Batch.Program N} {ρ : Rule}
def askChains : Prep.Ask G ρ → Bool | .hash z => chains z | _ => false
def lowChains : G.User ⊕ Prep.Ask G ρ → Bool | .inr c => askChains c | _ => false
theorem preparing_calls (M : G.Program → G.Matching) (L : Prep.Reading G N) (A : Mat) (c : Prep.Ask G ρ) (s : Prep.State G ρ)
    (hc : ∀ rid z named gives, c ≠ .draw rid z named gives) : (Prep.preparing M L B A ρ c s).Calls chains (askChains c).toNat := by
  obtain ⟨s, v⟩ := s
  cases c with
  | hash z => exact (Prog.Calls.call _).map
  | draw rid z named gives => exact absurd rfl (hc rid z named gives)
  | fix | points | go => exact ((adversary_calls M _ s (by simp)).of_le (by simp)).map
  | _ => exact pure _ _

variable {Δ : Batch.Dealing B} (K : Prep.Link G Δ) (L : Prep.Reading G N) (A : Mat) (M : G.Program → G.Matching)
theorem mends_calls (s : G.Func) (rid : G.Dg) (y : Prep.Page K) : (Prep.mends K L A s rid y).Calls askChains 0 := by
  unfold Prep.mends
  refine bind_le (b := 0) (call_zero rfl 0) (fun _ => bind_le (b := 0) (call_zero rfl 0) (fun a => ?_) le_rfl) le_rfl
  split <;> exact pure _ _
theorem simulator_calls (c : G.Adv) (pages : G.Dg → Option (Prep.Page K)) :
    (Prep.simulator K L A M c pages).Calls askChains (advChains c).toNat := by
  have play (c : G.Adv) (hc : ∀ z, c ≠ .hash z) (s : G.Func) :
      ((adversary M c s).via fun z => Common.call (R := Prep.Ask.Ans) (Prep.Ask.hash (ρ := Δ.rule) z)).Calls askChains 0 := by
    simpa using via (k := 1) (o' := askChains) (g := fun z => Common.call (R := Prep.Ask.Ans) (Prep.Ask.hash (ρ := Δ.rule) z))
      (fun z => call_one _) (adversary_calls M c s hc)
  have still {c : Prep.Ask G Δ.rule} (h : askChains c = false) : (Common.call (R := Prep.Ask.Ans) c).Calls askChains 0 :=
    call_zero h 0
  cases c with
  | hash z => exact (Prog.Calls.call _).map
  | fix | points | go => exact (still rfl).map
  | _ =>
    unfold Prep.simulator
    dsimp only
    refine bind_le (b := 0) (still rfl) (fun s => ?_) le_rfl
    repeat' first
      | exact pure _ _
      | exact still rfl
      | exact mends_calls ..
      | exact play _ (by simp) _
      | exact sample _ _
      | refine bind_le (a := 0) (b := 0) ?_ (fun _ => ?_) le_rfl
      | refine ite ?_ ?_
      | split
      | (unfold Option.elim; split)
end Engine

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}
section Base
variable {Q : Type} {R : Q → Type} (back : J.Back h Q R) (ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop)
theorem answers_near (z : J.E.Hash) (d : J.Table × (J.E.Dg → Option (J.Offer h))) :
    Leaves (fun r => Near (chains z).toNat d.1 r.2.1) (answers back ends z d) := by
  unfold answers
  split
  exacts [leaves_pure (near_graded.refl ..), leaves_map (leaves_all (fun _ => near_update ..) _)]
theorem served_near {α : Type} {p : Prog J.E.Hash (Hash.Ans J.E) α} {n : ℕ} (hp : p.Calls chains n)
    (d : J.Table × (J.E.Dg → Option (J.Offer h))) : Leaves (fun r => Near n d.1 r.2.1) (p.serve (answers back ends) d) :=
  Graded.serve (Gr := fun n (d d' : J.Table × (J.E.Dg → Option (J.Offer h))) => Near n d.1 d'.1)
    ⟨fun _ _ => near_graded.refl .., near_graded.trans⟩ (answers_near back ends) hp d
theorem base_near (want : Option J.E.Dg) (c : J.E.User ⊕ Prep.Ask J.E (J.ρ h)) (d : J.Desk h) :
    Leaves (fun r => Near (lowChains c).toNat d.table r.2.table) (base back ends want c d) := by
  obtain ⟨⟨s, v⟩, T, offers, went⟩ := d
  have prep (c : Prep.Ask J.E (J.ρ h)) (hc : ∀ rid z named gives, c ≠ .draw rid z named gives) (x : Prep.State J.E (J.ρ h)) :=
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

/-- The state below the simulator of the engine. -/
abbrev Below (J : Setup Γ G) (h : J.D.Sound) := J.Pages h × J.Desk h × Flags J
/-- The marks on the coin stay, and the tables differ in at most `n` entries of the chain. -/
def Calm (n : ℕ) (d d' : J.Desk h × Flags J) : Prop :=
  d'.2.guessed = d.2.guessed ∧ d'.2.tested = d.2.tested ∧ Near n d.1.table d'.1.table
theorem calm_graded : Graded (Calm (h := h)) where
  refl _ _ := ⟨rfl, rfl, near_graded.refl ..⟩
  trans a b := ⟨b.1.trans a.1, b.2.1.trans a.2.1, near_graded.trans a.2.2 b.2.2⟩
variable (ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop) (want : Option J.E.Dg)
theorem marked_calm (c : J.E.User ⊕ Prep.Ask J.E (J.ρ h)) (d : J.Desk h × Flags J) :
    Leaves (fun r => Calm (lowChains c).toNat d r.2) (marked ends want c d) :=
  leaves_map (leaves_mono (base_near _ ends want c d.1) fun _ hr => ⟨rfl, rfl, hr⟩)
/-- The simulator of the preparation, as a host. -/
def middle : (x : J.E.Both) → J.Pages h →
    Prog (J.E.User ⊕ Prep.Ask J.E (J.ρ h)) (Two (User.Ans J.E) Prep.Ask.Ans) (Both.Ans J.E x × J.Pages h)
  | .inl c, pages => (·, pages) <$> Common.call (R := Two (User.Ans J.E) (Prep.Ask.Ans (ρ := J.ρ h))) (.inl c)
  | .inr c, pages => (Prep.simulator (J.link h) J.π.reading J.D.A J.matching c pages).via fun y =>
      Common.call (R := Two (User.Ans J.E) (Prep.Ask.Ans (ρ := J.ρ h))) (.inr y)
theorem middle_calls (x : J.E.Both) (pages : J.Pages h) : (middle x pages).Calls lowChains (bothChains x).toNat := by
  rcases x with c | c
  · exact (call_zero rfl 0).map
  · have := via (k := 1) (o := askChains) (o' := lowChains)
      (g := fun y => Common.call (R := Two (User.Ans J.E) (Prep.Ask.Ans (ρ := J.ρ h))) (.inr y))
      (fun y => by rw [one_mul]; exact call (o := lowChains) (R := Two (User.Ans J.E) (Prep.Ask.Ans (ρ := J.ρ h))) (.inr y))
      (simulator_calls (J.link h) J.π.reading J.D.A J.matching c pages)
    rwa [one_mul] at this
/-- All that stands below the simulator of the engine, as one host. -/
def below (x : J.E.Both) (u : Below J h) : PMF (Both.Ans J.E x × Below J h) :=
  LowerBounds.Exact.law ((fun r => (r.1.1, r.1.2, r.2)) <$> (middle x u.1).serve (marked ends want) u.2)
theorem below_calm (x : J.E.Both) (u : Below J h) : ∀ r ∈ (below ends want x u).support, Calm (bothChains x).toNat u.2 r.2.2 :=
  law_leaves (leaves_map (calm_graded.serve (marked_calm ends want) (middle_calls x u.1) u.2))
theorem run_calm {α : Type} {p : Prog J.E.Both (Both.Ans J.E) α} {n : ℕ} (hp : p.Calls bothChains n) (u : Below J h) :
    ∀ r ∈ (lawWith (below ends want) p u).support, Calm n u.2 r.2.2 :=
  Graded.run (Gr := fun n (u u' : Below J h) => Calm n u.2 u'.2) ⟨fun _ _ => calm_graded.refl .., calm_graded.trans⟩
    (below_calm ends want) hp u
theorem mean_watch (c : J.E.Call) (w : J.Inner h × Flags J) (F : Call.Ans J.E c × J.Inner h × Flags J → ℝ≥0∞) :
    mean (LowerBounds.Exact.law (watch c w)) F =
      mean (lawWith (below (Ends w.1.desk.state.1 w.1.pages) (wanted w.1.sim c)) (SeedEngine.Setting.frontBy J.X J.matching J.sampled c w.1.sim)
        (w.1.pages, w.1.desk, w.2)) fun r =>
        let w' : J.Inner h := ⟨r.1.2, r.2.1, r.2.2.1⟩
        F (r.1.1, w', r.2.2.2.top c w.1 w') := by
  have e : layers c w.1 = (SeedEngine.Setting.frontBy J.X J.matching J.sampled c w.1.sim).serve middle w.1.pages := by
    unfold layers; congr 1
  unfold watch below
  rw [e, serve_serve_pair, ← law_serve]
  simp only [LowerBounds.Exact.law, Env.law_map, mean_map]
end ExactSeeds.SlotBatch.Joined.Proof.Guess
