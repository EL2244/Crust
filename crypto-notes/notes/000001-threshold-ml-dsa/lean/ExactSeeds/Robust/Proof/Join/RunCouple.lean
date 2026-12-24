import ExactSeeds.Robust.Proof.Join.RunActs
import ExactSeeds.Robust.Proof.Join.RunRel
/-! # An act that both sides hand to the order of acts keeps the two games side by side -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Runs
open Classical Finset Function Common Setup
open RobustTools (Extra)
open Engine (front parties)

section Keeps
variable {Z Z' σ : Type} {V : Z → Type} {V' : Z' → Type} (e : (c : Z) → σ → PMF (V c × σ)) (ν : (z : Z') → PMF (V' z))
  {T : (z : Z') → Option (V' z)} {z : Z'}
theorem keeps_some {v} (k : T z = some v) (s : σ) : under e (keeps ν) (.inr z) (T, s) = .pure (v, T, s) := by
  simp only [under, keeps, k]
  exact PMF.pure_map ..
theorem keeps_none (k : T z = none) (s : σ) : under e (keeps ν) (.inr z) (T, s) = (ν z).map fun v => (v, update T z (some v), s) := by
  simp only [under, keeps, k]
  erw [lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]
  rfl
end Keeps

section Hosts
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {σ : Type} (e : (c : J.extra.Call) → σ → PMF (Extra.Call.Ans J.extra c × σ))
/-- The host of honest code that reads no stream of batches. -/
def blindHost (x : J.Inner) (t : Tapes J × σ) : PMF (J.Told x × Tapes J × σ) := lawWith (under e (keeps J.laws)) (blind x) t
/-- The two tables agree on the oracle of runs, and all else is as in the state `s₀`. -/
def Tables (s₀ : Tapes J × σ) (T : Tape G) (s : Tapes J × σ) (s' : Tape G × Unit) : Prop :=
  s' = (T, ()) ∧ (fun z => s.1 (.inl z)) = T ∧ (fun z => s.1 (.inr z)) = (fun z => s₀.1 (.inr z)) ∧ s.2 = s₀.2
theorem one_call (s₀ : Tapes J × σ) (z : G.Hash) (T s s') (i : Tables s₀ T s s') :
    Robust.Proof.Pair (blindHost e) (under Env.closed.answer (keeps G.uniform))
      (fun r r' => r'.1 = r.1 ∧ (∀ v, T z = some v → r.1 = v) ∧ Tables s₀ (update T z (some r.1)) r.2 r'.2)
      (oracle z) s (call (R := Two (fun _ : Empty => Unit) Engine.Hash.Ans) (.inr z)) s' := by
  obtain ⟨t, w⟩ := s
  obtain ⟨rfl, rfl, e₁, e₂⟩ := i
  have eL : lawWith (blindHost e) (oracle z) (t, w) = under e (keeps J.laws) (.inr (.inl z)) (t, w) :=
    (lawWith_call (h := blindHost e) (.inr (.inl z)) _).trans (lawWith_call (h := under e (keeps J.laws)) (.inr (.inl z)) _)
  refine (congrArg₂ (Coupled _ 1 0) eL (lawWith_call (h := under Env.closed.answer (keeps G.uniform)) (.inr z) _)).mpr ?_
  rcases k : t (.inl z) with _ | v
  · refine (congrArg₂ (Coupled _ 1 0) (keeps_none e J.laws k w) (keeps_none _ G.uniform (T := fun z => t (.inl z)) k ())).mpr ?_
    refine .map ((Coupled.refl (G.uniform z)).mono ?_ le_rfl le_rfl)
    rintro v _ rfl
    refine ⟨rfl, fun _ c => by simp [k] at c, ?_, ?_, Eq.trans (funext fun z' => ?_) e₁, e₂⟩
    · rfl
    swap; · simp only [update_of_ne, ne_eq, not_false_eq_true, reduceCtorEq]
    funext z'
    dsimp only
    by_cases c : z' = z
    · subst c; simp only [update_self]
    · simp only [update_of_ne, c, ne_eq, not_false_eq_true, Sum.inl.injEq]
  · refine (congrArg₂ (Coupled _ 1 0) (keeps_some e J.laws k w) (keeps_some _ G.uniform (T := fun z => t (.inl z)) k ())).mpr ?_
    have : update (fun z => t (.inl z) : Tape G) z (some v) = fun z => t (.inl z) := update_eq_self_iff.2 k.symm
    exact .pure ⟨rfl, fun _ c => Option.some.inj (k.symm.trans c), congrArg (·, ()) this.symm, this.symm, e₁, e₂⟩
end Hosts

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat} {cap : ℕ}
  {a : Rho × Mat} {s : Pair} {hid : G.Streams} {u : Left J h a} {v : Right J h a}

/-- The ideal game answers a call that stands in its table from the table. -/
theorem below_hash (x : Ideal J h) (T : Tape G) (z : G.Hash) (y) (e : T z = some y) :
    lawWith (below J h H E cap a s hid) (hashes J h (.plain H E) z) (x, T, ()) = .pure (y, x, T, ()) := by
  rw [hashes, lawWith_call]
  simp only [below, under, front]
  erw [lawWith_map, lawWith_call]
  erw [keeps_some _ _ e, PMF.pure_map, PMF.pure_map]

theorem coupled_acts (hP : PointsTrue) (hT : ResponseTrue) (hU : UsableStays) (hM : MarksStay) (F : (J a.2).Fits a.2) (F' : G.Fits)
    (R : Rel H s u v) (c : (J a.2).Ask) (i : G.H) {y y'}
    (q : quiet H a s (moved hid) (.inr c) u.1 = (fun y => (y.1, { u.1 with st := y.2 })) <$>
      (Setup.host H a s (Classical.arbitrary _) (moved hid) (.inr c) u.1.st).via blind)
    (e : Setup.host H a s (Classical.arbitrary _) (moved hid) (.inr c) u.1.st = acts H a s (moved hid) u.1.st i y)
    (e' : clerk (.plain H E) (a, image a.2 s) (.inr c) v.1 = v.1.follows (.plain H E) (a, image a.2 s) i y' y)
    (A : Acts H E a s (v.1.number i) i u.1.st v.2.1.1 v.2.1.2.1 (fun z => call (R := Two (fun _ : Empty => Unit) Engine.Hash.Ans) (.inr z))
      (fun y => call (R := Two (fun _ : Empty => Unit) (Engine.Hash.Ans (G := G))) (.inl y)) cap hid (moved hid) v.1.tally v.2.2.1 y y') :
    Coupled (fun r r' => Bad cap r.2 ∨ (r'.1 = r.1 ∧ Rel H s r.2 r'.2)) 1 0
      (left J h H a s hid (.inr c) u) (right J h H E cap a s hid (.inr c) v) := by
  have U := hU Γ G (J a.2) H a s (Classical.arbitrary _) (moved hid) a.2 (.inr c) u.1.st F F'
    (fun j => ⟨(R.party j).usable, _, _, (R.party j).minds⟩) fun j l => by
      by_contra n
      obtain ⟨B, b⟩ := List.exists_mem_of_ne_nil _ n
      obtain ⟨n, b⟩ := List.getElem?_of_mem b
      exact ((R.party j).record n B b).1 l
  rw [e, acts] at U
  have tw := (A.pair (one_call (watched (J a.2) (h a.2)).answer u.2) (s := u.2) (s' := (v.2.2.1, ())) ⟨rfl, R.tape.1.symm, rfl, rfl⟩).support
    (I := fun r => ∀ j, Usable ((after i u.1.st r.1).party j)) fun r l => by
      have := lawWith_leaves (h := blindHost (watched (J a.2) (h a.2)).answer) U u.2
      erw [lawWith_map] at this
      exact this _ ((PMF.mem_support_map_iff ..).2 ⟨r, l, rfl⟩)
  have em := rel_mem R i
  obtain ⟨kl, ⟨m, x, tl⟩, T, ⟨⟩⟩ := v
  obtain rfl : tl = u.1.st.tally := R.tally.1
  unfold left right
  rw [under, under, q, e, e', acts, via_map, lawWith_map, lawWith_map, lawWith_via, PMF.map_comp, PMF.map_comp, Clerk.follows, ask,
    lawWith_call_seq, below, under, PMF.bind_map, PMF.map_bind, PMF.map]
  refine (Coupled.bind (k₂ := 1) (ε₂ := 0) tw ?_).mono (fun _ _ => id) (by simp) (by simp)
  rintro ⟨r, t, w⟩ ⟨r', _⟩ ⟨⟨T', ⟨rfl, rfl, e₁, rfl⟩, d, z, t₂, rp, S⟩, U⟩
  have := rp.law (below_hash (cap := cap) (a := a) (s := s) (hid := hid) r'.2 _)
  simp only [comp_apply, lawWith_seq]
  rw [show mem (kl.books i) (kl.notes i) = _ from em]
  erw [this]
  simp only [PMF.pure_bind, lawWith_pure, PMF.pure_map]
  exact .pure (.inr ⟨d.answer, rel_after R i hP hT hM F F' d U S e₁⟩)
end ExactSeeds.Robust.Join.Proof.Runs
