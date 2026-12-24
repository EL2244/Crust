import GyreHelped.Links.Statement.Stored
import GyreHelped.Links.Proof.All
import GyreHelped.Engine.Proof.Invariant
/-! # The key that honest parties hold: from the tie between the games to the claims -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels GyreHelped.Engine
open scoped BigOperators ENNReal
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key}

/-- While the games are tied, a key that an honest party holds is the key of a run that counts. -/
theorem Rel.counts {X : Ctx p L κ} {w : St p L κ} {s t : State p L} (h : Rel X w s t) {r pk} (e : s.Holds X.E X.sl r pk) :
    s.Counts X.E r pk := by
  unfold State.Counts
  rw [h.keyOf (facts X), ← h.born]
  rcases e with ⟨a, x, V, f, pr, pt, hx, hV, rfl⟩ | ⟨a, k, hk, rfl⟩ | ⟨i, k, hk, rfl⟩
  · have hI : w.I.keyProc (.inl a) r = some x.face.core := by rw [h.keyProcI, hx]; rfl
    refine ⟨?_, (keyOpened p L X.sl X.H X.E X.ω w.I X.ok h.reached).1 r a _ V f pr pt hI hV⟩
    refine (keyProc_mem hI).2.2 ▸ (reached_born h.reached).view _ (keyProc_mem hI).1 (V ++ [.listed f]) pr
      (List.IsPrefix.trans ⟨[.sealed pt], by simp⟩ hV)
  · have hI := ((rel_helperKey h a r).2 k hk).1
    refine ⟨?_, OneKey.helperKey_eq_keyOf X.ok h.reached.basic hI⟩
    obtain ⟨x, hx, ho⟩ := Option.bind_eq_some_iff.1 hI
    obtain ⟨W, hW, e⟩ := Luck.firstPass_some ho
    exact (keyProc_mem hx).2.2 ▸ born_of_last (reached_born h.reached) (keyProc_mem hx).1 hW (.inr e)
  · have hI := ((rel_holderKey h i r).2.1 k hk).1
    exact ⟨born_of_key X.ok h.reached (by rw [hI]; rfl), holderKey_eq_keyOf X.ok h.reached hI⟩
/-- While the games are tied, a `ρ` that an honest helper opened is that of a run that counts. -/
theorem Rel.trueRho {X : Ctx p L κ} {w : St p L κ} {s t : State p L} (h : Rel X w s t) {r rho} (e : s.Opened r rho) :
    r ∈ s.born ∧ rho = (s.keyOf X.E r).1.1 := by
  obtain ⟨a, x, V, f, pr, hx, hV, rfl⟩ := e
  rw [h.keyOf (facts X), ← h.born]
  have hI : w.I.keyProc (.inl a) r = some x.face.core := by rw [h.keyProcI, hx]; rfl
  have hV' : V ++ [.listed f] ++ [.sealed pr] <+: x.face.core.view := by rw [List.append_assoc]; exact hV
  refine ⟨(keyProc_mem hI).2.2 ▸ (reached_born h.reached).view _ (keyProc_mem hI).1 (V ++ [.listed f]) pr hV', ?_⟩
  obtain ⟨-, h1⟩ := OneKey.rho_true X.ok h.reached.basic hI hV'
  have hρ : (fun i => ∑ j ∈ p.J (p.h + 1), helperWeight (p.J (p.h + 1)) j 0 * (batch1Out X.ω w.I j r).elim 0 (·.rho i)) =
      Key.atZero 32 pr := funext fun i => OneKey.sum_J X.ok (h1 i).1 fun b hbh => by
    obtain ⟨o, ho, e⟩ := (h1 i).2 b hbh
    rw [e, ho]; rfl
  unfold Engine.keyOf
  dsimp only
  rw [hρ]
theorem Rel.noStray {X : Ctx p L κ} {w : St p L κ} {s t : State p L} (h : Rel X w s t) : ¬ s.Strays X.E X.sl :=
  fun e => e.elim (fun ⟨_, _, e, ne⟩ => ne (h.counts e)) fun ⟨_, _, e, ne⟩ => ne (h.trueRho e)
theorem Rel.wins {X : Ctx p L κ} {w : St p L κ} {s t : State p L} (h : Rel X w s t) {count n y}
    (e : HeldWins X.H X.E X.sl count n y s) : Wins X.H X.E count n y s := by
  obtain ⟨⟨pk, a, v⟩, b⟩ := e.resolve_right h.noStray
  obtain ⟨c, d⟩ := a.elim id h.counts
  exact ⟨d ▸ v, c, b⟩

section Ends
variable (cap : Cap p) (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) (𝒜 : Adversary p L κ)
  (φ : Result p → State p L → Prop)
theorem ends_flat : Net.chance cap.runs (ends H E sl cap.n φ 𝒜) =
    (mean (Kem.seeds κ ((net p L).host (S := cap.runs))) fun z =>
      mean (lazy Own.law (run₂ cap H E sl 𝒜 z) fun _ => none) fun y => ind (φ y.1.1 y.1.2 ∨ y.2.Clash)).toReal := by
  unfold Net.chance Env.Pr
  rw [Env.law_sample_seq, ← mean_ind_true, mean_bind]
  refine congrArg _ (mean_congr _ fun z _ => ?_)
  have : ((ends H E sl cap.n φ 𝒜 fun a => (z.keys (none, a)).1).serve (Net.ideal z) .empty >>= fun y =>
      pure (y.1 ∨ y.2.Clash)) = (fun y => φ y.1.1 y.1.2 ∨ y.2.Clash) <$>
        (aside In.law ((served cap.n H E sl 𝒜 (Seeds.keys₀ z)).via wired)).serve (Net.ideal z) .empty := by
    simp only [ends, serve_seq, serve_pure, bind_assoc, pure_bind, ← bind_pure_comp]
    rfl
  rw [this, Env.law_map, mean_map, Env.law_random,
    aside_flat In.law Net.Cell.law Own.law (fun _ => rfl) (fun _ => rfl), serve_via]
  simp only [wired_jointly]
  rfl
theorem ends_calls {o : (net p L).Ask κ → Bool} {oc : Call p L κ → Bool} (h : ∀ x, o x → oc (.inl x)) {keys} {m : ℕ}
    (hs : (served cap.n H E sl 𝒜 keys).Calls oc m) : (ends H E sl cap.n φ 𝒜 keys).Calls o m := by
  refine Prog.Calls.map (calls_aside _ ?_)
  have := Prog.Calls.via (o' := Sum.elim o fun _ => false) (g := wired) (k := 1) (fun x => ?_) hs
  · rwa [one_mul] at this
  · rw [one_mul]
    rcases x with x | x | x
    · refine (Prog.Calls.call _).mono ?_
      have := h x
      cases e : o x <;> simp_all
    · exact .call_zero rfl _
    · trivial
variable {Q Nn Qc QG Qb Rk : ℕ}
/-- A rule that gives `ψ` in the ideal game while the games are tied is met on real links at most as often as `ψ` in game I, but
for the terms for links. -/
theorem ends_le (ok : p.Ok) (hc : Counted cap H E sl 𝒜 Q Nn Qc QG Qb Rk) (ψ : Table p L → Result p → Engine.State p L → Prop)
    (he : ∀ z ω g (w : St p L κ) s t y, Rel ⟨cap, H, E, sl, z, ω, g, ok⟩ w s t → φ y s → ψ ω y w.I) {b : ℝ}
    (hb : (mean (Kem.seeds κ ((net p L).host (S := cap.runs))) fun z => mean (unif (Table p L)) fun ω =>
      mean (lazy Deep.law (runI cap H E sl 𝒜 z ω) fun _ => none) fun y => ind (ψ ω y.1.1 y.2.2)).toReal ≤ b) :
    Kem.chance (net p L).host false (Net.onKem cap.runs (ends H E sl cap.n φ 𝒜)) ≤
      b + terms (Net.onKem cap.runs (ends H E sl cap.n φ 𝒜)) Q Nn := by
  have e₃ : Net.chance cap.runs (ends H E sl cap.n φ 𝒜) ≤ b + (Q : ℝ) ^ 2 / 2 ^ 512 := by
    refine (ends_flat cap H E sl 𝒜 φ).trans_le ?_
    refine real_bound _ Q (fun _ => mean_le_one _ fun _ => mean_ind_le_one _ _) (fun z => ?_) hb
    have e₂ := relabels p L sl κ cap H E 𝒜 0 0 Q Nn Qc QG Qb Rk ok hc
    have e₃ := rare p L sl κ cap H E 𝒜 0 0 Q Nn Qc QG Qb Rk ok hc
    have e₅ (ω g) := follows_at (X := ⟨cap, H, E, sl, z, ω, g, ok⟩) (moves _) (he z ω g) 𝒜
    dsimp only at e₂ e₃ e₅ ⊢
    generalize run₂ cap H E sl 𝒜 = c₂, runA cap H E sl 𝒜 = cA, runI cap H E sl 𝒜 = cI at e₂ e₃ e₅ ⊢
    refine (e₂ z fun y => φ y.1.1 y.1.2 ∨ y.2.Clash).trans ?_
    refine (mean_split (lazy Far.law (cA z) fun _ => none) (fun y => φ y.1.1 y.1.2 ∨ y.2.1.Clash) fun y => y.2.2.bad).trans
      (add_le_add ?_ (e₃ z))
    exact far_le blocks (cA z) (cI z) _ (fun ω y => ind (ψ ω y.1.1 y.2.2)) e₅
  have e₁ := Kem.provides κ _ _ (net p L).host (Net.onKem cap.runs (ends H E sl cap.n φ 𝒜))
  have e₂ := hides (net p L) κ (ends H E sl cap.n φ 𝒜) cap.runs Q Nn (image_subset_image (filter_subset _ _))
    (fun keys => ends_calls _ _ _ _ _ _ (fun x hx => by cases x <;> first | rfl | cases hx) (hc keys).1)
    fun keys a => ends_calls _ _ _ _ _ _ (fun _ hx => hx) ((hc keys).2.1 a)
  rw [terms]
  linarith
end Ends

theorem wider : Wider := fun p L sl H E count n => by
  refine ⟨Wins H E count n, fun κ cap 𝒜 => funext fun keys => ?_, fun y s => ⟨?_, ?_⟩⟩
  · simp only [game, ends, accepts_fixed, pure_bind, ← bind_pure_comp]
    rfl
  · rintro (⟨⟨pk, a, v⟩, b⟩ | h)
    · by_cases c : s.Counts E y.1 pk
      · exact .inl ⟨c.2 ▸ v, c.1, b⟩
      · exact .inr (.inl ⟨_, _, a.resolve_left c, c⟩)
    · exact .inr h
  · rintro (⟨v, c, b⟩ | h)
    · exact .inl ⟨⟨((s.keyOf E y.1).1.1, (s.keyOf E y.1).2), .inl ⟨c, rfl⟩, v⟩, b⟩
    · exact .inr h
theorem oneKey : OneKey := fun p L sl κ cap H E 𝒜 Q Nn Qc QG Qb Rk ok hc => by
  have := ends_le cap H E sl 𝒜 (fun _ s => s.Strays E sl) ok hc (fun _ _ _ => False) (fun _ _ _ _ _ _ _ h e => h.noStray e)
    (b := 0) (by simp [ind, mean])
  rwa [zero_add] at this
theorem heldLinked : HeldLinked := fun p L sl κ cap H E 𝒜 count n Q Nn Qc QG Qb Rk ok hc => by
  have hb := lifts p L sl κ cap H E 𝒜 count n Q Nn Qc QG Qb Rk ok hc
  dsimp only at hb ⊢
  generalize (Layer.W H E).Pr (Engine.game H E sl count n (simulator cap H E sl 𝒜)) = b at hb ⊢
  refine ends_le cap H E sl 𝒜 (HeldWins H E sl count n) ok hc (IdealWins H E count n) (fun z ω g w s t y h e => ?_) hb
  exact wins_of_rel (facts ⟨cap, H, E, sl, z, ω, g, ok⟩) h (h.wins (count := count) (n := n) (y := y) e)
theorem heldUnforgeable_of (e : Engine.Unforgeable) : HeldUnforgeable :=
  fun p L sl κ cap H E 𝒜 count n Q Nn Qc QG Qb Rk passes ok hl hc hp =>
  (heldLinked p L sl κ cap H E 𝒜 count n Q Nn Qc QG Qb Rk ok hc).trans (add_le_add (e p L sl H E _ count n Qc QG Qb Rk passes ok hl
    (keeps' p L sl κ cap H E 𝒜 Q Nn Qc QG Qb Rk ok hc) hp) le_rfl)
theorem heldUnforgeable65_of (e : Engine.Unforgeable65) : HeldUnforgeable65 :=
  fun p L sl κ cap H E 𝒜 count n Q Nn Qc QG Qb Rk passes ok hl hc hp =>
  (heldLinked p L sl κ cap H E 𝒜 count n Q Nn Qc QG Qb Rk ok hc).trans (add_le_add (e p L sl H E _ count n Qc QG Qb Rk passes ok hl
    (keeps' p L sl κ cap H E 𝒜 Q Nn Qc QG Qb Rk ok hc) hp) le_rfl)
theorem endsDecapsulate : EndsDecapsulate := fun p L sl κ cap H E 𝒜 φ a hA m w => by
  have := decaps (net p L) κ (ends H E sl cap.n φ 𝒜) cap.runs a (fun keys => ends_calls
    (oc := Sum.elim Net.Ask.opens fun _ => false) _ _ _ _ _ _ (fun _ h => h) ?_) m w
  · simpa only [show Fintype.card (net p L).P = p.M + p.N from Fintype.card_fin _] using this
  have := Prog.Calls.serve (o' := Sum.elim Net.Ask.opens fun _ => false) (k := 1)
    (h := answerWith (fun _ => True) cap.n H E sl) (fun mv s => ?_) (hA keys) .empty
  · rwa [one_mul] at this
  cases mv
  case first => exact .map (.call_zero rfl _)
  case second => exact .map (.call_one _)
  case third => exact .ite (calls_after (.call_one _) fun _ => .ite (calls_before (.call_zero rfl _) fun _ =>
    calls_before (.call_zero rfl _) fun _ => trivial) trivial) trivial
  all_goals
    refine Prog.Calls.mono (Still.calls (still_plain H E sl _ _ _ ?_ ?_ s) fun x h => ?_) (Nat.zero_le _)
    · trivial
    · intro _ _ _ _ e; cases e
    rcases x with x | x
    · cases x <;> first | rfl | exact h.elim
    · rfl
end GyreHelped.Links
