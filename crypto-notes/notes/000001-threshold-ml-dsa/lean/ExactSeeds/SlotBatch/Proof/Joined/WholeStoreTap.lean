import ExactSeeds.SlotBatch.Proof.Joined.WholeStoreCalls
import ExactSeeds.SlotBatch.Proof.Joined.KeysShape
import SeedEngine.Keyed.Proof.Keeps
import SeedEngine.Setup.Proof.Goals
/-! # Reads of streams through the set-up, beside reads in a world apart -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole.Store
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash Has hiddenKeys asks)
open SeedEngine.Keyed (fetch)
open SeedEngine.Keyed.Proof (Inv IsFix Parsed Wanted)
open SeedEngine.Setup.Setting (Serves gate onNames)
open SeedEngine.Setup.Proof (lawWith_fetch)

section Tools
variable {Q σ τ α : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {o : Q → Bool}
theorem abs_quiet (abs : σ → τ) {I : σ → Prop} (e : ∀ x s, o x = false → I s → (h x s).map (fun r => (r.1, abs r.2)) = h' x (abs s))
    (keep : ∀ x s, o x = false → I s → ∀ r ∈ (h x s).support, I r.2) {p : Prog Q R α} (hp : p.Calls o 0) {s : σ} (hs : I s) :
    (lawWith h p s).map (fun r => (r.1, abs r.2)) = lawWith h' p (abs s) := by
  induction p generalizing s with
  | ret a => exact PMF.pure_map _ _
  | draw l k ih => simp only [lawWith, PMF.map_bind]; exact congrArg l.bind (funext fun b => ih b (hp b) hs)
  | ask x k ih =>
    have q : o x = false := by have := hp.1; cases ox : o x <;> simp_all
    simp only [lawWith, PMF.map_bind, ← e x s q hs, PMF.bind_map]
    exact bind_congr_support _ fun r hr => ih r.1 (by simpa using hp.2 r.1) (keep x s q hs r hr)
theorem law_map {β : Type} (f : α → β) (p : Prog Empty (fun _ => Unit) α) :
    LowerBounds.Exact.law (f <$> p) = (LowerBounds.Exact.law p).map f := Env.law_map _ f p
theorem map_three {β γ ζ : Type} (q : PMF α) (f : α → β) (g : β → γ) (j : γ → ζ) : ((q.map f).map g).map j = q.map (j ∘ g ∘ f) := by
  simp only [PMF.map_comp]
theorem law_pure (a : α) : LowerBounds.Exact.law (pure a : Prog Empty (fun _ => Unit) α) = .pure a := Env.law_pure _ a
theorem law_fetch {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (z T) :
    LowerBounds.Exact.law (fetch ν z T) = ro ν z T := by
  simp only [LowerBounds.Exact.law, Env.law, Env.closed, Env.fixed, PMF.pure_bind, lawWith_fetch, PMF.map_comp]
  exact PMF.map_id _
end Tools

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Y : S.Keyring} {C : Finset G.H} {k : ℕ}
  {δ : ℝ} {apart : ℕ} {kid : S.Kid} {P : SeedEngine.Setup.Setting}
  {T : Serves S.E Y.keying P} {F : P.Dg → Y.keying.Fn} {W : P.Wiring}

variable (kid) in
/-- The table of hidden streams, with `g` under the key. -/
def graft (w : Cells Y) (g : Raws Y kid) : Hid Y := hidOf Y (update w kid (some (Stores.start kid, g, none)))
theorem hidOf_update (w : Cells Y) (c : Cell Y kid) : hidOf Y (update w kid (some c)) = graft kid w c.2.1 := by
  funext ⟨a, kid', l⟩
  by_cases e : kid' = kid
  · subst e; simp only [graft, hidOf, update_self]; rfl
  · simp only [graft, hidOf, update_of_ne e]
theorem hidOf_eq (w : Cells Y) : hidOf Y w = graft kid w ((w kid).getD (Cell.start Y kid)).2.1 := by
  funext ⟨a, kid', l⟩
  by_cases e : kid' = kid
  · subst e
    cases h : w kid' <;> simp only [graft, hidOf, h, update_self] <;> rfl
  · simp only [graft, hidOf, update_of_ne e]
theorem graft_self (w : Cells Y) (g : Raws Y kid) (l) : graft kid w g (Y.name kid l, ⟨kid, l⟩) = g l := by
  simp only [graft, hidOf, update_self, if_true]; rfl
variable (Y kid) in
/-- The place of a label in the table. -/
def spot (l : Label kid) : S.E.KeyName × Y.keying.Other := (Y.name kid l, ⟨kid, l⟩)
theorem graft_update {d : DecidableEq (S.E.KeyName × Y.keying.Other)} {d' : DecidableEq (Label kid)} (w : Cells Y) (g : Raws Y kid) (l)
    (v : Option (Y.keying.Out (spot Y kid l).2)) :
    graft kid w (update g l v) = update (graft kid w g) (spot Y kid l) v := by
  funext y
  by_cases e : y = spot Y kid l
  · subst e; exact (graft_self ..).trans ((update_self ..).trans (update_self (spot Y kid l) v (graft kid w g)).symm)
  · rw [update_of_ne e]
    obtain ⟨a, kid', l'⟩ := y
    by_cases e' : kid' = kid
    · subst e'
      simp only [graft, hidOf, update_self]
      split_ifs with c
      · exact update_of_ne (fun q => e (by subst q c; rfl)) _ _
      · rfl
    · simp only [graft, hidOf, update_of_ne e']
theorem ro_graft (w : Cells Y) (g : Raws Y kid) (l) :
    ro (fun y : S.E.KeyName × Y.keying.Other => unif (Y.keying.Out y.2)) (spot Y kid l) (graft kid w g) =
      (ro (rawLaw Y kid) l g).map fun y => (y.1, graft kid w y.2) := by
  cases e : g l with
  | some v =>
    exact (ro_some _ ((graft_self w g l).trans e)).trans (by rw [ro_some _ e, PMF.pure_map]; rfl)
  | none =>
    refine (ro_none _ ((graft_self w g l).trans e)).trans ((congrArg (PMF.map _) (ro_none _ e)).trans ?_).symm
    exact (PMF.map_comp _ _ _).trans (congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (by
      have := graft_update (d := Classical.decEq _) (d' := Classical.decEq _) w g l (some v)
      exact this)))

theorem rooted_stream {j : S.E.H} {a x} {f : Front Y W} (h : Hid Y) (ad : (f.gate.runs j).isSome) (has : Has j a) :
    rooted Y T F W (.inr (.stream j a x)) (f, h) = if a ∈ hiddenKeys {S.E.plus} then (fun y => (some y.1, f, y.2)) <$>
      fetch (fun y : S.E.KeyName × Y.keying.Other => unif (Y.keying.Out y.2)) (a, x) h
    else pure (some (f.step.2.at (Classical.arbitrary _) (.inr (a, x))), f, h) := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 ad
  simp only [rooted, gate, hm, if_pos has]
  split_ifs with c
  · simp only [serve_map, serve_call, onNames, if_pos c, map_bind, Functor.map_map, Prog.ask_eq, serve_seq, soil, bind_map_left]
    simp only [map_eq_pure_bind]
    exact (LawfulMonad.bind_assoc _ _ _).trans rfl
  · simp only [serve_map, serve_call, onNames, if_neg c]
    rfl

variable {ε : Type} (engine : (c : S.E.Call) → ε → PMF (Call.Ans S.E c × ε)) (f : Front Y W) (e : ε) (w : Cells Y)
variable (T F) in
/-- Set-up and engine, with the table of hidden streams. -/
abbrev ground := under engine (rooted Y T F W)
theorem ground_stream {j : S.E.H} {a x} (d) (h : Hid Y) (ad : (f.gate.runs j).isSome) (has : Has j a) :
    lawWith (ground T F engine) ((·.getD d) <$> call (R := Above.Ans Y W) (.inr (.stream j a x))) ((f, h), e) =
      if a ∈ hiddenKeys {S.E.plus} then
        (ro (fun y : S.E.KeyName × Y.keying.Other => unif (Y.keying.Out y.2)) (a, x) h).map fun y => (y.1, (f, y.2), e)
      else .pure (f.step.2.at (Classical.arbitrary _) (.inr (a, x)), (f, h), e) := by
  simp only [lawWith_map, lawWith_call, under, rooted_stream _ ad has]
  split_ifs
  · simp only [lawWith_map, lawWith_fetch, PMF.map_comp]
    rfl
  · simp only [lawWith_pure, PMF.pure_map]
    rfl
theorem stream_law (g : Given Y C k δ apart) {j : S.E.H} {l : Label kid} (ad : (f.gate.runs j).isSome)
    (has : Has (G := S.E) j (Y.name kid l)) (r : Raws Y kid) :
    lawWith (ground T F engine) (streamed Y W kid j l) ((f, graft kid w r), e) = if Secret C kid l then
      (ro (rawLaw Y kid) l r).map fun y => (y.1, (f, graft kid w y.2), e)
    else .pure (f.step.2.at (Classical.arbitrary _) (.inr (Y.name kid l, ⟨kid, l⟩)), (f, graft kid w r), e) := by
  refine (ground_stream engine f e (x := ⟨kid, l⟩) _ _ ad has).trans ?_
  by_cases c : Secret C kid l
  · refine (if_pos ((secret_iff g l).2 c)).trans (.trans ?_ (if_pos c).symm)
    exact (congrArg (PMF.map _) (ro_graft w r l)).trans (PMF.map_comp _ _ _)
  · exact (if_neg fun n => c ((secret_iff g l).1 n)).trans (if_neg c).symm

/-- The calls of honest code that the lemmas below leave out. -/
def odd (C : Finset G.H) (ok : Prop) : Needs kid → Bool
  | .inl (.inl c) => (IsFix c ∧ ¬ ok) ∨ ∃ j ∈ holderOf c, ¬ (f.gate.runs (S.holder (kid.J.holder.symm j))).isSome
  | .inl (.inr _) => false
  | .inr (i, u) => ¬ ok ∨ ¬ (f.gate.runs (S.holder i)).isSome ∨ ¬ Owns i u
/-- The engine keeps its invariant, and it reads known streams only once their values are there. -/
def Calm (ok : Prop) (s : Tables kid × Raws Y kid) : Prop := Inv kid.J.X s.1.1 ∧ (ok ∨ s.1.1.known = none)
theorem holder_of_wanted {E : SeedEngine.Setting} [E.Chosen] {X : E.Profile} {s c i Q q} (h : Wanted X s c i Q q) :
    holderOf c = some i := by cases h <;> rfl

theorem fills_calm {known : Known kid} {ok : Prop} (c : Needs kid) (s : Tables kid × Raws Y kid) (q : odd f C ok c = false)
    (hs : Calm ok s) : ∀ r ∈ (LowerBounds.Exact.law (fills Y C kid known c s)).support, Calm ok r.2 := by
  obtain ⟨⟨s, T, T'⟩, g⟩ := s
  refine Guess.law_leaves ?_
  rcases c with (c | z) | ⟨i, u⟩
  · have : Leaves (fun r => Inv kid.J.X r.2 ∧ (ok ∨ r.2.known = none)) (asks kid.J.X c s) := by
      by_cases o : ok
      · exact Guess.leaves_mono (SeedEngine.Keyed.Proof.inv_asks hs.1 c) fun _ h => ⟨h, .inl o⟩
      · have n : ¬ IsFix c := fun x => by simp [odd, x, o] at q
        refine Guess.leaves_mono (Label.leaves_and (SeedEngine.Keyed.Proof.inv_asks hs.1 c)
          (SeedEngine.Keyed.Proof.known_asks s n)) fun _ h => ⟨h.1, .inr ?_⟩
        simpa [show s.known = none from hs.2.resolve_left o] using h.2
    exact Guess.leaves_map (Label.leaves_serve_result this _ _)
  · exact Guess.leaves_map (Guess.leaves_all (fun _ => hs) _)
  · simp only [fills]
    split
    exacts [Guess.leaves_map (Guess.leaves_all (fun _ => hs) _), hs]

theorem fills_law (g : Given Y C k δ apart) {known : Known kid} (c : Needs kid) (s : Tables kid × Raws Y kid)
    (q : odd f C (known = told Y f.step.2 kid) c = false) (hs : Calm (known = told Y f.step.2 kid) s) :
    (LowerBounds.Exact.law (fills Y C kid known c s)).map (fun r => (r.1, r.2.1, (f, graft kid w r.2.2), e)) =
      under (ground T F engine) (supplies Y kid (streamed Y W kid)) c (s.1, (f, graft kid w s.2), e) := by
  obtain ⟨⟨s, T₀, T'⟩, r⟩ := s
  rcases c with (c | z) | ⟨i, u⟩
  · simp only [fills, supplies, under, law_map, lawWith_map, Guess.law_serve, lawWith_serve, PMF.map_comp]
    have quiet : (asks kid.J.X c s).Calls (Sum.elim (fun _ => false) fun y => ¬ (known = told Y f.step.2 kid ∧
        (f.gate.runs (S.holder (kid.J.holder.symm y.1))).isSome ∧ Has y.1 y.2.2.key ∧ Parsed kid.J.X y.2.1)) 0 :=
      SeedEngine.Keyed.Proof.asks_reads (fun _ => rfl) fun i Q _ h => SeedEngine.Keyed.Proof.reading_zero fun u hu _ => by
        obtain ⟨-, b, d⟩ := h.good hs.1
        simp only [odd, holder_of_wanted h, Option.mem_def, Option.some.injEq, exists_eq_left', decide_eq_false_iff_not, not_or,
          not_not] at q
        simp only [Sum.elim_inr, decide_eq_false_iff_not, not_not]
        exact ⟨hs.2.resolve_right fun n => by simp [show s.known = none from n] at b, q.2, hu, d⟩
    rw [← abs_quiet (I := fun _ => True) (fun y : _ × Raws Y kid => (y.1, (f, graft kid w y.2), e)) ?_ (fun _ _ _ _ _ _ => trivial)
      quiet (s := (T₀, r)) trivial, PMF.map_comp]
    · rfl
    rintro (z | ⟨j, Q, u⟩) ⟨T₁, r₁⟩ q -
    · simp only [under, law_map, law_fetch, lawWith_fetch, PMF.map_comp]
      rfl
    · simp only [Sum.elim_inr, decide_eq_false_iff_not, not_not] at q
      obtain ⟨rfl, ad, has, x, y, hx, rfl⟩ := q
      simp only [under, lawWith_map, stream_law engine f e w g (l := .inl u) ad (has_batch g has)]
      split_ifs with c
      · simp only [law_map, law_fetch, PMF.map_comp]
        refine Eq.symm ((map_three _ _ _ _).trans ?_); rfl
      · simp only [law_pure, PMF.pure_map, told, answersOf_table]
        refine Eq.symm ((PMF.map_comp _ _ _).trans ((PMF.pure_map _ _).trans ?_)); rfl
  · simp only [fills, supplies, under, law_map, law_fetch, lawWith_map, lawWith_fetch, PMF.map_comp]
    rfl
  · simp only [odd, decide_eq_false_iff_not, not_or, not_not] at q
    obtain ⟨rfl, ad, own⟩ := q
    simp only [fills, supplies, under, lawWith_map, stream_law engine f e w g (l := .inr u) ad (has_run g own)]
    split_ifs with c
    · simp only [law_map, law_fetch, PMF.map_comp]
      refine Eq.symm ((map_three _ _ _ _).trans ?_); rfl
    · simp only [law_pure, PMF.pure_map, told, valuesOf_table]
      refine Eq.symm ((PMF.map_comp _ _ _).trans ((PMF.pure_map _ _).trans ?_)); rfl
end ExactSeeds.SlotBatch.Joined.Proof.Whole.Store
