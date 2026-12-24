import ExactSeeds.SlotBatch.Proof.Joined.RunRel
/-! # The acts of a run keep the two games side by side -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {C : Finset G.H} {cap : ℕ} {a : Rho × Mat} {s : Pair} {hid : G.Streams} {k : ℕ} {u : Left J h a} {v : Right J h a}

/-- An ask that both sides hand to the order of acts. -/
theorem coupled_acts (hP : PointsTrue) (hT : ResponseTrue) (hU : UsableStays) (hM : MarksStay) (S : Set J C a k)
    (R : Rel H C s u v) (c : (J a.2).Ask) (i : G.H) {y y'}
    (e : host H C a s (moved C hid) (.inr c) u.1 = acts H C a s (moved C hid) u.1 i y)
    (e' : clerk (.plain H E) (.inr c) v.1 = (fun o => (Answer.of (J a.2) o, v.1)) <$> ask J h (.plain H E) y')
    (A : Acts H C a s (v.1.number i) i hid (moved C hid) u.1 v.2.1.1 v.2.1.2 cap
      (fun y : (World.plain H E).Q => call (R := Two (World.plain H E).R (Engine.Hash.Ans (G := G))) (Sum.inl y)) y y') :
    Coupled (fun r r' => Bad C cap r.2 ∨ (r'.1 = r.1 ∧ Rel H C s r.2 r'.2)) 1 0
      (left J h H C a s hid (.inr c) u) (right J h H E C cap a s hid (.inr c) v) := by
  have U := hU Γ G (J a.2) H C a s (moved C hid) a.2 k (.inr c) u.1 S.batches
    (fun j => ⟨(R.party j).usable, _, _, (R.party j).minds⟩) fun j l => by
      by_contra n
      obtain ⟨B, b⟩ := List.exists_mem_of_ne_nil _ n
      obtain ⟨n, b⟩ := List.getElem?_of_mem b
      exact ((R.party j).record n B b).1 l
  have W := hostGrows (H := H) (C := C) (s := s) (moved C hid) (.inr c) fun j => (R.party j).usable.waiting
  rw [e] at U W
  have tw := ((A.map (P' := fun r r' => ∃ y, r = (Answer.of _ y.1, after u i y) ∧
    Did H C a s (v.1.number i) i u.1 v.2.1.1 v.2.1.2 y r') (g := id) fun y _ d => ⟨y, rfl, d⟩).leaves U).leaves W
  rw [id_map] at tw
  have := tw.coupled (watched (J a.2) (h a.2)).answer Env.closed.answer u.2.1 u.2.2 ()
  obtain ⟨kl, x, T, ⟨⟩⟩ := v
  obtain rfl : T = u.2.1 := R.tape
  unfold left right
  rw [under, under, e, e']
  simp only [lawWith_map, ask, lawWith_call, PMF.map_comp]
  refine .map ?_
  rw [below, under]
  rw [← PMF.map_id (lawWith _ (acts ..) _)]
  refine .map (this.mono ?_ le_rfl le_rfl)
  rintro ⟨r, T, w⟩ ⟨r', T', ⟨⟩⟩ ⟨⟨⟨⟨y, rfl, d⟩, U⟩, W⟩, rfl, rfl, -⟩
  exact .inr ⟨d.answer, R.after hP hT hM S d U W _⟩

theorem stepRun_of (hR : RulesRenamed) (hP : PointsTrue) (hT : ResponseTrue) (hU : UsableStays) (hM : MarksStay) : StepRun := by
  intro Γ G J h H E C cap a s hid k S c u v p R _
  have fed (i : G.H) (n : ℕ) b y (e : (u.1.party i).sights[n]? = some (some (b, y))) :
      Fed C a s (v.1.number i) i hid (moved C hid) u.1 v.2.1.1 v.2.1.2 y.req y.plan := by
    have U := (R.party i).usable
    have ok := U.admits _ (List.mem_of_getElem? e) _ rfl
    obtain ⟨x, l, e⟩ := U.sights.2 n b y e
    have l := List.mem_of_getElem? l
    exact R.fed hP S (e ▸ (U.runs x l).1) (e ▸ (U.runs x l).2.1) (e ▸ U.filled x l) (e ▸ U.gated x l) ok
  rcases c with _ | c
  · exact p.elim
  cases c <;> try exact p.elim
  case run i r =>
    have o := own_congr ((R.party i).books.imp fun _ _ e => e.2.2.2.1) r
    have test := admits_local (R.party i)
    rcases e : own (u.1.party i).books r with _ | q
    · obtain ⟨kl, x, T, ⟨⟩⟩ := v
      simp only [left, right, under, host, clerk, e, o.trans e, Option.elim, lawWith_pure, PMF.pure_map]
      exact .pure (.inr ⟨rfl, R⟩)
    by_cases ok : Admits (u.1.party i).books q r.plan
    swap
    · obtain ⟨kl, x, T, ⟨⟩⟩ := v
      simp only [left, right, under, host, clerk, e, o.trans e, Option.elim, if_neg ok, if_neg (mt (test q _).1 ok), lawWith_pure,
        PMF.pure_map]
      exact .pure (.inr ⟨rfl, R⟩)
    · refine coupled_acts hP hT hU hM S R _ i (y := .start i q r.plan) (y' := .start i (onRun (v.1.number i) q) r.plan)
        (by simp only [host, e, Option.elim, if_pos ok]) (by simp only [clerk, o.trans e, Option.elim, if_pos ((test q _).2 ok)]; rfl)
        (acts_start hR S.runs _ (R.ready i) (R.views i) q _ (by simpa only [Party.mem, List.length_map] using own_lt e) fun m => ?_)
      have U := (R.party i).usable
      have w x (l : x ∈ q.attempts) := (U.items x).2.2.2 (m.2.2.2.2.2.2.2.2.1 x l)
      have g x (l : x ∈ q.gates) := (U.items x).2.2.1 fun e =>
        nomatch (m.2.2.2.2.2.2.2.2.2.1 x l).symm.trans e
      exact ⟨R.fed hP S w g m.2.2.2.2.1 m.2.2.2.2.2.2.1 ok, R.naming hP S w g _, R.first hP S w g _⟩
  case approved i n y =>
    exact coupled_acts hP hT hU hM S R _ i rfl rfl (acts_approved hR S.runs _ (R.ready i) (R.views i) (fed i) n y)
  case reply i n e y =>
    exact coupled_acts hP hT hU hM S R _ i rfl rfl (acts_reply hR S.runs _ (R.ready i) (R.views i) (fed i) n e y)
end ExactSeeds.SlotBatch.Joined.Proof
