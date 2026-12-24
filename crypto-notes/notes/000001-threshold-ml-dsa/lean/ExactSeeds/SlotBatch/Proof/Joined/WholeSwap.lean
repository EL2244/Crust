import ExactSeeds.SlotBatch.Proof.Joined.WholePlan
import ExactSeeds.SlotBatch.Proof.Joined.CountsPlay
/-! # The set-up inside the forger or below the parties -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call KCall Few)
open SeedEngine.Keyed (fetch)
open SeedEngine.Setup.Setting (Serves Top Wire Look Draw gate onNames wiredSimulator)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Y : S.Keyring} {C : Finset G.H} {P : SeedEngine.Setup.Setting}
  {T : Serves S.E Y.keying P} {F : P.Dg → Y.keying.Fn} {W : P.Wiring}

namespace Swapping
/-- The call runs the engine. -/
def runs : KCall Y.keying ⊕ P.Draw → Bool
  | .inl (.run _) => true
  | _ => false
def ranDown : (Wire W ⊕ P.Look) ⊕ SeedEngine.Setup.Setting.Down Y.keying P → Bool
  | .inr (.run ..) => true
  | _ => false
/-- The call is for the set-up, or it admits a run. -/
def Early : Above Y W → Prop
  | .inl _ | .inr (.admit ..) => True
  | _ => False
variable (Y T F W) in
/-- The code between the levels over the ideal step. -/
def stepped (c : Above Y W) (f : Front Y W) :=
  let up := call (R := Two (Two Wire.Ans Look.Ans) (SeedEngine.Setup.Setting.Down.Ans (K := Y.keying)))
  (gate T (fun c => up (.inl c)) (fun c => up (.inr c)) c f.gate).serve (onNames T F Wire.opens (wiredSimulator W) {S.E.plus}) f.step
theorem through_eq {Q : Type} {R : Q → Type} (e : (c : S.E.Call) → Prog Q R (Call.Ans S.E c)) (c : Above Y W) (f : Front Y W) :
    through Y T F W e c f =
      (fun y => (y.1.1.1, ⟨y.1.1.2, y.1.2, y.2⟩)) <$> (stepped Y T F W c f).serve (floor Y e) f.draws := rfl
theorem stepped_quiet {c : Above Y W} (hc : Early c) (f : Front Y W) : (stepped Y T F W c f).Calls runs 0 := by
  refine (Prog.Calls.serve (o := ranDown) (k := 1) (m := 0) (fun x s => ?_) ?_ _).mono le_rfl
  · rcases x with x | n | ⟨c, r⟩ | ⟨i, m, a, x⟩
    · exact .map ((Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun z => Prog.Calls.call_zero (o := runs) rfl _)
        (Prog.Calls.none _ _)).mono (Nat.zero_le _))
    · exact ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
    · simp only [onNames]
      split
      exacts [⟨Nat.zero_le _, fun _ => trivial⟩, trivial]
  · rcases c with (c | m | ⟨m, l, y⟩) | c | ⟨i, m⟩ | c
    · exact (Prog.Calls.call_zero rfl _).map
    · exact (Prog.Calls.call_zero rfl _).map
    · simp only [gate]
      split
      · refine .bind_le (a := 0) (b := 0) (.call_zero rfl 0) (fun a => ?_) le_rfl
        split
        · split
          exacts [trivial, (Prog.Calls.call_zero rfl _).map]
        · trivial
      · exact (Prog.Calls.call_zero rfl _).map
    · exact hc.elim
    · simp only [gate]
      refine .bind_le (a := 0) (b := 0) (.call_zero rfl 0) (fun a => ?_) le_rfl
      split
      · split
        exacts [(Prog.Calls.call_zero rfl _).map, trivial]
      · trivial
    · exact hc.elim
theorem floor_swap {α : Type} {X : Prog (KCall Y.keying ⊕ P.Draw) (Two (KCall.Ans Y.keying) (Draw.Ans P)) α} (hX : X.Calls runs 0)
    (d) (m) : (X.serve (floor Y naming) d).serve (Keys.parties C) m =
      (·, m) <$> X.serve (floor Y fun c => call (R := Down.Ans) (.inl c)) d := by
  induction X generalizing d with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hX b) d)
  | ask x k ih =>
    have e : runs x = false := by have := hX.1; cases h : runs x <;> simp_all
    have ih' r d := ih r (by simpa using hX.2 r) d
    rcases x with (c | known | ⟨a, x⟩) | z
    · cases e
    · refine congrArg (Prog.draw _) (funext fun spare => congrArg (Prog.ask _) (funext fun r => ?_))
      exact ih' r d
    · exact ih' none d
    · show ((fetch (Draw.law P) z d).bind _).serve _ m = _ <$> (fetch (Draw.law P) z d).bind _
      unfold fetch
      split
      · exact ih' _ d
      · exact congrArg (Prog.draw _) (funext fun v => ih' v _)
theorem through_swap {c : Above Y W} (hc : Early c) (f : Front Y W) (m) :
    (through Y T F W naming c f).serve (Keys.parties C) m =
      (·, m) <$> through Y T F W (fun c => call (R := Down.Ans) (.inl c)) c f := by
  rw [through_eq, through_eq, serve_map, floor_swap (stepped_quiet hc f), Functor.map_map, Functor.map_map]
theorem through_run {Q : Type} {R : Q → Type} (e : (c : S.E.Call) → Prog Q R (Call.Ans S.E c)) (c : S.E.Call) (f : Front Y W)
    (h₁ : ∀ t, c ≠ .fix t) (h₂ : ∀ i, c = .draw i → (f.gate.runs i).isSome) :
    through Y T F W e (.inr (.run c)) f = (·, f) <$> e c := by
  cases c with
  | fix t => exact absurd rfl (h₁ t)
  | draw i =>
    simp only [through, gate, if_pos (h₂ i rfl), serve_map, serve_call, onNames, Functor.map_map]
    show _ <$> (floor Y e _ _).bind _ = _
    simp only [floor, Prog.serve, ← Prog.bind_eq, ← Prog.pure_eq, bind_pure_comp, Functor.map_map]
  | _ =>
    simp only [through, gate, serve_map, serve_call, onNames, Functor.map_map]
    show _ <$> (floor Y e _ _).bind _ = _
    simp only [floor, Prog.serve, ← Prog.bind_eq, ← Prog.pure_eq, bind_pure_comp, Functor.map_map]

theorem call_swap (c : Acts S P W) (f : Front Y W) (m : S.Memory × Unit) :
    (inside Y T F W c f).serve (Keys.parties C) m =
      (fun r => ((r.1.1, r.2), r.1.2)) <$> (atop Y C W c m).serve (routed Y T F W) f := by
  have run (c : S.E.Call) (h₁ : ∀ t, c ≠ .fix t) (h₂ : ∀ i, c = .draw i → (f.gate.runs i).isSome) :
      routed Y T F W (.inl (.inr (.run c))) f = (·, f) <$> call (R := Down.Ans) (.inl c) := through_run _ c f h₁ h₂
  obtain ⟨m, ⟨⟩⟩ := m
  rcases c with (c | ⟨i, n⟩) | z | c
  · simp only [inside, atop, parties, serve_map, serve_call, routed, through_swap (c := .inl c) trivial, Functor.map_map]
  · simp only [inside, atop, parties, serve_map, serve_call, routed, through_swap (c := .inr (.admit _ n)) trivial, Functor.map_map]
  · simp only [inside, atop, parties, Keys.parties, host, serve_map, serve_call, run (.hash z) nofun nofun, Functor.map_map]
  · cases c with
    | fix t => rfl
    | draw i =>
      by_cases a : (f.gate.runs (S.holder i)).isSome
      · simp only [inside, if_pos a, atop, parties, Keys.parties, host, serve_map, serve_call,
          run (.draw _) nofun (fun j e => by cases e; exact a), Functor.map_map]
      · simp only [inside, if_neg a, atop, parties, host, serve_map, serve_call, routed, through, gate]
        rfl
    | start i x =>
      simp only [inside, atop, parties, Keys.parties, host, serve_map, serve_call, Functor.map_map]
      rw [run (.start ..) nofun nofun, Functor.map_map]
    | join i n y =>
      simp only [inside, atop, parties, Keys.parties, host, serve_map, serve_call]
      split
      · simp only [serve_map, serve_call, Functor.map_map]
        rw [run (.join ..) nofun nofun, Functor.map_map]
      · rfl
    | round i n y =>
      simp only [inside, atop, parties, Keys.parties, host, serve_map, serve_call]
      split
      · simp only [serve_map, serve_call, Functor.map_map]
        rw [run (.reply ..) nofun nofun, Functor.map_map]
      · rfl
    | verdict i n y =>
      simp only [inside, atop, parties, Keys.parties, host, serve_map, serve_call]
      split
      · simp only [serve_seq, serve_call, run (.verdict ..) nofun nofun, run (.result ..) nofun nofun, map_bind, bind_map_left]
        refine bind_congr fun _ => bind_congr fun o => ?_
        cases o <;> rfl
      · rfl
    | under kid x =>
      by_cases e : m.Takes C kid x
      · rcases x with z | x
        · simp only [inside, retold, atop, parties, Keys.parties, host, serve_map, serve_call, if_pos e]
          rfl
        · cases x
          case fix t s y =>
            simp only [inside, retold, atop, parties, Keys.parties, host, serve_map, serve_call, if_pos e,
              if_pos (show m.Takes C kid (.inr (.fix (told Y f.step.2 kid).1 (told Y f.step.2 kid).2 y)) from e)]
            rfl
          all_goals
            simp only [inside, retold, atop, parties, Keys.parties, host, serve_map, serve_call, if_pos e]
            rfl
      · rcases x with z | x
        · exact absurd trivial e
        · cases x
          case fix t s y =>
            simp only [inside, retold, atop, parties, Keys.parties, host, serve_map, serve_call, if_neg e,
              if_neg (show ¬ m.Takes C kid (.inr (.fix (told Y f.step.2 kid).1 (told Y f.step.2 kid).2 y)) from e)]
            rfl
          all_goals
            simp only [inside, retold, atop, parties, Keys.parties, host, serve_map, serve_call, if_neg e]
            rfl
theorem serve_swap {α : Type} (B : Prog (Acts S P W) (Acts.Ans W) α) (f : Front Y W) (m : S.Memory × Unit) :
    (B.serve (inside Y T F W) f).serve (Keys.parties C) m =
      (fun r => ((r.1.1, r.2), r.1.2)) <$> (B.serve (atop Y C W) m).serve (routed Y T F W) f := by
  induction B using Prog.induction_do generalizing f m with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind, ih]
  | hc x k ih => simp only [serve_seq, serve_call, call_swap, bind_map_left, map_bind, ih]
end Swapping

theorem swap : Swap := by
  intro Γ G S Y C P T F W B γ g z
  congr 1
  simp only [inner, outer, serve_seq, serve_sample, bind_map_left, serve_map, Swapping.serve_swap, Functor.map_map]

/-- The forger with the set-up inside makes a marked call only where the forger does, if no call that names streams is marked. -/
theorem inside_calls {o : S.Calls → Bool} (ho : ∀ t, o (.inr (.fix t)) = false)
    (hu : ∀ (kid : S.Kid) t s y t' s', o (.inr (.under kid (.inr (.fix t s y)))) = o (.inr (.under kid (.inr (.fix t' s' y)))))
    (c : Acts S P W) (f : Front Y W) : (inside Y T F W c f).Calls o (1 * (Acts.mark o c).toNat) := by
  have early (c : Above Y W) : (through Y T F W naming c f).Calls o 0 := by
    refine .map ((Prog.Calls.serve (o := fun _ => false) (k := 0) (m := 0) (fun x d => ?_) (Prog.Calls.none _ _) _).mono le_rfl)
    have nm (c : S.E.Call) : (naming c).Calls o 0 := by
      cases c
      case fix => exact (Prog.Calls.call_zero (ho _) _).map
      case hash => exact .sample _ _
      all_goals trivial
    rcases x with (c | known | ⟨a, x⟩) | z
    · cases c
      case fix => trivial
      all_goals exact (nm _).map
    · exact fun _ => (nm _).map
    · trivial
    · simp only [floor, fetch]
      split
      exacts [trivial, (Prog.Calls.sample _ _).map]
  rw [Nat.one_mul]
  rcases c with (c | ⟨i, n⟩) | z | c
  · exact early _
  · exact early _
  · exact (Prog.Calls.call _).map
  · cases c with
    | fix t => trivial
    | draw i => exact .ite (Prog.Calls.call _).map trivial
    | under kid x =>
      rcases x with z | x
      · exact (Prog.Calls.call _).map
      · cases x
        case fix t s y => exact (((Prog.Calls.call _).mono (le_of_eq (congrArg Bool.toNat (hu kid _ _ y t s)))).map :)
        all_goals exact (Prog.Calls.call _).map
    | _ => exact (Prog.Calls.call _).map
theorem inner_calls {o : S.Calls → Bool} (ho : ∀ t, o (.inr (.fix t)) = false)
    (hu : ∀ (kid : S.Kid) t s y t' s', o (.inr (.under kid (.inr (.fix t s y)))) = o (.inr (.under kid (.inr (.fix t' s' y)))))
    {B : S.Attacker W} {n : ℕ} (h : B.Calls (Acts.mark o) n) : (inner Y T F W B).Calls o n :=
  fun f => .map ((h.serve (inside_calls ho hu) f).mono (Nat.one_mul n).le)
theorem inner_few {β : Type} {g : (c : S.Calls) → S.Answers c → Option β} (o : S.Calls → Bool) (hg : ∀ c r, (g c r).isSome → o c)
    (ho : ∀ t, o (.inr (.fix t)) = false) (hd : ∀ i, o (.inr (.draw i)) = false)
    (hu : ∀ (kid : S.Kid) t s y, o (.inr (.under kid (.inr (.fix t s y)))) = false)
    {B : S.Attacker W} {n : ℕ} (h : Few (Acts.taken g) n B ∅) : Few g n (inner Y T F W B) ∅ := by
  refine fun f => few_map (few_serve (fun x s N k hk => ?_) h f)
  have less (r) : Few g n (k r) N := (hk r).mono subset_union_left le_rfl
  by_cases e : Acts.mark o x = true
  · rcases x with x | z | c
    · cases e
    · exact fun r => hk (r, s)
    · cases c with
      | fix t => exact absurd ((ho t).symm.trans e) nofun
      | draw i => exact absurd ((hd i).symm.trans e) nofun
      | under kid x =>
        rcases x with z | x
        · exact fun r => hk (r, s)
        · cases x
          case fix t s' y => exact absurd ((hu kid t s' y).symm.trans e) nofun
          all_goals exact fun r => hk (r, s)
      | _ => exact fun r => hk (r, s)
  · refine Few.bind (o := o) hg ((inside_calls ho (fun kid t s y t' s' => (hu ..).trans (hu ..).symm) x s).mono ?_) less
    rw [Bool.not_eq_true] at e
    rw [e]; rfl
/-- The tables that the forger names under keys come from streams. -/
theorem inner_tight (B : S.Attacker W) : (inner Y T F W B).Calls (atKeys (loose Y)) 0 := by
  refine fun f => .map ((Prog.Calls.serve (o := fun _ => false) (k := 0) (m := 0) (fun c f => ?_) (Prog.Calls.none _ _) f).mono le_rfl)
  rcases c with c | z | c
  · exact (inside_calls (o := fun c => decide (∀ t, c ≠ .inr (.fix t))) (by simp) (by simp) (.inl c) f).of_le
      (by rintro (z | c) h; · cases h
          · cases c <;> first | cases h | simp)
  · exact (Prog.Calls.call_zero rfl _).map
  · cases c with
    | fix t => trivial
    | draw i => exact .ite (Prog.Calls.call_zero rfl _).map trivial
    | under kid x =>
      rcases x with z | x
      · exact (Prog.Calls.call_zero rfl _).map
      · cases x
        case fix t s y =>
          have q : atKeys (loose Y) (.inr (.under kid (.inr (.fix (told Y f.step.2 kid).1 (told Y f.step.2 kid).2 y)))) = false :=
            decide_eq_false (p := ¬ ∃ _, _) fun h => h ⟨fun u =>
              f.step.2.at (Classical.arbitrary _) (.inr (Y.name kid (.inl u), ⟨kid, .inl u⟩)), rfl⟩
          exact (Prog.Calls.call_zero q _).map
        all_goals exact (Prog.Calls.call_zero rfl _).map
    | _ => exact (Prog.Calls.call_zero rfl _).map
theorem innerKeeps : InnerKeeps := by
  intro Γ G S Y P T F W B m n q K
  refine ⟨inner_calls ?_ ?_ K.keyHashes, inner_calls ?_ ?_ K.keySteps, inner_calls ?_ ?_ K.keySalts, inner_calls ?_ ?_ K.keyTests,
    inner_few (fun | .inr (.start ..) => true | _ => false) ?_ ?_ ?_ ?_ K.keyNames, inner_calls ?_ ?_ K.batchHashes,
    inner_calls ?_ ?_ K.batchSteps, inner_calls ?_ ?_ K.salts, inner_calls ?_ ?_ K.batchTests,
    inner_few (onKeys fun | .inr (.start ..) => true | _ => false) ?_ ?_ ?_ ?_ K.names, inner_calls ?_ ?_ K.hashes,
    inner_calls ?_ ?_ K.steps, inner_calls ?_ ?_ K.tests, inner_calls ?_ ?_ K.approvals⟩
  all_goals first
    | (intros; rfl)
    | skip
  · rintro (z | c) r h
    · cases h
    · cases c <;> first | rfl | cases h
  · rintro (z | c) r h
    · cases h
    · cases c
      case under kid x =>
        rcases r with _ | r
        · cases h
        · rcases x with z | x
          · cases h
          · cases x <;> first | rfl | cases h
      all_goals cases h
end ExactSeeds.SlotBatch.Joined.Proof.Whole
