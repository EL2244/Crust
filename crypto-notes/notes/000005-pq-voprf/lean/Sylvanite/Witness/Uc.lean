import Sylvanite.Proof.Math.Uc.Compose
import Sylvanite.Proof.Math.Uc.MeaningWrong
import Sylvanite.Proof.Math.Uc.MeaningOneMore
/-!
Weakened schemes do not realise the functionality, whatever the simulator: a cheap environment has
an advantage close to the probability that the honest calls succeed, which is one for `toy`.
-/
open ENNReal
namespace Sylvanite.Final.Uc.Witness
open Model
open Sylvanite.Comp hiding pure
variable {Q O : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}
  {free : Q → Prop}

def ask (q : Call free) : Env M free Leak (q.Ans R Leak) := call (RG := Call.Ans R Leak) q

/-- A scheme in which every call succeeds. -/
noncomputable def toy (Q : Type) (R : Q → Type) : Scheme Q R Unit where
  SK := Unit
  CK := Unit
  St := Unit
  nOut := 1
  out := PMF.pure []
  seed := PMF.pure []
  master := PMF.pure []
  derive _ _ := pure []
  keyGen _ := pure ((), some ((), []))
  secret _ := []
  ref _ := []
  blindEval _ _ _ := pure ((), some [])
  evaluate _ _ _ := pure ((), some [])
  verify _ _ _ y := pure ((), y = [])
  upkeep _ := pure ((), some [])
  reqId := id
  validate _ _ := pure ((), some ())
  shorten _ := pure none
  stored _ _ := pure ((), none)
  cref _ := []
  blind _ _ _ := pure ((), some ([], ()))
  finalize _ _ := pure (((), some [[]]), ())
  fn _ _ _ _ := pure (some [])

theorem lift_of_false {σ β : Type} {p : PMF (Bool × σ)} {p' : PMF β} {P : β → Prop}
    (h : ∀ a ∈ p.support, a.1 = false) : Lift (fun a b => a.1 = true → P b) 0 p p' :=
  Lift.of_forall fun a ha _ _ e => by simp [h a ha] at e

/-! ### An output that does not depend on the key -/

/-- The output is the empty string. -/
def keyless : Scheme Q R Leak :=
  { S with
    evaluate := fun k t x => (fun o => (o.1, some [])) <$> S.evaluate k t x
    verify := fun k t x y => (fun o => (o.1, y = [])) <$> S.verify k t x y }

/-- One key and one check. -/
def guess : Env M free Leak Unit := do
  let _ ← ask (.key none)
  let _ ← ask (.check 0 [] [] [])
  pure ()

theorem guess_checks : Calls (guess (M := M) (free := free) (Leak := Leak)) Call.wCheck 1 :=
  (Calls.call _ _).bind fun _ => (Calls.call _ _).bind fun _ => .pure _ _ 0

/-- KeyGen succeeds. -/
noncomputable def madeKey : Comp Q R Bool := (·.2.isSome) <$> (coin S.seed >>= S.keyGen)

theorem keyless_real (v lim) : M.run (hon (madeKey S)) true ≤
    Pr (real (keyless S) lim (notes (keyless S) v lim (guess (M := M) (free := free))))
      (·.excess = true) := by
  rw [← pr_true_eq]
  refine Lift.pr_le (ε := 0) (Φ := fun a b => a = true → b.excess = true) (run_lift_of fun t => ?_)
    (fun _ _ h e => h e) |>.trans_eq (add_zero _)
  simp only [notes, guess, ask, bind_pure_comp, wrap_bind, wrap_map, wrap_call, serve_bind, serve_map,
    serve_call, parties, Scheme.servers, Scheme.newSeed, madeKey, hon_map, hon_bind, map_bind,
    bind_assoc, bind_map_left, Functor.map_map, run_bind, run_map]
  refine Lift.bind_same _ fun o _ => ?_
  refine Lift.bind_same (k := fun a => PMF.pure _) _ fun ⟨⟨l, k⟩, t⟩ _ => ?_
  rcases k with _ | ⟨sk, pk⟩
  · exact lift_of_false (by simp)
  refine Lift.of_forall fun _ _ b hb _ => ?_
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
  have e : a.1.1.2 = true := by
    change a ∈ (Comp.run M.step (hon (_ <$> _ <$> _ <$> S.verify sk [] [] [])) t).support at ha
    simp only [hon_map, run_map, PMF.mem_support_map_iff] at ha
    obtain ⟨_, ⟨_, ⟨_, -, rfl⟩, rfl⟩, rfl⟩ := ha
    rfl
  simp [note, Notes.audit, e]

/-! ### A client that accepts every response -/

/-- Finalize returns the response. -/
abbrev unchecked (l : Leak) : Scheme Q R Leak :=
  { S with finalize := fun st r => pure ((l, some [r]), st) }

/-- Two sessions on the same inputs get different responses. -/
def twice (pk t : Bytes) (xs : List Bytes) : Env M free Leak Unit := do
  let _ ← ask (.cli (.load (.full pk none)))
  let _ ← ask (.cli (.start 0 t xs))
  let _ ← ask (.cli (.start 0 t xs))
  let _ ← ask (.cli (.finish 0 [0]))
  let _ ← ask (.cli (.finish 1 [1]))
  pure ()

/-- The key is accepted and Blind succeeds twice. -/
def started (pk t : Bytes) (xs : List Bytes) : Comp Q R Bool := do
  let (_, some ck) ← S.validate pk none | pure false
  let a ← S.blind ck t xs
  let b ← S.blind ck t xs
  pure (a.2.isSome && b.2.isSome)

section steps
variable (l : Leak) (s : S.Clients)
theorem load_eq (pk) : (unchecked S l).clients ⊤ (.load (.full pk none)) {} =
    (fun o => (([o.1], o.2.map S.cref),
      { keys := [o.2], valid := o.2.toList.map fun k => (S.cref k, pk) })) <$> S.validate pk none := rfl
theorem start_eq (t xs ck) (h : s.keys[0]? = some (some ck)) :
    (unchecked S l).clients ⊤ (.start 0 t xs) s = (fun o => (([o.1], o.2.map Prod.fst),
      { s with sessions := s.sessions ++ [o.2.map fun o => ((S.cref ck, t, xs), o.2)] })) <$>
      S.blind ck t xs := by
  simp only [Scheme.clients, h]; rfl
theorem finish_eq (j r a) (h : s.sessions[j]? = some (some a)) :
    ∃ s' : S.Clients, (unchecked S l).clients ⊤ (.finish j r) s = .pure (([l], some [r]), s') ∧
      s'.sessions = s.sessions.set j (some a) := by
  simp only [Scheme.clients, h]
  exact ⟨_, if_neg (by simp), rfl⟩
end steps

theorem unchecked_real (l pk tag x xs) : M.run (hon (started S pk tag (x :: xs))) true ≤
    Pr (real (unchecked S l) ⊤ (notes (unchecked S l) true ⊤
      (twice (M := M) (free := free) pk tag (x :: xs)))) (·.wrong = true) := by
  rw [← pr_true_eq]
  refine Lift.pr_le (ε := 0) (Φ := fun a b => a = true → b.wrong = true) (run_lift_of fun t => ?_)
    (fun _ _ h e => h e) |>.trans_eq (add_zero _)
  simp only [notes, twice, ask, bind_pure_comp, wrap_bind, wrap_map, wrap_call, serve_bind, serve_map,
    serve_call, parties, started, hon_map, hon_bind, map_bind,
    bind_map_left, Functor.map_map, run_bind]
  erw [load_eq]
  simp only [hon_map, run_map, PMF.bind_map, Function.comp_def]
  refine Lift.bind_same _ fun ⟨⟨l₀, k⟩, t⟩ _ => ?_
  rcases k with _ | ck
  · exact lift_of_false (by simp)
  dsimp only
  erw [start_eq S l _ _ _ ck rfl]
  simp only [hon_map, hon_bind, run_bind, run_map, PMF.bind_map, Function.comp_def]
  refine Lift.bind_same _ fun ⟨⟨l₁, a⟩, t⟩ _ => ?_
  dsimp only
  erw [start_eq S l _ _ _ ck rfl]
  simp only [hon_map, run_map, PMF.bind_map, Function.comp_def]
  refine Lift.bind_same (k := fun a => PMF.pure _) _ fun ⟨⟨l₂, b⟩, t⟩ _ => ?_
  rcases a with _ | a
  · exact lift_of_false (by simp)
  rcases b with _ | b
  · exact lift_of_false (by simp)
  dsimp only
  obtain ⟨s₁, e₁, h₁⟩ := finish_eq S l
    { keys := [some ck], valid := [(S.cref ck, pk)], sessions := [some ((S.cref ck, tag, x :: xs), a.2),
      some ((S.cref ck, tag, x :: xs), b.2)] } 0 [0] _ rfl
  obtain ⟨s₂, e₂, -⟩ := finish_eq S l s₁ 1 [1] _ (by rw [h₁]; rfl)
  erw [e₁]
  simp only [hon_pure, run_pure, PMF.pure_bind]
  erw [e₂]
  simp only [hon_pure, run_pure, PMF.pure_map]
  refine Lift.pure fun _ => ?_
  simp [note, noteFinish, Notes.record, Fn.owner]

/-! ### A request that contains the inputs -/

abbrev leaky : Scheme Q R Leak :=
  { S with blind := fun k t xs =>
      (fun o => (o.1, o.2.map fun r => (xs.flatten ++ r.1, r.2))) <$> S.blind k t xs }

/-- One session on `xs`; does its request begin with `ys`? -/
def look (pk t : Bytes) (ys xs : List Bytes) : Env M free Leak Bool := do
  let _ ← ask (.cli (.load (.full pk none)))
  let r ← ask (.cli (.start 0 t xs))
  pure (r.2.any (ys.flatten <+: ·))

/-- The key is accepted and Blind succeeds. -/
def startedOnce (pk t : Bytes) (xs : List Bytes) : Comp Q R Bool := do
  let (_, some ck) ← S.validate pk none | pure false
  (·.2.isSome) <$> S.blind ck t xs

theorem leaky_run (lim pk t ys xs) : real (leaky S) lim (look (M := M) (free := free) pk t ys xs) =
    M.run (hon (do
      let (_, some ck) ← S.validate pk none | pure false
      (·.2.any fun r => ys.flatten <+: xs.flatten ++ r.1) <$> S.blind ck t xs)) := by
  simp only [real, look, ask, bind_pure_comp, serve_bind, serve_map, serve_call, parties, hon_map,
    hon_bind, map_bind, bind_map_left, Functor.map_map, Scheme.clients]
  congr 2; funext ⟨l, k⟩
  rcases k with _ | ck
  · rfl
  · simp only [List.nil_append, List.getElem?_cons_zero, hon_map, Functor.map_map]
    congr 1; funext ⟨_, o⟩; cases o <;> rfl

theorem leaky_same (lim pk t xs) : real (leaky S) lim (look (M := M) (free := free) pk t xs xs) =
    M.run (hon (startedOnce S pk t xs)) := by
  rw [leaky_run]; congr 3; funext ⟨l, k⟩
  rcases k with _ | ck
  · rfl
  · dsimp only; congr 1; funext ⟨_, o⟩; cases o <;> simp

theorem leaky_other (lim pk t) {ys xs} (h : SameLengths xs ys) (hne : xs.flatten ≠ ys.flatten) :
    real (leaky S) lim (look (M := M) (free := free) pk t ys xs) true = 0 := by
  have e : ∀ r, ¬ ys.flatten <+: xs.flatten ++ r := fun r ⟨u, hu⟩ =>
    hne (List.append_inj_left hu (by simp only [List.length_flatten]; rw [h])).symm
  rw [leaky_run, ← pr_true_eq]
  refine le_zero_iff.1 ((Lift.pr_le (ε := 0) (p' := M.run (.pure ())) (E' := fun _ => False)
    (Φ := fun a _ => a = true → False) (run_lift_of fun s => lift_of_false ?_)
    fun _ _ h e => h e).trans (by simp [Pr]))
  simp only [e, decide_false, hon_bind, run_bind, PMF.mem_support_bind_iff]
  rintro a ⟨⟨⟨l, _ | ck⟩, s⟩, -, ha⟩
  · simp at ha; simp [ha]
  · simp only [hon_map, run_map, PMF.mem_support_map_iff] at ha
    obtain ⟨⟨⟨_, o⟩, _⟩, -, rfl⟩ := ha
    cases o <;> rfl

theorem ideal_look {W : World Q R O} (X : Simulator M W Leak) (v lim pk t ys) {xs xs'}
    (h : SameLengths xs xs') : ideal S X v lim (look (free := free) pk t ys xs) =
      ideal S X v lim (look (free := free) pk t ys xs') := by
  have hl : xs.length = xs'.length := by simpa using congrArg List.length h
  simp only [ideal_eq, look, ask, call, bind_pure_comp, sim_bind, sim_map, sim_ask, idealStep,
    map_bind, Functor.map_map]
  congr 2; funext ⟨_, s, f⟩
  simp only [functionality]
  split
  · rfl
  · simp only [hl, map_bind, map_pure]
    exact congrArg (fun n => sim X (.inr (.start f.sessions.length 0 t n)) (s, f) >>= _) h

/-! ### The witnesses -/

/-- Without a limit on errors. -/
theorem unchecked_fails {W : World Q R O} {ok} (hW : W.M.Pointwise ok) (X : Simulator M W Leak)
    (l pk tag x xs) : M.run (hon (started S pk tag (x :: xs))) true ≤ ucAdv (unchecked S l) X true ⊤
      (Notes.wrong <$> notes (unchecked S l) true ⊤ (twice (free := free) pk tag (x :: xs))) :=
  (unchecked_real S l pk tag x xs).trans <| (pr_real_le (X := X) (v := true) _ _).trans_eq <| by
    rw [ideal_wrong hW, zero_add]

theorem leaky_fails {W : World Q R O} (X : Simulator M W Leak) (v lim pk t) {ys xs}
    (h : SameLengths xs ys) (hne : xs.flatten ≠ ys.flatten) :
    M.run (hon (startedOnce S pk t ys)) true ≤
      ucAdv (leaky S) X v lim (look (free := free) pk t ys ys) +
      ucAdv (leaky S) X v lim (look (free := free) pk t ys xs) := by
  rw [← leaky_same S lim (free := free)]
  refine (le_add_adv _ (ideal (leaky S) X v lim (look (free := free) pk t ys ys))).trans ?_
  rw [add_comm]; gcongr
  · exact le_rfl
  rw [← ideal_look _ X v lim pk t ys h]
  refine (le_add_adv _ (real (leaky S) lim (look (M := M) (free := free) pk t ys xs))).trans_eq ?_
  rw [leaky_other S lim pk t h hne (free := free), zero_add, adv_comm]; rfl

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [Fintype O] [Nonempty O]
  {bytes : O → Bytes}

theorem keyless_fails (hb : Function.Injective bytes) (X : Simulator M (World.rom Q R bytes) Leak)
    (v lim) : M.run (hon (madeKey S)) true ≤ ucAdv (keyless S) X v lim
      (Notes.excess <$> notes (keyless S) v lim (guess (free := free))) + 1 / Fintype.card O :=
  (keyless_real S v lim).trans <| (pr_real_le (X := X) (v := v) _ _).trans <| by
    rw [add_comm]; gcongr
    exact_mod_cast ideal_excess _ v lim X hb guess_checks

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
/-- For `toy` the three left-hand sides are one. -/
theorem toy_succeeds (pk t xs) : M.run (hon (madeKey (toy Q R))) true = 1 ∧
    M.run (hon (started (toy Q R) pk t xs)) true = 1 ∧
    M.run (hon (startedOnce (toy Q R) pk t xs)) true = 1 := by
  have e : M.run (.pure true) true = 1 := by simp
  refine ⟨?_, e, e⟩
  exact (congrFun (congrArg DFunLike.coe ((run_coin_bind (M := M) (PMF.pure []) fun _ => .pure true).trans
    (PMF.pure_bind ..))) true).trans e

end Sylvanite.Final.Uc.Witness
