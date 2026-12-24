import Graupel.Witness.Builds.Value.Claims
/-! # Graupel: a collision on the encryptions of v is rare under a random table -/
open Graupel.Proof
noncomputable section
namespace Graupel.Builds.Value
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live Graupel.Luck.Some
open Graupel.Reuse (random_mono fixed_mono)
open scoped ENNReal
set_option maxRecDepth 100000
set_option exponentiation.threshold 1024
variable {E : Evaluator} {α : Type} {g : (z : Oracle) → z.Ans} {msg : Bytes}
section
variable (F F' : Primitives E)
def carry2 : (x : Move (scheme F 2 4)) → Player F' 2 4 x.Reply
  | .oracle z => call (Move.oracle (S := scheme F' 2 4) z)
  | .step i r x => call (Move.step (S := scheme F' 2 4) i r x)
  | .corrupt _ => pure none
  | .ideal _ x => x.elim
theorem asks2 (p : Prog Oracle Oracle.Ans α) : (asks F 2 4 p).via (carry2 F F') = asks F' 2 4 p :=
  (Text.via_twice ..).trans (congrArg p.via (funext fun _ => Proof.Sign.Table.via_call ..))
theorem code2 {p : Code E α} (h : Only (fun x => ∃ z, x = .oracle z) p) :
    (asks F 2 4 (p.via (primitives F fun _ => 0))).via (carry2 F F') = asks F' 2 4 (p.via (primitives F' fun _ => 0)) := by
  rw [asks2, h.via_eq (f' := primitives F' fun _ => 0) fun x hx => ?_]
  obtain ⟨z, rfl⟩ := hx; rfl
theorem round2 (run x) (l : List Party) : (Control.round F 2 4 run x l).via (carry2 F F') = Control.round F' 2 4 run x l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have one : (call (Move.step (S := scheme F 2 4) j run x) : Player F 2 4 _).via (carry2 F F') =
        call (Move.step (S := scheme F' 2 4) j run x) := Proof.Sign.Table.via_call ..
    rw [Control.round, Control.round, Hop.via_bind, one]
    refine congrArg _ (funext fun y => ?_)
    rw [Hop.via_bind, ih]
    rfl
theorem prepare2 (t) : (prepare F 2 4 t).via (carry2 F F') = prepare F' 2 4 t := by
  simp only [prepare, Hop.via_bind, round2, Hop.via_pure]
theorem requested2 (pk t I msg l) : (requested F 2 4 pk t I msg l).via (carry2 F F') = requested F' 2 4 pk t I msg l := by
  simp only [requested, Hop.via_bind, Hop.via_map, prepare2, round2]
theorem opening2 (pk) : (opening F pk msg).via (carry2 F F') = opening F' pk msg := by
  have ora (z : Oracle) : ∃ z', Call.oracle (E := E) z = .oracle z' := ⟨z, rfl⟩
  unfold opening
  dsimp only
  rw [Hop.via_bind, requested2]
  refine congrArg _ (funext fun ⟨⟨rid, x⟩, r⟩ => ?_)
  dsimp only
  rw [Hop.via_bind, code2 F F' (only_each fun _ => only_each fun _ => only_unmask ora ..)]
  refine congrArg _ (funext fun o => ?_)
  rw [Hop.via_bind, code2 F F' (only_digest ora ..)]
  refine congrArg _ (funext fun μ => ?_)
  rw [Hop.via_map, code2 F F' (only_each fun a => ?_)]
  refine (only_openAll (fun _ _ => only_oracle ora _) ..).bind fun y => ?_
  cases y; exacts [trivial, only_pick ora ..]
def sameEv : Threshold.Event (scheme F 2 4) → Threshold.Event (scheme F' 2 4)
  | .step i r x o n => .step i r x o n
  | .corrupt i => .corrupt i
def lg (w : Log (scheme F 2 4)) : Log (scheme F' 2 4) := ⟨w.pub, w.events.map (sameEv F F')⟩
def carried2 (w : Conf F 2 4) : Conf F' 2 4 := ⟨lg F F' w.log, w.state, ()⟩
theorem lg_step (w : Log (scheme F 2 4)) (i r x o n) : .step i r x o n ∈ (lg F F' w).events ↔ .step i r x o n ∈ w.events := by
  rw [lg, List.mem_map]
  refine ⟨?_, fun m => ⟨_, m, rfl⟩⟩
  rintro ⟨e, m, he⟩
  cases e <;> cases he; exact m
theorem lg_started (w : Log (scheme F 2 4)) (i r c) : (lg F F' w).Started i r c ↔ w.Started i r c :=
  exists_congr fun _ => exists_congr fun _ => lg_step ..
theorem lg_corrupt (w : Log (scheme F 2 4)) (i) : (lg F F' w).Corrupt i ↔ w.Corrupt i := by
  rw [Log.Corrupt, Log.Corrupt, lg, List.mem_map]
  refine ⟨?_, fun m => ⟨_, m, rfl⟩⟩
  rintro ⟨e, m, he⟩
  cases e <;> cases he; exact m
theorem lg_blocks (w : Log (scheme F 2 4)) : Graupel.blocks F' 2 4 (lg F F' w) = Graupel.blocks F 2 4 w := by
  rw [Graupel.blocks, Graupel.blocks, lg, List.map_map]
  refine congrArg _ (List.map_congr_left fun e _ => ?_)
  rcases e with ⟨_, _, (_ | _ | _ | _ | _ | _) | _, _, _⟩ | _ <;> rfl
theorem lg_attempts (w : Log (scheme F 2 4)) : Graupel.attempts F' 2 4 (lg F F' w) = Graupel.attempts F 2 4 w := by
  simp only [Graupel.attempts, lg_started]
theorem allowed2 (w : Conf F 2 4) (i n x) : Out.Allowed F' 2 4 (carried2 F F' w) i n x ↔ Out.Allowed F 2 4 w i n x := by
  have b := lg_blocks F F' (w.log.add (.step i n x Output.refused []))
  have c := lg_attempts F F' (w.log.add (.step i n x Output.refused []))
  refine and_congr (not_congr (lg_corrupt ..)) (and_congr ?_ (by simp only [carried2, lg_started]))
  show _ ≤ _ ∧ _ ≤ _ ↔ _ ≤ _ ∧ _ ≤ _
  rw [← b, ← c]
  rfl
end
/-- The call is no hash of a ciphertext. -/
def NoCt : Call E → Prop | .hash (.ciphertext _) => False | _ => True
theorem no_coins (p σ u x) : Only NoCt (coins (E := E) p σ u x) := only_call trivial
theorem no_commit (p S σ rid a b) : Only NoCt (commitW (E := E) p S σ rid a b) :=
  (no_coins ..).bind fun _ => (no_coins ..).bind fun _ =>
    Only.bind (only_each fun _ => by split_ifs; exacts [only_call trivial, trivial]).map fun _ =>
      (no_coins ..).bind fun _ => (only_call trivial).bind fun _ => trivial
theorem no_gated (p S view o) : Only NoCt (gated (E := E) p S view o) := by
  unfold gated; dsimp only
  refine Only.bind (only_forEach fun _ _ => only_call ?_) fun _ => ?_
  · trivial
  refine Only.bind (only_forEach fun _ _ => only_call ?_) fun _ => ?_
  · trivial
  exact Only.map (only_forEach fun _ _ => Only.map (only_call trivial))
theorem no_hash' (x : HashInput E) (h : NoCt (.hash x)) : Only NoCt (hash (E := E) x) := only_call h
theorem no_step (s : State E) (r x) (early : Before True x) : Only NoCt (step s r x) := by
  have cond {α : Type} {c : Prop} {_ : Decidable c} {a b : Code E α} (u : Only NoCt a) (u' : Only NoCt b) :
      Only NoCt (ite c a b) := by split_ifs <;> assumption
  unfold step
  dsimp only
  split
  all_goals first | exact False.elim early | skip
  all_goals repeat' first
    | with_reducible refine cond ?_ ?_
    | with_reducible refine Only.bind ?_ fun _ => ?_
    | with_reducible refine Only.map ?_
    | with_reducible refine only_forEach fun _ _ => ?_
    | with_reducible refine only_each fun _ => ?_
    | with_reducible refine only_mapM (fun _ => ?_) _
    | with_reducible refine only_openAll (fun _ _ => ?_) ..
    | with_reducible refine no_hash' _ ?_
    | with_reducible exact no_coins ..
    | with_reducible exact no_gated ..
    | with_reducible exact no_commit ..
    | exact only_digest (fun _ => trivial) ..
    | split
    | exact trivial
    | exact fun _ => trivial
    | exact only_call trivial
variable {F : Primitives E}
theorem no_moved {i n x} (early : Soon F True (.step i n x)) (s : State E) : Only NoCt (Out.moved s n x) := by
  unfold Out.moved
  cases e : input s.secrets x
  exacts [trivial, no_step _ _ _ (early _ _ e)]
variable (F) in
abbrev tab (t : Ciphertext → Digest) : Primitives E := ⟨tabled F.hash t, F.prf⟩
theorem tab_same (t keys x) (h : NoCt x) : primitives F keys x = primitives (tab F t) keys x := by
  rcases x with _ | x | _
  · rfl
  · cases x <;> first | rfl | exact h.elim
  · rfl
variable (t : Ciphertext → Digest)
theorem answer2 (x : Move (scheme F 2 4)) (early : Soon F True x) (w) :
    (carry2 F (tab F t) x).serve (model (tab F t) 2 4).answer (carried2 F (tab F t) w) =
      (fun r => (r.1, carried2 F (tab F t) r.2)) <$> (model F 2 4).answer x w := by
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · rfl
  · have ok := allowed2 F (tab F t) w i n x
    have one : carry2 F (tab F t) (.step i n x) = call (Move.step (S := scheme (tab F t) 2 4) i n x) := rfl
    erw [one, Common.serve_call, answer_step, answer_step]
    by_cases al : Out.Allowed F 2 4 w i n x
    swap; · rw [if_neg al, if_neg (mt ok.1 al)]; rfl
    rw [if_pos al, if_pos (ok.2 al), (no_moved early (w.state i)).via_eq (tab_same t _)]
    refine Eq.symm ((Text.then_map ..).trans (bind_congr fun _ => (Text.map_twice ..).trans ?_))
    rfl
  · exact early.elim
  · exact x.elim
theorem serve2 {p : Player F 2 4 α} (early : Moves (Soon F True) p) (w) :
    (p.via (carry2 F (tab F t))).serve (model (tab F t) 2 4).answer (carried2 F (tab F t) w) =
      (fun r => (r.1, carried2 F (tab F t) r.2)) <$> p.serve (model F 2 4).answer w := by
  rw [Text.serve_via]
  induction p generalizing w with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b (early b) w)
  | ask x k ih =>
    refine (congrArg (Prog.bind · _) (answer2 t x early.1 w)).trans ((Law.map_bind ..).trans
      (Eq.trans ?_ (Law.bind_assoc ((model F 2 4).answer x w) ..).symm))
    exact congrArg _ (funext fun y => ih y.1 (early.2 y.1) y.2)
variable (F) in
def under2 (y : Point F Seen) : Point (tab F t) Seen := (y.1, y.2.1, carried2 F (tab F t) y.2.2)
theorem front2 : front (tab F t) msg = under2 F t <$> front F msg := by
  unfold front dealThen under2
  iterate 3 (rw [Text.then_map]; refine bind_congr fun _ => ?_)
  rename_i κ a K
  have start : (dealtBy (tab F t) 2 4 κ a K).start (tab F t) {3} = carried2 F (tab F t) ((dealtBy F 2 4 κ a K).start F {3}) := by
    simp only [carried2, lg, Dealt.start, List.map_map]
    rfl
  dsimp only
  rw [start, ← opening2 F (tab F t), serve2 t (soon_opening _), Text.map_twice, Text.map_twice]
  rfl
theorem one_pair {x x' : Ciphertext} (ne : x ≠ x') :
    (unif (Ciphertext → Digest)).toOuterMeasure {t | t x = t x'} = 1 / 2 ^ 512 := by
  let f : (Ciphertext → Digest) →+ Digest := .mk' (fun t => t x - t x') fun u v => add_sub_add_comm ..
  have onto : Surjective f := fun d => ⟨fun y => if y = x then d else 0, by simp [f, ne.symm]⟩
  have one : (unif Digest).toOuterMeasure {0} = 1 / 2 ^ 512 := by
    rw [PMF.toOuterMeasure_apply_singleton]
    simp only [unif, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin]
    norm_num
  rw [← one, ← map_unif_onto f onto, PMF.toOuterMeasure_map_apply]
  exact congrArg _ (Set.ext fun t => sub_eq_zero.symm)
/-- For each evaluator, PRF and rest of the hash, a uniform table on ciphertexts collides with chance 56 / 2 ^ 512 at most. -/
theorem rare_at : (Env.random Oracle.dist).Pr (sample (unif (Ciphertext → Digest)) >>= fun t =>
    game (tab F t) (Collision (tab F t)) msg) ≤ 56 / 2 ^ 512 := by
  let tl (y : Point F Seen) : Prog Oracle Oracle.Ans Prop :=
    sample (unif (Ciphertext → Digest)) >>= fun t => tail (tab F t) (Collision (tab F t)) (under2 F t y)
  have swap g : fixed g (sample (unif (Ciphertext → Digest)) >>= fun t => game (tab F t) (Collision (tab F t)) msg) =
      fixed g (front F msg >>= tl) := by
    simp only [game_eq, front2, Text.map_then, Hop.fixed_bind, tl, Text.fixed_sample]
    exact PMF.bind_comm ..
  refine (random_mono fun g => (congrArg (· True) (swap g)).le).trans ?_
  have all g : Sure g (front F msg) fun y => ∀ t, After (tab F t) g msg (under2 F t y) :=
    sure_forall fun t => sure_map.1 (front2 (F := F) t ▸ sure_front)
  refine (random_most (p' := front F msg >>= fun _ => pure False) (b := 56 / 2 ^ 512) (by positivity) fun g =>
    fixed_most ((all g).mono fun y after => le_add_right ?_)).trans_eq
      (by rw [chance_zero (p := front F msg >>= fun _ => pure False) _ fun _ => sure_skip fun _ => id, add_zero])
  let c (j : Party) (a : Attempt) : Option Ciphertext := (liveAt (y.2.2.state j) y.2.1.2 a).map fun k =>
    E.valueAt (y.2.2.state j : State E).secrets.id (y.2.2.state j : State E).secrets.table k.1.block a.position k.2.2
  let S (a : Attempt) : Set (Ciphertext → Digest) := {t | ∃ ct ∈ c 0 a, ∃ ct' ∈ c 1 a, ct ≠ ct' ∧ t ct = t ct'}
  refine (fixed_draw (P := fun t => ∃ a, t ∈ S a) _ fun t => (sure_tail (after t) _).mono fun _ ⟨s, ended, e⟩ v => ?_).trans ?_
  swap
  · obtain ⟨a, ct, zero, ct', one, ne, same⟩ := e.1 v
    exact ⟨a, ct, ((ended 0 first).2 a).symm.trans zero, ct', ((ended 1 second).2 a).symm.trans one, ne, same⟩
  have each a : (unif (Ciphertext → Digest)).toOuterMeasure (S a) ≤ 1 / 2 ^ 512 := by
    by_cases u : (S a).Nonempty
    · obtain ⟨_, ct, zero, ct', one, ne, -⟩ := u
      refine (MeasureTheory.measure_mono ?_).trans_eq (one_pair ne)
      rintro t ⟨x, z, x', o, -, same⟩
      rw [Option.mem_unique z zero, Option.mem_unique o one] at same
      exact same
    · rw [Set.not_nonempty_iff_eq_empty.1 u]; simp
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  refine (MeasureTheory.measure_mono (t := ⋃ a, S a) fun t m => Set.mem_iUnion.2 (of_eq_true m)).trans
    ((MeasureTheory.measure_iUnion_fintype_le _ _).trans ((sum_le_sum fun a _ => each a).trans_eq ?_))
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  rfl
theorem rare : Rare := fun _ F msg => rare_at (F := F) (msg := msg)
end Graupel.Builds.Value
