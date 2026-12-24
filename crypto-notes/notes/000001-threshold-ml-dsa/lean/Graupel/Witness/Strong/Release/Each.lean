import Graupel.Witness.Strong.Release.EachSpec
import Graupel.Witness.Strong.Release.Points
/-! # Graupel: the record decides attempt by attempt -/
theorem Graupel.Control.eight : ∀ k : Fin 7, (Finset.univ.filter fun a : Graupel.Attempt => a.position = k).card ≤ 8 := by
  decide +kernel
noncomputable section
namespace Graupel.Control.Trace
open Classical Finset Function Common Common.Threshold Graupel.Live
open Graupel.Control.More (finisher)
open Graupel.Release (Entry entries padInputs nearest Released)
open Graupel.Release.Marks (Mark marked hashAt releases released moreGoal Excused ReleasedOn)
open Graupel.Release.Marks.Up (pointsVal point_of_pick mem_points fixed_points)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {α β : Type}
  {c : Conf F T N} {k : List Mark} {h : Threshold.Holding types} {msg : Bytes}
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood

theorem markExact : MarkExact := fun _ F T N g i run v' y ns m => by
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
    obtain ⟨i', run', vs, t, rid, view, live, a, k, v, x, told, ⟨lk, vv⟩, o, rfl⟩ := Inside.mem_entries' he
    cases x
    refine ⟨t, rid, view, live, a, k, v, told, lk, vv, o, ?_⟩
    simp only [hashAt, padInputs]
    erw [told]
    simp [lk]
  · rintro ⟨t, rid, view, live, a, k, l, told, lk, vv, o, rfl⟩
    refine List.mem_map.2 ⟨(i, run, padInputs F (State.secrets (g.state i)) (F.hash (.values view v')) a k l), ?_, ?_⟩
    · simp only [entries]
      erw [told]
      refine List.mem_filterMap.2 ⟨a, List.mem_finRange _, ?_⟩
      simp only [lk, vv, Option.bind_some]
      exact if_pos o
    · simp only [hashAt, padInputs]
      erw [told]
      simp [lk]

theorem sure_hashes (w : Log (scheme F T N)) (msg P) :
    Sure g (hashes F T N w msg P) (· = (pointsVal F T N g w msg fun _ => P).map fun y => take 48 (g (.H y))) :=
  (sure_value (fixed_points ..)).next (sure_mapM (fun y => show Sure g (take 48 <$> call (Oracle.H y)) (· = take 48 (g (.H y))) from rfl) _)
theorem ownPick : OwnPick := fun _ F T N C A => chance_one _ fun g => sure_bind.2 ((sure_whole A).mono fun r w =>
  (sure_hashes ..).next fun y => ⟨fun m => by
    obtain ⟨_, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨_, _, _, _, _, _, s, ⟨-, -, -, rfl, _, aux⟩, aux', a, b⟩ := released_of w m' fun _ _ _ _ u => ⟨u.1, u.2.1, u.2.2.1⟩
    cases aux.symm.trans aux'
    exact ⟨s, a, b⟩, fun ⟨s, m, e⟩ => by
    obtain ⟨⟨view, o, v⟩, q, I, i, run, _, b, p, a₁, a₂, aux, -, -, -, began, second, bodies, hash, pick, -, free⟩ := answered_of w m
    obtain ⟨⟨_, -, -, named⟩, -⟩ := w
    obtain ⟨pt, at', same⟩ := point_of_pick g pick
    exact List.mem_map.2 ⟨pt, mem_points named.once began aux second bodies ⟨a₁, a₂, ⟨view, v, a₁ ▸ free⟩, rfl, I, aux⟩ at',
      same.trans ((congrArg List.ofFn hash).symm.trans e)⟩⟩)

/-! ## Fixed ciphertexts -/
def Said (P : Fin P4 → Prop) (s : Conf F T N × List Mark) : Prop := ∀ m ∈ s.2, ∃ vs z n v,
  Event.step (S := scheme F T N) m.1.1 m.1.2.1 (.inr (Input.values vs)) (Output.responseShares z) n ∈ s.1.log.events ∧
  vs m.1.2.2.1.attempt = some v ∧ P v
theorem grows (x) (c : Conf F T N) : Sure g ((model F T N).answer x c) fun r => c.log.events ⊆ r.2.log.events ∧
    ∀ i run u (e : x = .step i run u) y, (e ▸ r.1 : (Move.step (S := scheme F T N) i run u).Reply) = some y →
      Event.step i run u y.1 y.2 ∈ r.2.log.events := by
  cases x with
  | oracle z => exact ⟨List.Subset.refl _, nofun⟩
  | corrupt i => exact sure_pure.2 (by rw [if_neg fun c => c.1]; exact ⟨List.Subset.refl _, nofun⟩)
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [Model.answer]
    split_ifs
    swap; · exact ⟨List.Subset.refl _, by rintro _ _ _ ⟨⟩ _ ⟨⟩⟩
    exact sure_skip fun _ => sure_skip fun _ => sure_pure.2 ⟨List.subset_cons_self .., by rintro _ _ _ ⟨⟩ _ ⟨⟩; exact .head _⟩
theorem Said.move {P} (shut : ∀ state S p a k v, Release.Opens (E := E) state S p a k v → P v) {s : Conf F T N × List Mark}
    (h : Said P s) (x) : Sure g (host x s) fun r => Said P r.2 := by
  refine sure_map.2 ((grows x s.1).mono fun r ⟨sub, new⟩ m mem => ?_)
  rcases List.mem_append.1 mem with mem | mem
  swap
  · obtain ⟨vs, z, n, v, a, b⟩ := h m mem
    exact ⟨vs, z, n, v, sub a, b⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 mem
  obtain ⟨i, run, vs, t, rid, view, live, a, k, v, rfl, told, ⟨lk, vv⟩, o, rfl⟩ := Inside.mem_entries' he
  obtain ⟨ry, c'⟩ := r
  rcases ry with _ | ⟨out, n⟩
  · cases he
  cases out <;> try cases he
  exact ⟨vs, _, n, v, new _ _ _ rfl _ rfl, vv, shut _ _ _ _ _ _ o⟩
theorem Said.serve {P} (shut : ∀ state S p a k v, Release.Opens (E := E) state S p a k v → P v) (p : Player F T N α) :
    ∀ s, Said P s → Sure g (p.serve host s) fun r => Said P r.2 := by
  induction p with
  | ret a => exact fun _ => id
  | draw _ k ih => exact fun s u b _ => ih b s u
  | ask x k ih => exact fun s u => (u.move shut x).bind fun r e => ih _ _ e
theorem sure_said {P} (shut : ∀ state S p a k v, Release.Opens (E := E) state S p a k v → P v)
    (A : Threshold.Adversary (scheme F T N) α) : Sure g (Release.Marks.play F T N C A) fun r => Said P r.2 :=
  sure_skip fun _ => Said.serve shut _ _ nofun
theorem opens_zero (fixed : Constant E 0 0) (state S p a k) (v : Fin P4) (o : Release.Opens (E := E) state S p a k v) :
    v.val = 0 := by
  have := o.1
  rw [fixed.1, Release.plaintext] at this
  simp only [phaseShare, zero_mul, ite_self, add_zero, sum_const_zero] at this
  rw [← this, show coefficients (0 : RQ) 0 = 0 by simp, Release.nearest]
  simp only [ZMod.val_zero, mul_zero, zero_add]
  rw [Nat.div_eq_of_lt (by decide), Nat.zero_mod]
theorem atZeroHash : AtZeroHash := fun E F T N C A fixed =>
  goal_le fun g => ((sure_whole A).and (sure_said (opens_zero fixed) A)).mono fun r ⟨w, J⟩ =>
    either ((sure_valid ..).next ((sure_hashes ..).next rfl)) ((sure_valid ..).next rfl) fun ⟨a, out⟩ => ⟨a, fun ⟨x, m, e⟩ => out (by
      obtain ⟨y, _, _, _, _, _, _, _, share, -, aux, -, -, fin, began, second, bodies, hash, pick, ⟨_, _, _, attempt, mark, third⟩, -⟩ :=
        answered_of w m
      obtain ⟨vs, _, _, v, third', val, zero⟩ := J _ mark
      cases (w.2.third _ _ _ _ _ third).2.2 _ _ _ third'
      obtain ⟨⟨_, -, -, named⟩, -⟩ := w
      obtain ⟨pt, at', same⟩ := point_of_pick g pick
      exact List.mem_map.2 ⟨pt, mem_points named.once began aux second bodies ⟨y.1, y.2.2, ⟨v, attempt ▸ val, zero⟩, share ▸ fin⟩ at',
        same.trans ((congrArg List.ofFn hash).symm.trans e)⟩)⟩
theorem atZero : AtZero := fun E F T N C A fixed => by
  rw [Model.adv, Model.game, play_last, bind_map_left]
  refine goal_le fun g => ((sure_whole A).and (sure_said (opens_zero fixed) A)).mono fun r ⟨w, J⟩ => either (sure_more ..) (sure_more ..)
    fun ⟨a, b, d, e⟩ => ⟨a, b, d, lt_of_le_of_lt (Set.ncard_le_ncard ?_ (Set.toFinite _)) e⟩
  rintro _ ⟨x, m, rfl⟩
  obtain ⟨y, q, I, i, run, _, _, _, a, b, d, -, f, u, -, -, -, -, -, ⟨z, _, _, attempt, mark, third⟩, -⟩ := answered_of w m
  obtain ⟨vs, _, _, v, third', val, zero⟩ := J _ mark
  cases (w.2.third _ _ _ _ _ third).2.2 _ _ _ third'
  exact ⟨y, q, I, a, b, d, ⟨v, attempt ▸ val, zero⟩, f, u⟩
theorem kept_marks {K : Entry → Prop} (new : ∀ (D : Dealt) (w : Conf F T N) x r, Kept' D w → ∀ e ∈ entries F T N w x r, K e)
    (A : Threshold.Adversary (scheme F T N) α) : Sure g (Release.Marks.play F T N C A) fun r => ∀ m ∈ r.2.2, K m.1 := by
  have : Sure g (Release.play F T N C A >>= pure) fun r => ∀ e ∈ r.2.2, K e :=
    sure_bind.2 (sure_bind.2 (sure_map.2 (sure_deal.mono (by
      rintro _ ⟨D, rfl, -⟩
      exact Sure.mono (Plays.noted (c := fun _ => True) (P := fun _ => True) (fun w x r _ => new D w x r)
        (Proof.Two.Whole.Wide.Ground.does_any _) (sure_all _ fun _ => trivial) .start nofun) fun _ u => u.2.2.2))))
  rw [play_plain] at this
  exact (sure_map.1 (sure_bind.1 this)).mono fun r u m e => u _ (List.mem_map_of_mem e)
theorem at_position {y : Fin 7 → RQ} {k₀} (pos : 0 < T) (fixed : ∀ i table b k g, E.rejectAt i table b k g = (y k, 0))
    (shut : ∀ k, k ≠ k₀ → nearest P (coefficients (y k) 0) ≠ 0) (D : Dealt) (w : Conf F T N) (x r) (kept : Kept' D w) (e)
    (m : e ∈ entries F T N w x r) : e.2.2.1.attempt.position = k₀ := by
  obtain ⟨i, run, vs, t', rid, view, live, a, k, v, rfl, told, value, o, rfl⟩ := mem_entries m
  have := (kept i).run run
  rw [told] at this
  by_contra ne
  have o2 := o.2
  rw [fixed, plaintext_constant kept.ids (card_pos.1 (lt_of_lt_of_le pos this.1))] at o2
  exact shut _ ne o2
theorem atPosition : AtPosition := fun E F T N C A k₀ pos ⟨_, fixed, shut⟩ =>
  goal_le fun g => ((sure_whole A).and (kept_marks (at_position pos fixed shut) A)).mono fun r ⟨w, J⟩ =>
    either ((sure_valid ..).next ((sure_hashes ..).next rfl)) ((sure_valid ..).next rfl) fun ⟨a, out⟩ => ⟨a, fun ⟨x, m, e⟩ => out (by
      obtain ⟨_, _, _, _, _, _, _, _, -, -, aux, -, -, -, began, second, bodies, hash, pick, -⟩ := answered_of w m
      obtain ⟨_, _, _, _, -, -, -, attempt, -, -, _, _, -, mark⟩ := m
      obtain ⟨⟨_, -, -, named⟩, -⟩ := w
      obtain ⟨pt, at', same⟩ := point_of_pick g pick
      exact List.mem_map.2 ⟨pt, mem_points named.once began aux second bodies (attempt ▸ J _ mark) at',
        same.trans ((congrArg List.ofFn hash).symm.trans e)⟩)⟩
theorem mixed : Mixed := fun E F T N C t I msg few many good any has passes k₀ ⟨y, fixed, shut⟩ lie => by
  have new (D : Dealt) (w : Conf F T N) x r (_ : True) (kept : Kept' D w) e (m : e ∈ entries F T N w x r) :
      e.2.2.1.attempt.position = k₀ := by
    obtain ⟨i, run, vs, t', rid, view, live, a, k, v, rfl, told, value, o, rfl⟩ := mem_entries m
    have := (kept i).run run
    rw [told] at this
    by_contra ne
    have o2 := o.2
    rw [fixed, plaintext_constant kept.ids (card_pos.1 (lt_of_lt_of_le (show 0 < T by omega) this.1))] at o2
    exact shut _ ne o2
  refine chance_one _ fun g => sure_bind.2 ?_
  have h : Sure g (Release.play F T N C (fun i => do
      let _ ← stopped F T N lie i.1.pk t I msg t.signers
      (fun a : Many => (a.1, a.2.1, a.2.2.take 9)) <$> spread F T N i.1.pk msg) >>= fun r =>
      pure (∀ k : List Mark, k.map (·.1) = r.2.2 → Sure g (moreGoal F T N k r.1 r.2.1) id)) id := sure_noted fun D _ opens => by
    refine (Plays.noted (c := fun _ => True) (new D) (Proof.Two.Whole.Wide.Ground.does_any _)
      (plays_stopped D (fun _ => passes ..) few many good any has _ (Subset.refl _)) .start fun _ m => by cases m).bind ?_
    rintro ⟨_, w, l⟩ ⟨⟨rid, -, -, -, sh, -⟩, kept, -, all⟩
    refine Noted.map (Sure.mono (Plays.noted (c := fun _ => True) (new D) (Proof.Two.Whole.Wide.Ground.does_any _)
      (plays_spread _ opens) kept all) ?_)
    rintro ⟨_, _, l'⟩ ⟨⟨s, ⟨rfl, rfl⟩, ok, once, len⟩, -, -, all'⟩
    refine sure_pure.2 fun k e => sure_bind.2 ((sure_every _ fun x m => ok x (List.mem_of_mem_take m)).mono fun _ v =>
      sure_pure.2 ⟨v, once.sublist (List.take_sublist ..),
        protects sh few (by rintro _ _ _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u), ?_⟩)
    have : (s.take 9).length = 9 := by simp [len]
    dsimp only
    rw [this]
    refine (Set.ncard_le_ncard (t := ((univ.filter fun a : Attempt => a.position = k₀).image fun a => (rid, a) : Finset _)) ?_
      (Set.toFinite _)).trans_lt ?_
    · rintro _ ⟨⟨⟨d, a⟩, s'⟩, ⟨_, z, r, I', -, -, aux, att, -, -, c, run, began, mark⟩, rfl⟩
      obtain ⟨-, u⟩ | ⟨-, u⟩ := sh.started _ _ _ began <;> cases u
      cases aux
      have := all' (c, run, z) (e ▸ List.mem_map.2 ⟨_, mark, rfl⟩)
      dsimp only at att this
      simp only [coe_image, coe_filter, mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨a, att ▸ this, rfl⟩
    · rw [Set.ncard_coe_finset]
      exact card_image_le.trans_lt (Nat.lt_succ_of_le (by convert eight k₀))
  rw [play_plain] at h
  exact (sure_map.1 (sure_bind.1 h)).mono fun r u => sure_pure.1 u r.2.2 rfl
theorem metPosition : MetPosition := fun k₀ => by
  refine ⟨{ fixedAt 0 0 with rejectAt := fun _ _ _ k _ => (if k = k₀ then 0 else algebraMap ZQ RQ ((1 : Fin 2) * Q / P : ℕ), 0) },
    fun _ _ => trivial, ⟨_, fun _ _ _ _ _ => rfl, fun k ne => ?_⟩, fun _ _ _ _ => by simp,
    fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  rw [if_neg ne, nearest_bit P 1 (by decide) (by decide)]
  decide
set_option exponentiation.threshold 1000 in
theorem excusesPickOften : ExcusesPickOften := by
  obtain ⟨E, all, right, alike⟩ := Luck.Every.everyBlock
  refine ⟨E, right, alike, all, fun hash T N C t a msg few many most good has => (Luck.some_luck all right hash T N C t {a} msg
    few many most good (singleton_nonempty a) (by simpa using has)).imp fun prf h B => ?_⟩
  have := excusesPick E ⟨hash, prf⟩ T N C t {a} msg few many good (singleton_nonempty a) (by simpa using has) _ most
    (by positivity) right alike all B
  have small {e : ℝ} (h : e ≤ -40) : (2 : ℝ) ^ e ≤ 1 / 2 ^ 40 := (Real.rpow_le_rpow_of_exponent_le one_le_two h).trans_eq (by
    rw [Real.rpow_neg zero_le_two, one_div]; norm_num)
  have a := small (e := -990) (by norm_num); have b := small (e := -193) (by norm_num)
  refine this.trans ?_
  norm_num at a b h ⊢
  linarith

/-! ## A true value beside false ones -/
theorem often {Y : Type} (p : Prog Oracle Oracle.Ans Y) (f : Fin P4 → Y → Prog Oracle Oracle.Ans Prop)
    (key : ∀ g, Sure g p fun y => ∃ V : Finset ℕ, #V ≤ 56 ∧ ∀ v' : Fin P4, v'.val ∉ V → Sure g (f v' y) id) :
    ∃ v', 1 - 56 / P4 ≤ (Env.random Oracle.dist).Pr (p >>= f v') := by
  have avg : (Env.random Oracle.dist).Pr (sample (unif (Fin P4)) >>= fun v' => Not <$> (p >>= f v')) ≤
      56 / P4 + (Env.random Oracle.dist).Pr (p >>= fun _ => pure False) := by
    refine Builds.random_most (by positivity) fun g => ?_
    have swap : fixed g (sample (unif (Fin P4)) >>= fun v' => Not <$> (p >>= f v')) =
        fixed g (p >>= fun y => sample (unif (Fin P4)) >>= fun v' => Not <$> f v' y) := by
      simp only [_root_.map_bind, Hop.fixed_bind, Proof.Text.fixed_sample]
      exact PMF.bind_comm ..
    rw [swap]
    refine Builds.fixed_most ((key g).mono fun y ⟨V, few, h⟩ => le_add_right ?_)
    rw [Hop.fixed_bind, Proof.Text.fixed_sample, ← mean_ind_true, mean_bind]
    refine le_trans (mean_mono _ fun v' _ => ?_) (Inside.few_hits few)
    by_cases m : v'.val ∈ V
    · rw [ind_pos m]; exact mean_ind_le_one _ id
    · exact ((mean_ind_true _).trans (fixed_zero (p := Not <$> f v' y) (sure_map.2 ((h v' m).mono fun _ u => not_not.2 u)))).trans_le
        zero_le
  rw [chance_zero (p := p >>= fun _ => pure False) _ fun g => sure_skip fun _ => id, add_zero] at avg
  obtain ⟨v', low⟩ := Inside.some_run fun v' : Fin P4 => Not <$> (p >>= f v')
  rw [pr_not] at low
  exact ⟨v', sub_le_comm.1 (low.trans avg)⟩
theorem noted_up {p : Player F T N α} {P} {w : Conf F T N} {l : List Mark} (h : Noted g p w (l.map (·.1)) P) :
    Sure g (p.serve host (w, l)) fun r => P (r.1, r.2.1, r.2.2.map (·.1)) :=
  sure_map.1 ((onto (β := α) (H := Release.answer F T N) (fun s => (s.1, s.2.map (·.1))) (fun x s => (Proof.Text.map_twice ..).trans (by
    simp only [Release.answer, marked, List.map_append, List.map_map, comp_def, List.map_id'])) p (w, l)).symm ▸ h)
variable {D : Dealt} {t : Task} {rid : Digest}
theorem round_one {view vs j₀ a₀ cmd} {live : ByAttempt (Kept E × Pick)} (L : List Party) (nd : L.Nodup) :
    ∀ {w : Conf F T N} {l n}, Kept' D w → Shape D.table C n cmd w.log → (j₀ ∈ L → State.run (w.state j₀) 1 = .told t rid view live) →
    (∀ w' : Conf F T N, Kept' D w' → ∀ a ≠ a₀, ∀ k ∈ live a, ∀ v ∈ vs a,
      ¬ Release.Opens w'.state t.signers (D.state E T N j₀).secrets a k v) →
    (∀ e ∈ l, e.1 = j₀ → e.2.2.1.attempt = a₀) → Noted g (round F T N 1 (.inr (.values vs)) L) w l fun r =>
      (∃ n, Shape D.table C n cmd r.2.1.log) ∧ ∀ e ∈ r.2.2, e.1 = j₀ → e.2.2.1.attempt = a₀ := by
  induction L with
  | nil => exact fun _ sh _ _ h => ⟨⟨_, sh⟩, h⟩
  | cons j L ih =>
    intro w l n kept sh told shut none
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    have same : Sure g ((model F T N).answer (.step j 1 (.inr (.values vs))) w) fun r => Shape D.table C (n + 1) cmd r.2.log ∧
        ∀ i, i ≠ j → r.2.state i = w.state i := by
      rw [Model.answer]
      split_ifs
      swap; · exact ⟨sh.more n.le_succ fun _ _ _ => id, fun _ _ => rfl⟩
      exact sure_skip fun _ => sure_skip fun _ => sure_pure.2 ⟨sh.add nofun, fun i ne => dif_neg ne⟩
    refine sure_bind.2 (sure_map.2 ((same.and (kept.move _)).mono fun r ⟨⟨sh', same⟩, kept'⟩ =>
      Noted.map (ih nd kept' sh' (fun m => ?_) shut fun e m => ?_)))
    · rw [same j₀ fun e => out (e ▸ m)]; exact told (.tail _ m)
    rcases List.mem_append.1 m with m | m
    swap; · exact none e m
    obtain ⟨i, run, vs', t', rid', view', live', a, k, v, x, now, value, o, rfl⟩ := Inside.mem_entries' m
    cases x
    rintro (rfl : j = j₀)
    cases (told (.head _)).symm.trans now
    exact by_contra fun ne => shut w kept a ne k value.1 v value.2 ((kept j).secrets ▸ o)
theorem mixedValues : MixedValues := fun E F T N C t I msg few many good any has passes a₀ => by
  obtain ⟨j₀, m₀⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  let first := Release.Marks.play F T N C fun y => (y.1.pk, ·) <$> firstRounds F T N y.1.pk t I msg
  let rest (v' : Fin P4) (pk : PK) (r : Record) : Player F T N Many := do
    let _ ← round F T N 1 (.inr (.values fun a => if a = a₀ then r.values a else (r.values a).map fun _ => v')) t.signers.toList
    (fun a => (a.1, a.2.1, a.2.2.take 2)) <$> spread F T N pk msg
  have split (v') : Release.Marks.play F T N C (fun y => firstRounds F T N y.1.pk t I msg >>= rest v' y.1.pk) =
      first >>= fun r => (rest v' r.1.1 r.1.2).serve host r.2 := by
    simp only [first, Release.Marks.play, LawfulMonad.bind_assoc, Proof.Text.serve_map, bind_map_left]
    exact bind_congr fun _ => Law.serve_bind ..
  refine (often first (fun v' y => (rest v' y.1.1 y.1.2).serve host y.2 >>= fun r => moreGoal F T N r.2.2 r.1 r.2.1)
    fun g => ?_).imp fun v' u => u.trans_eq (congrArg _ ((LawfulMonad.bind_assoc ..).symm.trans (congrArg (· >>= _) (split v').symm)))
  refine sure_bind.2 (sure_map.2 (sure_deal.mono ?_))
  rintro _ ⟨D, rfl, opens⟩
  have shape := plays_stopped (F := F) (g := g) (lie := id) (msg := msg) D (fun _ => passes _) few many good any has ∅ (empty_subset _)
  rw [Plays, stopped_eq, toList_empty, sure_serve_bind] at shape
  show Sure g (((D.table.pk, ·) <$> firstRounds F T N D.table.pk t I msg).serve host (D.start F C, [])) _
  rw [Proof.Text.serve_map]
  refine sure_map.2 (Sure.mono (noted_up (l := []) (Plays.noted (c := Causes Inside.NoValues) (K := fun _ => False)
    (fun _ x _ u _ e m => ?_) (Inside.none_first _) ((plays_first (msg := msg) D few many good any has).and shape) .start nofun)) ?_)
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, -⟩ := mem_entries m
    exact u Output.refused []
  rintro ⟨r, w, l⟩ ⟨⟨h, rid, -, -, -, sh, -⟩, held, -, none⟩
  rcases h with failed | ⟨view, kept, told⟩
  · obtain ⟨⟨id, fails⟩, -⟩ := failed
    exact (fails (passes _)).elim
  let live (a : Attempt) := (kept j₀ a).bind fun k => (r.picks a).map (k, ·.2.2)
  let read (a : Attempt) (k : Kept E × Pick) := Release.plaintext (D.state E T N) t.signers P4
    (E.valueAt (D.state E T N j₀).secrets.id (D.state E T N j₀).secrets.table k.1.block a.position k.2.2)
  refine ⟨univ.image fun a => ((live a).map (read a)).getD 0, card_image_le.trans_eq (by simp), fun v' out => ?_⟩
  refine sure_bind.2 (sure_serve_bind.2 (Sure.mono (noted_up (round_one (D := D) (a₀ := a₀) (live := live) _ t.signers.nodup_toList held sh
    (fun _ => told.run j₀ m₀) (fun w' held' a ne k mk v mv o => out (mem_image.2 ⟨a, mem_univ _, ?_⟩))
    fun e m => (none e m).elim)) ?_))
  · rw [if_neg ne] at mv
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 mv
    rw [show live a = some k from mk, Option.map_some, Option.getD_some]
    exact (Inside.plaintext_kept held' ..).trans o.1
  rintro ⟨_, w', l'⟩ ⟨⟨n, sh⟩, all⟩
  erw [Proof.Text.serve_map]
  refine sure_map.2 (Sure.mono ((lift (plays_spread w' opens) l').and (show Sure g _ fun r => r.2.2 = l' from ?_)) ?_)
  · erw [spread, Proof.Text.serve_map]
    exact sure_map.2 (Sure.mono (asks_keep _ (P := fun _ => True) (sure_all _ fun _ => trivial) _) fun _ u => congrArg Prod.snd u.2)
  rintro ⟨_, _, _⟩ ⟨⟨s, ⟨rfl, rfl⟩, ok, once, len⟩, rfl⟩
  refine sure_bind.2 ((sure_every _ fun x m => ok x (List.mem_of_mem_take m)).mono fun _ v => sure_pure.2 ⟨v,
    once.sublist (List.take_sublist ..), protects sh few (by rintro _ _ _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u), ?_⟩)
  refine (Set.ncard_le_ncard (t := {(rid, a₀)}) ?_ (Set.toFinite _)).trans_lt (by simp [len])
  rintro _ ⟨⟨⟨d, a⟩, s'⟩, ⟨_, z, q, I', -, -, aux, att, -, each, c, run, began, -⟩, rfl⟩
  obtain ⟨-, u⟩ | ⟨-, u⟩ := sh.started _ _ _ began <;> cases u
  cases aux
  obtain ⟨-, _, -, mark⟩ := each j₀ m₀ ((honest_iff sh ..).2 (good j₀ m₀).2)
  exact congrArg (Prod.mk _) (att.symm.trans (all _ mark rfl))
end Graupel.Control.Trace
namespace Graupel.Control
theorem markExact : MarkExact := Trace.markExact
theorem ownPick : OwnPick := Trace.ownPick
theorem atZero : AtZero := Trace.atZero
theorem atZeroHash : AtZeroHash := Trace.atZeroHash
theorem atPosition : AtPosition := Trace.atPosition
theorem mixed : Mixed := Trace.mixed
theorem mixedValues : MixedValues := Trace.mixedValues
theorem metPosition : MetPosition := Trace.metPosition
theorem metZero : MetZero := ⟨fixedAt 0 0, ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => trivial⟩
theorem excusesPickOften : ExcusesPickOften := Trace.excusesPickOften
end Graupel.Control
