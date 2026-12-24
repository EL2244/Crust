import Graupel.Proof.Delivery.SomeOnly
import Graupel.Witness.Builds.Often
import Graupel.Witness.Reuse.Count
open Graupel.Proof
/-! # Graupel: the witnesses for builds that differ, and all claims -/
noncomputable section
namespace Graupel.Builds
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
open Graupel.Proof.Plan.Wit (mem_each)
open Graupel.Reuse (Few few_call few_pure few_each few_ite few_elim)
set_option maxRecDepth 100000
variable {E : Evaluator}

/-! ## The change at party 1 -/
theorem shifted_apart (alike : E.Alike) : Apart (shifted E) :=
  ⟨funext fun T => funext fun j => funext fun ct => by simp [shifted, alike.switch 0],
    fun T j ct => by simp [shifted, alike.switch 1], alike.value, alike.reject⟩
theorem shifted_right (alike : E.Alike) {κ : Keys} (short : ∀ i, |κ.ok i| ≤ 1) (h : E.Right κ) : (shifted E).Right κ := by
  refine ⟨h.nonce, h.test, fun α k c v' i j _ _ => ?_⟩
  generalize (shifted E).lockInput i κ.table ((shifted E).eval κ.table α) k c v' j = ct
  have e : (shifted E).switch i κ.table j ct = κ.table.timesLockSecret j ct + if i = 1 ∧ j = 4 then (0, 1) else 0 := by
    rw [← alike.switch i]; rfl
  dsimp only
  rw [e]
  generalize κ.table.timesLockSecret j ct = y
  split_ifs
  · rw [show phase κ.ok (y + (0, 1)) - phase κ.ok y = ringElement κ.ok by
      simp only [phase, Prod.fst_add, Prod.snd_add]; ring]
    refine Proof.Two.Actual.within_red ((Proof.Two.Actual.norm_le (b := 124) ((sum_le_card_nsmul _ _ 1 fun n _ => ?_).trans
      (by simp))).trans ?_)
    · exact (sq_le_one_iff_abs_le_one _).2 (short n)
    · have := mul_le_mul (Up.Sums.Wit.small_le (x := -107) 107 (by norm_num)) Up.Sums.Wit.q6_big (by positivity) (by positivity)
      exact le_trans (by norm_num) this
  · rw [add_zero, sub_self, map_zero]
    exact Up.Sums.Wit.within_zero
theorem differ : Differ := fun E ε alike right => by
  refine ⟨shifted_apart alike, le_trans (PMF.toOuterMeasure_mono _ fun κ m good => m.1 (shifted_right alike ?_ good)) right⟩
  exact law_sure Oracle.dist (fun _ => sure_short) κ (Out.law_random Oracle.dist keyGen ▸ m.2)

/-! ## An example -/
/-- As Live.answers, with all entries of the lock's matrices 1. -/
def replies (o : Out) : (z : Oracle) → z.Ans | .lockMatrix .. => fun _ _ _ => 1 | z => Live.answers o z
/-- The opening key with one coefficient 1. -/
def unit : Coefficients := Pi.single 0 1
theorem unit_short (i) : |unit i| ≤ 1 := by unfold unit; rw [Pi.single_apply]; split_ifs <;> simp
theorem product_unit : product (fun _ _ _ => 1) unit 0 = 1 := by
  have cols : lockColumns unit = Pi.single 0 1 := funext fun i => by
    unfold lockColumns unit
    split_ifs with h
    · rw [Pi.single_apply, Pi.single_apply]
      exact if_congr (by simp only [Fin.ext_iff, lockPosition, Fin.val_zero]; omega) rfl rfl
    · rw [Pi.single_eq_of_ne fun e => h (by rw [e]; decide)]
  rw [product, cols]
  decide +kernel
theorem unit_keys (o) : ∃ κ, May (replies o) keyGen (· = κ) ∧ κ.table.ρ = 0 ∧ κ.s = 0 ∧ κ.Γ = 0 ∧ κ.ok = unit ∧
    seedOf κ.sk = seed ∧ Proof.Two.Up.Setup.Exact (setup (shifted inClear) 2 3 {2}) κ.below := by
  obtain ⟨x, hx, key⟩ := seed_mem
  obtain ⟨e, he⟩ := Proof.Two.Actual.Wit.small_mem 0 0 0
  obtain ⟨b, hb⟩ := (rowsSk.body (replies o (.halvesSk 0)) x (payloadSk x 0 0)).support_nonempty
  have hD : 0 ∈ Lock.secrets.support := mem_each fun _ => Proof.Two.Actual.Wit.lane_mem fun _ => .inl rfl
  have hy : unit ∈ rowsOk.secret.support := mem_each fun i => Proof.Two.Actual.Wit.trit_mem (by
    unfold unit; rw [Pi.single_apply]; split_ifs; exacts [.inr rfl, .inl rfl])
  have may := may_keyGen (replies o) 0 0 Plan.Wit.zero_keyed Plan.Wit.zero_rounded hD hx hy hb
    ((PMF.mem_support_map_iff ..).2 ⟨_, he, rfl⟩)
  generalize hκ : Keys.mk .. = κ at may
  replace hκ := hκ.symm
  have es : κ.s = 0 := by rw [hκ]
  have eΓ : κ.Γ = 0 := by rw [hκ]
  have eD : κ.g = 0 := by rw [hκ]
  have ex : κ.sk = x := by rw [hκ]
  have ey : κ.ok = unit := by rw [hκ]
  have err : Proof.Two.Up.Held.error κ.below κ.below.table = (e, ringElement 0, fun r => ringElement ((0 : Fin 3 → _) r),
      fun r => LockRing.element ((0 : Fin 20 → _) r)) := by
    have back {R : Type} [CommRing R] (a e m : R) : -a + e + m + a - m = e := by ring
    rw [hκ]; exact back ..
  have zero : Up.Held.added κ.below.table 0 = κ.below.table := by simp only [Up.Held.added, add_zero]
  have same : { κ.below with table := Up.Held.added κ.below.table 0 } = κ.below := by rw [zero]
  have right : (shifted inClear).Right κ :=
    shifted_right inClear_alike (ey ▸ unit_short) (inClear_right (ex ▸ key) es eΓ)
  refine ⟨κ, may, by rw [hκ], es, eΓ, ey, ex ▸ key, same ▸ Proof.Two.Actual.exact_of
    ⟨(es ▸ Plan.Wit.zero_keyed : κ.s ∈ _), (eD ▸ hD : κ.g ∈ _), (ey ▸ hy : κ.ok ∈ _)⟩ (fun k => ?_) ?_ rfl
    (Proof.Two.Actual.Wit.locks_zero ?_) (same.symm ▸ right.promises) (same.symm ▸ right.products)⟩
  · show ∑ i, κ.g k i ^ 2 ≤ 729
    rw [eD]; simp
  · rw [err]; exact not_lt.2 ((Keep.norm_centre 0).trans (by simp [Bind.norm]))
  · rw [zero, err]; exact funext fun _ => Proof.Two.Rows.cut8_zero
theorem calm (s : Scene E) : Calm (silentPrimitives E) s ∨ 2 < #s.S := by
  refine (le_or_gt #s.S 2).imp_left fun h => ?_
  have most : (#s.S : ℝ) ≤ 2 := by exact_mod_cast h
  exact ⟨(sum_added_le ..).trans (by linarith), fun π _ => (sum_added_le ..).trans (by linarith)⟩
theorem reached : Reached := by
  have alike := inClear_alike
  refine ⟨shifted inClear, silentPrimitives _, (differ _ _ alike inClear_correct).2, shifted_apart alike, fun _ _ => rfl,
    fun msg => ?_⟩
  obtain ⟨o, ho⟩ := Sign.cok_chal.1
  obtain ⟨κ, draw, eρ, es, eΓ, ey, key, exact⟩ := unit_keys o
  let F := silentPrimitives (shifted inClear)
  have path {f} (h : ∀ r w view kept, Live.Told F 2 3 (replies o) (C := {2}) (dealtBy F 2 3 κ 0 0) pair {0} msg r w view kept →
      OpensAt F (replies o) κ r w → Sure (replies o) (f ((κ, (dealt F 2 3 κ 0 0 2).share), r, w)) id) :
      May (replies o) (front F msg >>= f) id := by
    rw [front, dealer, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
    refine draw.next ⟨0, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _, ?_⟩
    refine Sure.may (P := id) ((sure_bind (f := f)).2 ((sure_map (f := ((κ, (dealt F 2 3 κ 0 0 2).share), ·))).2
      (Sure.mono (plays_first (F := F) (msg := msg) (dealtBy F 2 3 κ 0 0) few many good (singleton_nonempty _) has) ?_)))
    rintro ⟨r, w⟩ (⟨⟨id, fails⟩, -⟩ | ⟨view, kept, told⟩)
    · exact (fails ⟨eρ, rfl⟩).elim
    refine h r w view kept told ?_
    obtain ⟨b, u, -, ⟨id, eb⟩, made, picks⟩ := told.made 0 (mem_singleton_self _)
    obtain ⟨y, pick⟩ : ∃ y, r.picks 0 = some y := by
      refine Option.isSome_iff_exists.1 ?_
      rw [show r.picks 0 = _ from picks, Option.isSome_map, offsetOf, Option.isSome_map]
      exact firstGood_some (ho ▸ Sign.cok_chal : GoodChallenge (sampleInBall o))
    obtain ⟨v', value⟩ : ∃ v', r.values 0 = some v' := ⟨_, by rw [told.values 0, pick, Option.map_some]⟩
    refine ⟨y, pick, v', value, fun j => keptOf F ((dealtBy F 2 3 κ 0 0).state (shifted inClear) 2 3 j).secrets pair.signers (u j) r.rid 0 b,
      streams, view, fun j m => ⟨eb, _, told.run j m, ?_⟩, ?_,
      (calm _).resolve_right (show ¬ 2 < #pair.signers by decide)⟩
    · dsimp only
      rw [made j m, pick]
      rfl
    · unfold Scene.Accepted sceneOf
      dsimp only
      rw [key, es, eΓ, generate_eq]
      exact accepts_plain ..
  refine ⟨opens_eq ▸ chance_pos _ (law_full _) (path fun r w _ _ _ l => (sure_opensIn κ r w).mono fun _ u => u.2 l),
    reads_eq _ ▸ chance_pos _ (law_full _) (path fun r w _ _ told l => finish_right told (shifted_apart alike) (fun _ _ => rfl)
      exact (ey ▸ unit_short) l fun _ _ => ?_)⟩
  rw [ey, show replies o (.lockMatrix ..) = fun _ _ _ => 1 from rfl, product_unit]
  decide
theorem tells (E : Evaluator) : ∃ hash, ∀ prf, Tells (E := E) ⟨hash, prf⟩ := by
  obtain ⟨f⟩ : Nonempty (ZQ ↪ Digest) := Embedding.nonempty_of_card_le (by
    rw [ZMod.card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; decide +kernel)
  refine ⟨fun | .half c => f (coefficients c 0) | .lock _ l => l 4 | _ => 0, fun _ h c e => ?_⟩
  have := f.injective e
  rw [if_pos rfl, map_add, Pi.add_apply, Actual.coef_one, left_eq_add] at this
  exact absurd this (by decide +kernel)
theorem met : Met := fun E apart => (tells E).imp fun hash tells prf msg => by
  rw [agree_eq]
  refine chance_zero _ fun g => Sure.bind sure_front ?_
  rintro ⟨⟨κ, share⟩, r, w⟩ ⟨-, a, K, -, failed | ⟨view, kept, told⟩⟩ ⟨v', value, d, zero, one⟩
  · have none : lockHash (E := E) ⟨hash, prf⟩ (w.state (0 : Party)) v' = none := by
      unfold lockHash; rw [(failed.2 0 first).2.1]
    cases none.symm.trans zero
  obtain ⟨y, pick⟩ : ∃ y, r.picks 0 = some y := by
    have := told.values 0
    rw [show r.values 0 = some v' from value] at this
    exact (Option.map_eq_some_iff.1 this.symm).imp fun _ h => h.1
  obtain ⟨b, str, -, ⟨id, eb⟩, made, -⟩ := told.made 0 (mem_singleton_self _)
  obtain ⟨hashes, -⟩ := closes told pick value fun j m => ⟨made j m, eb⟩
  exact named_ne apart (tells prf) (Option.some.inj ((hashes 0 first).symm.trans (zero.trans (one.symm.trans (hashes 1 second)))))
theorem collide : Collides := fun E F msg apart => by
  let Clash (y : (Keys × RQ) × Record × Conf F 2 3) : Prop := ∃ v' ∈ y.2.1.values 0,
    ∃ x ∈ inputs F (y.2.2.state (0 : Party)) v', ∃ x' ∈ inputs F (y.2.2.state (1 : Party)) v', x ≠ x' ∧ F.hash x = F.hash x'
  have eq : collides F msg = (Env.random Oracle.dist).Pr (front F msg >>= fun y => pure (Clash y)) := by
    simp only [collides, front, LawfulMonad.bind_assoc, map_eq_pure_bind, pure_bind]
    rfl
  rw [agree_eq, eq]
  refine Reuse.random_mono fun g => Reuse.fixed_mono (sure_front.mono ?_)
  rintro ⟨⟨κ, share⟩, r, w⟩ ⟨-, a, K, e, h⟩
  by_cases ag : Agrees F ((κ, share), r, w)
  swap; · exact (fixed_zero (p := pure (Agrees F ((κ, share), r, w))) ag).trans_le zero_le
  rw [fixed_one (p := pure (Clash ((κ, share), r, w))) ?_]
  · exact PMF.coe_le_one ..
  obtain ⟨v', value, d, zero, one⟩ := ag
  dsimp only at e h value zero one
  obtain failed | ⟨view, kept, told⟩ := h
  · have none : lockHash F (w.state (0 : Party)) v' = none := by
      unfold lockHash; rw [(failed.2 0 first).2.1]
    cases none.symm.trans zero
  obtain ⟨y, pick⟩ : ∃ y, r.picks 0 = some y := by
    have := told.values 0
    rw [show r.values 0 = some v' from value] at this
    exact (Option.map_eq_some_iff.1 this.symm).imp fun _ h => h.1
  obtain ⟨b, str, -, ⟨id, eb⟩, made, -⟩ := told.made 0 (mem_singleton_self _)
  obtain ⟨k, hk⟩ : ∃ k : Party → Kept E, ∀ j ∈ pair.signers, kept j 0 = some (k j) ∧ (k j).block = E.eval κ.table (g (.streams id)) :=
    ⟨_, fun j m => ⟨made j m, eb⟩⟩
  obtain ⟨-, p, -, -⟩ := told.scene (v' := v') many good pick hk
  have table j (m : j ∈ pair.signers) : (State.secrets (w.state j)).table = κ.table := by
    have := p j m; dsimp only [sceneOf] at this; rw [this]; rfl
  have idj j (m : j ∈ pair.signers) : (State.secrets (w.state j)).id = j := by
    have := p j m; dsimp only [sceneOf] at this; rw [this]; rfl
  let B := E.eval κ.table (g (.streams id))
  let ct (i : Party) (j : Fin 5) := E.switch i κ.table j (E.lockInput i κ.table B (Attempt.position 0) y.2.2.2 v' j)
  let h := F.hash (.ciphertext (E.ctValue κ.table B (Attempt.position 0) y.2.2.2))
  have ins j (m : j ∈ pair.signers) : inputs F (w.state j) v' = [.half (ct j 4).2, .lock h fun i => F.hash (.half (ct j i).2)] := by
    unfold inputs
    rw [told.run j m]
    dsimp only
    rw [(hk j m).1, pick, table j m, idj j m]
    simp only [Option.bind_some, Option.map_some, Option.elim_some, (hk j m).2, apart.value]
    rfl
  have lh j (m : j ∈ pair.signers) : lockHash F (w.state j) v' = some (F.hash (.lock h fun i => F.hash (.half (ct j i).2))) := by
    unfold lockHash
    rw [told.run j m]
    dsimp only
    rw [(hk j m).1, pick, table j m, idj j m]
    simp only [Option.bind_some, Option.map_some, (hk j m).2, apart.value]
    rfl
  have same : F.hash (.lock h fun i => F.hash (.half (ct 0 i).2)) = F.hash (.lock h fun i => F.hash (.half (ct 1 i).2)) :=
    Option.some.inj ((lh 0 first).symm.trans (zero.trans (one.symm.trans (lh 1 second))))
  have ne : (ct 0 4).2 ≠ (ct 1 4).2 := by
    simp only [ct, Evaluator.lockInput, apart.zero, apart.one, apart.reject, if_true, Prod.snd_add]
    intro u
    have := congrArg (fun c => coefficients c 0) u
    simp only [map_add, Pi.add_apply, Actual.coef_one, left_eq_add] at this
    exact absurd this (by decide +kernel)
  refine ⟨v', value, ?_⟩
  rw [ins 0 first, ins 1 second]
  by_cases lists : (fun i => F.hash (.half (ct 0 i).2)) = fun i => F.hash (.half (ct 1 i).2)
  · exact ⟨.half (ct 0 4).2, by simp, .half (ct 1 4).2, by simp, fun u => ne (HashInput.half.inj u), congrFun lists 4⟩
  · exact ⟨.lock h fun i => F.hash (.half (ct 0 i).2), by simp, .lock h fun i => F.hash (.half (ct 1 i).2), by simp,
      fun u => lists (HashInput.lock.inj u).2, same⟩

/-! ## The steps before W3 -/
section
open Graupel.Luck.Some
/-- The call reads no pad and no noise on the lock. -/
def Free : Call E → Prop | .prf _ (.pad _ _ .lock _) | .prf _ (.coins _ _ .lockNoise _) => False | _ => True
theorem free_pad (p : Secrets) (S m x) (h : m ≠ .lock) : Only Free (pad (E := E) p S m x) :=
  (only_each fun _ => by
    split_ifs
    · cases m <;> first | exact (h rfl).elim | exact only_call trivial
    · trivial).map
theorem free_hash (x) : Only Free (hash (E := E) x) := only_call trivial
theorem free_oracle (z) : Only Free (oracle (E := E) z) := only_call trivial
theorem free_coins (p σ u x) (h : u ≠ .lockNoise := by intro h; cases h) : Only Free (coins (E := E) p σ u x) :=
  only_call (by cases u <;> first | exact (h rfl).elim | exact trivial)
theorem free_commit (p S σ rid a b) : Only Free (commitW (E := E) p S σ rid a b) :=
  (free_coins ..).bind fun _ => (free_coins ..).bind fun _ => (free_pad _ _ .w _ nofun).bind fun _ =>
    (free_coins ..).bind fun _ => (free_oracle ..).bind fun _ => trivial
theorem free_value (p S view a k) : Only Free (shareValue (E := E) p S view a k) :=
  (free_hash ..).bind fun _ => (free_coins ..).bind fun _ => (free_pad _ _ .value _ nofun).map
theorem free_gated (p S view o) : Only Free (gated (E := E) p S view o) := by
  unfold gated; dsimp only
  refine Only.bind (only_forEach fun _ _ => only_call ?_) fun _ => ?_
  · trivial
  refine Only.bind (only_forEach fun _ _ => only_call ?_) fun _ => ?_
  · trivial
  exact Only.map (only_forEach fun _ _ => Only.map (free_oracle _))
theorem free_step (s : State E) (r x) (early : ∀ v, x ≠ .values v) : Only Free (step s r x) := by
  have cond {α : Type} {c : Prop} {_ : Decidable c} {a b : Code E α} (h : Only Free a) (h' : Only Free b) :
      Only Free (ite c a b) := by split_ifs <;> assumption
  unfold step
  dsimp only
  split
  all_goals first | exact (early _ rfl).elim | skip
  all_goals repeat' first
    | with_reducible refine cond ?_ ?_
    | with_reducible refine Only.bind ?_ fun _ => ?_
    | with_reducible refine Only.map ?_
    | with_reducible refine only_forEach fun _ _ => ?_
    | with_reducible refine only_each fun _ => ?_
    | with_reducible refine only_mapM (fun _ => ?_) _
    | with_reducible refine only_openAll (fun _ _ => ?_) ..
    | with_reducible exact free_hash ..
    | with_reducible exact free_oracle ..
    | exact free_coins _ _ .coinOpener _
    | with_reducible exact free_gated ..
    | with_reducible exact free_commit ..
    | with_reducible exact free_value ..
    | with_reducible exact only_digest (fun _ => trivial) ..
    | with_reducible exact only_pick (fun _ => trivial) ..
    | split
    | exact trivial
    | exact fun _ => trivial
theorem late : Late := fun E F u keys s r x early => (free_step s r x early).via_eq fun y h => by
  rcases y with _ | _ | ⟨_, ⟨_, _, _ | _ | _ | _, _⟩ | _ | _⟩ <;> first | rfl | exact h.elim
theorem often : Often := by
  obtain ⟨E, all, right, alike⟩ := Luck.Every.everyBlock
  obtain ⟨apart, right'⟩ := differ E _ alike right
  refine ⟨shifted E, right', apart, fun hash msg => ?_⟩
  obtain ⟨f, luck⟩ := Luck.some_luck (E := shifted E) all right' hash 2 3 {2} pair {0} msg few many (by decide) good
    (singleton_nonempty _) has
  refine ⟨quieted f, luck.trans (luck_le_opens ⟨hash, f⟩ f fun keys s r x early => (free_step s r x early).via_eq fun y h => ?_)⟩
  rcases y with _ | _ | ⟨_, _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _, _⟩⟩ <;> first | rfl | exact h.elim
end

/-! ## Counts -/
theorem few_round {F : Primitives E} {run x} : Few (Control.round F 2 3 run x pair.signers.toList) 128 := by
  have each (l : List Party) : Few (Control.round F 2 3 run x l) l.length := by
    induction l with
    | nil => trivial
    | cons j l ih => exact ((few_call _).bind fun _ => ih.bind (m := 0) fun _ => few_pure _).mono (by simp only [List.length_cons]; omega)
  exact (each _).mono (by simpa using card_le_univ pair.signers)
theorem short : Short := fun E F pk share msg => by
  have asking {α : Type} {p : Prog Oracle Oracle.Ans α} {n} (h : Few p n) : Few (asks F 2 3 p) n := h.via fun _ => few_call _
  have code {α : Type} {p : Code E α} {n} (h : Few p n) : Few (asks F 2 3 (p.via (primitives F fun _ => 0))) n :=
    asking (h.via fun x => by cases x; exacts [few_call _, few_pure _, few_pure _])
  have opening : Few (requested F 2 3 pk pair {0} msg pair.signers.toList) (512 + 128) := Few.bind
    (few_round.bind fun _ => few_round.bind fun _ => few_round.bind fun _ => few_round.bind (m := 0) fun _ => few_pure _)
    fun _ => few_round.map
  have front : Few (firstRounds F 2 3 pk pair {0} msg) 17000 := by
    unfold firstRounds
    refine (opening.bind fun ⟨⟨rid, x⟩, r⟩ => (code (few_each fun _ => few_each (n := 1) fun _ => ?_)).bind fun _ =>
      (code (n := 2) ?_).bind fun _ => (code (few_each (n := 160) fun _ => few_ite ?_ (few_pure _))).bind fun _ =>
      few_round.bind (m := 0) fun _ => few_pure _).mono (by decide)
    · exact few_elim (few_pure _) fun _ => (few_call _).map
    · exact ⟨Nat.le_add_left 1 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    · refine (Few.bind (n := 128 * 1) (m := 32) (few_each fun _ => few_ite (few_call _).map (few_pure _)).map fun y => ?_).mono (by decide)
      cases y
      · exact few_pure _
      · refine Few.map (Few.mono (n := 16 * 1 + (16 * 1 + 0)) ?_ (by decide))
        delta pickOffset
        with_reducible refine Few.bind (few_each fun _ => ?_) fun _ => Few.bind (few_each fun _ => Few.map ?_) fun _ => few_pure _
        exacts [few_call _, few_call _]
  refine Few.mono (front.bind fun r => few_round.bind (m := 1) fun y => asking ?_) (by decide)
  unfold guess
  split
  exacts [(few_call _).map, few_pure _]
theorem claims : Claims := ⟨differ, shows, often, reached, hidden, collide, late, met, short⟩
end Graupel.Builds
