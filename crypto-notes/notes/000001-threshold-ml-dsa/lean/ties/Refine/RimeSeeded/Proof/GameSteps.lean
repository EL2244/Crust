import Refine.RimeSeeded.Proof.GameModel
import Refine.Rime.Proof.GameSteps
import Refine.Rime.Proof.SteerModel
/-! # The model's messages as expressions, with the links and notes that they leave -/
noncomputable section
namespace Rime.Tie.Seeded.Play
attribute [local instance] flagsForm
open Classical Function Finset Common Common.Hop
open Rime.Estimates.Masked (Wraps Req Session Flagged Link Values values fips picks)
open Rime.Estimates.Repair (Plain.step Plain.sign Plain.give Plain.rebox)
open Rime.Estimates.Repair.Model (Move Store session seen once)
attribute [local irreducible] keyCheck accept gaussianSample
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} {α δ : Type} (O : Oracles (ρ := ρ.toRow) φ κ)
variable (g : Group (G φ κ)) (a : Held (G φ κ)) (v : δ) (s : Store ρ (world φ κ))

def stepAt (x : Req ρ (world φ κ)) (s : Store ρ (world φ κ)) := runAs O a v (session g a.toShare x s)
theorem runAs_still {z : Estimates.Masked.Z ρ (world φ κ) α} (h : NoDraw z) : runAs O a v z = runAs O a () z :=
  value_noDraw _ _ _ _ (noDraw_via h (still_answer _))
theorem runAs_H (x) : runAs O a v (Estimates.Masked.H x) = hs O x := rfl
theorem runAs_offer (f : Seed) : runAs O a f Estimates.Masked.offer = hs O (.handle f) := by
  rw [Estimates.Masked.offer, runAs_bind, runAs_sample]; rfl
def valuesAt (u : Dig × Key) : Values ρ := runAs O a () (values g.toGroup a.toShare u.1 u.2)
theorem runAs_values (u salt) : runAs O a v (values g.toGroup a.toShare u salt) = valuesAt O g a (u, salt) :=
  runAs_still O a v (still_values _ _ _ _)
theorem runAs_digest (k m) : runAs O a v (digest fips k m) = value (oracle O) () (digest hf k m) := by
  simp only [digest, runAs_bind, value_bind]; rfl
theorem runAs_picks (c pad) : runAs O a v (picks g.toGroup fips c pad) = value (oracle O) () (picks g.toGroup hf c pad) := by
  simp only [picks, runAs_each, value_each]
  funext k; simp only [runAs, value_via, value_steer]; rfl
def paddedAt (x : Values ρ) : Wraps ρ := fun k => (Estimates.encodeHigh (Common.image g.A ((x.nonce k).getD 0))).wrap + x.pad k

/-! ## The step on a link that holds one state -/
theorem link_offer (f : Seed) : (step O g a f .offer ⟨none, none⟩).1 = some (hs O (.handle f)) := by
  simp only [step, Estimates.Repair.Masked.step, if_true]; rw [runAs_bind, runAs_offer]; rfl
theorem link_commit (f : Seed) (hd : Dig) (salt : Key) : (step O g a f (.commit hd salt) ⟨hd, none⟩).1 =
    if ∀ k, ((valuesAt O g a (hd, salt)).nonce k).isSome then
      some ((valuesAt O g a (hd, salt)).commit, paddedAt g (valuesAt O g a (hd, salt)), hs O (.handle f)) else none := by
  simp only [step, Estimates.Repair.Masked.step, and_self, if_true]
  rw [runAs_bind, runAs_values, runAs_ite, runAs_bind, runAs_offer]; split <;> rfl
theorem link_reveal (u : Dig × Key) (S cms sum ctx msg) (hi : a.i ∈ S.1) (hc : List.length ctx < 256) :
    step O g a () (.reveal u.1 S cms sum ctx msg) ⟨none, some (u, .committed)⟩ = if cms a.i = (valuesAt O g a u).commit then
      (some (valuesAt O g a u).sd, ⟨none, some (u, .revealed (named O g S cms sum ctx msg))⟩,
        [.bind S (named O g S cms sum ctx msg).ssid (format ctx msg)]) else (none, ⟨none, none⟩, []) := by
  simp only [step, Estimates.Repair.Masked.step, hi, hc, and_self, if_true]
  rw [runAs_bind, runAs_values, runAs_ite, runAs_bind, runAs_digest, runAs_bind, runAs_H]; rfl

/-! ## The step on a store -/
theorem step_offer (f : Seed) : stepAt O g a f .offer s =
    (some (hs O (.handle f)), { s with offered := update s.offered (hs O (.handle f)) true }, [.offer]) := by
  simp only [stepAt, session]; rw [runAs_bind, runAs_offer]; rfl
variable {s}
theorem step_commit (f : Seed) {hd : Dig} (salt : Key) (e : s.offered hd) : stepAt O g a f (.commit hd salt) s =
    if ∀ k, ((valuesAt O g a (hd, salt)).nonce k).isSome then
      (some ((valuesAt O g a (hd, salt)).commit, paddedAt g (valuesAt O g a (hd, salt)), hs O (.handle f)),
        ⟨update (update s.offered hd false) (hs O (.handle f)) true, update s.committed hd (valuesAt O g a (hd, salt)), s.revealed, s.flagged⟩,
        [.offer, .commit])
    else (none, { s with offered := update s.offered hd false }, [.commit]) := by
  simp only [stepAt, session, e, if_true]
  rw [runAs_bind, runAs_values, runAs_ite, runAs_bind, runAs_offer]; rfl
theorem step_reveal {hd x} (e : s.committed hd = some x) (S cms sum ctx msg) (hi : a.i ∈ S.1) (hc : List.length ctx < 256) :
    stepAt O g a v (.reveal hd S cms sum ctx msg) s = if cms a.i = x.commit then
      (some x.sd, ⟨s.offered, update s.committed hd none, update s.revealed hd (some (x, named O g S cms sum ctx msg)), s.flagged⟩,
        [.bind S (named O g S cms sum ctx msg).ssid (format ctx msg)])
      else (none, { s with committed := update s.committed hd none }, []) := by
  simp only [stepAt, session, e, hi, hc, and_self, true_and]
  rw [runAs_ite, runAs_bind, runAs_digest, runAs_bind, runAs_H]; rfl
theorem step_sign {u : Dig × Key} {c} (e : s.revealed u.1 = some (valuesAt O g a u, c)) (sd) :
    let y := step O g a () (.sign u.1 sd) ⟨none, some (u, .revealed c)⟩
    (y.1 = none → stepAt O g a v (.sign u.1 sd) s = (none, { s with revealed := update s.revealed u.1 none }, [])) ∧
    ∀ f ∈ y.1, ∀ z, y.2.1.other = some (u, .flagged z) → stepAt O g a v (.sign u.1 sd) s =
      (some f, ⟨s.offered, s.committed, update s.revealed u.1 none, update s.flagged u.1 (some (valuesAt O g a u, z))⟩,
        [.answer c.ssid (answered O g c sd (flagBytes f))]) := by
  have pads : ∑ j, (runAs O a () (each ρ.n fun j => if j ∈ c.S.1 then Estimates.Masked.H (.commit g.gid j (sd j)) else pure (c.commits j, 0)) j).2 =
      ∑ j ∈ c.S.1, (hs O (.commit g.gid j (sd j))).2 := by
    rw [runAs_each, ← sum_subset (subset_univ c.S.1) fun j _ hj => by dsimp only; rw [if_neg hj]; rfl]
    exact sum_congr rfl fun j hj => by dsimp only; rw [if_pos hj]; rfl
  rw [stepAt, runAs_still O a v (still_session _ _ _ (by trivial))]
  simp only [step, Estimates.Repair.Masked.step, session, e, if_true]
  rw [runAs_bind, runAs_bind, runAs_ite, runAs_ite]
  split
  · rw [runAs_bind, runAs_bind, runAs_picks, runAs_ite, runAs_ite]
    split
    · simp only [runAs_bind, runAs_pure, runAs_values, answered, ← pads]
      refine ⟨nofun, ?_⟩
      rintro _ ⟨⟩ _ ⟨⟩
      generalize runAs O a () (each ρ.K _) = f
      generalize value (oracle O) () (picks _ _ _ _) = p
      refine congrArg (fun l => (some f, _, [Note.answer c.ssid l])) (List.filterMap_congr fun k _ => ?_)
      rw [show flagBytes f = flagBytes f ++ [] from (List.append_nil _).symm, flag_bit]
      cases f k <;> cases p k <;> rfl
    · exact ⟨fun _ => rfl, nofun⟩
  · exact ⟨fun _ => rfl, nofun⟩
theorem step_answer {u : Dig × Key} {f} (e : s.flagged u.1 = some (valuesAt O g a u, f)) (want) : stepAt O g a v (.answer u.1 want) s =
    ((step O g a () (.answer u.1 want) ⟨none, some (u, .flagged f)⟩).1, { s with flagged := update s.flagged u.1 none }, []) := by
  rw [stepAt, runAs_still O a v (still_session _ _ _ (by trivial))]
  simp only [step, Estimates.Repair.Masked.step, session, e, true_and]
  split
  · simp only [runAs_bind, runAs_pure, runAs_values]
  · rfl

/-! ## Moves -/
variable (d : ℕ) (τ : Fresh) (m : Outer φ κ)
theorem run_still {γ : Type} (w : γ) {y : Y (T φ κ) α} (h : Calm y) : run O w y = run O () y := value_noDraw _ _ _ _ h.still
theorem run_eq {γ : Type} (w : γ) (y : Y (T φ κ) α) : value (oracle O) w y.run = run O w y := rfl
theorem at_name (p) : answerAt O d τ (.name p) m = ((), if m.description = none ∧ Names p ∧ ∀ j ∉ κ.C, m.vk j = some (p.keys j)
    then { m with description := p } else m) := by
  simp only [answerAt, answer, value_pure, Names, and_assoc]
  exact congrArg (Prod.mk ()) (ite_congr rfl (fun _ => rfl) fun _ => rfl)
theorem at_start (i) : answerAt O d τ (.start i) m = m.description.elim (none, m) fun p => if i ∈ κ.C then (none, m) else
    let o := run O τ.1 (start p (m.seed i) i); (o.bind (seen ·.1), { m with runs := m.runs ++ [(i, o.map (·.2))] }) := by
  simp only [answerAt, answer]
  cases m.description with
  | none => rfl
  | some p => by_cases h : i ∈ κ.C <;> simp only [h, not_true, not_false_iff, if_true, if_false, Option.elim_some, value_map] <;> rfl
theorem at_deliver (n y p i x) (h : m.description = some p) (h' : m.runs[n]? = some (i, some x)) : answerAt O d τ (.deliver n y) m =
    let o := run O () (Plain.step p (m.seed i) i x y); (o.bind (seen ·.1), { m with runs := m.runs.set n (i, o.bind (·.2)) }) := by
  simp only [answerAt, answer, h, h', value_map, ← run_still O τ.1 (calm_round ..)]; rfl
theorem at_deliver_none (n y) (h : ∀ i x, m.runs[n]? ≠ some (i, some x)) : answerAt O d τ (.deliver n y) m = (none, m) := by
  simp only [answerAt, answer]; split
  · exact absurd ‹_› (h _ _)
  · rfl
theorem at_recover (i y p) (h : m.description = some p) : answerAt O d τ (.recover i y) m = if i ∈ κ.C then (false, m) else
    let o := run O () (recover p (m.seed i) i y)
    (o.isSome, { m with processes := m.processes ++ o.toList, homes := m.homes ++ o.toList.map fun _ => .inl i }) := by
  by_cases c : i ∈ κ.C <;> simp only [answerAt, answer, h, c, not_true, not_false_iff, if_true, if_false, value_map,
    ← run_still O τ.1 (calm_recover ..)] <;> rfl
theorem at_ack (i gid) : answerAt O d τ (.ack i gid) m = (if i ∈ κ.C then none else run O () (Plain.sign (m.seed i) "ack" gid τ.1), m) := by
  by_cases c : i ∈ κ.C <;> simp only [answerAt, answer, c, not_true, not_false_iff, if_true, if_false, value_bind,
    value_sample, value_map, ← run_still O τ.1 (calm_sign ..)] <;> rfl
/-- The state after a step of process n. -/
def after (m : Outer φ κ) (n : ℕ) (gid : Dig) (i : Fin ρ.n) (st : Store ρ (world φ κ)) (t : List (Note (G φ κ))) : Outer φ κ :=
  { m with kept := update m.kept n st, log := t.map (gid, i, ·) ++ m.log }
theorem at_request (n y g a) (h : m.processes[n]? = some (g, a)) : answerAt O d τ (.request n y) m =
    let x := stepAt O g a τ.2 y (m.kept n); (x.1, after m n g.gid a.i x.2.1 x.2.2) := by
  simp only [answerAt, answer, h, value_map]; rfl
theorem at_request_none (n y) (h : m.processes[n]? = none) : answerAt O d τ (.request n y) m = (none, m) := by
  simp only [answerAt, answer, h]; rfl
theorem at_publish (k y q p) (h : m.description = some p) : answerAt O d τ (.requestRepair k y q) m =
    ((run O () (check p y)).filter fun _ => k < d ∧ q ∉ κ.C).elim (none, m) fun g =>
      let e := φ.ek (hk O (.mend (m.devices k) g.gid (.kem (q.val + 1))))
      (some e, { m with keys := once m.keys (k, g.gid, q), shown := (g.gid, q, e) :: m.shown }) := by
  simp only [answerAt, answer, value_map]
  erw [run_eq]
  simp only [run_bind, run_need, h, Option.bind_some, run_test, run_still O τ.1 (calm_check ..), repairKem, run_map, run_H, run_pure, Option.map_some]
  by_cases c : k < d ∧ q ∉ κ.C
  · rw [if_pos c]
    cases run O () (check p y) with
    | none => rfl
    | some g => simp only [c, Option.bind_some, Option.filter_some, and_self, not_false_iff, decide_true, if_true]; rfl
  · rw [if_neg c]; simp [c]
theorem at_give (n q ek g a h) (e : m.processes[n]? = some (g, a)) (e' : m.homes[n]? = some h) : answerAt O d τ (.help n q ek) m =
    if q ≠ a.i ∧ (q ∉ κ.C → (g.gid, q, ek) ∈ m.shown) then (run O () (Plain.give (h.elim m.seed m.devices) g.gid q a ek),
      { m with helped := if q ∉ κ.C then once m.helped (h, g.gid, a.i, q, ek) else m.helped }) else (none, m) := by
  simp only [answerAt, answer, e, e']
  rw [value_ite, value_map, ← run_still O τ.1 (calm_give ..)]
  exact ite_congr rfl (fun _ => rfl) fun _ => rfl
theorem at_take (k y q p) (l : List Bytes) (h : m.description = some p) (hl : l.length ≤ ρ.n) :
    answerAt O d τ (.restore k y q (l.filterMap (parcelOf q))) m = ((run O () (check p y)).filter fun _ => k < d ∧ q ∉ κ.C).elim (none, m) fun g =>
      ((restored O (m.devices k) g y.publicValues q l).bind fun x => run O () (Plain.rebox (m.devices k) g.gid q y.publicValues x),
        { m with keys := once m.keys (k, g.gid, q), restores := m.restores + 1 }) := by
  have ll : (l.filterMap (parcelOf (φ := φ) (κ := κ) q)).length ≤ ρ.n := (List.length_filterMap_le ..).trans hl
  have own : (l.filterMap (parcelOf (φ := φ) (κ := κ) q)).filter (·.1 ≠ q) = l.filterMap (parcelOf q) := List.filter_eq_self.2 fun x hx => by
    obtain ⟨b, -, hb⟩ := List.mem_filterMap.1 hx
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hb
    have := List.find?_some hj
    exact decide_eq_true (of_decide_eq_true this).1
  simp only [answerAt, answer, value_map]
  erw [run_eq, own]
  simp only [run_bind, run_need, h, Option.bind_some, run_test, run_still O τ.1 (calm_check ..), run_still O τ.1 (calm_kem ..),
    run_still O τ.1 (calm_offered ..), run_still O τ.1 (calm_tested ..), ll, and_true]
  by_cases c : k < d ∧ q ∉ κ.C
  swap; · rw [if_neg c]; simp [c]
  rw [if_pos c]
  cases run O () (check p y) with
  | none => rfl
  | some g =>
    simp only [c, Option.bind_some, Option.filter_some, and_self, not_false_iff, decide_true, if_true, Option.elim_some, restored, run_bind, run_pure]
    obtain ⟨e1, h1⟩ : ∃ e1, run O () (repairKem (m.devices k) g.gid q) = some e1 := ⟨_, by simp only [repairKem, run_map, run_H]; rfl⟩
    obtain ⟨e2, h2⟩ : ∃ e2, run O () (offered g.gid q e1.2 (l.filterMap (parcelOf q))) = some e2 := by
      simp only [offered, run_map]
      rw [run_mapM_some O () _ _ _ fun _ _ => by simp only [stream, run_bind, run_H, Option.bind_some, run_pure]; rfl]; exact ⟨_, rfl⟩
    obtain ⟨e3, h3⟩ : ∃ e3, run O () (tested y.publicValues e2) = some e3 := by
      rw [tested, run_mapM_some O () _ _ _ fun _ _ => by simp only [run_bind, run_seedId, Option.bind_some, run_pure]; rfl]; exact ⟨_, rfl⟩
    simp only [h1, h2, h3, Option.bind_some, run_lift, Option.getD_some]
    erw [run_eq]
    simp only [run_bind, run_need, run_still O τ.1 (calm_rebox ..), h]
theorem at_reload (k y q p b) (h : m.description = some p) : answerAt O d τ (.recoverDevice k y q b) m =
    (((run O () (reopen p (m.devices k) q y b)).filter fun _ => k < d ∧ q ∉ κ.C).bind fun x =>
      (run O () (load y.publicValues q (keys x.2))).map (x.1, ·)).elim (false, m) fun z =>
        (true, { m with processes := m.processes ++ [z], homes := m.homes ++ [.inr k] }) := by
  simp only [answerAt, answer, value_map]
  erw [run_eq]
  simp only [run_bind, run_need, h, Option.bind_some, run_test, run_still O τ.1 (calm_reopen ..), run_still O τ.1 (calm_load ..), run_pure]
  by_cases c : k < d ∧ q ∉ κ.C
  swap; · rw [if_neg c]; simp [c]
  rw [if_pos c]
  cases run O () (reopen p (m.devices k) q y b) with
  | none => rfl
  | some x =>
    simp only [c, Option.bind_some, Option.filter_some, and_self, not_false_iff, decide_true, if_true]
    cases run O () (load y.publicValues q (keys x.2)) <;> rfl

/-! ## The front on the model -/
theorem quiet (n) {y : Req ρ (world φ κ)} (h : Dry y) (τ τ' : Fresh) : answerAt O d τ (.request n y) m = answerAt O d τ' (.request n y) m := by
  cases e : m.processes[n]? with
  | none => rw [at_request_none O d τ m n y e, at_request_none O d τ' m n y e]
  | some x =>
    rw [at_request O d τ m n y x.1 x.2 e, at_request O d τ' m n y x.1 x.2 e, stepAt, stepAt, runAs_still O _ _ (still_session _ _ _ h),
      runAs_still O _ τ'.2 (still_session _ _ _ h)]
variable (t : Tables φ κ)
/-- The law of the program p on the model is the image of the fresh bytes. -/
def Drawn (p : Below φ κ α) : Prop :=
  fixed t (p.serve (Estimates.Repair.Model.host d (face φ κ)) m) = (unif Fresh).map fun τ => under t.oracles d τ p m
theorem drawn_elim {ι : Type} (o : Option ι) {p : Below φ κ α} {k : ι → Below φ κ α} (hp : Drawn d m t p) (hk : ∀ x, Drawn d m t (k x)) :
    Drawn d m t (o.elim p k) := by cases o; exacts [hp, hk _]
theorem drawn_ite (c : Prop) [Decidable c] {p q : Below φ κ α} (hp : Drawn d m t p) (hq : Drawn d m t q) : Drawn d m t (if c then p else q) := by
  split; exacts [hp, hq]
theorem drawn_pure (x : α) : Drawn d m t (pure x) := (PMF.map_const _ _).symm
theorem drawn_move (y : Move ρ (world φ κ)) (k : y.Reply → α) : Drawn d m t (k <$> move y) := by
  show fixed t (Prog.bind (down (answer d y m)) fun r => .ret (k r.1, r.2)) = _
  rw [fixed_bind', answer_law, PMF.bind_map]; rfl
theorem drawn_pair (n hd S cms sum ctx msg) (x : α) (sd : Seed → Fin ρ.n → Seed) (k : Seed → Option (Fin ρ.K → Bool) → α) :
    Drawn d m t (move (.request n (.reveal hd S cms sum ctx msg)) >>= fun y : Option Seed =>
      y.elim (pure x) fun own => k own <$> move (.request n (.sign hd (sd own)))) := by
  show fixed t (Prog.bind (down (answer d (.request n (.reveal hd S cms sum ctx msg)) m)) _) = _
  rw [fixed_bind', answer_law, PMF.bind_map]
  have q (τ) := quiet t.oracles d m n (y := .reveal hd S cms sum ctx msg) trivial τ (0, 0)
  simp only [comp_def, under_then, q]
  rw [PMF.bind_const]
  generalize answerAt t.oracles d (0, 0) _ m = r
  exact (show Drawn d r.2 t (Option.elim (α := Seed) r.1 (pure x) fun own => k own <$> move (.request n (.sign hd (sd own)))) from
    drawn_elim d _ t _ (drawn_pure d _ t x) fun own => drawn_move d _ t (.request n (.sign hd (sd own))) (k own))
theorem front_law (vk) (y : Call φ κ) (f : Front φ κ) : Drawn d m t (front vk (.inr y) f) := by
  cases y <;> simp only [front]
  case commit => exact drawn_ite d m t _ (drawn_move d m t _ _) (drawn_pure d m t _)
  case reveal => split; exacts [drawn_ite d m t _ (drawn_move d m t _ _) (drawn_pure d m t _), drawn_pure d m t _]
  case pair => split; exacts [drawn_ite d m t _ (drawn_pair d m t _ _ _ _ _ _ _ _ _ _) (drawn_pure d m t _), drawn_pure d m t _]
  case sign => split; exacts [drawn_move d m t _ _, drawn_pure d m t _]
  case respond => split; exacts [drawn_move d m t _ _, drawn_pure d m t _]
  all_goals first | exact drawn_move d m t _ _ | exact drawn_elim d m t _ (drawn_pure d m t _) fun _ => drawn_move d m t _ _
end Rime.Tie.Seeded.Play
