import Refine.Rime87.Proof.GameModel
import Refine.Rime87.Proof.SessionModel
import Mathlib.Combinatorics.Colex
/-! # The model's moves as expressions, with the stores and notes that they leave -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form] [Shown]
set_option linter.unusedSectionVars false
open Classical Function Finset Common Common.Hop Rime.Mldsa87.MaskedForm.Masked
attribute [local irreducible] keyCheck accept
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α δ : Type} (O : Oracles φ κ)
variable (g : Group (G φ κ)) (a : Held (G φ κ)) (v : δ) (st : Model.Store ρ (φ.world87 κ))

theorem step_offer (f : Seed) : step O g a f .offer st =
    (some (hs O (.handle f)), { st with offered := update st.offered (hs O (.handle f)) true }, [.offer]) := by
  simp only [step, Model.session]; rw [runAs_bind, runAs_offer]; rfl
theorem step_commit (f : Seed) (hd : Dig) (salt : Key) : step O g a f (.commit hd salt) st =
    if st.offered hd then
      if ∀ k, ((valuesAt O g a hd salt).nonce k).isSome then
        (some ((valuesAt O g a hd salt).commit, paddedAt g (valuesAt O g a hd salt), hs O (.handle f)),
          ⟨update (update st.offered hd false) (hs O (.handle f)) true, update st.committed hd (some (valuesAt O g a hd salt)), st.revealed⟩,
          [.offer, .commit])
      else (none, { st with offered := update st.offered hd false }, [.commit])
    else (none, st, []) := by
  simp only [step, Model.session]
  rw [runAs_ite, runAs_bind, runAs_values, runAs_ite, runAs_bind, runAs_offer]; rfl
theorem named_eq (S cms sum ctx msg) : named O g S cms sum ctx msg = sessionAt O g S cms sum ctx msg := rfl
theorem step_reveal (hd S cms sum ctx msg) (hi : a.i ∈ S.1) (hc : List.length ctx < 256) :
    step O g a v (.reveal hd S cms sum ctx msg) st = (st.committed hd).elim (none, st, []) fun x =>
      if cms a.i = x.commit then (some x.sd, ⟨st.offered, update st.committed hd none,
        update st.revealed hd (some (x, named O g S cms sum ctx msg))⟩, [.bind S (named O g S cms sum ctx msg).ssid (format ctx msg)])
      else (none, { st with committed := update st.committed hd none }, []) := by
  simp only [step, Model.session]
  cases st.committed hd with
  | none => rfl
  | some x =>
    simp only [hi, hc, and_self, if_true, Option.elim_some]
    rw [runAs_ite, runAs_bind, runAs_digest, runAs_bind, runAs_H]; rfl
theorem flag_bit {K : ℕ} (f : Fin K → Bool) (rest : Bytes) (k : Fin K) :
    ((flagBytes f ++ rest).getD (k.val / 8) 0).val.testBit (k.val % 8) = f k := by
  have hk : k.val / 8 < (K + 7) / 8 := by have := k.isLt; omega
  rw [List.getD_append _ _ _ _ (by simpa [flagBytes] using hk), flagBytes, List.getD_eq_getElem _ _ (by simpa using hk),
    List.getElem_map, List.getElem_range, Fin.val_ofNat, show 256 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]
  have inj : Set.InjOn (fun j : Fin K => j.val % 8) (univ.filter fun j : Fin K => j.val / 8 = k.val / 8 ∧ f j = true) :=
    fun i hi j hj e => by
      simp only [coe_filter, Set.mem_ofPred_eq] at hi hj e
      exact Fin.ext (by omega)
  have bit (s : Finset ℕ) (i : ℕ) : (∑ e ∈ s, 2 ^ e).testBit i = true ↔ i ∈ s := by
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
  rw [← sum_image (f := fun e => 2 ^ e) inj, decide_eq_true (Nat.mod_lt _ (by norm_num)), Bool.true_and, Bool.eq_iff_iff, bit]
  simp only [mem_image, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨j, ⟨h1, h2⟩, h3⟩ => (show j = k from Fin.ext (by omega)) ▸ h2, fun h => ⟨k, ⟨rfl, h⟩, rfl⟩⟩
theorem step_sign (hd sd) : step O g a v (.sign hd sd) st = (st.revealed hd).elim (none, st, []) fun x =>
    (signAt O g a x.2 x.1 sd, { st with revealed := update st.revealed hd none },
      (signAt O g a x.2 x.1 sd).elim [] fun z => [.answer x.2.ssid (answered O g x.2 sd (answerBytes z))]) := by
  cases h : st.revealed hd with
  | none => simp only [step, Model.session, h]; rfl
  | some x =>
    obtain ⟨x, c⟩ := x
    have pads : ∑ j, (opensAt O g c sd j).2 = ∑ j ∈ c.S.1, (hs O (.commit g.gid j (sd j))).2 := by
      rw [← sum_subset (subset_univ c.S.1) fun j _ hj => by simp [opensAt, hj]]
      exact sum_congr rfl fun j hj => by simp [opensAt, hj]
    have pk (pad) : value (oracle O) () (picks g hf c pad) = picksAt O g c pad := by simp only [picks, value_each]; rfl
    have one : (step O g a v (.sign hd sd) st).1 = _ := session_sign O g a v st c hd x sd h
    generalize hr : step O g a v (.sign hd sd) st = r at one ⊢
    simp only [step, Model.session, h] at hr
    rw [runAs_bind, runAs_each] at hr
    erw [show (fun j => runAs O a v (if j ∈ c.S.1 then Masked.H (.commit g.gid j (sd j)) else pure (c.commits j, 0))) =
      opensAt O g c sd from funext fun j => by rw [runAs_ite]; rfl] at hr
    rw [runAs_ite, runAs_bind, runAs_picks, runAs_ite, runAs_bind, runAs_bind] at hr
    simp only [Option.elim_some, ← one, ← hr]
    split
    · split
      · simp only [runAs_pure, Option.elim_some, answered, pk, ← pads, answerBytes, flag_bit]
        generalize runAs O a v (each _ _) = z
        generalize picksAt O g c _ = p
        refine congrArg (fun l => (some z, _, [Note.answer c.ssid l])) (List.filterMap_congr fun k _ => ?_)
        cases z k <;> simp
      · rfl
    · rfl
theorem still_session {y : Req ρ (φ.world87 κ)} (h : (y matches .reveal ..) ∨ (y matches .sign ..)) : NoDraw (Model.session g a.toShare y st) := by
  have picks (c p) : NoDraw (Masked.picks g (Masked.fips (ρ := ρ) (W := φ.world87 κ)) c p) :=
    noDraw_each fun _ => still_steer (fun _ => noDraw_call _) _ _ _ _ _
  have mu (k m) : NoDraw (digest (Masked.fips (ρ := ρ) (W := φ.world87 κ)) k m) := still_digest (fun _ => noDraw_call _) _ _
  cases y <;> simp only [Model.session]
  · simp at h
  · simp at h
  all_goals
    simp only [Masked.H]
    repeat' with_reducible first
      | exact noDraw_pure _ | exact noDraw_call _ | exact still_share _ _ _ _ _ _
      | exact picks _ _ | exact mu _ _ | intro _ | apply still_ite | apply noDraw_bind | apply noDraw_each | apply still_elim | split

/-! ## Moves -/
variable (τ : Key × Seed) (m : Model.State ρ (φ.world87 κ))
theorem run_still {γ : Type} (w : γ) {y : Y (T φ κ) α} (h : Calm y) : run O w y = run O () y := value_noDraw _ _ _ _ h.still
theorem at_name (p) : answerAt O τ (.name p) m = ((), if m.description = none ∧ Names p ∧ ∀ j ∉ κ.C, m.vk j = some (p.keys j)
    then { m with description := p } else m) := by
  simp only [answerAt, Model.answer, value_pure, Names, and_assoc]
  exact congrArg (Prod.mk ()) (ite_congr rfl (fun _ => rfl) fun _ => rfl)
theorem at_start (i) : answerAt O τ (.start i) m = m.description.elim (none, m) fun p => if i ∈ κ.C then (none, m) else
    let o := run O τ.1 (Model.round1 p (m.seed i) i); (o.map (·.1), { m with runs := m.runs ++ [(i, o.map (·.2))] }) := by
  simp only [answerAt, Model.answer]
  cases m.description with
  | none => rfl
  | some p => by_cases h : i ∈ κ.C <;> simp only [h, not_true, not_false_iff, if_true, if_false, Option.elim_some, value_bind] <;> rfl
theorem at_deliver (n r p i x) (h : m.description = some p) (h' : m.runs[n]? = some (i, some x)) : answerAt O τ (.deliver n r) m =
    let o := run O () (Model.round tests p (m.seed i) i x r); (o.map (·.1), { m with runs := m.runs.set n (i, o.bind (·.2)) }) := by
  simp only [answerAt, Model.answer, h, h', value_bind, ← run_still O τ.1 (calm_round ..)]; rfl
theorem at_deliver_none (n r) (h : ∀ i x, m.runs[n]? ≠ some (i, some x)) : answerAt O τ (.deliver n r) m = (none, m) := by
  simp only [answerAt, Model.answer]; split
  · exact absurd ‹_› (h _ _)
  · rfl
theorem at_recover (i r p) (h : m.description = some p) : answerAt O τ (.recover i r) m = if i ∈ κ.C then (false, m) else
    let o := run O () (recover p (m.seed i) i r); (o.isSome, { m with processes := m.processes ++ o.toList }) := by
  by_cases c : i ∈ κ.C <;> simp only [answerAt, Model.answer, h, c, not_true, not_false_iff, if_true, if_false, value_bind,
    ← run_still O τ.1 (calm_recover ..)] <;> rfl
theorem at_ack (i gid) : answerAt O τ (.ack i gid) m =
    (if i ∈ κ.C then none else run O () (Model.identitySign (m.seed i) "ack" gid τ.1), m) := by
  by_cases c : i ∈ κ.C <;> simp only [answerAt, Model.answer, c, not_true, not_false_iff, if_true, if_false, value_bind,
    value_sample, value_map, ← run_still O τ.1 (calm_sign ..)] <;> rfl
/-- The state after a step of process n. -/
def after (m : Model.State ρ (φ.world87 κ)) (n : ℕ) (gid : Dig) (i : Fin ρ.n) (st : Model.Store ρ (φ.world87 κ)) (l : List (Note (G φ κ))) :
    Model.State ρ (φ.world87 κ) := { m with kept := update m.kept n st, log := l.map (gid, i, ·) ++ m.log }
theorem at_request (n y g a) (h : m.processes[n]? = some (g, a)) : answerAt O τ (.request n y) m =
    let r := step O g a τ.2 y (m.kept n); (r.1, after m n g.gid a.i r.2.1 r.2.2) := by
  simp only [answerAt, Model.answer, h, value_map]; rfl
theorem at_request_none (n y) (h : m.processes[n]? = none) : answerAt O τ (.request n y) m = (none, m) := by
  simp only [answerAt, Model.answer, h]; rfl

/-! ## The front on the model -/
/-- The value of a program of the front that sends moves alone. -/
def under : Below φ κ α → Model.State ρ (φ.world87 κ) → α × Model.State ρ (φ.world87 κ)
  | .ret x, m => (x, m)
  | .draw p k, m => under (k p.support_nonempty.some) m
  | .ask (.inl (.inl _)) k, m => under (k fun _ => 0) m
  | .ask (.inl (.inr _)) k, m => under (k fun _ => 0) m
  | .ask (.inr y) k, m => under (k (answerAt O τ y m).1) (answerAt O τ y m).2
theorem under_pure (x : α) : under O τ (pure x) m = (x, m) := rfl
theorem under_map (y : Model.Move ρ (φ.world87 κ)) (f : y.Reply → α) :
    under O τ (@Functor.map (Below φ κ) _ (no_index y.Reply) α f (move y)) m = (f (answerAt O τ y m).1, (answerAt O τ y m).2) := rfl
theorem under_bind (y : Model.Move ρ (φ.world87 κ)) (f : y.Reply → Below φ κ α) :
    under O τ (@Bind.bind (Below φ κ) _ (no_index y.Reply) α (move y) f) m = under O τ (f (answerAt O τ y m).1) (answerAt O τ y m).2 := rfl
variable (t : Tables φ κ)
theorem map_law (y : Model.Move ρ (φ.world87 κ)) (f : y.Reply → α) : fixed t ((f <$> move y).serve (Model.host tests (face φ κ)) m) =
    (unif (Key × Seed)).map fun τ => under t.oracles τ (f <$> move y) m := by
  show fixed t (Prog.bind ((Model.answer tests y m).via (face φ κ).text) fun r => .ret (f r.1, r.2)) = _
  rw [fixed_bind', answer_law, PMF.bind_map]; rfl
theorem pure_law (x : α) : fixed t ((pure x : Below φ κ α).serve (Model.host tests (face φ κ)) m) =
    (unif (Key × Seed)).map fun τ => under t.oracles τ (pure x) m := (PMF.map_const _ _).symm
theorem quiet (n) {y : Req ρ (φ.world87 κ)} (h : (y matches .reveal ..) ∨ (y matches .sign ..)) (τ τ' : Key × Seed) :
    answerAt O τ (.request n y) m = answerAt O τ' (.request n y) m := by
  cases e : m.processes[n]? with
  | none => rw [at_request_none O τ m n y e, at_request_none O τ' m n y e]
  | some x =>
    rw [at_request O τ m n y x.1 x.2 e, at_request O τ' m n y x.1 x.2 e, show step O x.1 x.2 τ.2 y _ = step O x.1 x.2 τ'.2 y _ from
      value_noDraw _ _ _ _ (noDraw_via (still_session _ _ _ h) fun x => by cases x <;> first | exact noDraw_call _ | exact noDraw_pure _)]
theorem front_law (vk) (y : Call φ κ) (f : Front φ κ) : fixed t ((front vk (.inr y) f).serve (Model.host tests (face φ κ)) m) =
    (unif (Key × Seed)).map fun τ => under t.oracles τ (front vk (.inr y) f) m := by
  cases y <;> simp only [front, Option.elim]
  case pair n b u c e =>
    split
    swap
    · exact pure_law m t _
    split
    · rename_i i hd S cms sum ctx msg _ _
      show fixed t (Prog.bind ((Model.answer tests (.request n (.reveal hd S cms sum ctx msg)) m).via (face φ κ).text) _) = _
      rw [fixed_bind', answer_law, PMF.bind_map]
      have q (τ) := quiet t.oracles m n (y := .reveal hd S cms sum ctx msg) (by simp) τ (0, 0)
      rw [show (fun τ => under t.oracles τ (move (.request n (.reveal hd S cms sum ctx msg)) >>= _) m) = _ from
        funext fun τ => (under_bind t.oracles τ m _ _).trans (by rw [q τ])]
      simp only [comp_def, q]
      rw [PMF.bind_const]
      generalize answerAt t.oracles (0, 0) _ m = r
      obtain ⟨_ | own, m'⟩ := r
      · exact pure_law m' t (none, f)
      · exact map_law m' t (.request n (.sign hd _)) _
    · exact pure_law m t _
  all_goals repeat' split
  all_goals first | exact map_law m t _ _ | exact pure_law m t _
end Rime.Mldsa87.MaskedForm.Tie
