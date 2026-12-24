import Refine.Rime.Proof.Gated.GameDraws
import Refine.Rime.Proof.GameSteps
/-! # Bound sessions: the model's moves as expressions -/
noncomputable section
namespace Rime.Tie.Gated.Play
variable [Form]
set_option linter.unusedSectionVars false
open Classical Function Finset Common Common.Hop
attribute [local irreducible] keyCheck accept
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α β δ : Type} (O : Oracles φ κ)
variable (g : Group (G φ κ)) (a : Held (G φ κ)) (v : δ) (st : Store φ κ)

/-- What a signer that holds a reads at a call. -/
def reads (x : Ask (G φ κ) (BoundSessions.Masked.Point ρ (φ.world κ))) : x.Reply BoundSessions.Masked.Point.Ans :=
  value (oracle O) () ((holding a).answer (T := T φ κ) x)
theorem step_eq (y : Req φ κ) : step O g a v y st = value (reads O a) v (BoundSessions.Model.session g a.toShare y st) := by
  rw [step, value_via]; congr 1; funext x; cases x <;> rfl
theorem step_offer (f : Seed) : step O g a f .offer st =
    (some (hs O (.handle f)), { st with offered := update st.offered (hs O (.handle f)) true }, [.offer]) := by
  rw [step_eq]
  show value _ f ((sample (unif Seed) >>= _) >>= _) = _
  rw [value_bind, value_bind, value_sample]; rfl
/-- The values of a commitment, and the padded cells. -/
def valuesOf (f : Seed) (hd : Dig) (salt : Key) (S : SignerSet (G φ κ)) (hds : Fin ρ.n → Dig) : Masked.Values ρ :=
  value (reads O a) f (BoundSessions.Masked.values g a.toShare hd (⟨salt, S, (hds ·)⟩, f))
theorem step_commit (f : Seed) (hd salt S hds) (h : a.i ∈ S.1 ∧ hds a.i = hd) : step O g a f (.commit hd salt S hds) st =
    if st.offered hd then
      if ∀ k, ((valuesOf O g a f hd salt S hds).nonce k).isSome then
        (some ((valuesOf O g a f hd salt S hds).commit, paddedAt g (valuesOf O g a f hd salt S hds), hs O (.handle f)),
          ⟨update (update st.offered hd false) (hs O (.handle f)) true,
            update st.committed hd (some (valuesOf O g a f hd salt S hds, S, hds)), st.revealed⟩, [.offer, .commit])
      else (none, { st with offered := update st.offered hd false }, [.commit])
    else (none, st, []) := by
  rw [step_eq]
  simp only [BoundSessions.Model.session, BoundSessions.Masked.step, BoundSessions.Model.free, h, and_true]
  rw [value_ite, value_bind, value_sample, value_bind, value_ite, value_bind]; rfl
/-- The session that Reveal keeps, and its reply. -/
def sessionOf (S : SignerSet (G φ κ)) (cms : Fin ρ.n → Dig) (sum : Masked.Wraps ρ) (ctx msg : Bytes) (hds : Fin ρ.n → Dig) : Session φ κ :=
  let z := named O g S cms sum ctx msg hds; ⟨S, z.mu, z.ssid, cms, sum, hds⟩
def valueOf (x : Masked.Values ρ) (S : SignerSet (G φ κ)) (ssid : Dig) : Seed × (Fin ρ.n → B 80) :=
  (BoundSessions.Masked.gated x.sd (value (reads O a) () (BoundSessions.Masked.tags BoundSessions.Masked.pair a.i S (number (G := G φ κ)) ssid)),
    value (reads O a) () (BoundSessions.Masked.tags BoundSessions.Masked.pair a.i S (fun _ => number a.i) ssid))
theorem step_reveal (hd S cms sum ctx msg) (hi : a.i ∈ S.1) (hc : List.length ctx < 256) :
    step O g a v (.reveal hd S cms sum ctx msg) st = (st.committed hd).elim (none, st, []) fun x => if x.2.1 = S then
      if cms a.i = x.1.commit then (some (valueOf O a x.1 S (named O g S cms sum ctx msg x.2.2).ssid), ⟨st.offered, update st.committed hd none,
        update st.revealed hd (some (x.1, sessionOf O g S cms sum ctx msg x.2.2))⟩,
        [.bind S (named O g S cms sum ctx msg x.2.2).ssid (format ctx msg)])
      else (none, { st with committed := update st.committed hd none }, []) else (none, st, []) := by
  rw [step_eq, value_noDraw _ v () _ (still_session g _ (by simp) st)]
  simp only [BoundSessions.Model.session, BoundSessions.Masked.step, BoundSessions.Model.free]
  cases st.committed hd with
  | none => rfl
  | some x =>
    obtain ⟨x, S', hds⟩ := x
    simp only [hi, hc, and_true, if_true, Option.elim_some]
    rw [value_ite, value_ite, value_bind, value_bind, value_bind, value_bind]
    simp only [digest, value_bind, value_pure, sessionOf, named]; rfl
theorem step_sign (hd sd tags) : step O g a v (.sign hd sd tags) st = (st.revealed hd).elim (none, st, []) fun x =>
    ((step O g a () (.sign hd sd tags) st).1, { st with revealed := update st.revealed hd none },
      (step O g a () (.sign hd sd tags) st).1.elim [] fun z => [.answer x.2.ssid (answered O g (bare x.2) sd (answerBytes z))]) := by
  rw [step_eq, step_eq, value_noDraw _ v () _ (still_session g _ (by simp) st)]
  cases h : st.revealed hd with
  | none => simp only [BoundSessions.Model.session, BoundSessions.Masked.step, h]; rfl
  | some x =>
    obtain ⟨x, c⟩ := x
    have pads : ∑ j, (value (reads O a) () (if j ∈ c.S.1 then BoundSessions.Masked.H (.commit g.gid j (sd j)) else pure (c.commits j, 0))).2 =
        ∑ j ∈ c.S.1, (Tie.hs O (.commit g.gid j (sd j))).2 := by
      rw [← sum_subset (subset_univ c.S.1) fun j _ hj => by rw [if_neg hj]; rfl]
      exact sum_congr rfl fun j hj => by rw [if_pos hj]; rfl
    have pk (pad) : value (reads O a) () (BoundSessions.Masked.picks g BoundSessions.Masked.fips c pad) =
        value (Tie.oracle O) () (Masked.picks g hf (bare c) pad) := by
      simp only [BoundSessions.Masked.picks, Masked.picks, value_each, steer, value_bind, value_map, value_pure]; rfl
    simp only [BoundSessions.Model.session, BoundSessions.Masked.step, h, Option.elim_some]
    rw [value_bind, value_each, value_ite, value_bind, value_ite, value_bind, pads, pk, value_ite, value_bind, value_bind]
    split
    · split
      · split
        · simp only [value_pure, Option.elim_some, answered, answerBytes, flag_bit]
          generalize value (reads O a) () (each _ _) = z
          refine congrArg (fun l => (some z, _, [Note.answer c.ssid l])) (List.filterMap_congr fun k _ => ?_)
          cases z k <;> simp [bare]
        · rfl
      · rfl
    · rfl

/-! ## Moves -/
variable (τ : Key × Seed) (m : Table φ κ)
theorem run_still {γ : Type} (w : γ) {y : BoundSessions.Y (T φ κ) α} (h : Calm y) : run O w y = run O () y := value_noDraw _ _ _ _ h.still
theorem run_bind (y : BoundSessions.Y (T φ κ) α) (f : α → BoundSessions.Y (T φ κ) β) :
    run O v (y >>= f) = (run O v y).bind fun a => run O v (f a) := by
  show value _ v (y.run >>= _) = _
  rw [value_bind]; cases h : value (oracle O) v y.run <;> simp only [run, h] <;> rfl
theorem at_name (p) : answerAt O τ (.name p) m = ((), if m.description = none ∧ Names p ∧ ∀ j ∉ κ.C, m.vk j = some (p.keys j)
    then { m with description := p } else m) := by
  simp only [answerAt, BoundSessions.Model.answer, value_pure, Names, and_assoc]
  exact congrArg (Prod.mk ()) (ite_congr rfl (fun _ => rfl) fun _ => rfl)
theorem at_start (i) : answerAt O τ (.start i) m = m.description.elim (none, m) fun p => if i ∈ κ.C then (none, m) else
    let o := run O τ.1 (BoundSessions.Model.round1 p (m.seed i) i); (o.map (·.1), { m with runs := m.runs ++ [(i, o.map (·.2))] }) := by
  simp only [answerAt, BoundSessions.Model.answer]
  cases m.description with
  | none => rfl
  | some p => by_cases h : i ∈ κ.C <;> simp only [h, not_true, not_false_iff, if_true, if_false, Option.elim_some, value_bind] <;> rfl
theorem at_deliver (n r p i x) (h : m.description = some p) (h' : m.runs[n]? = some (i, some x)) : answerAt O τ (.deliver n r) m =
    let o := run O () (BoundSessions.Model.round tests p (m.seed i) i x r); (o.map (·.1), { m with runs := m.runs.set n (i, o.bind (·.2)) }) := by
  simp only [answerAt, BoundSessions.Model.answer, h, h', value_bind, ← run_still O τ.1 (calm_round ..)]; rfl
theorem at_deliver_none (n r) (h : ∀ i x, m.runs[n]? ≠ some (i, some x)) : answerAt O τ (.deliver n r) m = (none, m) := by
  simp only [answerAt, BoundSessions.Model.answer]; split
  · exact absurd ‹_› (h _ _)
  · rfl
theorem at_recover (same : Same) (i r p) (h : m.description = some p) : answerAt O τ (.recover i r) m = if i ∈ κ.C then (false, m) else
    let o := Tie.run O () (recover p (m.seed i) i r)
    (o.isSome, { m with processes := m.processes ++ (o.map fun z => (z.1, holding z.2)).toList }) := by
  have e := (same φ κ O p (m.seed i) i r "" 0 0).2.1
  rw [← run_still O τ.1 (calm_recover ..), run] at e
  by_cases c : i ∈ κ.C <;> simp only [answerAt, BoundSessions.Model.answer, h, c, not_true, not_false_iff, if_true, if_false, value_bind]
  · rfl
  · rw [e, value_pure, Option.isSome_map]
theorem at_ack (i gid) : answerAt O τ (.ack i gid) m =
    (if i ∈ κ.C then none else Tie.run O () (Model.identitySign (m.seed i) "ack" gid τ.1), m) := by
  rw [show Tie.run O () (Model.identitySign (m.seed i) "ack" gid τ.1) =
    run O () (BoundSessions.Model.identitySign (m.seed i) "ack" gid τ.1) from rfl]
  by_cases c : i ∈ κ.C <;> simp only [answerAt, BoundSessions.Model.answer, c, not_true, not_false_iff, if_true, if_false, value_bind,
    value_sample, value_map, ← run_still O τ.1 (calm_sign ..)] <;> rfl
def after (m : Table φ κ) (n : ℕ) (gid : Dig) (i : Fin ρ.n) (st : Store φ κ) (l : List (Note (G φ κ))) : Table φ κ :=
  { m with kept := update m.kept n st, log := l.map (gid, i, ·) ++ m.log }
theorem at_request (n y g a) (h : m.processes[n]? = some (g, holding a)) : answerAt O τ (.request n y) m =
    let r := step O g a τ.2 y (m.kept n); (r.1, after m n g.gid a.i r.2.1 r.2.2) := by
  simp only [answerAt, BoundSessions.Model.answer, h, value_map]; rfl
theorem at_request_none (n y) (h : m.processes[n]? = none) : answerAt O τ (.request n y) m = (none, m) := by
  simp only [answerAt, BoundSessions.Model.answer, h]; rfl
def loose (a : BoundSessions.Held (G φ κ)) : Held (G φ κ) := ⟨a.toShare, a.rootKey, a.pairKeys⟩

/-! ## The front on the model -/
def under : Below φ κ α → Table φ κ → α × Table φ κ
  | .ret x, m => (x, m)
  | .draw p k, m => under (k p.support_nonempty.some) m
  | .ask (.inl (.inl _)) k, m => under (k fun _ => 0) m
  | .ask (.inl (.inr _)) k, m => under (k fun _ => 0) m
  | .ask (.inr y) k, m => under (k (answerAt O τ y m).1) (answerAt O τ y m).2
theorem under_pure (x : α) : under O τ (pure x) m = (x, m) := rfl
theorem under_map (y : Move φ κ) (f : y.Reply → α) :
    under O τ (@Functor.map (Below φ κ) _ (no_index y.Reply) α f (move y)) m = (f (answerAt O τ y m).1, (answerAt O τ y m).2) := rfl
theorem under_bind (y : Move φ κ) (f : y.Reply → Below φ κ α) :
    under O τ (@Bind.bind (Below φ κ) _ (no_index y.Reply) α (move y) f) m = under O τ (f (answerAt O τ y m).1) (answerAt O τ y m).2 := rfl
variable (t : Tables φ κ)
theorem map_law (y : Move φ κ) (f : y.Reply → α) : fixed t ((f <$> move y).serve (BoundSessions.Model.host tests (face φ κ)) m) =
    (unif (Key × Seed)).map fun τ => under t.oracles τ (f <$> move y) m := by
  show fixed t (Prog.bind ((BoundSessions.Model.answer tests y m).via (face φ κ).text) fun r => .ret (f r.1, r.2)) = _
  rw [fixed_bind', answer_law, PMF.bind_map]; rfl
theorem pure_law (x : α) : fixed t ((pure x : Below φ κ α).serve (BoundSessions.Model.host tests (face φ κ)) m) =
    (unif (Key × Seed)).map fun τ => under t.oracles τ (pure x) m := (PMF.map_const _ _).symm
theorem quiet (n) {y : Req φ κ} (h : (y matches .reveal ..) ∨ (y matches .sign ..)) (τ τ' : Key × Seed) :
    answerAt O τ (.request n y) m = answerAt O τ' (.request n y) m := by
  cases e : m.processes[n]? with
  | none => rw [at_request_none O τ m n y e, at_request_none O τ' m n y e]
  | some x =>
    rw [at_request O τ m n y x.1 (loose x.2) e, at_request O τ' m n y x.1 (loose x.2) e, step_eq, step_eq,
      value_noDraw _ τ.2 τ'.2 _ (still_session _ _ (y := y) (by cases y <;> simp_all) _)]
theorem front_law (vk) (y : Call φ κ) (f : Front φ κ) : fixed t ((front vk (.inr y) f).serve (BoundSessions.Model.host tests (face φ κ)) m) =
    (unif (Key × Seed)).map fun τ => under t.oracles τ (front vk (.inr y) f) m := by
  cases y <;> simp only [front, Option.elim]
  case pair n b u c e =>
    split
    swap
    · exact pure_law m t _
    split
    · rename_i i hd S cms sum ctx msg _ _
      show fixed t (Prog.bind ((BoundSessions.Model.answer tests (.request n (.reveal hd S cms sum ctx msg)) m).via (face φ κ).text) _) = _
      rw [fixed_bind', answer_law, PMF.bind_map]
      have q (τ) := quiet t.oracles m n (y := .reveal hd S cms sum ctx msg) (by simp) τ (0, 0)
      rw [show (fun τ => under t.oracles τ (move (.request n (.reveal hd S cms sum ctx msg)) >>= _) m) = _ from
        funext fun τ => (under_bind t.oracles τ m _ _).trans (by rw [q τ])]
      simp only [comp_def, q]
      rw [PMF.bind_const]
      generalize answerAt t.oracles (0, 0) _ m = r
      obtain ⟨_ | own, m'⟩ := r
      · exact pure_law m' t (none, f.mark n 1 hd true)
      · exact map_law m' t (.request n (.sign hd _ _)) _
    · exact pure_law m t _
  all_goals repeat' split
  all_goals first | exact map_law m t _ _ | exact pure_law m t _
end Rime.Tie.Gated.Play
