import Refine.RimeStamped.Statement.Game
import Refine.RimeStamped.Proof.GameSteps
/-! # The model's side of the game at fixed tables -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm someShown
open Classical Function MeasureTheory Common Common.Hop
open MaskedForm.Tie (value_pure value_ret value_call value_sample value_bind value_map value_each value_ite value_via value_noDraw)
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α β δ : Type}
section
variable (g : Tables φ κ)
theorem text_value (v : δ) (z : Ora (T φ κ)) : value g v ((face φ κ).text z) = oracle g.oracles z := by
  cases z with
  | a rho =>
    have (p : Wide.Spot) : (g.oracles.shake128 (spotBytes p)).cut 0 1344 = g (.inl p) := by
      have e : ∃ p', spotBytes p' = spotBytes p := ⟨p, rfl⟩
      simp only [Tables.oracles, dif_pos e]; rw [spotBytes_injective e.choose_spec]; exact cut_stream _
    show value g v (Wide.expandA Wide.shake rho >>= fun a => Prog.ret a) = _
    simp only [value_bind, value_ret, Wide.expandA, value_each, Wide.shake]
    funext r s; simp only [oracle, MaskedForm.Tie.Oracles.matrix, this]; rfl
  | _ => rfl
attribute [local irreducible] each in
theorem text_still (z : Ora (T φ κ)) : NoDraw ((face φ κ).text z) := by
  cases z with
  | a rho =>
    show NoDraw (Wide.expandA Wide.shake rho >>= fun a => Prog.ret a)
    unfold Wide.expandA
    refine noDraw_bind (noDraw_each (n := 8) fun r => noDraw_each (n := 7) fun s => ?_) fun _ => trivial
    exact fun _ => trivial
  | _ => exact fun _ => trivial
theorem value_text (v : δ) (p : X (T φ κ) α) : value g v (p.via (face φ κ).text) = value (oracle g.oracles) v p := by
  rw [value_via]; simp only [text_value]
theorem law_once [Fintype δ] [Nonempty δ] {p : X (T φ κ) α} (h : Once δ p) :
    fixed g (p.via (face φ κ).text) = (unif δ).map fun v => value (oracle g.oracles) v p := by
  rw [once_law g _ (once_via text_still h)]; simp only [value_text]
theorem law_still {p : X (T φ κ) α} (h : NoDraw p) : fixed g (p.via (face φ κ).text) = .pure (value (oracle g.oracles) () p) := by
  rw [still_law g () _ (noDraw_via h text_still), value_text]

/-- The model's answer to a move on the fresh bytes τ. -/
def answerAt (O : Oracles φ κ) (τ : Key × Seed) : (y : Model.Move ρ (φ.world87 κ)) → Model.State ρ (φ.world87 κ) → y.Reply × Model.State ρ (φ.world87 κ)
  | .request n y, m => value (oracle O) τ.2 (Model.answer tests (.request n y) m)
  | y, m => value (oracle O) τ.1 (Model.answer tests y m)
theorem answer_law (y : Model.Move ρ (φ.world87 κ)) (m : Model.State ρ (φ.world87 κ)) :
    fixed g ((Model.answer tests y m).via (face φ κ).text) = (unif (Key × Seed)).map fun τ => answerAt g.oracles τ y m := by
  have k (h : Once Key (Model.answer tests y m)) : fixed g ((Model.answer tests y m).via (face φ κ).text) =
      (unif (Key × Seed)).map fun τ => value (oracle g.oracles) τ.1 (Model.answer tests y m) := by
    rw [law_once g h, ← unif_fst, PMF.map_comp]; rfl
  cases y with
  | request n y =>
    have h : Once Seed (Model.answer tests (.request n y) m) := by
      simp only [Model.answer]; split
      · exact once_map (once_via (still_answer _) (once_map (once_via still_route (once_step _ _ _ _ _))))
      · trivial
    rw [law_once g h, ← unif_snd, PMF.map_comp]; simp only [answerAt, Function.comp_def]
  | «name» p => exact k trivial
  | drop => exact k trivial
  | start i => exact k (by simp only [Model.answer]; repeat' split
                           exacts [once_early (once_round1 _ _ _) fun _ => trivial, trivial, trivial])
  | deliver n r => exact k (by simp only [Model.answer]; split
                               exacts [once_of_still (noDraw_bind (calm_round ..).still fun _ => trivial), trivial])
  | recover i r => exact k (by simp only [Model.answer]; repeat' split
                               exacts [once_of_still (noDraw_bind (calm_recover ..).still fun _ => trivial), trivial, trivial])
  | ack i gid => exact k (by simp only [Model.answer]; split
                             exacts [once_early once_sample fun _ => noDraw_map _ (calm_sign ..).still, trivial])
end

/-! ## Moves -/
variable (O : Oracles φ κ)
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
    let t := (m.kept n).take y; let r := step O g a τ.2 y t.2.1; (r.1, after m n g.gid a.i (t.2.2.put t.1 r.2.1) r.2.2) := by
  simp only [answerAt, Model.answer, h, value_map]
  have e {β γ : Type} (f : β → γ) (p : Prog (Ask (G φ κ) (T φ κ).P) (Ask.Reply (T φ κ).A) β) : value (oracle O) τ.2 ((f <$> p).via (a.answer (T := T φ κ))) =
      f (value (oracle O) τ.2 (p.via (a.answer (T := T φ κ)))) := by rw [value_via, value_map, value_via]
  rw [Model.session]; erw [e]; rfl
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
theorem under_drop (f : Front φ κ) (n j b gid i) : under O τ (drop f n j b) m = ((none, f), after m n gid i ((m.kept n).drop (handle b) j) []) := rfl
variable (t : Tables φ κ)
theorem map_law (y : Model.Move ρ (φ.world87 κ)) (f : y.Reply → α) : fixed t ((f <$> move y).serve (Model.host tests (face φ κ)) m) =
    (unif (Key × Seed)).map fun τ => under t.oracles τ (f <$> move y) m := by
  show fixed t (Prog.bind ((Model.answer tests y m).via (face φ κ).text) fun r => .ret (f r.1, r.2)) = _
  rw [fixed_bind', answer_law, PMF.bind_map]; rfl
theorem pure_law (x : α) : fixed t ((pure x : Below φ κ α).serve (Model.host tests (face φ κ)) m) =
    (unif (Key × Seed)).map fun τ => under t.oracles τ (pure x) m := (PMF.map_const _ _).symm
theorem front_law (vk) (y : Call φ κ) (f : Front φ κ) : fixed t ((front vk (.inr y) f).serve (Model.host tests (face φ κ)) m) =
    (unif (Key × Seed)).map fun τ => under t.oracles τ (front vk (.inr y) f) m := by
  cases y <;> simp only [front, Option.elim, drop]
  all_goals repeat' split
  all_goals first | exact map_law m t _ _ | exact pure_law m t _
end Rime.Mldsa87.StampedTie
