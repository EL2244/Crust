import Graupel.Proof.Resharing.TopLast
import Graupel.Reshare.Strong.Witness.Trace
import Graupel.Witness.IdealKeygen.Resharing.Ideal
import Graupel.Witness.Strong.Release.Points
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: the controls that hold for each run -/
noncomputable section
namespace Graupel.Reshare.Strong.Control
open Classical Function Common Common.Threshold
open Graupel.Control (Sure sure_map sure_bind sure_skip sure_all sure_pure chance_zero Opens Kernel forged)
open Graupel.OneMore.Up (Fine yields_accepts)
open Graupel.Release.Marks.Up (pointVal spot)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Reshare.Control (inner Shape)
open Graupel.Reshare.AfterKeygen.Control (signed)
open Graupel.Reshare.Release (Entry)
open Graupel.Reshare.AfterKeygen (dealing)
open Graupel.Tamper (bm)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {g : (z : Oracles) → z.Ans} {Q α β γ : Type} {R : Q → Type}
attribute [local irreducible] rings Proof.Signer.least offsetPoint firstGood

/-! ## The goals at a fixed table -/
section
variable {l : List (Entry L)} {w : Log (scheme F)}
theorem sure_value {p : Prog Oracles Oracles.Ans α} {a} (e : fixed g p = .pure a) : Sure g p (· = a) :=
  Graupel.Control.Trace.sure_of fun _ m => (PMF.mem_support_pure_iff ..).1 (e ▸ m)
theorem sure_point (a) : Sure g (pointGoal F l a w) (· = Off (inner g) l w a) := sure_value (fixed_pointGoal ..)
theorem sure_picked (h msg) : Sure g (picked l w h msg) (· = pickedVal (inner g) l w msg h) := sure_value (fixed_picked ..)
theorem sure_valid (f) : Sure g ((model F).valid w 4 f)
    (· = (Fine (fun y => inner g (.H y)) f.origin.key f.msg f.sig ∧ (model F).Protects w true f.origin)) :=
  Sure.next (sure_value (yields_accepts (ev := fixed g) (fun _ _ => rfl) _ _ _).fixed) rfl
theorem sure_off (f) : Sure g (offPick F l f w) (· = ((Fine (fun y => inner g (.H y)) f.origin.key f.msg f.sig ∧
    (model F).Protects w true f.origin) ∧ spot (inner g) f.origin.key f.msg f.sig ∉ pickedVal (inner g) l w f.msg f.origin)) :=
  (sure_valid f).next (Sure.next (sure_value (Sign.yields_recompute (v := fun y => inner g (.H y)) (ev := fixed g) (fun _ _ => rfl) _ _ _).fixed)
    ((sure_picked ..).next rfl))
theorem mem_pointsVal {ora msg P y} (m : y ∈ pointsVal ora w msg P) : ∃ c run o z n r rid x a,
    Event.step (S := scheme F) c run (.inr (.inl (Input.openers o))) (Sum.inl (Output.valueShares z)) n ∈ w.events ∧
    requestOf w c run = some (r, rid) ∧ bodiesOf w c rid = some x ∧ P c r o a ∧
    pointVal ora w.pub.1.A (muOf (fun y => ora (.H y)) w.pub.1.pk msg) (r.signers.image (·.2)) rid x o a = some y := by
  obtain ⟨_, a, b⟩ := List.mem_flatten.1 m
  obtain ⟨e, ev, rfl⟩ := List.mem_map.1 a
  unfold eventPoints at b
  split at b
  swap; · cases b
  next c run o _ _ =>
  cases q : requestOf w c run <;> rw [q] at b
  · cases b
  next r =>
  obtain ⟨r, rid⟩ := r
  cases q' : bodiesOf w c rid <;> simp only [q', Option.elim] at b
  · cases b
  obtain ⟨a, -, pt⟩ := List.mem_filterMap.1 b
  split_ifs at pt with v
  exact ⟨_, _, _, _, _, _, _, _, a, ev, q, q', v, pt⟩
variable {core : Seat L → Core E L} (h : Traced g w core)
include h
/-- With no released request on the key's line, no point is excused. -/
theorem Traced.unsigned {f ora} (new : Release.Unsigned F l w f) : pickedVal ora l w f.msg f.origin = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun _ m => by
    obtain ⟨-, -, o, -, -, r, -, -, -, -, -, -, ⟨line, msg, ⟨view, v', z, -, enough, all⟩, -⟩, -⟩ := mem_pointsVal m
    refine new (view, o, v') z _ line ⟨r, ⟨rfl, msg⟩, enough, all, fun _ s _ ⟨_, _, e, run, st, x, o, n, ev, m⟩ => ⟨?_, nofun⟩⟩
    obtain rfl : _ = s := e
    obtain ⟨_, _, _, rfl⟩ := Mirror.release_opens (h.noted _ _ _ _ _ ev ▸ m)
    obtain ⟨S, _, _, _, rfl, mem, -⟩ := h.first _ _ _ _ _ _ _ ev
    cases h.once _ _ _ _ st ⟨_, _, ev⟩
    exact Finset.mem_image_of_mem _ mem
/-- Two answers of step W2 at one machine, on one request, have the same batch and openers. -/
theorem Traced.same {c run run' o o' z z' n n' r rid rid'}
    (ev : Event.step (S := scheme F) c run (.inr (.inl (Input.openers o))) (Sum.inl (Output.valueShares z)) n ∈ w.events)
    (ev' : Event.step (S := scheme F) c run' (.inr (.inl (Input.openers o'))) (Sum.inl (Output.valueShares z')) n' ∈ w.events)
    (q : requestOf w c run = some (r, rid)) (q' : requestOf w c run' = some (r, rid')) : rid = rid' ∧ o = o' := by
  obtain ⟨-, ⟨_, _, _, _, _, a⟩, -⟩ := h.second _ _ _ _ _ ev
  obtain ⟨-, ⟨_, _, _, _, _, a'⟩, one⟩ := h.second _ _ _ _ _ ev'
  obtain ⟨_, _, _, I, rfl, -, ⟨b, m⟩, -⟩ := h.first _ _ _ _ _ _ _ a
  obtain ⟨_, _, _, _, rfl, -⟩ := h.first _ _ _ _ _ _ _ a'
  obtain ⟨u, rfl⟩ := Prod.mk.inj (Option.some.inj ((requestOf_eq h.once a rfl).symm.trans q))
  obtain ⟨u', rfl⟩ := Prod.mk.inj (Option.some.inj ((requestOf_eq h.once a' rfl).symm.trans q'))
  cases Sum.inr.inj (Sum.inl.inj (congrArg (·.aux) (u.trans u'.symm)))
  obtain rfl := h.alone _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a a' b m m
  cases one _ _ _ ev
  exact ⟨rfl, rfl⟩
theorem Traced.few (x) : Sure g (manyPoints F l x w) Not := by
  let At (r : Threshold.Request (types L kem.EK)) (a : Attempt) (y : Bytes) : Prop := ∃ c run o z n rid b,
    Event.step (S := scheme F) c run (.inr (.inl (Input.openers o))) (Sum.inl (Output.valueShares z)) n ∈ w.events ∧
    requestOf w c run = some (r, rid) ∧ bodiesOf w c rid = some b ∧ IsLeast {j | j ∈ r.signers ∧ (model F).Honest w r.share j} c ∧
    pointVal (inner g) w.pub.1.A (muOf (fun y => inner g (.H y)) w.pub.1.pk x.2) (r.signers.image (·.2)) rid b o a = some y
  have one {r a y y'} (u : At r a y) (u' : At r a y') : y = y' := by
    obtain ⟨c, _, _, _, _, _, _, ev, q, b, least, pt⟩ := u
    obtain ⟨_, _, _, _, _, _, _, ev', q', b', least', pt'⟩ := u'
    obtain rfl := least.unique least'
    obtain ⟨rfl, rfl⟩ := h.same ev ev' q q'
    cases b.symm.trans b'
    exact Option.some.inj (pt.symm.trans pt')
  refine sure_map.2 ((sure_picked ..).mono fun _ e no => no (e ▸ ⟨fun r a => epsilon (At r a), fun y m => ?_⟩))
  obtain ⟨c, run, o, z, n, r, rid, b, a, ev, q, q', ⟨line, msg, rel, least⟩, pt⟩ := mem_pointsVal m
  have at' : At r a y := ⟨c, run, o, z, n, rid, b, ev, q, q', least, pt⟩
  exact ⟨r, o, a, line, msg, rel, one at' (epsilon_spec ⟨_, at'⟩)⟩
end

/-! ## Runs -/
variable (G : Course F R)
/-- The run up to its end, and the goal. -/
def played (A : Given F → Prog Q R α) : Prog Oracles Oracles.Ans (α × G.σ) := closed (rings L kem) >>= fun k =>
  (dealing L).via baseOracle >>= fun y => (A (G.start k y.1 y.2).1).serve G.answer (G.start k y.1 y.2).2
def ending (win : Win E L kem α) (a : α) (s : G.σ) : Prog Oracles Oracles.Ans Prop :=
  (G.ended s).elim (pure False) fun e => win e.1 e.2.2 a e.2.1
theorem success_map (win : Win E L kem β) (f : α → β) (A : Given F → Prog Q R α) : G.success win (fun y => f <$> A y) =
    (Env.random Oracles.dist).Pr (played G A >>= fun r => ending G win (f r.1) r.2) := by
  simp only [Course.success, played, ending, Text.serve_map, bm, LawfulMonad.bind_assoc]
theorem success_played (win : Win E L kem α) (A : Given F → Prog Q R α) : G.success win A =
    (Env.random Oracles.dist).Pr (played G A >>= fun r => ending G win r.1 r.2) := by
  simp only [Course.success, played, ending, LawfulMonad.bind_assoc]
variable {G}
theorem pr_le {p : Prog Oracles Oracles.Ans α} {f f' : α → Prog Oracles Oracles.Ans Prop}
    (h : ∀ g, Sure g p fun a => ∃ P P' : Prop, Sure g (f a) (· = P) ∧ Sure g (f' a) (· = P') ∧ (P → P')) :
    (Env.random Oracles.dist).Pr (p >>= f) ≤ (Env.random Oracles.dist).Pr (p >>= f') := by
  refine (Live.random_le _ (p' := p >>= f') (p'' := p >>= fun _ => pure False) fun g => Live.fixed_le ((h g).mono ?_)).trans_eq
    (by rw [chance_zero (p := p >>= fun _ => pure False) _ fun g => sure_skip fun _ => id, add_zero])
  rintro r ⟨P, P', a, b, c⟩
  by_cases y : P
  · exact (PMF.coe_le_one ..).trans ((Live.fixed_one (b.mono fun _ e => e ▸ c y)).ge.trans le_self_add)
  · exact (Live.fixed_zero (a.mono fun _ e => e ▸ y)).trans_le zero_le
theorem ending_le {win : Win E L kem β} {win' : Win E L kem γ} {f : α → β} {f' : α → γ} {A : Given F → Prog Q R α}
    (h : ∀ g, Sure g (played G A) fun r => ∀ e ∈ G.ended r.2, ∃ P P' : Prop, Sure g (win e.1 e.2.2 (f r.1) e.2.1) (· = P) ∧
      Sure g (win' e.1 e.2.2 (f' r.1) e.2.1) (· = P') ∧ (P → P')) :
    (Env.random Oracles.dist).Pr (played G A >>= fun r => ending G win (f r.1) r.2) ≤
      (Env.random Oracles.dist).Pr (played G A >>= fun r => ending G win' (f' r.1) r.2) :=
  pr_le fun g => (h g).mono fun r u => by
    unfold ending
    cases e : G.ended r.2
    exacts [⟨_, _, rfl, rfl, id⟩, u _ e]
abbrev listed (k : ℕ) (f : Forgery (types L kem.EK)) : Many L kem.EK := (f.origin, f.msg, List.replicate k f.sig)
theorem copies_eq (k) (A : Given F → Prog Q R (Forgery (types L kem.EK))) : G.success pointGoal (copies k A) =
    (Env.random Oracles.dist).Pr (played G A >>= fun r => ending G pointGoal (listed k r.1) r.2) := success_map ..
theorem offWins : OffWins := fun _ _ _ _ _ _ G A => by
  dsimp only
  rw [success_played G offPick, copies_eq]
  refine (le_antisymm (ending_le (f := listed 1) (f' := id) fun g => sure_all _ fun r e _ => ⟨_, _, sure_point _, sure_off _, ?_⟩)
    (ending_le (f := id) (f' := listed 1) fun g => sure_all _ fun r e _ => ⟨_, _, sure_off _, sure_point _, fun u =>
      ⟨u.1.2, .inl ⟨_, .head _, u.1.1, u.2⟩⟩⟩))
  rintro ⟨a, ⟨s, m, b, c⟩ | ⟨s, m, s', m', -, -, ne, -⟩⟩
  · cases List.mem_singleton.1 m; exact ⟨⟨b, a⟩, c⟩
  · exact (ne ((List.mem_singleton.1 m).trans (List.mem_singleton.1 m').symm)).elim
theorem twiceLoses : TwiceLoses := fun _ _ _ _ _ _ G A => by
  simp only [copies_eq]
  refine ⟨chance_zero _ fun g => sure_skip fun r => ?_, le_antisymm
    (ending_le (f := listed 2) (f' := listed 1) fun g => sure_all _ fun r e _ => ⟨_, _, sure_point _, sure_point _, ?_⟩)
    (ending_le (f := listed 1) (f' := listed 2) fun g => sure_all _ fun r e _ => ⟨_, _, sure_point _, sure_point _, ?_⟩)⟩
  · unfold ending
    rcases G.ended r.2 with _ | e
    · exact id
    · refine Sure.mono (p := pointGoal e.1 e.2.2 (listed 0 r.1) e.2.1) (P' := Not) (sure_point _) ?_
      rintro _ rfl ⟨-, ⟨_, m, -⟩ | ⟨_, m, -⟩⟩ <;> cases m
  · rintro ⟨a, ⟨s, m, b⟩ | ⟨s, m, s', m', -, -, ne, -⟩⟩
    · exact ⟨a, .inl ⟨s, List.mem_replicate.2 ⟨nofun, (List.mem_replicate.1 m).2⟩, b⟩⟩
    · exact (ne ((List.mem_replicate.1 m).2.trans (List.mem_replicate.1 m').2.symm)).elim
  · exact And.imp_right (.imp (.imp fun _ => .imp_left (.tail _)) fun ⟨s, m, s', m', u⟩ => ⟨s, .tail _ m, s', .tail _ m', u⟩)
theorem beside : Beside := fun _ L kem _ _ _ G A => by
  let pad (a : Many L kem.EK × List Sig × List Sig) : Many L kem.EK := (a.1.1, a.1.2.1, a.2.1 ++ a.1.2.2 ++ a.2.2)
  have up {s} {a : Many L kem.EK × List Sig × List Sig} (m : s ∈ a.1.2.2) : s ∈ (pad a).2.2 := List.mem_append_left _ (List.mem_append_right _ m)
  rw [success_map G pointGoal Prod.fst A, success_map G pointGoal pad A]
  refine ending_le (f := Prod.fst) (f' := pad) fun g => sure_all _ fun r e _ => ⟨_, _, sure_point _, sure_point _, ?_⟩
  exact And.imp_right (.imp (.imp fun _ => .imp_left up) fun ⟨s, m, s', m', u⟩ => ⟨s, up m, s', up m', u⟩)
variable (G) in
/-- Each run ends on a log with its trace. -/
def Sound : Prop := ∀ g α (A : Given F → Prog Q R α), Sure g (played G A) fun r => ∀ e ∈ G.ended r.2, ∃ core, Traced g e.2.1 core
theorem sound_of (I : ((z : Oracles) → z.Ans) → G.σ → Prop) (start : ∀ g k κ x, I g (G.start k κ x).2)
    (move : ∀ g x s, I g s → Sure g (G.answer x s) fun r => I g r.2) (ends : ∀ g s, I g s → ∀ e ∈ G.ended s, ∃ core, Traced g e.2.1 core) :
    Sound G := fun g α A => by
  have run (p : Prog Q R α) : ∀ s, I g s → Sure g (p.serve G.answer s) fun r => I g r.2 := by
    induction p with
    | ret a => exact fun _ => id
    | draw _ k ih => exact fun s u b _ => ih b s u
    | ask x k ih => exact fun s u => (move g x s u).bind fun r e => ih _ _ e
  exact sure_skip fun k => sure_skip fun y => (run _ _ (start ..)).mono fun r u => ends g _ u
theorem Sound.wins (h : Sound G) (A) : G.success plain A ≤ G.success pointGoal (copies 1 A) := by
  rw [success_played G plain, copies_eq]
  refine ending_le (f := id) (f' := listed 1) fun g => (h g _ A).mono fun r u e m => ⟨_, _, (sure_valid _).image, sure_point _,
    fun v => ⟨v.1.2, .inl ⟨_, .head _, v.1.1, ?_⟩⟩⟩
  obtain ⟨_, u⟩ := u e m
  exact fun n => List.not_mem_nil (u.unsigned v.2 ▸ n :)
theorem Sound.few (h : Sound G) (A) : G.success manyPoints A = 0 :=
  (success_played ..).trans (chance_zero _ fun g => (h g _ A).bind fun r u => by
    unfold ending
    cases e : G.ended r.2
    exacts [id, let ⟨_, u⟩ := u _ e; u.few _])

/-! ## The forgers -/
theorem fine_of {pk msg s} (u : Sure (inner g) (accepts (fun x => call (Oracle.H x)) 55 pk msg s) id) :
    Fine (fun y => inner g (.H y)) pk msg s :=
  let ⟨_, ⟨a, e⟩, _⟩ := (u.and (Graupel.Control.Trace.sure_value (yields_accepts (ev := fixed (inner g)) (fun _ _ => rfl) _ _ _).fixed)).may.exists
  e ▸ a
/-- The key is protected if all moves go to a committee with few corrupt members. -/
theorem safe {C : Finset (Seat L)} {w : Log (scheme F)} {pub n cmd} {r : L.Place} (sh : Shape pub C n cmd w) (fits : Fits C)
    (tol : Tolerated C r) (toward : ∀ a new aux, cmd (.reshare a new aux) → new = committee r) :
    (model F).Protects w true ⟨pub.1.pk, committee 0⟩ := by
  have listed {key a} (l : (model F).Reach w true ⟨key, committee 0⟩ a) : ∃ p : L.Place, a = ⟨key, committee p⟩ ∧ Tolerated C p := by
    induction l with
    | first => exact ⟨0, rfl, (Finset.card_filter_le ..).trans_lt fits.1⟩
    | next _ s ih =>
      obtain ⟨p, rfl, t⟩ := ih
      obtain ⟨aux, s⟩ := s
      obtain ⟨c, i, -, run, s⟩ := Reshare.Control.one_of sh t s
      exact ⟨r, congrArg _ (toward _ _ _ (sh.started _ _ _ s)), tol⟩
  exact ⟨.inl (sh.pub ▸ rfl), fun k l => by obtain ⟨p, rfl, t⟩ := listed l; exact Reshare.Control.few sh _ t⟩
/-- With no step in the log, the forger's signature wins. -/
theorem signed_wins {C : Finset (Seat L)} {l pub msg} (fits : Fits C) (opens : ∃ s, Opens pub.1.pk s) :
    Sure g (pointGoal F l (listed 1 (signed g pub.1.pk msg)) ⟨pub, C.toList.map .corrupt⟩) id := by
  have no {i r x o n} : Event.step (S := scheme F) i r x o n ∉ C.toList.map (Event.corrupt (S := scheme F)) := by simp
  refine (sure_point _).mono fun _ e => e ▸ ⟨safe (n := 0) (cmd := fun _ => False) (r := 0) ⟨rfl, (congrArg List.length
      (List.filter_eq_nil_iff.2 fun _ m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact nofun)).le, fun i => by simp [Log.Corrupt],
      fun _ _ _ ⟨_, _, e⟩ => no e⟩ fits ((Finset.card_filter_le ..).trans_lt fits.1) fun _ _ _ => False.elim,
    .inl ⟨_, .head _, fine_of (Graupel.Control.forged_accepted (T := 0) (N := 0) opens), fun m => ?_⟩⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, ev, -⟩ := mem_pointsVal m
  exact no ev
variable (g) in
/-- The list that pair gives. -/
def paired (pk : PK) (msg : Bytes) : Many L kem.EK := let s := (forged 0 0 (inner g) pk msg).sig
  (⟨pk, committee 0⟩, msg, [{ s with z := s.z + epsilon (Kernel pk.A) 0 }, { s with z := s.z + epsilon (Kernel pk.A) 1 }])
theorem paired_wins {l} {w : Log (scheme F)} {pk msg} (opens : ∃ s, Opens pk s) (safe : (model F).Protects w true ⟨pk, committee 0⟩) :
    Sure g (pointGoal F l (paired g pk msg) w) id := by
  have k := epsilon_spec (Graupel.Control.kernel pk.A)
  have fine (i) := fine_of (g := g) (Graupel.Control.moved_accepted (T := 0) (N := 0) (msg := msg) opens (k.2 i).1 (k.2 i).2)
  refine (sure_point _).mono fun _ e => e ▸ ⟨safe, .inr ⟨_, .head _, _, .tail _ (.head _), fine 0, fine 1, fun e => ?_, ?_⟩⟩
  · simpa using k.1 (add_left_cancel (congrArg (·.z) e))
  · unfold spot paired
    dsimp only
    rw [Graupel.Control.Trace.high_moved opens (k.2 0).2, Graupel.Control.Trace.high_moved opens (k.2 1).2]
open AfterKeygen.Control (caps_after shadow_after) in
/-- A classical adversary as a quantum program. -/
theorem quantum_of {o : Q → Bool} {A : Lister F R} {h M n} (b : Bounded o A h M n) :
    ∃ B : QuantumLister F R, QuantumBounded o B 0 0 h M n ∧ B.shadow = A := by
  let B : QuantumLister F R := ⟨AfterKeygen.Control.plain, fun _ => 1, fun i => Quantum.after (A i) .ret⟩
  have e : B.shadow = A := funext fun _ => shadow_after ..
  refine ⟨B, ⟨⟨?_, fun i => caps_after _ _ _ _ (b i).1⟩, e ▸ fun x => (b x).2⟩, e⟩
  simp [B, Quantum.mass, AfterKeygen.Control.plain]
  rfl
end Graupel.Reshare.Strong.Control
