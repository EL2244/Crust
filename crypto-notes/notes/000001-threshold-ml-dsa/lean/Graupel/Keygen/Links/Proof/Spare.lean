import Graupel.Keygen.Links.Proof.Tie
/-! # Signing reads no key of a place outside the committee -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Common.Threshold Whole
namespace Trim

/-! ## Programs whose calls and results are bounded -/
section
variable {Q Q' α β γ σ : Type} {R : Q → Type} {R' : Q' → Type}
/-- Each call meets G, and each result meets P. -/
def Near (G : Q → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Near G P (k b)
  | .ask x k => G x ∧ ∀ r, Near G P (k r)
abbrev Calm (G : Q → Prop) (p : Prog Q R α) : Prop := Near G (fun _ => True) p
variable {G : Q → Prop} {P : α → Prop} {P' : β → Prop}
theorem Near.seq {p : Prog Q R α} {f : α → Prog Q R β} (hp : Calm G p) (hf : ∀ a, Near G P' (f a)) : Near G P' (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw _ _ ih => exact fun b => ih b (hp b)
  | ask _ _ ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem Near.map {p : Prog Q R α} {f : α → β} (hp : Calm G p) (hf : ∀ a, P' (f a)) : Near G P' (f <$> p) := Near.seq hp hf
theorem Near.pure {a : α} (h : P a) : Near G P (pure a : Prog Q R α) := h
theorem Near.call {x : Q} (h : G x) : Calm G (call x : Prog Q R (R x)) := ⟨h, fun _ => trivial⟩
theorem Near.sample (p : PMF α) : Calm G (sample p : Prog Q R α) := fun _ => trivial
theorem Near.ite {c : Prop} {_ : Decidable c} {p q : Prog Q R α} (h : c → Near G P p) (h' : ¬ c → Near G P q) : Near G P (ite c p q) := by
  split_ifs with u
  exacts [h u, h' u]
theorem Near.each : ∀ {n : ℕ} {f : Fin n → Prog Q R α}, (∀ i, Calm G (f i)) → Calm G (each n f)
  | 0, _, _ => trivial
  | _ + 1, _, h => Near.seq (h 0) fun _ => Near.seq (Near.each fun i => h i.succ) fun _ => trivial
theorem Near.mapM {f : α → Prog Q R β} (h : ∀ a, Calm G (f a)) : ∀ l : List α, Calm G (l.mapM f)
  | [] => trivial
  | a :: l => by rw [List.mapM_cons]; exact Near.seq (h a) fun _ => Near.seq (Near.mapM h l) fun _ => trivial
theorem Near.via {p : Prog Q R α} (hp : Near G P p) {h h' : (x : Q) → Prog Q' R' (R x)} (e : ∀ x, G x → h x = h' x) :
    p.via h = p.via h' := by
  induction p with
  | ret a => rfl
  | draw q _ ih => exact congrArg (Prog.draw q) (funext fun b => ih b (hp b))
  | ask x _ ih => exact congrArg₂ Prog.bind (e x hp.1) (funext fun r => ih r (hp.2 r))
theorem leaves_seq {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves P p) (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw _ _ ih => exact fun b => ih b (hp b)
  | ask _ _ ih => exact fun r => ih r (hp r)
theorem leaves_all (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem Near.leaves {p : Prog Q R α} (hp : Near G P p) : Leaves P p := by
  induction p with
  | ret a => exact hp
  | draw _ _ ih => exact fun b => ih b (hp b)
  | ask _ _ ih => exact fun r => ih r (hp.2 r)
theorem leaves_via {p : Prog Q R α} (hp : Leaves P p) (h : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via h) := by
  induction p with
  | ret a => exact hp
  | draw _ _ ih => exact fun b => ih b (hp b)
  | ask x _ ih => exact leaves_seq (leaves_all (h x)) fun r _ => ih r (hp r)
theorem leaves_serve {p : Prog Q R α} (hp : Leaves P p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw _ _ ih => exact fun b => ih b (hp b) s
  | ask x _ ih => exact leaves_seq (leaves_all (h x s)) fun r _ => ih r.1 (hp r.1) r.2
theorem ite_map {c : Prop} {d d' : Decidable c} {p q : Prog Q R α} {p' q' : Prog Q R β} {f : β → α} (h : p = f <$> p') (h' : q = f <$> q') :
    @ite _ c d p q = f <$> @ite _ c d' p' q' := by cases Subsingleton.elim d d'; split_ifs <;> assumption
theorem seq_map {p : Prog Q R γ} {k : γ → Prog Q R α} {k' : γ → Prog Q R β} {f : β → α} (h : ∀ a, k a = f <$> k' a) :
    p >>= k = f <$> (p >>= k') := by rw [_root_.map_bind, funext h]
theorem map_map {p : Prog Q R γ} {g : γ → α} {g' : γ → β} {f : β → α} (h : ∀ a, g a = f (g' a)) : g <$> p = f <$> g' <$> p := by
  rw [Functor.map_map, funext h]
end
theorem put {ι α : Type} {_ : DecidableEq ι} {P : ι → α → Prop} {g : ι → α} (hg : ∀ j, P j (g j)) {i s} (hs : P i s) (j) :
    P j (update g i s j) := by
  rw [update_apply]; split_ifs with e
  exacts [e ▸ hs, hg j]
section
variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (g : Config S) (i r x)
theorem answer_map (f : S.State → S.State)
    (h : ∀ c, S.step i r x c (f (g.state i)) = (fun y => (y.1, f y.2)) <$> S.step i r x c (g.state i)) :
    M.answer (.step i r x) ⟨g.log, f ∘ g.state, g.shared⟩ =
      (fun y => (y.1, ⟨y.2.log, f ∘ y.2.state, y.2.shared⟩)) <$> M.answer (.step i r x) g := by
  refine ite_map (seq_map fun c => ?_) rfl
  simp only [comp_apply, h, serve_map, bind_map_left, _root_.map_bind, map_pure, comp_update]
theorem answer_leaves {P : τ.Id → S.State → Prop} (hg : ∀ j, P j (g.state j))
    (h : ∀ c, Leaves (fun y => P i y.2) (S.step i r x c (g.state i))) :
    Leaves (fun y => ∀ j, P j (y.2.state j)) (M.answer (.step i r x) g) := by
  rw [Model.answer]
  split_ifs
  · exact fun c => leaves_seq (p := Prog.serve ..) (leaves_serve (h c) _ _) fun _ l => put hg l
  · exact hg
end

/-! ## A party's code -/
variable {E : Evaluator} (N : ℕ)
/-- The state with 0 at the keys of places outside the committee. -/
def cut (s : State E) : State E := { s with secrets := { s.secrets with keys := fun j => if j.val < N then s.secrets.keys j else 0 } }
theorem step_cut (s : State E) (r : ℕ) (x : Graupel.Input) : step (cut N s) r x = (fun y => (y.1, cut N y.2)) <$> step s r x := by
  have e : let p := (cut N s).secrets; let p' := s.secrets
      (p.id = p'.id ∧ p.T = p'.T ∧ p.N = p'.N ∧ p.table = p'.table ∧ p.handle = p'.handle) ∧ coins (E := E) p = coins p' ∧
      pad (E := E) p = pad p' ∧ phaseShare p = phaseShare p' ∧ lockValues p = lockValues p' ∧ gated (E := E) p = gated p' ∧
      (cut N s).run = s.run ∧ (cut N s).batch = s.batch ∧ (cut N s).Alive = s.Alive :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have e₁ : commitW (E := E) (cut N s).secrets = commitW s.secrets := by unfold commitW; simp only [e]; rfl
  have e₂ : shareValue (E := E) (cut N s).secrets = shareValue s.secrets := by unfold shareValue; simp only [e]
  have e₃ : shareResponse (E := E) (cut N s).secrets = shareResponse s.secrets := by unfold shareResponse; simp only [e]; rfl
  unfold step
  simp only [e, e₁, e₂, e₃]
  split
  all_goals repeat' first
    | with_reducible refine ite_map ?_ ?_
    | with_reducible refine seq_map fun _ => ?_
    | with_reducible refine map_map fun _ => ?_
    | split
    | rfl
/-- A call of the PRF names a place in the committee. -/
def Low : Graupel.Call E → Prop | .prf j _ => j.val < N | _ => True
def Below (t : Task) : Prop := ∀ j ∈ t.signers, j.val < N
def RunBelow : Graupel.Run E → Prop
  | .coinCommitted t .. | .coinOpened t .. | .opened t .. | .told t .. => Below N t | _ => True
def BatchBelow : Batch E → Prop | .committed t _ | .ready t .. => Below N t | .dropped => True
/-- The state of party i names the committee, and all its tasks have their signers in it. -/
structure Inside (i : Party) (s : State E) : Prop where
  (id : s.secrets.id = i) (size : s.secrets.N = N) (run : ∀ r, RunBelow N (s.run r)) (batch : ∀ rid, ∀ b ∈ s.batch rid, BatchBelow N b)
variable {N}
theorem Inside.put {i} {s : State E} (h : Inside N i s) (r) {x} (hx : RunBelow N x) : Inside N i (s.put r x) :=
  ⟨h.id, h.size, fun r' => by
    show RunBelow N (update s.run r x r')
    rw [update_apply]; split_ifs
    exacts [hx, h.run r'], h.batch⟩
theorem Inside.store {i} {s : State E} (h : Inside N i s) (rid) {b} (hb : BatchBelow N b) : Inside N i (s.store rid b) :=
  ⟨h.id, h.size, h.run, fun rid' b' e => by
    change update s.batch rid (some b) rid' = some b' at e
    rw [update_apply] at e; split_ifs at e
    exacts [Option.some.inj e ▸ hb, h.batch rid' b' e]⟩
section
variable {p : Secrets} {S : Finset Party} (hp : p.id.val < N) (hS : ∀ j ∈ S, j.val < N) {β γ : Type} {n : ℕ}
theorem calm_oracle (z) : Calm (Low N) (oracle (E := E) z) := Near.call trivial
theorem calm_hash (z) : Calm (Low N) (hash (E := E) z) := Near.call trivial
theorem calm_shake (z) : Calm (Low N) (shake (E := E) z) := Near.call trivial
theorem calm_forEach {L : Fin n → Option β} {f : Fin n → β → Graupel.Code E γ} (h : ∀ k, ∀ v ∈ L k, Calm (Low N) (f k v)) :
    Calm (Low N) (forEach L f) := Near.each fun k => by
  cases e : L k with
  | none => trivial
  | some v => exact Near.map (h k v e) fun _ => trivial
theorem calm_openAll {commit : Party → Opener → Graupel.Code E (Digest × β)} (h : ∀ j o, Calm (Low N) (commit j o)) (L r) :
    Calm (Low N) (openAll S commit L r) :=
  Near.map (Near.each fun j => Near.ite (fun _ => Near.map (h j _) fun _ => trivial) fun _ => trivial) fun _ => trivial
theorem calm_pick (A μ w) : Calm (Low N) (pickChallenge (E := E) A μ w) :=
  Near.seq (Near.each fun _ => calm_shake _) fun _ => Near.seq (Near.each fun _ => Near.map (calm_shake _) fun _ => trivial) fun _ => trivial
theorem calm_digest (k m) : Calm (Low N) (digest (shake (E := E)) k m) := by
  unfold digest
  repeat' first | with_reducible refine Near.seq (calm_shake _) fun _ => ?_ | trivial
include hp in
theorem calm_coins (x u y) : Calm (Low N) (coins (E := E) p x u y) := Near.call hp
include hS
theorem calm_pad (m x) : Calm (Low N) (pad (E := E) p S m x) :=
  Near.map (Near.each fun j => Near.ite (fun h => Near.call (hS j (mem_of_mem_erase h))) fun _ => trivial) fun _ => trivial
theorem calm_gated (v r) : Calm (Low N) (gated (E := E) p S v r) := by
  have one (towards : Party → Party) : Calm (Low N) (forEach (E := E) (fun j => if j ∈ S.erase p.id then some () else none) fun j _ =>
      call (Graupel.Call.prf j (.gate (min p.id j) (max p.id j) v (towards j)))) :=
    calm_forEach fun j _ e => Near.call (hS j (by simp at e; exact e.2))
  exact Near.seq (one _) fun _ => Near.seq (one _) fun _ =>
    Near.map (calm_forEach fun _ _ _ => Near.map (calm_oracle _) fun _ => trivial) fun _ => trivial
include hp
theorem calm_commitW (x rid a b) : Calm (Low N) (commitW (E := E) p S x rid a b) :=
  Near.seq (calm_coins hp ..) fun _ => Near.seq (calm_coins hp ..) fun _ => Near.seq (calm_pad hS ..) fun _ =>
    Near.seq (calm_coins hp ..) fun _ => Near.seq (calm_oracle _) fun _ => Near.pure trivial
theorem calm_value (v a k) : Calm (Low N) (shareValue (E := E) p S v a k) :=
  Near.seq (calm_hash _) fun _ => Near.seq (calm_coins hp ..) fun _ => Near.map (calm_pad hS ..) fun _ => trivial
theorem calm_response (rid v a k) : Calm (Low N) (shareResponse (E := E) p S rid v a k) :=
  Near.seq (calm_hash _) fun _ => Near.seq (Near.each fun _ => calm_hash _) fun _ => Near.seq (calm_hash _) fun _ =>
    Near.seq (calm_hash _) fun _ => Near.seq (Near.each fun _ => calm_oracle _) fun _ => Near.seq (calm_coins hp ..) fun _ =>
    Near.seq (calm_coins hp ..) fun _ => Near.seq (calm_coins hp ..) fun _ => Near.seq (calm_oracle _) fun _ =>
    Near.seq (calm_pad hS ..) fun _ => Near.seq (calm_pad hS ..) fun _ => Near.pure trivial
end
theorem step_near {i} {s : State E} (h : Inside N i s) (hi : i.val < N) (r x) : Near (Low N) (fun y => Inside N i y.2) (step s r x) := by
  have hp : s.secrets.id.val < N := h.id ▸ hi
  have stop : Inside N i (s.put r .idle) := h.put r trivial
  have drop (rid) : Inside N i ((s.put r .idle).store rid .dropped) := stop.store rid trivial
  have hr := h.run r
  unfold step
  dsimp only
  split
  all_goals try rw [‹s.run r = _›] at hr
  · exact Near.ite (fun c => Near.seq (Near.sample _) fun _ => Near.seq (calm_hash _) fun _ => Near.seq (calm_coins hp ..) fun _ =>
      Near.seq (calm_oracle _) fun _ => Near.pure (h.put r fun j hj => h.size ▸ c.2.2 j hj)) fun _ => h
  · exact Near.ite (fun _ => h.put r hr) fun _ => stop
  · refine Near.ite (fun _ => stop) fun _ => Near.seq (calm_openAll (fun _ _ => calm_oracle _) ..) fun y => ?_
    cases y with
    | none => exact stop
    | some y =>
      exact Near.seq (calm_oracle _) fun _ => Near.seq (Near.each fun _ => Near.seq (calm_oracle _) fun _ => calm_oracle _) fun _ =>
        Near.seq (calm_hash _) fun _ => Near.seq (Near.mapM (fun _ => calm_hash _) _) fun _ => Near.seq (calm_hash _) fun _ =>
        Near.ite (fun _ => Near.seq (calm_forEach fun _ _ _ => calm_commitW hp hr ..) fun _ =>
          Near.pure ((h.put r (x := .bound _) trivial).store _ hr)) fun _ => stop
  · split
    · exact Near.ite (fun _ => Near.map (calm_hash _) fun _ => stop.store _ (h.batch _ _ ‹_› :)) fun _ => drop _
    · exact h
  · split
    · have ht := h.batch _ _ ‹_›
      exact Near.ite (fun _ => Near.seq (calm_digest ..) fun _ => Near.seq (calm_hash _) fun _ => Near.seq (calm_gated ht ..) fun _ =>
        Near.pure ((h.put r (x := .opened ..) ht).store _ ht)) fun _ => h
    · exact h
  · refine Near.ite (fun _ => h) fun _ => Near.ite (fun _ => drop _) fun _ => Near.seq (calm_forEach fun _ _ _ =>
      Near.seq (calm_openAll (fun _ _ => calm_oracle _) ..) fun y => ?_) fun _ => Near.ite (fun _ => drop _) fun _ =>
      Near.seq (calm_hash _) fun _ => Near.map (calm_forEach fun _ _ _ => calm_value hp hr ..) fun _ => h.put r hr
    cases y with
    | none => trivial
    | some y => exact Near.map (calm_pick ..) fun _ => trivial
  · exact Near.ite (fun _ => h) fun _ => Near.ite (fun _ => drop _) fun _ => Near.seq (calm_hash _) fun _ =>
      Near.map (calm_forEach fun _ _ _ => calm_response hp hr ..) fun _ => stop
  · exact h

/-! ## A step in the game -/
variable (F : Primitives E) (T : ℕ) {i : Party} {s : State E} (h : Inside N i s) (hi : i.val < N) (r x c)
include h hi
theorem scheme_cut : (scheme F T N).step i r x c (cut N s) = (fun y => (y.1, cut N y.2)) <$> (scheme F T N).step i r x c s := by
  refine (congrArg Threshold.onOracles ?_).trans (via_map ..)
  rw [show input (cut N s).secrets x = input s.secrets x from rfl]
  cases input s.secrets x with
  | none => rfl
  | some x =>
    have e := (step_near h hi r x).via (h := primitives F (cut N s).secrets.keys) (h' := primitives F s.secrets.keys) fun
      | .oracle _, _ | .hash _, _ => rfl
      | .prf j y, l => congrArg (fun k => pure (F.prf k y)) (if_pos l)
    simp only [Option.elim, step_cut, via_map, e]
    exact (Functor.map_map ..).trans (map_map fun _ => rfl)
theorem scheme_inside : Leaves (fun y => Inside N i y.2) ((scheme F T N).step i r x c s) := by
  refine leaves_via (p := (input s.secrets x).elim _ _) ?_ _
  cases input s.secrets x with
  | none => exact h
  | some x => exact leaves_seq (leaves_via (step_near h hi r x).leaves _) fun _ l => l
end Trim
open Trim
theorem spare : Spare := fun T N C E F => by
  have blank (i : Party) (p : Secrets) (e : p.id = i) (e' : p.N = N) : Inside N i (⟨p, fun _ => .idle, fun _ => none⟩ : State E) :=
    ⟨e, e', fun _ => trivial, fun _ _ e => nomatch e⟩
  refine ⟨fun g => ∀ i, Inside N i (g.state i), fun i => blank i _ rfl rfl, ?_, fun g i p hg e e' => put hg (blank i p e e'),
    fun g hg => ⟨fun x hx => ?_, fun _ _ => rfl⟩⟩
  · refine congrArg (Config.mk _ · _) (funext fun i => congrArg (fun k => (⟨⟨i, T, N, _, 0, 0, k⟩, _, _⟩ : State E)) (funext fun j => ?_))
    exact ite_self _
  cases x with
  | oracle z => exact ⟨rfl, fun _ => hg, fun _ => rfl⟩
  | corrupt i =>
    have e (g) : (model F T N).answer (.corrupt i) g = pure (none, g) := congrArg pure (if_neg And.left)
    exact ⟨by rw [e, e]; rfl, e g ▸ hg, fun _ => rfl⟩
  | ideal c z => exact z.elim
  | step i r x =>
    have hi := hx i r x rfl
    exact ⟨answer_map _ g i r x (cut N) (scheme_cut F T (hg i) hi r x), answer_leaves _ g i r x hg (scheme_inside F T (hg i) hi r x),
      fun y => by unfold entries Tamper.Release.entries; rfl⟩
end Graupel.Keygen.Links
