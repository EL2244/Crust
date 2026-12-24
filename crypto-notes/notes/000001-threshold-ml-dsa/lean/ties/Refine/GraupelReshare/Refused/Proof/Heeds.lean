import Refine.GraupelReshare.Refused.Statement
import Refine.GraupelReshare.Proof.Game
import Common.Threshold.Refused.Proof.Marks
import Common.Threshold.Proof.Serve
/-! # A request that the model takes up is taken up on the crates' calls -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Common Common.Threshold _root_.Graupel Graupel.Reshare Refine.Graupel Finset Function
open Common.Threshold.Refused
theorem coupled_support {α β : Type} {Rel : α → β → Prop} {k ε} {p : PMF α} {p' : PMF β} (c : Coupled Rel k ε p p') :
    Coupled (fun a b => Rel a b ∧ a ∈ p.support ∧ b ∈ p'.support) k ε p p' := fun F F' h1 h => by
  have := c (fun a => if a ∈ p.support then F a else 0) (fun b => if b ∈ p'.support then F' b else ⊤)
    (fun a => by split_ifs; exacts [h1 a, zero_le]) fun a b r => by
      split_ifs with u v
      exacts [h a b ⟨r, u, v⟩, le_top, zero_le, zero_le]
  rwa [mean_congr p (g' := F) fun a u => if_pos u, mean_congr p' (g' := F') fun b u => if_pos u] at this
theorem leaves_served {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (u : Leaves P p)
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Leaves (fun r => P r.1) (p.serve h s) := Proof.leaves_serve u h s
theorem leaves_passed {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (u : Leaves P p)
    (h : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via h) := by
  induction p with
  | ret a => exact u
  | draw q k ih => exact fun b => ih b (u b)
  | ask x k ih => exact Hop.leaves_bind (p := h x) (Hop.leaves_true _) fun r _ => ih r (u r)
/-- A step on a request to reshare ends in the refusal or in a greeting. -/
theorem core_reshare {E : Evaluator} {L : Line} {CT EK : Type} (c : Core E L) (run h new aux) :
    Leaves (fun y => y.1 = .inr .refused ∨ ∃ a b, y.1 = .inr (.greeting a b))
      (c.step (CT := CT) (EK := EK) run (.inl (.reshare h new aux))) := by
  rcases aux with a | ⟨S, d⟩
  · exact .inl rfl
  unfold Core.step action
  dsimp only
  split_ifs with u
  · dsimp only
    split_ifs with v
    · cases c.role _ with
      | none => exact .inl rfl
      | some me =>
        refine Witness.leaves_map _ _ ?_
        unfold greet
        exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ =>
          Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => .inr ⟨_, _, rfl⟩
    · exact .inl rfl
  · exact .inl rfl
namespace Deployment
variable (D : Deployment) (W : Tables)
/-- What a step of the model's game adds to its log. -/
theorem answer_adds (g : Config D.model) (i r y) : Common.Leaves (fun z => z = (none, g) ∨ ∃ o n, z.1 = some (o, n) ∧
    z.2.log = g.log.add (.step i r y o n) ∧ ∀ h new aux, y = .inl (.reshare h new aux) →
      (o = .inr .refused ∧ n = []) ∨ ∃ a b, o = .inr (.greeting a b)) (D.rules.answer (.step i r y) g) := by
  rw [Proof.answer_step]
  split_ifs
  swap
  · exact .inl rfl
  refine Hop.leaves_bind (Hop.leaves_true _) fun u _ => ?_
  by_cases e : ∃ h new aux, y = .inl (.reshare h new aux)
  · obtain ⟨h, new, aux, rfl⟩ := e
    refine Hop.leaves_bind (P := fun z => (z.1.1.1 = .inr .refused ∧ z.1.1.2 = []) ∨ ∃ a b, z.1.1.1 = .inr (.greeting a b)) ?_
      fun z a => .inr ⟨_, _, rfl, rfl, fun _ _ _ _ => a⟩
    refine leaves_served (P := fun z : (D.model.Out × List (Note D.τ)) × D.model.State =>
      (z.1.1 = .inr .refused ∧ z.1.2 = []) ∨ ∃ a b, z.1.1 = .inr (.greeting a b)) (leaves_passed (Witness.leaves_map _ _ ?_) _) _ _
    refine Witness.leaves_mono _ (leaves_served (core_reshare _ r h new aux) _ _) fun z a => a.imp_left fun a => ⟨a, ?_⟩
    dsimp only
    rw [a]; rfl
  · exact Hop.leaves_bind (Hop.leaves_true _) fun z _ => .inr ⟨_, _, rfl, rfl, fun h new aux a => absurd ⟨h, new, aux, a⟩ e⟩
/-- The model's refusal. -/
def no : D.model.Out := Sum.inr Reply.refused
/-- Each request that stays in the model's shorter log stays in the shorter log on the crates' calls. -/
def Heeds (gC : Config (D.schemeWith (D.step W))) (gM : Config D.model) : Prop := ∀ i r h new aux,
  (gM.log.heeded D.no).Started i r (.reshare h new aux) → (gC.log.heeded none).Started i r (.reshare h new aux)
theorem started_grows {S : Scheme D.τ Oracles Oracles.Ans} {w : Log S} {no e i r t} (s : (w.heeded no).Started i r t) :
    ((w.add e).heeded no).Started i r t :=
  let ⟨o, n, m⟩ := s; ⟨o, n, mem_heeded.2 ⟨List.mem_cons_of_mem _ (mem_heeded.1 m).1, (mem_heeded.1 m).2⟩⟩
theorem hostC_adds (i r x) (g : Config (D.schemeWith (D.step W))) (z) (m : z ∈ (D.hostC W (.step i r x) g).support) :
    z = (none, g) ∨ ∃ o n, z.1 = some (o, n) ∧ z.2.log = g.log.add (.step i r x o n) := by
  rw [hostC_step] at m
  split_ifs at m
  · rw [PMF.support_map] at m
    obtain ⟨seed, -, rfl⟩ := m
    exact .inr ⟨_, _, rfl, rfl⟩
  · exact .inl (by simpa using m)
theorem heeds_move (x : D.Moves) (gC w gM) (h : D.Heeds W gC gM) (z z') (e : z.1 = z'.1)
    (m : z ∈ (D.hostC W x gC).support) (m' : z' ∈ (D.hostM W x (w, gM)).support) : D.Heeds W z.2 z'.2.2 := by
  rcases x with y | ⟨i, r, x⟩ | i | ⟨_, y⟩
  · obtain rfl : z = (W y, gC) := (PMF.mem_support_pure_iff _ _).1 m
    obtain rfl : z' = (W y, w, gM) := (PMF.mem_support_pure_iff _ _).1 m'
    exact h
  case ideal => exact y.elim
  case corrupt =>
    rw [hostC_corrupt] at m
    obtain rfl : z = (none, gC) := (PMF.mem_support_pure_iff _ _).1 m
    obtain rfl : z' = (none, w, gM) := (PMF.mem_support_pure_iff _ _).1 m'
    exact h
  have grow (j q a b c) (s : (gC.log.heeded none).Started j q (.reshare a b c)) : (z.2.log.heeded none).Started j q (.reshare a b c) := by
    rcases D.hostC_adds W i r x gC z m with rfl | ⟨o, n, -, l⟩
    · exact s
    · rw [l]; exact D.started_grows s
  unfold hostM at m'
  rw [host_act] at m'
  cases ha : act w i r x with
  | refuse =>
    rw [ha] at m'
    obtain rfl : z' = (none, w, gM) := (PMF.mem_support_pure_iff _ _).1 m'
    exact fun j q a b c s => grow j q a b c (h j q a b c s)
  | silent w' =>
    rw [ha] at m'
    obtain rfl : z' = (some (none, []), w', gM) := (PMF.mem_support_pure_iff _ _).1 m'
    exact fun j q a b c s => grow j q a b c (h j q a b c s)
  | forward y next =>
    rw [ha] at m'
    dsimp only at m'
    rw [serve_map, serve_call, Refine.Graupel.Deployment.fixed_map', Refine.Graupel.Deployment.fixed_map', PMF.map_comp,
      PMF.support_map] at m'
    obtain ⟨u, mu, rfl⟩ := m'
    rcases Witness.leaves_support W _ (D.answer_adds gM i r y) u mu with rfl | ⟨o, n, e1, l, k⟩
    · exact fun j q a b c s => grow j q a b c (h j q a b c s)
    intro j q a b c ⟨o', n', s⟩
    obtain ⟨s, keep⟩ := mem_heeded.1 s
    replace s : _ ∈ u.2.log.events := s
    rw [l] at s
    rcases List.mem_cons.1 s with s | s
    swap
    · exact grow j q a b c (h j q a b c ⟨o', n', mem_heeded.2 ⟨s, keep⟩⟩)
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Event.step.inj s
    obtain ⟨v, v', rfl⟩ := (k a b c rfl).resolve_left keep
    obtain ⟨c', rfl, -, t | ⟨t, -⟩⟩ | ⟨_, _, -, t, -⟩ := (act_forward ha).2
    · obtain rfl := Sum.inl.inj t
      have e' : z.1 = some (said (.greeting v v'), n') := e.trans (congrArg (Option.map _) e1)
      rcases D.hostC_adds W _ _ _ gC z m with rfl | ⟨o₂, n₂, e2, l2⟩
      · cases e'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e2.symm.trans e'))
        exact ⟨_, _, mem_heeded.2 ⟨by rw [l2]; exact List.mem_cons_self .., fun x => by cases x.1⟩⟩
    · cases t
    · cases t
theorem run_heeds (hP : Parties) (hR : Participants) {α : Type} (p : Prog D.Moves Move.Reply α) (gC w gM)
    (h : D.Link W gC w gM) (h' : D.Heeds W gC gM) :
    Coupled (fun r r' => r.1 = r'.1 ∧ ∃ _ : ℕ, D.Link W r.2 r'.2.1 r'.2.2 ∧ D.Heeds W r.2 r'.2.2) 1 0
      (lawWith (D.hostC W) p gC) (lawWith (D.hostM W) p (w, gM)) := by
  have := Coupled.run (κ := 1) (δ := 0) (c := fun _ => 0)
    (Inv := fun _ (a : Config (D.schemeWith (D.step W))) (b : D.Record × Config D.model) => D.Link W a b.1 b.2 ∧ D.Heeds W a b.2) le_rfl
    (fun x s (t : D.Record × Config D.model) n _ hs => by
      simpa using (coupled_support (D.move_coupled W hP hR x s t.1 t.2 hs.1)).mono
        (Rel' := fun r r' => r.1 = r'.1 ∧ D.Link W r.2 r'.2.1 r'.2.2 ∧ D.Heeds W r.2 r'.2.2)
        (fun a b ⟨⟨e, l⟩, u, v⟩ => ⟨e, l, D.heeds_move W x s t.1 t.2 hs.2 a b e u v⟩) le_rfl le_rfl) (p := p) (n := 0)
    (by induction p with
      | ret a => trivial
      | draw l k ih => exact fun b => ih b
      | ask x k ih => exact ⟨le_rfl, fun r => ih r⟩) (s := gC) (t := (w, gM)) ⟨h, h'⟩
  simpa using this
end Deployment
end Refine.GraupelReshare
