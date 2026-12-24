import Block.Late.Witness.Statement
import Block.Late.Proof.Exact
import Block.Late.Proof.Joined.Lazy
/-! # On the engine, a relay that takes no request plays one game under both notes -/
noncomputable section
namespace Block.Late.Witness
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open Block.Joined Block.Joined.Path
open MoulinBlock.Engine (Top After)
open IdealSigner (Oracle)
open Block.Witness (caps Relay table com sig0 mem_then mem_true mem_of_eq party)
open MoulinUnaided.Joined (Cnt serve_calls via_calls)
attribute [local irreducible] Prog.Same handed MoulinBlock.Engine.crs
set_option linter.unusedSectionVars false

theorem same_off {X O α σ : Type} {RX : X → Type} {RO : O → Type} {c : X → Bool} {h h' : (x : X) → σ → Prog O RO (RX x × σ)}
    (e : ∀ x s, c x = false → (h x s).Same (h' x s)) {p : Prog X RX α} (hp : Law.Calls c p 0) (s) : (p.serve h s).Same (p.serve h' s) := by
  induction p generalizing s with
  | ret a => exact .refl _
  | draw d k ih => exact Prog.Same.sample_right d fun b hb => ih b (hp b hb) s
  | ask x k ih =>
    have := hp.1
    exact Prog.Same.bind (e x s (by cases q : c x <;> simp_all)) fun r => ih r.1 (by simpa using hp.2 r.1) r.2
section
variable {G : Engine.Setup} {F : MoulinBlock.Engine.Face G} {α : Type} (K : After F α) (h : (x : F.Q) → K.σ → Prog K.Z K.V (F.R x × K.σ))
  {c : F.Q → Bool} {d : MoulinBlock.Engine.Move F → Bool} {ρ : MoulinBlock.Engine.Rules G}
theorem real_calls (hb : ∀ j v, Cnt (fun | .base x => c x | _ => false) (MoulinBlock.Engine.inTop F (F.box none (.toss j v))) 0)
    (hd : ∀ x, d (.base x) = false → c x = false) (s y) (hy : d y = false) (w) :
    Cnt (fun | .base x => c x | _ => false) (MoulinBlock.Engine.answer ρ s (MoulinBlock.Engine.real ρ s : MoulinBlock.Engine.Mode F) y w) 0 := by
  refine cnt_mode (fun _ _ => rfl) hb _ _ y (fun i v _ w a => ?_) (fun x q _ => ?_) _
  · simp only [MoulinBlock.Engine.real]
    cases w.entry ρ s a
    exacts [trivial, .call le_rfl]
  · subst q; exact (congrArg Bool.toNat (hd x hy)).le
attribute [local irreducible] MoulinBlock.Engine.answer MoulinBlock.Engine.real in
theorem real_off {u z} (hi : K.init = pure (u, z)) (e : ∀ x w, c x = false → (h x w).Same (K.answer x w))
    (hb : ∀ j v, Cnt (fun | .base x => c x | _ => false) (MoulinBlock.Engine.inTop F (F.box none (.toss j v))) 0)
    (hd : ∀ x, d (.base x) = false → c x = false) {A} (hA : ∀ i, Law.Calls d (A i) 0) :
    (After.real { K with answer := h } ρ).chance A = (K.real ρ).chance A := by
  have same : Prog.Same (Q := K.Z) (R := K.V) ((After.real { K with answer := h } ρ).play A) ((K.real ρ).play A) := by
    refine .trans (play_any { K with answer := h } ρ A hi rfl) (.trans (Prog.Same.right _ fun s => Prog.Same.left ?_ _) (play_any K ρ A hi rfl).symm)
    refine same_off (c := d) (fun y t hy => Prog.Same.map ?_ _) (hA _) _
    have := real_calls (ρ := ρ) hb hd s y hy t.1
    unfold Cnt at this
    refine same_off (fun x w hx => ?_) this _
    cases x; exacts [e _ _ hx, .refl _, .refl _]
  exact Hop.chance_congr (Prog.Same.lazy_eq same K.ν fun _ => none)
end
variable [Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}
/-- The moves whose notes differ. -/
def signing : Move (Block.scheme Q) → Bool | .step _ _ (.inl (.sign _)) | .step _ _ (.inr (.sum _)) => true | _ => false
theorem answer_same {x : Move (Block.scheme Q)} (h : signing x = false) (g) : (Joined.answer Q x g).Same ((Block.model Q).answer x g) := by
  cases x
  case step i n x =>
    have no : releases n x (g.state i) = none := by
      rcases x with _ | x; · rfl
      cases x <;> first | rfl | cases h
    rw [Joined.answer_step, step_eq]
    split_ifs
    swap; · exact .refl _
    rw [_root_.map_bind]
    refine Prog.Same.right _ fun _ => ?_
    rw [Functor.map_map, ← bind_pure_comp, ← bind_pure_comp]
    refine same_leaves (leaves_serve (plain (x := x) fun r e => by subst e; cases h) _ _) fun r hr => .of_eq ?_
    have : notes n x (g.state i) r.1.1.2 = r.1.1.2 := by
      rw [notes, no, List.filter_eq_self.2 fun y hy => by cases y <;> first | rfl | exact (hr _ hy).elim]; exact List.append_nil _
    simp only [Joined.mend, Option.elim, this]
  all_goals exact .refl _
def onPlay : Play Q Z C R → Bool | .base (.inl x) => signing x | _ => false
theorem admit_off (x : Play Q Z C R) (n : ℕ) : Law.Calls onPlay (admit Q x n) (onPlay x).toNat := by
  have one (y : Play Q Z C R) {γ : Type} (f : y.Reply → γ) {k : ℕ} (h : (onPlay y).toNat ≤ k) :
      Law.Calls onPlay (f <$> (call y : Prog (Play Q Z C R) MoulinBlock.Engine.Move.Reply _)) k := ⟨h, fun _ => trivial⟩
  rcases x with (x | x) | ⟨j, ⟨_ | _ | _⟩⟩ | _ | _ | _ | _ | _
  · rcases x with _ | _ | _ | ⟨_, (_ | _ | _ | _) | _⟩ <;> first | exact one _ _ le_rfl | trivial
  · exact one _ _ le_rfl
  · exact one _ _ le_rfl
  · refine ⟨le_rfl, fun l => ⟨le_rfl, fun r => ?_⟩⟩
    show Law.Calls _ (ite _ _ _) _
    split_ifs
    exacts [one _ _ le_rfl, trivial]
  · exact one _ _ le_rfl
  · exact one _ _ le_rfl
  · exact one _ _ le_rfl
  · exact ⟨le_rfl, fun l => one _ _ le_rfl⟩
  · refine ⟨le_rfl, fun l => ?_⟩
    show Law.Calls _ (ite _ _ _) _
    split_ifs
    exacts [one _ _ le_rfl, trivial, one _ _ le_rfl]
  · exact one _ _ le_rfl
theorem gate_same {x : Move (Block.scheme Q)} (h : signing x = false) (live g) :
    (gate Q live (Joined.answer Q) x g).Same (gate Q live (Block.model Q).answer x g) := by
  cases x <;> simp only [gate] <;> (try split_ifs) <;> first | exact answer_same h _ | exact .refl _
attribute [local irreducible] admit MoulinBlock.Engine.answer layout gate in
theorem one_game (n) {A : Attacker Q Z C R} (hA : ∀ i, Law.Calls onPlay (A i) 0) :
    Joined.forgery Q n A = played Q Z C R ((Block.model Q).unreleased 4) n A := by
  refine real_off (judged Q Z C R ((Block.model Q).unreleased 4)) _ (c := fun | .inl x => signing x | _ => false) (d := onPlay) rfl (fun x w hx => ?_)
    (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (fun x h => ?_) fun i => Law.calls_map.2 (serve_calls admit_off (hA i) 0)
  · rcases x with x | x
    · exact ((gate_same hx w.1.2 w.1.1).map _).trans (.of_eq (Functor.map_map (fun r : _ × Config (Block.scheme Q) => (r.1, r.2, w.1.2))
        (fun r => (r.1, r.2, w.2)) _).symm)
    · exact .refl _
  · cases x; exacts [h, rfl]
theorem later_off {α : Type} {p : Relay α} (h : p.Calls signing 0) : Law.Calls onPlay (Path.later p).run 0 := by
  have st : (Block.Witness.Stops.stopping p).Calls signing 0 := by
    induction p with
    | ret a => trivial
    | draw d k ih => exact fun b => ih b (h b)
    | ask x k ih => exact ⟨h.1, fun r => .ite trivial (by simpa using ih r (by simpa using h.2 r))⟩
  exact via_calls (fun x => by cases x <;> exact ⟨le_rfl, fun _ => trivial⟩) st.law
theorem keygen_off : Path.keygen.Calls signing 0 := by
  have b {α β : Type} {p : Relay α} {f : α → Relay β} (h : p.Calls signing 0) (h' : ∀ a, (f a).Calls signing 0) : (p >>= f).Calls signing 0 :=
    Prog.Calls.bind h h'
  have g (i n x) (h : signing (.step (S := Block.scheme caps) i n x) = false) : (go i n x).Calls signing 0 := .map (.call_zero h 0)
  have l (y) : (Block.Witness.look y).Calls signing 0 := .call_zero rfl 0
  have r (n x p) (h : ∀ i, signing (.step (S := Block.scheme caps) i n x) = false) : (Path.round n x p).Calls signing 0 :=
    b (g _ _ _ (h _)) fun _ => b (g _ _ _ (h _)) fun _ => b (l _) fun _ => trivial
  have v (n x p) (h : ∀ i, signing (.step (S := Block.scheme caps) i n (.inr x)) = false) : (Path.vow n x p).Calls signing 0 :=
    b (g _ _ _ (h _)) fun _ => b (g _ _ _ (h _)) fun _ => b (l _) fun _ => b (l _) fun _ => b (g _ _ _ rfl) fun _ => b (g _ _ _ rfl) fun _ => trivial
  exact b (r _ _ _ fun _ => rfl) fun _ => b (r _ _ _ fun _ => rfl) fun _ => b (v _ _ _ fun _ => rfl) fun _ => b (r _ _ _ fun _ => rfl) fun _ =>
    b (v _ _ _ fun _ => rfl) fun _ => b (b (g _ _ _ rfl) fun _ => b (g _ _ _ rfl) fun _ => trivial) fun _ => trivial
theorem session_off (o t v) : Law.Calls onPlay (session (Q := Q) (Z := Z) (C := C) (R := R) o t v) 0 := by
  have roll {β : Type} (l d) {f : ℕ → _ → MoulinBlock.Engine.Witness.Relay (face Q Z C R) β} (h : ∀ c j, Cnt onPlay (f c j) 0) :
      Cnt onPlay (MoulinBlock.Engine.Witness.roll l d f) 0 := by
    refine .map _ ?_
    induction l.zipIdx with
    | nil => trivial
    | cons x l ih => rw [List.mapM_cons]; exact (h _ _).bind (m := 0) fun _ => ih.bind (m := 0) fun _ => trivial
  refine Hop.calls_le (n := 0) (m := 0) (Cnt.bind (n := 0) (m := 0) (roll _ _ fun _ _ => .call le_rfl) fun first => ?_)
    (fun _ => ⟨le_rfl, fun _ => trivial⟩) le_rfl
  induction List.range ((Layout.kindOf t).last + 4) generalizing first with
  | nil => trivial
  | cons x l ih =>
    rw [List.foldlM_cons]
    refine Cnt.bind (n := 0) (m := 0) ?_ ih
    exact roll _ _ fun _ _ => ⟨le_rfl, fun _ => trivial⟩
theorem forger_off (msg) : Law.Calls onPlay (forger msg) 0 := by
  have b {α β : Type} {p : OptionT Player α} {f : α → OptionT Player β} (h : Law.Calls onPlay p.run 0) (h' : ∀ a, Law.Calls onPlay (f a).run 0) :
      Law.Calls onPlay (p >>= f).run 0 := Hop.calls_le (n := 0) (m := 0) h (fun r => by cases r; exacts [trivial, h' _]) le_rfl
  refine Law.calls_map.2 (b (b (session_off ..) fun _ => later_off keygen_off) fun _ => later_off ?_)
  exact Prog.Calls.bind (a := 0) (b := 0) (.call_zero rfl 0) fun _ => Prog.Calls.bind (a := 0) (b := 0)
    (Prog.Calls.via (k := 0) (fun _ => .call_zero rfl _) (.none _ 0)) fun _ => Prog.Calls.bind (a := 0) (b := 0) (.call_zero rfl 0) fun _ => trivial
omit [Params] in
theorem forges : Forges := fun msg => (one_game 4 fun _ => forger_off msg).symm ▸ chance_pos (win := (Block.model caps).unreleased 4) (.map (leads_opening.goes (by
  rintro _ ⟨m, w, ⟨g, live⟩, coins⟩ ⟨x, f, B, rfl, -, -, -, -, -, -, b, -, -, -, A⟩
  have T := (A msg).told
  have new (μ) : (Block.model caps).New g.log (g.log.Released μ) true 4 ⟨hold x, msg, sig0 0⟩ := fun h l ⟨r, _, e, _⟩ => by
    obtain rfl := line T l
    refine absurd e (not_le.2 (bears fun y p => p.elim (fun p => ?_) (· (Path.honest T _ _))).1)
    obtain ⟨n, -, p⟩ := party.1 p; simpa using (T.noted ..).1 p
  refine (Can.leads (live := live) (g := g) (P := fun a c => True ∈ (fixed table ((Block.model caps).unreleased 4 a c)).support)
    ((can_oracle _).then (by
      rintro _ _ ⟨rfl, rfl⟩
      refine (can_plain (p := digest (fun y => call (Oracle.hash y)) _ _) (fun _ _ => trivial) _).then ?_; rintro _ _ ⟨-, rfl⟩
      refine (can_oracle _).then ?_; rintro _ c ⟨rfl, rfl⟩
      exact .pure (mem_then True (mem_then True (mem_of_eq (fixed_verify _ 0)) (mem_true ⟨trivial, protects T (by simp) (by simp) _⟩))
        (mem_true ⟨trivial, new⟩)))) (bare_bet _ msg) m w coins).mono fun _ _ ⟨_, e, _, h, e'⟩ => e ▸ e' ▸ h)))
end Block.Late.Witness
