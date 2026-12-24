import MoulinUnaided.Statement.ReleasedWire
import MoulinUnaided.Proof.Wire
import MoulinUnaided.Proof.Light
import MoulinUnaided.Proof.Many.Last
/-! # Late approval under the compiler of the channels -/
noncomputable section
namespace MoulinUnaided.Released
open Classical Common Common.Threshold Common.Channels Moulin
open IdealSigner (Oracle)

open Many in
/-- Logs that agree give one verdict. -/
theorem agree_goal {S S' : Scheme τ Oracle Oracle.Answer} {Q} {c : Config S} {c' : Config S'} (e : Agree c.log c'.log)
    (v : S.verify = S'.verify) (f : Forgery τ) : Sim Eq ((capped S Q).unreleased 4 f c) ((capped S' Q).unreleased 4 f c') := by
  have new {S S' : Scheme τ Oracle Oracle.Answer} {w : Log S} {w' : Log S'} (e : Agree w w') (p : ∀ μ, (capped S Q).New w (w.Released μ) true 4 f)
      (μ) : (capped S' Q).New w' (w'.Released μ) true 4 f := by
    have b : Bear (capped S Q) (capped S' Q) := ⟨rfl, rfl⟩
    have r : w.Released = w'.Released := by unfold Log.Released; rw [e.party, e.started, e.noted]
    exact fun h l ⟨q, a, x, y, z⟩ => p μ h (e.symm.line ⟨rfl, rfl⟩ l) ⟨q, a, by rwa [e.enough b, r], by rwa [e.honest b, r],
      fun t j h a => ⟨(z t j (e.honest b ▸ h) (e.answered ▸ a)).1, nofun⟩⟩
  simp only [Model.unreleased, Model.forged, Model.valid, v]
  exact ((Sim.refl _).map (U := fun a a' => a = a') fun _ _ x => by
    rw [x]; exact propext (and_congr_right' ⟨e.protects ⟨rfl, rfl⟩, e.symm.protects ⟨rfl, rfl⟩⟩)).map
      fun _ _ x => by rw [x]; exact propext (and_congr_right' ⟨new e, new e.symm⟩)
theorem agree_add {S S' : Scheme τ Oracle Oracle.Answer} {w : Log S} {w' : Log S'} (e : Agree w w') {i n x x' o o' l}
    (h : ∀ c, x = .inl c ↔ x' = .inl c) : Agree (w.add (.step i n x o l)) (w'.add (.step i n x' o' l)) :=
  ⟨e.card, e.given, Many.corrupt_add.trans (e.corrupt.trans Many.corrupt_add.symm), by funext j k c; simp only [Many.started_add, e.started, h],
    by funext j k c; simp only [Many.noted_add, e.noted]⟩
open Many in
theorem board_eq (Q C) (B : Adversary (protocol Q).onBoard (Forgery τ)) :
    (board Q).adv (.random Oracle.law) C ((board Q).unreleased 4) B = forgery Q C fun x => (B x).via (same Q) := by
  refine Sim.pr (Sim.bind (T := fun a b => a.1 = b.1 ∧ Agree a.2.log b.2.log ∧ a.2.state = b.2.state ∧ a.2.shared = b.2.shared)
    (.draw _ fun s => ?_) fun ⟨a, c⟩ ⟨_, c'⟩ ⟨e, l, _⟩ => by cases e; exact agree_goal l rfl _) _
  show Sim _ (Prog.serve _ _ _) (Prog.serve _ (Prog.via _ _) _)
  rw [serve_via]
  refine Sim.serve (Rel := fun (c : Config (protocol Q).onBoard) (c' : Config (scheme Q)) => Agree c.log c'.log ∧ c.state = c'.state ∧ c.shared = c'.shared)
    (fun x ⟨w, st, z⟩ ⟨w', _, _⟩ _ ⟨l, a, b⟩ => ?_) _ (Prog.Calls.none _ 0)
    ⟨⟨rfl, rfl, by funext; simp [Log.Corrupt], by funext; simp [Log.Started], by funext; simp [Log.Noted]⟩, rfl, rfl⟩
  cases a; cases b
  replace l : Agree w w' := l
  have ideal (bad c y z) : (protocol Q).onBoard.ideal bad c y z = (scheme Q).ideal bad c y z := by rcases y with _ | _ | _ <;> rfl
  rcases x with y | ⟨i, n, x⟩ | i | ⟨c, y⟩ <;> simp only [same, serve_call]
  · exact .ask _ fun _ => .ret ⟨rfl, l, rfl, rfl⟩
  · have g : (¬ w'.Corrupt i ∧ (model Q).allows w' i n x ∧ (x.isLeft → ∀ t, ¬ w'.Started i n t)) ↔
        (¬ w.Corrupt i ∧ (board Q).allows w i n x ∧ (x.isLeft → ∀ t, ¬ w.Started i n t)) := by
      simp only [model, board, capped, l.corrupt, l.started]
    by_cases h : ¬ w.Corrupt i ∧ (board Q).allows w i n x ∧ (x.isLeft → ∀ t, ¬ w.Started i n t)
    swap; · rw [Model.answer, Model.answer, if_neg h, if_neg (g.not.2 h)]; exact .ret ⟨rfl, l, rfl, rfl⟩
    have : ((protocol Q).onBoard.step i n x () (st i)).serve ((protocol Q).onBoard.link w.Corrupt i) z =
        ((scheme Q).step i n x () (st i)).serve ((scheme Q).link w'.Corrupt i) z := by
      show Prog.serve _ (Prog.via _ (_ <$> _)) _ = Prog.serve _ (_ <$> Prog.via _ _) _
      rw [via_map, Common.serve_map, Common.serve_map, serve_via, serve_via, l.corrupt]
      refine congrArg _ (congrArg (fun h => Prog.serve h _ _) (funext₂ fun c s => ?_))
      rcases c with (_ | _) | _ <;> rfl
    rw [Model.answer, Model.answer, if_pos h, if_pos (g.2 h)]
    refine .draw _ fun _ => ?_
    show Sim _ (((protocol Q).onBoard.step i n x () (st i)).serve _ z >>= _) (((scheme Q).step i n x () (st i)).serve _ z >>= _)
    rw [this]
    exact (Sim.refl _).bind fun r _ e => by cases e; exact .ret ⟨rfl, agree_add l fun _ => .rfl, rfl, rfl⟩
  · rw [Model.answer, Model.answer, if_neg fun e => e.1, if_neg fun e => e.1]; exact .ret ⟨rfl, l, rfl, rfl⟩
  · rw [Model.answer, Model.answer, ideal]
    dsimp only; rw [← l.corrupt]
    split_ifs
    · exact (Sim.refl _).map fun r _ e => by cases e; exact ⟨rfl, l, rfl, rfl⟩
    · exact .ret ⟨rfl, l, rfl, rfl⟩
theorem budget {f Q A} (hA : Bounded f Q A) : Budget (protocol Q) (suite f) A (2 ^ 72) (2 ^ 180) 2 :=
  ⟨fun w => (hA.1 w).of_le fun x => by cases x <;> exact id,
    fun w => (hA.2 w).of_le fun x => by rcases x with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ <;> exact id, fun _ _ x _ _ => (acts_step x).map⟩
theorem onWire_of (h : Forgeries) : OnWire := fun f Q C A hA => by
  have := ((h τ _ _ rounds (protocol Q) (suite f) (board Q) (.random Oracle.law) C 4 _ _ _
    ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []) (fun _ => .init, (.empty, 0), .init _)).1 A (budget hA)).2.2
  have r := running _ _ _ _ _ _ (.random Oracle.law) f.hash readView
    (toCollision (τ := τ) (Γ := suite f) (leftOpen f Q C A) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])) readView_injective
  unfold wireForgery wireCost wireAdvantages toHash overBoard
  unfold leftOpen at r ⊢
  unfold price at this
  rw [← board_eq]
  refine this.trans (add_le_add (by convert le_rfl) (add_le_add (add_le_add (by convert le_rfl) (by convert r)) (small_guesses f)))
theorem wireCounted : WireCounted := fun f Q A n M hn hM => by
  have calls := sameCalls τ _ _ _ rounds (protocol Q) (suite f) A 2
  have lift {c : Move (scheme Q) → Bool} {c' : Move (protocol Q).onBoard → Bool} (e : ∀ x, (same Q x).Calls c (1 * (c' x).toNat)) {k w}
      (a : (simulator 2 A w).Calls c' k) : Law.Calls c (overBoard f Q A w) k := by
    have := (Prog.Calls.via e a).law; rwa [one_mul] at this
  exact ⟨fun w => lift (c' := Move.isOracle) (fun x => by cases x <;> exact ⟨le_rfl, fun _ => trivial⟩)
    (((calls n).1 _ _ _ hn w).of_le fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> exact id),
    fun w => lift (fun x => by cases x <;> exact ⟨le_rfl, fun _ => trivial⟩) ((calls M).2 hM w)⟩
theorem wireSecure_of (h : OnWire) (s : Secure) : WireSecure := fun f Q C A α n M hQ hα hA hn hM le => by
  have c := wireCounted f Q A n M hn hM
  have := s Q C (overBoard f Q A) α n (5 * M) ⟨hQ, hα, c.1, c.2, by omega⟩
  have k := h f Q C A hA
  exact ⟨by linarith [this.1], by linarith [this.2]⟩
end MoulinUnaided.Released
