import Glaze.Finer.Game.Proof.Parts.ThriftyEngine
import Glaze.Finer.Game.Proof.Parts.Sizes
-- A copy of `Glaze.Game.Proof.Parts.ThriftyBelow` for cells of 11 bits and more signers.
/-! # The reductions below the engine answer an oracle call by one draw or one call -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.OnParts
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical OnEngine JointTest
variable {Γ : Setting} {α : Type} {b : ℕ} (C : Finset (Party Γ.ρ))

/-- The calls that ask for no whole twist. -/
def plain₃ : (glaze Γ).O → Bool | .inr (.inl (.inr (.tossOut ..))) => false | _ => true
def plain₂ : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ → Bool | .inr (.inr (.tossOut ..)) => false | _ => true
variable {ω : Cut Γ.R.Word} {t : Bool}
/-- Marks on oracle calls, and one mark for all calls for a part of a twist. -/
def spun {O : Type} {RO : O → Type} {S : Scheme (types Γ) O RO} (c : O → Bool) (t : Bool) : Move S ⊕ Spin ω → Bool := Sum.elim (onOracle c) fun _ => t
theorem brief_own {D : Draws Γ.ρ Γ.R} (y : Part (glazeCut ω)) (m : plain₃ y.1 ∨ t) : Brief b (spun plain₃ t) (ownPart (D := D) y) := by
  obtain ⟨z | (z | z) | z, i⟩ := y
  case inr.inl.inr =>
    cases z
    case tossOut => exact ⟨m.resolve_left Bool.false_ne_true, fun _ => ⟨_, rfl⟩⟩
    all_goals exact ⟨rfl, fun _ => ⟨_, rfl⟩⟩
  all_goals exact ⟨rfl, fun _ => ⟨_, rfl⟩⟩
theorem frugal_seeded {D : Draws Γ.ρ Γ.R} {oneKey d} (h : ∀ z i, Light b (Part.law (All.cuts ω D oneKey d) ⟨.inr z, i⟩))
    {c : Part (All.cuts ω D oneKey d) → Bool} (hc : ∀ z u, c ⟨.inl z, u⟩ → plain₃ z ∨ t) (x) :
    Frugal b (onOracle c) (spun plain₃ t) fun A : Adversary (All.parted ω D oneKey d).scheme α => All.unseededParts C A x := by
  refine .after _ fun s => .after _ fun κ => ((Frugal.self _).serve (fun y T m => ?_) _).map _
  rcases y with ⟨z | z, i⟩ | _ | _ | _
  case oracle.inl => exact (brief_own ⟨z, i⟩ (hc z i m)).map _
  case oracle.inr => exact .cell (h z i) _ _ _
  all_goals exact absurd m Bool.false_ne_true
theorem frugal_streamed {P : Routine Γ.ρ Γ.R} {N : Tapes P.draws} {τ : Cut N.Tape} {oneKey d}
    (h : ∀ z i, Light b (Part.law (Streams.cuts ω N τ oneKey d) ⟨.inl (.inr z), i⟩))
    (h' : ∀ z i, Light b (Part.law (Streams.cuts ω N τ oneKey d) ⟨.inr z, i⟩))
    {c : Part (Streams.cuts ω N τ oneKey d) → Bool} (hc : ∀ z u, c ⟨.inl (.inl z), u⟩ → plain₃ z ∨ t) (x) :
    Frugal b (onOracle c) (spun plain₃ t) fun A : Adversary (Streams.parted ω N τ oneKey d).scheme α => Streams.unstreamedParts C A x := by
  refine .after _ fun s => .after _ fun κ => ((Frugal.self _).serve (fun y T m => ?_) _).map _
  rcases y with ⟨(z | z) | z, i⟩ | _ | _ | _
  case oracle.inl.inl => exact (brief_own ⟨z, i⟩ (hc z i m)).map _
  case oracle.inl.inr => exact .cell (h z i) _ _ _
  case oracle.inr => exact .cell (h' z i) _ _ _
  all_goals exact absurd m Bool.false_ne_true
theorem brief_extractor (Qa Qs Qr k y g) (m : plain₃ y) : Brief (2 ^ 19) (onOracle plain₂) (extractor C Qa Qs Qr k (.oracle y) g) := by
  rcases y with y | (z | z) | z
  case inl => exact ⟨rfl, fun _ => ⟨_, rfl⟩⟩
  case inr.inl.inl => exact ⟨rfl, fun _ => ⟨_, rfl⟩⟩
  case inr.inl.inr => exact ⟨by cases z <;> exact m, fun _ => ⟨_, rfl⟩⟩
  case inr.inr =>
    refine Brief.map (Brief.map (Brief.serve (o := Sum.isLeft) ?_ (fun y T m => ?_) _) _) _
    · exact ⟨rfl, fun _ => ⟨_, rfl⟩⟩
    rcases y with y | y
    exacts [.cell (light_ora₃ y) _ _ _, absurd m Bool.false_ne_true]
theorem frugal_board {D : Draws Γ.ρ Γ.R} (Qa Qs Qr x) : Frugal (2 ^ 19) (spun plain₃ t) (spun plain₂ t)
    fun A : Spinner ω D.scheme α => overBoard C Qa Qs Qr A x := by
  refine ((Frugal.self _).serve (fun y g m => ?_) _).map _
  rcases y with (y | _ | _ | _) | y
  case inl.oracle => exact (brief_extractor C Qa Qs Qr _ y g m).via fun _ m => .asks m
  case inr => exact ⟨m, fun _ => ⟨_, rfl⟩⟩
  all_goals exact absurd m Bool.false_ne_true
theorem brief_standing (Qa Qs Qr k y g) (m : plain₂ y) : Brief (2 ^ 19) (onOracle fun _ => true) (standing C Qa Qs Qr k (.oracle y) g) := by
  rcases y with y | z | z
  case inl => exact ⟨rfl, fun _ => ⟨_, rfl⟩⟩
  case inr.inl => exact ⟨rfl, fun _ => ⟨_, rfl⟩⟩
  refine Brief.map ?_ _
  cases z
  case tossOut => exact absurd m Bool.false_ne_true
  case pads => simp only [below]; split_ifs <;> exact .cell (light_ora₂ _ (by exact Bool.false_ne_true)) _ _ _
  case checkPad => simp only [below]; split_ifs <;> exact .cell (light_ora₂ _ (by exact Bool.false_ne_true)) _ _ _
  all_goals exact .cell (light_ora₂ _ (by exact Bool.false_ne_true)) _ _ _
theorem brief_spinning (Qa Qs Qr k y g) (m : plain₂ y) :
    Brief (2 ^ 19) (spun (fun _ => true) true) (spinning (ω := ω) C Qa Qs Qr k (.inl (.oracle y)) g) := by
  have e : mayRead g.1.2.1 (.oracle y) = [] := by
    rcases y with y | z | z
    case inr.inr => cases z <;> first | rfl | exact absurd m Bool.false_ne_true
    all_goals rfl
  obtain ⟨g, a⟩ := g
  simp only [spinning, e, List.foldlM_nil, pure_bind]
  exact Brief.map ((brief_standing C Qa Qs Qr k y _ m).via (o' := spun (fun _ => true) true)
    (h := fun x => call (R := Two Move.Reply (Part.Ans _)) (.inl x)) fun _ m => .asks m) _
theorem frugal_check (h : ∀ i, Light (2 ^ 19) (ω.β i)) (Qa Qs Qr x) : Frugal (2 ^ 19) (spun plain₂ false) (onOracle fun _ => true)
    fun A : Spinner ω (scheme₂ Γ) α => overCheck C Qa Qs Qr A x := by
  refine Frugal.aside (oz := fun _ => true) (((Frugal.self _).serve (fun y g m => ?_) _).map _) fun y _ => light_spin h y.2
  rcases y with (y | _ | _ | _) | y
  case inl.oracle => exact brief_spinning C Qa Qs Qr _ y g m
  all_goals exact absurd m Bool.false_ne_true
/-- The toss of each attempt, as a given function. -/
def tossedBy (f : B32 → ℕ → Option (Party Γ.ρ → Twist Γ.R)) : (y : Move (scheme Γ)) → Prog (Move (scheme Γ)) Move.Reply y.Reply
  | .ideal none (.twist id k) => pure (some (f id k)) | y => call y
theorem frugal_tossed (h : ∀ i, Light (2 ^ 19) (ω.β i)) (Qa Qs Qr x f) : Frugal (2 ^ 19) (spun plain₂ true) Move.isOracle
    fun A : Spinner ω (scheme₂ Γ) α => (overCheck C Qa Qs Qr A x).via (tossedBy f) := by
  have keep (y T) (m : spun (S := scheme Γ) (ω := ω) (fun _ => true) true y) :
      Brief (2 ^ 19) (onOracle fun _ => true) (keeps (V := Move.Reply) (Part.law fun _ : Dig × Party Γ.ρ × ℕ => twistCut ω) y T) := by
    rcases y with y | y
    · exact (Brief.asks (o := onOracle fun _ => true) (x := y) m).map _
    · simp only [keeps]
      split
      exacts [trivial, (Brief.draws (light_spin h y.2)).map _]
  have pass (y) (m : onOracle (S := scheme Γ) (fun _ => true) y) : Brief (2 ^ 19) Move.isOracle (tossedBy f y) := by
    cases y
    case oracle => exact .asks rfl
    all_goals exact absurd m Bool.false_ne_true
  simp only [overCheck, aside, via_map, serve_map, serve_serve_pair, via_serve]
  refine ((((Frugal.self _).serve (fun y g m => Brief.map ?_ _) _).map _).map _).map _
  rcases y with (y | _ | _ | _) | ⟨⟨s, l, n⟩, i⟩
  case inl.oracle => exact (brief_spinning C Qa Qs Qr _ y g.1 m).serve (fun y T m => (keep y T m).via pass) _
  case inr =>
    obtain ⟨⟨g, a⟩, T⟩ := g
    have last (w : Option (Twist Γ.R)) : Brief (2 ^ 19) Move.isOracle ((w.elim (.ask (.inr ⟨(s, l, n), i⟩) fun v => .ret (v, g, insert (s, l, n) a))
        fun v => pure ((twistCut ω).e v i, g, a) : Prog (Move (scheme Γ) ⊕ Spin ω) (Two Move.Reply (Part.Ans _)) _).serve
        (fun y T => (keeps (Part.law _) y T).via (tossedBy f)) T) := by
      refine Brief.serve ?_ (fun y T m => (keep y T m).via pass) _
      cases w
      exacts [⟨rfl, fun _ => ⟨_, rfl⟩⟩, trivial]
    simp only [spinning]
    cases g.2.2.tossed s
    exacts [last _, last _]
  all_goals exact absurd m Bool.false_ne_true
theorem frugal_fill (M : Model (scheme Γ)) (x) : Frugal b (onOracle fun _ => true) (onOracle fun _ => true)
    fun A : Adversary (scheme Γ) α => fill M C A x := by
  refine ((Frugal.self _).serve (fun y g m => ?_) _).map _
  cases y
  case oracle => exact ⟨rfl, fun _ => ⟨_, rfl⟩⟩
  all_goals exact absurd m Bool.false_ne_true
theorem frugal_simulate (U : PieceSet Γ.ρ) (Z j Qa Qs o) : Frugal (2 ^ 19) (onOracle fun _ => true) Sum.isLeft
    fun A : Adversary (scheme Γ) (Forgery (types Γ)) => simulate U Z j Qa Qs A o := by
  refine .after _ fun k => .after _ fun K => ((Frugal.self _).serve (fun y g m => ?_) _).bind _
  rcases y with (y | z) | _ | _ | _
  case oracle.inl => exact ⟨rfl, fun _ => ⟨_, rfl⟩⟩
  case oracle.inr => exact Brief.map (.cell (light_ora z) _ _ _) _
  all_goals exact absurd m Bool.false_ne_true
theorem brief_simHost (F : Signer) (k y s) (m : Sum.isLeft y) : Brief b (fun _ => true) (simHost F k y s) := by
  rcases y with y | y
  · refine Brief.map ?_ _
    unfold KeyOnly.read
    cases s.2.2 y
    exacts [.asks rfl, trivial]
  · exact absurd m Bool.false_ne_true
theorem frugal_solver (h : ∀ i, Light (2 ^ 19) (ω.β i)) {D : Draws Γ.ρ Γ.R} (n : Numbers) (Qr) (U : PieceSet Γ.ρ) (j o k) :
    Frugal (2 ^ 19) (spun plain₃ false) (fun _ => true) fun A : Spinner ω D.scheme (Forgery (types Γ)) => solverParts C n Qr U j A o k :=
  (((frugal_simulate U _ j _ _ o).comp fun x => (frugal_fill C _ x).comp fun x => (frugal_check C h _ _ _ x).comp
    (frugal_board C _ _ _)).serve (brief_simHost ((Γ.test U _).bare o _) k) _).map _

end Glaze.Game.OnParts
