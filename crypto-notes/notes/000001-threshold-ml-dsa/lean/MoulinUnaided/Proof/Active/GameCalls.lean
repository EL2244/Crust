import MoulinUnaided.Proof.Active.EngineReads
import MoulinUnaided.Proof.Active.EngineCalls
import MoulinUnaided.Proof.Active.Moved
import MoulinUnaided.Proof.WireKeys.Handles
import MoulinUnaided.Proof.CheapParty
/-! # The calls of the game under an active network -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined Suite
section
variable {τ : Types} [LinearOrder τ.Id] {O X α : Type} {RO : O → Type} {RX : X → Type} {ρ : Rounds τ.Id}
  {P : Protocol τ O RO ρ} {Γ : Suite ρ} (M : Model P.onBoard) (C : Finset τ.Id) (win : LogGoal P α) (A : Beside P Γ RX α)
omit [LinearOrder τ.Id] in
theorem serve_three {Q Q' σ β : Type} {R : Q → Type} {R' : Q' → Type} {o : Q' → Bool} {c₁ c₂ c₃ : Q → Bool} {k₁ k₂ k₃ m₁ m₂ m₃ : ℕ}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, (h x s).Calls o (k₁ * (c₁ x).toNat + k₂ * (c₂ x).toNat + k₃ * (c₃ x).toNat))
    {p : Prog Q R β} (h₁ : p.Calls c₁ m₁) (h₂ : p.Calls c₂ m₂) (h₃ : p.Calls c₃ m₃) (s) : (p.serve h s).Calls o (k₁ * m₁ + k₂ * m₂ + k₃ * m₃) := by
  simpa [Fin.sum_univ_three] using Prog.Calls.serve_sum (o' := o) (Finset.univ : Finset (Fin 3)) ![c₁, c₂, c₃] ![k₁, k₂, k₃] (m := ![m₁, m₂, m₃])
    (by simpa [Fin.sum_univ_three] using hh) (fun i _ => by fin_cases i; exacts [h₁, h₂, h₃]) s
/-- Marked calls of the oracles: the adversary's own, `a` in a step, `u` in a marked call of a resource, and `l` at the end. -/
theorem read_counts {o : O → Bool} {b : P.Ask → Bool} {a u l k s m : ℕ} (setup : P.setup.Calls o 0) (last : ∀ a w, (win a w).Calls o l)
    (step : ∀ i k x c s, (P.step i k x c s).Calls (Sum.elim (Sum.elim o fun _ => false) fun _ => false) a)
    (asks : ∀ i k x c s, (P.step i k x c s).Calls (Sum.elim (Sum.elim (fun _ => false) b) fun _ => false) 0)
    (ideal : ∀ bad c y z, (P.ideal bad c y z).Calls o (u * (b y).toNat))
    (h₁ : ∀ w, (A w).Calls (Sum.elim (realMoves o false fun _ => false) fun _ => false) k)
    (h₂ : ∀ w, (A w).Calls (Sum.elim (realMoves (fun _ => false) true fun _ => false) fun _ => false) s)
    (h₃ : ∀ w, (A w).Calls (Sum.elim (realMoves (fun _ => false) false b) fun _ => false) m) :
    (readGame M C win A).Calls (Sum.elim (Sum.elim o fun _ => false) fun _ => false) (k + a * s + u * m + l) := by
  have left {β Y : Type} {RY : Y → Type} {p : Prog O RO β} {n} (h : p.Calls o n) :
      (p.via fun y => (.ask (.inl y) .ret : Prog (O ⊕ Y) (Two RO RY) _)).Calls (Sum.elim o fun _ => false) n :=
    (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) h).mono (one_mul _).le
  have left' {β : Type} {p : Prog O RO β} {n} (h : p.Calls o n) : (p.via fun y => (.ask (.inl (.inl y)) .ret : Reading RO RX Γ _)).Calls
      (Sum.elim (Sum.elim o fun _ => false) fun _ => false) n :=
    (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) h).mono (one_mul _).le
  let o₁ : O ⊕ Γ.Handle × Γ.Input → Bool := Sum.elim o fun _ => false
  let b₁ : P.Ask ⊕ Γ.Prim → Bool := Sum.elim b fun _ => false
  have ide (bad c y z) : ((Unkeyed P Γ).ideal bad c y z).Calls o₁ (u * (b₁ y).toNat) := by
    rcases y with y | ⟨j, x⟩ | ⟨a, j, r⟩ | _
    · exact (left (ideal ..)).map
    · cases c with
      | none => trivial
      | some i => simp only [Suite.serve]; split_ifs; exacts [trivial, trivial, ⟨Nat.zero_le _, fun _ => trivial⟩]
    · refine Prog.Calls.map (Prog.Calls.map ?_)
      unfold lookup; split; exacts [trivial, fun _ => trivial]
    · trivial
  have whole {c : (O ⊕ Γ.Handle × Γ.Input) ⊕ P.Ask ⊕ Γ.Prim → Bool} {c' n} (hc : ∀ y, c (.inr (.inr y)) = false)
      (h1 : ∀ y, c (.inl (.inl y)) = c' (.inl (.inl y))) (h2 : ∀ y, c (.inr (.inl y)) = c' (.inl (.inr y)))
      (h : ∀ i k x e s, (P.step i k x e s).Calls c' n) (i k x e s) : ((Unkeyed P Γ).step i k x e s).Calls c n := by
    have code {β : Type} (p : Γ.Code β) : (P.code Γ (RO' := Two RO fun _ : Γ.Handle × Γ.Input => Γ.Stream) p).Calls c 0 :=
      Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => by exact ⟨by rw [hc]; rfl, fun _ => trivial⟩) (.none p 0)
    refine Prog.Calls.bind_le (code _) (fun _ => Prog.Calls.bind (Prog.Calls.serve (k := 1) (fun y _ => ?_) (h ..) _) fun _ =>
      Prog.Calls.bind (a := 0) (b := 0) (code _) fun _ => .pure _ 0) (by simp)
    rcases y with (y | y) | y
    exacts [⟨by rw [h1, one_mul], fun _ => trivial⟩, ⟨by rw [h2, one_mul], fun _ => trivial⟩, trivial]
  refine Prog.Calls.bind_le (left' setup) (fun r => Prog.Calls.bind (serve_three (k₁ := 1) (k₂ := a) (k₃ := u) (fun x g => ?_)
    (h₁ _) (h₂ _) (h₃ _) _) fun _ => left' (last ..)) (by simp)
  rcases x with x | x
  swap; · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  refine (Prog.Calls.via (o := o₁) (k := 1) (fun y => by rcases y with _ | _ <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩) ?_).mono (one_mul _).le
  rcases x with x | ⟨i, n, x⟩ | i | ⟨c, x⟩
  · exact ⟨by simp [o₁, realMoves], fun _ => trivial⟩
  · rw [carry_step, Model.answer]; split_ifs
    swap; · trivial
    refine .sample_bind fun c => Prog.Calls.bind_le (b := 0) (serve_three (c₁ := Sum.elim o₁ fun _ => false) (c₂ := Sum.elim (fun _ => false) b₁)
      (c₃ := fun _ => false) (k₁ := 1) (k₂ := u) (k₃ := 0) (fun y z => ?_) (whole (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) step ..)
      (whole (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) asks ..) (.none _ 0) _) (fun _ => .pure _ 0) (by simp [realMoves])
    rcases y with y | y
    exacts [⟨by simp, fun _ => trivial⟩, (ide ..).mono (by simp)]
  · trivial
  · rw [carry_ideal, Model.answer]; split_ifs
    exacts [(ide ..).map.mono (by cases x <;> simp [b₁, realMoves]), trivial]
/-- Further calls come from the adversary alone. -/
theorem read_further {e : X → Bool} {d} (h : ∀ w, (A w).Calls (Sum.elim (fun _ => false) e) d) :
    (readGame M C win A).Calls (Sum.elim (Sum.elim (fun _ => false) e) fun _ => false) d := by
  have left {β : Type} (p : Prog O RO β) : (p.via fun y => (.ask (.inl (.inl y)) .ret : Reading RO RX Γ _)).Calls
      (Sum.elim (Sum.elim (fun _ => false) e) fun _ => false) 0 :=
    Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none p 0)
  refine Prog.Calls.bind_le (left _) (fun r => Prog.Calls.bind (Prog.Calls.serve (k := 1) (fun x g => ?_) (h _) _) fun _ => left _) (by simp)
  rcases x with x | x
  · exact Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => by cases y <;> exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0)
  · exact ⟨(one_mul _).ge, fun _ => trivial⟩
open WireKeys in
/-- A step of `b` acts reads `(2 b + 1) N` streams at most. -/
theorem read_streams {b n} (hb : ∀ i k x c s, (P.step i k x c s).Calls Sum.isRight b)
    (h : ∀ w, (A w).Calls (Sum.elim (realMoves (fun _ => false) true fun _ => false) fun _ => false) n) :
    (readGame M C win A).Calls Sum.isRight ((2 * b + 1) * ρ.N * n) := by
  have left {β : Type} (p : Prog O RO β) : (p.via fun y => (.ask (.inl (.inl y)) .ret : Reading RO RX Γ _)).Calls Sum.isRight 0 :=
    Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none p 0)
  have move (x : Move (Real P Γ)) (g : Config (OpenS P Γ)) (I : ∀ i, WireKeys.Small (g.state i).2) :
      ((carry x).serve (wired M).answer g).Calls Sum.isRight ((2 * b + 1) * ρ.N * (realMoves (fun _ => false) true (fun _ => false) x).toNat) ∧
      Leaves (fun r => ∀ i, WireKeys.Small (r.2.state i).2) ((carry x).serve (wired M).answer g) := by
    rcases x with x | ⟨i, k, x⟩ | i | ⟨c, x⟩
    · exact ⟨⟨Nat.zero_le _, fun _ => trivial⟩, fun _ => I⟩
    · rw [carry_step, Model.answer]
      split_ifs
      swap; · exact ⟨trivial, I⟩
      refine ⟨.sample_bind fun c => Prog.Calls.bind_le (Prog.Calls.serve (k := 1) (fun y z => ?_) (calls_step hb i k x c _ (I i)).1 _)
        (fun _ => .pure _ 0) (by simp [realMoves]), fun c => (WireKeys.leaves_serve (calls_step hb i k x c _ (I i)).2 _ _).bind fun r h j => ?_⟩
      · rcases y with (y | y) | y
        exacts [⟨Nat.zero_le _, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, (calls_ideal _ _ y z).1.mono (one_mul _).ge]
      · by_cases e : j = i
        · subst e; simpa using h
        · simpa [e] using I j
    · exact ⟨trivial, I⟩
    · rw [carry_ideal, Model.answer]
      split_ifs with h
      exacts [⟨((calls_ideal _ _ x _).2 h).map.mono (Nat.zero_le _), Leaves.map _ (Leaves.of_forall (fun _ => I) _)⟩, ⟨trivial, I⟩]
  refine Prog.Calls.bind_le (left _) (fun r => Prog.Calls.bind (calls_serve (I := fun g : Config (Unkeyed P Γ) => ∀ i, WireKeys.Small (g.state i).2)
    (k := (2 * b + 1) * ρ.N) (fun x g I => ?_) (h _) fun _ _ _ => nofun) fun _ => left _) (by simp)
  rcases x with x | x
  · exact ⟨(Prog.Calls.via (k := 1) (fun y => by cases y <;> exact ⟨le_rfl, fun _ => trivial⟩) (move x g I).1).mono (one_mul _).le,
      WireKeys.leaves_via (move x g I).2 _⟩
  · exact ⟨⟨Nat.zero_le _, fun _ => trivial⟩, fun _ => I⟩
end

open OneKey (Tools closed)
open JoinedWhole (Want isBase)
open IdealSigner (Oracle)
attribute [local irreducible] layout handed Engine.crs EngineWire.constants
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits} {K₀ X β : Type} {κ : Capsule K₀} {σ : Slots}
theorem inner_calls {G : Engine.Setup} {o : Ora G → Bool} {c : Oracle → Bool} (e : ∀ z, o (.inl z) = c z) {p : Prog Oracle Oracle.Answer β} {m}
    (h : p.Calls c m) : (inner (G := G) p).Calls o m :=
  (Prog.Calls.via (k := 1) (fun z => by exact ⟨by rw [e, one_mul], fun _ => trivial⟩) h).mono (one_mul _).le
/-- A step calls the oracles 39 times at most and makes no move in the engine. -/
theorem heard_calls {c : (Ora (Z.setup C R) ⊕ Want Q T.engine) ⊕ Act rounds Val F → Bool} {a} (h1 : ∀ z, (c (.inl (.inl (.inl z)))).toNat ≤ a)
    (h2 : ∀ sid t new, c (.inl (.inr (.fetch sid t new))) = false) (h3 : ∀ sid x, c (.inl (.inr (.live sid x))) = false) (h4 : ∀ y, c (.inr y) = false)
    (i k x e m) : ((heard Q T L n).step i k x e m).Calls c (39 * a) := by
  let c₁ : (Oracle ⊕ Want Q T.engine) ⊕ Act rounds Val F → Bool
    | .inl (.inl z) => c (.inl (.inl (.inl z))) | .inl (.inr y) => c (.inl (.inr y)) | .inr y => c (.inr y)
  rw [heard_step]
  refine (Prog.Calls.via (o := c₁) (k := 1) (fun y => by rcases y with (_ | _) | _ <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩) ?_).mono (one_mul _).le
  refine .ite trivial (Prog.Calls.bind_le (a := 0) (b := 39 * a) ?_ (fun _ => .ite (Prog.Calls.map ?_) trivial) (by simp))
  · cases asked x
    exacts [trivial, ⟨(congrArg Bool.toNat (h3 ..)).le, fun _ => trivial⟩]
  · refine (Prog.Calls.via (o := fun | .inl (.inl z) => c (.inl (.inl (.inl z))) | _ => false) (k := 1) (fun y => ?_)
      (Machine.calls_step (a := a) (b := 0) h1 (fun _ => le_rfl) (fun _ => le_rfl) i k m.1 x)).mono (by simp)
    rcases y with (z | _ | _) | y
    exacts [⟨(one_mul _).ge, fun _ => trivial⟩, trivial, ⟨(congrArg Bool.toNat (h2 ..)).le, fun _ => trivial⟩,
      ⟨(congrArg Bool.toNat (h4 _)).le, fun _ => trivial⟩]
theorem fetch_free (bad c sid t new z) : ((protocol Q).ideal bad c (.fetch sid t new) z).Calls (fun _ => true) 0 := by
  obtain ⟨b, s⟩ := z
  cases c with
  | none => trivial
  | some i =>
    simp only [Prep.answer]
    cases b.may bad i sid t new with
    | none => trivial
    | some N => cases b.drawn sid; exacts [fun _ _ => trivial, trivial]
theorem upward_calls {α : Type} {A : Player Q T L n κ σ X α} {o o' e m} (h : ∀ x, (up x).Calls o' (o x).toNat)
    (hA : ∀ w, (A w).Calls (Sum.elim o e) m) (w) : (upward A w).Calls (Sum.elim o' e) m := by
  refine (Prog.Calls.via (k := 1) (fun y => ?_) (hA w)).mono (one_mul m).le
  rcases y with y | y
  · exact (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) (h y))
  · exact ⟨(one_mul _).ge, fun _ => trivial⟩
theorem setup_free (o : Ora (Z.setup C R) → Bool) : (heard Q T L n).setup.Calls o 0 :=
  (EngineWire.Apart.constants_free o).bind (b := 0) fun _ => trivial
theorem last_calls {o : Ora (Z.setup C R) → Bool} {c : Oracle → Bool} {l : ℕ} (e : ∀ z, o (.inl z) = c z)
    (h : ∀ u v x y, ((protocol Q).verify u v x y).Calls c l) (a : Forgery τ) (w : Log (heard Q T L n).onBoard) :
    (logged ((board Q T L n).unanswered 4) a w).Calls o l :=
  Prog.Calls.bind (b := 0) (Prog.Calls.bind (b := 0) (inner_calls e (h w.pub ..)) fun _ => trivial) fun _ => trivial
theorem upward_none {α : Type} (A : Player Q T L n κ σ X α) {o' : Move (Real (heard Q T L n) T.suite) → Bool} (h : ∀ x, (up x).Calls o' 0) (w) :
    (upward A w).Calls (Sum.elim o' fun _ => false) 0 :=
  upward_calls (o := fun _ => false) h (fun w => (Prog.Calls.none _ 0).of_le fun y => by cases y <;> exact id) w
theorem game_asks {A : Player Q T L n κ σ X (Forgery τ)} {k s m w p d : ℕ} (hA : Bounded A k s m w p d) :
    Crossed.Asking (game ((board Q T L n).unanswered 4) A) (k + 39 * s + 5) (1280 * (s + m)) d := by
  have steps := upward_calls (A := A) (o := (· matches .step ..)) (o' := realMoves (τ := τ) (fun _ => false) true fun _ => false) (e := fun _ => false)
    (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial)
    fun w => (hA.steps w).of_le fun y => by rcases y with (_ | _ | _ | _) | _ <;> exact id
  have oracles := read_counts (τ := τ) (board Q T L n) C (logged ((board Q T L n).unanswered 4)) (upward A) (o := Sum.isLeft) (b := fun _ => false)
    (a := 39) (u := 0) (l := 5) (k := k) (m := 0) (setup_free _)
    (last_calls (c := fun _ => true) (fun _ => rfl) fun _ _ _ _ => Prog.Calls.bind (a := 1) (.call_one _) fun _ => .accepts (k := 1) (fun _ => .call_one _) ..)
    (heard_calls (a := 1) (fun _ => le_rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ => rfl)
    (heard_calls (a := 0) (fun _ => le_rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ => rfl)
    (fun bad c y z => by
      rcases y with _ | _ | _ | y
      · exact (inner_calls (fun _ => rfl) (fetch_free ..)).map
      · trivial
      · trivial
      show Prog.Calls _ (ite _ _ _) _
      split_ifs with h; · trivial
      refine Prog.Calls.map (Prog.Calls.serve (k := 1) (m := 0) (fun x u => ?_) (EngineWire.quiet_lines (e := outside) _ _ _ _ (fun _ _ => rfl)
        (fun _ _ => rfl) (y := y) (fun x e => h (by rw [e]; rfl)) _) _)
      rcases x with x | x
      swap; · exact ⟨le_rfl, fun _ => trivial⟩
      refine inner_calls (c := fun _ => true) (fun _ => rfl) ?_
      rcases x with ((_ | _ | _ | _) | ⟨_ | v, _ | _⟩) | _ | ⟨v, e⟩
      any_goals trivial
      exacts [⟨le_rfl, fun _ => trivial⟩, .ite (fun _ => trivial) trivial, fun _ => trivial, .ite (fun _ => trivial) trivial])
    (upward_calls (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) hA.oracles) steps
    (upward_none A fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial)
  have early := read_counts (τ := τ) (board Q T L n) C (logged ((board Q T L n).unanswered 4)) (upward A)
    (o := (· matches .inr (.inr _))) (b := Want.isMessage) (a := 0) (u := 1280) (l := 0) (k := 0) (setup_free _)
    (last_calls (c := fun _ => false) (fun _ => rfl) fun _ _ _ _ => .none _ 0)
    (heard_calls (a := 0) (fun _ => le_rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ => rfl)
    (heard_calls (a := 0) (fun _ => le_rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ => rfl)
    (fun bad c y z => by
      rcases y with _ | _ | _ | y
      · exact (inner_calls (c := fun _ => false) (fun _ => rfl) (.none _ _)).map
      · trivial
      · trivial
      refine .ite trivial (Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun x u => ?_) (EngineWire.reads_lines _ _ _ _ y _) _).mono ?_))
      · rcases x with x | x
        exacts [inner_calls (c := fun _ => false) (fun _ => rfl) (.none _ _), ⟨le_rfl, fun _ => trivial⟩]
      · rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> exact le_rfl)
    (upward_none A fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) steps
    (upward_calls (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) hA.messages)
  have later := read_streams (τ := τ) (board Q T L n) C (logged ((board Q T L n).unanswered 4)) (upward A) (b := 2) (fun i k x c z => by
    rw [heard_step]
    exact Prog.Calls.via (k := 1) (o := Sum.isRight) (fun y => by rcases y with (_ | _) | _ <;> exact ⟨le_rfl, fun _ => trivial⟩)
      (JoinedWhole.acts_joined i k x c z)) steps
  refine ⟨(Prog.Calls.via (k := 1) (fun y => ?_) oracles).mono (by simp), (Prog.Calls.via (k := 1) (fun y => ?_) (early.or later)).mono
    (le_of_eq (by show _ * (_ + (2 * 2 + 1) * 256 * s) = _; ring)), fun j => (Prog.Calls.via (k := 1) (fun y => ?_)
    (read_further (τ := τ) (board Q T L n) C _ (upward A) (upward_calls (o := fun _ => false)
      (fun x => (Prog.Calls.none _ 0)) (hA.opens j)))).mono (one_mul d).le⟩
  all_goals rcases y with ((_ | (_ | _) | ⟨_, _⟩) | _) | ⟨_, _, _⟩ <;> first | exact ⟨(one_mul _).ge, fun _ => trivial⟩ | trivial
theorem solvers (hK : Crossed.Solvers) : Solvers := fun Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p d hA =>
  have c := hK _ _ _ _ _ _ _ (plan T) κ σ party F₀ Ψ.prf (flat T) _ (.random Oracle.law) _ _ _ (game_asks hA)
  ⟨c, (c.clash _).map⟩
end MoulinUnaided.Active
