import MoulinUnaided.Proof.Played.Plan
import MoulinUnaided.Proof.KeyChain.Path
/-! # A path of the open game is a path under made keys -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.OneKey.Played
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined MoulinUnaided.Played Prog
open EngineWire.Played (nonces)
open IdealSigner (Oracle)
open MoulinUnaided.Witness (table mem_unif)

section
variable {τ : Types} {O X α β σ σ' : Type} {RO : O → Type} {RX : X → Type} {S : Scheme τ O RO} (M : Model S)
theorem walk_free {h : Host RO σ} {h' : Host RX σ'} {p : Prog O RO β} {s a s'} (w : Walk h p s a s') (c : p.Calls (fun _ => true) 0) (g) (t) :
    Walk h' (p.via g) t a t := by
  induction w with
  | ret => exact .ret _ _
  | draw b hb _ ih => exact .draw b hb (ih (c b))
  | ask => exact absurd c.1 (by simp)
theorem beside_walk {h : Host RO Unit} {h' : Host (Two RO RX) Bool} {y r} (start : h' (.inr y) false r true)
    (left : ∀ x r, h x () r () → h' (.inl x) true r true) (setup : S.setup.Calls (fun _ => true) 0) {C win} {A : Adversary S α}
    (w : Walk h (M.game C win A) () True ()) :
    Walk h' (MadeKeys.beside M C win fun i => .ask (.inr y) fun _ => (A i).via fun x => .ask (.inl x) .ret) false True true := by
  have lift {β : Type} {p : Prog O RO β} {a} (w : Walk h p () a ()) : Walk h' (p.via fun x => .ask (.inl x) .ret) true a true := by
    obtain ⟨_, m, rfl⟩ := w.sim (h' := fun x u r u' => Walk h' (.ask (.inl x) .ret) u r u') (I := fun _ u => u = true)
      (fun x _ r _ _ e m => ⟨true, by subst e; exact .call (left x r m), rfl⟩) true rfl
    exact m.via
  obtain ⟨u, _, w₁, w₃⟩ := w.split
  obtain ⟨i, _, w₁, w₂⟩ := w₁.split
  refine (walk_free w₁ setup _ false).bind (Walk.bind (a := u) (Walk.ask r true start ?_) (lift w₃))
  show Walk _ (Prog.serve _ (Prog.via _ _) _) _ _ _
  rw [serve_via]
  have := lift w₂
  rw [via_serve] at this
  convert this using 3 with x
  exact funext fun _ => serve_call ..
end
variable {T : Tools G₃} {α K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
/-- The key of parties 0 and 1 in key generation, and that of the share which the session `old` stored. -/
def first : EngineWire.Handle G₃ := (.inr (made, nonces made 0), 0, 1)
def stored (old : ℕ) : EngineWire.Handle G₃ := (.inl (0, old), 0, 1)
/-- On any streams, the open game has a path to the goal that reads under these two keys alone. -/
def Reaches (ω : Middle.Table) (win : Goal (Wired T) α) (p : Moves T α) : Prop := ∀ g fl, ∃ old, T.name old = (made, nonces made 0) ∧
  ∀ (ok : EngineWire.Handle G₃ → Prop) (ok' : T.suite.Handle → Prop), ok first → ok (stored old) →
    (∀ k, keyFor T k = .inl first ∨ keyFor T k = .inl (stored old) → ok' k) →
    Walk (rel ⟨ω, g, ok, fl, ok'⟩) ((model T).game {2} win fun w => (lifted (fun _ => p) w).via (carry (τ := τ))) () True ()
def isStored : PairKey T → Bool | .inl (.inl _, _) => true | _ => false
attribute [local irreducible] Engine.crs EngineWire.matrix Common.each in
theorem made_pos [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] {party : Fin σ.U → Fin 3}
    (F₀ : K₀ → Half κ σ (KeyChain.Context (MadeKeys.plan T) κ σ X) → Octets 32) (Ψ) {a b} (ha : party (σ.host a) = 0) (hb : party (σ.host b) = 1)
    {win : Goal (opened caps T limits 4).onBoard α} {p : Moves T α} (h : Reaches table (logged win).onWire p) : 0 < MadeKeys.chance party F₀ Ψ win (starting a b p) := by
  refine KeyChain.chance_pos (π := MadeKeys.plan T) (o := table) (s := ((made, nonces made 0), 0, 1)) (a := a) (b := b) F₀ Ψ.prf
    (fun z => by cases z <;> exact mem_unif _) ⟨rfl, fun e => (by rw [e, hb] at ha; cases ha), Prod.ext ha hb, fun _ _ e => nomatch e⟩ fun G => ?_
  obtain ⟨old, name, w⟩ := h (fun y => (G (isStored (T := T) (.inl y.1)) (.inl y.2)).1) fun y => (G (isStored (keyFor T y.1)) (.inr (T.suite.hashed y.2))).2
  replace w := w (fun k => k = first ∨ k = stored old) _ (.inl rfl) (.inr rfl) fun _ => id
  refine ⟨fun d => .inl (if d then stored old else first), true, fun d => by cases d; exacts [rfl, by rw [← name]; rfl], Walk.via ?_⟩
  refine Eq.mpr (congrArg (fun A => Walk _ (MadeKeys.beside (model T) {2} _ A) false True true) (funext fun i => ?_))
    (beside_walk (model T) (y := .inr (((made, nonces made 0), 0, 1), a, b)) (r := ()) (A := fun i => (lifted (fun _ => p) i).via (carry (τ := τ)))
      (.call ⟨rfl, rfl, rfl⟩) ?_ ?_ w)
  · refine congrArg (Prog.ask _) (funext fun _ => ?_)
    show (p.via _).via _ = _
    rw [lifted, via_via, via_via, via_via]
    exact congrArg p.via (funext fun x => (via_call ..).trans (via_via ..))
  swap
  · refine Prog.Calls.map (Prog.Calls.via (o := fun _ => true) (k := 1) (m := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) ?_)
    refine Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ _ => trivial) fun _ => trivial
    exact Prog.Calls.via (o := fun _ => false) (k := 0) (fun x => by cases x <;> first | trivial | exact fun _ => trivial) (.none _ 0)
  rintro ((z | y) | y) r m
  · exact .ask r true ⟨m, rfl⟩ (.ret _ _)
  · obtain ⟨q, rfl⟩ := m
    exact .ask _ true ⟨rfl, rfl, _, by rcases q with q | q <;> rw [q] <;> rfl, rfl⟩ (.ret _ _)
  · obtain ⟨q, rfl⟩ := m
    exact .ask _ true ⟨rfl, rfl, _, by rcases q with q | q <;> rw [q] <;> rfl, rfl⟩ (.ret _ _)
end MoulinUnaided.OneKey.Played
