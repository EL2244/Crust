import Common.Hops.Proof.BoxFactor
import Common.Hops.Proof.Eval
import Common.Hops.Proof.On
import Common.Hops.Proof.PassTop
import Graupel.Proof.CommitClash
import Graupel.Proof.CommitCount
import Graupel.Proof.Lemmas.All
open Common.Hop Common.SmallRange
noncomputable section
namespace Graupel.Proof.Commit
open Classical Function Graupel.Proof.Games Common
open Common (Game Layer Gains onBelow)
open Common.Hop (Caller factoring)
open scoped ENNReal
variable {Q Z α σ : Type} {R : Q → Type} {V : Z → Type} {S : Setup}

theorem parted : Parted := fun I Q α R o => by
  refine ⟨fun A v hv k n => (hv k n).2 _ (by positivity), fun A q d h hA k n => ?_,
    fun I' Q' α' R' L o' c A n₀ x e ⟨s₀⟩ p u hx k n X P Y Z _ _ _ _ s W l f => ?_⟩
  · obtain ⟨⟨-, -, -, -, fr, -⟩, -, -, ⟨-, -, -, rule⟩, -⟩ := Quantum.allClaims''
    obtain ⟨e, caps⟩ := fr _ _ _ _ A o 1 q d h
    have := rule _ _ _ _ 1 q d h (caps hA) k n (2 ^ 512) (by positivity)
    rw [e] at this
    simpa only [deep, Nat.cast_one, mul_one, Nat.cast_pow, Nat.cast_ofNat] using this
  · rw [show W.run (framed (L.run A)) = ((Pass.relay L s₀).comp W).run (framed A) by rw [Common.run_comp, Pass.run_relay]]
    exact hx _ _ X P Y Z s _ l (Pass.fits_layer s₀ p u W f)
theorem factor_near {X P Y : Type} {Z : P → Type} [Fintype Y] [Nonempty Y] [∀ p, Fintype (Z p)] [∀ p, Nonempty (Z p)]
    (s : X → P) (B : Caller fun x : X => Y × Z (s x)) {M : ℕ} {x e : ℝ} (le : M ≤ Fintype.card Y)
    (h : Resists (Frame.mark fun _ => true) (framed B) 1 0 M x e) :
    Near ((factoring Y Z s false).chance B) ((factoring Y Z s true).chance B) x e := by
  have rule := h X P Y Z s (Rule.relayOf (Rule.sending (RG := fun c : Probe X => Y × Z (s c.point)) Probe.ask id) ()) le
    (Rule.fits_sending (RG := fun c : Probe X => Y × Z (s c.point)) Probe.ask id B fun _ => rfl)
  replace rule := Rule.run_relayOf (Rule.sending (RG := fun c : Probe X => Y × Z (s c.point)) Probe.ask id) () B ▸ rule
  have same (c : Bool) : (factoring Y Z s c).chance B =
      chance s c ((Rule.sending (RG := fun c : Probe X => Y × Z (s c.point)) Probe.ask id).run B ()) := by
    cases c
    · exact (chance_on ..).trans (congrArg (fun p => (lazy _ p _ true).toReal)
        ((Rule.play_route call B _ (by simp)).trans (Rule.served_sending (RG := fun c : Probe X => Y × Z (s c.point)) Probe.ask id B
          fun c => call (R := fun x => Y × Z (s x)) c.point).symm))
    · exact (chance_on ..).trans (congrArg (fun p => (lazy _ p _ true).toReal)
        ((Rule.play_route (SmallRange.factored s) B _ (by simp)).trans (Rule.served_sending
          (RG := fun c : Probe X => Y × Z (s c.point)) Probe.ask id B fun c => SmallRange.factored s c.point).symm))
  rw [same, same]; exact rule.2

variable (S) in
def toFactor : Layer Unit (Call.Reply S) Bool Unit (fun _ : Cell S => Value S) Bool :=
  ⟨Late S, S.O, S.VO, S.νO, fun _ => pure ((), .start S, fun _ => none),
    lateHost (fun z => call (Sum.inr z)) (fun c => call (Sum.inl c)) (fun _ => unif Dig) true, fun b s => pure (b && !s.1.clash)⟩
theorem serve_unit {Z' : Type} {V' : Z' → Type} (r : (z : Z) → Prog Z' V' (V z)) (p : Prog Z V α) :
    p.serve (fun z (u : Unit) => (·, u) <$> r z) () = (·, ()) <$> p.via r := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih =>
    show ((·, ()) <$> r z) >>= _ = _ <$> (r z >>= _)
    rw [bind_map_left, _root_.map_bind]; exact congrArg _ (funext ih)
theorem wins_unit {ν : (z : Z) → PMF (V z)} (h : (x : Q) → σ → Prog Z V (R x × σ)) (fin : α → σ → Bool) (p : Prog Q R α) :
    ∀ s T, wins ν (fun x (s : σ × Unit) => (fun r => (r.1, r.2, ())) <$> h x s.1) (fun a s => fin a s.1) p (s, ()) T =
      wins ν h fin p s T := by
  induction p with
  | ret a => exact fun s T => rfl
  | draw q k ih => exact fun s T => by simp only [wins_draw, ih]
  | ask x k ih => exact fun s T => by simp only [wins_ask, after_map, ih]
theorem chance_routed (ν : (z : Z) → PMF (V z)) (g : Cell S → Prog Z V (Value S)) (B : Caller (Call.Reply S)) :
    (Hop.box ν () (fun x u => (·, u) <$> g x) fun _ => True).chance ((toFactor S).run B) =
      (Game.on (laws S.νO ν) (pure ((), State.start S, fun _ => none)) (lateHost (fun z => call (Sum.inl z))
        (fun c => (g c).via fun z => call (Sum.inr z)) (fun _ => unif Dig) true) fun b s => pure (b && !s.1.clash)).chance B := by
  have e : Law.nest (toFactor S).host (under S.VO fun x (u : Unit) => (·, u) <$> g x) = fun x (s : Late S × Unit) =>
      (fun r => (r.1, r.2, ())) <$> lateHost (fun z => call (Sum.inl z)) (fun c => (g c).via fun z => call (Sum.inr z))
        (fun _ => unif Dig) true x s.1 := by
    funext x ⟨s, ⟨⟩⟩
    let r : (y : Cell S ⊕ S.O) → Prog (S.O ⊕ Z) (Two S.VO V) (Two (fun _ => Value S) S.VO y) :=
      fun | .inl c => second (g c) | .inr z => call (Sum.inl z)
    have a : (under S.VO fun x (u : Unit) => (·, u) <$> g x) = fun y u => (·, u) <$> r y :=
      funext₂ fun y u => by rcases y with c | z; exacts [Hop.via_map .., rfl]
    show _ <$> (lateHost (V := Two (fun _ : Cell S => Value S) S.VO) (fun z => call (Sum.inr z)) (fun c => call (Sum.inl c)) (fun _ => unif Dig) true x s).serve _ () = _
    rw [a, serve_unit]
    refine (Functor.map_map ..).trans (congrArg _ ((late_via r _ _ _ _ x s).trans ?_))
    simp only [via_call]; rfl
  rw [chance_wins, ← wins_unit, ← chance_wins, ← e, Hop.box, comp_on]
  simp only [decide_true, Bool.and_true]
  rfl
theorem part_near (B : Caller (Call.Reply S)) {n : ℕ} (u : Law.Calls Call.tests (B ()) n) {x e} (h : Parts Call.isOra B x e) :
    Near ((guarded S).chance B) ((last S).chance B) (x 1 n) (e 1 n) := by
  have own : (toFactor S).Own Call.isOra (onBelow fun _ => true) B n := by
    refine own_of_calls (toFactor S) _ _ Call.tests (fun _ => trivial) (fun x s hx => ?_) (fun _ _ => trivial) u
    rw [← mul_one x.tests.toNat]
    exact late_calls _ (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _ _ x s hx
  have := (parted _ _ _ _ _).2.2 _ _ _ _ (toFactor S) (fun _ => true) (max · 1) B n x e ⟨(.start S, fun _ => none)⟩
    (late_profile (fun _ _ => weigh_side _ (le_max_right ..)) (fun _ _ => weigh_below rfl (le_max_left ..)) _ _) own h 1 0
  have near := factor_near (Z := fun _ : S.Stem => S.Stream) Cell.stem ((toFactor S).run B) card_dig.ge this
  rw [show (factoring Dig (fun _ : S.Stem => S.Stream) Cell.stem false).chance ((toFactor S).run B) = (guarded S).chance B from
    chance_routed _ call B, show (factoring Dig (fun _ : S.Stem => S.Stream) Cell.stem true).chance ((toFactor S).run B) =
      (last S).chance B from (chance_routed _ (factored S) B).trans (congrArg (fun ν => (Game.on (laws S.νO ν) _ _ _).chance B)
        (funext (by rintro (_ | _) <;> rfl)))] at near
  simpa using near
end Graupel.Proof.Commit
