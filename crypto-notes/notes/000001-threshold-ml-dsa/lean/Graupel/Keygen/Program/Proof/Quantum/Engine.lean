import Graupel.Keygen.Program.Proof.Quantum.Tools
import MoulinUnaided.Proof.EngineWire.JoinTop
/-! # The engine's steps between a quantum adversary and the later game -/
noncomputable section
namespace Graupel.Keygen.Program.Quantum
open Classical Common _root_.Quantum _root_.Quantum.Lifting
open Moulin.Engine (Setup Face After Rules Crs Mode Top Mid Move World inTop draws)
open MoulinUnaided.Joined (Cnt serve_calls via_calls cnt_mode cnt_advance cnt_settle)
section
variable {Q G Z α β σ : Type} {R : Q → Type} {RG : G → Type} {W : Z → Type} {o m m' : Q → Bool} {a : G → Bool} {n : ℕ}
theorem calls_of_le {p : Prog Q R α} (e : ∀ x, m x → m' x) (h : Law.Calls m' p n) : Law.Calls m p n := by
  induction p generalizing n with
  | ret b => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    have l : (m x).toNat ≤ (m' x).toNat := by cases hx : m x <;> simp [e x, hx]
    exact ⟨l.trans h.1, fun r => Law.calls_mono (ih r (h.2 r)) (by omega)⟩
theorem plain_via (ι : Q → G) (e : ∀ x, RG (ι x) → R x) (hι : ∀ x, o x → a (ι x)) {f : Prog Q R α} (u : Law.Plain o f n) :
    Law.Plain a (f.via fun x => .ask (ι x) fun r => .ret (e x r)) n := by
  induction f generalizing n with
  | ret b => trivial
  | draw q f ih => exact u.elim
  | ask x f ih => exact ⟨hι x u.1, u.2.1, fun r => ih _ (u.2.2 _)⟩
theorem plain_raise {f : Prog (Empty ⊕ Z) (Two Nothing W) α} (u : Law.Plain (fun _ => true) f n) :
    Law.Plain (fun _ => true) (Hop.raise f) n := by
  induction f generalizing n with
  | ret b => trivial
  | draw q f ih => exact u.elim
  | ask x f ih =>
    rcases x with x | x
    exacts [x.elim, ⟨rfl, u.2.1, fun r => ih _ (u.2.2 _)⟩]
theorem spends_lower {p : Prog Z W α} {P : α → ℕ → Prop} (h : Law.Spends (fun _ => true) p n P) :
    Law.Spends (fun _ => true) (Hop.lower p) n P := by
  induction p generalizing n with
  | ret b => exact h
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem spends_serve {g : (x : Q) → σ → Prog G RG (R x × σ)} {B : α → Prop} (hg : ∀ x s, ¬ m x → Law.Calls a (g x s) 0)
    {p : Prog Q R α} (hp : Law.Spends m p 0 fun y _ => B y) (s) (k) : Law.Spends a (p.serve g s) k fun r _ => B r.1 := by
  induction p generalizing s k with
  | ret b => exact hp
  | draw q f ih => exact fun b hb => ih b (hp b hb) s k
  | ask x f ih =>
    have hx : ¬ m x := fun e => by simpa [e] using hp.1
    exact Law.spends_bind.2 (Law.spends_of_calls (hg x s hx) (Nat.zero_le _) fun r _ _ => ih r.1 (by simpa using hp.2 r.1) r.2 _)
theorem calls_if {p p' : Prog Q R α} {b : Prop} {i : Decidable b} (h : Law.Calls o p n) (h' : Law.Calls o p' n) :
    Law.Calls o (@ite _ b i p p') n := by cases i <;> assumption
theorem calls_draws {p : Moulin.Engine.M α} : Law.Calls o (draws p : Prog Q R α) 0 :=
  via_calls (c := fun _ => false) (fun | .hash _ => trivial | .gauss .. | .pick _ => fun _ _ => trivial) (Prog.Calls.none _ 0).law
end

variable {G : Setup} {F : Face G} {α : Type} {K : After F α} {c : F.Q → Bool} {w q d h M : ℕ}
/-- Marks calls of the later game by c and entries of outputs by t. -/
def top (c : F.Q → Bool) (t : Bool) : Top F → Bool | .base y => c y | .enter .. => t | .draw .. => false
/-- What the counts read of the later game, where c marks the calls that may come in superposition. -/
structure Cheap (K : After F α) (c : F.Q → Bool) (w : ℕ) : Prop where
  marked : Law.Pointwise c (fun _ => true) 1 K.answer
  outer : ∀ y, c y → F.outer y
  box : ∀ v x, Cnt (top c false) (inTop F (F.box v x)) 0 ∧ Cnt (top (!c ·) true) (inTop F (F.box v x)) 1
  init : Law.Calls (fun _ => true) K.init w
  other : ∀ y s, ¬ c y → Law.Calls (fun _ => true) (K.answer y s) w
  enter : ∀ v e s, Law.Calls (fun _ => true) (K.enter v e s) w
  last : ∀ a s, Law.Calls (fun _ => true) (K.last a s) w
theorem Cheap.around (k : Cheap K c w) (x s) (hx : ¬ top c false x) :
    Law.Calls (fun _ => true) (K.around x s) (w * (top (!c ·) true x).toNat) := by
  cases x with
  | base y => exact Law.calls_mono (k.other y s hx) (by simp [top, show c y = false by simpa [top] using hx])
  | draw => exact fun _ _ => trivial
  | enter v e => exact Law.calls_mono (k.enter v e s) (mul_one w).ge
/-- A step with no marked call and at most n other calls of the later game. -/
def Few (c : F.Q → Bool) {β : Type} (p : Mid F β) (n : ℕ) : Prop := Cnt (top c false) p 0 ∧ Cnt (top (!c ·) true) p n
theorem Cheap.few (k : Cheap K c w) {β : Type} {p : Mid F β} {n} (u : Few c p n) (s) :
    Law.Calls (fun _ => true) ((ofCoins p).serve K.around s) (w * n) := serve_apart k.around u.1 u.2 s
/-- A marked call goes through to the later game, which keeps its state. -/
theorem around_base (pw : Law.Pointwise c (fun _ => true) 1 K.answer) {y} (hy : c y) {β : Type} (e : F.R y → β) (s) :
    ∃ f : Prog K.Z K.V (F.R y), Law.Plain (fun _ => true) f 1 ∧
      (ofCoins (e <$> Coin.call (Top.base y) : Mid F β)).serve K.around s = (fun r => (e r, s)) <$> f := by
  obtain ⟨f, u, eq⟩ := pw y s hy
  refine ⟨f, u, ?_⟩
  show K.answer y s >>= _ = _
  rw [eq, bind_map_left]; rfl
/-- The mode passes a session by one call at most, which is not marked. -/
def Lean (c : F.Q → Bool) (μ : Mode F) : Prop := ∀ w i a v, Few c (μ.pass w i a v) 1
theorem few_real (ρ : Rules G) (s w i a v) : Few c ((Moulin.Engine.real ρ s : Mode F).pass w i a v) 1 := by
  simp only [Moulin.Engine.real]
  cases w.entry ρ s a
  exacts [⟨trivial, trivial⟩, ⟨.call le_rfl, .call le_rfl⟩]
theorem few_final (k : Cheap K c w) (ρ : Rules G) (s) (z : World G) (a v) : Few c (z.finalCall (F := F) ρ s a v) 1 := by
  unfold World.finalCall
  split
  · split
    exacts [k.box _ _, ⟨trivial, trivial⟩]
  · exact ⟨trivial, trivial⟩
theorem few_answer (k : Cheap K c w) (ρ : Rules G) (s) {μ : Mode F} (l : Lean c μ) (x) (hx : ¬ MoulinUnaided.EngineWire.Join.netMark c false x) (z) :
    Few c (Moulin.Engine.answer ρ s μ x z) (MoulinUnaided.EngineWire.Join.netMark (!c ·) true x).toNat := by
  refine ⟨cnt_mode (fun _ _ => rfl) (fun _ _ => (k.box _ _).1) ρ s (fun w i a v => (l w i a v).1) x
    (fun y e => by subst e; simpa [top, MoulinUnaided.EngineWire.Join.netMark] using hx) z, ?_⟩
  have one (hx' : ∀ y, x ≠ .base y) := cnt_mode (e := top (!c ·) true) (fun _ _ => rfl) (fun _ _ => (k.box _ _).2) ρ s
    (fun w i a v => (l w i a v).2) x (fun y e => absurd e (hx' y)) z
  cases x with
  | base y => exact .ite (.map _ (.call le_rfl)) trivial
  | start j t =>
    refine .ite ((cnt_advance (fun _ _ => rfl) _ _).bind (m := 0) fun r => ?_) trivial
    cases r
    exacts [cnt_settle (fun _ _ => rfl) _ _ _ _ _, trivial]
  | audit => trivial
  | look => trivial
  | _ => exact one nofun

/-- The common form of the real game and of the solvers. -/
def shape (K : After F α) {P J ι β : Type} (str : P → J) (ans : P → (x : Move F) → World G → Mid F (x.Reply × World G))
    (pre : ι → Moulin.Engine.M β) (post : β → Mid F P) (accept : World G → Prop) : Layer (F.I × J) (Move.Reply (F := F)) α ι Nothing Bool where
  σ := P × World G × K.σ
  Z := K.Z
  V := K.V
  ν := K.ν
  first i := Hop.lower do
    let b ← draws (pre i); let y ← K.init; let r ← (ofCoins (post b)).serve K.around y.2
    pure ((y.1, str r.1), r.1, ⟨[], [], [], []⟩, r.2)
  host x t := Hop.lower ((fun r : (x.Reply × World G) × K.σ => (r.1.1, t.1, r.1.2, r.2)) <$> (ofCoins (ans t.1 x t.2.1)).serve K.around t.2.2)
  last a t := Hop.lower ((· && decide (accept t.2.1)) <$> K.last a t.2.2)
variable {P J ι β : Type} {str : P → J} {ans : P → (x : Move F) → World G → Mid F (x.Reply × World G)}
  {pre : ι → Moulin.Engine.M β} {post : β → Mid F P} {accept : World G → Prop}
theorem base_of {x : Move F} (hx : MoulinUnaided.EngineWire.Join.netMark c false x) : ∃ y, c y ∧ x = .base y := by
  cases x <;> first | exact ⟨_, hx, rfl⟩ | cases hx
theorem shape_pointwise (pw : Law.Pointwise c (fun _ => true) 1 K.answer)
    (base : ∀ p y z, c y → ans p (.base y) z = (fun r => (some r, z)) <$> Coin.call (Top.base y)) :
    Law.Pointwise (MoulinUnaided.EngineWire.Join.netMark c false) (fun _ => true) 1 (shape K str ans pre post accept).host := fun x t hx => by
  obtain ⟨y, hy, rfl⟩ := base_of hx
  obtain ⟨f, u, e⟩ := around_base pw hy (fun r => (some r, t.2.1)) t.2.2
  refine ⟨some <$> Hop.lower f, (plain_map _).2 (plain_via Sum.inr (fun _ => id) (fun _ _ => rfl) u), ?_⟩
  simp only [shape]
  rw [base _ _ _ hy]
  erw [e]
  simp only [Hop.lower, via_map, Functor.map_map]
  exact (Functor.map_map some (·, t) _).symm
theorem runs_shape (k : Cheap K c w) {𝒜 : _root_.Quantum.Attacker (F.I × J) (Move F) Move.Reply α} (u : 𝒜.Caps (MoulinUnaided.EngineWire.Join.netMark c false) 1 q d h)
    (hm : ∀ i, Law.Calls (MoulinUnaided.EngineWire.Join.netMark (!c ·) true) (𝒜.shadow i) M) {B : P → Prop}
    (base : ∀ p y z, c y → ans p (.base y) z = (fun r => (some r, z)) <$> Coin.call (Top.base y))
    (few : ∀ p x z, B p → ¬ MoulinUnaided.EngineWire.Join.netMark c false x → Few c (ans p x z) (MoulinUnaided.EngineWire.Join.netMark (!c ·) true x).toNat)
    (start : ∀ b, Law.Spends (top (fun _ => true) true) (ofCoins (post b)) 0 fun p _ => B p) :
    Runs 𝒜 (shape K str ans pre post accept) q d (h + w * (M + 2)) := by
  refine runs_of _ (B := fun t => B t.1) u hm (shape_pointwise k.marked base) (fun j => spends_lower ?_)
    (fun x t hx ht => spends_lower (Law.spends_map.2 (Law.spends_of_calls (k.few (few _ x _ ht hx) _) le_rfl fun _ _ _ => ht)))
    fun a t => Law.calls_iff.2 (spends_lower (Law.calls_iff.1 (Law.calls_map.2 (k.last _ _))))
  refine Law.spends_bind.2 (Law.spends_of_calls calls_draws (Nat.zero_le _) fun b m hm => Law.spends_bind.2
    (Law.spends_of_calls k.init (by omega) fun y _ _ => Law.spends_bind.2 (spends_serve (fun x s hx => ?_) (start b) _ _)))
  cases x <;> first | exact absurd rfl hx | exact fun _ _ => trivial
/-- A draw of trapdoors, and then a value. -/
theorem spends_post {γ : Type} {D : Mid F γ} (hD : Cnt (top (fun _ => true) true) D 0) {f : γ → P} {B : P → Prop} (hf : ∀ π, B (f π)) :
    Law.Spends (top (fun _ => true) true) (ofCoins (D >>= fun π => pure (f π))) 0 fun p _ => B p := by
  erw [MoulinUnaided.Joined.ofCoins_bind']
  exact Law.spends_bind.2 (Law.spends_of_calls hD le_rfl fun π _ _ => hf π)
end Graupel.Keygen.Program.Quantum
