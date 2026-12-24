import MoulinUnaided.Requests.Tries.Second.Proof.Screen
import MoulinUnaided.Requests.Tries.Second.Proof.Whole
import MoulinUnaided.Tries.Second.Proof.Top
/-! # Both runs pass with two tries -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Requests.Tries.Second
open MoulinUnaided.Lists (τ' rounds' State)
open Active (Ora)
open Common Common.Threshold Moulin Classical Function MoulinUnaided.Joined MoulinUnaided.Played
open Common.Channels hiding Fine
open Active.Keyed (Fine any members seated turn_fine unvoided_pos)
open Active.Tries.Second (twice)
open OneKey (seat)
open OneKey.Played (G₃ trio limits made loaded stored)
open MoulinUnaided.Requests.Played (caps Moves Net inEngine resource oracle go need)
open EngineWire.Played (nonces crowd turn)
open EngineWire.Apart (leaves_state leaves_map leaves_mono)
open EngineWire.Apart.Witness (walk_leaves walk_unvia)
open IdealSigner (Oracle)
open Screen (Table Heard sided played played_bind screen_leaves played_lost idle_leaves session_tail keyFor_of calm lost_stays gate_keeps read_fine ideal_keeps
  Start start beside game_split start_inv played_fst ask_lift)
set_option linter.unusedSectionVars false
open MoulinUnaided.Requests.Played (Streams isStored)
open Played.Again (host rel tryKey P₃ M₃ Can)
open Active.Tries.Second (put_apply plus plus_comm apart)
open MoulinUnaided.Witness (table mem_unif)
variable {α β K₀ X : Type} {κ : Capsule K₀} {σ : Slots} {T : Tools G₃} {party : Fin σ.U → Fin 3} [AddCommGroup (Octets 32)]
  (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : Storing T) (u : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀))

/-- The keys are those of the draw `u`. -/
def below : Host (KeyChain.InnerAns κ σ Oracle.Answer X (Octets 32) (Crossed.Use (plan T) κ σ) Stream) Unit := fun x s y s' =>
  Walk (still table) (Crossed.keyed (π := plan T) Ψ.prf (flat T) F₀ u (fun _ p => (u.2 p.slot).2) x) s y s'
def both (t : Table T κ σ) (o : ℕ) (a b : Fin σ.n) : Table T κ σ :=
  Active.Tries.Second.put (Active.Tries.Second.put t (side T o, false) ⟨a, σ.host b, (u.2 a).1, (u.2 b).1⟩) (side T o, true) ⟨b, σ.host a, (u.2 a).1, (u.2 b).1⟩
def key (a b : Fin σ.n) : Octets 32 := plus (F₀ (u.2 a).2 (.inr (.inr ((made, 0, 1), false, (u.2 a).1, (u.2 b).1))))
  (F₀ (u.2 b).2 (.inr (.inr ((made, 0, 1), true, (u.2 a).1, (u.2 b).1))))
theorem read_side {t : Table T κ σ} {o a b} (h₀ : t (side T o, false) = some ⟨a, σ.host b, (u.2 a).1, (u.2 b).1⟩)
    (h₁ : t (side T o, true) = some ⟨b, σ.host a, (u.2 a).1, (u.2 b).1⟩) (da : κ.decaps (u.1 (σ.host a)).2 (u.2 a).1 = (u.2 a).2)
    (db : κ.decaps (u.1 (σ.host b)).2 (u.2 b).1 = (u.2 b).2) {x st} (root : (plan T).root x = some (side T o, st)) (c) :
    Walk (below F₀ Ψ u) (Crossed.gate (O := Oracle) (RO := Oracle.Answer) party (.inr (c, x)) (t, False)) () (Crossed.stream (π := plan T) Ψ.prf (flat T) (key F₀ u a b) (side T o) st x, t, False) () := by
  cases c <;> rw [Crossed.gate, root] <;> simp only [h₀, h₁, Option.bind_some, Option.map_some] <;> refine Walk.ask (h := below F₀ Ψ u) _ () ?_ (.ret _ _)
  · simp only [below, Crossed.keyed, Crossed.Held.from, Bool.not_false, if_true, db]; exact .ret _ _
  · simp only [below, Crossed.keyed, Crossed.Held.from, Bool.not_true, Bool.false_eq_true, if_false, da]; rw [key, plus_comm]; exact .ret _ _
variable (party) in
/-- The oracles, the exchange, and the streams of `s` once the sides hold `t₀`. -/
def named' (s : Streams T) (t₀ : Table T κ σ) : Host (Two (Two (Active.Ora.Ans G₃) (Crossed.Asks.Ans (plan T) κ σ X (Octets 32))) fun _ : Point (τ := τ') T.suite => T.suite.Stream)
    (Table T κ σ)
  | .inl (.inl y), t, r, t' => (y.isRight → t = t₀) ∧ t' = t ∧ rel s (.inl y) () r ()
  | .inl (.inr y), t, r, t' => Walk (below F₀ Ψ u) (Crossed.gate party (.inl (.inr y)) (t, False)) () (r, t', False) ()
  | .inr y, t, r, t' => t = t₀ ∧ t' = t ∧ rel s (.inr y.2) () r ()
variable {F₀ Ψ u} {s : Streams T} {t₀ : Table T κ σ}
theorem lift_open {D : Prog (Played.Again.Opened T) (Played.Again.Opened.Ans T) β} {r} (h : Walk (rel s) D () r ()) {nm i}
    (e₁ : ∀ y, nm (.inl y) = .ask (.inl (.inl y)) .ret) (e₂ : ∀ y, nm (.inr y) = .ask (.inr (i, y)) .ret) :
    Walk (named' party F₀ Ψ u s t₀) (D.via nm) t₀ r t₀ := by
  obtain ⟨_, m, rfl⟩ := h.sim (h' := fun x t r t' => Walk (named' party F₀ Ψ u s t₀) (nm x) t r t') (I := fun _ t => t = t₀) (fun x _ r _ _ e m => ⟨t₀, by
    subst e; cases x
    exacts [e₁ _ ▸ .call ⟨fun _ => rfl, rfl, m⟩, e₂ _ ▸ .call ⟨rfl, rfl, m⟩], rfl⟩) t₀ rfl
  exact m.via
theorem lift_moves {p : Moves T β} {c a c'} (h : Walk (rel s) (p.serve host c) () (a, c') ()) :
    Walk (named' party F₀ Ψ u s t₀) ((Screen.raised 2 (p.via (recast (X := X)))).serve (reading (board 2 caps T twice 6)) c) t₀ (a, c') t₀ := by
  obtain ⟨_, m, e, rfl⟩ := h.unserve.sim (h' := atop (named' party F₀ Ψ u s t₀) fun x c => (Screen.raised 2 (recast (X := X) x)).serve (reading (board 2 caps T twice 6)) c)
    (I := fun v w => w.1 = v.1 ∧ t₀ = w.2) (fun x v r v₁ ⟨_, _⟩ ⟨e, e'⟩ m => ⟨(v₁.1, t₀), by
      dsimp only at e e'; subst e e'
      have go (y : Move (Real (P₃ T) T.suite)) {r} (m : Walk (rel s) (((call y).via (carry (τ := τ'))).serve (Played.Again.model T).answer v.1) () r ()) :
          Walk (named' party F₀ Ψ u s t₀) (reading (RX := Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) (board 2 caps T twice 6) (.inl y) v.1 >>= pure) t₀ r t₀ := by
        rw [via_call] at m; exact (lift_open m (fun _ => rfl) fun _ => rfl).bind (.ret _ _)
      have stay {γ : Type} {x y : γ} (m : Walk (rel s) (.ret x) () y ()) : Walk (named' (X := X) party F₀ Ψ u s t₀) (.ret x) t₀ y t₀ := by
        cases m; exact .ret _ _
      cases x
      exacts [go _ m, go _ m, stay m, go _ m], rfl, rfl⟩) (c, t₀) ⟨rfl, rfl⟩
  have := m.serve
  rw [e] at this
  rw [Screen.raised, via_via, serve_via]
  exact this
theorem lift_hand {o a b} {t : Table T κ σ} (ha : party (σ.host a) = 1) (hb : party (σ.host b) = 0) (f₀ : t (side T o, false) = none) (f₁ : t (side T o, true) = none)
    (na : ∀ s', ∀ p ∈ t s', p.slot ≠ a ∧ p.slot ≠ b) (c) :
    Walk (named' party F₀ Ψ u s t₀) ((Screen.raised 2 (hand (X := X) o a b)).serve (reading (board 2 caps T twice 6)) c) t ((), c) (both u t o a b) := by
  have ne : σ.host a ≠ σ.host b := fun q => by rw [q, hb] at ha; cases ha
  have g₀ : Crossed.Free party t (side T o, false) a (σ.host b) := ⟨f₀, hb, ha, ne, fun s' p e => (na s' p e).1⟩
  have g₁ : Crossed.Free party (Active.Tries.Second.put t (side T o, false) ⟨a, σ.host b, (u.2 a).1, (u.2 b).1⟩) (side T o, true) b (σ.host a) :=
    ⟨by simp [put_apply, f₁], ha, hb, ne.symm, fun s' p e => by
      rcases Crossed.held_get e with ⟨-, rfl⟩ | ⟨-, e⟩; exacts [fun c => ne (congrArg σ.host c), (na s' p e).2]⟩
  refine .ask (u.2 a).1 t (.ask _ () (.ret _ _) (.ret _ _)) (.ask (u.2 b).1 t (.ask _ () (.ret _ _) (.ret _ _)) 
    (.ask () (Active.Tries.Second.put t (side T o, false) ⟨a, σ.host b, (u.2 a).1, (u.2 b).1⟩) ?_ (.ask () _ ?_ (.ret _ _))))
  · simp only [named', Crossed.gate, if_pos g₀]; exact .ask _ () (.ret _ _) (.ret _ _)
  · simp only [named', Crossed.gate]; erw [if_pos g₁]; exact .ask _ () (.ret _ _) (.ret _ _)
/-- On any streams, the open game has a path to the goal that reads under the keys of both tries alone. -/
def Reaches (win : Goal (heard 2 caps T twice 6).onBoard α) (p : Moves T α) : Prop := ∀ g fl (ok : EngineWire.Handle G₃ → Prop) (ok' : T.suite.Handle → Prop), ok (tryKey 0) →
  (∀ h, Played.Again.Later T h → ok h) → (∀ k h, keyFor T k = .inl h → Played.Again.Later T h → ok' k) →
  Can ⟨table, g, ok, fl, ok'⟩ p (Played.Again.start T (Moulin.Proof.Wit.pathString (box trio {2} 256))) fun a c => Played.Again.Inner ⟨table, g, ok, fl, ok'⟩ (logged win a (plain c.log)) True
attribute [local irreducible] Engine.crs EngineWire.matrix Common.each in
theorem game_walk {win : Goal (heard 2 caps T twice 6).onBoard α} {p : Moves T α} (c : Reaches win p) {a b a' b'} (ha : party (σ.host a) = 1) (hb : party (σ.host b) = 0) (ha' : party (σ.host a') = 1)
    (hb' : party (σ.host b') = 0) (na : a ≠ a') (nb : b ≠ b') (d : ∀ s ∈ [a, b, a', b'], κ.decaps (u.1 (σ.host s)).2 (u.2 s).1 = (u.2 s).2) :
    Walk (below F₀ Ψ u) ((game win (handing (X := X) a b a' b' p)).serve (Crossed.gate party)
      (fun _ => none, False)) () (True, both u (both u (fun _ => none) 0 a b) 2 a' b', False) () := by
  let t₀ : Table T κ σ := both u (both u (fun _ => none) 0 a b) 2 a' b'
  let k₂ (st : Bool) := if st then (Ψ.prf (key (T := T) F₀ u a' b') (.inr ((plan T).label (side T 2)))).2 else key (T := T) F₀ u a' b'
  let K (h : EngineWire.Handle G₃) := if h = tryKey 0 then key (T := T) F₀ u a b else k₂ (isStored (T := T) (.inl h))
  let s : Streams T := ⟨table, fun y => (Ψ.prf (K y.1) (.inl (.inl y.2))).1.1, fun h => h = tryKey 0 ∨ Played.Again.Later T h,
    fun y => (Ψ.prf (k₂ (isStored (keyFor T y.1))) (.inl (.inr (T.suite.hashed y.2)))).1.2, fun k => ∃ h, keyFor T k = .inl h ∧ Played.Again.Later T h⟩
  obtain ⟨x, g', m, last⟩ := c s.g s.fl s.ok s.ok' (.inl rfl) (fun _ => .inr) fun _ h e l => ⟨h, e, l⟩
  have root {h} (l : Played.Again.Later T h) : (keys T).root (.inl h) = some (side T 2, isStored (T := T) (.inl h)) ∧ h ≠ tryKey 0 := by
    rcases l with rfl | ⟨old, e, rfl⟩
    exacts [⟨rfl, fun e => apart (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj e).1)).2⟩, ⟨by show some ((T.name old, _), true) = _; rw [e]; rfl, nofun⟩]
  have ab {x y : Fin σ.n} (hx : party (σ.host x) = 1) (hy : party (σ.host y) = 0) : x ≠ y := fun q => by rw [q, hy] at hx; cases hx
  have w : Walk (named' party F₀ Ψ u s t₀) (named win (handing (X := X) a b a' b' p))
      (fun _ => none) True t₀ := by
    let str := Moulin.Proof.Wit.pathString (box trio {2} 256)
    refine Walk.bind (s' := fun _ => none) (a := ((), fun _ => ((Machine.init, fun _ => none), ∅), (Played.Again.start T str).shared.1)) ?_ (Walk.bind (s' := t₀) (a := (x, g')) ?_ ?_)
    · refine Walk.via (Walk.bind (a := str) (Walk.bind (a := str) (OneKey.Played.walk_draws _ _ OneKey.Played.origin0.1)
        (Walk.bind (a := 0) (.draw 0 EngineWire.Witness.matrices_zero (.ret _ _)) ?_)) (.ret _ _))
      have key {h : Host (Active.Ora.Ans G₃) (Table T κ σ)} (s : Engine.Crs G₃) (e : s.W = 0) :
          Walk h (pure { s with W := fun j => Engine.nth (0 : EngineWire.Matrices) (G₃.point j - 1) }) (fun _ => none) s (fun _ => none) := by
        rw [(OneKey.Played.nth_zero _).trans e.symm]; exact .ret _ _
      exact key _ rfl
    · rw [show ∀ x, upward 2 (handing (X := X) a b a' b' p) x = Screen.raised 2 (handing (X := X) a b a' b' p x) from
        fun _ => congrArg (Prog.via · _) (funext fun y => by cases y <;> rfl)]
      simp only [handing, Screen.raised, via_bind, serve_seq]
      refine (lift_hand ha hb rfl rfl (fun _ _ e => by cases e) _).bind ((lift_hand ha' hb' ?_ ?_ (fun s' p e => ?_) _).bind (lift_moves m))
      · simp [both, put_apply, apart]
      · simp [both, put_apply, apart]
      · rcases Crossed.held_get e with ⟨-, rfl⟩ | ⟨-, e⟩
        · exact ⟨(ab ha' hb).symm, nb⟩
        rcases Crossed.held_get e with ⟨-, rfl⟩ | ⟨-, e⟩
        exacts [⟨na, ab ha hb'⟩, nomatch e]
    · have := lift_open (party := party) (F₀ := F₀) (Ψ := Ψ) (u := u) (t₀ := t₀) (i := none) last
        (nm := fun | .inl y => .ask (.inl (.inl y)) .ret | .inr y => .ask (.inr (none, y)) .ret) (fun _ => rfl) fun _ => rfl
      rwa [via_via] at this
  replace w := Active.Played.only w ((named_readers τ' _ _ _ _ _ rounds' _ T.suite (board 2 caps T twice 6) {2} _).2 _)
  have h₀ : t₀ (side T 0, false) = some ⟨a, σ.host b, (u.2 a).1, (u.2 b).1⟩ ∧ t₀ (side T 0, true) = some ⟨b, σ.host a, (u.2 a).1, (u.2 b).1⟩ := by
    constructor <;> simp [t₀, both, put_apply, apart.symm]
  have h₂ : t₀ (side T 2, false) = some ⟨a', σ.host b', (u.2 a').1, (u.2 b').1⟩ ∧ t₀ (side T 2, true) = some ⟨b', σ.host a', (u.2 a').1, (u.2 b').1⟩ := by
    constructor <;> simp [t₀, both, put_apply]
  have r₀ {x} := read_side (party := party) F₀ Ψ u h₀.1 h₀.2 (d a (by simp)) (d b (by simp)) (x := x) (st := false)
  have r₂ {x st} := read_side (party := party) F₀ Ψ u h₂.1 h₂.2 (d a' (by simp)) (d b' (by simp)) (x := x) (st := st)
  obtain ⟨⟨_, _⟩, m, rfl⟩ := w.sim (h' := atop (below F₀ Ψ u) fun y t => (sided (Q := caps) (call y)).serve (Crossed.gate party) t) (I := fun t v => v.1 = (t, False))
    (fun y t r t₁ ⟨_, _⟩ e ⟨fits, m⟩ => ⟨((t₁, False), ()), by
      cases e
      rcases y with ((z | (_ | _) | ⟨i, x⟩) | y) | ⟨i, k, x⟩
      · obtain ⟨-, rfl, rfl⟩ := m; exact .ask _ () (.call rfl) (.ret _ _)
      · exact m.2.2.elim
      · exact m.2.2.elim
      · obtain ⟨e, rfl, ok, rfl⟩ := m
        cases e rfl
        rcases ok with q | q
        · have := r₀ (x := .inl x) (by show (keys T).root (.inl x.handle) = _; rw [q]; rfl) (i = some x.handle.2.2)
          refine this.bind ?_
          simp only [s, K, if_pos q]; exact .ret _ _
        · have := r₂ (x := .inl x) (root q).1 (i = some x.handle.2.2)
          refine this.bind ?_
          simp only [s, K, if_neg (root q).2]; exact .ret _ _
      · exact Walk.bind (h := below F₀ Ψ u) m (.ret _ _)
      · obtain rfl : k = T.suite.handle x.2.1 x.2.2.1 x := (not_not.1 (of_decide_eq_false fits)).1
        obtain ⟨rfl, rfl, ⟨h, ok, l⟩, rfl⟩ := m
        exact (r₂ (x := .inr x) (st := isStored (keyFor T (T.suite.handle x.2.1 x.2.2.1 x))) (by show (keys T).root (keyFor T _) = _; rw [ok]; exact (root l).1) _).bind (.ret _ _), rfl⟩)
    ((fun _ => none, False), ()) rfl
  have := m.serve
  rw [game, serve_via]
  convert this using 2
  funext y t
  rw [sided, via_call]
  rcases y with ((z | (_ | _) | ⟨i, x⟩) | y) | ⟨i, k, x⟩ <;> rfl
omit [AddCommGroup (Octets 32)]
attribute [local irreducible] played game Screen.beside in
theorem screened_pos [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : Storing T) {a b a' b'}
    (ha : party (σ.host a) = 1) (hb : party (σ.host b) = 0) (ha' : party (σ.host a') = 1) (hb' : party (σ.host b') = 0) (na : a ≠ a') (nb : b ≠ b') (hf : κ.failure < 1 / 4)
    {win : Goal (heard 2 caps T twice 6).onBoard α} {γ : Type} (p : Moves T γ) (f : γ → Moves T α) {P : γ → Prop} (ok : Fine (moveOk T true) any P p) (few : p.Calls starts 4)
    (ok' : ∀ x, P x → Fine (moveOk T false) any (fun _ => True) (f x)) (h : Reaches win (p >>= f)) : 0 < chance party F₀ Ψ win (handing (X := X) a b a' b' (p >>= f)) := by
  obtain ⟨u, hu, d⟩ := Active.Tries.Second.right_four a b a' b' hf
  have r := game_walk (F₀ := F₀) (Ψ := Ψ) (X := X) h ha hb ha' hb' na nb d
  refine unvoided_pos (o := table) (fun z => by cases z <;> exact mem_unif _) hu (t := (both u (both u (fun _ => none) 0 a b) 2 a' b', False)) ?_
  replace r := Eq.mp (congrArg (Walk _ · _ _ _) (game_split (Z := trio) party _ _ _)) r
  refine Eq.mpr (congrArg (Walk _ · _ _ _) (game_split (Z := trio) party _ _ _)) ?_
  obtain ⟨⟨s, _⟩, _, r₀, r⟩ := r.split
  obtain ⟨I, rfl⟩ := walk_leaves r₀ (start_inv (G := 2) (Q := caps) (Z := trio) (T := T) (L := twice) (n := 6) (X := X) (κ := κ) party)
  obtain ⟨⟨⟨x, g'⟩, t₁⟩, _, r₁, r₂⟩ := r.split
  have nl : ¬ t₁.2 := fun l => by unfold Screen.beside at r₂; exact walk_leaves r₂ (lost_stays _ _ l)
  refine r₀.bind (Walk.bind (a := ((x, g'), t₁)) ?_ r₂)
  dsimp only [screened]
  rw [played_fst]
  refine (?_ : ∃ w', Walk _ _ () (((x, w'), g'), t₁) ()).elim fun _ m => m.map _
  refine ask_lift rfl I (fun _ => rfl) r₁ fun c g₁ t₁ I A r => ask_lift rfl I A r fun c' g₁ t₁ I A r => ask_lift rfl I A r fun _ g₁ t₁ I A r =>
    ask_lift rfl I A r fun _ g₁ t₁ I A r => ask_lift rfl I A r fun c g₁ t₁ I A r => ask_lift rfl I A r fun c' g₁ t₁ I A r => ask_lift rfl I A r fun _ g₁ t₁ I A r =>
    ask_lift rfl I A r fun _ g₁ t₁ I A r => lift_two p f ok few ok' I A ?_ nl r
  have ab {x y : Fin σ.n} (hx : party (σ.host x) = 1) (hy : party (σ.host y) = 0) : x ≠ y ∧ σ.host x ≠ σ.host y := by
    constructor <;> exact fun q => by rw [q, hy] at hx; cases hx
  have step {w : Known T σ} {o x y} (hx : party (σ.host x) = 1) (hy : party (σ.host y) = 0) (h : ∀ c, w.keyed (side T o, c) = none) (n : ∀ s', w.keyed s' ≠ some x ∧ w.keyed s' ≠ some y) :
      w.Free party (side T o, false) x (σ.host y) ∧ Known.Free party { w with keyed := update w.keyed (side T o, false) x } (side T o, true) y (σ.host x) :=
    ⟨⟨h _, hy, hx, (ab hx hy).2, fun s' => (n s').1⟩, (update_of_ne (by simp) ..).trans (h _), hx, hy, (ab hx hy).2.symm, fun s' => by
      by_cases e : s' = (side T o, false)
      · subst e; simp only [update_self, ne_eq, Option.some.injEq]; exact (ab hx hy).1
      · simpa only [update_of_ne e] using (n s').2⟩
  obtain ⟨f₀, f₁⟩ := step (w := ⟨fun _ => none, [], fun _ => none, ∅, ∅⟩) (o := 0) ha hb (fun _ => rfl) (fun _ => ⟨nofun, nofun⟩)
  rw [if_pos f₀, if_pos f₁]
  obtain ⟨f₂, f₃⟩ := step (w := ⟨update (update (fun _ => none) (side T 0, false) (some a)) (side T 0, true) (some b), [], fun _ => none, ∅, ∅⟩) (o := 2) ha' hb'
    (fun _ => by simp [apart]) fun s' => by
      simp only [update_apply]; split_ifs <;> simp [na, nb, (ab ha hb').1, (ab ha' hb).1.symm]
  rw [if_pos f₂, if_pos f₃]
  refine ⟨?_, nofun, nofun, fun _ => le_rfl⟩
  rintro _ (rfl | rfl) (_ | _) <;> simp [apart.symm]
attribute [local irreducible] Played.keygen Played.sign Played.load EngineWire.Played.session opening chance digest in
theorem passes : Passes := fun T num msg K₀ X κ σ _ _ _ party F₀ Ψ a b a' b' c ha hb ha' hb' na nb hf => by
  have ok := Fine.leaves (mild_opening c) (opening_name c)
  refine ⟨fun l nd blk x mem => ?_, screened_pos F₀ Ψ ha hb ha' hb' na nb hf _ _ ok opening_few (fun x _ => bet_fine _ msg)
    fun g fl _ _ h₀ h₂ h₃ => (Played.Again.path c msg g fl h₀ h₂ h₃).2⟩
  have e : ∃ f, relay T num msg l x = (opening T num).run >>= f ∧ ∀ x, (True ∧ ∀ y ∈ x, T.name y.2.1 = (side T 2).1) →
      Fine (moveOk T false) any (fun _ => True) (f x) := by
    refine ⟨_, Prog.bind_assoc .., ?_⟩
    rintro (_ | ⟨key, old, s⟩) h
    · trivial
    exact Fine.bind (Mild.bind (mild_engine (session_fine (b := false) (o := 4) ⟨old, rfl, h.2 _ rfl⟩ nofun _ _ fun _ => nofun)) fun _ => .need fun _ =>
      .need fun _ => (mild_load ..).bind fun _ => (mild_sign ..).bind fun _ => by trivial) fun _ _ => trivial
  obtain ⟨f, e, h⟩ := e
  have p : Reaches taken (relay T num msg l x) := fun g fl _ _ h₀ h₂ h₃ => (Played.Again.path c msg g fl h₀ h₂ h₃).1 l nd blk x mem
  rw [e] at p ⊢
  exact screened_pos F₀ Ψ ha hb ha' hb' na nb hf _ f ok opening_few h p
variable {c : Move (Real (closed caps T limits 4) T.suite) → Bool} {k s h a b : ℕ}
open MoulinUnaided.Requests.Played (Few round vow keygen load sign Small) in
theorem calls_forger (hk : ∀ z, (c (.oracle z)).toNat ≤ k) (hs : ∀ i n x, (c (.step i n x)).toNat ≤ s) (hh : ∀ y, (c (.ideal none (.inr y))).toNat ≤ h)
    (hc : c (.ideal none (.inl .crs)) = false) (ha : ∀ x, (c (.ideal none (.inl (.engine (.inl x))))).toNat ≤ if EngineWire.Played.isG x then b else a)
    (num msg) : (forger T num msg).Calls c (6 * k + 16 * s + 2 * h + 140 * a + 528 * b) ∧
      ∀ l x, (relay T num msg l x).Calls c (2 * k + 34 * s + 3 * h + 192 * a + 720 * b) := by
  have o (z) : (oracle (T := T) z).Calls c k := ⟨hk z, fun _ => trivial⟩
  have o' (z) : Few c (OptionT.lift (oracle (T := T) z)) k := (o z).bind (b := 0) fun _ => trivial
  have g (i n x e) : Few c (go (T := T) i n x e) s := Prog.Calls.map ⟨hs .., fun _ => trivial⟩
  have r (n x e w) : Few c (round (T := T) n x e w) (s + s) := (g ..).bind fun _ => (g ..).bind (b := 0) fun _ => .need fun _ => .need fun _ => trivial
  have e (n x e) : Few c (Played.both (T := T) n x e) (s + s) := (g ..).bind fun _ => (g ..).bind (b := 0) fun _ => trivial
  have v (n x p w) : Few c (vow (T := T) n x p w) (s + (s + (h + (s + s)))) := (g ..).bind fun _ => (g ..).bind fun _ => .need fun _ => .need fun _ =>
    Few.bind (p := .mk (resource _)) ⟨hh _, fun _ => trivial⟩ fun _ => (g ..).bind fun _ => (g ..).bind (b := 0) fun _ =>
      .need fun _ => .need fun _ => trivial
  have kg (sid me) : Few c (keygen (T := T) sid me) (2 * k + 16 * s + 2 * h) := Prog.Calls.mono (Few.bind (r ..) fun _ => (r ..).bind fun _ =>
    (v ..).bind fun _ => (o' _).bind fun _ => (o' _).bind fun _ => (r ..).bind fun _ => (v ..).bind fun _ => .need fun _ => .need fun _ =>
      (e ..).bind (b := 0) fun _ => trivial) (by omega)
  have en (t o u n w) : ((EngineWire.Played.session T.wider t o u (rules 6) n w).via inEngine).Calls c (1 * (7 * a + 12 * b + n * (3 * a + 12 * b))) :=
    Prog.Calls.via (o := fun y => c (.ideal none (.inl (.engine y)))) (fun y => Prog.Calls.bind (p := resource _) (b := 0)
      ⟨(one_mul _).ge, fun _ => trivial⟩ fun r => by cases r.join; exacts [.sample _ _, trivial]) (EngineWire.Played.calls_session le_rfl ha ..)
  have tr (u o) : Few c (attempt T num u o) (70 * a + 264 * b) := Prog.Calls.mono (Few.bind (p := .lift _) ((en ..).bind (b := 0) fun _ => trivial) fun _ =>
    .need (b := 0) fun _ => trivial) (by omega)
  have op : Few c (opening T num) (2 * k + 16 * s + 2 * h + 140 * a + 528 * b) := Prog.Calls.mono (Few.bind (p := .mk (resource _)) (a := 0)
    ⟨by rw [hc]; exact le_rfl, fun _ => trivial⟩ fun _ => (tr ..).bind fun _ => (tr ..).bind fun _ => (kg ..).bind (b := 0) fun _ => trivial) (by omega)
  have ld (key old sid) : Few c (load (T := T) key old sid) (8 * s + h) := Prog.Calls.mono (Few.bind (r ..) fun _ => (v ..).bind fun _ => e ..) (by omega)
  have sg (key sid pub l x) : Few c (sign (T := T) key sid pub msg l x) (10 * s) := Prog.Calls.mono (Few.bind (r ..) fun _ =>
    (r ..).bind fun _ => (r ..).bind fun _ => (r ..).bind fun _ => (g ..).bind fun _ => (g ..).bind (b := 0)
      fun _ => trivial) (by omega)
  refine ⟨Prog.Calls.bind_le op (fun _ => (o _).bind fun _ => (Prog.Calls.via (k := k) (o := fun _ => true) (fun z => (o z).mono (by simp))
      (Prog.Calls.digest (k := 1) (fun _ => Prog.Calls.call_one _) _ _)).bind fun _ => (o _).bind (b := 0) fun _ => trivial) (by omega),
    fun l x => Prog.Calls.map (Prog.Calls.mono (Few.bind op fun _ => Few.bind (p := .lift _) ((en _ _ _ 15 _).bind (b := 0) fun _ => trivial) fun _ =>
      .need fun _ => .need fun _ => (ld ..).bind fun _ => (sg ..).bind (b := 0) fun _ => trivial) (by omega))⟩
set_option exponentiation.threshold 600 in
theorem meets : Meets := by
  obtain ⟨h₁, -, h₃, -, ⟨T₀, -, -, ⟨st⟩⟩, ⟨κ, -, -, -, -, -, -, -, -, hf, hγ⟩, -⟩ := Played.meets
  obtain ⟨name, num, hn, -⟩ := OneKey.Played.numbers G₃ 2
  refine ⟨h₁, h₃, by simp [OneKey.AtCaps, caps, twice], ⟨{ T₀ with name := name }, num, hn, ⟨⟨st.prf, st.agrees⟩⟩⟩,
    ⟨κ, ⟨2, 4, fun s => ⟨s / 2, by omega⟩, Fin.rev, Fin.rev_rev, by decide⟩, Fin.castLE (by decide), (2 : Fin 4), (0 : Fin 4), (3 : Fin 4), (1 : Fin 4),
      Fin.castLE_injective _, rfl, rfl, rfl, rfl, by decide, by decide, by norm_num, hf, hγ⟩, fun T num msg K₀ X κ σ a b a' b' => ?_⟩
  have one (x : Bool) : x.toNat ≤ 1 := Bool.toNat_le x
  have h₁ := calls_forger (T := T) (c := Move.isOracle) (k := 1) (s := 0) (h := 0) (a := 0) (b := 0) (fun _ => one _) (fun _ _ _ => le_rfl) (fun _ => le_rfl) rfl
    (fun _ => Nat.zero_le _) num msg
  have h₂ := calls_forger (T := T) (c := (· matches .step ..)) (k := 0) (s := 1) (h := 0) (a := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ => one _) (fun _ => le_rfl) rfl
    (fun _ => Nat.zero_le _) num msg
  have h₃ := calls_forger (T := T) (c := (· matches .ideal _ (.inr (.G ..)))) (k := 0) (s := 0) (h := 1) (a := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl)
    (fun _ => one _) rfl (fun _ => Nat.zero_le _) num msg
  have h₄ := calls_forger (T := T) (c := realMoves (τ := τ') (fun _ => false) false Want.isMessage) (k := 0) (s := 0) (h := 0) (a := 1) (b := 0) (fun _ => le_rfl)
    (fun _ _ _ => le_rfl) (fun _ => le_rfl) rfl (fun x => by cases x <;> first | exact one _ | exact le_rfl) num msg
  have h₅ := calls_forger (T := T) (c := realMoves (τ := τ') (fun _ => false) false isWhole) (k := 0) (s := 0) (h := 0) (a := 0) (b := 1) (fun _ => le_rfl)
    (fun _ _ _ => le_rfl) (fun _ => le_rfl) rfl (fun x => by cases x <;> first | exact one _ | exact le_rfl) num msg
  have h₆ := calls_forger (T := T) (c := realMoves (τ := τ') (fun _ => false) false isSmall) (k := 0) (s := 0) (h := 0) (a := 0) (b := 1) (fun _ => le_rfl)
    (fun _ _ _ => le_rfl) (fun _ => le_rfl) rfl (fun x => by cases x <;> first | exact one _ | exact le_rfl) num msg
  have all {α : Type} (A : Moves T α) (b₁ : A.Calls Move.isOracle 8) (b₂ : A.Calls (· matches .step ..) 64) (b₃ : A.Calls (· matches .ideal _ (.inr (.G ..))) (2 ^ 190))
      (b₄ : A.Calls (realMoves (τ := τ') (fun _ => false) false Want.isMessage) 256) (b₅ : A.Calls (realMoves (τ := τ') (fun _ => false) false isWhole) 1024)
      (b₆ : A.Calls (realMoves (τ := τ') (fun _ => false) false isSmall) 1024) : Bounded (handing (κ := κ) (X := X) a b a' b' A) 8 64 256 1024 1024 4 := by
    have lift {o : Move (Real (closed caps T limits 4) T.suite) → Bool} {o' : Move (Real (closed caps T twice 6) T.suite) ⊕ Crossed.Asks (plan T) κ σ X → Bool} {m}
        (h : A.Calls o m) (e : ∀ x, (recast x).Calls o' (1 * (o x).toNat)) (e' : ∀ y, o' (.inr y) = false) (x) : (handing (κ := κ) (X := X) a b a' b' A x).Calls o' m := by
      have hd (n a b) : (hand (T := T) (X := X) n a b).Calls o' 0 := by simp [hand, Prog.Calls, e']
      exact (hd ..).bind_le (fun _ => (hd ..).bind fun _ => Prog.Calls.via e h) (by omega)
    have hd (j n) (a b : Fin σ.n) : (hand (T := T) (X := X) (κ := κ) n a b).Calls (Sum.elim (fun _ => false) (Crossed.Asks.opens j)) 2 :=
      ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨(Bool.toNat_le _).trans one_le_two, fun _ =>
        ⟨(Bool.toNat_le _).trans (Nat.le_sub_of_add_le (Nat.add_le_add_left (Bool.toNat_le _) 1)), fun _ => trivial⟩⟩⟩⟩
    refine ⟨lift b₁ ?_ fun _ => rfl, lift b₂ ?_ fun _ => rfl, lift b₃ ?_ fun _ => rfl, lift b₄ ?_ fun _ => rfl, lift b₅ ?_ fun _ => rfl, lift b₆ ?_ fun _ => rfl,
      fun j x => (hd ..).bind fun _ => (hd ..).bind (b := 0) fun _ => Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0)
        (fun x => by cases x <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) (.none A 0), by norm_num, le_rfl⟩
    all_goals rintro (_ | _ | _ | ⟨_, _ | _ | _ | _⟩) <;> first | exact ⟨(one_mul _).ge, fun _ => trivial⟩ | trivial
  exact ⟨all _ (h₁.1.mono (by decide)) (h₂.1.mono (by decide)) (h₃.1.mono (by norm_num)) (h₄.1.mono (by decide)) (h₅.1.mono (by decide)) (h₆.1.mono (by decide)),
    fun l x => all _ ((h₁.2 l x).mono (by decide)) ((h₂.2 l x).mono (by decide)) ((h₃.2 l x).mono (by norm_num)) ((h₄.2 l x).mono (by decide))
      ((h₅.2 l x).mono (by decide)) ((h₆.2 l x).mono (by decide))⟩

end MoulinUnaided.Requests.Tries.Second
