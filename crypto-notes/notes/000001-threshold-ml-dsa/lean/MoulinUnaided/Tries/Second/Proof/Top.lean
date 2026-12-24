import MoulinUnaided.Tries.Second.Proof.Screen
import MoulinUnaided.Tries.Second.Proof.Whole
import MoulinUnaided.Proof.Played.ValuesCounts
/-! # The forger wins with two tries -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active.Tries.Second
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined MoulinUnaided.Played
open OneKey (Tools closed keyFor seat)
open OneKey.Played (G₃ trio caps limits made Moves Net inEngine resource oracle go need)
open EngineWire.Played (nonces crowd turn)
open EngineWire.Apart (leaves_state leaves_map leaves_mono)
open EngineWire.Apart.Witness (walk_leaves walk_unvia)
open IdealSigner (Oracle)
open Keyed (Known any Table sided Heard screen screened members lost_stays gate_keeps gate_fine sided_fine calm seated session_tail turn_fine)
open Screen
open OneKey.Played (Streams)
open OneKey.Played.Again (host rel tried P₃ M₃ Can)
open MoulinUnaided.Witness (table mem_unif)
variable {α β K₀ X : Type} {κ : Capsule K₀} {σ : Slots} {T : Tools G₃} {party : Fin σ.U → Fin 3} [AddCommGroup (Octets 32)]
  (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : MadeKeys.Storing T) (u : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀))

omit [AddCommGroup (Octets 32)] in
theorem right_four [Fintype K₀] [Inhabited K₀] (a b a' b' : Fin σ.n) (h : κ.failure < 1 / 4) : ∃ w ∈ (drawAll (κ := κ) (σ := σ)).support,
    ∀ s ∈ [a, b, a', b'], κ.decaps (w.1 (σ.host s)).2 (w.2 s).1 = (w.2 s).2 := by_contra fun n => by
  have f0 : 0 ≤ κ.failure := ENNReal.toReal_nonneg
  have := ((mean_ind_mono (drawAll (κ := κ) (σ := σ)) (E := fun _ => True) fun w m _ => by
    by_contra c; push Not at c; exact n ⟨w, m, by simpa using ⟨c.1.1, c.1.2, c.2.1, c.2.2⟩⟩).trans (mean_ind_or_le ..)).trans
      (add_le_add (Crossed.fails_two a b) (Crossed.fails_two a' b'))
  rw [mean_const, show ind True = 1 by simp [ind], ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.one_le_ofReal] at this
  linarith
/-- The keys are those of the draw `u`. -/
def below : Host (KeyChain.InnerAns κ σ Oracle.Answer X (Octets 32) (Crossed.Use (plan T) κ σ) OneKey.Stream) Unit := fun x s y s' =>
  Walk (still table) (Crossed.keyed (π := plan T) Ψ.prf (flat T) F₀ u (fun _ p => (u.2 p.slot).2) x) s y s'
omit [AddCommGroup (Octets 32)] in
def put {π : KeyChain.Plan} (t : Crossed.Side π → Option (Crossed.Held κ σ)) (s : Crossed.Side π) (p : Crossed.Held κ σ) := update t s (some p)
omit [AddCommGroup (Octets 32)] in
theorem put_apply {π : KeyChain.Plan} (t : Crossed.Side π → Option (Crossed.Held κ σ)) (s p s') : put t s p s' = if s' = s then some p else t s' := by
  unfold put; split_ifs with h; exacts [h ▸ update_self .., update_of_ne h ..]
def both (t : Table T κ σ) (o : ℕ) (a b : Fin σ.n) : Table T κ σ :=
  put (put t (side T o, false) ⟨a, σ.host b, (u.2 a).1, (u.2 b).1⟩) (side T o, true) ⟨b, σ.host a, (u.2 a).1, (u.2 b).1⟩
omit [AddCommGroup (Octets 32)] in
def plus {K : Type} [AddCommGroup K] (x y : K) : K := x + y
omit [AddCommGroup (Octets 32)] in
theorem plus_comm {K : Type} [AddCommGroup K] (x y : K) : plus x y = plus y x := add_comm x y
def key (a b : Fin σ.n) : Octets 32 := plus (F₀ (u.2 a).2 (.inr (.inr ((made, 0, 1), false, (u.2 a).1, (u.2 b).1))))
  (F₀ (u.2 b).2 (.inr (.inr ((made, 0, 1), true, (u.2 a).1, (u.2 b).1))))
theorem read_side {t : Table T κ σ} {o a b} (h₀ : t (side T o, false) = some ⟨a, σ.host b, (u.2 a).1, (u.2 b).1⟩)
    (h₁ : t (side T o, true) = some ⟨b, σ.host a, (u.2 a).1, (u.2 b).1⟩) (da : κ.decaps (u.1 (σ.host a)).2 (u.2 a).1 = (u.2 a).2)
    (db : κ.decaps (u.1 (σ.host b)).2 (u.2 b).1 = (u.2 b).2) {x} (root : (plan T).root x = some (side T o, false)) (c) :
    Walk (below F₀ Ψ u) (Crossed.gate (O := Oracle) (RO := Oracle.Answer) party (.inr (c, x)) (t, False)) () ((Ψ.prf (key F₀ u a b) (.inl (flat T x))).1, t, False) () := by
  cases c <;> rw [Crossed.gate, root] <;> simp only [h₀, h₁, Option.bind_some, Option.map_some] <;> refine Walk.ask (h := below F₀ Ψ u) _ () ?_ (.ret _ _)
  · simp only [below, Crossed.keyed, Crossed.Held.from, Bool.not_false, if_true, db]; exact .ret _ _
  · simp only [below, Crossed.keyed, Crossed.Held.from, Bool.not_true, Bool.false_eq_true, if_false, da]; rw [key, plus_comm]; exact .ret _ _
variable (party) in
/-- The oracles, the exchange, and the streams of `s` once the sides hold `t₀`. -/
def named' (s : Streams T) (t₀ : Table T κ σ) : Host (Two (Two (Ora.Ans G₃) (Crossed.Asks.Ans (plan T) κ σ X (Octets 32))) fun _ : Point (τ := τ) T.suite => T.suite.Stream)
    (Table T κ σ)
  | .inl (.inl y), t, r, t' => (y.isRight → t = t₀) ∧ t' = t ∧ rel s (.inl y) () r ()
  | .inl (.inr y), t, r, t' => Walk (below F₀ Ψ u) (Crossed.gate party (.inl (.inr y)) (t, False)) () (r, t', False) ()
  | .inr y, t, r, t' => t = t₀ ∧ t' = t ∧ rel s (.inr y.2) () r ()
variable {F₀ Ψ u} {s : Streams T} {t₀ : Table T κ σ}
theorem lift_open {D : Prog (OneKey.Played.Again.Opened T) (OneKey.Played.Again.Opened.Ans T) β} {r} (h : Walk (rel s) D () r ()) {nm i}
    (e₁ : ∀ y, nm (.inl y) = .ask (.inl (.inl y)) .ret) (e₂ : ∀ y, nm (.inr y) = .ask (.inr (i, y)) .ret) :
    Walk (named' party F₀ Ψ u s t₀) (D.via nm) t₀ r t₀ := by
  obtain ⟨_, m, rfl⟩ := h.sim (h' := fun x t r t' => Walk (named' party F₀ Ψ u s t₀) (nm x) t r t') (I := fun _ t => t = t₀) (fun x _ r _ _ e m => ⟨t₀, by
    subst e; cases x
    exacts [e₁ _ ▸ .call ⟨fun _ => rfl, rfl, m⟩, e₂ _ ▸ .call ⟨rfl, rfl, m⟩], rfl⟩) t₀ rfl
  exact m.via
theorem lift_moves {p : Moves T β} {c a c'} (h : Walk (rel s) (p.serve host c) () (a, c') ()) :
    Walk (named' party F₀ Ψ u s t₀) ((Screen.raised 2 (p.via (recast (X := X)))).serve (reading (board 2 caps T twice 4)) c) t₀ (a, c') t₀ := by
  obtain ⟨_, m, e, rfl⟩ := h.unserve.sim (h' := atop (named' party F₀ Ψ u s t₀) fun x c => (Screen.raised 2 (recast (X := X) x)).serve (reading (board 2 caps T twice 4)) c)
    (I := fun v w => w.1 = v.1 ∧ t₀ = w.2) (fun x v r v₁ ⟨_, _⟩ ⟨e, e'⟩ m => ⟨(v₁.1, t₀), by
      dsimp only at e e'; subst e e'
      have go (y : Move (Real (P₃ T) T.suite)) {r} (m : Walk (rel s) (((call y).via (carry (τ := τ))).serve (OneKey.Played.Again.model T).answer v.1) () r ()) :
          Walk (named' party F₀ Ψ u s t₀) (reading (RX := Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) (board 2 caps T twice 4) (.inl y) v.1 >>= pure) t₀ r t₀ := by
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
    Walk (named' party F₀ Ψ u s t₀) ((Screen.raised 2 (hand (X := X) o a b)).serve (reading (board 2 caps T twice 4)) c) t ((), c) (both u t o a b) := by
  have ne : σ.host a ≠ σ.host b := fun q => by rw [q, hb] at ha; cases ha
  have g₀ : Crossed.Free party t (side T o, false) a (σ.host b) := ⟨f₀, hb, ha, ne, fun s' p e => (na s' p e).1⟩
  have g₁ : Crossed.Free party (put t (side T o, false) ⟨a, σ.host b, (u.2 a).1, (u.2 b).1⟩) (side T o, true) b (σ.host a) :=
    ⟨by simp [put_apply, f₁], ha, hb, ne.symm, fun s' p e => by
      rcases Crossed.held_get e with ⟨-, rfl⟩ | ⟨-, e⟩; exacts [fun c => ne (congrArg σ.host c), (na s' p e).2]⟩
  refine .ask (u.2 a).1 t (.ask _ () (.ret _ _) (.ret _ _)) (.ask (u.2 b).1 t (.ask _ () (.ret _ _) (.ret _ _)) 
    (.ask () (put t (side T o, false) ⟨a, σ.host b, (u.2 a).1, (u.2 b).1⟩) ?_ (.ask () _ ?_ (.ret _ _))))
  · simp only [named', Crossed.gate, if_pos g₀]; exact .ask _ () (.ret _ _) (.ret _ _)
  · simp only [named', Crossed.gate]; erw [if_pos g₁]; exact .ask _ () (.ret _ _) (.ret _ _)
omit [AddCommGroup (Octets 32)] in
theorem apart : nonces made 2 ≠ nonces made 0 := fun q => by
  have := congrFun q 0
  have m : (0 : Fin 3) ∈ (made.old ∪ made.new) \ G₃.C := by rw [show made.old ∪ made.new = Finset.univ from (Finset.union_self _).trans OneKey.Played.on_eq, OneKey.Played.bad_eq]; decide
  rw [nonces, nonces, if_pos m, if_pos m] at this
  have := Sum.inl.inj this; omega
attribute [local irreducible] Engine.crs EngineWire.matrix Common.each forger in
theorem game_walk {num} (c : Codes T num) (msg) {a b a' b'} (ha : party (σ.host a) = 1) (hb : party (σ.host b) = 0) (ha' : party (σ.host a') = 1)
    (hb' : party (σ.host b') = 0) (na : a ≠ a') (nb : b ≠ b') (d : ∀ s ∈ [a, b, a', b'], κ.decaps (u.1 (σ.host s)).2 (u.2 s).1 = (u.2 s).2) :
    Walk (below F₀ Ψ u) ((game ((board 2 caps T twice 4).bearing.unanswered 4) (handing (X := X) a b a' b' (forger T num msg))).serve (Crossed.gate party)
      (fun _ => none, False)) () (True, both u (both u (fun _ => none) 0 a b) 2 a' b', False) () := by
  let t₀ : Table T κ σ := both u (both u (fun _ => none) 0 a b) 2 a' b'
  let K (h : EngineWire.Handle G₃) := if h = tried 0 then key (T := T) F₀ u a b else key (T := T) F₀ u a' b'
  let s : Streams T := ⟨table, fun y => (Ψ.prf (K y.1) (.inl (.inl y.2))).1.1, fun h => h = tried 0 ∨ h = tried 2,
    fun y => (Ψ.prf (key (T := T) F₀ u a' b') (.inl (.inr (T.suite.hashed y.2)))).1.2, fun k => keyFor T k = .inl (tried 2)⟩
  obtain ⟨x, g', m, last⟩ := OneKey.Played.Again.path c msg s.g s.fl (ok := s.ok) (ok' := s.ok') (.inl rfl) (.inr rfl) fun _ => id
  have ab {x y : Fin σ.n} (hx : party (σ.host x) = 1) (hy : party (σ.host y) = 0) : x ≠ y := fun q => by rw [q, hy] at hx; cases hx
  have w : Walk (named' party F₀ Ψ u s t₀) (named ((board 2 caps T twice 4).bearing.unanswered 4) (handing (X := X) a b a' b' (forger T num msg)))
      (fun _ => none) True t₀ := by
    let str := Moulin.Proof.Wit.pathString (box trio {2} 256)
    refine Walk.bind (s' := fun _ => none) (a := ((), fun _ => (Machine.init, ∅), (OneKey.Played.Again.start T str).shared.1)) ?_ (Walk.bind (s' := t₀) (a := (x, g')) ?_ ?_)
    · refine Walk.via (Walk.bind (a := str) (Walk.bind (a := str) (OneKey.Played.walk_draws _ _ OneKey.Played.origin0.1)
        (Walk.bind (a := 0) (.draw 0 EngineWire.Witness.matrices_zero (.ret _ _)) ?_)) (.ret _ _))
      have key {h : Host (Ora.Ans G₃) (Table T κ σ)} (s : Engine.Crs G₃) (e : s.W = 0) :
          Walk h (pure { s with W := fun j => Engine.nth (0 : EngineWire.Matrices) (G₃.point j - 1) }) (fun _ => none) s (fun _ => none) := by
        rw [(OneKey.Played.nth_zero _).trans e.symm]; exact .ret _ _
      exact key _ rfl
    · rw [show ∀ x, upward 2 (handing (X := X) a b a' b' (forger T num msg)) x = Screen.raised 2 (handing (X := X) a b a' b' (forger T num msg) x) from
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
  replace w := Played.only w ((named_readers τ _ _ _ _ _ rounds _ T.suite (board 2 caps T twice 4) {2} _).2 _)
  have h₀ : t₀ (side T 0, false) = some ⟨a, σ.host b, (u.2 a).1, (u.2 b).1⟩ ∧ t₀ (side T 0, true) = some ⟨b, σ.host a, (u.2 a).1, (u.2 b).1⟩ := by
    constructor <;> simp [t₀, both, put_apply, apart.symm]
  have h₂ : t₀ (side T 2, false) = some ⟨a', σ.host b', (u.2 a').1, (u.2 b').1⟩ ∧ t₀ (side T 2, true) = some ⟨b', σ.host a', (u.2 a').1, (u.2 b').1⟩ := by
    constructor <;> simp [t₀, both, put_apply]
  have r₀ {x} := read_side (party := party) F₀ Ψ u h₀.1 h₀.2 (d a (by simp)) (d b (by simp)) (x := x)
  have r₂ {x} := read_side (party := party) F₀ Ψ u h₂.1 h₂.2 (d a' (by simp)) (d b' (by simp)) (x := x)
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
        · have := r₀ (x := .inl x) (by show (MadeKeys.plan T).root (.inl x.handle) = _; rw [q]; rfl) (i = some x.handle.2.2)
          refine this.bind ?_
          simp only [s, K, if_pos q]; exact .ret _ _
        · have := r₂ (x := .inl x) (by show (MadeKeys.plan T).root (.inl x.handle) = _; rw [q]; rfl) (i = some x.handle.2.2)
          refine this.bind ?_
          simp only [s, K, if_neg (show x.handle ≠ tried 0 from fun e => apart (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj (q.symm.trans e)).1)).2)]; exact .ret _ _
      · exact Walk.bind (h := below F₀ Ψ u) m (.ret _ _)
      · obtain rfl : k = T.suite.handle x.2.1 x.2.2.1 x := (not_not.1 (of_decide_eq_false fits)).1
        obtain ⟨rfl, rfl, ok, rfl⟩ := m
        exact (r₂ (x := .inr x) (by show (MadeKeys.plan T).root (keyFor T _) = _; rw [ok]; rfl) _).bind (.ret _ _), rfl⟩)
    ((fun _ => none, False), ()) rfl
  have := m.serve
  rw [game, serve_via]
  convert this using 2
  funext y t
  rw [sided, via_call]
  rcases y with ((z | (_ | _) | ⟨i, x⟩) | y) | ⟨i, k, x⟩ <;> rfl
omit [AddCommGroup (Octets 32)]
attribute [local irreducible] played game Keyed.beside forger in
theorem wins : Wins := fun T num msg K₀ X κ σ _ _ _ party F₀ Ψ a b a' b' co ha hb ha' hb' na nb hf => by
  obtain ⟨u, hu, d⟩ := right_four a b a' b' hf
  have r := game_walk (F₀ := F₀) (Ψ := Ψ) (X := X) co msg ha hb ha' hb' na nb d
  refine Keyed.unvoided_pos (o := table) (fun z => by cases z <;> exact mem_unif _) hu (t := (both u (both u (fun _ => none) 0 a b) 2 a' b', False)) ?_
  replace r := Eq.mp (congrArg (Walk _ · _ _ _) (game_split (Z := trio) party _ _ _)) r
  refine Eq.mpr (congrArg (Walk _ · _ _ _) (game_split (Z := trio) party _ _ _)) ?_
  obtain ⟨⟨s, _⟩, _, r₀, r⟩ := r.split
  obtain ⟨I, rfl⟩ := walk_leaves r₀ (start_inv (G := 2) (Q := caps) (Z := trio) (T := T) (L := twice) (n := 4) (X := X) (κ := κ) party)
  obtain ⟨⟨⟨x, g'⟩, t₁⟩, _, r₁, r₂⟩ := r.split
  have nl : ¬ t₁.2 := fun l => by unfold Keyed.beside at r₂; exact walk_leaves r₂ (lost_stays _ _ l)
  refine r₀.bind (Walk.bind (a := ((x, g'), t₁)) ?_ r₂)
  dsimp only [screened]
  rw [played_fst]
  refine (?_ : ∃ w', Walk _ _ () (((x, w'), g'), t₁) ()).elim fun _ m => m.map _
  refine ask_lift rfl I (fun _ => rfl) r₁ fun c g₁ t₁ I A r => ask_lift rfl I A r fun c' g₁ t₁ I A r => ask_lift rfl I A r fun _ g₁ t₁ I A r =>
    ask_lift rfl I A r fun _ g₁ t₁ I A r => ask_lift rfl I A r fun c g₁ t₁ I A r => ask_lift rfl I A r fun c' g₁ t₁ I A r => ask_lift rfl I A r fun _ g₁ t₁ I A r =>
    ask_lift rfl I A r fun _ g₁ t₁ I A r => lift _ (forger_fine co msg) I A ?_ nl r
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
  refine ⟨?_, nofun, nofun⟩
  rintro _ (rfl | rfl) (_ | _) <;> simp [apart.symm]
variable {c : Move (Real (closed caps T limits 4) T.suite) → Bool} {k e h a b : ℕ}
open OneKey.Played (Few round both vow keygen) in
/-- The calls of the forger, by the weight of an oracle call, a step, a call of the hash of commitments, a call of the engine's hash and another move in the engine. -/
theorem calls_forger (hk : ∀ z, (c (.oracle z)).toNat ≤ k) (hs : ∀ i n x, (c (.step i n x)).toNat ≤ e) (hh : ∀ y, (c (.ideal none (.inr y))).toNat ≤ h)
    (hc : c (.ideal none (.inl .crs)) = false) (ha : ∀ x, (c (.ideal none (.inl (.engine (.inl x))))).toNat ≤ if EngineWire.Played.isG x then b else a)
    (num msg) : (forger T num msg).Calls c (6 * k + 16 * e + 2 * h + 140 * a + 528 * b) := by
  have o (z) : (oracle (T := T) z).Calls c k := ⟨hk z, fun _ => trivial⟩
  have o' (z) : Few c (OptionT.lift (oracle (T := T) z)) k := (o z).bind (b := 0) fun _ => trivial
  have g (i n x p) : Few c (go (T := T) i n x p) e := Prog.Calls.map ⟨hs .., fun _ => trivial⟩
  have r (n x p w) : Few c (round (T := T) n x p w) (e + e) := (g ..).bind fun _ => (g ..).bind (b := 0) fun _ => .need fun _ => .need fun _ => trivial
  have f (n x p) : Few c (OneKey.Played.both (T := T) n x p) (e + e) := (g ..).bind fun _ => (g ..).bind (b := 0) fun _ => trivial
  have v (n x p w) : Few c (vow (T := T) n x p w) (e + (e + (h + (e + e)))) := (g ..).bind fun _ => (g ..).bind fun _ => .need fun _ => .need fun _ =>
    Few.bind (p := .mk (resource _)) ⟨hh _, fun _ => trivial⟩ fun _ => (g ..).bind fun _ => (g ..).bind (b := 0) fun _ =>
      .need fun _ => .need fun _ => trivial
  have kg (sid me) : Few c (keygen (T := T) sid me) (2 * k + 16 * e + 2 * h) := Prog.Calls.mono (Few.bind (r ..) fun _ => (r ..).bind fun _ =>
    (v ..).bind fun _ => (o' _).bind fun _ => (o' _).bind fun _ => (r ..).bind fun _ => (v ..).bind fun _ => .need fun _ => .need fun _ =>
      (f ..).bind (b := 0) fun _ => trivial) (by omega)
  have en (u o) : Few c (attempt T num u o) (1 * (7 * a + 12 * b + 21 * (3 * a + 12 * b)) + 0 + 0) :=
    Few.bind (p := .lift _) ((Prog.Calls.via (o := fun y => c (.ideal none (.inl (.engine y)))) (fun y => Prog.Calls.bind (p := resource _) (b := 0)
      ⟨(one_mul _).ge, fun _ => trivial⟩ fun r => by cases r.join; exacts [.sample _ _, trivial]) (EngineWire.Played.calls_session le_rfl ha ..)).bind (b := 0)
        fun _ => trivial) fun _ => .need fun _ => trivial
  refine Prog.Calls.bind_le (Few.bind (p := .mk (resource _)) (a := 0) ⟨by rw [hc]; exact le_rfl, fun _ => trivial⟩ fun _ =>
    (en ..).bind fun _ => (en ..).bind fun _ => kg ..) (fun _ => (o _).bind fun _ => (Prog.Calls.via (k := k) (o := fun _ => true) (fun z => (o z).mono (by simp))
      (Prog.Calls.digest (k := 1) (fun _ => Prog.Calls.call_one _) _ _)).bind fun _ => (o _).bind (b := 0) fun _ => trivial) (by omega)
set_option exponentiation.threshold 600 in
theorem meets : Meets := by
  obtain ⟨h₁, -, h₃, -, ⟨T, num, hn, st⟩, ⟨κ, -, -, -, -, -, -, -, -, hf, hγ⟩, -⟩ := Played.meets
  refine ⟨h₁, h₃, by simp [OneKey.AtCaps, caps, twice], ⟨T, fun s d => num s 0 d, fun _ _ => (hn ..).1, st⟩,
    ⟨κ, ⟨2, 4, fun s => ⟨s / 2, by omega⟩, Fin.rev, Fin.rev_rev, by decide⟩, Fin.castLE (by decide), (2 : Fin 4), (0 : Fin 4), (3 : Fin 4), (1 : Fin 4),
      Fin.castLE_injective _, rfl, rfl, rfl, rfl, by decide, by decide, by norm_num, hf, hγ⟩, fun T num msg K₀ X κ σ a b a' b' => ?_⟩
  have lift {o : Move (Real (closed caps T limits 4) T.suite) → Bool} {o' : Move (Real (closed caps T twice 4) T.suite) ⊕ Crossed.Asks (plan T) κ σ X → Bool} {m}
      (h : (forger T num msg).Calls o m) (e : ∀ x, (recast x).Calls o' (1 * (o x).toNat)) (e' : ∀ y, o' (.inr y) = false) (x) :
      (handing (κ := κ) (X := X) a b a' b' (forger T num msg) x).Calls o' m := by
    have hd (n a b) : (hand (T := T) (X := X) n a b).Calls o' 0 := by simp [hand, Prog.Calls, e']
    exact (hd ..).bind_le (fun _ => (hd ..).bind fun _ => Prog.Calls.via e h) (by omega)
  have one (x : Bool) : x.toNat ≤ 1 := Bool.toNat_le x
  refine ⟨lift (o := Move.isOracle) ((calls_forger (k := 1) (e := 0) (h := 0) (a := 0) (b := 0) (fun _ => one _) (fun _ _ _ => le_rfl) (fun _ => le_rfl) rfl
      (fun _ => Nat.zero_le _) num msg).mono (by decide)) ?_ fun _ => rfl,
    lift (o := (· matches .step ..)) ((calls_forger (k := 0) (e := 1) (h := 0) (a := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ => one _) (fun _ => le_rfl) rfl
      (fun _ => Nat.zero_le _) num msg).mono (by decide)) ?_ fun _ => rfl,
    lift (o := (· matches .ideal _ (.inr (.G ..)))) ((calls_forger (k := 0) (e := 0) (h := 1) (a := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => one _) rfl
      (fun _ => Nat.zero_le _) num msg).mono (by norm_num)) ?_ fun _ => rfl,
    lift (o := realMoves (τ := τ) (fun _ => false) false JoinedWhole.Want.isMessage) ((calls_forger (k := 0) (e := 0) (h := 0) (a := 1) (b := 0) (fun _ => le_rfl)
      (fun _ _ _ => le_rfl) (fun _ => le_rfl) rfl (fun x => by cases x <;> first | exact one _ | exact le_rfl) num msg).mono (by decide)) ?_ fun _ => rfl,
    lift (o := realMoves (τ := τ) (fun _ => false) false OneKey.isWhole) ((calls_forger (k := 0) (e := 0) (h := 0) (a := 0) (b := 1) (fun _ => le_rfl)
      (fun _ _ _ => le_rfl) (fun _ => le_rfl) rfl (fun x => by cases x <;> first | exact one _ | exact le_rfl) num msg).mono (by decide)) ?_ fun _ => rfl,
    lift (o := realMoves (τ := τ) (fun _ => false) false OneKey.isSmall) ((calls_forger (k := 0) (e := 0) (h := 0) (a := 0) (b := 1) (fun _ => le_rfl)
      (fun _ _ _ => le_rfl) (fun _ => le_rfl) rfl (fun x => by cases x <;> first | exact one _ | exact le_rfl) num msg).mono (by decide)) ?_ fun _ => rfl,
    by norm_num, le_rfl⟩
  all_goals rintro (_ | _ | _ | ⟨_, _ | _ | _ | _⟩) <;> first | exact ⟨(one_mul _).ge, fun _ => trivial⟩ | trivial
end MoulinUnaided.Active.Tries.Second
