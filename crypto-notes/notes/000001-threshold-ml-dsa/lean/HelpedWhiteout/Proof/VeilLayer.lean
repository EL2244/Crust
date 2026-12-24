import HelpedWhiteout.Proof.VeilTools
import HelpedWhiteout.Proof.PlanSessions
/-! # The sessions as a caller of the box of commitments -/
noncomputable section
namespace HelpedWhiteout.Sessions.Veil
open Common Common.Hop Classical Finset Function
variable {G : Setting} {w : ℕ} {Z τ α : Type} {V : Z → Type}

/-! ## The layer -/
abbrev Box (G : Setting) := Sealed.Call (Label G) Seed Pair (Pad G.b)
abbrev Box.Ans : Box G → Type := Sealed.Call.Reply Dig
abbrev Priv.Ans : Bytes ⊕ Cell G → Type := Two (fun _ => Out) Cell.Ans
/-- Programs on `H` and the tables of honest pairs. -/
abbrev Priv (G : Setting) := Prog (Bytes ⊕ Cell G) Priv.Ans
abbrev Up (G : Setting) := Prog (Box G ⊕ Bytes ⊕ Cell G) (Two Box.Ans Priv.Ans)
def privH (y : Bytes) : Priv G Out := call (Sum.inl y)
def privCell (x : Cell G) : Priv G x.Ans := call (Sum.inr x)
def toBox (x : Box G) : Up G x.Ans := call (Sum.inl x)
/-- The part of an Answer after the test of the openings. -/
def finish (F : Party G → Share G) (y : Share G) (i : Party G) (β : Shape G) (rq : Request G) :
    Option (Bytes × Challenge) → Priv G (Answer G)
  | none => pure none
  | some (ct, c) => if G.Peak c then (fun u => some (ct, c, y + scale c (lagrange β.S i • F i) + u)) <$>
      handsIn privCell ((β.M \ β.S) \ G.C) (β.S \ G.C) i rq ct else pure (some (ct, c, 0))
/-- The parties' code with commitments from the box. It keeps the nonce of each shown token. -/
def boxed (i₀ : Given G) (F : Party G → Share G) : Code G (Label G → Pair) (Two (Box.Ans (G := G)) (Priv.Ans (G := G))) where
  h y _ := second (privH y)
  com x sd _ := toBox (.ask x sd)
  lend j β k Y := (·, Y) <$> second (lent i₀.a.2 privCell (β.rid, k, j) (β.S \ G.C))
  commit x Y := (·.getD 0, Y) <$> toBox (.commit x G.piece fun y => enc G.b (image i₀.a.2 y))
  bind _ i _ rq _ Y := (fun o => ((o.getD 0).1, update Y (rq.rid, rq.k, i) (o.getD 0).2)) <$> toBox (.show (rq.rid, rq.k, i))
  answer i β rq sd Y := (·, Y) <$> (challenged i₀.a.2 (fun y => second (privH y)) (fun x o => toBox (.look x o)) β.S rq sd >>=
    fun o => second (finish F (modp (Y (rq.rid, rq.k, i)).1) i β rq o))
def veil (G : Setting) (w : ℕ) : Layer (Given G) (Call.Reply (G := G)) (Output w) Unit (Box.Ans (G := G)) Bool where
  σ := (Given G × (Party G → Share G)) × Log G × (Label G → Pair)
  Z := Bytes ⊕ Cell G
  V := Priv.Ans
  ν := laws (fun _ => unif Out) Cell.law
  first _ := (fun x => (x.1, x, .empty, 0)) <$> sample dealt
  host x s := (fun r => (r.1, s.1, r.2)) <$> step (boxed s.1.1 s.1.2) x s.2
  last f s := second ((fun r => decide (Wins f r.1 r.2 s.2.1)) <$> verified privH (.of s.1.1.a s.1.1.t) f)

/-! ## Counts -/
theorem calls_second (c : Box G → Bool) (p : Priv G α) (n : ℕ) : Law.Calls (onBelow c) (second p : Up G α) n := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask z k ih => exact ⟨Nat.zero_le _, ih⟩
theorem veil_profile (o : Box G → Bool) (h : ∀ x sd, o (.ask x sd)) : (veil G w).Profile Call.isAsk o (max · 1) := by
  rintro (y | ⟨x, sd⟩ | _ | _ | _ | _) s hx
  · exact ⟨_, rfl (a := (·, s) <$> second (privH y)), fun k => weigh_side _ (le_max_right ..)⟩
  · exact ⟨_, rfl (a := (·, s) <$> toBox (.ask x sd)), fun k => weigh_below (h x sd) (le_max_left ..)⟩
  all_goals cases hx
/-- A message makes at most `k` calls of a class. -/
theorem veil_own (c : Box G → Bool) {j k n : ℕ} (h₁ : ∀ x p f, (c (.commit x p f)).toNat ≤ k) (h₂ : ∀ x, (c (.show x)).toNat ≤ k)
    (h₃ : ∀ x o, (c (.look x o)).toNat ≤ j) (h₄ : G.N * j ≤ k) {B : Caller G w} (hB : Sends Call.isAsk B n) :
    (veil G w).Own Call.isAsk (onBelow c) B (k * n) := by
  have host (x : Call G) (s : (veil G w).σ) (hx : ¬ x.isAsk) : Law.Calls (onBelow c) ((veil G w).host x s) k := by
    obtain ⟨a, L, Y⟩ := s
    refine Law.calls_map.2 ?_
    rcases x with y | ⟨x, sd⟩ | ⟨i, β, m⟩ | ⟨i, β, m⟩ | ⟨i, β, rq⟩ | ⟨i, β, m, sd⟩
    · exact absurd rfl hx
    · exact absurd rfl hx
    · exact calls_ite (Law.calls_map.2 (Law.calls_map.2 (calls_second ..))) trivial
    · exact calls_ite (Law.calls_map.2 (Law.calls_map.2 (calls_call _ (h₁ ..)))) trivial
    · simp only [step]; rcases L.token (rq.rid, rq.k, i) with _ | u
      · trivial
      · exact calls_ite (Law.calls_map.2 (Law.calls_map.2 (calls_call _ (h₂ ..)))) trivial
    · simp only [step]; rcases L.token (β.rid, m, i) with _ | u
      · trivial
      simp only [Option.elim]; rcases u.bound with _ | rq
      · trivial
      refine calls_ite (Law.calls_map.2 (Law.calls_map.2 (calls_le (n := G.N * j + 0) (m := 0) ?_ (fun _ => calls_second ..) h₄))) trivial
      refine calls_add (calls_row _ fun _ => calls_call _ (h₃ ..)) fun _ => calls_ite (Law.calls_map.2 ?_) trivial
      exact calls_add (n := 0) (m := 0) (calls_second ..) fun _ => calls_add (n := 0) (m := 0) (calls_second ..) fun _ => trivial
  exact (owns _ _ _ _ _ _ _ _ (veil G w) _ _ B n hB).2.1 (fun _ m => k * m) _ ⟨fun _ _ _ => le_rfl,
    fun x s m e => Law.spends_of_calls (host x s e) (Nat.le_mul_of_pos_right _ m.succ_pos) fun _ r l => by
      rw [Nat.mul_succ] at l; omega, fun _ _ _ => calls_second ..⟩
theorem veil_calls (c : Box G → Bool) {j k n : ℕ} (h₀ : ∀ x sd, c (.ask x sd) = false) (h₁ : ∀ x p f, (c (.commit x p f)).toNat ≤ k)
    (h₂ : ∀ x, (c (.show x)).toNat ≤ k) (h₃ : ∀ x o, (c (.look x o)).toNat ≤ j) (h₄ : G.N * j ≤ k) {B : Caller G w}
    (hB : Sends Call.isAsk B n) : Law.Calls c ((veil G w).run B ()) (k * n) := by
  have := (passes _ _ _ _ _ _ _ _ (veil G w) _ (!c ·) _ (veil_profile _ fun x sd => by simp [h₀])).2.1 B (k * n)
    (by simpa using veil_own c h₁ h₂ h₃ h₄ hB) ()
  simpa using this
theorem veil_gains {n : ℕ} {B : Caller G w} (hB : Sends Call.isAsk B n) {v : Gains} (hv : v.Bounds Call.isAsk B) :
    (v.under (max · 1) 0).Bounds Sealed.Call.isAsk ((veil G w).run B) :=
  (passes _ _ _ _ _ _ _ _ (veil G w) _ _ _ (veil_profile _ fun _ _ => rfl)).1 ⟨(dealt.support_nonempty.some, .empty, 0)⟩ B v 0
    (by simpa using veil_own (j := 0) (k := 0) Sealed.Call.isAsk (fun _ _ _ => le_rfl) (fun _ => le_rfl) (fun _ _ => le_rfl) le_rfl hB) hv

/-! ## The layer over a box, as one game -/
/-- The first family of oracles. -/
def down (p : Priv G α) : Prog ((Bytes ⊕ Cell G) ⊕ Z) (Two Priv.Ans V) α := p.via fun z => call (Sum.inl z)
variable (E : (x : Box G) → τ → Prog Z V (x.Ans × τ))
theorem serve_second (p : Priv G α) (t : τ) : (second p).serve (under Priv.Ans E) t = (·, t) <$> down p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask (Sum.inl z)) (funext ih)
theorem serve_toBox (x : Box G) (t : τ) : (toBox x).serve (under Priv.Ans E) t = second (E x t) := serve_call ..
theorem noDraw_down {p : Priv G α} (h : NoDraw p) : NoDraw (down (V := V) p) := noDraw_via h fun _ => noDraw_call _
theorem noDraw_privH (y : Bytes) : NoDraw (privH (G := G) y) := noDraw_call _
theorem noDraw_privCell (x : Cell G) : NoDraw (privCell x) := noDraw_call _
theorem eval_down (g : (z : (Bytes ⊕ Cell G) ⊕ Z) → Two Priv.Ans V z) (p : Priv G α) :
    eval g (down p) = eval (fun z => g (.inl z)) p := eval_via ..
theorem box_veil (ν : (z : Z) → PMF (V z)) (s₀ : τ) (ok : τ → Prop) (ask : ∀ x sd t, ∃ p, E (.ask x sd) t = (·, t) <$> p)
    (B : Caller G w) : (Hop.box ν s₀ E ok).chance ((veil G w).run B) =
      (Game.on (σ := (veil G w).σ × τ) (laws (veil G w).ν ν) ((fun x => (x.1, (x, .empty, 0), s₀)) <$> sample dealt)
        (fun x s => (fun r => (r.1, (s.1.1, r.2.1, r.2.2.1), r.2.2.2)) <$>
          step (atop (boxed s.1.1.1 s.1.1.2) (under Priv.Ans E)) x (s.1.2.1, s.1.2.2, s.2))
        fun f s => (fun r => decide (Wins f r.1 r.2 s.1.2.1 ∧ ok s.2)) <$> down (verified privH (.of s.1.1.1.a s.1.1.1.t) f)).chance B := by
  rw [Hop.box, comp_on]
  congr 2
  · funext x ⟨⟨a, L, Y⟩, t⟩
    have := serve_step (boxed a.1 a.2) (under Priv.Ans E) L Y t (fun y => ⟨_, serve_second ..⟩) (fun x sd => by
      obtain ⟨p, e⟩ := ask x sd t
      exact ⟨second p, (serve_toBox ..).trans (e ▸ Hop.via_map ..)⟩) x
    simp only [Law.nest, veil, serve_map, this, Functor.map_map]
    exact Law.map_bind ..
  · funext f s
    refine (congrArg (· >>= _) (serve_second ..)).trans ?_
    simp only [down, second, Hop.via_map, Hop.via_pure, Functor.map_map, Bool.decide_and]
    exact Law.map_bind ..

/-! ## The parts over a box -/
section Parts
variable (i₀ : Given G) (F : Party G → Share G) (Y : Label G → Pair) (t : τ)
theorem over_com (x sd) : (atop (boxed i₀ F) (under Priv.Ans E)).com x sd (Y, t) = Prod.fst <$> second (E (.ask x sd) t) :=
  congrArg (Prod.fst <$> ·) (serve_toBox ..)
theorem over_lend (j β k) : (atop (boxed i₀ F) (under Priv.Ans E)).lend j β k (Y, t) =
    (·, Y, t) <$> down (lent i₀.a.2 privCell (β.rid, k, j) (β.S \ G.C)) := by
  simp only [atop, boxed, serve_map, serve_second, Functor.map_map, turn]
theorem over_commit (x) : (atop (boxed i₀ F) (under Priv.Ans E)).commit x (Y, t) =
    (fun r => (r.1.getD 0, Y, r.2)) <$> second (E (.commit x G.piece fun y => enc G.b (image i₀.a.2 y)) t) := by
  simp only [atop, boxed, serve_map, Functor.map_map, turn]
  exact congrArg _ (serve_toBox ..)
theorem over_bind (L i β rq sent) : (atop (boxed i₀ F) (under Priv.Ans E)).bind L i β rq sent (Y, t) =
    (fun r => ((r.1.getD 0).1, update Y (rq.rid, rq.k, i) (r.1.getD 0).2, r.2)) <$> second (E (.show (rq.rid, rq.k, i)) t) := by
  simp only [atop, boxed, serve_map, Functor.map_map, turn]
  exact congrArg _ (serve_toBox ..)
theorem over_answer (i β rq sd) : (atop (boxed i₀ F) (under Priv.Ans E)).answer i β rq sd (Y, t) =
    (challenged i₀.a.2 (fun y => second (privH y)) (fun x o => toBox (.look x o)) β.S rq sd).serve (under Priv.Ans E) t >>= fun r =>
      (·, Y, r.2) <$> down (finish F (modp (Y (rq.rid, rq.k, i)).1) i β rq r.1) := by
  simp only [atop, boxed, serve_map, serve_seq, serve_second, Functor.map_map, turn, _root_.map_bind]
end Parts
theorem noDraw_finish (F y i β rq) (o) : NoDraw (finish (G := G) F y i β rq o) := by
  rcases o with _ | ⟨ct, c⟩
  · trivial
  · simp only [finish]; split_ifs
    exacts [noDraw_map _ (noDraw_handsIn (cell := privCell) (fun _ _ => trivial) ..), trivial]
end HelpedWhiteout.Sessions.Veil
