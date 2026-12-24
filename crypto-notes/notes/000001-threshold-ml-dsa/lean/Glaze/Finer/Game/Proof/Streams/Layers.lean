import Glaze.Finer.Game.Proof.Streams.Defs
import Glaze.Finer.Game.Proof.Streams.FeedArgue
-- A copy of `Glaze.Game.Proof.Streams.Layers` for cells of 11 bits and more signers.
/-! # Calls that do not read the supply -/
noncomputable section
namespace Glaze.Game.Streams
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Argument.Host (Only Hashy only_members only_digest only_steer)
open scoped ENNReal

/-! ## Programs with calls of one kind -/
section
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {A : Q → Prop} {p : Prog Q R α}
/-- Each call meets `A`. -/
def Asks (A : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Asks A (k b)
  | .ask x k => A x ∧ ∀ r, Asks A (k r)
theorem Asks.only (h : Only A p) : Asks A p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact h.elim
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem noDraw_only (h : Only A p) : NoDraw p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact h
  | ask x k ih => exact fun r => ih r (h.2 r)
theorem Asks.bind {f : α → Prog Q R β} (h : Asks A p) (hf : ∀ a, Asks A (f a)) : Asks A (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Asks.each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ j, Asks A (f j)) : Asks A (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun j => h j.succ).bind fun _ => trivial
theorem Asks.abs (h : Asks A p) {H : (x : Q) → τ → Prog Q' R' (R x × τ)} {H' : (x : Q) → σ → Prog Q' R' (R x × σ)} (f : σ → τ)
    (e : ∀ x, A x → ∀ s, H x (f s) = (fun r => (r.1, f r.2)) <$> H' x s) (s : σ) :
    p.serve H (f s) = (fun r => (r.1, f r.2)) <$> p.serve H' s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b) s)
  | ask x k ih =>
    simp only [Prog.ask_eq, serve_seq, serve_call, e x h.1, bind_map_left, _root_.map_bind]
    exact bind_congr fun r => ih r.1 (h.2 r.1) r.2
theorem Asks.congr (h : Asks A p) {H H' : (x : Q) → σ → Prog Q' R' (R x × σ)} (e : ∀ x, A x → ∀ s, H x s = H' x s) (s : σ) :
    p.serve H s = p.serve H' s := by simpa using h.abs (H := H) (H' := H') id (by simpa using e) s
theorem Asks.still (h : Asks A p) {H : (x : Q) → σ → Prog Q' R' (R x × σ)} {v : (x : Q) → R x} {s : σ} (e : ∀ x, A x → H x s = pure (v x, s)) :
    p.serve H s = (·, s) <$> p.via fun x => pure (v x) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask x k ih => rw [Prog.serve, e x h.1]; exact ih _ (h.2 _)
theorem Asks.calm (h : Asks A p) {H : (x : Q) → σ → Prog Q' R' (R x × σ)} (e : ∀ x, A x → ∀ s, Calm (H x s)) (s : σ) : Calm (p.serve H s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact (e x h.1 s).bind fun r => ih r.1 (h.2 r.1) r.2
theorem same_each {n : ℕ} {f f' : Fin n → Prog Q R α} (h : ∀ j, (f j).Same (f' j)) : (each n f).Same (each n f') := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact (h 0).bind fun _ => (ih fun j => h j.succ).left _
theorem same_draws {n : ℕ} (l : Fin n → PMF α) : (each n fun j => sample (l j) : Prog Q R _).Same (sample (each n l)) :=
  fun _ h s => Fixed.Factor.law_each h l s
end

variable {Γ : Setting} {P : Routine Γ.ρ Γ.R} {N : Tapes P.draws} {g : Fix Γ} {bad : Party Γ.ρ → Prop} {i : Party Γ.ρ}
  {os : Party Γ.ρ → Option Opening} {u : Supply N} {pair : Party Γ.ρ → B32} {sent : Party Γ.ρ → Option Four} {k : Public} {run : ℕ}

/-! ## With direct draws there is no call -/
theorem calm_link {α} (p : Calls₃ Γ α) (z) : Calm (p.serve (link₁ N g bad i) z) :=
  .serve (fun x _ => by cases x; exacts [.pure _, .sample _]) ..
theorem calm_arg (y l) : Calm (arg₁ N g bad i os y l) := .map (calm_link ..)
theorem calm_mid (x m) : Calm (mid₁ N g bad i os pair sent x m) := .map (.serve calm_arg ..)
theorem calm_top (x a) : Calm (top₁ N g bad i os pair sent k x a) := .map (.serve calm_mid ..)
theorem calm_body (x s a) : Calm (body₁ N g bad i os run x s a) :=
  .serve (fun y _ => by cases y; exacts [.map (calm_arg ..), .map (.serve calm_top ..)]) ..

/-! ## The argument -/
variable (g) in
def below : (y : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) → Hashes₂ Γ y | .inl x => g (.inl x) | .inr z => g (.inr (.inl z))
theorem arg_hash (y l) : arg₁ N g bad i os (.inl y) l = pure (below g y, l) := by cases y <;> rfl
def Unsealed : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ → Prop | .inr (.commit ..) => False | _ => True
theorem arg_fed {y} (h : Unsealed y) (l) : arg₀ g bad i os u y l =
    (fun r => (r.1.1, r.1.2, r.2)) <$> (feed (fun _ => u.start) (Game.argue i os y l.1) 0).serve (link₁ N g bad i) l.2 := by
  rw [arg₀, ← raised_link]
  rcases y with y | y
  · rfl
  cases y <;> first | rfl | exact h.elim
theorem arg_eq {y} (h : Drawless y) (l) : arg₀ g bad i os u y l = arg₁ N g bad i os y l := by
  rw [arg_fed, feed_argue h, arg₁]
  rcases y with y | y
  · trivial
  cases y <;> trivial

/-! ## The calls of the check -/
def Idle : (Bytes ⊕ Ora Γ) ⊕ Ask Γ → Prop | .inr (.enter ..) | .inr (.prove ..) => False | _ => True
theorem only_adapt {x} (h : Idle x) (r) : Only Drawless (adapt i pair sent x r) := by
  rcases x with (x | x) | x
  · exact .map (.call trivial)
  · exact .map (.call trivial)
  cases x
  case join id S B =>
    refine .bind (.call trivial) ?_
    rintro (_ | w)
    · trivial
    · exact .bind (.each fun _ => only_members fun _ => .call trivial) fun _ => trivial
  case check id x =>
    obtain ⟨n, l, ct, c, o⟩ := x
    simp only [adapt, Ask.pool]
    cases r id
    · trivial
    dsimp only
    cases sent l
    · trivial
    · exact .bind (.call trivial) fun _ => .map (.call trivial)
  case enter => exact h.elim
  case prove => exact h.elim
  case toss => simp only [adapt]; trivial
  all_goals simp only [adapt, Ask.pool]; cases r _ <;> first | trivial | exact .map (.call trivial)
theorem mid_eq {x} (h : Idle x) (m) : mid₀ g bad i os u pair sent x m = mid₁ N g bad i os pair sent x m := by
  rw [mid₀, feed_noDraw _ _ (noDraw_only (only_adapt h _)), (Asks.only (only_adapt h _)).congr fun _ => arg_eq, mid₁]
/-- The calls that read oracles and rounds alone. -/
def Reading : (Bytes ⊕ Ora Γ) ⊕ Ask Γ → Prop | .inl _ | .inr (.twist ..) | .inr (.share ..) => True | _ => False
variable (g i) in
def reading (r : Rounds Γ) : (x : (Bytes ⊕ Ora Γ) ⊕ Ask Γ) → Two (Hashes Γ) Ask.Ans x
  | .inl (.inl x) => g (.inl x) | .inl (.inr z) => g (.inr (.inl (.inl z)))
  | .inr (.twist id n) => (r id).map fun p _ => g (.inr (.inl (.inr (.tossOut p.seed i n))))
  | .inr (.share id n) => (r id).map fun p => (p.coins n).1
  | .inr x => x.refuse
theorem mid_reading {x} (h : Reading x) (m) : mid₁ N g bad i os pair sent x m = pure (reading g i m.1 x, m) := by
  rcases x with (x | x) | x
  · rfl
  · rfl
  cases x <;> first | exact h.elim | skip
  all_goals simp only [mid₁, adapt, Ask.pool, reading]; cases m.1 _ <;> rfl
theorem Reading.idle {x : (Bytes ⊕ Ora Γ) ⊕ Ask Γ} (h : Reading x) : Idle x := by
  rcases x with x | x
  · trivial
  cases x <;> trivial
theorem serve_reading {α : Type} {p : Calls Γ α} (h : Asks Reading p) (m) :
    p.serve (mid₁ N g bad i os pair sent) m = (·, m) <$> p.via fun x => pure (reading g i m.1 x) := h.still fun _ h => mid_reading h m
theorem serve_reading₀ {α : Type} {p : Calls Γ α} (h : Asks Reading p) (m) :
    p.serve (mid₀ g bad i os u pair sent) m = (·, m) <$> p.via fun x => pure (reading g i m.1 x) :=
  h.still fun _ h => (mid_eq h.idle m).trans (mid_reading h m)

/-! ## Operations -/
def Easy : Op Γ → Prop | .join .. | .commit .. | .score .. | .prove .. => False | _ => True
theorem only_operate {x} (h : Easy x) (b) : Only Idle (P.draws.operate k i x b) := by
  cases x <;> first | exact h.elim | skip
  case respond => exact .bind (.bind (only_members fun _ => .call trivial) fun _ => trivial) fun _ => trivial
  case «open» => trivial
  all_goals exact .map (.map (.call trivial))
theorem top_easy {x} (h : Easy x) (m : ℕ) (a) : top₀ g bad i os u pair sent k x ((a.1, m), a.2) =
    (fun r => (r.1, (r.2.1, m), r.2.2)) <$> top₁ N g bad i os pair sent k x a := by
  have e : operate u k i x (a.1, m) = (fun r => (r.1, r.2, m)) <$> P.draws.operate k i x a.1 := by
    cases x <;> first | exact h.elim | rfl
  rw [top₀, e, serve_map, (Asks.only (only_operate h _)).congr fun _ => mid_eq, top₁, Functor.map_map, Functor.map_map]
theorem serve_easy {α : Type} {p : Code Γ α} (h : Only Easy p) (m : ℕ) (a) : p.serve (top₀ g bad i os u pair sent k) ((a.1, m), a.2) =
    (fun r => (r.1, (r.2.1, m), r.2.2)) <$> p.serve (top₁ N g bad i os pair sent k) a :=
  (Asks.only h).abs (fun a => ((a.1, m), a.2)) (fun _ h => top_easy h m) a
theorem inner_easy {y : Inner Γ} (h : Only Easy (control y.2.2.1.1 i run y.2.1 y.2.2.1.2.1)) (a) :
    inner₀ g bad i os u run y a = inner₁ N g bad i os run y a := by
  rw [inner₀, inner₁]
  exact (congrArg _ (serve_easy h 0 (_, _))).trans (Functor.map_map ..)
variable (g) in
/-- The answers of the oracles to operations. -/
def hashed : (x : Op Γ) → x.Ans
  | .hash x => g (.inl x) | .ora z => g (.inr (.inl (.inl z))) | .join .. | .prove .. | .check .. => false | .tag _ => none
  | .commit .. | .«open» .. | .score .. | .respond .. => 0
theorem top_hashy {x} (h : Hashy x) (a) : top₁ N g bad i os pair sent k x a = pure (hashed g x, a) := by
  cases x <;> first | exact h.elim | rfl
theorem top_hashy₀ {x} (h : Hashy x) (a) : top₀ g bad i os u pair sent k x a = pure (hashed g x, a) := by
  cases x <;> first | exact h.elim | rfl

/-! ## Steps -/
theorem body_inner {x s sent y} {f : Said Γ × State₂ Γ → Said₂ Γ × State₂ Γ}
    (e : outer i x s = f <$> call (R := Steps.Ans Γ) (.inr (sent, y, s))) (a) :
    body₁ N g bad i os run x s a = (fun r => (f r.1, r.2)) <$> inner₁ N g bad i os run (sent, y, s) a ∧
    ∀ u : Supply N, body₀ g bad i os u run x s a = (fun r => (f r.1, r.2)) <$> inner₀ g bad i os u run (sent, y, s) a := by
  refine ⟨?_, fun u => ?_⟩
  · rw [body₁, e, serve_map, serve_call]; rfl
  · rw [body₀, e, feed_noDraw, serve_map, serve_call]; exacts [rfl, fun _ => trivial]
variable {x : Command (types Γ) ⊕ In₂ Γ} {s : State₂ Γ} {a : P.draws.Store × Low Γ} {S : Set (Key Γ)}
variable (i S) in
abbrev After (r : (Said₂ Γ × State₂ Γ) × P.draws.Store × Low Γ) (S' : Set (Key Γ)) : Prop :=
  ∀ κ ∈ S', κ ∈ S ∨ κ.owner = i ∧ Spent r.1.2 r.2.2.2 κ
/-- A step that does not use what it read. -/
theorem unused (e : ∀ u, body₀ g bad i os u run x s a = body₁ N g bad i os run x s a) :
    Sims N S (supplied N i x >>= fun u => body₀ g bad i os u run x s a) (body₁ N g bad i os run x s a) (After i S) := by
  simp only [e]
  exact .eqv (.drop _ _) (.refl _) (.calm (calm_body ..) (.all _ fun _ _ m => .inl m))
/-- A step that uses what it read. -/
theorem used {α β : Type} {κ : Key Γ} {p : Open N β} {l : PMF β} {f : β → Open N α} {q : Open N α} {E : α → Prop}
    (hides : Hides (law N) key ((2 : ℝ≥0∞) ^ 256)⁻¹ κ p l) (new : κ ∉ S) (c : ∀ v, Calm (f v)) (e : (sample l >>= f).Same q) (ends : Ends E q) :
    Sims N S (p >>= f) q fun r S' => E r ∧ S' = insert κ S :=
  .ends (.eqv (.refl _) (.of_same e.symm) (.use hides new c fun _ => .all _ fun _ => rfl)) ends
theorem After.of {κ S'} {r : (Said₂ Γ × State₂ Γ) × P.draws.Store × Low Γ} (o : κ.owner = i) (h : Spent r.1.2 r.2.2.2 κ ∧ S' = insert κ S) : After i S r S' := by
  obtain ⟨h, rfl⟩ := h
  rintro _ (rfl | m)
  exacts [.inr ⟨o, h⟩, .inl m]

end Glaze.Game.Streams
