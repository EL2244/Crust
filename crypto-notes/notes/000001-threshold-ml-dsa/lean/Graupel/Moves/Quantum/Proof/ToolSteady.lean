import Graupel.Adaptive.Quantum.Proof.After.CountBase
import Graupel.Adaptive.Quantum.Proof.Tools
import Graupel.Moves.Proof.Memory
import Graupel.Moves.Quantum.Proof.ToolServed
/-! # Across resharing: two codes under the rules with calls that keep the state

Simulations, routes, profiles and own calls. -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
open Common (onBelow)
open Graupel.Adaptive.After.Steady.Count (Keeps profile_staged)
open Graupel.Falls.Wide.Steady (weigh_elim weigh_ite)
open Graupel.Proof.Up (Fix beside)
open Graupel.Proof.Whole (sided)
open scoped ENNReal
variable {Q Q' Z Z' σ σ' μ μ' α β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type} {E : Evaluator} {L : Line}

/-- A read on a run of resharing keeps the values, and costs one read of a table. -/
theorem Deal.serve_keeps {o' : Q → Bool} {c : ℕ → ℕ} (T : Table) {cell : (z : Deal.Cell L) → Prog (Q ⊕ Z) (Two R V) z.Ans}
    (h : ∀ z k, Weigh o' k (cell z) (c k)) (flood) : Keeps Deal.Call.reads o' c (Deal.serve T cell flood) := by
  rintro y ⟨r, s⟩ hy
  cases y <;> try cases hy
  all_goals simp only [Deal.serve]; split_ifs
  · rename_i rid j i _
    exact ⟨some <$> s.stream cell rid j i none, (Functor.map_map some (·, r, s) _).symm, fun k => weigh_map _ (weigh_map _ (h _ k))⟩
  · exact ⟨pure none, rfl, fun _ => trivial⟩
  · rename_i m rid fresh _
    exact ⟨some <$> (s.written (m, rid, fresh)).elim (cell (.inr (m, rid, fresh))) pure, (Functor.map_map some (·, r, s) _).symm,
      fun k => weigh_map _ (weigh_elim (h _ k) fun _ => trivial)⟩
  · exact ⟨pure none, rfl, fun _ => trivial⟩

namespace Wide
/-! ## Profiles and own calls, over any routine -/
namespace Served
variable (S : Source) (F : Primitives E) (rel : Bool) {ν : (z : Z) → PMF (V z)} {up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine)}
  {cell : (z : Deal.Cell L) → Prog (Q ⊕ Z) (Two R V) z.Ans} {code : Server (Two R V) E L σ} {s₀ : σ} {ok : σ → Prop}
theorem vault_profile {o' : Q → Bool} {c : ℕ → ℕ} (h : ∀ κ : Dealt L, Keeps (fun x => Steady.looks (.inl x)) o' c (code (setting F κ.1) κ))
    (cells : ∀ z k, Weigh o' k (cell z) (c k)) : (vault L S F rel ν up cell code s₀ ok).Profile (Steady.steady S) o' c := by
  have host : Keeps Steady.looks o' c (answering F cell code) := by
    rintro (x | y) ⟨κ, ρ, m, s⟩ hx
    · obtain ⟨f, e, w⟩ := h (κ, ρ.2.share) x (m, s) hx
      refine ⟨f, (congrArg _ e).trans ((Functor.map_map ..).trans ?_), w⟩
      cases x <;> first | rfl | cases hx
    · obtain ⟨f, e, w⟩ := Deal.serve_keeps (.above κ.table) cells none y ρ hx
      refine ⟨f, (congrArg _ e).trans ((Functor.map_map ..).trans ?_), w⟩
      cases y <;> first | rfl | cases hx
  refine profile_staged host fun x s hx => ?_
  split_ifs
  exacts [host x s hx, ⟨pure _, rfl, fun _ => trivial⟩]
/-- The own calls of such a layer, for weights w on all its calls. A request that o does not mark costs at most p, and
Inv k m s n says that n pays for k more. -/
theorem vault_own {o : Both E L → Bool} {w : Q ⊕ Z → ℕ} {c : Q ⊕ Z → Bool} (le : ∀ y, (c y).toNat ≤ w y) (u p : ℕ)
    (Inv : ℕ → Memory E L → σ → ℕ → Prop) (less : ∀ k k' m s n, k ≤ k' → Inv k' m s n → Inv k m s n)
    (ups : ∀ m s z, (countJudge w).Still (Inv · m s) u (up z) (up z)) (cells : ∀ m s z, (countJudge w).Still (Inv · m s) 0 (cell z) (cell z))
    (serve : ∀ (κ : Dealt L) x k m s n, ¬ o (.inl x) → Inv (k + p) m s n →
      Spent w (code (setting F κ.1) κ x (m, s)) n fun a n => Inv k a.2.1 a.2.2 n)
    (held : ∀ k m s n h, Inv k m s n → Inv k { m with held := h } s n) (start : ∀ k, Inv k .start s₀ k)
    {B : Asker L S E} {m : ℕ} (hB : Sends (onBelow (onBelow o)) B m) :
    (vault L S F rel ν up cell code s₀ ok).Own (onBelow (onBelow o)) c B (11 * u + p * m) := by
  have answers (x k κ ρ m s n) (hx : ¬ o x) (r : Inv (k + p) m s n) :
      Spent w (answering F cell code x (κ, ρ, m, s)) n fun a n => Inv k a.2.2.2.1 a.2.2.2.2 n := by
    rcases x with x | y
    · exact Spent.bind (serve (κ, ρ.2.share) x k m s n hx r) fun _ _ e => e
    · refine Spent.bind (Deal.serve_judge (j := countJudge w) _ (cells m s) y ρ k n (less _ _ _ _ _ (Nat.le_add_right ..) r)) ?_
      rintro a n ⟨_, -, -, r⟩
      obtain ⟨g, e⟩ := stored_held m y a.1
      show Inv k (m.stored y a.1) s n
      exact e ▸ held _ _ _ _ g r
  refine own_run (vault L S F rel ν up cell code s₀ ok) _ (w := fun _ => p) le (fun k a n => Inv k (floor a).2.2.1 (floor a).2.2.2 n)
    (b := 8 * u) (K := p * m) (fun _ _ _ _ => less _ _ _ _ _) ?_ ?_ (fun i => costs_sends (hB i) p fun _ _ => le_rfl) fun _ => ?_
  · rintro ((x | d) | y) k (⟨b, κ, ρ, m, s⟩ | ⟨b, κ, ρ, m, s⟩) n hx r <;> have low := less _ _ _ _ _ (Nat.le_add_right k p) r
    · refine Spent.bind (P := fun (a : _ × Floor E L σ) n => Inv k a.2.2.2.1 a.2.2.2.2 n) ?_ fun _ _ e => e
      dsimp only; split_ifs
      exacts [answers x k κ ρ m s n hx r, low]
    · exact Spent.bind (answers x k κ ρ m s n hx r) fun _ _ e => e
    · cases b; exacts [low, held _ _ _ _ _ low]
    · exact low
    · cases b; exacts [fun _ _ => low, low]
    · exact low
  · rintro o (_ | ⟨_ | _, κ, ρ, m, s⟩) n r
    exacts [trivial, trivial, Whole.costs_map (Spent.costs (Judge.Still.forges (j := countJudge w) (T := (Inv · m s))
      (fun _ _ _ => less _ _ _ _ _) (ups m s) _ o _ 0 n ((Nat.zero_add _).symm ▸ r)))]
  · have := start (8 * u + p * m + 3 * u)
    rw [show 11 * u + p * m = 8 * u + p * m + 3 * u by omega]
    exact Spent.bind (Spent.bind (Judge.Still.start (j := countJudge w) (T := (Inv · .start s₀)) (fun _ _ _ => less _ _ _ _ _) (ups _ _)
      (8 * u + p * m) _ this) (P' := fun a n => Inv (8 * u + p * m) a.2.2.2.1 a.2.2.2.2 n) fun _ _ ⟨_, v⟩ _ _ => v.2) fun _ _ v => v
end Served

namespace Steady
/-! ## The three kinds of requests -/
section
variable (P : Setting E) (c : Code R E L σ) (q : Extra R E L σ)
/-- The answer to a request that answers no call in superposition. -/
def message (x : Call E L) (s : Memory E L × σ) : Prog Q R (x.Reply × Memory E L × σ) := do
  let a ← q.before x s.1 s.2; let r ← c.serve P x (s.1, a); (r.1, r.2.1, ·) <$> q.after x r.2.1 r.2.2
theorem serve_ora (z s) : serve P c q (.ora z) s = (·, s) <$> oracle c s.1 (q.coin s.1 s.2) s.2 z := rfl
theorem serve_coins (r i t u x s) : serve P c q (.read r (.coins i t u x)) s = (·, s) <$> coinsAt P c s.1 s.2 ⟨r, i, t, u, x⟩ := rfl
theorem serve_message {x : Call E L} (h : ¬ looks (.inl x)) (s) : serve P c q x s = message P c q x s := by
  cases x
  case read r x => cases x <;> first | rfl | exact absurd rfl h
  all_goals first | rfl | exact absurd rfl h
/-- A request is an oracle call, a read of coins, or one of the others. -/
theorem kinds {p : Call E L → Prop} (ora : ∀ z, p (.ora z)) (coins : ∀ r i t u x, p (.read r (.coins i t u x)))
    (other : ∀ x, ¬ looks (.inl x) → p x) (x) : p x := by
  cases x
  case ora z => exact ora z
  case read r x => cases x; exacts [other _ nofun, other _ nofun, coins ..]
  all_goals exact other _ nofun
/-- With no steps before and after, such a request is served by the classical rules. -/
theorem message_plain {x m s} (b : q.before x m s = pure s) (a : ∀ m s, q.after x m s = pure s) :
    message P c q x (m, s) = c.serve P x (m, s) := by
  simp only [message, a, b, pure_bind, map_pure]; exact bind_pure _
theorem steady_step (x : Call E L) (m : Memory E L) (s : σ) : Leaves (fun r => Step P m r.2.1) (serve P c q x (m, s)) := by
  induction x using kinds with
  | ora => exact leaves_map _ fun _ => Step.same
  | coins => exact leaves_map _ fun _ => Step.same
  | other x hx =>
    rw [serve_message _ _ _ hx]
    exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (serve_step P c x m _) fun _ h => leaves_map _ fun _ => h
end

/-! ## Calls that keep the state -/
section
variable (j : Judge R R') (T : ℕ → j.W → Prop) (n : ℕ) (P : Setting E) (m : Memory E L) (c : Code R E L σ) (coin : Toss → Prog Q R Digest) (s : σ)
  (c' : Code R' E L σ') (coin' : Toss → Prog Q' R' Digest) (s' : σ')
/-- The routines that answer such calls give equal values, for the price n. Coins are read at points of parties whose corruption
has ended, and not where an opener was drawn. -/
structure Agree : Prop where
  up : ∀ z, j.Still T n (c.up z) (c'.up z)
  commit : ∀ st o, j.Still T n (c.commit st o s) (c'.commit st o s')
  coin : ∀ p, j.Still T n (coin p) (coin' p)
  gate : ∀ d i κ a, j.Still T n (c.gate d i κ a s) (c'.gate d i κ a s')
  look : ∀ z : Place L, m.falling = none → z.j ∈ (m.book z.c).marked → m.owner P z = none → j.Still T n (c.look z) (c'.look z)
variable {j T n P m c coin s c' coin' s'}
theorem still_first {γ γ' : Type} {p : Prog Q R α} {p' : Prog Q' R' α} {f : α → β × γ} {f' : α → β × γ'} (h : j.Still T n p p')
    (e : ∀ a, (f a).1 = (f' a).1) : j.Still T n ((·.1) <$> f <$> p) ((·.1) <$> f' <$> p') := fun k w t =>
  j.map (j.map (h k w t) (post := fun a b w => a.1 = b.1 ∧ T k w) fun _ _ _ u => ⟨u.1 ▸ e _, u.2⟩) fun _ _ _ u => u
theorem Agree.oracle (h : Agree j T n P m c coin s c' coin' s') (z : Oracle) :
    j.Still T n (oracle c m coin s z) (oracle c' m coin' s' z) := by
  cases z <;> first
    | exact h.coin _ | exact still_first (h.up _) fun _ => rfl | exact still_first (h.commit _ _) fun _ => rfl
    | exact still_first (h.gate _ _ _ _) fun _ => rfl
theorem Agree.coinsAt (h : Agree j T n P m c coin s c' coin' s') (less : ∀ k k' w, k ≤ k' → T k' w → T k w) (z : Place L) :
    j.Still T n (coinsAt P c m s z) (coinsAt P c' m s' z) := by
  unfold Steady.coinsAt; split_ifs with e; swap; · exact .pure less _
  obtain ⟨r, i, t, u, x⟩ := z
  have opener {u} (o : Option Handle) (g : o = m.owner P ⟨r, i, t, u, x⟩) (f : Handle → _) : j.Still T n (o.elim (c.look ⟨r, i, t, u, x⟩) fun a => pure (f a))
      (o.elim (c'.look ⟨r, i, t, u, x⟩) fun a => pure (f a)) := by
    cases o; exacts [h.look _ e.1 e.2 g.symm, .pure less _]
  cases u <;> first
    | exact still_first (opener _ rfl _) fun _ => rfl
    | exact still_first (h.look _ e.1 e.2 (by simp [Memory.owner])) fun _ => rfl
/-- Both kinds of calls under two codes. -/
theorem Agree.serve {q : Extra R E L σ} {q' : Extra R' E L σ'} (h : Agree j T n P m c (q.coin m s) s c' (q'.coin m s') s')
    (less : ∀ k k' w, k ≤ k' → T k' w → T k w) {x : Call E L} (hx : looks (.inl x)) (k w) (r : T (k + n) w) :
    j.J w (serve P c q x (m, s)) (serve P c' q' x (m, s')) fun a a' w => a.1 = a'.1 ∧ a.2 = (m, s) ∧ a'.2 = (m, s') ∧ T k w := by
  induction x using kinds with
  | ora z => exact j.map (h.oracle z k w r) fun _ _ _ e => ⟨e.1, rfl, rfl, e.2⟩
  | coins => exact j.map (h.coinsAt less _ k w r) fun _ _ _ e => ⟨e.1, rfl, rfl, e.2⟩
  | other x e => exact absurd hx e
end
section
variable {o' : Q → Bool} {k n : ℕ} (P : Setting E) {c : Code (Two R V) E L σ} (m : Memory E L) {s : σ}
theorem weigh_oracle {coin : Toss → Prog (Q ⊕ Z) (Two R V) Digest} (up : ∀ z, Weigh o' k (c.up z) n)
    (commit : ∀ st o, Weigh o' k (c.commit st o s) n) (toss : ∀ p, Weigh o' k (coin p) n) (gate : ∀ d i κ a, Weigh o' k (c.gate d i κ a s) n)
    (z : Oracle) : Weigh o' k (oracle c m coin s z) n := by
  cases z <;> first
    | exact toss _ | exact weigh_map _ (weigh_map _ (up _)) | exact weigh_map _ (weigh_map _ (commit _ _))
    | exact weigh_map _ (weigh_map _ (gate _ _ _ _))
theorem weigh_coinsAt (look : ∀ z, Weigh o' k (c.look z) n) (z : Place L) : Weigh o' k (coinsAt P c m s z) n := by
  refine weigh_ite ?_ trivial
  obtain ⟨r, i, t, u, x⟩ := z
  cases u <;> first
    | exact weigh_map _ (weigh_map _ (look _))
    | exact weigh_map _ (weigh_map _ (weigh_elim (look _) fun _ => trivial))
variable (o') in
/-- The routines that answer such calls have the weight n. -/
structure Light (n : ℕ → ℕ) (c : Code (Two R V) E L σ) (q : Extra (Two R V) E L σ) : Prop where
  up : ∀ z k, Weigh o' k (c.up z) (n k)
  commit : ∀ st o s k, Weigh o' k (c.commit st o s) (n k)
  coin : ∀ m s p k, Weigh o' k (q.coin m s p) (n k)
  gate : ∀ d i κ a s k, Weigh o' k (c.gate d i κ a s) (n k)
  look : ∀ z k, Weigh o' k (c.look z) (n k)
theorem Light.keeps {n : ℕ → ℕ} {q : Extra (Two R V) E L σ} (h : Light o' n c q) : Keeps (fun x => looks (.inl x)) o' n (serve P c q) := by
  intro x s hx
  induction x using kinds with
  | ora z => exact ⟨_, rfl, fun k => weigh_oracle _ (h.up · k) (h.commit · · _ k) (h.coin _ _ · k) (h.gate · · · · _ k) z⟩
  | coins => exact ⟨_, rfl, fun k => weigh_coinsAt P _ (h.look · k) _⟩
  | other x e => exact absurd hx e
end

/-! ## Codes that follow each other -/
section
variable {j : Judge R R'} {P : Setting E} {c : Code R E L σ} {c' : Code R' E L σ'} {q : Extra R E L σ} {q' : Extra R' E L σ'}
  {Rel : ℕ → View L → σ → σ' → j.W → Prop} {ρ : Rates}
theorem goes_pure {v} : Goes j Rel v 0 pure pure := fun _ _ _ _ r => j.ret r
theorem agree_of (h : Follows j c c' Rel ρ) (m : Memory E L) {s s' coin coin'}
    (toss : ∀ p, j.Still (Rel · m.listed s s') ρ.o (coin p) (coin' p)) : Agree j (Rel · m.listed s s') ρ.o P m c coin s c' coin' s' :=
  ⟨fun z k w r => h.up _ s s' z k w (h.less _ _ _ _ _ _ (Nat.add_le_add_left h.low k) r), h.commit _ s s', toss, h.gate _ s s', fun z _ _ _ => h.look _ s s' z⟩
/-- A request of the third kind, where the steps before and after it cost a and b. -/
theorem message_follows (h : Follows j c c' Rel ρ) {a b : ℕ} (x : Call E L)
    (before : ∀ m : Memory E L, Goes j Rel m.listed a (q.before x m) (q'.before x m))
    (after : ∀ m : Memory E L, Goes j Rel m.listed b (q.after x m) (q'.after x m)) (m : Memory E L) (k s s' w)
    (r : Rel (k + b + ρ.of x + a) m.listed s s' w) : j.J w (message P c q x (m, s)) (message P c' q' x (m, s')) (Alike Rel k) := by
  refine j.bind (before m _ s s' w r) fun s s' w r => j.bind (h.serve x m _ s s' w r) ?_
  rintro ⟨y, m', s⟩ ⟨_, _, s'⟩ w ⟨rfl, rfl, r⟩
  exact j.map (after m' k s s' w r) fun _ _ _ e => ⟨rfl, rfl, e⟩
variable (j Rel q q') in
/-- The additions to two codes keep the relation, for the price o of a coin and a and b of the steps before and after. -/
structure Adds (o a b : ℕ) : Prop where
  coin : ∀ (m : Memory E L) s s' p, j.Still (Rel · m.listed s s') o (q.coin m s p) (q'.coin m s' p)
  before : ∀ x (m : Memory E L), Goes j Rel m.listed a (q.before x m) (q'.before x m)
  after : ∀ x (m : Memory E L), Goes j Rel m.listed b (q.after x m) (q'.after x m)
/-- The price of a request. -/
def price (ρ : Rates) (a b : ℕ) (x : Call E L) : ℕ := if looks (.inl x) then ρ.o else b + ρ.of x + a
/-- The rules keep the relation, within the price of each request. -/
theorem serve_follows (h : Follows j c c' Rel ρ) {a b : ℕ} (g : Adds j q q' Rel ρ.o a b) (x : Call E L) (m : Memory E L) (k s s' w)
    (r : Rel (k + price ρ a b x) m.listed s s' w) : j.J w (serve P c q x (m, s)) (serve P c' q' x (m, s')) (Alike Rel k) := by
  unfold price at r
  split_ifs at r with hx
  · refine j.mono ((agree_of h m (g.coin m s s')).serve (fun _ _ _ => h.less _ _ _ _ _ _) hx k w r) ?_
    rintro ⟨_, _⟩ ⟨_, _⟩ w ⟨e, rfl, rfl, r⟩
    exact ⟨e, rfl, r⟩
  · rw [serve_message _ _ _ hx, serve_message _ _ _ hx]
    exact message_follows h x (g.before x) (g.after x) m k s s' w (by simpa only [Nat.add_assoc] using r)
theorem of_le (ρ : Rates) (x : Call E L) : ρ.of x ≤ max ρ.o (128 * ρ.t + ρ.b + ρ.f + ρ.c + 32 * ρ.u + ρ.g) := by
  unfold Rates.of; split_ifs; exacts [le_max_left .., le_max_right ..]
end

/-! ## Routes -/
section
variable (r : (x : Q) → Prog Q' R' (R x)) (P : Setting E) (c : Code R E L σ) (q : Extra R E L σ)
/-- The additions with each call answered by the routine r. -/
def Extra.via : Extra R' E L σ :=
  ⟨fun m s p => (q.coin m s p).via r, fun x m s => (q.before x m s).via r, fun x m s => (q.after x m s).via r⟩
theorem oracle_via (m coin s z) : (oracle c m coin s z).via r = oracle (c.via r) m (fun p => (coin p).via r) s z := by
  cases z <;> first | rfl | exact (Common.via_map ..).trans (congrArg _ (c.oracle_via r m s _))
theorem coinsAt_via (m s z) : (coinsAt P c m s z).via r = coinsAt P (c.via r) m s z := by
  unfold coinsAt; split_ifs; exacts [(Common.via_map ..).trans (congrArg _ (c.shown_via r P m s _ _)), rfl]
theorem message_via (x s) : (message P c q x s).via r = message P (c.via r) (q.via r) x s := by
  simp only [message, Common.via_bind, Code.serve_via, Common.via_map]; rfl
theorem serve_via (x s) : (serve P c q x s).via r = serve P (c.via r) (q.via r) x s := by
  induction x using kinds with
  | ora => exact (Common.via_map ..).trans (congrArg _ (oracle_via ..))
  | coins => exact (Common.via_map ..).trans (congrArg _ (coinsAt_via ..))
  | other x hx => rw [serve_message _ _ _ hx, serve_message _ _ _ hx, message_via]
end

/-! ## Whole layers -/
variable (S : Source) (F : Primitives E) (rel : Bool)
  {ν : (z : Z) → PMF (V z)} {up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine)} {cell : (z : Deal.Cell L) → Prog (Q ⊕ Z) (Two R V) z.Ans}
  {code : Setting E → Dealt L → Code (Two R V) E L σ} {extra : Setting E → Extra (Two R V) E L σ} {s₀ : σ} {ok : σ → Prop}
  {ν' : (z : Z') → PMF (V' z)} {up' : (z : Top) → Prog (Q' ⊕ Z') (Two R' V') (z.Ans engine)}
  {cell' : (z : Deal.Cell L) → Prog (Q' ⊕ Z') (Two R' V') z.Ans} {code' : Setting E → Dealt L → Code (Two R' V') E L σ'}
  {extra' : Setting E → Extra (Two R' V') E L σ'} {s₀' : σ'} {ok' : σ' → Prop}
section
variable {j : Judge (Two R V) (Two R' V')} {post : Bool → Bool → j.W → Prop}
/-- Two codes with additions that follow each other give the steps of two layers, and no state has lost. -/
theorem steps_of {Rel : ℕ → View L → σ → σ' → j.W → Prop} {ρ : Rates} {a b : ℕ} (ups : ∀ v s s' z, j.Still (Rel · v s s') ρ.u (up z) (up' z))
    (cells : ∀ v s s' z, j.Still (Rel · v s s') 0 (cell z) (cell' z))
    (follows : ∀ κ : Dealt L, Follows j (code (setting F κ.1) κ) (code' (setting F κ.1) κ) Rel ρ)
    (adds : ∀ κ, Adds j (extra (setting F κ)) (extra' (setting F κ)) Rel ρ.o a b)
    (fin : ∀ (o : Bool) (p : Prop) v s s' w, Rel 0 v s s' w → post (o && decide (p ∧ ok s)) (o && decide (p ∧ ok' s')) w) :
    Served.Steps F j up cell (ruled code extra) ok up' cell' (ruled code' extra') ok' (fun k _ _ _ m => Rel k m.listed) (fun _ _ _ => False)
      post ρ.u (price ρ a b) where
  less _ _ _ κ _ _ := (follows (κ, 0)).less _ _ _
  up _ _ _ := ups _
  cell _ _ _ := cells _
  serve x k _ κ y m s s' w _ _ r := j.mono (serve_follows (follows (κ, y.2.share)) (adds κ) x m k s s' w r) fun _ _ _ e => .inr e
  stored y r _ _ _ m _ _ _ _ e := by obtain ⟨_, e'⟩ := stored_held m y r.1; rw [e']; exact e
  put _ _ _ _ _ _ _ _ := id
  change _ _ _ _ _ _ _ _ _ := id
  fin o _ _ _ _ _ _ _ r := by convert fin o _ _ _ _ _ r
end
section
variable {F} {H : (y : Q ⊕ Z) → μ → PMF (Two R V y × μ)} {H' : (y : Q' ⊕ Z') → μ' → PMF (Two R' V' y × μ')} {fin : Bool → μ → ℝ≥0∞}
  {fin' : Bool → μ' → ℝ≥0∞}
/-- The values of the two whole runs, under any two hosts below. -/
theorem vault_sim {Rel : Bool → Up.Keys engine → Dealing L → Memory E L → σ → σ' → μ × μ' → Prop} {Lost : Memory E L → σ → μ → Prop}
    (h : Served.Steps F (simJudge H H') up cell (ruled code extra) ok up' cell' (ruled code' extra') ok' (fun _ => Rel)
      (fun m s w => Lost m s w.1) (Ordered fin fin') 0 fun _ => 0)
    (lost : Served.Loses F H fin up cell (ruled code extra) ok Lost) {I : μ × μ' → Prop}
    (ups : ∀ z, (simJudge H H').Still (fun _ => I) 0 (up z) (up' z))
    (start : ∀ w κ a, I w → Rel false κ (.start, .start (ringElement κ.x') a) .start s₀ s₀' w) (B : Asker L S E) {t t'} (r : I (t, t')) :
    let A := vault L S F rel ν up cell code extra s₀ ok; let A' := vault L S F rel ν' up' cell' code' extra' s₀' ok'
    val H fin (play (A.first ()) A.host A.last B) t ≤ val H' fin' (play (A'.first ()) A'.host A'.last B) t' := by
  unfold vault; rw [Served.answering_steady, Served.answering_steady]
  exact Served.vault_sim S rel (ν := ν) (ν' := ν') h lost ups start B r
/-- The same with the classical layer on the left. -/
theorem calm_sim {Rel : Bool → Up.Keys engine → Dealing L → Memory E L → σ → σ' → μ × μ' → Prop} {Lost : Memory E L → σ → μ → Prop}
    (h : Served.Steps F (simJudge H H') up cell (Wide.ruled code) ok up' cell' (ruled code' extra') ok' (fun _ => Rel)
      (fun m s w => Lost m s w.1) (Ordered fin fin') 0 fun _ => 0)
    (lost : Served.Loses F H fin up cell (Wide.ruled code) ok Lost) {I : μ × μ' → Prop}
    (ups : ∀ z, (simJudge H H').Still (fun _ => I) 0 (up z) (up' z))
    (start : ∀ w κ a, I w → Rel false κ (.start, .start (ringElement κ.x') a) .start s₀ s₀' w) (B : Asker L S E) {t t'} (r : I (t, t')) :
    let A := Wide.vault L S F rel ν up cell code s₀ ok; let A' := vault L S F rel ν' up' cell' code' extra' s₀' ok'
    val H fin (play (A.first ()) A.host A.last B) t ≤ val H' fin' (play (A'.first ()) A'.host A'.last B) t' := by
  unfold vault Wide.vault; rw [Served.answering_steady, Served.answering_ruled]
  exact Served.vault_sim S rel (ν := ν) (ν' := ν') h lost ups start B r
variable (M : Fix Unit R Bool) (M' : Fix Unit R' Bool) (g : (z : Z) → V z) (g' : (z : Z') → V' z) {t₀ : M.σ} {t₀' : M'.σ}
  (e : M.first = .pure ((), t₀)) (e' : M'.first = .pure ((), t₀'))
include e e'
/-- The same over two boxes at fixed tables. -/
theorem vault_worth {Rel : Bool → Up.Keys engine → Dealing L → Memory E L → σ → σ' → M.σ × M'.σ → Prop} {Lost : Memory E L → σ → M.σ → Prop}
    (h : Served.Steps F (simJudge (beside g M.host) (beside g' M'.host)) up cell (ruled code extra) ok up' cell' (ruled code' extra') ok'
      (fun _ => Rel) (fun m s w => Lost m s w.1) (Ordered M.fin M'.fin) 0 fun _ => 0)
    (lost : Served.Loses F (beside g M.host) M.fin up cell (ruled code extra) ok Lost) {I : M.σ × M'.σ → Prop}
    (ups : ∀ z, (simJudge (beside g M.host) (beside g' M'.host)).Still (fun _ => I) 0 (up z) (up' z))
    (start : ∀ w κ a, I w → Rel false κ (.start, .start (ringElement κ.x') a) .start s₀ s₀' w) (r : I (t₀, t₀')) (B) :
    (M.under (vault L S F rel ν up cell code extra s₀ ok) g).worth B ≤ (M'.under (vault L S F rel ν' up' cell' code' extra' s₀' ok') g').worth B := by
  unfold vault; rw [Served.answering_steady, Served.answering_steady]
  exact Served.vault_worth S rel M M' g g' e e' (ν := ν) (ν' := ν') h lost ups start r B
variable (F) in
/-- Two layers over two boxes at fixed tables, where the codes and their additions follow each other along Rel. -/
theorem vault_le (Rel : View L → σ → σ' → M.σ × M'.σ → Prop)
    (ups : ∀ v s s' z, (simJudge (beside g M.host) (beside g' M'.host)).Still (fun _ => Rel v s s') 0 (up z) (up' z))
    (cells : ∀ v s s' z, (simJudge (beside g M.host) (beside g' M'.host)).Still (fun _ => Rel v s s') 0 (cell z) (cell' z))
    (fin : ∀ v s s' t t' (b : Bool) (p : Prop), Rel v s s' (t, t') → M.fin (b && decide (p ∧ ok s)) t ≤ M'.fin (b && decide (p ∧ ok' s')) t')
    (follows : ∀ κ : Dealt L, Follows (simJudge (beside g M.host) (beside g' M'.host)) (code (setting F κ.1) κ) (code' (setting F κ.1) κ)
      (fun _ => Rel) .zero)
    (adds : ∀ κ, Adds (simJudge (beside g M.host) (beside g' M'.host)) (extra (setting F κ)) (extra' (setting F κ)) (fun _ => Rel) 0 0 0)
    (start : Rel [] s₀ s₀' (t₀, t₀')) (B) :
    (M.under (vault L S F rel ν up cell code extra s₀ ok) g).worth B ≤ (M'.under (vault L S F rel ν' up' cell' code' extra' s₀' ok') g').worth B := by
  have h := steps_of F (j := simJudge (beside g M.host) (beside g' M'.host)) (ok := ok) (ok' := ok') (post := Ordered M.fin M'.fin)
    (Rel := fun _ => Rel) (ρ := .zero) ups cells follows adds fun o p v s s' ⟨t, t'⟩ => fin v s s' t t' o p
  refine vault_worth S rel M M' g g' e e' (Rel := fun _ _ _ m => Rel m.listed) ?_ .never (I := Rel [] s₀ s₀') (ups _ _ _) (fun _ _ _ r => r) start B
  exact { h with serve := fun x k b κ ρ m s s' w c d r => h.serve x k b κ ρ m s s' w c d r }
end
/-- A call in superposition has the weight n. -/
theorem vault_profile {o' : Q → Bool} {n : ℕ → ℕ} (h : ∀ κ : Dealt L, Light o' n (code (setting F κ.1) κ) (extra (setting F κ.1)))
    (cells : ∀ z k, Weigh o' k (cell z) (n k)) : (vault L S F rel ν up cell code extra s₀ ok).Profile (steady S) o' n :=
  Served.vault_steady S F rel ν up cell code extra s₀ ok ▸ Served.vault_profile S F rel (fun κ => (h κ).keeps _) cells
/-- The own calls of such a layer, for weights w on all its calls. A request that answers no call in superposition costs at
most p, and Inv k m s n says that n pays for k more. -/
theorem vault_pays {w : Q ⊕ Z → ℕ} {c : Q ⊕ Z → Bool} (le : ∀ y, (c y).toNat ≤ w y) (u p : ℕ)
    (Inv : ℕ → Memory E L → σ → ℕ → Prop) (less : ∀ k k' m s n, k ≤ k' → Inv k' m s n → Inv k m s n)
    (ups : ∀ m s z, (countJudge w).Still (Inv · m s) u (up z) (up z)) (cells : ∀ m s z, (countJudge w).Still (Inv · m s) 0 (cell z) (cell z))
    (step : ∀ (κ : Dealt L) x k m s n, ¬ looks (.inl x) → Inv (k + p) m s n →
      Spent w (message (setting F κ.1) (code (setting F κ.1) κ) (extra (setting F κ.1)) x (m, s)) n fun a n => Inv k a.2.1 a.2.2 n)
    (held : ∀ k m s n h, Inv k m s n → Inv k { m with held := h } s n) (start : ∀ k, Inv k .start s₀ k)
    {B : Asker L S E} {m : ℕ} (hB : Sends (steady S) B m) :
    (vault L S F rel ν up cell code extra s₀ ok).Own (steady S) c B (11 * u + p * m) := by
  unfold vault; rw [Served.answering_steady]
  exact Served.vault_own S F rel (ν := ν) (ok := ok) (code := ruled code extra) le u p Inv less ups cells
    (fun κ x k m s n hx r => by have := step κ x k m s n hx r; rwa [← serve_message _ _ _ hx] at this) held start hB
/-- The same from a code with additions that follows itself under the count. -/
theorem vault_own {w : Q ⊕ Z → ℕ} {c : Q ⊕ Z → Bool} (le : ∀ y, (c y).toNat ≤ w y) (ρ : Rates) (Rel : ℕ → View L → σ → σ → ℕ → Prop)
    (ups : ∀ v s s' z, (countJudge w).Still (Rel · v s s') ρ.u (up z) (up z))
    (cells : ∀ v s s' z, (countJudge w).Still (Rel · v s s') 0 (cell z) (cell z))
    (follows : ∀ κ : Dealt L, Follows (countJudge w) (code (setting F κ.1) κ) (code (setting F κ.1) κ) Rel ρ) {a b p : ℕ}
    (before : ∀ κ x (m : Memory E L), Goes (countJudge w) Rel m.listed a ((extra (setting F κ)).before x m) ((extra (setting F κ)).before x m))
    (after : ∀ κ x (m : Memory E L), Goes (countJudge w) Rel m.listed b ((extra (setting F κ)).after x m) ((extra (setting F κ)).after x m))
    (cap : b + max ρ.o (128 * ρ.t + ρ.b + ρ.f + ρ.c + 32 * ρ.u + ρ.g) + a ≤ p) (start : ∀ k, Rel k [] s₀ s₀ k)
    {B : Asker L S E} {m : ℕ} (hB : Sends (steady S) B m) :
    (vault L S F rel ν up cell code extra s₀ ok).Own (steady S) c B (11 * ρ.u + p * m) := by
  obtain ⟨κ₀⟩ : Nonempty (Dealt L) := ⟨((lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some, 0)⟩
  have some {α : Type} {u v s} {f : Prog _ (Two R V) α} (h : ∀ s', (countJudge w).Still (Rel · v s s') u f f) :
      (countJudge w).Still (fun k n => ∃ s', Rel k v s s' n) u f f :=
    fun k n ⟨s', r⟩ => Spent.mono (h s' k n r) fun _ _ ⟨b, e, r⟩ => ⟨b, e, s', r⟩
  refine vault_pays S F rel le ρ.u p (fun k m s n => ∃ s', Rel k m.listed s s' n)
    (fun _ _ _ _ _ l ⟨s', r⟩ => ⟨s', (follows κ₀).less _ _ _ _ _ _ l r⟩) (fun _ _ z => some (ups _ _ · z)) (fun _ _ z => some (cells _ _ · z))
    (fun κ x k m s n _ ⟨s', r⟩ => ?_) (fun _ _ _ _ _ => id) (fun k => ⟨s₀, start k⟩) hB
  exact Spent.mono (message_follows (follows κ) x (before κ.1 x) (after κ.1 x) m k s s' n
    ((follows κ).less _ _ _ _ _ _ (by have := of_le ρ x; omega) r)) fun _ _ ⟨b, e⟩ => ⟨b.2.2, e.2.2⟩
section
variable (r : (y : Q ⊕ Z) → Prog (Q' ⊕ Z') (Two R' V') (Two R V y))
theorem ruled_via : (fun P κ x s => (ruled code extra P κ x s).via r) = ruled (fun P κ => (code P κ).via r) fun P => (extra P).via r := by
  funext P κ x s; exact serve_via ..
theorem answering_via (x s) : (answering F cell code extra x s).via r =
    answering F (fun z => (cell z).via r) (fun P κ => (code P κ).via r) (fun P => (extra P).via r) x s := by
  rw [Served.answering_steady, Served.answering_steady, Served.answering_via, ruled_via]
variable (ν') in
/-- The layer commutes with a route, step by step. -/
theorem vault_via : let A := vault L S F rel ν up cell code extra s₀ ok
    let A' := vault L S F rel ν' (fun z => (up z).via r) (fun z => (cell z).via r) (fun P κ => (code P κ).via r) (fun P => (extra P).via r) s₀ ok
    (A.first ()).via r = A'.first () ∧ (∀ x s, (A.host x s).via r = A'.host x s) ∧ ∀ o s, (A.last o s).via r = A'.last o s := by
  unfold vault; rw [Served.answering_steady, Served.answering_steady, ← ruled_via]
  exact Served.vault_via S F rel r ν'
end
end Steady
end Wide
end Graupel.Reshare.Moves
