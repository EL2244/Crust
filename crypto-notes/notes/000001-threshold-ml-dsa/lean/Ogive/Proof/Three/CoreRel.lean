import Ogive.Proof.Three.CoreSem
/-! # The relation between the last game and the core under the vault -/
noncomputable section
namespace Ogive.Three.Proof.CoreTie
open Classical Common Common.Hop Three.Front
open Function hiding eval
open Finset hiding image
variable {Γ : Setting} {α : Type}

section
variable (g : Table Γ) (A : Mat) (x : Pair) (β : Books Γ) (e : Extra Γ) (w : Written Γ) (T : Lazy Γ) (σ : CoreState Γ)
/-- The attempt lies in a complete content. -/
def InPlan (pid : Hash) (j : ℕ) : Prop := ∃ a K v, e.plan (pid, a) = some (K, v) ∧ a ≤ j ∧ j < a + K
/-- The hidden nonces of an attempt, from the cells that were read. -/
def nonces (S : Seats Γ) (pid toss : Hash) (j : ℕ) (c : Fin 3) : Pair :=
  if Hidden S c then (T (.coins A (pid, S.group c, toss, j))).elim 0 fun k => (Γ.D.nonce A k).getD 0 else 0
/-- The streams of the known groups hold what the core showed. -/
def Knows (S : Seats Γ) (pid toss : Hash) (j : ℕ) (kn : Known Γ) : Prop := ∀ c, ¬ Hidden S c →
  eval (view g w) (stream pid S c (.nonce toss j)) = (kn c).1 ∧ eval (view g w) (stream pid S c (.noise toss j)) = (kn c).2
/-- The stage of an attempt in the core. -/
def Staged (S : Seats Γ) (pid toss : Hash) (j : ℕ) (st : Core.Stage) : Prop := (¬ InPlan e pid j → st = .tossed) ∧
  ∀ a K v, ∀ t : Fin 64, e.plan (pid, a) = some (K, v) → t.val < K → j = a + t →
    (∀ c, Hidden S c → (T (.coins A (pid, S.group c, toss, j))).isSome) ∧ ((pid, j) ∉ e.placed → st = .complete (nonces A T S pid toss j) (v t))
/-- When a cell may have been read. -/
def Used : Cell Γ → Prop
  | .coins₀ pid .. | .noise₀ pid .. => (β.pools pid).isSome
  | .shf _ _ d _ | .num d _ => (β.live d).isSome
  | .coins _ y => InPlan e y.1 y.2.2.2
  | .noise y => (y.1, y.2.2.2) ∈ e.placed
  | _ => True
/-- The true coin of a list. -/
def coinOf (d : Hash) (l : Listed (Ask .three Γ)) : Fin 3 → Key := eval (view g w) (each 3 (halves l.pid l.more.S d))
structure Tied : Prop where
  key : σ.key = β.key.map (·.1) ∧ ∀ k, β.key = some k → k.2 = Core.vector (M := model Γ) A x k.1
  count : σ.attempts.length = β.tosses
  tossed : ∀ pid P j, β.pools pid = some P → j < P.J →
    ∃ h kn st, σ.attempts[β.base pid + j]? = some (⟨P.S, h⟩, kn, st) ∧ Knows g w P.S pid P.toss j kn ∧ Staged A e T P.S pid P.toss j st
  read : ∀ z, T z ≠ none → Used β e z
  inPlan : ∀ y ∈ e.placed, InPlan e y.1 y.2
  placed : ∀ mu ∈ σ.placed, Signed β mu
  sound : ∀ i pid a K y P, β.sent (i, pid, a) = some (K, y) → β.seat i pid = some P → ∀ t < K, ∀ c, c ≠ P.p + 1 → ¬ Hidden P.S c →
    (eval (view g w) (drawn A pid P.S P.toss (a + t) c).run).isSome
  coined : ∀ i d c l P, e.coined (i, d) = some c → β.at i d = some (l, P) → update c (P.p + 1) 0 = eval (view g w) (own P.p (halves l.pid P.S d))
  picked : ∀ i d l k, β.lists (i, d) = some l → β.key = some k → ∀ y ∈ β.stages (i, d), ∀ z ∈ y.st.places,
    eval (view g w) (pick A k.2 d l y.coin z.1).run = some z.2
  passed : ∀ i d l k y (n : ℕ), β.lists (i, d) = some l → β.key = some k → β.live d = some y → y[n]? = some true →
    ∃ z pk kd kn, eval (view g w) (pick A k.2 d l (coinOf g w d l) n).run = some (z, pk) ∧
      σ.attempts[β.base z.pid + z.j]? = some (kd, kn, .passed ((∑ c, nonces A T l.more.S z.pid z.toss z.j c).1 + scale pk.c x.1))
end
variable {g : Table Γ} {A : Mat} {x : Pair} {β β' : Books Γ} {e e' : Extra Γ} {w w' : Written Γ} {T : Lazy Γ} {σ : CoreState Γ}

/-- The results of one call on both sides. -/
def Goal (g : Table Γ) (A : Mat) (x : Pair) (y : (Both Γ α × Written Γ) × Lazy Γ) (y' : With Γ α × CoreState Γ) : Prop :=
  ¬ y.1.1.2.2.Fine ∨ y'.1 = (y.1.1.1, y.1.1.2.1, y.1.2) ∧ Tied g A x y.1.1.2.1 y.1.1.2.2 y.1.2 y.2 y'.2
/-- **One call.** -/
def Tie (op : Op Γ) : Prop := ∀ g (a : Rho × Mat) x β e w T σ, Tidy (direct 3) β e → Tied g a.2 x β e w T σ → Allowed β e 3 op →
  Le (lsem g a.2 (step (direct 3) a (some x) op β e) w T) (rsem g a.2 x (Front.answer a op (β, w)) σ) (Goal g a.2 x)
theorem goal_odd {y : α} {y'} : Goal g A x (((y, β, { e with odd := True }), w), T) y' := .inl fun h => h.1 trivial
theorem le_odd {y : α} {ν} : Le (lsem g A (oddly β e y) w T) ν (Goal g A x) := Le.all fun a h _ => by
  rw [show a = _ from (PMF.mem_support_pure_iff _ _).1 h]; exact goal_odd

/-- A call that leaves alone what the relation reads. -/
theorem Tied.same (h : Tied g A x β e w T σ) (k : β'.key = β.key) (t : β'.tosses = β.tosses) (p : β'.pools = β.pools) (b : β'.base = β.base) (lv : β'.live = β.live)
    (l : β'.lists = β.lists) (s : β'.sent = β.sent) (st : β'.stages = β.stages) (pl : e'.plan = e.plan) (pc : e'.placed = e.placed) (c : e'.coined = e.coined) :
    Tied g A x β' e' w T σ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ := β; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ := β'
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ := e; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ := e'
  cases k; cases t; cases p; cases b; cases lv; cases l; cases s; cases st; cases pl; cases pc; cases c
  exact ⟨h.1, h.2, h.3, fun z n => by have := h.4 z n; cases z <;> exact this, h.5, h.6, h.7, h.8, h.9, h.10⟩

/-! ## Writes at points that are not settled -/
theorem view_settled (k : ∀ z, Settled β (pt z) → w' z = w z) {z : Ora .three Γ} (s : Settled β z) : view g w' z = view g w z := by
  by_cases h : Overt z
  · rw [← view_overt g w h, ← view_overt g w' h]
    rcases z with y | z | z
    exacts [rfl, by simp only [seenPub, pub, k z s], rfl]
  · rcases not_overt h with ⟨k, pid, G, x, rfl, n⟩ | ⟨G, pid, rfl, n⟩
    · rw [view, view, seen, seen, look_stream 0 w _ n, look_stream 0 w' _ n]
    · rw [view, view, seen, seen, look_pool 0 w _ n, look_pool 0 w' _ n]
theorem eval_settled (k : ∀ z, Settled β (pt z) → w' z = w z) {p : Three.Code Γ α} (s : Only (Settled β) p) : eval (view g w') p = eval (view g w) p :=
  s.eval_congr fun _ => view_settled k
theorem only_pick {U : Ora .three Γ → Prop} {Y : Type} {t d} {l : Listed Y} {coin n} (h : ∀ y, U (.inl y)) (h' : U (pt (.shift coin d n))) :
    Only U (pick A t d l coin n).run :=
  only_optionBind trivial fun _ => only_optionBind (only_H h') fun _ => only_optionBind (only_steer h _ _ _ _ _ _ _) fun _ => trivial
theorem settled_halves {pid S d c} : Only (Settled β) (halves pid S d c) := only_halves fun _ => ⟨trivial, fun _ => trivial⟩
theorem coinOf_settled (k : ∀ z, Settled β (pt z) → w' z = w z) (d l) : coinOf g w' d l = coinOf g w d l := eval_settled k (only_each fun _ => settled_halves)
theorem seat_pool {i pid P} (h : β.seat i pid = some P) : ∃ P', β.pools pid = some P' ∧ P = { P' with p := P.p } := by
  obtain ⟨P', e, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨P', e, rfl⟩
theorem Tied.rewrite (t : Tidy (direct 3) β e) (h : Tied g A x β e w T σ) (k : ∀ z, Settled β (pt z) → w' z = w z) : Tied g A x β e w' T σ := by
  refine ⟨h.1, h.2, fun pid P j hP hj => ?_, h.4, h.5, h.6, fun i pid a K y P hs hP t' ht c hc hh => ?_, fun i d c l P hc ha => ?_,
    fun i d l k' hl hk y hy z hz => ?_, fun i d l k' y n hl hk hy hn => ?_⟩
  · obtain ⟨s, kn, st, a, b, c⟩ := h.tossed pid P j hP hj
    have p : (β.pools pid).isSome := by rw [hP]; rfl
    exact ⟨s, kn, st, a, fun c n => ⟨(eval_settled k (only_stream (x := .nonce P.toss j) ⟨trivial, fun _ => p⟩)).trans (b c n).1,
      (eval_settled k (only_stream (x := .noise P.toss j) ⟨trivial, fun _ => p⟩)).trans (b c n).2⟩, c⟩
  · obtain ⟨P', e', -⟩ := seat_pool hP
    have p : (β.pools pid).isSome := by rw [e']; rfl
    rw [eval_settled k (only_drawn ⟨trivial, fun _ => p⟩ ⟨trivial, fun _ => p⟩)]; exact h.sound i pid a K y P hs hP t' ht c hc hh
  · rw [eval_settled k (only_own fun _ _ => settled_halves)]; exact h.coined i d c l P hc ha
  · obtain ⟨n, hn⟩ := List.getElem?_of_mem hy
    have lv := t.lists.coined i d (by rw [(t.lists.stage i d l n y hl hn).2.2.2.2.1]; rfl)
    rw [eval_settled k (only_pick (fun _ => trivial) lv)]; exact h.picked i d l k' hl hk y hy z hz
  · rw [coinOf_settled k, eval_settled k (only_pick (fun _ => trivial) (show (β.live d).isSome by rw [hy]; rfl))]
    exact h.passed i d l k' y n hl hk hy hn
theorem put_of_not_mem {l : Entries Γ} {z : Point .three Γ} (h : ∀ y ∈ l, y.1 ≠ z) : put w l z = w z := by
  induction l with
  | nil => rfl
  | cons y l ih => exact (update_of_ne (h y (by simp)).symm ..).trans (ih fun y' m => h y' (by simp [m]))
theorem put_settled {l : Entries Γ} (h : ∀ y ∈ l, ¬ Settled β (pt y.1)) (z) (s : Settled β (pt z)) : put w l z = w z :=
  put_of_not_mem fun y m e => h y m (e ▸ s)
end Ogive.Three.Proof.CoreTie
