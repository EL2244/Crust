import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreRel
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.Rounds
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Core.First
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
  Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinMajority.Sealed.OnBytes.Core (sendP begun second eval_begin eval_send via_each)
variable {g : Fix G} {i : Party G} {K : Keys G}

/-! ## Code that keeps a property of the service -/
/-- From each state with I, the code p gives v and a state with I and D, a step of R away. -/
def Goes (g : Fix G) (i : Party G) (I : Mid G → Prop) (R : Mid G → Mid G → Prop) (p : Acts G α) (v : α) (D : Mid G → Prop) : Prop :=
  ∀ s, I s → ∃ s', lefts g i p s = (v, s') ∧ I s' ∧ R s s' ∧ D s'
section Goes
variable {I : Mid G → Prop} {R : Mid G → Mid G → Prop} (rf : ∀ s, R s s) (tr : ∀ a b c, R a b → R b c → R a c)
theorem lefts_then {q : Acts G α} {s a s'} (f : α → Acts G β) (h : lefts g i q s = (a, s')) : lefts g i (q >>= f) s = lefts g i (f a) s' := by
  rw [lefts, runs_bind, show runs g true true true i q s = _ from h]
include rf in
theorem Goes.same {p : Acts G α} {v} (h : ∀ s, I s → lefts g i p s = (v, s)) : Goes g i I R p v fun _ => True := fun s u => ⟨s, h s u, u, rf s, trivial⟩
include tr in
theorem Goes.bind {p : Acts G α} {f : α → Acts G β} {a b D D'} (h : Goes g i I R p a D) (h' : Goes g i I R (f a) b D') (up : ∀ s s', D s → R s s' → D s') :
    Goes g i I R (p >>= f) b fun s => D s ∧ D' s := fun s u => by
  obtain ⟨s₁, e₁, u₁, r₁, d₁⟩ := h s u
  obtain ⟨s₂, e₂, u₂, r₂, d₂⟩ := h' s₁ u₁
  exact ⟨s₂, (lefts_then _ e₁).trans e₂, u₂, tr _ _ _ r₁ r₂, up _ _ d₁ r₂, d₂⟩
theorem Goes.imp {p : Acts G α} {v D D'} (h : Goes g i I R p v D) (u : ∀ s, D s → D' s) : Goes g i I R p v D' := fun s c =>
  let ⟨s', a, b, c, d⟩ := h s c; ⟨s', a, b, c, u _ d⟩
include rf tr
theorem Goes.each {n : ℕ} {f : Fin n → Acts G α} {v : Fin n → α} {D : Fin n → Mid G → Prop} (h : ∀ j, Goes g i I R (f j) (v j) (D j))
    (up : ∀ j s s', D j s → R s s' → D j s') : Goes g i I R (each n f) v fun s => ∀ j, D j s := by
  induction n with
  | zero => exact fun s u => ⟨s, Prod.ext (funext fun j => j.elim0) rfl, u, rf s, fun j => j.elim0⟩
  | succ n ih =>
    intro s u
    obtain ⟨s₁, e₁, u₁, r₁, d₁⟩ := h 0 s u
    obtain ⟨s₂, e₂, u₂, r₂, d₂⟩ := ih (fun j => h j.succ) (fun j => up j.succ) s₁ u₁
    refine ⟨s₂, ?_, u₂, tr _ _ _ r₁ r₂, fun j => by cases j using Fin.cases; exacts [up _ _ _ d₁ r₂, d₂ _]⟩
    simp only [Common.each, lefts, runs_bind, show runs g true true true i (f 0) s = _ from e₁, show runs g true true true i _ s₁ = _ from e₂, runs_pure]
    exact Prod.ext (funext fun j => by cases j using Fin.cases <;> rfl) rfl
theorem Goes.mapM {f : α → Acts G β} {v : α → β} (h : ∀ a, Goes g i I R (f a) (v a) fun _ => True) (l : List α) :
    Goes g i I R (l.mapM f) (l.map v) fun _ => True := by
  induction l with
  | nil => exact Goes.same rf fun _ _ => rfl
  | cons a l ih =>
    rw [List.mapM_cons]
    exact ((h a).bind tr (ih.bind tr (f := fun r => pure (v a :: r)) (Goes.same rf fun _ _ => rfl) fun _ _ _ _ => trivial) fun _ _ _ _ => trivial).imp fun _ _ => trivial
end Goes

/-! ## Keys -/
theorem pair_comm (i j : Party G) : pairOf i j = pairOf j i := by simp only [pairOf, min_comm, max_comm]
theorem pair_cases {j i' j' : Party G} (h : pairOf i j = pairOf i' j') : i = i' ∧ j = j' ∨ i = j' ∧ j = i' := by
  rcases le_total i j with u | u <;> rcases le_total i' j' with v | v <;> simp only [pairOf, u, v, min_eq_left, min_eq_right, max_eq_left, max_eq_right, Prod.mk.injEq] at h
  exacts [.inl h, .inr h, .inr h.symm, .inl h.symm]
theorem pair_inj {j k : Party G} (h : pairOf i j = pairOf i k) : j = k := (pair_cases h).elim (·.2) fun u => u.2.trans u.1
theorem keysOf_pair (κ : Ring G) (j : Party G) : (keysOf g K i κ).1 (pairOf i j) = keyAt g K i j (κ j) := by
  have : (if (pairOf i j).1 = i then (pairOf i j).2 else (pairOf i j).1) = j := by
    rcases le_total i j with u | u <;> simp only [pairOf, u, min_eq_left, min_eq_right, max_eq_left, max_eq_right, if_true]
    split_ifs with c; exacts [c.symm, rfl]
  simp only [keysOf, this]
theorem keyAt_eq (s : Mid G) (j h) : s.keyAt g i j h = keyAt g s.keys i j h := by cases h <;> rfl
theorem runAt_open (s : Mid G) {j : Party G} (hj : j ∈ G.corrupt) (h rid R) :
    s.runAt g i j h rid R = base g (.keyed (keyAt g s.keys i j h) (.run rid (rising h R (pairOf i j)))) := by
  rw [Mid.runAt, Mid.runKey, if_pos hj, eval_bind, ← keyAt_eq]; rfl
abbrev rk (g : Fix G) (K : Keys G) (i : Party G) (κ : Ring G) (rid : Dig) (j : Party G) : Dig := OnBytes.Core.runKey (narrow g) (keysOf g K i κ) i j rid

/-! ## The start of a batch -/
section Batch
variable (K i) (κ : Ring G) (rid th : Dig)
/-- The identifier and the hash served no key run, and each name read under the identifier is that of κ. -/
def Clear (s : Mid G) : Prop := s.keys = K ∧ (rid, true) ∉ s.kinds ∧ (th, true) ∉ s.kinds ∧ ∀ j h, s.names.lookup (rid, pairOf i j) = some h → h = κ j
def Noted (s s' : Mid G) : Prop := ∃ ks ns, s' = { s with kinds := ks ++ s.kinds, names := s.names ++ ns } ∧
  (∀ y ∈ ks, y = (rid, false) ∨ y = (th, false)) ∧ ∀ y ∈ ns, ∃ j, y = ((rid, pairOf i j), κ j)
variable {K i κ rid th}
theorem Noted.refl (s : Mid G) : Noted i κ rid th s s := ⟨[], [], by simp, nofun, nofun⟩
theorem Noted.trans (a b c : Mid G) (h : Noted i κ rid th a b) (h' : Noted i κ rid th b c) : Noted i κ rid th a c := by
  obtain ⟨ks, ns, rfl, u, v⟩ := h
  obtain ⟨ks', ns', rfl, u', v'⟩ := h'
  exact ⟨ks' ++ ks, ns ++ ns', by simp, fun y m => (List.mem_append.1 m).elim (u' y) (u y), fun y m => (List.mem_append.1 m).elim (v y) (v' y)⟩
theorem goes_key (hi : i ∉ G.corrupt) (nw : κ.new = ∅) (j : Party G) :
    Goes g i (Clear i K κ rid th) (Noted i κ rid th) (wish (.old κ (.runKey j rid))) (rk g K i κ rid j) fun _ => True := by
  rintro s ⟨rfl, a, b, c⟩
  have look : (s.named i κ j rid).names.lookup (rid, pairOf i j) = some (κ j) := by
    show (s.names ++ _).lookup _ = _
    rw [List.lookup_append]
    rcases e : s.names.lookup (rid, pairOf i j) with _ | h
    · simp
    · rw [c j h e]; rfl
  refine ⟨s.named i κ j rid, ?_, ⟨rfl, by simpa [Mid.named, Mid.note] using a, by simpa [Mid.named, Mid.note] using b, fun k h e => ?_⟩,
    ⟨[(rid, false)], [_], rfl, fun y m => .inl (List.mem_singleton.1 m), fun y m => ⟨j, List.mem_singleton.1 m⟩⟩, trivial⟩
  · rw [lefts, runs_wish, does_runKey, if_neg (fun u => u.2.elim a (· nw))]
    refine Prod.ext ?_ rfl
    by_cases hj : j ∈ G.corrupt
    · dsimp only; rw [if_neg (fun u => u.2.1 hj), runAt_open s hj, nw, rising_empty (h' := none), rk, OnBytes.Core.runKey, if_pos (.inr hj), keysOf_pair]; rfl
    · dsimp only; rw [if_pos ⟨rfl, hj, look⟩, rk, OnBytes.Core.runKey, if_neg (by simp [hi, hj])]; rfl
  · replace e : (s.names ++ [((rid, pairOf i j), κ j)]).lookup (rid, pairOf i k) = some h := e
    rw [List.lookup_append] at e
    rcases e' : s.names.lookup (rid, pairOf i k) with _ | h'
    · rw [e'] at e
      by_cases q : pairOf i k = pairOf i j
      · cases pair_inj q; simpa using e.symm
      · simp [List.lookup_cons, beq_false_of_ne (a := (rid, pairOf i k)) (b := (rid, pairOf i j)) (by simpa using q)] at e
    · rw [e'] at e; cases e; exact c k _ e'
theorem goes_seeds (u : Source) : Goes g i (Clear i K κ rid th) (Noted i κ rid th) (wish (.old κ (.seeds u th))) (cellAt g (.seeds i u th)) fun _ => True := by
  rintro s ⟨e, a, b, c⟩
  refine ⟨s.note th false, ?_, ⟨e, by simpa [Mid.note] using a, by simpa [Mid.note] using b, c⟩,
    ⟨[(th, false)], [], by simp [Mid.note], fun y m => .inr (List.mem_singleton.1 m), nofun⟩, trivial⟩
  rw [lefts, runs_wish, does_seeds, if_neg fun u => b u.2]
end Batch
theorem second_deal (t : Task G) (i : Party G) : ∃ b k, second t i = .send { body := b } k := by
  unfold OnBytes.Core.second Plan.party
  split_ifs <;> exact ⟨_, _, rfl⟩
/-- The answer and the memory after the reply to round 1, on the streams σ. -/
def opened (σ : Streams G) (t : Task G) (i : Party G) : Out G × Memory G :=
  ((sendP (fun _ _ => 0) (begun σ t i) (second t i)).1, { batch := some (sendP (fun _ _ => 0) (begun σ t i) (second t i)).2 })
theorem dealt_eval {o σ τ ok} (t : Task G) : Hop.eval (answers o σ τ ok) (dealt i t) = opened σ t i := by
  obtain ⟨b, k, e⟩ := second_deal t i
  unfold dealt opened
  simp only [eval_bind, eval_each, eval_call, eval_pure, answers, eval_send]
  show ((sendP τ (begun σ t i) (OnBytes.Core.second t i)).1, ({ batch := some (sendP τ (begun σ t i) (OnBytes.Core.second t i)).2 } : Memory G)) = _
  rw [e]; rfl
/-- Round 2 carries no tag. -/
theorem send_plain {Q : Type} {R : Q → Type} (r : (x : Need G) → Prog Q R x.Ans) (σ : Streams G) (t : Task G) :
    (send t false (begun σ t i) (second t i)).via r = pure (sendP (fun _ _ => 0) (begun σ t i) (second t i)) := by
  obtain ⟨b, k, e⟩ := second_deal t i
  rw [e]; rfl
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Core.First
