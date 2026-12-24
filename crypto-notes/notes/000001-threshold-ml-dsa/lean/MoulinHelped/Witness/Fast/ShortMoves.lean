import Moulin.Proof.Chain.WitPath
import MoulinHelped.Proof.Fast.TidyPieces
import MoulinHelped.Witness.Fast.ShortStep
open Common.Hop Shared.Gauss MoulinMajority
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles)

theorem noDraw_digest' (k : PK) (m : Bytes) : NoDraw (digest hash k m) := by
  unfold digest
  exact noDraw_bind (noDraw_call _) fun _ =>
    noDraw_bind (noDraw_call _) fun _ => noDraw_pure _
def muOf (p : ReadyBatch) (m : Bytes) : Bytes := Hop.eval g (digest hash (p.key.pk p.A) m)
theorem serve_spend' (s : State G) (a : OnlineRun G) (key : KeyInfo) (A : Mat) (m : Bytes) :
    fixed g (s.serve a (.spend key A m)) =
      PMF.pure (Hop.eval g (digest hash (key.pk A) m), { s with sessions := (key.keyNo, a.transcript, m,
        Hop.eval g (digest hash (key.pk A) m)) :: s.sessions }) := by
  simp only [State.serve, fixed_map, fixed_eval g (noDraw_digest' _ _), PMF.pure_map]

def shortRun (a : OnlineRun G) (ts : List ℕ) (msg : Bytes) : OnlineRun G :=
  ⟨a.party, ⟨a.transcript.task, { request := (ts, msg), fast := true } :: a.transcript.past⟩, a.own, [], none, none⟩
def opened (s : State G) (c : ℕ) (a : OnlineRun G) (pool : ReadyBatch) (ts : List ℕ) (msg : Bytes) : State G :=
  let left : ReadyBatch := { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }
  { s with
    attemptsSpent := s.attemptsSpent + if a.transcript.task.IsSpender a.party then ts.length else 0
    runs := s.runs.set c { a with result := some (some left) } ++ [shortRun a ts msg]
    sessions := (pool.key.keyNo, (shortRun a ts msg).transcript, msg, muOf g pool msg) :: s.sessions }
def afterW (t : Task G) (i : Party G) (pool : ReadyBatch) (ts : List ℕ) (mu : Bytes) : Broadcast G → (Party G → Vals) → PostCommit G Unit :=
  fun r _ => shortGv t i pool ts mu r.sum

theorem brief_open (s : State G) (c : ℕ) (a : OnlineRun G) (hc : s.runs[c]? = some a) (pool : ReadyBatch)
    (hk : a.result = some (some pool)) (ts : List ℕ) (msg : Bytes) (x : Vals)
    (hts : ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, pool.image τ ≠ none) ∧
      s.attemptsSpent + (if a.transcript.task.IsSpender a.party then ts.length else 0) ≤ G.maxAttempts ∧ a.party ∈ a.transcript.task.signers) :
    let f := sentW (G := G) pool.A ts (pool.on ts); let o := opened g s c a pool ts msg
    ((.sent { sum := f.shown (formedAt o (shortRun a ts msg) f x) } : Response G),
      briefed o s.runs.length (shortRun a ts msg) f (afterW a.transcript.task a.party pool ts (muOf g pool msg)) x) ∈
      (fixed g (State.answer realHooks (.fastSign c ts msg x) s)).support := by
  intro f o
  have hlt : c < s.runs.length := by rcases List.getElem?_eq_some_iff.1 hc with ⟨h, -⟩; exact h
  have h0 : o.runs[s.runs.length]? = some (shortRun a ts msg) := by
    simp [o, opened, List.length_set]
  simp only [State.answer, hc, hk]
  rw [if_pos hts, short_eq]
  simp only [State.fastSettle, List.getElem?_append_right, List.length_set, le_refl, Nat.sub_self, List.getElem?_cons_zero,
    Option.elim_some, realHooks, id]
  rw [fixed_bind, serve_spend' g, PMF.pure_bind]
  exact brief_fly g o s.runs.length (shortRun a ts msg) h0 f _ x trivial

def heard (s : State G) (c : ℕ) (a : OnlineRun G) (r : Broadcast G) : State G :=
  { s with runs := s.runs.set c { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }, fast := { s.fast with waits := s.fast.waits.filter (·.1 ≠ c) } }
def heardRun (a : OnlineRun G) (r : Broadcast G) : OnlineRun G := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }

theorem heard_at (s : State G) (c : ℕ) (a : OnlineRun G) (hc : s.runs[c]? = some a) (r : Broadcast G) :
    (heard s c a r).runs[c]? = some (heardRun a r) := by
  have hlt : c < s.runs.length := by rcases List.getElem?_eq_some_iff.1 hc with ⟨h, -⟩; exact h
  simp [heard, heardRun, List.getElem?_set_self hlt]

theorem onward_eq (s : State G) (c : ℕ) (a : OnlineRun G) (hc : s.runs[c]? = some a)
    (k : Broadcast G → (Party G → Vals) → PostCommit G Unit) (hk : s.fast.waits.lookup c = some k) (r : Broadcast G) (x : Vals) :
    fixed g (State.answer realHooks (.fastNext c r x) s) = fixed g (State.fastSettle realHooks c x (k r 0) (heard s c a r)) := by
  simp only [State.answer, hc, hk]
  rfl

def pickAt (r : Row) (A : Mat) (mu : Bytes) (wt : ℕ → Option Digits) : ℕ → Option Pick := fun τ =>
  if h : τ < 32 then Hop.eval g (each 32 fun τ => (wt τ).elim (pure none) (pickOffset r hash A mu)) ⟨τ, h⟩ else none
def chOf (pick : ℕ → Option Pick) : ℕ → Option Chal := fun τ => (pick τ).map (·.c)

theorem hash_eq' : hash = Chain.H := rfl
section
attribute [local irreducible] least sampleInBall first points each
theorem steer_const (hH : ∀ y, g (Box.Ora.h y) = Chain.full) (r : Row) (A : Mat) (mu : Bytes) (wt : Digits) :
    Hop.eval g (pickOffset r hash A mu wt) = some ⟨least r A wt 0, take 48 Chain.full, 0⟩ := by
  have a : Hop.eval g (each 16 fun j => take 48 <$> hash (points r A mu wt j)) = fun _ => take 48 Chain.full := by
    rw [eval_each]; funext j; rw [eval_map]; exact congrArg (take 48) (hH _)
  have b : Hop.eval g (each 16 fun _ => sampleInBall <$> hash (take 48 Chain.full)) = fun _ => 0 := by
    rw [eval_each]; funext j; rw [eval_map]; exact (congrArg sampleInBall (hH _)).trans Chain.ball_full
  rw [pickOffset, eval_bind, a, eval_bind, b, eval_pure, Chain.first_zero]; rfl
end
attribute [local irreducible] pickOffset least
theorem noDraw_steer' (r : Row) (A : Mat) (mu : Bytes) (wt : Digits) : NoDraw (pickOffset r hash A mu wt) := by
  rw [hash_eq']; exact Chain.noDraw_steer r A mu wt

theorem brief_picks (s : State G) (c : ℕ) (a : OnlineRun G) (hc : s.runs[c]? = some a) (r : Row) (A : Mat) (mu : Bytes)
    (wt : ℕ → Option Digits) (k : (ℕ → Option Pick) → PostCommit G Unit) (x : Vals) :
    fixed g (State.fastSettle realHooks c x (.ask (.offsets r A mu wt) k) s) = fixed g (State.fastSettle realHooks c x (k (pickAt g r A mu wt)) s) := by
  simp only [State.fastSettle, hc, Option.elim_some, realHooks, id]
  rw [fixed_bind]
  simp only [State.serve]
  have nd : NoDraw (each 32 fun τ : Fin 32 => (wt τ).elim (pure none) (pickOffset r hash A mu)) :=
    noDraw_each fun τ => by
      cases wt τ with
      | none => exact noDraw_pure _
      | some w => exact show NoDraw (pickOffset r hash A mu w) from noDraw_steer' r A mu w
  rw [fixed_map, fixed_eval g nd, PMF.pure_map, PMF.pure_bind]
  rfl

theorem pickAt_some (hH : ∀ y, g (Box.Ora.h y) = Chain.full) (r : Row) (A : Mat) (mu : Bytes) (p : ReadyBatch) (ts : List ℕ)
    (w : Vals) {τ : ℕ} (hτ : τ ∈ ts) (h32 : τ < 32) : chOf (pickAt g r A mu (tildes p ts w)) τ ≠ none := by
  have ht : tildes p ts w τ ≠ none := by
    simp only [tildes, ne_eq, Option.map_eq_none_iff, List.idxOf?_eq_none_iff, not_not]; exact hτ
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 ht
  simp only [chOf, pickAt, dif_pos h32, eval_each, hd, Option.elim, steer_const g hH, Option.map_some, ne_eq,
    reduceCtorEq, not_false_eq_true]

theorem onward_gv (s : State G) (c : ℕ) (a : OnlineRun G) (hc : s.runs[c]? = some a) (t : Task G) (i : Party G) (pool : ReadyBatch)
    (ts : List ℕ) (mu : Bytes) (hk : s.fast.waits.lookup c = some (afterW t i pool ts mu)) (r : Broadcast G) (x : Vals)
    (hH : ∀ y, g (Box.Ora.h y) = Chain.full) (hts : ∃ τ ∈ ts, τ < 32) :
    let ch := chOf (pickAt g t.row pool.A mu (tildes pool ts r.sum)); let live := ts.filter (ch · ≠ none)
    let f := sentGv t pool.maskedKey ch ts live r.sum; let h := heard s c a r
    ((.sent { sum := f.shown (formedAt h (heardRun a r) f x) } : Response G),
      briefed h c (heardRun a r) f (fun r' _ => shortAcc t i ch live r'.sum) x) ∈
      (fixed g (State.answer realHooks (.fastNext c r x) s)).support := by
  intro ch live f h
  rw [onward_eq g s c a hc _ hk r x]
  show _ ∈ (fixed g (State.fastSettle realHooks c x (shortGv t i pool ts mu r.sum) h)).support
  unfold shortGv
  rw [brief_picks g h c (heardRun a r) (heard_at s c a hc r)]
  obtain ⟨τ, hτ, h32⟩ := hts
  have hl : (ts.filter fun τ => (pickAt g t.row pool.A mu (tildes pool ts r.sum) τ).map (·.c) ≠ none) ≠ [] :=
    List.ne_nil_of_mem (List.mem_filter.2 ⟨hτ, decide_eq_true (pickAt_some g hH t.row pool.A mu pool ts r.sum hτ h32)⟩)
  rw [if_pos hl]
  exact brief_fly g h c (heardRun a r) (heard_at s c a hc r) f _ x trivial

theorem onward_acc (s : State G) (c : ℕ) (a : OnlineRun G) (hc : s.runs[c]? = some a) (t : Task G) (i : Party G)
    (ch : ℕ → Option Chal) (live : List ℕ) (hk : s.fast.waits.lookup c = some (fun r' _ => shortAcc t i ch live r'.sum))
    (r : Broadcast G) (x : Vals) :
    let f := sentAcc t i ch live r.sum; let h := heard s c a r
    ((.sent { sum := f.shown (formedAt h (heardRun a r) f x) } : Response G),
      briefed h c (heardRun a r) f (fun r' _ => shortShut t i ch live r.sum r'.sum) x) ∈
      (fixed g (State.answer realHooks (.fastNext c r x) s)).support := by
  intro f h
  rw [onward_eq g s c a hc _ hk r x]
  exact brief_fly g h c (heardRun a r) (heard_at s c a hc r) f _ x trivial

theorem onward_shut (s : State G) (c : ℕ) (a : OnlineRun G) (hc : s.runs[c]? = some a) (t : Task G) (i : Party G)
    (ch : ℕ → Option Chal) (live : List ℕ) (y : Vals)
    (hk : s.fast.waits.lookup c = some (fun r' _ => shortShut t i ch live y r'.sum)) (r : Broadcast G) (x : Vals)
    (hT : ∀ k, ownAt t i live k → (r.sum k).2 + ((heard s c a r).last (heardRun a r) k).2 = 0) :
    let f := sentShut t i ch live y r.sum; let h := heard s c a r
    ((.sent { sum := f.shown (formedAt h (heardRun a r) f x) } : Response G),
      briefed h c (heardRun a r) f (fun _ _ => .fail) x) ∈ (fixed g (State.answer realHooks (.fastNext c r x) s)).support := by
  intro f h
  rw [onward_eq g s c a hc _ hk r x]
  exact brief_fly g h c (heardRun a r) (heard_at s c a hc r) f _ x hT
end MoulinHelped.Fast.Witness
