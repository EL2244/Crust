import Nunatak.Whole.Kmac.Proof.Keys
/-! # The keys that the solvers of key generation's byte game meet

The links read the pair key at the party's own name of the run, from the round in which it forms that name. So the counts of keys
are those of the game with the ideal link. -/
noncomputable section
namespace Nunatak.Whole.Bytes.Kmac
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
open Nunatak.Engine.Keygen.Hybrids hiding isStart
open Nunatak.Engine.Keygen.Wire (Code Link linkHost linkAt receive send deliver travel headsFrom bodyOf)
open Nunatak.Whole.Kmac
variable {G : FieldQ} {κ : Keygen.Kem} {Yb : Type} {L : ℕ} [Fintype Yb] [Nonempty Yb] (D : Code G L) (nm : Str64 → Bytes → Str64)
  (Mac : Str32 → Bytes → Keygen.Wire.Tag) (F : Str32 → Name → (Yb × Link L) × KRec G) (c : Party) (expandA : Rho → Mat)

omit [Fintype Yb] [Nonempty Yb] in
/-- The call starts a run. -/
def starts (x : Keygen.Call G κ ⊕ Keygen.Wire.Ask G κ Yb) : Bool := x matches .inr (.start _)
section Links
variable {H : Type} {U : Set H} {m : Mode G κ (Yb × Link L) (H × Name) fun _ => (Yb × Link L) × KRec G}
  {r : Keygen.Run G κ (Yb × Link L)} {i : Party} (h : ∀ rd j w x T, Only handle U (linkHost Mac F c m .byRecord r i rd j w x T))
include h
theorem only_receive (bad honest xs) : Only handle U (receive D nm Mac F c m .byRecord r i bad honest xs) := by
  unfold receive
  dsimp only
  split
  exacts [.pure _, (Only.serve (h _ _ _) _ _).bind fun _ => (Only.serve (h _ _ _) _ _).bind fun _ => .pure _]
theorem only_send (rd out) : Only handle U (send D nm Mac F c m .byRecord r i rd out) :=
  (Only.serve (h _ _ _) _ _).bind fun _ => (Only.serve (h _ _ _) _ _).bind fun _ => .pure _
omit h
theorem leaves_receive (bad honest xs) : Leaves (fun y => y.2.party = r.party) (receive D nm Mac F c m .byRecord r i bad honest xs) := by
  unfold receive
  dsimp only
  split
  exacts [rfl, leaves_seq _ fun _ => leaves_seq _ fun _ => rfl]
theorem leaves_send (rd out) : Leaves (fun y => y.2.party = r.party) (send D nm Mac F c m .byRecord r i rd out) :=
  leaves_seq _ fun _ => leaves_seq _ fun _ => rfl
theorem silent_send (rd) {out : Outbox G κ} (e : ∀ j, bodyOf (out j) = none) :
    Only handle U (send D nm Mac F c m .byRecord r i rd out) := by
  have t (j) : ∃ y, travel D nm (r.party i).sid (out j) = pure y := by
    have := e j
    unfold travel
    split
    · rename_i e'; rw [e'] at this; exact nomatch this
    · exact ⟨_, rfl⟩
  unfold send
  obtain ⟨_, a⟩ := t c
  obtain ⟨_, b⟩ := t (third i c)
  simp only [a, b]
  exact .pure _
end Links

/-! ## Under the shared secrets -/
theorem link_shared (k r i rd j w x T) : Only handle {k} (linkHost Mac F c (modeS (κ := κ) k) .byRecord r i rd j w x T) := by
  cases x <;> simp only [linkHost, ite_self, linkAt]
  · split <;> exact .pure _
  · split <;> exact .pure _
  · exact .serve (answer_shared F c k r i) _ _
theorem host_shared {n : ℕ} (x rs s m) (hm : (starts x).toNat ≤ m) (h : Runs₁ n m rs s) :
    Uses handle (Keygen.Wire.host D nm Mac F c expandA (modeS (κ := κ)) (fun _ => .byRecord) x rs) s
      fun r => Runs₁ n (m - (starts x).toNat) r.2 := by
  rcases x with x | roles | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · exact Whole.Kmac.host_shared F c expandA (.inl x) rs s m hm h
  · exact Whole.Kmac.host_shared F c expandA (.inr (.start roles)) rs s m hm h
  · simp only [Keygen.Wire.host]
    split
    · exact h
    rename_i r e
    split
    · exact h
    refine Uses.map _ (Uses.mono ((?_ : Only handle {k} _) s) fun _ _ l => h.set e _ l)
    refine (only_receive D nm Mac F c (link_shared Mac F c k r i) _ _ _).bind fun ⟨ib, r'⟩ => Only.bind ?_ fun ⟨o, r''⟩ => ?_
    · cases ib
      exacts [.pure _, (Only.serve (answer_shared F c k r' i) _ _).map _]
    · cases o
      exacts [.pure _, (only_send D nm Mac F c (link_shared Mac F c k _ i) _ _).map _]
  · exact h
  · exact Uses.map _ (Whole.Kmac.host_shared F c expandA (.inr (.batch k i p x)) rs s m hm h)
  · exact h

/-! ## Under the pair keys -/
theorem link_pair (k) (r : Keygen.Run G κ (Yb × Link L)) (i rd j w x T) :
    Only handle {(k, (r.party i).sid)} (linkHost Mac F c (modeP k) .byRecord r i rd j w x T) := by
  cases x <;> simp only [linkHost, ite_self, linkAt]
  · split
    exacts [((vals_pair F k _ _ _ _).map _).map _, .pure _]
  · split
    exacts [((vals_pair F k _ _ _ _).map _).map _, .pure _]
  · rename_i b
    have par : (headsFrom ((r.party i).keep rd j b) rd j).run = _ :=
      Keygen.Wire.par_headsFrom (K := (r.party i).keys) (st := (r.party i).keep rd j b) ⟨rfl, rfl⟩ rd j
    rw [par, serve_map, serve_via]
    exact (Only.serve (late_pair F c k r i _ _) _ _).map _
theorem deliver_pair (k) (r : Keygen.Run G κ (Yb × Link L)) (i bad honest xs s) {y} (live : ¬ (r.party i).stopped)
    (hy : Holding (r.party i) y) : Uses handle (deliver D nm Mac F c expandA (modeP k) .byRecord r i bad honest xs) s fun z t =>
      ∃ x, Moves k (r.party i) (z.2.party i) s t x ∧ ∀ j ≠ i, z.2.party j = r.party j := by
  have rcv : Uses handle (receive D nm Mac F c (modeP k) .byRecord r i bad honest xs) s fun z t =>
      (t ⊆ s ∪ {(k, (r.party i).sid)} ∧ ((r.party i).stage ≤ 2 → t ⊆ s)) ∧ z.2.party = r.party := by
    refine Uses.leaves ?_ (leaves_receive D nm Mac F c bad honest xs)
    by_cases l : (r.party i).stage ≤ 2
    · unfold receive; rw [if_pos l]; exact ⟨Set.subset_union_left, fun _ => le_rfl⟩
    · exact (only_receive D nm Mac F c (link_pair Mac F c k r i) _ _ _ s).mono fun _ _ e => ⟨e, fun l' => absurd l' l⟩
  refine rcv.bind fun ⟨ib, r'⟩ t ⟨⟨l₁, l₂⟩, e⟩ => ?_
  dsimp only at e
  have step : Uses handle (ib.elim (pure (none, r')) (runStep F c expandA (modeP k) r' i fun _ => none)) t fun o u =>
      o.2.party = r.party ∧ (∀ a, o.1 = some a → Sound.Frame (r.party i) a.2 ∧ Keygen.Wire.Sendable a) ∧
        ∃ x, Stepped k (r.party i) s x o.1 u := by
    rcases ib with _ | ib
    · exact ⟨e, nofun, _, l₁, fun l => l₂ (by omega), fun _ => rfl, nofun⟩
    refine (runStep_pair F c expandA k r' i ib t).mono fun o u ⟨a, b, x, z₁, z₂, z₃, z₄⟩ => ?_
    rw [e] at a b z₂ z₃ z₄
    refine ⟨a, b, x, z₁.trans (Set.union_subset ?_ Set.subset_union_right), fun l => (z₂ l).trans (l₂ (by omega)), z₃, z₄⟩
    by_cases l : (r.party i).stage ≤ 2
    exacts [(l₂ l).trans Set.subset_union_left, z₃ (by omega) ▸ l₁]
  refine step.bind fun ⟨o, r''⟩ u ⟨a, b, x, z⟩ => ?_
  rcases o with _ | o
  · exact ⟨x, z.moves nofun a live hy (r.party i).stage⟩
  obtain ⟨fr, sd⟩ := b o rfl
  have at_i : (r''.after i (r.party i).stage (some o)).party i = o.2 := update_self ..
  have snd : Uses handle (send D nm Mac F c (modeP k) .byRecord (r''.after i (r.party i).stage (some o)) i (r.party i).stage o.1) u
      fun _ v => Stepped k (r.party i) s x (some o) v := by
    obtain ⟨z₁, z₂, z₃, z₄⟩ := z
    rcases sd with sd | sd
    · have l : 2 ≤ (r.party i).stage := by have := fr.2.1; omega
      refine (only_send D nm Mac F c (link_pair Mac F c k _ i) _ _ u).mono fun _ v e' => ⟨?_, by omega, z₃, z₄⟩
      rw [at_i, (z₄ o rfl).2 l] at e'
      exact e'.trans (Set.union_subset z₁ Set.subset_union_right)
    · refine (silent_send D nm Mac F c (U := ∅) _ sd u).mono fun _ v e' => ?_
      rw [Set.union_empty] at e'
      exact ⟨e'.trans z₁, fun l => e'.trans (z₂ l), z₃, z₄⟩
  refine Uses.map _ ((snd.leaves (leaves_send D nm Mac F c _ _)).mono fun w v ⟨z', e'⟩ => ⟨x, ?_⟩)
  dsimp only
  rw [e']
  exact z'.moves (by rintro _ ⟨⟩; exact fr) a live hy _
theorem host_pair {n : ℕ} (x rs s m) (hm : (starts x).toNat ≤ m) (h : Runs₂ c n m rs s) :
    Uses handle (Keygen.Wire.host D nm Mac F c expandA (modeP (κ := κ)) (fun _ => .byRecord) x rs) s
      fun r => Runs₂ c n (m - (starts x).toNat) r.2 := by
  rcases x with x | roles | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · exact Whole.Kmac.host_pair F c expandA (.inl x) rs s m hm h
  · exact Whole.Kmac.host_pair F c expandA (.inr (.start roles)) rs s m hm h
  · simp only [Keygen.Wire.host]
    split
    · exact h
    rename_i r e
    split
    · exact h
    rename_i live
    obtain ⟨y, hy⟩ := h.holding e i
    exact Uses.map _ ((deliver_pair D nm Mac F c expandA k r i bad honest xs s (fun a => live (.inr (.inl a))) hy).mono
      fun _ _ ⟨_, z⟩ => h.set e (fun a => live (.inl a)) z)
  · exact h
  · exact Uses.map _ (Whole.Kmac.host_pair F c expandA (.inr (.batch k i p x)) rs s m hm h)
  · exact h

variable {A : Keygen.Wire.Adversary G κ Yb} {n : ℕ} (hA : A.Calls starts n)
include hA
theorem spans_shared : Spans handle n (Keygen.Wire.toPrfShared D nm Mac F c expandA A) ∅ :=
  spans_solver (Spans.map (((Uses.serve (host_shared D nm Mac F c expandA (n := n)) hA (u := []) ⟨by simp, fun _ h => h.elim⟩)).mono
    fun _ _ ⟨_, h⟩ => h.few) _) (fun _ => rfl) fun _ => rfl
theorem spans_pair : Spans handle (2 * n) (Keygen.Wire.toPrfPair D nm Mac F c expandA A) ∅ :=
  spans_solver (Spans.map (((Uses.serve (host_pair D nm Mac F c expandA (n := n)) hA (u := [])
    ⟨by simp, fun _ _ => 0, fun _ h => h.elim, by simp⟩)).mono fun _ _ ⟨_, h⟩ => h.few) _) (fun _ => rfl) fun _ => rfl
end Nunatak.Whole.Bytes.Kmac
