import MoulinMajority.Sealed.Identify.Proof.SeatPlace
import MoulinMajority.Sealed.Identify.Proof.SeatEnds
/-! # The pool of each logged phase is that of its load -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open Shared.Games Moulin.Proof
variable {G : Setup} {V : Type} {D : Form G V} {m : Held G} {z : St D} {t : Task G} {h : Record G} {dec : Reader G} {c : Party G → ℕ} {o : Table G}
/-- The entry is a phase of t on c whose pool has the key, the matrix and the masked key of p. -/
def Drawn (t : Task G) (c : Party G → ℕ) (p : ReadyBatch) : Outcome G → Prop
  | .load .. => False
  | .phase t' c' p' .. => t' = t ∧ c' = c ∧ p'.key = p.key ∧ p'.A = p.A ∧ p'.maskedKey = p.maskedKey
/-- Each phase of the list has its load in the list. -/
def Loaded (l : List (Outcome G)) : Prop := ∀ e ∈ l, Phased e → ∃ t c key p, .load t c key (some p) ∈ l ∧ Drawn t c p e
theorem phases_drawn {pub i part} (n : ℕ) : ∀ {p signed m} {z : St D}, Gives o (phasesKept (D := D) dec t pub i c h part n p signed) m z fun y _ _ => ∀ e ∈ y.2, Drawn t c p e := by
  induction n with
  | zero => exact Gives.pure nofun
  | succ n ih =>
    intro p signed m z
    rw [phasesKept]
    refine Gives.all fun a m z => ?_
    split
    swap; · exact Gives.pure nofun
    refine Gives.all fun ⟨y, got⟩ m z => ?_
    rcases y with y | y
    · exact Gives.pure nofun
    refine Gives.all fun a m z => Gives.bind (ih.mono fun _ _ _ u => Gives.pure fun e he => ?_)
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · have := u e he; cases e <;> exact this
theorem batch_loaded {pub S i key K n} : Gives o (batchKept (D := D) dec pub S i key K n) m z fun y _ _ => Loaded y.2 := by
  rw [batchKept]
  refine Gives.all fun a m z => Gives.all fun _ m z => Gives.all fun x m z => ?_
  dsimp only
  split
  · exact Gives.pure nofun
  refine Gives.all fun _ m z => Gives.all fun _ m z => Gives.all fun _ m z => Gives.all fun y m z => ?_
  rcases y with f | ⟨κ, h', x'⟩
  · exact Gives.pure nofun
  refine Gives.all fun y m z => ?_
  rcases y with y | ⟨_ | p, h''⟩
  · exact Gives.pure nofun
  · exact Gives.pure fun _ u => by cases List.mem_singleton.1 u; exact nofun
  refine Gives.bind ((phases_drawn n).mono fun _ _ _ u => Gives.pure fun e he ph => ?_)
  rcases List.mem_cons.1 he with rfl | he
  exacts [ph.elim, ⟨_, _, _, _, List.mem_cons_self, u e he⟩]
theorem life_loaded {pub key K} (n : ℕ) : ∀ {p m} {z : St D}, Gives o (lifetimeKept (D := D) dec pub key K n p) m z fun y _ _ => Loaded y.2 := by
  induction n with
  | zero => exact Gives.pure nofun
  | succ n ih =>
    intro p m z
    rw [lifetimeKept]
    refine Gives.all fun a m z => ?_
    split
    swap; · exact Gives.pure nofun
    refine Gives.bind (batch_loaded.mono fun ⟨⟨y, b⟩, l⟩ _ _ u => Gives.bind (ih.mono fun ⟨⟨q, l'⟩, e'⟩ _ _ v => Gives.pure fun e he ph => ?_))
    rcases List.mem_append.1 he with he | he
    · obtain ⟨t, c, key, p, a, b⟩ := u e he ph; exact ⟨t, c, key, p, List.mem_append_left _ a, b⟩
    · obtain ⟨t, c, key, p, a, b⟩ := v e he ph; exact ⟨t, c, key, p, List.mem_append_right _ a, b⟩
theorem ends_loaded (B : Cheaters D) (n) (o : Table G) : ∀ y ∈ (fixed o ((model D).play G.corrupt (B.kept dec n))).support, Loaded y.1.1.2 := fun y hy => by
  obtain ⟨⟨pub, st, sh⟩, -, hy⟩ := mem_bind hy
  dsimp only at hy
  rw [kept_eq, show ∀ {β γ : Type} (f : β → γ) (p : Prog _ _ β), f <$> p = p >>= fun a => pure (f a) from fun _ _ => rfl, serve_then, Hop.fixed_bind] at hy
  obtain ⟨u, hu, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  cases (PMF.mem_support_pure_iff ..).1 hy
  have g {z : St D} {pub'} : Gives o (whole' (D := D) dec pub' n) {} z fun y _ _ => Loaded y.2.2 :=
    Gives.all fun a m z => Gives.bind ((life_loaded n).mono fun _ _ _ u => Gives.pure u)
  obtain ⟨-, q⟩ := Wp.sound B (z := (_, [])) g _ u hu
  exact q
theorem told_load {w : World D} {L : Split.Trace G} (hG : G.Ok) {key got x} (pl : Placed w z L (.load t c key got, x)) (rt : Right w z (.load t c key got)) :
    ∀ p ∈ got, ∀ τ, p.image τ ≠ none ↔ toldAt (fun i => (z.1.state i).2) t c τ ≠ none := fun p hp τ => by
  obtain ⟨ok, κ, r, o, im, all⟩ := pl p hp
  obtain ⟨_, own, -⟩ := rt
  obtain ⟨j, hj, e⟩ := head_honest hG ok
  obtain ⟨a, ha, -, -, -, -, b, hb, -, -, -, -, u⟩ := all j hj
  obtain ⟨a', ha', b', hb', -⟩ := own j hj
  cases ha.symm.trans ha'
  have done := (u.resolve_left fun u => by rw [u.1] at hb'; cases hb').2
  have eb : early' (fun i => (z.1.state i).2) c j = some b := by rw [early', show (z.1.state j).2.procs (c j) = some a from ha]; exact hb
  simp only [toldAt, e, Option.bind_some, eb, done, Option.getD_some]
  exact im τ
theorem logPooled : LogPooled := fun G V D dec B n _ _ hG reads gr hv hM =>
  clash_by hG gr hv hM (tally_kept B n) _ (fun _ _ => Hop.noDraw_map _ (Hop.noDraw_via (noDraw_mapM (fun e => by
    cases e; exacts [trivial, Hop.noDraw_map _ fun _ => trivial]) _) fun _ _ => trivial)) fun o y m bad => by
    obtain ⟨w, tr, L, rfl, -, u⟩ := ends_kept hG reads B n o y m
    refine u.resolve_right fun ⟨u, seat⟩ => ?_
    rw [faulty, eval_map, eval_via, Seen.eval_mapM] at bad
    obtain ⟨P, hP, no⟩ := bad
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hP
    cases e with
    | load =>
      obtain ⟨-, -, l, e, all, -⟩ := seat
      obtain ⟨⟨_, x⟩, hx, rfl⟩ := List.mem_map.1 (e ▸ he)
      exact no (told_load hG (all _ hx) (u _ he))
    | phase t c p part ts msg got =>
      obtain ⟨t', c', key, p₀, ml, rfl, rfl, k, a, mk⟩ := ends_loaded B n _ y m _ he trivial
      obtain ⟨o₀, own, p₁, e₁, k₁, a₁, m₁⟩ := u _ ml
      cases e₁
      obtain ⟨-, -, ⟨-, bt⟩, -, -, -, im⟩ := u _ he
      refine no ?_
      rw [Outcome.pooled, eval_map]
      exact ⟨bt, by rw [a, a₁, k, k₁]; rfl, by rw [mk, m₁, own.whole], im⟩
end MoulinMajority.Sealed.Identify.Sure
