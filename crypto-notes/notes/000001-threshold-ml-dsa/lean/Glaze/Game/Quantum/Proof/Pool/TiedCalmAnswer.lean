import Glaze.Game.Quantum.Proof.Pool.TiedCalmSteps
/-! # The step Answer, where the clerk exchanges the masks under the keys of cheaters -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open _root_.Quantum hiding mean mean_bind mean_map mean_mono mean_const mean_le mean_add mean_mul serve_map
open _root_.Quantum.Extract (Call lift)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling)
open Hybrid.Lay (Host Cp)
open scoped ENNReal
variable {Γ : Setting} {α β Z Q τ : Type} {V : Z → Type} {R : Q → Type}
open Hybrid (mid)
open Hybrid.Lay (Runs)
variable {g : Fix V Γ} {C : Finset (Party Γ.ρ)} {K : Party Γ.ρ → Party Γ.ρ → B32} {k : Public} {D : Store (Cell₂ Γ) (Label Γ × Dig) Dig τ} {Qa Qs Qr : ℕ}
  {i : Party Γ.ρ} {run : ℕ} {id : B32} {d : τ}
  {c : Clerk Γ} {seats : Party Γ.ρ → B32 → Option (Seat Γ)} {sent : Party Γ.ρ → Option Four} {u : Under Γ × τ × Unit} {u' : Over Γ × Unit}
theorem sim_receiving (h : Calm g C K k c seats d u u') (o b replies) : Hybrid.Lay.Sim (topL g C D Qa Qr) (topR g C K Qa Qr)
    (Hybrid.receiving i o id b replies) u (Hybrid.receiving i o id b replies) u' fun a s b t => a = b ∧ Calm g C K k c seats d s t := by
  refine (Hybrid.Lay.Sim.run (ok := fun x => x = .inl (.look i id) ∨ ∃ n ℓ, x = .inl (.gate i id n ℓ)) (E := fun _ => True)
    (Inv := Calm g C K k c seats d) ?_ ?_ h).mono fun _ _ _ _ e => ⟨e.1, e.2.2⟩
  · rintro _ u u' (rfl | ⟨n, ℓ, rfl⟩) h
    · refine (sim_still (x := .look i id) (fun _ => rfl) h ⟨.pure _, .pure _⟩).mono fun _ _ _ _ e => ⟨?_, e.2.2⟩
      rw [e.1, e.2.1]
      rcases h.1.seats i id with ⟨x, y, -⟩ | ⟨p, p', x, y, z⟩ <;> rw [x, y]
      simp only [Option.map_some, z.set, z.own]
    · refine (sim_still (x := .gate i id n ℓ) (fun _ => rfl) h ⟨.pure _, .pure _⟩).mono fun _ _ _ _ e => ⟨?_, e.2.2⟩
      rw [e.1, e.2.1]
      rcases h.1.seats i id with ⟨x, y, -⟩ | ⟨p, p', x, y, z⟩ <;> rw [x, y]
      simp only [Option.elim_some, z.step, z.trip, z.links]
  · refine .seq ⟨Or.inl rfl, fun _ => trivial⟩ fun _ => ?_
    split
    · exact .seq ⟨Or.inr ⟨_, _, rfl⟩, fun _ => trivial⟩ fun _ => trivial
    · trivial
/-- The sum that `masks` gives for the values `f`. -/
def maskSum (S : Finset (Party Γ.ρ)) (i : Party Γ.ρ) (f : Party Γ.ρ → Response) : Response := ∑ l ∈ S.erase i, if i < l then f l else -f l
theorem maskSum_eq (S : Finset (Party Γ.ρ)) (f : Party Γ.ρ → Response) : (∑ l ∈ S.erase i, if i < l then (if l ∈ S.erase i then f l else 0)
    else -(if l ∈ S.erase i then f l else 0)) = maskSum S i f := sum_congr rfl fun l hl => by rw [if_pos hl]
theorem Gives.masks {σ : Type} {h : Host Q R σ} {N} {S : Finset (Party Γ.ρ)} {f : Party Γ.ρ → Prog Q R Response} {v}
    (a : ∀ l ∈ S.erase i, Gives h N (f l) (v l)) : Gives h N (masks f S i) (maskSum S i v) :=
  (Gives.members a).seq ((Gives.pure _).as (maskSum_eq ..))
theorem maskSum_swap (hi : i ∉ C) (S : Finset (Party Γ.ρ)) (z : Response) (f m : Party Γ.ρ → Response) :
    z + maskSum S i f - maskSum (S ∩ C) i f + maskSum (S ∩ C) i m = z + maskSum S i fun l => if i ∉ C ∧ l ∉ C then f l else m l := by
  have e : (S ∩ C).erase i = (S.erase i).filter (· ∈ C) := by ext l; simp [and_assoc]
  simp only [maskSum, e, sum_filter]
  rw [add_sub_assoc, add_assoc, ← sum_sub_distrib, ← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun l _ => ?_)
  by_cases x : l ∈ C <;> simp [x, hi]
variable (g K) in
/-- The mask of the layered game, and the private mask, under the key of a pair. -/
def gameMask (i : Party Γ.ρ) (ct : Dig) (n : ℕ) (l : Party Γ.ρ) : Response := g.extra (.mask (.mask (pairKey K i l) ct n))
variable (g K) in
def ownMask (i : Party Γ.ρ) (ct : Dig) (n : ℕ) (l : Party Γ.ρ) : Response := g.floor (.inr (.inr (.inl (.inl (.mask (pairKey K i l) ct n)))))
theorem sim_masks (h : Calm g C K k c seats d u u') (S ct n) : Hybrid.Lay.Sim (topL g C D Qa Qr) (topR g C K Qa Qr)
    (masks (fun l => mid (.mask i l ct n)) S i) u (masks (fun l => mid (.mask i l ct n)) S i) u' fun a s b t =>
      a = maskSum S i (fun l => if i ∉ C ∧ l ∉ C then gameMask g K i ct n l else ownMask g K i ct n l) ∧ b = maskSum S i (gameMask g K i ct n) ∧
        Calm g C K k c seats d s t := by
  refine .seq (Hybrid.Lay.Sim.each (Inv := Calm g C K k c seats d) (Le := fun _ _ => True) (E := fun l a b _ =>
    a = (if l ∈ S.erase i then (if i ∉ C ∧ l ∉ C then gameMask g K i ct n l else ownMask g K i ct n l) else 0) ∧
      b = if l ∈ S.erase i then gameMask g K i ct n l else 0) (fun _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ e => e)
    (fun l u u' h => ?_) h) fun a s b t e => .pure ⟨?_, ?_, e.1⟩
  · by_cases x : l ∈ S.erase i
    · simp only [if_pos x]
      exact (sim_still (x := .mask i l ct n) (fun _ => rfl) h ⟨(gives_maskL h.1.keys (ne_of_mem_erase x).symm ct n).map _,
        (gives_maskR (ne_of_mem_erase x).symm ct n).map _⟩).mono fun _ _ _ _ e => ⟨e.2.2, trivial, e.1, e.2.1⟩
    · simp only [if_neg x]; exact .pure ⟨h, trivial, rfl, rfl⟩
  · rw [show a = _ from funext fun l => (e.2.2 l).1]; exact maskSum_eq ..
  · rw [show b = _ from funext fun l => (e.2.2 l).2]; exact maskSum_eq ..
variable (g C K) in
/-- The two replies to Answer. -/
def Answered (seats : Party Γ.ρ → B32 → Option (Seat Γ)) (c : Clerk Γ) (i : Party Γ.ρ) (id : B32) (b : ℕ) (y y' : Said Γ × Ledger Γ) : Prop :=
  y'.2 = y.2 ∧ Owes y.2 seats c i ∧ (y.1 = .refused ∧ y'.1 = .refused ∨ ∃ p ct n z, seats i id = some p ∧ 1 ≤ p.step ∧ c.block (id, b, i) = some (ct, n) ∧
    y.1 = .response (z + maskSum p.set i fun l => if i ∉ C ∧ l ∉ C then gameMask g K i ct n l else ownMask g K i ct n l) ∧
      y'.1 = .response (z + maskSum p.set i (gameMask g K i ct n)))
theorem sim_answer (hi : i ∉ C) {o : Hybrid.Own Γ} (a : Owes o.1 seats c i) (h : Calm g C K k c seats d u u') (b) :
    Hybrid.Lay.Sim (topL g C D Qa Qr) (topR g C K Qa Qr) (Hybrid.within k i run sent (.inr (.answer id b)) o) u
      (Hybrid.within k i run sent (.inr (.answer id b)) o) u' fun y s y' t =>
        Answered g C K seats c i id b (y.1, y.2.1) (y'.1, y'.2.1) ∧ y.2.2 = y'.2.2 ∧ Calm g C K k c seats d s t := by
  refine sim_within ?_
  simp only [control]
  split
  swap; · exact .pure ⟨⟨rfl, a, .inl ⟨rfl, rfl⟩⟩, rfl, h⟩
  rename_i P e
  split
  swap; · exact .pure ⟨⟨rfl, a, .inl ⟨rfl, rfl⟩⟩, rfl, h⟩
  rename_i ct n x os st
  have lt := a.lt e st nofun
  have no := a.plain (st := .used) e lt nofun
  obtain ⟨p, x₁, x₂, -, x₄, -, -, x₇⟩ := a id P e
  refine .seq (Hybrid.Lay.Sim.run (Inv := fun w w' => w.1 = w'.1 ∧ Calm g C K k c seats d w.2 w'.2) (sim_op hi)
    (gentle_members fun j hj => .call fun q y => ⟨(a.number e lt y n).1, (a.number e lt y n).2 ▸ mem_of_mem_erase hj⟩) ⟨rfl, h⟩) ?_
  rintro ok ⟨v, u⟩ _ ⟨_, u'⟩ ⟨rfl, -, rfl, h⟩
  refine .ite Iff.rfl (fun _ => ?_) fun _ => .pure ⟨⟨rfl, no, .inl ⟨rfl, rfl⟩⟩, rfl, h⟩
  refine .seq (P := fun y s y' t => (∃ z, y = z + maskSum p.set i (fun l => if i ∉ C ∧ l ∉ C then gameMask g K i ct (number b n) l else
    ownMask g K i ct (number b n) l) ∧ y' = z + maskSum p.set i (gameMask g K i ct (number b n))) ∧ s.1 = t.1 ∧ Calm g C K k c seats d s.2 t.2)
    (.under_left (.under_right (.map ((sim_masks h P.set ct (number b n)).mono ?_)))) ?_
  · rintro _ _ _ _ ⟨rfl, rfl, y⟩
    rw [x₂]; exact ⟨⟨_, rfl, rfl⟩, rfl, y⟩
  rintro _ s _ t ⟨⟨z, rfl, rfl⟩, y⟩
  exact .pure ⟨⟨rfl, no, .inr ⟨p, ct, _, z, x₁, x₄, x₇ b ct n x os st, rfl, rfl⟩⟩, y⟩
theorem stepped_answer (b replies) : Stepped g C K k D Qa Qs Qr (.step i run (.inr (.answer id b replies))) :=
  stepped_noted (clerking_other rfl) fun w c s d a hi => by
    refine .seq (sim_receiving (u := (w.2, d, ())) (u' := (s.2, ())) ⟨a.core, rfl, rfl⟩ _ b replies) ?_
    rintro sent u _ u' ⟨rfl, h⟩
    refine .map ((sim_answer hi (a.owed i) h b).mono ?_)
    rintro ⟨y, l, v⟩ u ⟨y', l', v'⟩ u' ⟨⟨e₁, ow, e₂⟩, e₃, h⟩
    obtain rfl : l = l' := e₁.symm
    obtain rfl : v = v' := e₃
    dsimp only at e₂
    rcases e₂ with ⟨rfl, rfl⟩ | ⟨p, ct, n, z, e, one, bl, rfl, rfl⟩
    · exact ⟨h.2.2, rfl, .inl rfl, c, fun _ => rfl, h.1, h.2.1 ▸ a.owed.put ow fun _ _ _ _ => rfl⟩
    · refine ⟨h.2.2, rfl, .inr ⟨_, _, rfl, rfl⟩, c, fun lo => ?_, h.1, h.2.1 ▸ a.owed.put ow fun _ _ _ _ => rfl⟩
      obtain ⟨p', -, x⟩ := a.core.seat e
      obtain ⟨q, ch, f⟩ := x.chair one
      have key (l) (hl : l ∈ (q.set ∩ C).erase i) : c.pair l i = pairKey K i l :=
        (a.core.pair l (mem_inter.1 (mem_of_mem_erase hl)).2 i).trans (pairKey_comm ..)
      simp only [Clerk.note, ch, bl, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      refine Gives.law ((Gives.masks (v := gameMask g K i ct n) fun l hl => key l hl ▸ gives_mask _ _ _).seq
        ((Gives.masks (v := ownMask g K i ct n) fun l hl => key l hl ▸ gives_mine _).seq ((Gives.pure _).as ?_)))
      rw [f.set, maskSum_swap hi]
end Glaze.Game.Quantum.Pool
