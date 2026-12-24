import Glaze.Finer.Game.Proof.Pool.SimListRel
-- A copy of `Glaze.Game.Proof.Pool.SimList` for cells of 11 bits and more signers.
/-! # The last hop at step 2 of a pool -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {k : Public} {s : Left Γ} {t : Right Γ} {i : Party Γ.ρ} {id : B32} {p : Seat Γ}

/-- Both sides test one condition on the list, and set one toss. -/
theorem Rel.completes (Qa Qs : ℕ) (R : Rel C k s t) (hp : s.up.seats i id = some p) {o} (ho : s.hash k.pk.encode = some o) :
    Coupled (fun r r' => Left.Bad (s.1, s.hash, r.1, r.2) ∨ Rel C k (s.1, s.hash, r.1, r.2) ((t.log, t.st, r'.1), r'.2)) 1 0
      (lawWith (lower C true true true) (completing C (take 64 o) id p s.up) s.2.2.2)
      (lawWith (checkHost Qa Qs) (complete C k t.st id (roundOf C s i id p) t.stand) t.2) := by
  have S := R.seats
  have seats : (∀ l ∈ p.set \ C, ∃ p' ∈ (t.st l).2 id, 2 ≤ p'.step ∧ onSet p.set p'.lines = onSet p.set p.lines) ↔
      ∀ l ∈ p.set \ C, ∃ p' ∈ s.up.seats l id, 2 ≤ p'.step ∧ onSet p.set p'.lines = onSet p.set p.lines :=
    forall₂_congr fun l m => by
      rw [R.parties.stand l (mem_sdiff.1 m).2]
      dsimp only
      cases s.up.seats l id <;> simp [roundOf]
  have same (all : ∀ l ∈ p.set \ C, ∃ p' ∈ s.up.seats l id, 2 ≤ p'.step ∧ onSet p.set p'.lines = onSet p.set p.lines) :
      (fun sd : Party Γ.ρ → B32 => ∀ l ∈ p.set, t.stand.table (.tossCommit id l (sd l)) = some (p.lines l).2.1) =
      fun sd => ∀ l ∈ p.set, s.sec.seen ((0, id, l), 0, sd l) = some (p.lines l).2.1 := by
    refine funext fun sd => propext (forall₂_congr fun l m => ?_)
    rw [R.tables.pool, show s.sec.seen ((0, id, l), 0, sd l) = s.sec.table ((0, id, l), 0, sd l) from by_contra fun e => ?_]
    · rfl
    · obtain ⟨-, p', a, b⟩ := S.seen id l _ e
      obtain ⟨p'', a', b', -⟩ := all l (mem_sdiff.2 ⟨m, (S.honest _ _ _ a).1⟩)
      rw [Option.mem_unique a' a] at b'; omega
  rw [completing_eq C _ _ _ _ _ S.no_tag]
  split
  next h =>
    have h' : t.stand.lists id = none ∧ _ ∧ ∃ sd : Party Γ.ρ → B32, ∀ l ∈ p.set,
      t.stand.table (.tossCommit id l (sd l)) = some (p.lines l).2.1 := ⟨R.tables.lists ▸ h.1, seats.2 h.2.1, same h.2.1 ▸ h.2.2⟩
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 fun e => absurd (hp.symm.trans ((R.pools.absent id).1 e i)) (Option.some_ne_none _)
    obtain ⟨c, hc, a₁, a₂, a₃, a₄, a₅, -⟩ := R.pools.present id q hq
    obtain ⟨-, -, -, c', hc', hs, -⟩ := S.honest i id p hp
    obtain rfl := Option.mem_unique hc hc'
    have out (l) (b : l ∈ C) : s.up.seats l id = none := by_contra fun e =>
      let ⟨_, a⟩ := Option.ne_none_iff_exists'.1 e; (S.honest _ _ _ a).1 b
    rw [complete_eq C Qa Qs k (p := roundOf C s i id p) (c := c) h' (fun l b => (R.logs.corrupt l).1.2 b) hq (R.tables.coins ▸ hc)
      (a₁.trans hs) a₂ (a₃.trans (S.no_tag h.1)) (fun l b => ⟨by simp [a₄, out l b, h.1], by simp [a₅, b, h.1]⟩) (fun l m => by
        obtain ⟨p', a, b, -⟩ := h.2.1 l m
        simp [a₅, (mem_sdiff.1 m).2, Option.mem_def.1 a, show 1 ≤ p'.step by omega]) ((R.tables.hash _).trans ho)]
    have pick : h'.2.2.choose = h.2.2.choose := by congr 1; exact same h.2.1
    refine coupled_maps _ fun tag _ => or_iff_not_imp_left.2 fun good => ?_
    have := R.completed hp h.1 h.2.1 hq (take 64 o) _ tag good
    rw [← pick] at this ⊢
    exact this
  next h =>
    rw [complete, dif_neg]
    · exact Coupled.pure (.inr R)
    · exact fun h' => h ⟨R.tables.lists ▸ h'.1, seats.1 h'.2.1, same (seats.1 h'.2.1) ▸ h'.2.2⟩
theorem onList : OnList := by
  rintro Γ C Qa Qs Qr k x - - hx s t R
  split at hx
  swap; · cases hx
  rename_i i run id L
  by_cases g : Runs C Qa Qs Qr s.log i run (.inr (.pool2 id L))
  swap
  · rw [left_refused C Qa Qs Qr k g, right_refused C Qa Qs Qr k (R.log ▸ g)]
    exact Coupled.pure (.inr ⟨rfl, R⟩)
  have st := R.parties.stand i g.1
  rcases hp : s.up.seats i id with _ | p
  · rw [left_list_none C Qa Qs Qr k s ⟨g.1, g.2.1⟩ hp, right_list_none C Qa Qs Qr k t ⟨g.1, R.log ▸ g.2.1⟩ (by simp [st, hp])]
    exact Coupled.pure (.inr ⟨rfl, R.logged ..⟩)
  rw [left_list C Qa Qs Qr k s ⟨g.1, g.2.1⟩ hp R.tables.tr,
    right_list C Qa Qs Qr k t ⟨g.1, R.log ▸ g.2.1⟩ (p := roundOf C s i id p) (by simp [st, hp]), ro_eq, ro_eq,
    show (t.st i).1.1 = k by rw [st], R.tables.hash, PMF.bind_map, PMF.bind_map]
  refine Coupled.bind' (coupled_support (Coupled.refl _) fun a ha b e => (⟨e, ha⟩ : a = b ∧ a ∈ _)) fun o _ e => ?_
  obtain ⟨rfl, ho⟩ := e
  have R₁ (y) := ((R.logged i run (.pool2 id L) y).hash (peek_eq ho)).keyHash (update_self ..)
  simp only [comp_apply]
  by_cases h : p.step = 1 ∧ L i = p.own
  · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 ((R.seats.names 0 id i).1.2 ⟨p, hp, h.1.ge⟩)
    obtain rfl : x = (roundOf C s i id p).secret := by simp [roundOf, hx]
    rw [pooling_list C _ _ h hx (m := (0, p.own.2.1)) (by simpa using ((R.seats.names 0 id i).2 p hp h.1.ge).1), PMF.map_comp,
      if_pos (c := (roundOf C s i id p).step = 1 ∧ _) (by exact h)]
    have R₂ := (R₁ (.secret (roundOf C s i id p).secret)).secondStep (i := i) (id := id) (p := p) (L := L) hp h.1 h.2 hx
    have c := R₂.completes Qa Qs (i := i) (id := id) (p := { p with step := 2, lines := L }) (sit_self ..) (o := o) (update_self ..)
    exact Coupled.map (coupled_mono c fun r r' e => e.imp_right fun e => ⟨rfl, e⟩)
  · rw [pooling_list_not C _ _ h, PMF.map_comp, if_neg (c := (roundOf C s i id p).step = 1 ∧ _) (by exact h)]
    exact Coupled.map (coupled_mono ((R₁ (.inner .refused)).completes Qa Qs hp (update_self ..)) fun r r' e => e.imp_right fun e => ⟨rfl, e⟩)

end Glaze.Game.Hybrid
