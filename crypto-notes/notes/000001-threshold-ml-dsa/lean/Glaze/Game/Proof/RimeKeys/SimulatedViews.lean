import Glaze.Game.Proof.RimeKeys.SimulatedPlain
/-! # Openings, boxes and loads -/
noncomputable section
namespace Glaze.Game.RimeKeys.Plant.Simulating
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Generated (Offer OnOffer moveAt offering shifting begun₃ begun early Drawn Early Unweighted)
open Generated.Plant (Hash₃ OnHash)
open Generated.Plant.Simulating (Side reset Plain corrupts step_reset step_notes corrupt_eq started_iff allows_iff verdict_eq answer_step)
variable {Γ : Setting} {R : ℕ} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {j i : Party Γ.ρ} {n : Numbers} {Qr run : ℕ} {runs : Party Γ.ρ → ℕ}
  {X : Fin R → Made Γ.ρ} {m m' : Mach Γ R} {g : Plays Γ R} {κ : Keys Γ} {r : Fin R}

theorem Ties.show (h : Ties C j X m g) {v t y} (ne : i ≠ j) (made : m.made (v, i) = some (t, some y)) :
    Ties C j X { m with shown := insert (v, i) m.shown } g :=
  { h with
    shown := fun v' l e => by rcases e with ⟨⟨⟩⟩ | e; exacts [⟨t, y, made⟩, h.shown v' l e]
    boxes := fun l x s e => let ⟨a, b⟩ := h.boxes l x s e; ⟨.inr a, b⟩
    free := fun r e => let ⟨v', a, b⟩ := h.free r e; ⟨v', a, .inr b⟩
    opened := fun v' r e => h.opened v' r (e.resolve_left fun c => ne (Prod.mk.inj c).2.symm)
    tied := fun x r e e' => let ⟨c, y, z⟩ := h.tied x r e e'; ⟨c, y, { z with }⟩ }
theorem Ties.named (h : Ties C j X m g) {v t y} (made : m.made (v, j) = some (t, some y)) (shut : (v, j) ∉ m.shown) (hr : m.number v = some r)
    (e : Trail Γ.ρ × (Party Γ.ρ → Image)) (w)
    (key : (begun₃ (X r).drawn w).1.1 = ((X r).1, image (X r).1.2 (((X r).2.1 j).getD 0) + ∑ l ∈ univ.erase j, e.2 l)) :
    Ties C j X { m with echo := update m.echo v (some e), shown := insert (v, j) m.shown } (update g r (some (outset C (X r) w))) :=
  have other {v' r'} (s : (v', j) ∈ m.shown) (a : m.number v' = some r') : r' ≠ r := by
    rintro rfl; exact shut ((h.number _ _ hr).2.1 _ a ▸ s)
  { h with
    shown := fun v' l e => by rcases e with ⟨⟨⟩⟩ | e; exacts [⟨t, y, made⟩, h.shown v' l e]
    boxes := fun l x s e => let ⟨a, b⟩ := h.boxes l x s e; ⟨.inr a, b⟩
    free := fun r' a => by
      by_cases c : r' = r
      · exact ⟨v, c ▸ hr, .inl rfl⟩
      · obtain ⟨v', b, d⟩ := h.free r' (by rwa [update_of_ne c] at a); exact ⟨v', b, .inr d⟩
    opened := fun v' r' s a b => by
      by_cases c : v' = v
      · subst c; cases hr.symm.trans a; exact ⟨e, w, update_self .., update_self .., key⟩
      · replace s := s.resolve_left fun d => c (Prod.mk.inj d).1
        obtain ⟨e', w', d, f, u⟩ := h.opened v' r' s a b
        exact ⟨e', w', (update_of_ne c ..).trans d, (update_of_ne (other s a) ..).trans f, u⟩
    tied := fun x r' s a => by
      obtain ⟨c, d, z⟩ := h.tied x r' s a
      obtain ⟨p, b⟩ := Option.ne_none_iff_exists'.1 s
      exact ⟨c, (update_of_ne (other (h.boxes _ _ _ b).1 a) ..).trans d, { z with }⟩ }
theorem shift_serve (e : g r = none) (w) : (moveAt r (.inr w)).serve (offers C n Qr X) g =
    pure (some ((begun₃ (X r).drawn w).1, fun i => if i ∈ C then some ((begun₃ (X r).drawn w).2.1 i) else none), update g r (some (outset C (X r) w))) := by
  rw [moveAt, serve_call]
  show (fun a => (a.1, update g r a.2)) <$> shifting (model₃ Γ n.Qa n.Qs Qr) C (begun₃ (X r).drawn) (.inr w) (g r) = _
  rw [e]; refine congrArg Prog.ret ?_; congr!
theorem turn_open (sq : Γ.ρ.T = Γ.ρ.N) (t) : Turn test C j n Qr runs X (.act i run (.open t)) := fun m κ g h k a => by
  obtain ⟨-, own, shut, -, made⟩ := id a
  rw [machine_of test a]
  by_cases e : i = j
  · subst e
    obtain ⟨r, _, hr, o, seed, -, p⟩ := h.made _ _ _ _ made
    cases own.symm.trans o
    have free : g r = none := by_contra fun f => by
      obtain ⟨v, b, c⟩ := h.free r f
      exact shut ((h.number _ _ hr).2.1 v b ▸ c)
    have key := key_named sq C i (X r) (∑ l ∈ univ.erase i, imageOf m.table t l)
    simp only [Mach.before, answer, show 2 ≤ 4 by decide, and_self, if_true, feign, pretend₇, show (lab m κ).number = m.number from rfl,
      show (lab m κ).table = m.table from rfl, hr, serve_map, serve_seq, shift_serve free, pure_bind, serve_sample, Option.elim_some, key,
      add_sub_cancel_right, seed, p nofun, Option.getD_some, _root_.map_bind, _root_.bind_map_left, Functor.map_map]
    refine .both _ fun op _ => .ret (.inr ⟨rfl, ⟨κ, Prod.ext (update_eq_self ..) rfl, k⟩, ?_⟩)
    refine (h.named made shut hr (t, fun l => if l = i then 0 else imageOf m.table t l) _ (key.trans ?_)).write (z := .pad (t.take 2) i op) rfl _
    exact congrArg (fun y => (_, _ + y)) (sum_congr rfl fun l hl => (if_neg (ne_of_mem_erase hl)).symm)
  · simp only [answer, Mach.before, feign, pretend₇, e, and_false, if_false]
    exact .ret (.inr ⟨rfl, ⟨κ, Prod.ext (update_eq_self ..) rfl, k⟩, h.show e made⟩)
theorem turn_keep (x) : Turn test C j n Qr runs X (.act i run (.keep x)) := fun m κ g h k a => by
  obtain ⟨-, own, shown, seed, img, new, echo⟩ := id a
  obtain ⟨t, y, made⟩ := h.shown _ _ shown
  obtain ⟨r, _, hr, o, sa, pl, p⟩ := h.made _ _ _ _ made
  cases own.symm.trans o
  rw [seed] at sa pl
  rw [machine_of test a]
  refine .ret (.inr ⟨rfl, ⟨κ, Prod.ext (update_eq_self ..) rfl, k⟩, ?_⟩)
  have old {q} (e : m.boxes q ≠ none) : update m.boxes (i, x) (some (m.piece (i, run))) q ≠ none := by
    rw [update_apply]; split; exacts [nofun, e]
  have back {x'} (e : update m.boxes (i, x) (some (m.piece (i, run))) (j, x') ≠ none) : i = j ∧ x' = x ∨ m.boxes (j, x') ≠ none := by
    rw [update_apply] at e; split at e
    · next c => cases c; exact .inl ⟨rfl, rfl⟩
    · exact .inr e
  exact { h with
    boxes := fun l x' s e => by
      simp only [Mach.after, Mach.before, update_apply] at e; split at e
      · next c => cases c; cases e; exact ⟨shown, r, hr, p nofun, pl⟩
      · exact h.boxes l x' s e
    once := fun x₁ x₂ e₁ e₂ f => by
      rcases back e₁ with ⟨rfl, rfl⟩ | d₁ <;> rcases back e₂ with ⟨c, rfl⟩ | d₂
      · rfl
      · exact (d₂ (new _ f)).elim
      · subst c; exact (d₁ (new _ f.symm)).elim
      · exact h.once _ _ d₁ d₂ f
    idle := fun x' e => h.idle x' (by_contra fun c => old c e)
    loaded := fun l x' q e => let ⟨a, b, c⟩ := h.loaded l x' q e; ⟨a, b, old c⟩
    opened := fun v r' s b c => h.opened v r' s b fun x' d => by_contra fun f => old f (c x' d)
    tied := fun x' r' e b => by
      rcases back e with ⟨rfl, rfl⟩ | e
      · cases hr.symm.trans b
        obtain ⟨e', w, c, d, key⟩ := h.opened _ _ shown hr new
        obtain ⟨l₁, l₂, l₃⟩ := h.idle _ (new _ rfl)
        have kx : (begun₃ (X r).drawn w).1.1 = x'.k := by
          rw [key, p nofun, ← show x'.a = (X r).1 from sa, Data.k, ← add_sum_erase _ _ (mem_univ i), ← img,
            sum_congr rfl fun l hl => (echo rfl _ c l (ne_of_mem_erase hl)).symm]
          rfl
        refine ⟨_, d, kx, ⟨[], rfl, l₁ ▸ .nil⟩, l₂.symm, fun l hl => ⟨((X r).drawn.2.1.heldBy l).estimate ∅ + w, ?_⟩⟩
        show _ = reset _ ((m.merged (l, x')).getD _)
        simp only [l₃, ← kx, Option.getD, outset, begun₃, begun, dealt, reset, Generated.Pick.heldBy_shift]; rfl
      · obtain ⟨c, d, z⟩ := h.tied x' r' e b
        exact ⟨c, d, { z with }⟩ }
theorem turn_load (sq : Γ.ρ.T = Γ.ρ.N) (x) : Turn test C j n Qr runs X (.act i run (.load x)) := fun m κ g h k a => by
  obtain ⟨-, cert, box, named⟩ := id a
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 box
  obtain ⟨-, r, hr, p, pl⟩ := h.boxes _ _ _ hs
  have hit : (each (M := Prog (Party Γ.ρ) fun _ => B32) _ call).serve (fun l m => m.ask C (some i) (.key x.salt l)) m =
      pure (fun l => (X r).2.2 (min i l) (max i l), m) := Generated.Plant.Writing.each_hit fun l => by
    simp only [serve_call, Mach.ask, board, Option.elim_some, cell, pl.2.2 _ _ min_le_max, map_pure]
  rw [machine_of test a]
  simp only [answer, Mach.before, hit, pure_bind, le_refl, if_true, hs, Option.getD_some]
  refine .ret (.inr ⟨rfl, ⟨κ, Prod.ext (update_eq_self ..) rfl, k⟩, ?_⟩)
  have start : x.start i s (fun l => (X r).2.2 (min i l) (max i l)) =
      ((dealt x.k (X r).drawn.2.1 (X r).drawn.2.2 i, fun _ => none), 0, fun _ => none) := by
    have := heldBy_single sq (fun l => ((X r).2.1 l).getD 0) i
    simp only [p, Option.getD_some] at this
    simp only [Data.start, this]; rfl
  exact { h with
    idle := fun x' e => let ⟨a, b, c⟩ := h.idle x' e
      ⟨a, b, fun l => (update_of_ne (by rintro ⟨⟩; exact named e) ..).trans (c l)⟩
    loaded := fun l x' q e => by
      have keep (e : m.merged (l, x') ≠ none ∨ (l, x') = (i, x)) :
          update m.merged (i, x) ((m.merged (i, x)).or (some (x.start i s fun l => (X r).2.2 (min i l) (max i l)))) (l, x') ≠ none := by
        rw [update_apply]; split
        · simp
        · next c => exact e.resolve_right c
      rcases e with ⟨⟨⟩⟩ | e
      · exact ⟨keep (.inr rfl), cert, named⟩
      · exact ⟨keep (.inl (h.loaded _ _ _ e).1), (h.loaded _ _ _ e).2⟩
    tied := fun x' r' e b => by
      obtain ⟨c, d, z⟩ := h.tied x' r' e b
      refine ⟨c, d, { z with state := fun l hl => ?_ }⟩
      obtain ⟨u, w⟩ := z.state l hl
      refine ⟨u, w.trans (congrArg _ ?_)⟩
      simp only [Mach.after, update_apply]; split
      · next f => cases f; cases hr.symm.trans b; rw [start]; cases m.merged (i, x) <;> rfl
      · rfl }

end Glaze.Game.RimeKeys.Plant.Simulating
