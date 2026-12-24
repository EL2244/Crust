import MoulinMajority.Sealed.Adaptive.Proof.Inner.SessionsBase
/-! # The invariant under falls, and the state after a set-up -/
open MoulinMajority.Adaptive.Approvals
noncomputable section
namespace MoulinMajority.Adaptive.Sessions
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Adaptive.Approvals.Core MoulinMajority.Linking.Mch
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {V α : Type} {o : Oracles} {z z' : Stand G} {j : Party G}
theorem early_without : early ((z.without j).w, (z.without j).s) = early (z.w, z.s) := by
  simp only [early, Stand.without, List.map_map]; rfl
theorem late_without : late ((z.without j).w, (z.without j).s) = late (z.w, z.s) := by
  simp only [late, Stand.without, List.map_map]
  exact List.map_congr_left fun a _ => by simp only [comp]; split_ifs <;> rfl
theorem length_without : (z.without j).w.runs.length = z.w.runs.length := List.length_map _
theorem led_without (F k) : ledAt F k (z.without j).w = ledAt F k z.w :=
  (led_eq F k ((z.without j).w, (z.without j).s)).trans (by rw [early_without]; exact (led_eq F k (z.w, z.s)).symm)
theorem nobatch_fall (h : NoBatch (z.w, z.s)) (j : Party G) : NoBatch ((z.without j).w, (z.without j).s) := by
  unfold NoBatch; rwa [early_without, late_without]
/-- The invariant survives a fall. -/
theorem good_fall (h : @Good G (Bad.of z.fallen) (z.w, z.s)) (j : Party G) : @Good G (Bad.of (z.without j).fallen) ((z.without j).w, (z.without j).s) := by
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, ⟨b₁, b₂, b₃, b₄⟩, e⟩ := h
  refine @Good.mk G (Bad.of _) _ (@Core.Inv.mk G (Bad.of _) _ (fun a m => ?_) (fun a m => ?_) (by rwa [early_without]) (by rwa [late_without]) h₅)
    (@Base.mk G (Bad.of _) _ (fun a m => ?_) (fun a m => ?_) (fun x m => by rw [length_without]; exact b₃ x m) b₄) (by rwa [early_without])
  · obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
    intro c
    rw [corrupt_of, Stand.fallen_without, mem_insert] at c
    dsimp only at c ⊢
    split_ifs with u
    exacts [rfl, h₁ b mb (by rw [corrupt_of]; exact c.resolve_left u)]
  · obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
    obtain ⟨r₁, r₂, r₃⟩ := h₂ b mb
    split_ifs with u
    · exact @RunOk.mk G (Bad.of _) _ nofun nofun fun _ => ⟨rfl, rfl⟩
    · refine @RunOk.mk G (Bad.of _) _ r₁ r₂ fun c => r₃ ?_
      rw [corrupt_of, Stand.fallen_without, mem_insert] at c
      rw [corrupt_of]; exact c.resolve_left u
  · obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
    intro st bt i hi
    rw [corrupt_of, Stand.fallen_without, mem_insert, not_or] at st hi
    dsimp only at st ⊢
    rw [if_neg fun c => c.2.elim hi.1 st.1]
    exact b₁ b mb (by rw [corrupt_of]; exact st.2) bt i (by rw [corrupt_of]; exact hi.2)
  · obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
    rw [length_without]; exact b₂ b mb
/-- A move of the game with falls is a move on the two states, with the entries that it logs. -/
theorem at_move (x : Move G) {P : x.Reply × Stand G → Prop} (h : At o (fun r => P (r.1.1, { z with w := r.2.1, s := r.2.2, opened := z.opened ++ r.1.2 }))
    (@moveAt G (Bad.of z.fallen) X _ realHooks (@μ₀ G (Bad.of z.fallen)) x (z.w, z.s))) : At o P (z.answer (.move x)) := by
  rw [Stand.answer, move_at]; exact at_map h
theorem does_of_mem [Bad] {x : Move G} {z : GameState G} {r} (m : r ∈ (fixed o (moveAt realHooks μ₀ x z)).support) : Does o x z r.1.1 r.2 := by
  rw [Does, core, Hop.fixed_map]; exact (PMF.mem_support_map_iff ..).2 ⟨r, m, rfl⟩
/-- The caps, by the counts of led runs and of attempts opened. -/
theorem capped_of (h₀ : ledAt z.fallen 0 z.w ≤ G.maxKeys) (h₁ : ledAt z.fallen 1 z.w ≤ G.maxBatches) (h₂ : ledAt z.fallen 2 z.w ≤ G.maxReshares)
    (h : ((z.opened.filter fun y => @Task.IsLeader (Bad.of z.fallen) G y.2.1 y.1).map (·.2.2)).sum ≤ G.maxAttempts) : z.Capped :=
  ⟨fun | .keygen _ => h₀ | .batch .. => h₁ | .reshare .. => h₂, h⟩
/-- The state while no batch has started. -/
structure Driven (z : Stand G) : Prop where
  (good : @Good G (Bad.of z.fallen) (z.w, z.s)) (nobatch : NoBatch (z.w, z.s)) (shut : ∀ τ ∈ z.s.tags, Shut τ.2.1) (opened : z.opened = [])
  (once : z.falls.Nodup) (bears : G.Bears z.fallen)
theorem driven_init : Driven (Stand.init : Stand G) := ⟨@good_init G (Bad.of _), ⟨nofun, nofun⟩, nofun, rfl, orderly_init.1, orderly_init.2⟩
theorem driven_step (hG : G.Fit) (x : Act G) (no : startsBatch x = false) (h : Driven z) : At o (fun r => Driven r.2 ∧
    r.2.w.runs.length ≤ z.w.runs.length + (x matches .move (.start ..)).toNat ∧ ∀ F k, ledAt F k r.2.w ≤ ledAt F k z.w + (leadsAt F k x).toNat) (z.answer x) := by
  cases x with
  | fall j =>
    refine at_pure ?_
    split_ifs with may
    swap; · exact ⟨h, Nat.le_add_right .., fun _ _ => Nat.le_add_right ..⟩
    have := orderly_without (z' := z) ⟨h.once, h.bears⟩ may rfl
    exact ⟨⟨good_fall h.good j, nobatch_fall h.nobatch j, h.shut, h.opened, this.1, this.2⟩,
      length_without.le.trans (Nat.le_add_right ..), fun F k => (led_without F k).le.trans (Nat.le_add_right ..)⟩
  | move x =>
    let _ := Bad.of z.fallen
    have ok : G.Ok := hG.ok h.bears
    refine at_move x fun r m => ?_
    have d := does_of_mem m
    have st : ∀ j S key K, x ≠ .start j (.batch S key K) := fun _ _ _ _ e => by subst e; cases no
    obtain ⟨u, ln, tg⟩ := good_step ok x (.inr h.nobatch) h.good d
    obtain ⟨nb, -⟩ := nobatch_step ok x h.good h.nobatch d st
    have none : r.1.2 = [] := (entries h.good x r m).resolve_right fun ⟨_, _, _, _, _, _, v, _, bt, _⟩ => h.nobatch.2 _ (List.mem_of_getElem? v) bt
    refine ⟨⟨u, nb, fun τ mτ => (tg τ mτ).elim (h.shut τ) fun t => t.elim id fun ⟨_, _, _, d', _, v, e⟩ bt => ?_, by rw [none, List.append_nil]; exact h.opened,
      h.once, h.bears⟩, by convert ln using 3; cases x <;> rfl, led_step ok x h.good d⟩
    exact (h.nobatch.2 _ (List.mem_of_getElem? v) (by rwa [e] at bt)).elim
theorem driven (hG : G.Fit) (o : Oracles) (p : Prog (Act G) Act.Reply α) : ∀ (m : ℕ) (z : Stand G), Law.Calls startsBatch p 0 →
    Law.Calls (· matches .move (.start ..)) p m → Driven z → At o (fun r => Driven r.2 ∧ r.2.w.runs.length ≤ z.w.runs.length + m ∧
      ∀ F k n, Law.Calls (leadsAt F k) p n → ledAt F k r.2.w ≤ ledAt F k z.w + n) (p.serve Stand.answer z) := by
  induction p with
  | ret a => exact fun m z _ _ u => at_pure ⟨u, Nat.le_add_right .., fun _ _ _ _ => Nat.le_add_right ..⟩
  | draw q k ih =>
    intro m z c₁ c₂ u r mr
    obtain ⟨b, hb, mr⟩ := (PMF.mem_support_bind_iff ..).1 mr
    exact (ih b m z (c₁ b hb) (c₂ b hb) u r mr).imp_right (·.imp_right fun v F k n c => v F k n (c b hb))
  | ask x k ih =>
    intro m z c₁ c₂ u
    have no : startsBatch x = false := by simpa using c₁.1
    refine at_bind (driven_step hG x no u) fun y ⟨u', ln, ld⟩ => (ih y.1 _ y.2 (by simpa [no] using c₁.2 y.1) (c₂.2 y.1) u').mono fun r w =>
      ⟨w.1, by have := c₂.1; have := w.2.1; dsimp only at *; omega, fun F k n c => ?_⟩
    have := w.2.2 F k _ (c.2 y.1); have := c.1; have := ld F k; omega
/-- After a set-up that leaves room, the counts of key generations and resharings keep their caps whichever parties fall, and no batch is led. -/
theorem driven_room (hG : G.Fit) (o : Oracles) {D : Driver G V} {n₀ M₀ S₀ M} (room : Room D n₀ M₀ S₀ M) : At o (fun r => Driven r.2 ∧ r.2.w.runs.length ≤ S₀ ∧
    ∀ F, ledAt F 0 r.2.w ≤ G.maxKeys ∧ ledAt F 1 r.2.w = 0 ∧ ledAt F 2 r.2.w ≤ G.maxReshares) (D.serve Stand.answer .init) :=
  (driven hG o D S₀ .init room.1 room.2.2.2.1 driven_init).mono fun _ ⟨u, ln, ld⟩ => ⟨u, ln.trans_eq (Nat.zero_add _), fun F =>
    ⟨(ld F 0 _ (room.2.2.2.2.1 F).1).trans_eq (Nat.zero_add _), u.nobatch.led F, (ld F 2 _ (room.2.2.2.2.1 F).2).trans_eq (Nat.zero_add _)⟩⟩
end MoulinMajority.Adaptive.Sessions
