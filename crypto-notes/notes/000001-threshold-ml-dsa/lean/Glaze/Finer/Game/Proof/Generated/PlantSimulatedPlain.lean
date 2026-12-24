import Glaze.Finer.Game.Proof.Generated.PlantSimulatedRel
-- A copy of `Glaze.Game.Proof.Generated.PlantSimulatedPlain` for cells of 11 bits and more signers.
/-! # The calls before a key is named -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Simulating
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Writing
variable {Γ : Setting} {R : ℕ} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ : ℕ} {X : Fin R → Full Γ}
  {m m' : Mach Γ R} {g : Plays Γ R} {i : Party Γ.ρ} {run : ℕ}

theorem Frame.secs (f : Frame m m') : secs m' = secs m := by obtain ⟨_, _, _, _, _, rfl, -⟩ := f; rfl
theorem of_low {α : Type} {p : OnHash Γ (α × Mach Γ R)} {p' : OnOffer Γ R (α × Lab Γ R)} (h : Ties test C X m g)
    (l : Side (Low m g) p (p'.serve (offers test C n Qr X) g)) : Side (After test C X) ((fun r => (r.1, r.2)) <$> p)
      (((fun r => (r.1, secs m, r.2)) <$> p').serve (offers test C n Qr X) g) := by
  rw [serve_map]
  exact l.map fun a b r => .inr ⟨r.1, Prod.ext r.2.2.2.secs.symm r.2.1, r.2.2.1 ▸ h.frame r.2.2.2⟩
theorem turn_hash (z) : Turn test C n Qr R₀ X (.hash z) := fun m g h a => by
  rw [machine_of test a]; exact .ask z fun r => .ret (.inr ⟨rfl, rfl, h⟩)
theorem turn_ora (z) : Turn test C n Qr R₀ X (.ora z) := fun m g h a => by
  rw [machine_of test a]; exact of_low h (ora_side none nofun m g)
theorem turn_ask (c) {x : Ask₅ Γ} (hx : ¬ x matches .coins ..) : Turn test C n Qr R₀ X (.ask c x) := fun m g h a => by
  rw [machine_of test a]; exact of_low h (ask_side c False hx m g)
theorem turn_read (z) : Turn test C n Qr R₀ X (.act i run (.ora z)) := fun m g h a => by
  rw [machine_of test a]
  simp only [feign, pretend₅, operate₅, ora₅, serve_map, serve_call, Functor.map_map, update_eq_self]
  have := of_low (n := n) (Qr := Qr) h (ora_side (hon := True) (z := z) (some i) (fun _ => by cases z <;> first | exact Bool.false_ne_true | cases a.2) m g)
  rwa [serve_map] at this
theorem turn_sign (x) : Turn test C n Qr R₀ X (.act i run (.sign x)) := fun m g h a => by
  rw [machine_of test a]
  simp only [answer, byCode, low, feign, pretend₅, operate₅, ask₅, serve_map, serve_call, Functor.map_map, update_eq_self]
  refine (ask_side (some i) True (x := .sign x) nofun m g).map ?_
  rintro a b ⟨e, e', rfl, f⟩
  have := h.frame f
  obtain ⟨_, _, _, _, _, f, -⟩ := f
  obtain ⟨a, m'⟩ := a; cases f
  simp only [Mach.before, update_eq_self]
  exact .inr ⟨e, Prod.ext rfl e', this⟩
theorem turn_check (l x) : Turn test C n Qr R₀ X (.act i run (.check l x)) := fun m g h a => by
  rw [machine_of test a]
  simp only [answer, byCode, low, feign, pretend₅, operate₅, ask₅, serve_map, serve_call, Functor.map_map, update_eq_self]
  refine (ask_side (some i) True (x := .check l x) nofun m g).map ?_
  rintro a b ⟨e, e', rfl, f⟩
  have := h.frame f
  obtain ⟨_, _, _, _, _, f, -⟩ := f
  obtain ⟨a, m'⟩ := a; cases f
  simp only [Mach.before, update_eq_self]
  exact .inr ⟨e, Prod.ext rfl e', this⟩
theorem secs_put {p} {s : Secrets Γ.ρ} (e : s.seeds = (m.secrets p).seeds) : secs m = fun q => { seeds := (update m.secrets p s q).seeds } :=
  funext fun q => by rw [update_apply]; split; exacts [by subst q; rw [e]; rfl, rfl]
theorem turn_toss : Turn test C n Qr R₀ X (.act i run .toss) := fun m g h a => by
  rw [machine_of test a]
  refine .left _ fun c => .both _ fun d _ => .ret (.inr ⟨rfl, Prod.ext ((update_eq_self ..).trans (secs_put (h.seeds _ a.2.2).symm)) rfl, ?_⟩)
  simp only [Mach.after, Mach.before, update_eq_self]
  have ne {v l k} (e : m.owner (v, l) = some k) : (l, k) ≠ (i, run) := fun c => (h.owner v l k e).1 (c ▸ a.2.2)
  exact { h with
    owner := fun v l k e => ⟨by simpa only [update_of_ne (ne e)] using (h.owner v l k e).1, (h.owner v l k e).2⟩
    seeds := fun p e => by
      have : p ≠ (i, run) := by rintro rfl; simp at e
      simp only [update_of_ne this] at e ⊢; exact h.seeds p e
    made := fun v l e => let ⟨r, k, x, y, z, w⟩ := h.made v l e; ⟨r, k, x, y, z, by simpa only [update_of_ne (ne z)] using w⟩
    tied := fun x r e e' => let ⟨c, y, z⟩ := h.tied x r e e'; ⟨c, y, { z with }⟩ }

/-! ## Seeds -/
variable (test i run) in
def core (x : Op₅ Γ) (s : SeedList Γ.ρ) : Calls₅ Γ (x.Ans × SeedList Γ.ρ) :=
  (fun r => (r.1, r.2.1.seeds)) <$> operate₅ test i run x ({ seeds := s }, fun _ => none)
def Seeding : Op₅ Γ → Prop | .deal _ | .digests _ => True | _ => False
theorem operate_core {x : Op₅ Γ} (h : Seeding x) (s L) : operate₅ test i run x (s, L) =
    (fun r => (r.1, { s with seeds := r.2 }, L)) <$> core test i run x s.seeds := by
  cases x with
  | deal v => simp only [core, operate₅, _root_.map_bind, map_pure]
  | digests v =>
    simp only [core, operate₅, _root_.map_bind]
    refine congrArg _ (funext fun seeds => ?_)
    split
    · simp only [Functor.map_map]
    · rfl
  | _ => exact h.elim
def loud : (Hash₃ Γ ⊕ Ora₅ Γ.ρ) ⊕ Ask₅ Γ → Bool | .inl (.inr (.digest ..)) => false | .inl _ | .inr (.coins ..) => true | .inr _ => false
theorem core_quiet {x : Op₅ Γ} (h : Seeding x) (s) : (core test i run x s).Calls loud 0 := by
  refine .map ?_
  cases x with
  | deal v => exact .sample_bind fun x => .bind (b := 0) (Plain.calls_across fun _ => .ite (.call_zero rfl 0) (.pure ..)) fun _ => .pure ..
  | digests v =>
    refine .bind (b := 0) (Plain.calls_across fun _ => .ite (.pure ..) (.call_zero rfl 0)) fun seeds => .ite (.map (Plain.calls_across fun U => ?_)) (.pure ..)
    cases seeds U
    exacts [.pure .., .call_zero rfl 0]
  | _ => exact h.elim
theorem quiet_side {α : Type} {p : Calls₅ Γ α} (h : p.Calls loud 0) (v) (m : Mach Γ R) (g) : Side (Low m g) (p.serve (low C 5 i v) m)
    ((p.serve (below₅ C (some i) True) (lab m)).serve (offers test C n Qr X) g) := by
  rw [serve_serve_pair, ← id_map (p.serve (low C 5 i v) m)]
  refine (Side.serve (I := fun m' (u : Lab Γ R × Plays Γ R) => u.1 = lab m' ∧ u.2 = g ∧ Frame m m') (fun y m' u q r => ?_) h ⟨rfl, rfl, .refl m⟩).map fun a b r => r
  obtain ⟨u, u'⟩ := u; obtain ⟨rfl, rfl, f⟩ := r
  rw [← id_map (low C 5 i v y m')]
  refine Side.map (P := Low m' u') ?_ fun a b r => ⟨r.1, r.2.1, r.2.2.1, f.trans r.2.2.2⟩
  rcases y with (z | z) | x
  · exact (q rfl).elim
  · cases z <;> first | exact (q rfl).elim | exact digest_side ..
  · exact ask_side _ _ (by cases x <;> first | exact Bool.false_ne_true | exact (q rfl).elim) ..
theorem Ties.seeded (h : Ties test C X m g) (a : m.sent (i, run) ≠ none) (s) :
    Ties test C X { m with secrets := update m.secrets (i, run) { m.secrets (i, run) with seeds := s } } g :=
  { h with
    seeds := fun p e => by
      have : p ≠ (i, run) := by rintro rfl; exact a e
      simp only [update_of_ne this]; exact h.seeds p e
    made := fun v l e => let ⟨r, k, x, y, z, w⟩ := h.made v l e; ⟨r, k, x, y, z, by
      by_cases c : (l, k) = (i, run)
      · cases c; simpa only [update_self] using w
      · simpa only [update_of_ne c] using w⟩
    tied := fun x r e e' => let ⟨c, y, z⟩ := h.tied x r e e'; ⟨c, y, { z with }⟩ }
theorem seeding_side {x : Op₅ Γ} (hx : Seeding x) (h : Ties test C X m g) (a : m.sent (i, run) ≠ none) (E) :
    Side (fun a b => a.1 = b.1.1 ∧ b.1.2 = (secs a.2, lab a.2) ∧ Ties test C X a.2 b.2 ∧ a.2.owner = m.owner ∧ a.2.sent = m.sent)
      (answer test C 5 X (.act i run x) m) ((feign test C E (.act i run x) (secs m, lab m)).serve (offers test C n Qr X) g) := by
  have l : answer test C 5 X (.act i run x) m = byCode test C 5 i run (fun _ => {}) x m := by cases x <;> first | exact hx.elim | rfl
  have r : pretend₅ test C E i run x (secs m (i, run), lab m) = (fun r => (r.1.1, r.1.2.1, r.2)) <$>
    (operate₅ test i run x (secs m (i, run), fun _ => none)).serve (below₅ C (some i) True) (lab m) := by cases x <;> first | exact hx.elim | rfl
  simp only [l, byCode, feign, r, operate_core hx, serve_map, Functor.map_map]
  refine (quiet_side (core_quiet hx _) _ m g).map ?_
  rintro ⟨⟨y, s⟩, m'⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, rfl, rfl, f⟩
  have := h.frame f
  obtain ⟨_, _, _, _, _, rfl, -⟩ := f
  refine ⟨rfl, Prod.ext (funext fun q => ?_) rfl, by simpa only [update_eq_self] using this.seeded a s, rfl, rfl⟩
  simp only [secs, update_apply]; split <;> rfl
theorem turn_deal (v) : Turn test C n Qr R₀ X (.act i run (.deal v)) := fun m g h a => by
  rw [machine_of test a, ← id_map (Prog.serve ..)]
  have sent : m.sent (i, run) ≠ none := by rw [a.2.1]; nofun
  refine (seeding_side (x := .deal v) trivial h sent _).map fun y b ⟨e, e', h, o, s⟩ => .inr ⟨e, e', ?_⟩
  have a := a.2.2; rw [← o] at a; rw [← s] at sent
  exact { h with
    owner := fun v' l k e => by
      simp only [Mach.after, update_apply] at e ⊢
      split at e
      · next c =>
        cases c; cases e
        exact ⟨sent, fun w e => by split at e; exacts [by simp_all, (a.1 w e).elim]⟩
      · refine ⟨(h.owner v' l k e).1, fun w e' => ?_⟩
        split at e'
        · next c => cases c; cases e'; exact (a.1 _ e).elim
        · exact (h.owner v' l k e).2 w e'
    made := fun v' l e => let ⟨r, k, x, y, z, w⟩ := h.made v' l e
      ⟨r, k, x, y, (update_of_ne (by rintro ⟨⟩; simp [a.2] at z) ..).trans z, w⟩
    tied := fun x r e e' => let ⟨c, y, z⟩ := h.tied x r e e'; ⟨c, y, { z with }⟩ }
theorem turn_digests (v) : Turn test C n Qr R₀ X (.act i run (.digests v)) := fun m g h a => by
  rw [machine_of test a, ← id_map (Prog.serve ..)]
  refine (seeding_side (x := .digests v) trivial h (h.owner _ _ _ a.2.1).1 _).map fun y b ⟨e, e', h, _⟩ => .inr ?_
  simp only [Mach.after]; split
  · exact ⟨e, e', h⟩
  · exact ⟨e, e', { h with tied := fun x r e e' => let ⟨c, y, z⟩ := h.tied x r e e'; ⟨c, y, { z with }⟩ }⟩

end Glaze.Game.Generated.Plant.Simulating
