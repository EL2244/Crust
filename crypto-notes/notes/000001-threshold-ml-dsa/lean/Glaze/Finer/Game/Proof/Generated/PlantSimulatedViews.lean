import Glaze.Finer.Game.Proof.Generated.PlantSimulatedPlain
-- A copy of `Glaze.Game.Proof.Generated.PlantSimulatedViews` for cells of 11 bits and more signers.
/-! # Coins, commitments, checks and loads -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Simulating
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Writing
variable {Γ : Setting} {R : ℕ} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ : ℕ} {X : Fin R → Full Γ}
  {m m' : Mach Γ R} {g : Plays Γ R} {i : Party Γ.ρ} {run : ℕ}

theorem Ties.write (h : Ties test C X m g) {z : Ora₅ Γ.ρ} (e : z matches .coin .. | .commit ..) (a) :
    Ties test C X { m with table := update m.table z a } g := h.frame ⟨_, _, _, _, _, rfl, .put (.inr e) _, fun _ => le_rfl⟩
theorem Ties.numbered (h : Ties test C X m g) (hi : i ∉ C) {v} (d : Due C m v) (salt κ) (r : Fin R) (hr : r = m.count)
    (c : Clean m.table v (coinsOf m v) (X r).1.1.1 salt) :
    Ties test C X { counted m v r with table := plant C m.toLab v (Generated.early C (X r).1) salt κ } g := by
  have old {v' r'} (e : m.number v' = some r') : update m.number v (some r) v' = some r' :=
    (update_of_ne (by rintro rfl; rw [d.2.1] at e; cases e) ..).trans e
  have lasts : Lasts m.table (plant C m.toLab v (Generated.early C (X r).1) salt κ) := by
    refine ⟨fun v' k a e => ?_, fun rho a e => ?_⟩ <;> simp only [plant] <;> rw [if_neg]
    · exact e
    · rintro ⟨rfl, rfl⟩; exact nomatch e.symm.trans c.1
    · exact e
    · rintro rfl; exact nomatch e.symm.trans c.2.1
  exact { h with
    number := fun v' r' e => by
      simp only [counted] at e ⊢
      by_cases a : v' = v
      · subst a; rw [update_self] at e; cases e
        refine ⟨by omega, fun w e => by_contra fun ne => ?_, salt, ?_, ?_⟩
        · rw [update_of_ne ne] at e; have := (h.number w _ e).1; omega
        · simp only [plant, update_self]; rw [if_pos ⟨trivial, rfl⟩]; rfl
        · simp only [plant]; rw [if_pos (by rfl)]; rfl
      · rw [update_of_ne a] at e
        obtain ⟨x, y, s, z, w⟩ := h.number v' r' e
        refine ⟨by omega, fun w e => y w ?_, s, by rw [update_of_ne a]; exact lasts.1 _ _ _ z, lasts.2 _ _ w⟩
        rw [update_apply] at e; split at e
        · cases e; omega
        · exact e
    made := fun v' l e => let ⟨r', k, x, y⟩ := h.made v' l e; ⟨r', k, old x, y⟩
    passed := fun l x e => let ⟨r', y, z⟩ := h.passed l x e; ⟨r', old y, z⟩
    free := fun r' e => let ⟨v', y, z⟩ := h.free r' e; ⟨v', old y, z⟩
    tied := fun x r' e e' => by
      obtain ⟨r₀, c, a, b, z⟩ := h.game hi e
      cases (old a).symm.trans e'
      exact ⟨c, b, { z with }⟩ }
theorem turn_coin (v) : Turn test C n Qr R₀ X (.act i run (.coin v)) := fun m g h a => by
  rw [machine_of test a]
  show Side _ (_ <$> answer test C 5 X (.act i run (.coin v)) m) _
  rw [answer_coin test C (by decide)]
  simp only [feign, pretend₅, serve_map, serve_seq, serve_sample, _root_.map_bind, _root_.bind_map_left]
  refine .both _ fun c _ => ?_
  have f := h.write (z := .coin i c) rfl (some (v i).digest)
  have h' : Ties test C X (Writing.tossed m i run v c) g := { f with tied := fun x r e e' => let ⟨c, y, z⟩ := f.tied x r e e'; ⟨c, y, { z with }⟩ }
  by_cases d : Due C (Writing.tossed m i run v c) v
  · rw [numbering, dif_pos (by exact d), dif_pos (by exact d)]
    refine .both _ fun salt _ => .both _ fun κ _ => .ret ?_
    by_cases k : Clean (Writing.tossed m i run v c).table v (coinsOf (Writing.tossed m i run v c) v) (X ⟨m.count, d.2.2⟩).1.1.1 salt
    · refine .inr ⟨rfl, Prod.ext (update_eq_self ..) rfl, ?_⟩
      have := h'.numbered a.1 d salt κ ⟨m.count, d.2.2⟩ rfl k
      exact { this with tied := fun x r e e' => let ⟨c, y, z⟩ := this.tied x r e e'; ⟨c, y, { z with }⟩ }
    · exact .inl (.inr k)
  · rw [numbering, dif_neg (by exact d), dif_neg (by exact d)]
    exact .ret (.inr ⟨rfl, Prod.ext (update_eq_self ..) rfl, h'⟩)
theorem turn_commit (t salt A) : Turn test C n Qr R₀ X (.act i run (.commit t salt A)) := fun m g h a => by
  obtain ⟨hi, o, hn, hm, -⟩ := id a
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hn
  obtain ⟨-, -, s, h₁, h₂⟩ := h.number _ r hr
  obtain ⟨m', e, e'⟩ := Commit.answer_commit (test := test) (C := C) (i := i) (run := run) (k := 5) (X := X) (salt' := salt) (A' := A) h₁ h₂
  rw [machine_of test a]
  show Side _ (_ <$> answer test C 5 X (.act i run (.commit t salt A)) m) _
  rw [e', if_pos (by decide), show m'.number (t.step 1) = some r from e ▸ hr]
  subst e
  refine .both _ fun d _ => .ret (.inr ⟨rfl, Prod.ext ((update_eq_self ..).trans (secs_put rfl)) rfl, ?_⟩)
  have none : m.parts (t.step 1) = none := by
    cases e : m.parts (t.step 1); exacts [rfl, ((h.late _ _ e).2.1 i hi hm).elim]
  have named {x} (m' : Mach Γ R) (e₁ : m'.parts = m.parts) (e₂ : m'.echo = m.echo) (y) (e₃ : m'.seed = update m.seed (t.step 1) y) :
      Named C m' x ↔ Named C m x := exists_congr fun p => by
    rw [e₁]; refine and_congr_right fun e => ?_
    simp only [target, e₂, e₃, update_of_ne (show x.first ≠ t.step 1 by rintro c; rw [c, none] at e; cases e)]
  exact { h with
    seeds := fun p e => by
      have : p ≠ (i, run) := by rintro rfl; exact (h.owner _ _ _ o).1 e
      exact (congrArg Secrets.seeds (update_of_ne this ..)).trans (h.seeds p e)
    made := fun v l e => by
      simp only [Mach.after, Mach.halt] at e ⊢
      by_cases c : (v, l) = (t.step 1, i)
      · cases c; exact ⟨r, run, hr, by rw [update_self], o, by rw [update_self]; rfl, by rw [update_self]⟩
      · rw [update_of_ne c] at e
        obtain ⟨r', k, x, y, z, w⟩ := h.made v l e
        have : (l, k) ≠ (i, run) := by rintro ⟨⟩; exact c (by rw [(h.owner _ _ _ o).2 v z])
        refine ⟨r', k, x, ?_, z, by simpa only [update_of_ne this] using w⟩
        rw [update_apply]; split
        · next b => subst b; cases hr.symm.trans x; rfl
        · exact y
    late := fun v p e => let ⟨x, y, z⟩ := h.late v p e; ⟨x, fun l hl => by
      simp only [Mach.after, update_apply]; split; exacts [nofun, y l hl], z⟩
    keys := fun l x => ⟨(h.keys l x).1, fun e => ⟨((h.keys l x).2 e).1, (named _ (by rfl) (by rfl) _ rfl).2 ((h.keys l x).2 e).2⟩⟩
    tied := fun x r e e' => let ⟨c, y, z⟩ := h.tied x r ((named _ (by rfl) (by rfl) _ rfl).1 e) e'; ⟨c, y, { z with }⟩ }
/-- The secrets of the run that owns a settled view. -/
theorem Ties.held (h : Ties test C X m g) (hi : i ∉ C) {x} (s : Named C m x) (o : m.owner (x.first, i) = some run) :
    ∃ r, m.number x.first = some r ∧ (m.secrets (i, run)).key = own (X r).1.2.1 i ∧
      (m.secrets (i, run)).pair = fun l => (X r).1.2.2 (min i l) (max i l) := by
  obtain ⟨p, e, -⟩ := s
  obtain ⟨r, k, a, -, b, c⟩ := h.made _ i ((h.late _ p e).2.1 i hi)
  cases o.symm.trans b
  exact ⟨r, a, c⟩
theorem turn_test (u : Unweighted Γ.Δ) (x) : Turn test C n Qr R₀ X (.act i run (.test x)) := fun m g h a => by
  obtain ⟨r, hr, key, -⟩ := h.held a.1 (h.named a.1 a.2.2) a.2.1
  rw [machine_of test a]
  simp only [feign, pretend₅, show (lab m).number x.first = some r from hr]
  have e : Clear Γ.Δ test (shift (m.secrets (i, run)).key (centredPair x.u)) i = Clear Γ.Δ test (X r).1.2.1 i := key ▸ clear_iff u ..
  refine .ret (.inr ⟨e.trans (by simp [a.1]), ?_⟩)
  simp only [Mach.after, Mach.before, update_eq_self]; split
  · next ok => exact ⟨rfl, { h with
      passed := fun l y b => by
        rcases b with ⟨⟨⟩⟩ | b
        exacts [⟨r, hr, e ▸ ok⟩, h.passed l y b]
      tied := fun x r e e' => let ⟨c, y, z⟩ := h.tied x r e e'; ⟨c, y, { z with }⟩ }⟩
  · exact ⟨rfl, h⟩
theorem turn_load (x) : Turn test C n Qr R₀ X (.act i run (.load x)) := fun m g h a => by
  have nm := h.named a.1 a.2.2.1
  obtain ⟨r, hr, key, pair⟩ := h.held a.1 nm a.2.1
  rw [machine_of test a]
  refine .ret (.inr ⟨rfl, Prod.ext ((update_eq_self ..).trans (secs_put rfl)) rfl, ?_⟩)
  simp only [Mach.after, Mach.before, update_eq_self]
  exact { h with
    keys := fun l y => by
      by_cases c : (l, y) = (i, x)
      · cases c; simpa using ⟨a.2.2.2.1, nm⟩
      · have : update m.keys i (update (m.keys i) x (some (((x.k, {}, { key := shift (m.secrets (i, run)).key (centredPair x.u), pair := (m.secrets (i, run)).pair }),
            fun _ => none), 0, fun _ => none))) l y = m.keys l y := by
          rw [update_apply]; split
          · next b => subst b; exact update_of_ne (by rintro rfl; exact c rfl) ..
          · rfl
        simp only [this, Set.mem_insert_iff, c, false_or]; exact h.keys l y
    tied := fun y r' e e' => by
      obtain ⟨c, b, z⟩ := h.tied y r' e e'
      refine ⟨c, b, { z with state := fun l hl => ?_ }⟩
      obtain ⟨u, w⟩ := z.state l hl
      refine ⟨u, w.trans ?_⟩
      by_cases b : l = i
      · subst b
        by_cases b' : y = x
        · subst b'; cases hr.symm.trans e'
          simp only [update_self, a.2.2.2.2, Option.getD, reset, key, pair, own, shift, update_idem, dealt]
        · simp only [update_self, update_of_ne b']
      · simp only [update_of_ne b] }

end Glaze.Game.Generated.Plant.Simulating
