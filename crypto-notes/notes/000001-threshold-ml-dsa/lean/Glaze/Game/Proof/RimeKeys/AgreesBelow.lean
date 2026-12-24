import Glaze.Game.Proof.RimeKeys.AgreesEffects
import Glaze.Game.Proof.RimeKeys.Tools
import Glaze.Game.Proof.Generated.PlantAgreesReal
/-! # Calls in order: until it stops, the machine with samples is level 1 -/
noncomputable section
namespace Glaze.Game.RimeKeys.Plant.Order
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Generated.Plant (Hash₃ OnHash)
open Generated.Plant.Order (lv_bind lv_all lv_seq lv_map lv_mono lv_pure lv_ite lv_keeps)
variable {Γ : Setting} {R : ℕ}
variable {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {j : Party Γ.ρ} {n : Numbers} {Qr : ℕ} {runs : Party Γ.ρ → ℕ} {X : Fin R → Made Γ.ρ}
  {m m' : Mach Γ R} {e : Extra Γ} {i : Party Γ.ρ} {run : ℕ}
attribute [local irreducible] samples piece seeded

/-- The party has hidden an image on the view. -/
def Has (m : Mach Γ R) (p : Entries Γ.ρ × Party Γ.ρ) : Prop := (∃ t h, m.made p = some (t, some h)) ∨ p ∈ m.shown
variable (test) in
/-- The samples give the pieces. -/
structure Tied (m : Mach Γ R) (e : Extra Γ) : Prop where
  op : ∀ p, m.sent p = none → m.op p = 0
  owner : ∀ v i run, m.owner (v, i) = some run → m.sent (i, run) ≠ none
  free : ∀ p, m.owner p = none → ¬ Has m p
  held : ∀ v i run, m.owner (v, i) = some run → Has m (v, i) → piece test (e.drawn (i, run)) = some (m.piece (i, run))
  boxes : ∀ i x p, m.boxes (i, x) = some p → (e.sealed (i, x)).bind (x.load test i) = some p
theorem Tied.same (h : Tied test m e) (e₁ : m'.sent = m.sent) (e₂ : m'.op = m.op) (e₃ : m'.owner = m.owner) (e₄ : m'.made = m.made)
    (e₅ : m'.shown = m.shown) (e₆ : m'.piece = m.piece) (e₇ : m'.boxes = m.boxes) : Tied test m' e := by
  have has (p) : Has m' p = Has m p := by simp only [Has, e₄, e₅]
  exact ⟨by rw [e₁, e₂]; exact h.op, by rw [e₁, e₃]; exact h.owner, by simp only [e₃, has]; exact h.free,
    by simp only [e₃, has, e₆]; exact h.held, by rw [e₇]; exact h.boxes⟩
theorem Tied.frame (h : Tied test m e) (f : Frame m m') : Tied test m' e := by
  obtain ⟨-, _, _, _, _, -, rfl⟩ := f; exact h.same rfl rfl rfl rfl rfl rfl rfl
theorem Tied.toss (h : Tied test m e) (free : m.sent (i, run) = none) (f : Frame { m with op := update m.op (i, run) 0 } m') (d) :
    Tied test (m'.after (.act i run .toss) d) { e with drawn := update e.drawn (i, run) 0 } := by
  obtain ⟨-, _, _, _, _, -, rfl⟩ := f
  have ne {v l r} (o : m.owner (v, l) = some r) : (l, r) ≠ (i, run) := fun c => h.owner v l r o (c ▸ free)
  refine ⟨fun p a => ?_, fun v l r o => ?_, h.free, fun v l r o a => (congrArg _ (update_of_ne (ne o) ..)).trans (h.held v l r o a), h.boxes⟩
  · have a : update m.sent (i, run) (some d) p = none := a
    have c : p ≠ (i, run) := by rintro rfl; simp at a
    exact (update_of_ne c ..).trans (h.op p (by rwa [update_of_ne c] at a))
  · exact (update_of_ne (ne o) ..).trans_ne (h.owner v l r o)
theorem Tied.coin (h : Tied test m e) {v} (sent : m.sent (i, run) = some (v i).digest) (free : m.owner (v, i) = none) (c) :
    Tied test (m.after (.act i run (.coin v)) c) e := by
  have back {p r} (o : update m.owner (v, i) (some run) p = some r) : p = (v, i) ∧ r = run ∨ m.owner p = some r := by
    by_cases c : p = (v, i)
    · subst c; rw [update_self] at o; exact .inl ⟨rfl, (Option.some.inj o).symm⟩
    · exact .inr (by rwa [update_of_ne c] at o)
  refine ⟨h.op, fun v' l r o => ?_, fun p o => h.free p ?_, fun v' l r o a => ?_, h.boxes⟩
  · obtain ⟨b, b'⟩ | o := back o
    · cases b; cases b'; exact sent.trans_ne nofun
    · exact h.owner v' l r o
  · have o : update m.owner (v, i) (some run) p = none := o
    rwa [update_of_ne (by rintro rfl; simp at o)] at o
  · obtain ⟨b, -⟩ | o := back o
    · exact (h.free _ free (b ▸ a)).elim
    · exact h.held v' l r o a
theorem has_made {p q : Entries Γ.ρ × Party Γ.ρ} {t o} (a : Has { m with made := update m.made q (some (t, o)) } p) :
    p = q ∧ o ≠ none ∨ Has m p := by
  obtain ⟨t', h, a⟩ | a := a
  · by_cases c : p = q
    · subst c
      have a : update m.made p (some (t, o)) p = some (t', some h) := a
      rw [update_self] at a; cases a; exact .inl ⟨rfl, nofun⟩
    · exact .inr (.inl ⟨t', h, (update_of_ne c ..).symm.trans a⟩)
  · exact .inr (.inr a)
theorem Tied.missed (h : Tied test m e) (t salt A) : Tied test (m.after (.act i run (.hide t salt A)) none) e :=
  ⟨h.op, h.owner, fun p o a => h.free p o ((has_made a).resolve_left fun c => c.2 rfl),
    fun v l r o a => h.held v l r o ((has_made a).resolve_left fun c => c.2 rfl), h.boxes⟩
theorem Tied.hid (h : Tied test m e) {t : Trail Γ.ρ} (own : m.owner (t.step 1, i) = some run) {d p} (hp : piece test d = some p) {op}
    (f : Frame { m with piece := update m.piece (i, run) p, op := update m.op (i, run) op } m') (salt A a) :
    Tied test (m'.after (.act i run (.hide t salt A)) a) { e with drawn := update e.drawn (i, run) d } := by
  obtain ⟨-, _, _, _, _, -, rfl⟩ := f
  refine ⟨fun q a => (update_of_ne (by rintro rfl; exact h.owner _ _ _ own a) ..).trans (h.op q a), h.owner, fun q o a => ?_,
    fun v l r o a => ?_, h.boxes⟩
  · obtain ⟨rfl, -⟩ | a := has_made a
    exacts [(nomatch own.symm.trans o), h.free q o a]
  · show piece test (update e.drawn (i, run) d (l, r)) = some (update m.piece (i, run) p (l, r))
    by_cases c : (l, r) = (i, run)
    · rw [c, update_self, update_self, hp]
    · rw [update_of_ne c, update_of_ne c]
      obtain ⟨b, -⟩ | a := has_made a
      · cases b; exact (c (by rw [Option.some.inj (own.symm.trans o)])).elim
      · exact h.held v l r o a
theorem Tied.before (h : Tied test m e) (y) : Tied test (m.before j y) e := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩ <;> try exact h
  cases x <;> try exact h
  simp only [Mach.before]; split
  exacts [h.same rfl rfl rfl rfl rfl rfl rfl, h]
theorem Tied.opens (h : Tied test m e) {t : Trail Γ.ρ} (has : Has m (t.step 1, i)) (a) : Tied test (m.after (.act i run (.open t)) a) e := by
  have back {p} (a : Has { m with shown := insert (t.step 1, i) m.shown } p) : Has m p := by
    obtain a | rfl | a := a
    exacts [.inl a, has, .inr a]
  exact ⟨h.op, h.owner, fun p o a => h.free p o (back a), fun v l r o a => h.held v l r o (back a), h.boxes⟩
theorem Tied.loads (h : Tied test m e) {x : Data Γ.ρ} (a : m.Allows C j n Qr runs (.act i run (.keep x))) :
    x.load test i (e.drawn (i, run)) = some (m.piece (i, run)) := by
  rw [Data.load, h.held _ _ _ a.2.1 (.inr a.2.2.1)]
  exact Option.filter_eq_some_iff.2 ⟨rfl, decide_eq_true a.2.2.2.2.1⟩
theorem Tied.keep (h : Tied test m e) {x : Data Γ.ρ} (l : x.load test i (e.drawn (i, run)) = some (m.piece (i, run))) :
    Tied test { m with boxes := update m.boxes (i, x) (some (m.piece (i, run))) } { e with sealed := update e.sealed (i, x) (some (e.drawn (i, run))) } := by
  refine ⟨h.op, h.owner, h.free, h.held, fun i' x' p a => ?_⟩
  have a : update m.boxes (i, x) (some (m.piece (i, run))) (i', x') = some p := a
  show (update e.sealed (i, x) (some (e.drawn (i, run))) (i', x')).bind _ = _
  by_cases c : (i', x') = (i, x)
  · cases c; rw [update_self] at a ⊢; exact l.trans a
  · rw [update_of_ne c] at a ⊢; exact h.boxes i' x' p a
theorem Tied.after (h : Tied test m e) {x : Op₇ Γ} (q : x matches .load _ | .session ..) (a) : Tied test (m.after (.act i run x) a) e := by
  cases x <;> try cases q
  · exact h.same rfl rfl rfl rfl rfl rfl rfl
  · cases a <;> exact h.same rfl rfl rfl rfl rfl rfl rfl

/-- A call in order keeps the tie. -/
theorem plain_tied (y) (fits : Fits C j n Qr runs m y) (h : Tied test m e) :
    Leaves (fun r => Tied test r.2.1 r.2.2) (plain test C j n Qr runs X y (m, e)) := by
  have sign (l x) : Tied test (signing m l x) e := h.same rfl rfl rfl rfl rfl rfl rfl
  have a := fits.1
  rw [plain, halt_eq fits.1]
  refine lv_map ?_
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · exact lv_map (lv_map (lv_all _ fun _ => h))
  · exact lv_map (lv_mono (read_spec m z) fun r hr => h.frame hr.1)
  · exact lv_map (lv_map (lv_all _ fun _ => h.same rfl rfl rfl rfl rfl rfl rfl))
  cases x with
  | ora z => exact lv_map (lv_mono (read_spec m z) fun r hr => h.frame hr.1)
  | sign u => exact sign i u
  | check l u => exact h
  | toss =>
    refine lv_seq _ fun c => lv_map (lv_mono (read_spec _ _) fun r hr => h.toss a.2.2 (.trans ?_ hr.1) _)
    exact ⟨fun _ _ h => h, _, _, _, _, rfl, rfl⟩
  | coin v =>
    refine lv_map ?_
    rw [show m.before j _ = m from rfl, answer_coin]
    refine lv_pure ?_
    have num (c) : Tied test (numberAt j v c m) e ∧ (numberAt j v c m).sent = m.sent ∧ (numberAt j v c m).owner = m.owner := by
      unfold numberAt; split
      exacts [⟨h.same rfl rfl rfl rfl rfl rfl rfl, rfl, rfl⟩, ⟨h, rfl, rfl⟩]
    dsimp only; split
    · exact (num _).1.coin ((num _).2.1 ▸ a.2.1) ((num _).2.2 ▸ a.2.2.2.1) _
    · exact h.coin a.2.1 a.2.2.2.1 _
  | hide t salt A =>
    have f := fits.2 i run t salt A rfl
    have h₀ : Tied test { m with seed := update m.seed (t.step 1) (salt, f.choose, A) } e := h.same rfl rfl rfl rfl rfl rfl rfl
    rw [show m.before j _ = m from rfl, reply, seeded_pos f]
    refine lv_seq _ fun d => ?_
    rcases hp : piece test d with _ | p
    · exact h₀.missed (i := i) (run := run) t salt A
    · exact lv_seq _ fun op => lv_map (lv_mono (read_spec _ _) fun r hr => h₀.hid a.2.1 hp hr.1 salt A _)
  | «open» t =>
    refine lv_map ?_
    rw [answer_open]
    refine (h.before _).opens (run := run) ?_ 0
    simp only [Mach.before]; split <;> exact .inl ⟨_, _, a.2.2.2.2⟩
  | keep x =>
    refine lv_pure ?_
    rw [show m.before j _ = m from rfl, if_neg (by rw [h.loads a]; nofun)]
    exact h.keep (h.loads a)
  | load x =>
    rw [show m.before j _ = m from rfl, reply]
    cases (e.sealed (i, x)).bind (x.load test i)
    · exact h.after (i := i) (run := run) (x := .load x) rfl False
    · exact lv_map (lv_mono (keys_still m ..) fun _ s => (h.frame (s.states _).1).after (i := i) (run := run) (x := .load x) rfl True)
  | session x y => exact lv_map (lv_mono (session_still x y) fun r hr => (h.frame hr.1).after (x := .session x y) rfl _)

theorem front_found {t : Trail Γ.ρ} {salt A} (f : ∃ rho, Found m (t.step 1) (salt, rho, A)) :
    front t salt A m = pure (seeded m (t.step 1) salt A) := by
  have g := f.choose_spec
  rw [seeded_pos f, front, Mach.read, g.1, Option.elim_some, pure_bind, Mach.read]
  dsimp only
  rw [show m.table (.matrix f.choose) = some A from g.2, Option.elim_some, map_pure, halt_of _ (by simp)]
/-- A call in order is answered as at level 1. -/
theorem plain_same (y) (fits : Fits C j n Qr runs m y) (h : Tied test m e) :
    ((fun r => (r.1, r.2.1)) <$> plain test C j n Qr runs X y (m, e)).Same (machine test C j n Qr runs 1 X y m) := by
  have a := fits.1
  rw [plain, halt_eq a, machine_of test a, Functor.map_map]
  refine .trans (.of_eq (Functor.map_map (fun r : y.Ans × St Γ R => (r.1, r.2.1)) (fun r => (r.1, r.2.after y r.1)) _).symm) (Prog.Same.map ?_ _)
  have other {y : Inner Γ} {m : Mach Γ R} (e' : reply test C j X y (m, e) = (fun r => (r.1, r.2, e)) <$> answer test C j 1 X y m) :
      ((fun r : y.Ans × St Γ R => (r.1, r.2.1)) <$> reply test C j X y (m, e)).Same (answer test C j 1 X y m) :=
    .of_eq (by rw [e', Functor.map_map]; exact id_map _)
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · exact other rfl
  · exact other rfl
  · exact other rfl
  cases x with
  | toss =>
    refine .of_eq ?_
    rw [show m.before j _ = m from rfl, reply, answer, if_neg (by omega), _root_.map_bind, ← h.op _ a.2.2, update_eq_self]
    exact congrArg _ (funext fun c => (Functor.map_map ..).trans (id_map _))
  | hide t salt A =>
    rw [show m.before j _ = m from rfl, reply, answer_hide, front_found (fits.2 i run t salt A rfl), pure_bind, if_neg (by omega), _root_.map_bind]
    refine .trans (.of_eq (congrArg _ (funext fun d => ?_))) (Prog.Same.sample_map _ _ _).symm
    cases piece test d
    · rfl
    · rw [Option.elim_some, Option.elim_some, cover, if_neg (by omega), _root_.map_bind]
      exact congrArg _ (funext fun c => Functor.map_map ..)
  | keep x =>
    refine .of_eq ?_
    rw [show m.before j _ = m from rfl, reply, if_neg (by rw [h.loads a]; nofun)]; rfl
  | load x =>
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 a.2.2.1
    rw [show m.before j _ = m from rfl, reply, h.boxes i x p hp, Option.elim_some, Functor.map_map, answer, ← bind_pure_comp]
    refine Generated.Plant.Order.same_right_of (keys_still m i x.salt) fun ⟨pair, m₁⟩ s => .of_eq ?_
    obtain ⟨⟨-, _, _, _, _, -, rfl⟩, -⟩ := s
    simp only [hp, Option.getD_some, show ¬ 4 ≤ 1 by omega, if_false]
  | _ => exact other rfl

theorem below : Below test C j n Qr runs X := by
  intro α σ H φ stop D s
  have start : Tied test ({} : Mach Γ R) {} := ⟨fun _ _ => rfl, nofun, fun _ _ a => a.elim (fun ⟨_, _, a⟩ => nomatch a) id, nofun, nofun⟩
  generalize ({} : Mach Γ R) = m, ({} : Extra Γ) = e at start ⊢
  induction D using Prog.induction_do generalizing m e s with
  | hp a => simp only [serve_pure, mean_lawWith_pure, le_refl]
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq]; exact mean_mono _ fun b _ => ih b s m e start
  | hc y k ih =>
    simp only [serve_seq, serve_call, mean_lawWith_seq]
    by_cases f : Fits C j n Qr runs m y
    · rw [← plain_same y f start σ H s, mean_lawWith_map]
      exact mean_mono _ fun r hr => ih r.1.1 r.2 r.1.2.1 r.1.2.2 (lawWith_leaves (plain_tied y f start) s r hr)
    · refine (mean_le _ fun r hr => mean_le _ fun r' hr' => (stop _ ?_).le).trans zero_le
      exact lawWith_leaves (lv_keeps (I := fun u : St Γ R => u.1.stop) (fun y u s => (effects y u.1 u.2).2 (.inl s)) _
        (lawWith_leaves ((effects y m e).2 (.inr f)) s r hr)) _ r' hr'

end Glaze.Game.RimeKeys.Plant.Order
