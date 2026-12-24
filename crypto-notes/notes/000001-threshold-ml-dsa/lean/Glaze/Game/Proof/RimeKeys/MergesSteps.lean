import Glaze.Game.Proof.RimeKeys.MergesRel
import Glaze.Game.Proof.Argument.Argues.Tools
/-! # Calls that both levels answer alike -/
noncomputable section
namespace Glaze.Game.RimeKeys.Merging
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Plant
open Generated.Plant (Hash₃ OnHash)
open Generated.Plant.Writing (leaves_bind leaves_all leaves_map leaves_mono leaves_serve)

/-! ## Programs under fixed oracles -/
section Fixed
variable {Q α β γ δ : Type} {V : Q → Type} (g : (z : Q) → V z)
/-- Each result that can occur meets `P`. -/
def Sure (P : α → Prop) (p : Prog Q V α) : Prop := ∀ r ∈ (fixed g p).support, P r
/-- A test of `p` lies below each test of `p'` that dominates it along `P`. -/
def Pairs (P : α → β → Prop) (p : Prog Q V α) (p' : Prog Q V β) : Prop :=
  ∀ (F : α → ℝ≥0∞) (F' : β → ℝ≥0∞), (∀ a b, P a b → F a ≤ F' b) → mean (fixed g p) F ≤ mean (fixed g p') F'
variable {g} {P P' : α → Prop} {S : β → Prop} {p : Prog Q V α}
theorem Sure.of_leaves (h : Leaves P p) : Sure g P p := fun r hr => by
  rw [fixed_eq_lawWith, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr; exact lawWith_leaves h _ y hy
theorem Sure.bind {f : α → Prog Q V β} (h : Sure g P p) (hf : ∀ a, P a → Sure g S (f a)) : Sure g S (p >>= f) := fun r hr => by
  rw [fixed_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨a, ha, hr⟩ := hr; exact hf a (h a ha) r hr
theorem Sure.pure {a : α} (h : P a) : Sure g P (Pure.pure a : Prog Q V α) := .of_leaves h
theorem Sure.map {f : α → β} (h : Sure g P p) (hf : ∀ a, P a → S (f a)) : Sure g S (f <$> p) := h.bind (f := fun a => Pure.pure (f a)) fun a e => .pure (hf a e)
theorem Sure.mono (h : Sure g P p) (i : ∀ a, P a → P' a) : Sure g P' p := fun r hr => i r (h r hr)
theorem Sure.and (h : Sure g P p) (h' : Sure g P' p) : Sure g (fun a => P a ∧ P' a) p := fun r hr => ⟨h r hr, h' r hr⟩
theorem Sure.sample (l : PMF α) : Sure g (· ∈ l.support) (Common.sample l : Prog Q V α) := fun r hr => by rwa [fixed_sample] at hr
theorem Sure.serve {Q' σ : Type} {V' : Q' → Type} {h : (x : Q') → σ → Prog Q V (V' x × σ)} {ok : Q' → Prop} {J : σ → Prop}
    (hh : ∀ x s, ok x → J s → Sure g (fun r => J r.2) (h x s)) {p : Prog Q' V' α} (hp : Sess.Runs ok P p) {s} (hs : J s) :
    Sure g (fun r => P r.1 ∧ J r.2) (p.serve h s) := fun r hr => hp.law hh hs r (Argument.Host.fixed_serve g h p s ▸ hr)
theorem Pairs.maps {T : γ → δ → Prop} {f : α → γ} {f' : α → δ} (h : Sure g (fun a => T (f a) (f' a)) p) : Pairs g T (f <$> p) (f' <$> p) := fun F F' le => by
  rw [fixed_map, fixed_map, mean_map, mean_map]; exact mean_mono _ fun a ha => le _ _ (h a ha)
theorem Pairs.pinned {T : α → β → Prop} {p' : Prog Q V β} {a b} (h : Sure g (· = a) p) (h' : Sure g (· = b) p') (t : T a b) : Pairs g T p p' :=
  fun F F' le => mean_le _ fun r hr => le_mean _ fun r' hr' => by rw [h r hr, h' r' hr']; exact le a b t
end Fixed

variable {Γ : Setting} {R : ℕ} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {j : Party Γ.ρ} {n : Numbers} {Qr : ℕ} {runs : Party Γ.ρ → ℕ}
  {X : Fin R → Made Γ.ρ} {m : Mach Γ R} {μ : Joint Γ} {g : (z : Hash₃ Γ) → Hashes₃ Γ z}

/-! ## The shared states ride along -/
theorem read_up (z) : (up m μ).read z = (fun r => (r.1, up r.2 μ)) <$> m.read z := by
  unfold Mach.read; rw [show (up m μ).table = m.table from rfl]; cases m.table z <;> rfl
theorem ask_up (c x) : (up m μ).ask C c x = (fun r => (r.1, up r.2 μ)) <$> m.ask C c x := by simp only [Mach.ask, Functor.map_map]; rfl
theorem numbering_up (v c) : numbering j 4 X v c (up m μ) = (up · μ) <$> numbering j 3 X v c m := by
  unfold numbering; rw [show (up m μ).count = m.count from rfl]; split <;> rfl
theorem front_up (t salt A) : Plant.front t salt A (up m μ) = (up · μ) <$> Plant.front t salt A m := by
  simp only [Plant.front, read_up, _root_.bind_map_left, _root_.map_bind, Functor.map_map]; rfl
theorem cover_up (i run t A p) : Plant.cover 4 j i run t A (up m μ) p = (fun r => (r.1, up r.2 μ)) <$> Plant.cover 3 j i run t A m p := by
  simp only [Plant.cover, Nat.reduceLeDiff, true_and]; split
  · rfl
  · simp only [_root_.map_bind, Functor.map_map]
    exact congrArg _ (funext fun op => (congrArg _ (read_up (m := { m with piece := update m.piece (i, run) p, op := update m.op (i, run) op }) _)).trans
      (Functor.map_map ..))
/-- Neither a load nor a step of a session. -/
def Plain : Plant.Inner Γ → Prop | .act _ _ (.load _) | .act _ _ (.session ..) => False | _ => True
theorem answer_up {y} (h : Plain y) : Plant.answer test C j 4 X y (up m μ) = (fun r => (r.1, up r.2 μ)) <$> Plant.answer test C j 3 X y m := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · simp only [Plant.answer, Functor.map_map]
  · exact read_up z
  · exact ask_up c x
  cases x with
  | ora z => exact read_up z
  | sign x => exact ask_up _ (.sign x)
  | check l x => exact ask_up _ (.check l x)
  | toss =>
    simp only [Plant.answer, Nat.reduceLeDiff, true_and]; split
    · rfl
    · rw [_root_.map_bind]; exact congrArg _ (funext fun c => read_up (m := { m with coin := update m.coin (i, run) c }) _)
  | coin v =>
    by_cases e : i = j
    · subst e
      simp only [answer_coin, Nat.reduceLeDiff, if_true, _root_.map_bind, Functor.map_map]
      exact congrArg _ (funext fun c => (congrArg _ (numbering_up (m := m.write (.coin i c) (v i).digest) v c)).trans (Functor.map_map ..))
    · rw [Plant.answer, Plant.answer, if_neg e, if_neg e]; rfl
  | hide t salt A =>
    simp only [answer_hide, front_up, Nat.reduceLeDiff, le_refl, if_true, _root_.bind_map_left, _root_.map_bind, pure_bind]
    refine congrArg _ (funext fun m => ?_)
    rw [show (up m μ).number = m.number from rfl]
    generalize Option.bind _ _ = o; cases o
    exacts [rfl, cover_up ..]
  | «open» t => simp only [Plant.answer, Nat.reduceLeDiff, true_and]; split <;> rfl
  | keep x => rfl
  | load x | session x y => cases h
theorem allows_up (y) : (up m μ).Allows C j n Qr runs y ↔ m.Allows C j n Qr runs y := by
  rcases y with _ | _ | ⟨c, x⟩ | ⟨i, run, x⟩ <;> try cases x
  all_goals rfl
theorem before_up (y) : (up m μ).before j y = up (m.before j y) μ := by
  rcases y with _ | _ | _ | ⟨i, run, x⟩ <;> try rfl
  cases x <;> first | rfl | (simp only [Mach.before]; split <;> rfl)
theorem after_up (y a) : (up m μ).after y a = up (m.after y a) μ := by
  rcases y with _ | _ | _ | ⟨i, run, x⟩ <;> try rfl
  cases x <;> first | rfl | (cases a <;> rfl)

/-! ## What lasts -/
theorem read_keeps (z) : Leaves (fun r => Keeps m r.2) (m.read z) := by
  unfold Mach.read; cases m.table z
  exacts [fun _ => { Keeps.refl m with }, .refl m]
theorem ideal_taken {bad c} (y : Ask₃ Γ) (z : Ideal Γ) : ∀ r ∈ (ideal₂ bad c y.1 z).support, ∀ id i,
    (∃ p ∈ z.coins id, i ∈ p.taken) → ∃ p ∈ r.2.coins id, i ∈ p.taken := by
  obtain ⟨y, hy⟩ := y
  intro r hr id i ⟨p, hp, hi⟩
  cases y with
  | make id' S B last named =>
    rw [(PMF.mem_support_pure_iff ..).1 hr]; dsimp only; split
    · next t => exact ⟨p, (update_of_ne (by rintro rfl; exact nomatch hp.symm.trans t.2.1) ..).trans hp, hi⟩
    · exact ⟨p, hp, hi⟩
  | take id' S B =>
    simp only [ideal₂] at hr; split at hr
    · next l q e =>
      split at hr
      · obtain ⟨u, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
        rw [(PMF.mem_support_pure_iff ..).1 hr]
        by_cases c : id = id'
        · subst c; cases hp.symm.trans e; exact ⟨_, update_self .., mem_insert_of_mem hi⟩
        · exact ⟨p, (update_of_ne c ..).trans hp, hi⟩
      · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact ⟨p, hp, hi⟩
    · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact ⟨p, hp, hi⟩
  | _ => cases hy
theorem ask_coins (c x y) : m.ask C c (.coins x y) = if m.board.Certified x then (fun r => (r.1, { m with board := { m.board with
    coins := update m.board.coins x r.2 } })) <$> sample (ideal₂ (· ∈ C) c y.1 (m.board.coins x)) else (·.1, m) <$> sample (ideal₂ (· ∈ C) c y.1 {}) := by
  rw [Mach.ask, board]; split <;> rfl
theorem key_keeps (i salt l) : Leaves (fun r => Keeps m r.2 ∧ r.2.board.keys (salt, min i l, max i l) = some r.1) (m.ask C (some i) (.key salt l)) := by
  simp only [Mach.ask, board, Option.elim_some, cell]
  rcases e : m.board.keys (salt, min i l, max i l) with _ | a
  · refine fun a => ⟨{ Keeps.refl m with keys := fun y s h => ?_ }, by simp⟩
    have c : y ≠ (salt, min i l, max i l) := fun c => nomatch (c ▸ h).symm.trans e
    simpa [c] using h
  · exact ⟨.refl m, e⟩
theorem ask_keeps (c x) : Sure g (fun r => Keeps m r.2) (m.ask C c x) := by
  cases x with
  | sign x => cases c <;> exact .pure { Keeps.refl m with }
  | check l x => exact .pure (.refl m)
  | key salt l => cases c; exacts [.pure (.refl m), .of_leaves (leaves_mono (key_keeps ..) fun _ => And.left)]
  | coins x y =>
    rw [ask_coins]; split
    · refine (Sure.sample _).map fun r hr => { Keeps.refl m with taken := fun i x' id h => ?_ }
      by_cases e : x' = x
      · subst e; simpa only [Taken, update_self] using ideal_taken y _ r hr id i h
      · simpa only [Taken, update_of_ne e] using h
    · exact (Sure.sample _).map fun _ _ => .refl m
theorem numbering_keeps (v c) : Leaves (fun r => r.stop ∨ Keeps m r) (numbering j 3 X v c m) := by
  unfold numbering; split
  swap; · exact .inr (.refl m)
  refine fun salt => (Classical.em _).symm.imp (fun d => .inr d) fun d => { Keeps.refl m with keys := fun y s h => (if_neg fun e => ?_).trans h }
  obtain ⟨_, a, b⟩ := y
  cases e.1; exact nomatch (d.2.2 a b).symm.trans h
theorem answer_keeps {y} (h : Plain y) (a : ∀ i run x, y = .act i run (.keep x) → m.boxes (i, x) = none) : Sure g (fun r => r.2.stop ∨ Keeps m r.2) (Plant.answer test C j 3 X y m) := by
  have all {γ : Type} (p : OnHash Γ γ) : Leaves (fun _ => True) p := leaves_all _ fun _ => trivial
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · exact .of_leaves (leaves_any _ fun _ => .inr (.refl m))
  · exact .of_leaves (leaves_mono (read_keeps z) fun _ => .inr)
  · exact (ask_keeps c x).mono fun _ => .inr
  cases x with
  | ora z => exact .of_leaves (leaves_mono (read_keeps z) fun _ => .inr)
  | sign x => exact (ask_keeps _ (.sign x)).mono fun _ => .inr
  | check l x => exact (ask_keeps _ (.check l x)).mono fun _ => .inr
  | toss =>
    refine .of_leaves ?_
    rw [Plant.answer]; split
    exacts [leaves_any _ fun _ => .inr (.refl m), leaves_bind (all _) fun c _ => leaves_mono (read_keeps (.coin i c)) fun _ k => .inr { k with }]
  | coin v =>
    refine .of_leaves ?_
    by_cases e : i = j
    · subst e; rw [answer_coin]
      exact leaves_bind (all _) fun c _ => leaves_map (numbering_keeps v c) fun _ k => k.imp_right fun k => { k with }
    · rw [Plant.answer, if_neg e]; exact .inr (.refl m)
  | hide t salt A =>
    refine .of_leaves ?_
    rw [answer_hide]
    refine leaves_bind (P := Keeps m) (leaves_bind (read_keeps _) fun _ a => leaves_map (read_keeps _) fun _ b => { a.trans b with }) fun m' b =>
      leaves_bind (all _) fun p _ => ?_
    cases p
    · exact .inr b
    · rw [Option.elim_some, Plant.cover]; split
      exacts [leaves_any _ fun _ => .inr { b with }, leaves_bind (all _) fun _ _ => leaves_map (read_keeps _) fun _ k => .inr (b.trans { k with })]
  | «open» t => refine .of_leaves ?_; rw [Plant.answer]; split; exacts [leaves_any _ fun _ => .inr { Keeps.refl m with }, .inr (.refl m)]
  | keep x =>
    exact .pure (.inr { Keeps.refl m with boxes := fun y s e =>
      (update_of_ne (by rintro rfl; exact nomatch (a _ _ _ rfl).symm.trans e) ..).trans e })
  | load x | session x y => cases h
theorem before_keeps (y) : Keeps m (m.before j y) := by
  rcases y with _ | _ | _ | ⟨i, run, x⟩ <;> try exact .refl m
  cases x <;> first | exact .refl m | (simp only [Mach.before]; split <;> exact { Keeps.refl m with })
theorem after_keeps {y} (h : Plain y) (a) : Keeps m (m.after y a) := by
  rcases y with _ | _ | _ | ⟨i, run, x⟩ <;> try exact .refl m
  cases x <;> first | exact { Keeps.refl m with } | cases h

end Glaze.Game.RimeKeys.Merging
