import Refine.GyreHelpedBatch.Proof.Play.Hashed.Numbers
/-! # Digests that a request reads, and the counts of the record -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {α β σ : Type} {u : (s : Spot c) → s.V} {ω : Table c.p lock} {τ : Bool} {t t' t'' : Trace c} {B B' B'' : Back c}
  {F F' : Inp → Prop} {w : Where c}

/-- The reads grow, and new digests of the function are at inputs in `F`. -/
def Within (F : Inp → Prop) (t t' : Trace c) : Prop := t.read ⊆ t'.read ∧ (∀ z, Spot.dig z ∈ t'.read → Spot.dig z ∈ t.read ∨ F z) ∧
  ∀ r z, Spot.hid r (.dig z) ∈ t'.read → Spot.hid r (.dig z) ∈ t.read
theorem Within.refl (t : Trace c) : Within F t t := ⟨fun _ h => h, fun _ => .inl, fun _ _ h => h⟩
theorem Within.trans (h : Within F t t') (h' : Within F t' t'') : Within F t t'' :=
  ⟨fun _ m => h'.1 (h.1 m), fun z m => (h'.2.1 z m).elim (h.2.1 z) .inr, fun r z m => h.2.2 r z (h'.2.2 r z m)⟩
theorem Within.mono (h : Within F t t') (i : ∀ z, F z → F' z) : Within F' t t' := ⟨h.1, fun z m => (h.2.1 z m).imp_right (i z), h.2.2⟩
abbrev Digs (u : (s : Spot c) → s.V) (τ : Bool) (F : Inp → Prop) (p : Traced c α) : Prop := Keeps u τ (Within F) p
namespace Digs
theorem pure (a : α) : Digs u τ F (Pure.pure a) := fun _ _ _ g => (go_pure.1 g).2 ▸ .refl _
theorem bind {p : Traced c α} {f : α → Traced c β} (h : Digs u τ F p) (h' : ∀ a, Digs u τ F (f a)) : Digs u τ F (p >>= f) :=
  fun _ _ _ g => let ⟨a, _, g1, g2⟩ := go_bind.1 g; (h _ _ _ g1).trans (h' a _ _ _ g2)
theorem use {s : Spot c} (h : ∀ z, s = .dig z → F z) (h' : ∀ r z, s ≠ .hid r (.dig z) := by nofun) : Digs u τ F (use s) := fun _ _ _ g => (go_use.1 g).2 ▸
  ⟨List.subset_cons_self _ _, fun z m => (List.mem_cons.1 m).elim (fun e => .inr (h z e.symm)) .inl, fun r z m => (List.mem_cons.1 m).resolve_left (h' r z).symm⟩
theorem fresh (s : Spot c) : Digs u τ F (fresh s) := fun _ _ _ g => (go_fresh.1 g).2 ▸ .refl _
theorem draw (l : PMF α) : Digs u τ F (draw l) := fun _ _ _ g => go_draw.1 g ▸ .refl _
theorem flag (P) : Digs u τ F (flag P) := fun _ _ _ g => go_flag.1 g ▸ .refl _
theorem hidden (r z) : Digs u τ F (hidden r z) := by cases r; exacts [draw _, fresh _]
theorem frontAt (n z) : Digs u τ F (frontAt n z) := by unfold Hashed.frontAt; split_ifs; exacts [Steady.map (fresh _), draw _]
theorem each {n : ℕ} {f : Fin n → Traced c α} (h : ∀ i, Digs u τ F (f i)) : Digs u τ F (each n f) := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact bind (h 0) fun _ => bind (ih fun i => h _) fun _ => pure _
theorem pairsAt {Γ : Type} [Fintype Γ] [Nonempty Γ] (r P d) (f : Stream → Γ) : Digs u τ F (pairsAt r P d f) :=
  each fun _ => each fun _ => Steady.ite (Steady.map (hidden _ _)) (draw _)
theorem serve {Q : Type} {R : Q → Type} {h : (x : Q) → σ → Traced c (R x × σ)} (hh : ∀ x s, Digs u τ F (h x s)) (p : Prog Q R α) (s : σ) :
    Digs u τ F (serveT h p s) := fun t a _ g =>
  serves_keep (a := a.1) (s' := a.2) (fun _ x => Within F t x) (fun x s _ _ _ _ i g => i.trans (hh x s _ _ _ g)) (.refl t) g
theorem takeCells (r ρ j rid C) : Digs u τ F (takeCells r ρ j rid C) := fun t _ _ g =>
  (takeCells_keep (fun _ x => Within F t x) (fun _ _ _ _ _ _ _ i g => i.trans (hidden _ _ _ _ _ g)) (.refl t) g).1
theorem digAt {z} (h : F z) : Digs u τ F (digAt z) := Steady.map (use fun _ e => Spot.dig.inj e ▸ h)
theorem probe (r z v) : Digs u τ F (probe r z v) := fun t a t' g => by
  unfold Go Hashed.probe at g
  split_ifs at g
  · cases g; exact .refl _
  · exact bind (use nofun) (fun _ => flag _) t a t' g
theorem macOf (r x) : Digs u τ F (macOf r x) := by
  unfold Hashed.macOf; split; exacts [Steady.map (use nofun), Steady.map (use nofun), pure _]
theorem mapM {ι : Type} {f : ι → Traced c α} (h : ∀ i, Digs u τ F (f i)) (l : List ι) : Digs u τ F (l.mapM f) := by
  induction l with
  | nil => exact pure _
  | cons i l ih => rw [List.mapM_cons (m := StateT (Trace c) (Reads c))]; exact bind (h i) fun _ => bind ih fun _ => pure _
end Digs
/-- The places of a request are read at inputs in `F`, and the name of a batch too if `j`. -/
structure Spots (u : (s : Spot c) → s.V) (τ : Bool) (F : Inp → Prop) (j : Bool) (w : Where c) : Prop where
  coin : ∀ V t, Digs u τ F (w.coinIn V t)
  gate : ∀ y, Digs u τ F (w.lockIn y)
  named : Digs u τ F w.labelIn
  link : Digs u τ F w.link
  rid : j → Digs u τ F w.rid
theorem spots_none {j} : Spots u τ F j (.none : Where c) := ⟨fun _ _ => .pure _, fun _ => .pure _, .pure _, .pure _, fun _ => .pure _⟩
theorem Spots.cached {j} (W : Spots u τ F j w) (x T) : Digs u τ F (cached w x T) := by
  rcases x with y | x
  · exact y.elim
  simp only [Hashed.cached]
  split
  · exact Digs.pure _
  refine Steady.map ?_
  rcases x with ⟨y | y, t⟩ | y | _ | d | d | d
  · exact Digs.bind (W.coin _ _) fun _ => Digs.frontAt _ _
  · exact Digs.draw _
  · exact Digs.bind (W.gate _) fun _ => Digs.frontAt _ _
  · exact Digs.bind W.named fun l => by cases l; exacts [Digs.draw _, Steady.map (Digs.hidden _ _)]
  all_goals exact Digs.bind W.link fun _ => Digs.pairsAt _ _ _ _
theorem Spots.back {j} (W : Spots u τ F j w) {mv : Move c.p lock} (h : isJoin mv → j) (B) : Digs u τ F (back ω w mv B) := by
  have run {γ} (p : Host c γ) (T) : Digs u τ F (serveT (Hashed.cached w) p T) := Digs.serve W.cached p T
  unfold Hashed.back
  split
  · refine Digs.bind (run _ _) fun y => ?_
    split
    · exact Digs.bind (W.rid (h rfl)) fun _ => Digs.bind (Digs.takeCells _ _ _ _ _) fun _ => Digs.pure _
    · exact Digs.pure _
  · dsimp only
    split_ifs
    · exact Digs.bind W.link fun _ => Digs.bind (Digs.hidden _ _) fun _ => Digs.bind (Digs.flag _) fun _ => Digs.bind (Digs.pure _) fun _ => Digs.bind (run _ _) fun _ => Digs.pure _
    · exact Digs.bind (Digs.pure _) fun _ => Digs.bind (run _ _) fun _ => Digs.pure _
  · exact Digs.bind (run _ _) fun _ => Digs.pure _

/-- Moves that add no process and no nonce. -/
def calmMove : Move c.p lock → Bool | .start .. | .nonce _ => false | _ => true
def Lens (s s' : Rec c) : Prop := s'.batches.length = s.batches.length ∧ s'.nonces.length = s.nonces.length
theorem answer_lens {T : Tab c} {g s s'} {mv : Move c.p lock} {v} (h : calmMove mv) (un : Under T (answerAt g ω mv s) (v, s')) : Lens s s' := by
  have proc {mv m v} (u : Under T (procStep GyreHelped.expand slots (fun _ _ _ _ v => v) ω mv m s) (v, s')) : Lens s s' := by
    rcases m with m | m
    swap; · have := u.leaves (keyStep_untouched mv m); exact ⟨congrArg _ this.batches, congrArg _ this.nonces⟩
    refine u.leaves (P := fun y => Lens s y.2) ?_
    unfold procStep
    dsimp only
    split
    · split
      · exact leaves_map _ (leaves_all _ fun _ => ⟨List.length_set, rfl⟩)
      · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  replace un := un.answer
  cases mv with
  | start | nonce => cases h
  | deal m _ | take m _ _ | send m | shown m _ | echo m | pass m | lists m _ | sealed m _ | toss m => exact proc un
  | join m ns =>
    simp only [answer, answerWith, under_pure] at un
    obtain ⟨-, rfl⟩ := Prod.mk.inj un
    split
    · split_ifs; exacts [⟨List.length_set, rfl⟩, ⟨rfl, rfl⟩]
    · exact ⟨rfl, rfl⟩
  | accept i lab named =>
    simp only [answer, answerWith, under_pure] at un
    split at un
    · split_ifs at un <;> cases un <;> first | exact ⟨rfl, List.length_set⟩ | exact ⟨rfl, rfl⟩
    · cases un; exact ⟨rfl, rfl⟩
  | _ =>
    refine un.leaves (P := fun y => Lens s y.2) ?_
    simp only [answer, answerWith]
    repeat' first
      | exact ⟨rfl, rfl⟩
      | refine leaves_map _ (leaves_all _ fun _ => ?_)
      | refine leaves_bind_all _ fun _ => ?_
      | split
      | (show Lens s (ite _ _ _ : _ × Rec c).2; split_ifs)
/-- A part of a request that keeps the counts and reads digests only in `F`. -/
def Hush (F : Inp → Prop) (B : Back c) (t : Trace c) (B' : Back c) (t' : Trace c) : Prop := Lens B.s B'.s ∧ Within F t t'
theorem Hush.refl : Hush F B t B t := ⟨⟨rfl, rfl⟩, .refl _⟩
theorem Hush.trans (h : Hush F B t B' t') (h' : Hush F B' t' B'' t'') : Hush F B t B'' t'' :=
  ⟨⟨h'.1.1.trans h.1.1, h'.1.2.trans h.1.2⟩, h.2.trans h'.2⟩
theorem Hush.mono (h : Hush F B t B' t') (i : ∀ z, F z → F' z) : Hush F' B t B' t' := ⟨h.1, h.2.mono i⟩
/-- Calls that start a process, make a nonce, join (unless `j`) or hash. -/
def noisy (j : Bool) : Call c → Bool
  | .inl mv => !calmMove mv || (isJoin mv && !j)
  | .inr (.inl (.dig _)) | .inr (.inr (_, .dig _)) => true
  | _ => false
theorem hush_call {j} (W : Spots u τ F j w) {x : Call c} (h : noisy j x = false) {v} (g : Go u τ (serve ω w x B) t (v, B') t') : Hush F B t B' t' := by
  rcases x with mv | x
  · simp only [noisy, Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_false_imp] at h
    obtain ⟨-, -, _, un⟩ := back_under g
    exact ⟨answer_lens h.1 un, W.back h.2 B _ _ _ g⟩
  · obtain ⟨a, g₁, e⟩ := go_map.1 g
    cases e
    refine ⟨⟨rfl, rfl⟩, (?_ : Digs u τ F (own x)) _ _ _ g₁⟩
    rcases x with (z | z | z) | ⟨r, z | z | z⟩
    · cases h
    · exact .use nofun
    · exact Digs.bind (Digs.use nofun) fun _ => Steady.map (Digs.use nofun)
    · cases h
    · exact .use nofun
    · exact .use nofun
theorem hush_serve {j} (W : Spots u τ F j w) {p : Steps c α} (h : p.Calls (noisy j) 0) {a} (g : Go u τ (serveT (serve ω w) p B) t (a, B') t') :
    Hush F B t B' t' := by
  induction p generalizing B t with
  | ret b => obtain ⟨-, rfl, rfl⟩ := serves_pure.1 g; exact .refl
  | draw l k ih => obtain ⟨v, g⟩ := serves_draw.1 g; exact ih v (h v) g
  | ask x k ih =>
    obtain ⟨v, B₁, t₁, g1, g2⟩ := serves_ask.1 g
    have e : noisy j x = false := by have := h.1; cases e : noisy j x <;> simp_all
    exact (hush_call W e g1).trans (ih v (by simpa [e] using h.2 v) g2)
theorem served_leaves {Q : Type} {R : Q → Type} {h : (x : Q) → σ → Traced c (R x × σ)} {p : Prog Q R α} {P : α → Prop} (l : Leaves P p) {s a s'}
    (g : Go u τ (serveT h p s) t (a, s') t') : P a := by
  induction p generalizing s t with
  | ret b => obtain ⟨rfl, -⟩ := serves_pure.1 g; exact l
  | draw _ k ih => obtain ⟨v, g⟩ := serves_draw.1 g; exact ih v (l v) g
  | ask x k ih => obtain ⟨v, _, _, -, g⟩ := serves_ask.1 g; exact ih v (l v) g
/-- Each call keeps the model's side solid and growing. -/
theorem solid_serve {p : Steps c α} {a} (S : Solid ω B) (g : Go u τ (serveT (serve ω w) p B) t (a, B') t') :
    Solid ω B' ∧ B.T.Le B'.T ∧ B.C.Le B'.C ∧ Extends B.s B'.s :=
  serves_keep (fun B₁ _ => Solid ω B₁ ∧ B.T.Le B₁.T ∧ B.C.Le B₁.C ∧ Extends B.s B₁.s) (fun x _ _ _ _ _ ⟨a, b, d, e⟩ g => by
    rcases x with mv | x
    · exact ⟨(a.back g).1, b.trans (back_under g).1, d.trans (back_under g).2.1, e.trans (a.back g).2⟩
    · obtain ⟨_, -, f⟩ := go_map.1 g; cases f; exact ⟨a, b, d, e⟩) ⟨S, .refl _, .refl _, .refl _⟩ g

/-! ## Quiet parts of the reduction -/
variable {j : Bool} {key : Keys c}
theorem quiet_play {mv : Move c.p lock} (h : noisy j (.inl mv) = false) : (play mv).Calls (noisy j) 0 := .call_zero h 0
theorem quiet_fetch {r : Run c.p} {l : List (Point × Bool)} (h : ∀ x ∈ l, ∀ z, x.1 ≠ .dig z) : (fetch r l).Calls (noisy j) 0 := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    obtain ⟨z, o⟩ := x
    refine Prog.Calls.bind (a := 0) (b := 0) (.ite (.call_zero ?_ 0) (.call_zero ?_ 0)) fun _ => (ih fun y hy => h y (List.mem_cons_of_mem _ hy)).map
    all_goals cases z with
      | dig z => exact absurd rfl (h _ List.mem_cons_self z)
      | _ => rfl
theorem quiet_moves {p : Moves c α} (h : p.Calls (fun mv => noisy j (.inl mv)) 0) : (moves p).Calls (noisy j) 0 :=
  Prog.Calls.via (k := 1) (m := 0) (g := play) (o := fun mv => noisy j (.inl mv)) (fun mv => (Prog.Calls.call (o := noisy j) (.inl mv)).mono (by simp)) h
theorem bought_val {e : Entry c} : ∀ x ∈ bought key e, ∀ z, x.1 ≠ .dig z := by
  intro x hx z
  simp only [bought, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := hx
  nofun
theorem third_cases {s : Rec c} {a i psi psi'} : (∃ s', ∀ g, answerAt g ω (.round3 a i psi psi') s = pure (none, s')) ∨
    ∀ g, Leaves (·.1.isSome) (answerAt g ω (.round3 a i psi psi') s) := by
  simp only [answerAt]
  split
  · split_ifs
    · show (∃ s', ∀ g, (ite _ _ _) = _) ∨ ∀ g, Leaves _ (ite _ _ _)
      split_ifs
      · exact .inr fun g => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => rfl
      · exact .inl ⟨_, fun _ => rfl⟩
    · exact .inl ⟨_, fun _ => rfl⟩
  · exact .inl ⟨_, fun _ => rfl⟩
/-- A round 3 that gives nothing reads nothing. -/
theorem third_none {a i psi psi'} (g : Go u τ (back ω w (.round3 a i psi psi') B) t (none, B') t') : t' = t := by
  obtain ⟨-, x, t₁, r, h⟩ := go_third g
  rcases third_cases (ω := tableOf ω B.C) (s := B.s) (a := a) (i := i) (psi := psi) (psi' := psi') with ⟨s', e⟩ | e
  · rcases h with ⟨go, -⟩ | ⟨-, -, rfl⟩
    · exact absurd (by rw [e]; rfl) go
    · rw [e] at r; exact (serves_pure.1 r).2.2.symm
  · cases served_leaves (e x) r
end Refine.GyreHelpedBatch.Play.Hashed
