import Graupel.Proof.Resharing.OutNovel
open Common.Hop
/-! # Graupel across resharing: which places of a machine may still read coins -/
noncomputable section
namespace Graupel.Reshare.Out
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Tab avg avg_pure lazy_map laws right)
open Common.Hop (play val raise)
open Common (Nothing Layer Game)
open Common (via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_via serve_kept serve_then serve_map map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed leaves_then leaves_via)
open Graupel.Out (leaves_fixed leaves_mono play_le avg_serve serve_onto)
open scoped ENNReal
open Graupel.Out (Slot slot callSlot Uses runOwes batchOwes Shifts Fine step_fine start_fine shift)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT EK α β τ : Type}

/-! ## Slots -/
/-- A draw of a run reads a slot of the run's string. -/
def drawSlot (fresh : Seed) : Draw → Slot
  | .nonce => (fresh, .coinOpener, 0) | .blinds => (fresh, .wideNoise, 0) | .bytes => (fresh, .narrowNoise, 0)
def keySlot : KeyCall L CT → Option Slot | .sign _ x => slot x | .draw _ f d _ => some (drawSlot f d) | _ => none
def slotted : Ask E L CT → Bool | .key x => (keySlot x).isSome | _ => false
/-- A call adds its slot to the list, or nothing. -/
def Notes (x : KeyCall L CT) (t t' : τ × List Slot) : Prop := t'.2 = t.2 ∨ ∃ k ∈ keySlot x, t'.2 = k :: t.2
variable {F : Prims E L kem.CT} {u : Trace E L × τ × List Slot} {l : List Slot}
theorem uses_runs {p : Code E α} {S : Set Slot} {P : α → Prop} (h : Uses p S P) (e : u.2.2 = l) (d : ∀ t ∈ S, t ∉ l) (nd : l.Nodup) :
    Runs F Notes (p.via signing) u fun a u => P a ∧ u.2.2.Nodup ∧ ∀ t ∈ u.2.2, t ∈ l ∨ t ∈ S := by
  induction p generalizing S u l with
  | ret a => exact ⟨h, e ▸ nd, fun t m => .inl (e ▸ m)⟩
  | draw q k ih => exact fun b _ => ih b (h b) e d nd
  | ask x k ih =>
    have same (y) {u' : Trace E L × τ × List Slot} (e : u'.2.2 = l) : Runs F Notes ((k y).via signing) u'
        fun a u => P a ∧ u.2.2.Nodup ∧ ∀ t ∈ u.2.2, t ∈ l ∨ t ∈ S :=
      (ih y (h.2 y) e (fun t m => d t m.1) nd).mono fun _ _ v => ⟨v.1, v.2.1, fun t m => (v.2.2 t m).imp id (·.1)⟩
    rcases x with z | x | ⟨j, x⟩
    · exact fun y => same y e
    · exact same _ e
    · rintro y t (n | ⟨a, m, n⟩)
      · exact same y (n.trans e)
      · have aS := h.1 a m
        refine (ih y (h.2 y) (n.trans (congrArg _ e)) (fun t m' b => ?_) (List.nodup_cons.2 ⟨d a aS, nd⟩)).mono
          fun _ _ v => ⟨v.1, v.2.1, fun t m => ?_⟩
        · rcases List.mem_cons.1 b with rfl | b
          exacts [m'.2 m, d t m'.1 b]
        · rcases v.2.2 t m with b | b
          · rcases List.mem_cons.1 b with rfl | b; exacts [.inr aS, .inl b]
          · exact .inr b.1
theorem unread {p : Steps E L kem.CT α} (q : Law.Calls slotted p 0) (e : u.2.2 = l) : Runs F Notes p u fun _ u => u.2.2 = l :=
  runs_quiet q (fun _ _ _ s => s) (fun x u y t z s n => n.elim (·.trans s) fun ⟨k, m, _⟩ => by
    simp only [slotted, show keySlot x = some k from m] at z; cases z) e

theorem unread_then {p : Steps E L kem.CT α} {f : α → Steps E L kem.CT β} {P} (q : Law.Calls slotted p 0) (e : u.2.2 = l)
    (h : ∀ a u', u'.2.2 = l → Runs F Notes (f a) u' P) : Runs F Notes (p >>= f) u P := (unread q e).bind h
theorem unread_map {p : Steps E L kem.CT α} {f : α → β} {P} (q : Law.Calls slotted p 0) (e : u.2.2 = l)
    (h : ∀ a u', u'.2.2 = l → P (f a) u') : Runs F Notes (f <$> p) u P := (unread q e).map h
theorem runs_key {Next : KeyCall L kem.CT → τ → τ → Prop} {u : Trace E L × τ} {x} {f : x.Ans → Steps E L kem.CT α} {P}
    (h : ∀ y t, Next x u.2 t → Runs F Next (f y) (drawn u.1 x y, t) P) : Runs F Next (keys x >>= f) u P := h
theorem runs_hash {Next : KeyCall L kem.CT → τ → τ → Prop} {u : Trace E L × τ} {x} {f : Digest → Steps E L kem.CT α} {P}
    (h : Runs F Next (f (F.hash (.inr x))) (hashed u.1 (.inr x), u.2) P) : Runs F Next (digestOf x >>= f) u P := h
theorem runs_ite {Next : KeyCall L kem.CT → τ → τ → Prop} {u : Trace E L × τ} {b : Prop} {_ : Decidable b}
    {p p' : Steps E L kem.CT α} {P} (h : b → Runs F Next p u P) (h' : ¬ b → Runs F Next p' u P) :
    Runs F Next (if b then p else p') u P := by split_ifs with c; exacts [h c, h' c]

/-! ## Places -/
def stageOwes : Stage L → Slot → Prop
  | .greeted o .., t | .joined o _, t => t.1 = o.fresh ∧ t.2.1 ≠ .coinOpener
  | _, _ => False
abbrev Place := ℕ ⊕ Digest ⊕ ℕ
def owed (c : Core E L) : Place → Slot → Prop
  | .inl r, t => ∃ s ∈ c.held, runOwes (s.run r) t
  | .inr (.inl d), t => ∃ s ∈ c.held, batchOwes (s.batch d) t
  | .inr (.inr r), t => stageOwes (c.runs r) t
/-- The step read slots of S, and the places D that it changed owe only slots that they owed or that are new. -/
def Shifted (c : Core E L) (New S : Set Slot) (c' : Core E L) : Prop := ∃ D : Place → Prop,
  (∀ t ∈ S, t ∈ New ∨ ∃ π, D π ∧ owed c π t) ∧ (∀ π, ¬ D π → owed c' π = owed c π) ∧
  (∀ π, D π → ∀ t, owed c' π t → t ∉ S ∧ (t ∈ New ∨ ∃ π, D π ∧ owed c π t)) ∧
  ∀ π π', D π → D π' → ∀ t, owed c' π t → owed c' π' t → π = π'
variable (F τ) in
def Shifting (c : Core E L) (New : Set Slot) (p : Steps E L kem.CT (Moved E L kem.CT)) : Prop :=
  ∀ (u : Trace E L × τ × List Slot), u.2.2.Nodup → (∀ t, (t ∈ New ∨ ∃ π, owed c π t) → t ∉ u.2.2) →
    Runs F Notes p u fun y u' => ∃ S, Shifted c New S y.2 ∧ u'.2.2.Nodup ∧ ∀ t ∈ u'.2.2, t ∈ u.2.2 ∨ t ∈ S
variable {c c' : Core E L} {r : ℕ} {New S : Set Slot}
theorem shifted_sign {s s' : State E} (held : c.held = some s) (src : ∀ t ∈ S, t ∈ New ∨ runOwes (s.run r) t)
    (h : Shifts s r New S s') : Shifted c New S { c with held := some s' } := by
  obtain ⟨o, runs, batches, each⟩ := h
  have back (t) (m : runOwes (s.run r) t ∨ batchOwes (o.bind s.batch) t) :
      ∃ π, (π = .inl r ∨ ∃ d, o = some d ∧ π = .inr (.inl d)) ∧ owed c π t := by
    rcases m with m | m
    · exact ⟨_, .inl rfl, s, held, m⟩
    · rcases o with _ | b
      exacts [m.elim, ⟨_, .inr ⟨b, rfl, rfl⟩, s, held, m⟩]
  refine ⟨fun π => π = .inl r ∨ ∃ d, o = some d ∧ π = .inr (.inl d), fun t m => (src t m).imp id fun h => back t (.inl h),
    fun π d => ?_, fun π d t h => ?_, fun π π' d d' t h h' => ?_⟩
  · funext t
    rcases π with a | a | a
    · simp only [owed, held, Option.mem_def, Option.some.injEq, exists_eq_left', runs a fun e => d (.inl (by rw [e]))]
    · simp only [owed, held, Option.mem_def, Option.some.injEq, exists_eq_left', batches a fun e => d (.inr ⟨a, e, rfl⟩)]
    · rfl
  · have now : runOwes (s'.run r) t ∨ batchOwes (o.bind s'.batch) t := by
      rcases d with rfl | ⟨d, rfl, rfl⟩ <;> obtain ⟨_, ⟨⟩, h⟩ := h
      exacts [.inl h, .inr h]
    exact ⟨((each t).1 now).1, ((each t).1 now).2.imp id (back t)⟩
  · rcases d with rfl | ⟨d, rfl, rfl⟩ <;> rcases d' with rfl | ⟨d', e, rfl⟩ <;> obtain ⟨_, ⟨⟩, h⟩ := h <;> obtain ⟨_, ⟨⟩, h'⟩ := h'
    · rfl
    · subst e; exact ((each t).2 ⟨h, h'⟩).elim
    · exact ((each t).2 ⟨h', h⟩).elim
    · cases e; rfl
/-- A step of resharing changes one place, and may store a share with no run and no batch. -/
theorem shifted_stage (runs : ∀ r' ≠ r, c'.runs r' = c.runs r')
    (held : c'.held = c.held ∨ c.held = none ∧ ∃ p, c'.held = some ⟨p, fun _ => .idle, fun _ => none⟩)
    (src : ∀ t ∈ S, t ∈ New ∨ stageOwes (c.runs r) t)
    (now : ∀ t, stageOwes (c'.runs r) t → t ∉ S ∧ (t ∈ New ∨ stageOwes (c.runs r) t)) : Shifted c New S c' := by
  refine ⟨(· = .inr (.inr r)), fun t m => (src t m).imp id fun h => ⟨_, rfl, h⟩, fun π d => ?_, ?_, fun _ _ a b _ _ _ => a.trans b.symm⟩
  · funext t
    rcases π with a | a | a
    · rcases held with e | ⟨e, p, e'⟩ <;> simp [owed, *, runOwes]
    · rcases held with e | ⟨e, p, e'⟩ <;> simp [owed, *, batchOwes]
    · exact congrArg (stageOwes · t) (runs a fun e => d (by rw [e]))
  · rintro _ rfl t h
    exact ⟨(now t h).1, (now t h).2.imp id fun h => ⟨_, rfl, h⟩⟩
theorem shifting_same {a} : Shifting τ F c New (pure (a, c)) := fun _ nd _ =>
  ⟨∅, shifted_stage (r := 0) (fun _ _ => rfl) (.inl rfl) nofun fun _ h => ⟨id, .inr h⟩, nd, fun _ => .inl⟩
theorem shifting_sign {s : State E} (held : c.held = some s) {p} (h : Fine s r New p) :
    Shifting τ F c New ((fun y => (.inl y.1, { c with held := some y.2 })) <$> p.via signing) := fun u nd new => by
  obtain ⟨S, src, uses⟩ := h
  exact (uses_runs uses rfl (fun t m => new t ((src t m).imp id fun h => ⟨.inl r, s, held, h⟩)) nd).map
    fun y u' v => ⟨S, shifted_sign held src v.1, v.2⟩
theorem shifting_advance (x : Msg kem.CT) : Shifting τ F c ∅ (Prod.map .inr id <$> advance c r x) := fun u nd new => by
  have fin {y : Reply kem.CT × Core E L} {u' : Trace E L × τ × List Slot} (runs : ∀ r' ≠ r, y.2.runs r' = c.runs r')
      (held : y.2.held = c.held ∨ c.held = none ∧ ∃ p, y.2.held = some ⟨p, fun _ => .idle, fun _ => none⟩)
      (h : u'.2.2 = u.2.2 ∧ (∀ t, stageOwes (y.2.runs r) t → stageOwes (c.runs r) t) ∨
        ∃ k, stageOwes (c.runs r) k ∧ u'.2.2 = k :: u.2.2 ∧ ∀ t, ¬ stageOwes (y.2.runs r) t) :
      ∃ S, Shifted c ∅ S (Prod.map (Sum.inr (α := Output)) id y).2 ∧ u'.2.2.Nodup ∧ ∀ t ∈ u'.2.2, t ∈ u.2.2 ∨ t ∈ S := by
    rcases h with ⟨e, h⟩ | ⟨k, o, e, h⟩ <;> rw [e]
    · exact ⟨∅, shifted_stage runs held nofun fun t m => ⟨id, .inr (h t m)⟩, nd, fun _ => .inl⟩
    · exact ⟨{k}, shifted_stage runs held (fun t m => .inr (m ▸ o)) fun t m => (h t m).elim,
        List.nodup_cons.2 ⟨new k (.inr ⟨.inr (.inr r), o⟩), nd⟩, fun t m => (List.mem_cons.1 m).symm⟩
  have put (X : Stage L) (r') (h : r' ≠ r) : (c.put r X).runs r' = c.runs r' := update_of_ne h ..
  have now (X : Stage L) : (c.put r X).runs r = X := update_self ..
  have stop {a} {u' : Trace E L × τ × List Slot} (e : u'.2.2 = u.2.2) := fin (y := (a, c.put r .idle)) (u' := u') (put _) (.inl rfl)
    (.inl ⟨e, fun t h => by rw [now] at h; exact h.elim⟩)
  have tags (o : Role L) (P rid name view) : Law.Calls slotted (o.tags r P rid name view : Steps E L kem.CT _) 0 :=
    free_whenever fun _ => free_call rfl
  have heard (o : Role L) (P rid name view t) : Law.Calls slotted (o.heard r P rid name view t : Steps E L kem.CT _) 0 :=
    Law.calls_map.2 (free_whenever fun _ => free_call rfl)
  refine Runs.map (P := fun y u' => ∃ S, Shifted c ∅ S (Prod.map (Sum.inr (α := Output)) id y).2 ∧ u'.2.2.Nodup ∧
    ∀ t ∈ u'.2.2, t ∈ u.2.2 ∨ t ∈ S) ?_ fun _ _ => id
  unfold advance
  dsimp only
  split <;> (try rename_i e)
  · split_ifs; swap; exact stop rfl
    refine unread_then (free_call rfl) rfl fun _ _ a => unread_then (calls_each (n := 0) fun k => ?_) a fun _ _ a =>
      unread_map (tags ..) a fun _ _ a => fin (put _) (.inl rfl) (.inl ⟨a, fun t h => by rw [now] at h; rw [e]; exact h⟩)
    cases ‹Number → Option kem.CT› k; exacts [calls_pure _, free_call rfl]
  · split_ifs; exact stop rfl
    refine unread_then (heard ..) rfl fun b _ a => ?_
    split_ifs; swap; exact stop a
    refine runs_key ?_
    rintro y t (n | ⟨_, ⟨⟩, n⟩)
    · exact unread_then (free_whenever fun _ => free_call rfl) (n.trans a) fun _ _ a => unread_map (tags ..) a fun _ _ a => stop a
    · exact unread_then (free_whenever fun _ => free_call rfl) (n.trans (congrArg _ a)) fun _ _ a =>
        unread_map (tags ..) a fun _ _ a => fin (put _) (.inl rfl)
        (.inr ⟨_, by rw [e]; exact ⟨rfl, nofun⟩, a, fun t h => by rw [now] at h; exact h⟩)
  · refine runs_ite (fun _ => ?_) fun _ => stop rfl
    refine unread_then (heard ..) rfl fun _ _ a => runs_ite (fun _ => ?_) fun _ => stop a
    refine unread_then (free_whenever fun _ => free_call rfl) a fun _ _ a => runs_key ?_
    rintro y t (n | ⟨_, ⟨⟩, n⟩)
    · exact fin (put _) (.inl rfl) (.inl ⟨n.trans a, fun t h => by rw [now] at h; exact h.elim⟩)
    · exact fin (put _) (.inl rfl) (.inr ⟨_, by rw [e]; exact ⟨rfl, nofun⟩, n.trans (congrArg _ a), fun t h => by rw [now] at h; exact h⟩)
  · split_ifs; swap; exact stop rfl
    exact unread_then (free_call rfl) rfl fun _ _ a => unread_then (free_call rfl) a fun _ _ a =>
      unread_map (tags ..) a fun _ _ a => fin (put _) (.inl rfl) (.inl ⟨a, fun t h => by rw [now] at h; exact h.elim⟩)
  · refine unread_then (heard ..) rfl fun b _ a => ?_
    split_ifs; swap; exact stop a
    exact fin (put _) (.inl rfl) (.inl ⟨a, fun t h => by rw [now] at h; exact h.elim⟩)
  · split_ifs with ok; swap; exact stop rfl
    exact unread_then (free_call rfl) rfl fun _ _ a => unread_then (free_call rfl) a fun _ _ a =>
      unread_then (free_call rfl) a fun _ _ a => unread_map (tags ..) a fun _ _ a => fin (put _)
        (.inr ⟨Option.isNone_iff_eq_none.1 ok.2.2.2, _, rfl⟩) (.inl ⟨a, fun t h => (now .idle ▸ h : stageOwes .idle t).elim⟩)
  · exact fin (fun _ _ => rfl) (.inl rfl) (.inl ⟨rfl, fun _ => id⟩)
theorem shifting_greet (q me σ) : Shifting τ F c {t | t.1 = σ} (digestOf (q.task c.names) >>= fun tid =>
    keys (.draw me σ .nonce tid) >>= fun nonce => greeting c r q me σ tid nonce) := fun u nd new => by
  refine runs_hash (runs_key fun y t n => ?_)
  unfold greeting
  have nd' : t.2.Nodup ∧ ∀ a ∈ t.2, a ∈ u.2.2 ∨ a ∈ ({drawSlot σ .nonce} : Set Slot) := by
    rcases n with n | ⟨_, ⟨⟩, n⟩ <;> rw [n]
    exacts [⟨nd, fun _ => .inl⟩, ⟨List.nodup_cons.2 ⟨new _ (.inl rfl), nd⟩, fun t m => (List.mem_cons.1 m).symm⟩]
  refine unread_map (l := t.2) (free_whenever fun _ => free_call rfl) rfl fun _ _ a => ⟨{drawSlot σ .nonce},
    shifted_stage (r := r) (fun _ h => update_of_ne h ..) (.inl rfl) (fun t m => .inl (by rw [m]; rfl)) fun t h => ?_, a ▸ nd'⟩
  simp only [Core.put, update_self] at h
  exact ⟨fun m => h.2 (by rw [m]; rfl), .inl h.1⟩
/-- A step reads owed slots alone, or it starts a batch or a run on a new string. -/
theorem step_shifts (c : Core E L) (r) (x : Command (types L EK) ⊕ Input ⊕ Msg kem.CT) : Shifting τ F c ∅ (c.step r x) ∨
    ((∃ t, x = .inl (.other (.inl (.inl t)))) ∨ ∃ g new aux, x = .inl (.reshare g new aux)) ∧
      ∃ rest, c.step r x = sample (unif Seed) >>= rest ∧ ∀ σ, Shifting τ F c {t | t.1 = σ} (rest σ) := by
  unfold Core.step
  dsimp only
  split
  · exact .inl shifting_same
  · rename_i y e
    cases held : c.held with
    | none => exact .inl shifting_same
    | some s =>
      by_cases first : s.run r = .idle ∧ ∃ t, y = .start t
      swap; exact .inl (shifting_sign held (step_fine y fun h t e => first ⟨h, t, e⟩))
      obtain ⟨idle, t, rfl⟩ := first
      obtain ⟨b, _, rest, eq, fine⟩ := start_fine t idle
      rw [Option.elim_some, eq]
      split_ifs
      · exact .inr ⟨.inl ⟨t, action_batch e⟩, _, rfl, fun σ => shifting_sign held (fine σ)⟩
      · exact .inl (shifting_sign held (Graupel.Out.fine_pure (r := r) Graupel.Out.shifts_refl))
  · rename_i q e
    split_ifs; swap; exact .inl shifting_same
    cases c.role q; exact .inl shifting_same
    exact .inr ⟨.inr (action_start e), _, greet_eq .., fun σ => shifting_greet q _ σ⟩
  · exact .inl (shifting_advance _)
end Graupel.Reshare.Out
