import Block.Joined.Proof.Game.Rel
/-! # What the steps read of a trimmed share -/
noncomputable section
namespace Block.Joined
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
variable [p : Params] {X : Frame} {i sid : ℕ} {x : Fetched} {t : Task} {live : Slot → Prop} {rc : Prop}

theorem clear_eq {v : Val} (h : v .dw = 0) : clear live v = v := by
  rw [clear, h, show (fun a => if live a then (0 : Field.dw.T) a else 0) = v .dw from by rw [h]; funext a; exact ite_self _]
  exact update_eq_self ..
theorem of_dw {f : Field} (h : f ≠ .dw) (y : f.T) : f.of y .dw = 0 := Pi.single_eq_of_ne' h y
theorem trim_default : trim t live rc default = default := by
  show Fetched.mk _ _ _ _ _ _ _ = Fetched.mk 0 0 0 0 0 0 0
  congr 1
  · cases t <;> rfl
  · exact Prod.ext rfl (Prod.ext rfl (funext fun _ => ite_self _))
  · exact Prod.ext (funext fun _ => ite_self _) rfl
  · exact funext fun _ => ite_self _
  · exact ite_self _
  · exact funext fun _ => ite_self _

/-! ## Key generation and resharing -/
omit p in
abbrev Task.gen [K : MoulinTracked.Signer.Kit] (t : @Task K) : Bool := t matches .keygen _
theorem trim_first (w h) : (trim t live rc x).keying.first (Task.gen t) w h = x.keying.first (Task.gen t) w h := by cases t <;> rfl
theorem trim_seed : (trim t live rc x).keying.seed = x.keying.seed := by cases t <;> rfl
theorem trim_seedCheck (sd D) : (trim t live rc x).keying.seedCheck (Task.gen t) sd D = x.keying.seedCheck (Task.gen t) sd D := by
  cases t <;> simp only [KeyingShare.seedCheck, trim, Task.gen, if_true, Bool.false_eq_true, if_false]
theorem trim_opened (g A) : (trim t live rc x).keying.opened (Task.gen t) g A = x.keying.opened (Task.gen t) g A := by cases t <;> rfl
theorem trim_openedCheck (g A y b u) :
    (trim t live rc x).keying.openedCheck (Task.gen t) g A y b u = x.keying.openedCheck (Task.gen t) g A y b u := by
  cases t <;> simp only [KeyingShare.openedCheck, trim, Task.gen, if_true, Bool.false_eq_true, if_false]
theorem first_dw (k : KeyingShare) (gen w h) : k.first gen w h .dw = 0 := by
  cases gen <;> simp [KeyingShare.first, of_dw]

/-! ## Batches and attempts -/
theorem cut_attempt {a} (h : X.live sid a) (first A) : (X.cut i sid x).attempt first A a = x.attempt first A a := by
  unfold Frame.cut
  cases X.task sid with
  | none => rfl
  | some t => simp only [Option.elim_some, Fetched.attempt, Fetched.lifted, Fetched.nonce, trim, if_pos h]
theorem cut_pads : (X.cut i sid x).pads.2 = x.pads.2 := by unfold Frame.cut; cases X.task sid <;> rfl
theorem cut_check (D) : (X.cut i sid x).batch.check D = x.batch.check D := by unfold Frame.cut; cases X.task sid <;> rfl
theorem packed_zero (A : Mat) (Λ Λ' : ℕ) : packed A (liftVec Λ 0 0, liftVec Λ' 0 0) = 0 := by
  have l {n} (Λ : ℕ) : liftVec (n := n) Λ 0 0 = 0 := funext fun _ => by simp [liftVec, lift, roundDiv]
  have a : A.app 0 = 0 := by funext c; simp [Mat.app, ringMul]
  funext j
  simp [packed, l, a, pack, phase, show q / (2 * q) = 0 by norm_num [q]]
theorem cut_first (h : X.task sid ≠ none) (held A first) :
    (X.cut i sid x).batch.first held (fun a => packed A ((X.cut i sid x).lifted first a)) =
      clear (X.live sid) (x.batch.first held fun a => packed A (x.lifted first a)) := by
  obtain ⟨t, e⟩ := Option.ne_none_iff_exists'.1 h
  rw [Frame.cut, e, Option.elim_some]
  funext f
  by_cases hf : f = .dw
  · subst hf
    have dw (y : BatchShare) (w) : y.first held w .dw = fun a => w a - (y.2.2 a).2.2 := by
      rw [BatchShare.first, Pi.add_apply, of_dw (f := .load) nofun, zero_add]; exact Pi.single_eq_same ..
    rw [clear, update_self, dw, dw]
    funext a
    by_cases ha : X.live sid a
    · simp only [Fetched.lifted, Fetched.nonce, trim, if_pos ha]
    · simp only [Fetched.lifted, Fetched.nonce, trim, if_neg ha, ite_self, sub_zero, add_zero]
      exact (sub_zero _).trans (packed_zero ..)
  · simp only [clear, update_of_ne hf, BatchShare.first, Pi.add_apply, Field.of, Pi.single_eq_of_ne hf]
    rfl

/-! ## Machines -/
variable {m m' : Machine} (h : MRel X i m m')
include h
theorem MRel.got (sid new) : m'.got sid new = X.cut i sid (m.got sid new) := by rw [h.eq]
theorem MRel.dealt {o t} (e : X.task o = some t) (r : Receives t i) (new) : (m'.got o new).dealt = (m.got o new).dealt := by
  rw [h.got, Frame.cut, e]; exact if_pos r
theorem MRel.sh (o) : m'.sh o = m.sh o := by
  rw [Machine.sh, Machine.sh, show m'.stored = m.stored by rw [h.eq]]
  cases e : m.stored o with
  | none => rfl
  | some y => obtain ⟨t, a, b⟩ := h.stored o y e; simp only [Option.elim_some, h.dealt a b]
theorem MRel.sq (o) : m'.sq o = m.sq o := by
  rw [Machine.sq, Machine.sq, show m'.stored = m.stored by rw [h.eq]]
  cases e : m.stored o with
  | none => rfl
  | some y => obtain ⟨t, a, b⟩ := h.stored o y e; simp only [Option.elim_some, h.dealt a b]
theorem MRel.set (n) {r : Option Run} (hr : ∀ y ∈ r, Run.Fine X i y) : MRel X i (m.set n r) (m'.set n r) :=
  ⟨by rw [h.eq]; rfl, h.fresh, h.stored, fun n' y e => by
    by_cases c : n' = n
    · subst c; exact hr y (by simpa [Machine.set] using e)
    · exact h.runs n' y (by simpa [Machine.set, c] using e)⟩
theorem MRel.store (n) {o t} (e : X.task o = some t) (r : Receives t i) (y) : MRel X i (m.store n o y) (m'.store n o y) :=
  have s := h.set n (r := none) nofun
  ⟨by rw [h.eq]; rfl, h.fresh, fun o' y' c => by
    by_cases c' : o' = o
    · exact c' ▸ ⟨t, e, r⟩
    · exact h.stored o' y' (by simpa [Machine.store, c'] using c), s.runs⟩
theorem MRel.load (n o y) : MRel X i { m.set n none with loaded := update m.loaded o y } { m'.set n none with loaded := update m'.loaded o y } :=
  have s := h.set n (r := none) nofun
  ⟨by rw [h.eq]; rfl, h.fresh, h.stored, s.runs⟩
theorem MRel.spend (y) : MRel X i { m with spent := insert y m.spent } { m' with spent := insert y m'.spent } :=
  ⟨by rw [h.eq], h.fresh, h.stored, h.runs⟩
end Block.Joined
