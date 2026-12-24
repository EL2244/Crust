import Ogive.Proof.Plan.ThreeHideInv
/-! # Three signers on the box of terms: the rules of Run -/
noncomputable section
namespace Ogive.Three.Proof.Hide
open Classical Finset Function Common Common.Hop Three.Front Terms
open scoped ENNReal
variable {Γ : Setting} {α β : Type} {G : Tb Γ} {s s' : St Γ} {Q Q' : α → St Γ → Prop}

theorem cap_ne_top (s : St Γ) : cap s ≠ ⊤ := by unfold cap κ; finiteness
theorem Base.sound (b : Base G s) (n : ¬ s.hit) : s.Sound false G := b.calm fun k => k.elim n fun t => cap_ne_top s (top_le_iff.1 (t ▸ b.le))
theorem Base.not_stop (b : Base G s) (n : ¬ s.hit) : ¬ s.Stop := fun k => k.elim n fun t => cap_ne_top s (top_le_iff.1 (t ▸ b.le))
theorem base_start : Base G .start := ⟨State.paid_start, zero_le, State.calm_start, nofun⟩
theorem total_le_cap (t : s.Tidy) (l : Sparse s.made) : tariff.total s ≤ cap s := by
  have a : tariff.asks s ≤ s.asked.length * κ := tariff.asks_le fun z _ => sum_le_single t.nodup (fun h m h' m' k k' => by
    simp only [tariff, ne_eq, ite_eq_right_iff, not_forall] at k k'
    obtain ⟨⟨f, x, y⟩, -⟩ := k; obtain ⟨⟨f', x', y'⟩, -⟩ := k'
    exact l h m h' m' f x (Option.mem_unique y y' ▸ x')) fun h _ => by simp only [tariff]; split_ifs; exacts [le_rfl, zero_le]
  have p : tariff.pairs s.made = 0 := tariff.pairs_eq_zero t.nodup fun _ _ _ _ _ => rfl
  have c : (s.tried.map tariff.test).sum ≤ s.tried.length * κ := sum_le_length fun _ _ => le_rfl
  unfold Tariff.total cap
  rw [p, add_zero, Nat.cast_add, mul_add, mul_comm κ, mul_comm κ]
  exact add_le_add (add_le_add a c) le_rfl
theorem cap_mono (a : (box Γ).Vals) (x : (box Γ).Call) (y : x.Reply) : cap s ≤ cap (s.next a x y) := by
  have h₁ := s.asked_next a x y; have h₂ := s.tried_next a x y; have h₃ := s.noted_next a x y; have h₄ := (s.made_suffix a x y).length_le
  unfold cap; gcongr
  · omega
  · omega
  · exact tri_mono (by unfold State.count; omega)
theorem Base.after (b : Base G s) {x : (box Γ).Call} (o : Ok G s x) : Base G (Terms.step false G x s).2 := by
  have p := b.paid.next (val false G) (fun n => (o n).1) (Terms.step false G x s).1
  refine ⟨p, ?_, b.calm.next x, State.facts_hold _ _ _ b.facts⟩
  by_cases n : s.hit
  · exact ((State.Stop.next (.inl n) _ _ _).2.trans_le b.le).trans (cap_mono _ _ _)
  · exact p.le.trans (total_le_cap p.tidy (o n).2)
/-- After a hit all calls are fair. -/
theorem run_hit (n : s.hit) (p : X Γ α) : Run G p s Q := fun b =>
  (along_inv (I := fun s => Base G s ∧ s.hit) (fun _ _ i k => (k i.2).elim)
    (fun x s i r m => by obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; exact ⟨i.1.after fun k => (k i.2).elim, .inl i.2⟩) p ⟨b, n⟩).mono
    fun _ _ i => ⟨i.1, fun k => (k i.2).elim⟩
/-- A proof may use Base, and that no call has hit. -/
theorem run_with {p : X Γ α} (h : Base G s → ¬ s.hit → Run G p s Q) : Run G p s Q := fun b => by
  by_cases n : s.hit
  exacts [run_hit n p b, h b n b]
theorem Run.mono {p : X Γ α} (h : Run G p s Q) (k : ∀ a s', Base G s' → ¬ s'.hit → Q a s' → Q' a s') : Run G p s Q' :=
  fun b => (h b).mono fun a s' i => ⟨i.1, fun n => k a s' i.1 n (i.2 n)⟩
theorem run_pure {a : α} (h : Base G s → ¬ s.hit → Q a s) : Run G (pure a) s Q := fun b => ⟨b, h b⟩
theorem run_bind {p : X Γ α} {f : α → X Γ β} {R : β → St Γ → Prop} (h : Run G p s Q) (k : ∀ a s', Base G s' → ¬ s'.hit → Q a s' → Run G (f a) s' R) :
    Run G (p >>= f) s R := fun b => (h b).bind fun a s' i => run_with (fun b' n => k a s' b' n (i.2 n)) i.1
theorem run_map {p : X Γ α} {f : α → β} {R : β → St Γ → Prop} (h : Run G p s fun a s' => R (f a) s') : Run G (f <$> p) s R := fun b => along_map.2 (h b)
theorem run_sample {ρ : PMF α} (h : ∀ a, Base G s → ¬ s.hit → Q a s) : Run G (sample ρ) s Q := fun b a _ => ⟨b, h a b⟩
theorem run_ite {c : Prop} [Decidable c] {p p' : X Γ α} (h : c → Run G p s Q) (h' : ¬ c → Run G p' s Q) : Run G (if c then p else p') s Q := by
  split_ifs with m; exacts [h m, h' m]
theorem run_elim {o : Option β} {p : X Γ α} {f : β → X Γ α} (h : o = none → Run G p s Q) (h' : ∀ b, o = some b → Run G (f b) s Q) : Run G (o.elim p f) s Q := by
  cases o; exacts [h rfl, h' _ rfl]
theorem Run.and {p : X Γ α} (h : Run G p s Q) (h' : Run G p s Q') : Run G p s fun a s' => Q a s' ∧ Q' a s' := fun b =>
  (((h b).and (h' b)).weaken fun _ _ k => k.1).mono fun _ _ i => ⟨i.1.1, fun n => ⟨i.1.2 n, i.2.2 n⟩⟩
/-- One call of the box. -/
theorem run_put {x : (box Γ).Call} {Q : x.Reply → St Γ → Prop} (o : Base G s → ¬ s.hit → tariff.Fair s x ∧ Sparse (Terms.step false G x s).2.made)
    (h : Base G (Terms.step false G x s).2 → ¬ (Terms.step false G x s).2.hit → Q (Terms.step false G x s).1 (Terms.step false G x s).2) : Run G (put' x) s Q :=
  fun b => along_step.2 ⟨o b, b.after (o b), h (b.after (o b))⟩
theorem run_each {n : ℕ} {f : Fin n → X Γ α} {I : St Γ → Prop} {P : Fin n → α → Prop} (h : ∀ i s, I s → Run G (f i) s fun a s' => P i a ∧ I s') (i : I s) :
    Run G (each n f) s fun v s' => (∀ i, P i (v i)) ∧ I s' := by
  induction n generalizing s with
  | zero => exact run_pure fun _ _ => ⟨fun i => i.elim0, i⟩
  | succ n ih =>
    exact run_bind (h 0 s i) fun a t _ _ m => run_bind (ih (fun j => h j.succ) m.2) fun v u _ _ m' => run_pure fun _ _ => ⟨fun j => Fin.cases m.1 m'.1 j, m'.2⟩
/-- A condition on results that holds on any answers, and the order of states. -/
theorem Run.leaves {p : X Γ α} {P : α → Prop} (h : Run G p s Q) (l : Leaves P p) : Run G p s fun a s' => P a ∧ Q a s' := fun b => by
  have key {p : X Γ α} {s : St Γ} {E : α → St Γ → Prop} (h : Along (steps false G) (Ok G) p s E) (l : Leaves P p) :
      Along (steps false G) (Ok G) p s fun a s' => P a ∧ E a s' := by
    induction p generalizing s with
    | ret a => exact ⟨l, h⟩
    | draw q k ih => exact fun c m => ih c (h c m) (l c)
    | ask x k ih => exact ⟨h.1, fun r m => ih r.1 (h.2 r m) (l r.1)⟩
  exact (key (h b) l).mono fun _ _ i => ⟨i.2.1, fun n => ⟨i.1, i.2.2 n⟩⟩
theorem Run.later {p : X Γ α} (h : Run G p s Q) : Run G p s fun a s' => s.Later s' ∧ Q a s' := fun b =>
  (((h b).keeps (I := s.Later) (fun x t i _ r m => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; exact i.trans (t.later_next ..)) (.refl s)).weaken fun _ _ k => k.1).mono
    fun _ _ i => ⟨i.1.1, fun n => ⟨i.2, i.1.2 n⟩⟩
/-- Code on Sec: tr passes through each form. -/
theorem via_sec (c : Sec Γ) : (sec c).via tr = tr c := Common.via_call ..
theorem via_run (p : Three.Code Γ α) : (run p).via tr = p.via lookX := by
  rw [run, via_via]; exact congrArg p.via (funext fun z => via_sec (.look z))
theorem via_open (p : Three.Code Γ α) : (open' p).via tr = p.via fun z => ask (.ora z) := by
  rw [open', via_via]; exact congrArg p.via (funext fun z => via_sec (.pub z))
theorem Has.later {z : Cell Γ} {y : z.Ans} (h : Has G s z y) (l : s.Later s') : Has G s' z y := ⟨l.asked _ h.1, h.2⟩
/-- Two called points with one digest are one point. -/
theorem Has.apart (b : Base G s) (n : ¬ s.hit) {z z' : Cell Γ} {y : z.Ans} {y' : z'.Ans} (h : Has G s z y) (h' : Has G s z' y') {d : Hash ⊕ Bytes}
    (m : mark z y = some d) (m' : mark z' y' = some d) : z = z' := by
  obtain ⟨k, rfl⟩ := h; obtain ⟨k', rfl⟩ := h'
  exact (b.sound n).asked_apart k k' m m'
end Ogive.Three.Proof.Hide
