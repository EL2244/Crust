import RimeCapped.Levers.Proof.End.Keeps
/-! # Wins after an attempt was aimed

A run in which the attempt j has written a value is compared with the run in which H holds this value, and j is not armed and has the coin 0. -/
noncomputable section
namespace RimeCapped.Levers.End
open Classical Finset Function Common Levers.Row
open RimeCapped.End (Table hro Loaded ball)
open scoped ENNReal
variable {ρ : Row} {S : Source ρ} {a : Rho × Mat} {img : Vec 6 Fq → Vec 6 Fq} {j : ℕ}

def Heads (j : ℕ) (u : Joint S) (_ y : Bytes) : Prop := y ∉ u.s.flagged ∧ (u.s.written y).isSome ∧ u.owner y = some j
def Tails (j : ℕ) (u : Joint S) (_ y : Bytes) : Prop := u.s.written y = none ∧ u.owner y = some j
/-- The win is at the input z. -/
def At (z : Bytes) (_ : Joint S) (_ y : Bytes) : Prop := y = z
theorem mem_finish {f : Forgery} {s : Sim.State ρ} {T : Table} {r} (h : r ∈ (lawWith hro (finish a f s) T).support) (v : r.1.2.2) :
    ¬ s.lost ∧ ∃ w, r.1.2.1 = r.1.1 ++ w1Encode w := by
  unfold finish at h
  cases e : s.key <;> rw [e] at h
  · rw [mem_lawWith_pure.1 h] at v; exact v.elim
  · simp only [Option.elim_some, mem_lawWith_seq, mem_lawWith_pure] at h
    obtain ⟨x, -, y, -, rfl⟩ := h
    exact ⟨v.1, _, rfl⟩
theorem val_none {E : Joint S → Bytes → Bytes → Prop} {x : Joint S × Table} (h : ¬ x.1.s.lost → ∀ mu y, ¬ E x.1 mu y) (f : Forgery) :
    val a img E (.ret f) x = 0 := by
  rw [val_ret, mean_ind_eq_zero]
  exact fun r hr v => h (mem_finish hr v.1).1 _ _ v.2
theorem sum_at {n : ℕ} {y : Fin n → Bytes} (hy : Injective y) (F : Finset (Fin n)) (p : Core.Player ρ) (x : Joint S × Table) :
    ∑ m ∈ F, val a img (At (y m)) p x ≤ val a img (fun _ _ z => z ∈ y '' F) p x := by
  unfold val
  rw [← mean_sum]
  refine mean_mono _ fun r _ => ?_
  by_cases c : ∃ m ∈ F, r.1.2.2.1 = y m
  · obtain ⟨m, hm, e⟩ := c
    rw [sum_eq_single_of_mem m hm fun m' _ ne => ind_neg fun v => ne (hy (v.2.symm.trans e))]
    exact ind_mono fun v => ⟨v.1, m, hm, e.symm⟩
  · exact (sum_eq_zero fun m hm => ind_neg fun v => c ⟨m, hm, v.2⟩).le.trans zero_le

variable (hp : Tidy ρ)
include hp
theorem Sound.step {x : Joint S × Table} (h : Sound x) {c r} (hr : r ∈ (step a img c x).support) : Sound r.2 := h.move (move_of_mem hp h hr)
/-- An event that implies another under a property that all moves keep. -/
theorem val_le {E E' : Joint S → Bytes → Bytes → Prop} {Inv : Joint S → Prop} (keeps : ∀ c u T x, Sound (u, T) → Inv u → Move c u T x → Inv x.1)
    (imp : ∀ u, Inv u → ¬ u.s.lost → ∀ mu y, E u mu y → E' u mu y) (p : Core.Player ρ) {x : Joint S × Table} (hs : Sound x) (h : Inv x.1) :
    val a img E p x ≤ val a img E' p x := by
  rw [val_eq, val_eq a img E']
  refine mean_mono _ fun r hr => ?_
  have k := lawWith_inv (Inv := fun x => Sound x ∧ Inv x.1)
    (fun c x h r hr => ⟨h.1.step hp hr, keeps c _ _ _ h.1 h.2 (move_of_mem hp h.1 hr)⟩) p ⟨hs, h⟩ r hr
  rw [val_ret, val_ret]
  exact mean_mono _ fun d hd => ind_mono fun v => ⟨v.1, imp _ k.2 (mem_finish hd v.1).1 _ _ v.2⟩
omit hp in
theorem val_false (p : Core.Player ρ) (x : Joint S × Table) : val a img (fun _ _ _ => False) p x = 0 := (mean_ind_eq_zero ..).2 fun _ _ v => v.2
theorem val_void (p : Core.Player ρ) {x : Joint S × Table} (hs : Sound x) (h : Only j ∅ x.1) : val a img (Heads j) p x = 0 :=
  le_antisymm ((val_le hp (fun _ _ _ _ s h m => Only.move h s m) (fun _ h l _ y e => (h.resolve_left l).2.2 y e.2.2 e.2.1) p hs h).trans
    (val_false p x).le) zero_le
theorem heads_le {y} (p : Core.Player ρ) {x : Joint S × Table} (hs : Sound x) (h : Only j {y} x.1) :
    val a img (Heads j) p x ≤ val a img (fun u _ z => z = y ∧ y ∉ u.s.flagged) p x :=
  val_le hp (fun _ _ _ _ s h m => Only.move h s m) (fun _ h l _ z e => have e' : z = y := (h.resolve_left l).2.2 z e.2.2 e.2.1; ⟨e', e' ▸ e.1⟩) p hs h
theorem le_tails {n : ℕ} {y : Fin n → Bytes} (hy : Injective y) (F : Finset (Fin n)) (p : Core.Player ρ) {x : Joint S × Table} (hs : Sound x)
    (h : Owned j (y '' F) x.1) : ∑ m ∈ F, val a img (At (y m)) p x ≤ val a img (Tails j) p x :=
  (sum_at hy F p x).trans (val_le hp (fun _ _ _ _ _ h m => Owned.move h m) (fun _ h _ _ z e => ⟨(h z e).2.1, (h z e).1⟩) p hs h)

theorem after {f y o} (hy : y.length ≠ 48) (p : Core.Player ρ) : ∀ (u : Joint S) T, Sound (u, T) → After f j y o u →
    val a img (fun u _ z => z = y ∧ y ∉ u.s.flagged) p (u, T) ≤ val a img (At y) p (unwrite y o (arms j none none u, T)) ∧
    (¬ f → ∀ z, val a img (At z) p (unwrite y o (arms j none none u, T)) ≤ val a img (At z) p (u, T)) := by
  induction p with
  | ret r =>
    intro u T _ h
    have e (z) : val a img (At z) (.ret r) (unwrite y o (arms j none none u, T)) = val a img (At z) (.ret r) (u, T) := by
      rw [val_ret, val_ret]
      exact finish_unwrite a (u := arms j none none u) h.written r T fun d => ind (d.2.2 ∧ d.2.1 = z)
    refine ⟨?_, fun _ z => (e z).le⟩
    rw [e, val_ret, val_ret]
    exact mean_mono _ fun r _ => ind_mono fun v => ⟨v.1, v.2.1⟩
  | draw l k ih =>
    intro u T hs h
    simp only [val_draw]
    exact ⟨mean_mono _ fun b _ => (ih b u T hs h).1, fun c z => mean_mono _ fun b _ => (ih b u T hs h).2 c z⟩
  | ask c k ih =>
    intro u T hs h
    simp only [val_ask]
    by_cases hf : c = .flag j → ∀ v ∈ u.s.attempts j, ∀ I y' c', v.stage = .aimed I y' c' true → ¬ ρ.admits I c'
    swap
    · simp only [Classical.not_imp, not_forall, not_not] at hf
      obtain ⟨rfl, v, ev, I, y', c', es, g⟩ := hf
      obtain ⟨rfl, g'⟩ := (h.stage v ev).2.2 I y' c' es
      refine ⟨mean_le _ fun r hr => ?_, fun n => (n g').elim⟩
      have s := hs.step hp hr
      rw [step_flag, show u.s.attempts j = some v from ev] at hr
      simp only [Option.elim_some, es, g, and_self, if_true] at hr
      refine (val_le hp (Inv := fun u => y' ∈ u.s.flagged) (fun _ _ _ _ _ h m => flagged_move h m) (fun _ h _ _ _ e => e.2 h) _ s ?_).trans
        ((val_false ..).le.trans zero_le)
      rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact List.mem_cons_self
    have b : Blind j c u := ⟨h.drawn, fun aim _ => Option.eq_none_iff_forall_ne_some.2 fun y' e => by
        obtain ⟨v, _, _, _, _, A, -⟩ := aims_of e
        exact (h.stage v A.found).1 (A.kept ▸ trivial), hf, fun _ v ev => (h.stage v ev).2.1⟩
    rw [step_unwrite a img hp (hs.arms j none none) h.written hy, step_arms none none a img hp hs b]
    simp only [mean_map]
    have next (r) (hr : r ∈ (step a img c (u, T)).support) := ih r.1 r.2.1 r.2.2 (hs.step hp hr) (h.move hs (move_of_mem hp hs hr) hf)
    exact ⟨mean_mono _ fun r hr => (next r hr).1, fun n z => mean_mono _ fun r hr => (next r hr).2 n z⟩
end RimeCapped.Levers.End
