import NunatakCores.Plain.Proof.Store.Apart
import NunatakCores.Plain.Proof.Store.Flat
/-! # If `g` shows after a blind entry, it may be drawn first; and Lemma 4 along a run -/
noncomputable section
namespace NunatakCores.Plain.Store
open Classical Function Common Common.KeyOnly
open NunatakCores.Store (Cell Cells asN early first frame itemAt_zero orig orig_injective copy_injective names_at)
open scoped ENNReal
variable {p : Profile} {ω : Widths} {Q k : ℕ} {s : Seen p} (g : Bytes → Out) (key : Key) (flat : ℕ → Prop)

/-- The nonce that attempt `k` reads is not yet drawn while it holds it and `g` has not shown. -/
def Open (k : ℕ) (c : Bool) (s : Seen p) (u : Cells p) : Prop := ∀ a, (s.tries a).number = some k →
  s.hold (.nonce (s.tries a).plan.nonce) = .held a → (s.births (s.tries a).plan.nonce).arc = none →
  u (home (modes k (.blind c)) s a 0) = (newNonce (s.births (s.tries a).plan.nonce).first).map asN

/-- On an undrawn nonce, `g` is uniform and the nonce follows. -/
theorem arcing_read (hr : Rounding) {i : Cell p} {u : Cells p} {first : p.Named} (h : u i = (newNonce first).map asN) (late U) :
    lawWith (store fun _ => True) (arcing .read i first late U) u = lawWith (store fun _ => True) (arcing .drawn i first late U) u := by
  have := congrArg (PMF.map fun z : Vec 5 (ZMod 8) × Nonce p => (z.1, update u i (.pure (asN z.2)))) (hr p first late U)
  simp only [PMF.map_comp, PMF.map_bind, comp_def] at this
  simp only [arcing, turned, lawWith_map, law_get, h, lawWith_seq, lawWith_sample, PMF.bind_map, PMF.map_comp, comp_def,
    law_put_late (fun _ => True) trivial, PMF.pure_bind, lawWith_pure]
  exact this
theorem arcing_early (i : Cell p) (u : Cells p) (first late U) :
    lawWith (store early) (arcing .drawn i first late U) u = lawWith (store early) (arcing .put i first late U) u := by
  simp only [arcing, lawWith_seq, lawWith_sample, PMF.bind_map, PMF.map_comp, comp_def, law_put_early (late := early) id,
    PMF.pure_map, PMF.pure_bind]
theorem drawn_eq_put (mode : ℕ → Mode) : onStore early (code (p := p) ω g key mode flat (turnAt k .drawn)) =
    onStore early (code ω g key mode flat (turnAt k .put)) := by
  funext x s u
  cases x with
  | arc n v U =>
    simp only [onStore, code, lawWith_seq, turnAt]
    by_cases e : (s.tries (s.holder n)).number = some k
    · rw [if_pos e, if_pos e, arcing_early]
    · rw [if_neg e, if_neg e]
  | _ => rfl

theorem home_note {c : Bool} {x : Ask p} (h : s.Allows ω Q x) (r : x.Shows) {a : Name} (n : (s.tries a).number ≠ none) :
    home (modes k (.blind c)) (s.note x r) a = home (modes k (.blind c)) s a := by
  have : Copied (modes k (.blind c)) (s.note x r) a = Copied (modes k (.blind c)) s a := by simp only [Copied, (try_note h r n).1]
  simp only [home, this, (try_note h r n).2]
theorem Open.step {c : Bool} {x : Ask p} (turn) (w : s.Wf ω Q) (h : s.Allows ω Q x) {u : (Name → Pair) × Cells p} (o : Open k c s u.2) :
    ∀ r ∈ (lawWith (store fun _ => True) (code ω g key (modes k (.blind c)) flat turn x s u.1) u.2).support,
      Whole k (s.note x r.1.1) ∨ Open k c (s.note x r.1.1) r.2 := by
  intro r hr
  by_cases e : (∃ a π, x = .enter a π) ∧ s.count = k
  · obtain ⟨⟨a, π, rfl⟩, e⟩ := e
    refine .inr fun a' n _ ar => ?_
    have t : (s.note (.enter a π) r.1.1).tries a = { number := s.count, plan := π, own := r.1.1 } := update_self ..
    obtain rfl : a' = a := by
      by_contra f
      exact absurd (w.below a' k ((congrArg Try.number (update_of_ne f ..)).symm.trans n)) (by omega)
    have inj : Injective ((Mode.blind c).target a' π) := by
      cases c
      exacts [target_false a' π ▸ orig_injective π, target_true a' π ▸ copy_injective a']
    have hm : home (modes k (.blind c)) (s.note (.enter a' π) r.1.1) a' = (Mode.blind c).target a' π := by
      simp only [home, copied_iff n, t, Mode.target]; cases c <;> simp [Mode.Copies]
    simp only [code, e, modes_at, entering, mem_lawWith_seq, mem_lawWith_sample, law_putItems_late inj, NunatakCores.Store.putDither,
      law_put_late (fun _ => True) trivial, PMF.mem_support_pure_iff, mem_lawWith_pure] at hr
    obtain ⟨z₁, ⟨-, e₁⟩, _, rfl, z₂, ⟨-, e₂⟩, _, rfl, rfl⟩ := hr
    rw [t] at ar ⊢
    rw [hm]
    show update z₂.2 _ _ _ = _
    rw [update_of_ne (target_ne _ _ _ _ _), e₂]
    refine (inj.extend_apply _ _ 0).trans ?_
    show (s.births π.nonce).again.map asN = _
    have ar : (s.births π.nonce).arc = none := ar
    simp only [Born.again, ar]; rfl
  by_cases d : Whole k (s.note x r.1.1)
  · exact .inl d
  refine .inr fun a n hy ar => ?_
  have n' := number_back r.1.1 n e
  have ne : (s.tries a).number ≠ none := by rw [n']; nofun
  rw [(try_note h _ ne).2] at hy ar ⊢
  obtain ⟨mk, hy'⟩ := held_back h _ ne hy
  have same : (s.note x r.1.1).births (s.tries a).plan.nonce = s.births (s.tries a).plan.nonce := by
    cases x with
    | nonce m => exact update_of_ne (fun e => mk (congrArg _ e)) ..
    | early m => exact update_of_ne (fun e => mk (congrArg _ e)) ..
    | arc m v U => exact update_of_ne (by rintro rfl; simp [Seen.note] at ar) ..
    | _ => rfl
  rw [same] at ar ⊢
  have ab : about s x ≠ some a := by
    intro ab
    have st (f : (s.tries a).chal ≠ none) := (w.settled a f).1 ar
    cases x <;> cases ab
    · obtain ⟨a, ha⟩ := h.1
      rw [Seen.holder_eq ha, (w.holder ha).2] at same
      have := congrArg Born.arc same
      simp [Seen.note, h.2.1] at this
    · exact d (.of_spoil n' _)
    · exact h.2.2.1 ar
    · exact st h.1
    · exact st h.1
    · obtain ⟨_, f, -⟩ := h; exact st (by rw [f]; nofun)
  rw [home_note h _ ne, frame (within_code ω g key _ flat turn x s u.1) u.2 r hr _ ?_]
  · exact o a n' hy' ar
  · unfold home; split_ifs
    exacts [not_copy h ne ab 0, not_item w h ab (.inl ⟨mk, hy'⟩)]

theorem read_eq (hr : Rounding) {c : Bool} {x : Ask p} (w : s.Wf ω Q) (h : s.Allows ω Q x) {u : (Name → Pair) × Cells p}
    (o : Open k c s u.2) : onStore (fun _ => True) (code ω g key (modes k (.blind c)) flat fun _ => .read) x s u =
      onStore (fun _ => True) (code ω g key (modes k (.blind c)) flat (turnAt k .drawn)) x s u := by
  cases x with
  | arc n v U =>
    obtain ⟨a, ha⟩ := h.1
    simp only [onStore, code, lawWith_seq, turnAt, Seen.holder_eq ha]
    by_cases e : (s.tries a).number = some k
    · have pn := (w.holder ha).2
      rw [if_pos e, arcing_read hr (pn ▸ o a e (pn ▸ ha) (pn ▸ h.2.1))]
    · rw [if_neg e]
  | _ => rfl
theorem arced_eq (hr : Rounding) (c : Bool) {α : Type} (D : Asker p α) {F : α × Seen p → ℝ≥0∞} (one : ∀ r, F r ≤ 1) :
    worth ω g key (modes k (.blind c)) flat (fun _ => .read) Q (fun _ => True) D (onLost k F) =
      worth ω g key (modes k (.blind c)) flat (turnAt k .drawn) Q (fun _ => True) D (onLost k F) := by
  have run (turn) {x : Ask p} {s : Seen p} (w : s.Wf ω Q) (h : s.Allows ω Q x) {u : (Name → Pair) × Cells p} (o : Open k c s u.2) :
      Coupled (fun r r' => Whole k (s.note x r.1) ∨ r.1 = r'.1 ∧ r.2 = r'.2 ∧ Open k c (s.note x r.1) r.2.2) 1 0
        (onStore (fun _ => True) (code ω g key (modes k (.blind c)) flat turn) x s u)
        (onStore (fun _ => True) (code ω g key (modes k (.blind c)) flat turn) x s u) := by
    refine Coupled.map ((coupled_support (Coupled.refl _)).mono ?_ le_rfl le_rfl)
    rintro r _ ⟨rfl, hr, -⟩
    exact (o.step g key flat turn w h r hr).imp_right fun e => ⟨rfl, rfl, e⟩
  refine le_antisymm ?_ ?_ <;>
    refine value_le (Rel := fun s u u' => u = u' ∧ Open k c s u.2) (Doom := Whole k) (fun x s r _ h d => d.note h r) ?_
      ⟨rfl, nofun⟩ D (fun r => mul_le_one' (one r) (ind_le_one _)) (fun a s w d => d.onLost_zero F a w) <;>
    rintro x s u _ w h ⟨rfl, o⟩ - <;> rw [← read_eq g key flat hr w h o] <;> exact run _ w h o

theorem stepBlind (hr : Rounding) : StepBlind := by
  intro p ω Q k g key α D F one
  have one' (r) : onLost k F r ≤ 1 := mul_le_one' (one r) (ind_le_one _)
  have e (c : Bool) : value ω Q (answer ω g key (mix ω key.1.2 k (blindEntry ω c))) {} D (onLost k F) =
      worth ω g key (modes k (.blind c)) (· = k) (turnAt k .put) Q (fun _ => True) D (onLost k F) := by
    rw [show blindEntry (p := p) ω c = (Mode.blind c).entry ω key.1.2 from rfl, mix_eq, link hr _ _ _ _ _ one',
      worth_late (late' := fun _ => True), arced_eq g key _ hr c D one, worth_late (late' := early), worth, drawn_eq_put, ← worth,
      worth_late (late' := dithers), le_antisymm (flat_le g key _ c _ (· = k) (fun _ h => h.elim) (fun _ h => h) D one)
        (flat_le g key _ c (· = k) _ (fun _ h => h) (fun _ h => h.elim) D one), worth_late (late' := fun _ => True)]
  rw [e, e]
  exact le_antisymm (apart g key D one _ _) (apart g key D one _ _)
end NunatakCores.Plain.Store
