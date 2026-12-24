import NunatakCores.Plain.Proof.Store.Link
import NunatakCores.Plain.Proof.Store.Doom
/-! # The dither of a blind attempt makes `w₁` uniform, and nothing else reads it on `E_k` -/
noncomputable section
namespace NunatakCores.Plain.Store
open Classical Function Common Common.KeyOnly
open NunatakCores.Store hiding lawOf laws laws_setting Mode modes mix_eq Copied home putItems getDraw reading entering lowOf code Touched
  within_putItems within_getDraw within_reading target_real target_copy target_redraw target_false target_true within_code worth worth_late
  Link Flat Apart stepBlind_of value_image each_laws law_putItems law_reading
open scoped ENNReal
variable {p : Profile} {ω : Widths} {Q k : ℕ} {s : Seen p}

/-- Dithers are drawn late. -/
abbrev dithers : Cell p → Prop := fun i => ∃ a, i = .dither a
/-- All other cells hold points. -/
def Points (c : Cells p) : Prop := ∀ i, ¬ dithers i → ∃ v, c i = .pure v
/-- The dither of attempt `k`, once the attempt is settled. -/
def Spent (k : ℕ) (s : Seen p) (i : Cell p) : Prop := ∃ a, i = .dither a ∧ (s.tries a).number = some k ∧ (s.tries a).chal ≠ none
/-- The two stores agree but for this dither, which is not drawn before the attempt is settled. -/
structure Alike (k : ℕ) (s : Seen p) (u u' : (Name → Pair) × Cells p) : Prop where
  masks : u.1 = u'.1
  cells : ∀ i, ¬ Spent k s i → u.2 i = u'.2 i
  points : Points u.2
  points' : Points u'.2
  waits : ∀ a, (s.tries a).number = some k → (s.tries a).chal = none → u.2 (.dither a) = (unif High).map asD

theorem home_ne (mode) (s : Seen p) (a o a') : home mode s a o ≠ .dither a' := by unfold home; split_ifs <;> exact nofun
theorem target_ne (X : Mode) (a) (π : Plan p) (o a') : X.target a π o ≠ .dither a' := by unfold Mode.target; split_ifs <;> exact nofun
/-- An entered attempt keeps its number, and only its own settling sets its challenge. -/
theorem note_entered {x : Ask p} (h : s.Allows ω Q x) (r : x.Shows) {a : Name} (n : (s.tries a).number ≠ none) :
    ((s.note x r).tries a).number = (s.tries a).number ∧
      (((s.note x r).tries a).chal = (s.tries a).chal ∨ ((s.note x r).tries a).chal ≠ none) := by
  cases x with
  | enter a' π =>
    have e : (s.note (.enter a' π) r).tries a = s.tries a := update_of_ne (fun e : a = a' => n (by rw [e]; exact h.1)) ..
    rw [e]; exact ⟨rfl, .inl rfl⟩
  | settle a' msg ρ =>
    refine ⟨note_number s _ r nofun a, ?_⟩
    show (update s.tries a' _ a).chal = _ ∨ (update s.tries a' _ a).chal ≠ none
    by_cases e : a = a'
    · rw [e, update_self]; exact .inr nofun
    · rw [update_of_ne e]; exact .inl rfl
  | _ => exact ⟨rfl, .inl rfl⟩
theorem Spent.note {x : Ask p} (h : s.Allows ω Q x) (r : x.Shows) {i} (d : Spent k s i) : Spent k (s.note x r) i := by
  obtain ⟨a, e, n, c⟩ := d
  obtain ⟨n', c'⟩ := note_entered h r (a := a) (by rw [n]; nofun)
  exact ⟨a, e, n'.trans n, c'.elim (fun e => e ▸ c) id⟩

variable (g : Bytes → Out) (key : Key) (mode : ℕ → Mode) (turn : Option ℕ → Turn)
/-- The settling of attempt `k` shows a uniform `w₁` and changes its dither alone. -/
theorem settle_flat (f : ℕ → Prop) {a : Name} (msg ρ) (u : (Name → Pair) × Cells p) (pts : Points u.2)
    (w : u.2 (.dither a) = (unif High).map asD) : ∃ φ : High → Cells p, (∀ w i, i ≠ .dither a → φ w i = u.2 i) ∧
      onStore dithers (code ω g key mode f turn) (.settle a msg ρ) s u =
        (unif High).map fun w => ((w, chalOf g key.pub.pk msg w), u.1, φ w) := by
  simp only [onStore, code, lawWith_map]
  split_ifs
  · exact ⟨fun _ => u.2, fun _ _ _ => rfl, by simp only [lawWith_sample, PMF.map_comp, comp_def]⟩
  · choose v hv using fun o => pts (home mode s a o) fun ⟨a', e⟩ => home_ne mode s a o a' e
    let κ : High := (s.scene ω key.1.2 a ρ).top ⟨itemsOf v, u.1 a, 0⟩
    have top (d : High) : (s.scene ω key.1.2 a ρ).top ⟨itemsOf v, u.1 a, d⟩ = d + κ := by
      funext i; simp only [κ, Scene.top, Pi.add_apply, Pi.zero_apply]; ring
    refine ⟨fun w => update u.2 (.dither a) (.pure (asD (w - κ))), fun w i e => update_of_ne e .., ?_⟩
    simp only [lawWith_map, getDraw, getItems, lawWith_seq, law_gets_points dithers _ hv, PMF.pure_map, PMF.pure_bind, law_get, w,
      lawWith_pure, PMF.bind_map, PMF.map_bind, comp_def]
    conv_rhs => rw [← unif_map_equiv (Equiv.addRight κ), PMF.map_comp]
    refine congrArg _ (funext fun d => ?_)
    simp only [asD, top, comp_def, Equiv.coe_addRight, add_sub_cancel_right]
/-- A blind entry leaves its dither undrawn. -/
theorem blind_waits (c : Bool) (σ : Start p) (a π m) (d : Cells p) :
    ∀ r ∈ (lawWith (store dithers) (entering ω key (.blind c) σ a π m) d).support, r.2 (.dither a) = (unif High).map asD := by
  intro r hr
  simp only [entering, mem_lawWith_seq, putDither, law_put_late dithers ⟨a, rfl⟩, PMF.mem_support_pure_iff, mem_lawWith_pure] at hr
  obtain ⟨_, -, _, -, z, -, _, rfl, rfl⟩ := hr
  exact update_self (Cell.dither a) _ z.2

/-- A call that touches no dither of attempt `k` runs the same code on both stores. -/
theorem Alike.other {c : Bool} (f f' : ℕ → Prop) {x : Ask p} (ok : s.Allows ω Q x) {u u'} (i : Alike k s u u')
    (same : code ω g key (modes k (.blind c)) f turn x s u.1 = code ω g key (modes k (.blind c)) f' turn x s u.1)
    (off : ∀ a, (s.tries a).number = some k → ¬ Touched (modes k (.blind c)) s x (.dither a)) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Alike k (s.note x r.1) r.2 r'.2) 1 0
      (onStore dithers (code ω g key (modes k (.blind c)) f turn) x s u) (onStore dithers (code ω g key (modes k (.blind c)) f' turn) x s u') := by
  unfold onStore
  rw [← i.masks, ← same]
  refine Coupled.map ((coupled_support ((within_code ω g key _ f turn x s u.1).agree dithers fun j t => i.cells j ?_)).mono ?_ le_rfl le_rfl)
  · rintro ⟨a, rfl, n, -⟩; exact off a n t
  rintro r r' ⟨⟨e, ins, out⟩, hr, hr'⟩
  refine ⟨show r.1.1 = r'.1.1 by rw [e], show r.1.2 = r'.1.2 by rw [e], fun j d => ?_, points_stay dithers i.points r hr,
    points_stay dithers i.points' r' hr', fun a n ch => ?_⟩
  · by_cases t : Touched (modes k (.blind c)) s x j
    · exact ins j t
    · exact (out j t).1.trans ((i.cells j fun e => d (e.note ok _)).trans (out j t).2.symm)
  · by_cases b : (s.tries a).number = none
    · by_cases hx : ∀ a π, x ≠ .enter a π
      · rw [note_number s x _ hx, b] at n; cases n
      push Not at hx
      obtain ⟨a', π, R, rfl⟩ := hx
      change (update s.tries a' _ a).number = _ at n
      by_cases e : a = a'
      · subst e
        rw [update_self] at n
        have : modes k (.blind c) s.count = .blind c := by simp [modes, Option.some.inj n]
        simp only [code, this] at hr
        exact blind_waits key c _ a π _ _ r hr
      · rw [update_of_ne e, b] at n; cases n
    · obtain ⟨n', c'⟩ := note_entered ok r.1.1 b
      have n := n'.symm.trans n
      exact (out _ (off a n)).1.trans (i.waits a n (c'.elim (fun e => e.symm.trans ch) fun e => (e ch).elim))

theorem flat_le (c : Bool) (f f' : ℕ → Prop) (hf : ∀ j, f j → j = k) (hf' : ∀ j, f' j → j = k) {α : Type} (D : Asker p α)
    {F : α × Seen p → ℝ≥0∞} (one : ∀ r, F r ≤ 1) :
    worth ω g key (modes k (.blind c)) f turn Q dithers D (onLost k F) ≤ worth ω g key (modes k (.blind c)) f' turn Q dithers D (onLost k F) := by
  refine value_le (Rel := Alike k) (Doom := Whole k) (fun x s r _ h d => d.note h r) ?_ ?_ D
    (fun r => mul_le_one' (one r) (ind_le_one _)) fun a s w d => d.onLost_zero F a w
  swap
  · refine ⟨rfl, fun _ _ => rfl, ?_, ?_, fun _ n => nomatch n⟩ <;>
    · rintro ((n | b) | ⟨a, o⟩ | a) - <;> exact ⟨_, rfl⟩
  intro x s u u' wf ok i alive
  have other (same) (off) := (i.other g key turn (c := c) f f' ok same off).mono (fun r _ e => Or.inr (a := Whole k (s.note x r.1)) e)
    le_rfl le_rfl
  cases x with
  | nonce | early | block | showNonce | showBlock => exact other rfl fun _ _ => nofun
  | arc n v U => exact other rfl fun _ _ e => e.elim (fun e => home_ne _ _ _ _ _ e.symm) nofun
  | enter a π =>
    refine other rfl ?_
    rintro a' n (⟨o, e⟩ | e)
    · exact target_ne _ _ _ _ _ e.symm
    · cases e; rw [ok.1] at n; cases n
  | low a b ch => exact other rfl fun _ _ e => home_ne _ _ _ _ _ e.symm
  | resp a ch => exact other rfl fun _ _ e => home_ne _ _ _ _ _ e.symm
  | spoil a =>
    by_cases n : (s.tries a).number = some k
    · exact Coupled.of_forall _ fun _ _ r => .inl (.of_spoil n r.1)
    refine other rfl ?_
    rintro a' n' (⟨o, e⟩ | e)
    · exact home_ne _ _ _ _ _ e.symm
    · cases e; exact n n'
  | release a =>
    refine other rfl ?_
    rintro a' n' (⟨o, e⟩ | e)
    · exact home_ne _ _ _ _ _ e.symm
    · cases e; exact alive (.of_release ok n')
  | settle a msg ρ =>
    by_cases n : (s.tries a).number = some k
    · have w := i.waits a n ok.1
      have live : ¬ Spent k s (.dither a) := by rintro ⟨_, e, -, ch⟩; cases e; exact ch ok.1
      obtain ⟨φ, h, e⟩ := settle_flat g key (modes k (.blind c)) turn (s := s) f msg ρ u i.points w
      obtain ⟨φ', h', e'⟩ := settle_flat g key (modes k (.blind c)) turn (s := s) f' msg ρ u' i.points' ((i.cells _ live).symm.trans w)
      rw [e, e']
      refine coupled_maps _ _ _ fun w => .inr ⟨rfl, i.masks, fun j d => ?_, fun j d => ?_, fun j d => ?_, fun a' n' ch => ?_⟩
      · have t : (s.note (.settle a msg ρ) (w, chalOf g key.pub.pk msg w)).tries a = _ := update_self ..
        have ne : j ≠ .dither a := fun e => d ⟨a, e, by rw [t]; exact n, by rw [t]; nofun⟩
        exact (h w j ne).trans ((i.cells j fun e => d (e.note ok _)).trans (h' w j ne).symm)
      · exact (i.points j d).imp fun _ e => (h w j fun e => d ⟨a, e⟩).trans e
      · exact (i.points' j d).imp fun _ e => (h' w j fun e => d ⟨a, e⟩).trans e
      · rw [note_number s (.settle a msg ρ) _ nofun] at n'
        obtain rfl := wf.unique a a' k n n'
        change (update s.tries a _ a).chal = none at ch
        rw [update_self] at ch; cases ch
    · refine other ?_ ?_
      · simp only [code]
        rw [if_neg fun ⟨j, e, h⟩ => n (hf j h ▸ e), if_neg fun ⟨j, e, h⟩ => n (hf' j h ▸ e)]
      · rintro a' n' (⟨o, e⟩ | e)
        · exact home_ne _ _ _ _ _ e.symm
        · cases e; exact n n'

end NunatakCores.Plain.Store
