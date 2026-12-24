import Gyre.Records.Quantum.Proof.ScrubPair
import Gyre.Late.Proof.ChainLaw
/-! # In game 1 a touch is a guess

A run under one choice of the uniform link keys goes as a run under another choice, until an encapsulation outside the links gives a hidden key
of either. Each run is independent of the other choice. So such an event has at most twice the chance of a guess for each encapsulation. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted.Scrub
open Common Gyre.Circuit Classical Finset Function Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start Path lawWith_serve_eq)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (Coupled.of_left)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α : Type}

section General
variable {Q σ : Type} {R : Q → Type} {h h' : (x : Q) → σ → PMF (R x × σ)} {Rel : σ → σ → Prop} {B B' : σ → Prop}
/-- Two hosts stay coupled until an event on either side, which that side keeps. -/
theorem coupled_escape (hh : ∀ x s t, Rel s t → Coupled (fun r r' => (r.1 = r'.1 ∧ Rel r.2 r'.2) ∨ B r.2 ∨ B' r'.2) 1 0 (h x s) (h' x t))
    (stay : ∀ x s, B s → ∀ r ∈ (h x s).support, B r.2) (stay' : ∀ x s, B' s → ∀ r ∈ (h' x s).support, B' r.2) (c : Prog Q R α) {s t : σ}
    (hs : Rel s t) : Coupled (fun r r' => Rel r.2 r'.2 ∨ B r.2 ∨ B' r'.2) 1 0 (lawWith h c s) (lawWith h' c t) := by
  induction c generalizing s t with
  | ret a => exact Coupled.pure (.inl hs)
  | draw q k ih => exact andThen (Coupled.refl q) fun a _ e => e ▸ ih a hs
  | ask x k ih =>
    refine andThen (hh x s t hs) fun r r' e => ?_
    rcases e with ⟨e, e'⟩ | e | e
    · rw [← e]; exact ih r.1 e'
    · exact Coupled.of_left _ fun a ha _ => .inr (.inl (lawWith_inv stay _ e a ha))
    · exact Coupled.of_forall _ fun a ha _ => .inr (.inr (lawWith_inv stay' _ e a ha))
end General

variable {z : Seeds p.N π} {ω : Late.Draws (kinds p π)} {enc : Use × Digest → Bytes} {mat : Rho → Vec 6 Fq → List Fq}
  {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
theorem rest_grown (n x M o) (m : Mem p π) (r : (Option (Digest × (Party p → Option (π.kem.CT × Key))) × Log p π) × Book p.N π) (U : Known p π) :
    ∀ w ∈ (lawWith (ro law₂) (r.1.1.elim (pure ({}, { m with book := r.2 }, r.1.2))
      fun y => dealTail 1 z ω enc n x M o { m with book := r.2 } y.1 y.2 r.1.2) U).support, Grown 0 r.2 w.1.2.1.book := by
  obtain ⟨⟨_ | y, l⟩, b⟩ := r <;> intro w hw
  · rw [mem_lawWith_pure.1 hw]; exact .refl ..
  obtain ⟨k, -, hw⟩ := mem_lawWith_seq.1 hw
  obtain ⟨u, -, hw⟩ := mem_lawWith_seq.1 hw
  obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hw
  exact inside_grown (t_body (fun _ => both _) ..).calls _ _ v hv
variable [Inhabited π.kem.EK]
theorem host_grown (x : In p π ⊕ Move p π) (u : (Mem p π × Log p π) × Known p π) :
    ∀ r ∈ (under (ro law₂) (host 1 z ω enc mat Γ H E) x u).support, Grown (p.N * x.isRight.toNat) u.1.1.book r.2.1.1.book := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases x with x | mv
  · rw [host_read] at hy
    obtain ⟨v, -, rfl⟩ := mem_lawWith_map.1 hy; exact .refl ..
  by_cases h : Stop z u.1
  · rw [host_stop _ _ _ _ _ _ _ _ mv h] at hy
    rw [mem_lawWith_pure.1 hy]; exact .refl ..
  rw [host_move _ _ _ _ _ _ _ _ mv h] at hy
  obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy
  show Grown (p.N * 1) _ (settle z _ _).2.1.book
  rw [(settle_book ..).1, mul_one]
  rcases moveAt_cases enc mat Γ H E mv u.1.1 with ⟨n, M, a, o, x, -, -, e⟩ | ⟨hm, e⟩ <;> rw [e] at hv
  · rw [dealAt_tail] at hv
    obtain ⟨w, hw, hv⟩ := mem_lawWith_seq.1 hv
    have g := inside_grown (t_checkList ..).calls _ _ w hw
    have g' := rest_grown _ _ _ _ _ _ _ v hv
    exact ⟨fun _ k => g'.1 (g.1 k), g'.2.trans g.2⟩
  · obtain ⟨k, hk⟩ := noted_eq z Γ H E u.1.1 mv
    rw [hk] at hv
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hv
    exact inside_grown (m := { u.1.1 with gifts := k }) (Twin.calls (e_drive mat Γ H E _ hm)) _ _ w hw

section Pair
variable (hz : Apart z) {u u' : Tag π.seats → Slot π → Key} (hu : ¬ Opens (keyed z u)) (hu' : ¬ Opens (keyed z u')) {U U' : Known p π}
include hz hu hu'
omit [Inhabited π.kem.EK] in
theorem inside_couples {β : Type} {R : α → β → Prop} {n} {c : Code p π α} {c' : Code p π β} (h : Twin (Mates (keyed z u) (keyed z u')) R n c c')
    (ν inlaid) (m : Mem p π) (l : Log p π) (hU : Match (keyed z u) (keyed z u') U U') :
    Coupled (fun r r' => (R r.1.1.1 r'.1.1.1 ∧ r.1.1.2 = r'.1.1.2 ∧ r.1.2 = r'.1.2 ∧ Match (keyed z u) (keyed z u') r.2 r'.2) ∨
        Wrap (keyed z u') r.1.2 ∨ Wrap (keyed z u) r'.1.2) 1 0
      (lawWith (ro law₂) (inside (keyed z u) ν inlaid m (logged c l)) U) (lawWith (ro law₂) (inside (keyed z u') ν inlaid m (logged c' l)) U') := by
  rw [lawWith_inside, lawWith_inside]
  exact Coupled.map ((h.couples hz hu hu' ν inlaid m _ hU).mono
    (fun r r' k => k.imp (fun k => ⟨k.1, congrArg (·.2) k.2.1, congrArg (·.1) k.2.1, k.2.2⟩) id) le_rfl le_rfl)
theorem move_couples (mv : Move p π) (m : Mem p π) (l : Log p π) (hU : Match (keyed z u) (keyed z u') U U') :
    Coupled (fun r r' => (r.1 = r'.1 ∧ Match (keyed z u) (keyed z u') r.2 r'.2) ∨ Wrap (keyed z u') r.1.2.1.book ∨ Wrap (keyed z u) r'.1.2.1.book) 1 0
      (lawWith (ro law₂) (moveAt 1 (keyed z u) ω enc mat Γ H E mv m l) U) (lawWith (ro law₂) (moveAt 1 (keyed z u') ω enc mat Γ H E mv m l) U') := by
  rcases moveAt_cases enc mat Γ H E mv m with ⟨n, M, a, o, x, -, -, e⟩ | ⟨hm, e⟩ <;> rw [e, e]
  · rw [dealAt_tail, dealAt_tail, lawWith_seq, lawWith_seq]
    refine andThen (inside_couples hz hu hu' (t_checkList ..) _ _ m l hU) fun r r' k => ?_
    rcases k with k | k | k
    swap; · exact Coupled.of_left _ fun w hw _ => .inr (.inl (k.grow (rest_grown _ _ _ _ _ _ _ w hw)))
    swap; · exact Coupled.of_forall _ fun w hw _ => .inr (.inr (k.grow (rest_grown _ _ _ _ _ _ _ w hw)))
    obtain ⟨⟨⟨y, l₁⟩, b⟩, V⟩ := r; obtain ⟨⟨⟨y', _⟩, _⟩, V'⟩ := r'
    obtain ⟨⟨rfl, rfl⟩ | ⟨sid, e, e', rfl, rfl, k⟩, rfl, rfl, hV⟩ := k
    · exact Coupled.pure (.inl ⟨rfl, hV⟩)
    dsimp only [Option.elim, dealTail]
    rw [lawWith_seq, lawWith_seq]
    refine andThen (match_path ((keysAt_priv x sid M).mono (fun a k ⟨y, e, _⟩ => k y e) fun _ => id) hV) fun ⟨κ, W⟩ ⟨_, W'⟩ ⟨e₁, _, hW⟩ => ?_
    cases e₁
    rw [lawWith_sample_seq, lawWith_sample_seq]
    refine andThen (Coupled.refl _) fun v _ ev => ?_
    subst ev
    rw [lawWith_map, lawWith_map]
    refine Coupled.map ((inside_couples hz hu hu' (t_body k x sid M o κ) _ _ _ l₁ hW).mono (fun r r' k => k.imp (fun k => ⟨?_, k.2.2.2⟩) id) le_rfl le_rfl)
    dsimp only; rw [k.1, k.2.1, k.2.2.1]
  · obtain ⟨k, hk⟩ := noted_eq z Γ H E m mv
    rw [show noted (keyed z u) Γ H E m mv = _ from hk, show noted (keyed z u') Γ H E m mv = _ from hk, otherAt, otherAt, lawWith_map, lawWith_map]
    refine Coupled.map ((inside_couples hz hu hu' (e_drive (enc := enc) mat Γ H E z.public hm) _ _ _ l hU).mono
      (fun r r' k => k.imp (fun k => ⟨?_, k.2.2.2⟩) id) le_rfl le_rfl)
    dsimp only; rw [k.1, k.2.1, k.2.2.1]
theorem host_couples (x : In p π ⊕ Move p π) (s s' : (Mem p π × Log p π) × Known p π) (h : s.1 = s'.1 ∧ Match (keyed z u) (keyed z u') s.2 s'.2) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ Match (keyed z u) (keyed z u') r.2.2 r'.2.2) ∨
        Wrap (keyed z u') r.2.1.1.book ∨ Wrap (keyed z u) r'.2.1.1.book) 1 0
      (under (ro law₂) (host 1 (keyed z u) ω enc mat Γ H E) x s) (under (ro law₂) (host 1 (keyed z u') ω enc mat Γ H E) x s') := by
  obtain ⟨s, U⟩ := s; obtain ⟨_, U'⟩ := s'; obtain ⟨rfl, hU⟩ := h
  by_cases w' : Wrap (keyed z u') s.1.book
  · exact Coupled.of_left _ fun r hr _ => .inr (.inl (w'.grow (host_grown x _ r hr)))
  by_cases w : Wrap (keyed z u) s.1.book
  · exact Coupled.of_forall _ fun r hr _ => .inr (.inr (w.grow (host_grown x _ r hr)))
  have stop {u} (hu : ¬ Opens (keyed z u)) {s : Mem p π × Log p π} (w : ¬ Wrap (keyed z u) s.1.book) : Stop (keyed z u) s ↔ Clash s.2 :=
    or_iff_left fun t => t.elim w hu
  unfold under
  rcases x with x | mv
  · have := look_open (z := keyed z u) (z' := keyed z u') 0 (honest := False) (all := (1 : Stage) = 0) ((1 : Stage) = 3) s.1 (x := x) (.inr (by decide))
    rw [host_read, host_read, this.1, lawWith_map, lawWith_map, PMF.map_comp, PMF.map_comp]
    exact Coupled.map ((match_path this.2 hU).mono (fun r r' k => .inl ⟨k.1, rfl, k.2.2⟩) le_rfl le_rfl)
  by_cases hc : Clash s.2
  · rw [host_stop _ _ _ _ _ _ _ _ mv (.inl hc), host_stop _ _ _ _ _ _ _ _ mv (.inl hc)]
    exact Coupled.map (Coupled.pure (.inl ⟨rfl, rfl, hU⟩))
  rw [host_move _ _ _ _ _ _ _ _ mv (mt (stop hu w).1 hc), host_move _ _ _ _ _ _ _ _ mv (mt (stop hu' w').1 hc), lawWith_map, lawWith_map,
    PMF.map_comp, PMF.map_comp]
  refine Coupled.map ((move_couples hz hu hu' mv s.1 s.2 hU).mono (fun r r' k => ?_) le_rfl le_rfl)
  dsimp only [comp]
  rw [(settle_book ..).1, (settle_book ..).1]
  by_cases v' : Wrap (keyed z u') r.1.2.1.book
  · exact .inr (.inl v')
  by_cases v : Wrap (keyed z u) r'.1.2.1.book
  · exact .inr (.inr v)
  obtain ⟨e, k⟩ := k.resolve_right fun k => k.elim v' v
  have : settle (keyed z u) s.1 r.1 = settle (keyed z u') s.1 r'.1 := by
    rw [e] at v' ⊢; unfold settle; simp only [stop hu v, stop hu' v']
  exact .inl ⟨congrArg (·.1) this, congrArg (·.2) this, k⟩
end Pair

/-! ## Counting -/
omit [Inhabited π.kem.EK] in
theorem guess (ct : π.kem.CT) (v : Key) :
    mean (unif (Tag π.seats → Slot π → Key)) (fun u => Common.ind (secret (keyed z u) ct = some v)) ≤ (2 ^ 256)⁻¹ := by
  have e (u) : secret (keyed z u) ct = ((List.finRange π.slots).findSome? fun b =>
      ((List.finRange (π.seats * 2)).find? fun t => True ∧ (z.link t b).1 = ct).map fun t => (t, b)).map fun x => u x.1 x.2 := by
    rw [List.map_findSome?]; unfold secret; congr 1; funext b; rw [comp, Option.map_map]
    unfold uniformKey; congr 2; funext t; exact decide_eq_decide.2 Iff.rfl
  simp only [e]
  generalize List.findSome? _ _ = o
  rcases o with _ | x
  · simp
  have := mean_unif_congr ((Equiv.curry (Tag π.seats) (Slot π) Key).symm.trans (Equiv.funSplitAt x Key)) fun y => Common.ind (y.1 = v)
  simp only [Option.map_some, Option.some.injEq]
  refine (le_of_eq this).trans ?_
  rw [mean_unif_prod]
  simp only [mean_const]
  rw [mean_ind_eq, unif_apply]
  simp only [Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin]
  norm_num
omit [Inhabited π.kem.EK] in
theorem wrap_le (b : Book p.N π) :
    mean (unif (Tag π.seats → Slot π → Key)) (fun u => Common.ind (Wrap (keyed z u) b)) ≤ b.wraps.length * (2 ^ 256)⁻¹ := by
  simp only [Wrap, ← List.mem_toFinset]
  refine (mean_ind_exists_le ..).trans ((sum_le_sum fun w _ => guess w.2.1 w.2.2).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  gcongr
  exact_mod_cast List.toFinset_card_le _
omit [Inhabited π.kem.EK] in
theorem opens_le : mean (unif (Tag π.seats → Slot π → Key)) (fun u => Common.ind (Opens (keyed z u))) ≤ (linked π * π.slots : ℕ) * (2 ^ 256)⁻¹ := by
  refine (mean_ind_mono _ (E' := fun u => ∃ x ∈ (univ : Finset (Tag π.seats × Slot π × Slot π)),
    secret (keyed z u) (z.link x.1 x.2.1).1 = some (π.opens (z.kem x.2.2).2 (z.link x.1 x.2.1).1)) fun u _ ⟨t, a, a', _, h⟩ =>
      ⟨(t, a, a'), mem_univ _, h⟩).trans ((mean_ind_exists_le ..).trans ((sum_le_sum fun w _ => guess _ _).trans (le_of_eq ?_)))
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, linked]
  congr 2; ring
variable (z ω enc mat Γ H E)
/-- The end of a run of game 1. -/
def ends (A : Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) α) : PMF (α × (Mem p π × Log p π) × Known p π) :=
  lawWith (under (ro law₂) (host 1 z ω enc mat Γ H E)) A ((.empty, []), fun _ => none)
variable {z}
/-- The chance of a touch in game 1, over the uniform link keys. -/
theorem touch_le (hz : Apart z) {A : Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) α} {a : ℕ} (hA : Law.Calls Sum.isRight A a) :
    mean (unif (Tag π.seats → Slot π → Key)) (fun u => mean (ends (keyed z u) ω enc mat Γ H E A) fun r => Common.ind (Touch (keyed z u) r.2.1.1.book)) ≤
      (2 * p.N * a + linked π * π.slots : ℕ) * (2 ^ 256)⁻¹ := by
  let W (u v) := mean (ends (keyed z u) ω enc mat Γ H E A) fun r => Common.ind (Wrap (keyed z v) r.2.1.1.book)
  let c (u) := Common.ind (¬ Opens (keyed z u))
  let q := unif (Tag π.seats → Slot π → Key)
  let w : ℝ≥0∞ := (p.N * a : ℕ) * (2 ^ 256)⁻¹
  have one (u u') : c u * c u' * W u u ≤ c u * W u u' + c u' * W u' u := by
    by_cases hu : Opens (keyed z u)
    · simp [c, ind_neg (not_not.2 hu)]
    by_cases hu' : Opens (keyed z u')
    · simp [c, ind_neg (not_not.2 hu')]
    simp only [c, ind_pos hu, ind_pos hu', one_mul]
    have := coupled_escape (σ := (Mem p π × Log p π) × Known p π) (Rel := fun s s' => s.1 = s'.1 ∧ Match (keyed z u) (keyed z u') s.2 s'.2)
      (B := fun s => Wrap (keyed z u') s.1.1.book) (B' := fun s => Wrap (keyed z u) s.1.1.book) (host_couples (ω := ω) (enc := enc) (mat := mat) (Γ := Γ) (H := H) (E := E) hz hu hu')
      (fun x s h r hr => h.grow (host_grown x s r hr)) (fun x s h r hr => h.grow (host_grown x s r hr)) A
      (s := ((.empty, []), fun _ => none)) (t := ((.empty, []), fun _ => none)) ⟨rfl, fun _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩
      (fun r => Common.ind (Wrap (keyed z u) r.2.1.1.book ∧ ¬ Wrap (keyed z u') r.2.1.1.book)) (fun r => Common.ind (Wrap (keyed z u) r.2.1.1.book))
      (fun _ => ind_le_one _) fun r r' k => ind_mono fun h => k.elim (fun k => k.1 ▸ h.1) fun k => k.resolve_left h.2
    rw [one_mul, add_zero] at this
    refine le_trans ?_ (add_le_add le_rfl this)
    exact (mean_ind_mono _ fun r _ h => (Classical.em _).imp id fun n => ⟨h, n⟩).trans (mean_ind_or_le ..)
  have two (u) : mean q (W u) ≤ w := by
    rw [show mean q (W u) = _ from mean_comm ..]
    refine mean_le _ fun r hr => (wrap_le _).trans ?_
    obtain ⟨k, h⟩ := lawWith_inv_calls (Inv := fun k (s : (Mem p π × Log p π) × Known p π) => s.1.1.book.wraps.length + p.N * k ≤ p.N * a)
      (fun x s k hk h r hr => by
        have := (host_grown x s r hr).2
        have e : p.N * k = p.N * (k - x.isRight.toNat) + p.N * x.isRight.toNat := by rw [← Nat.mul_add, Nat.sub_add_cancel hk]
        omega) hA (by simp [Mem.empty, Book.empty]) r hr
    unfold w
    gcongr
    exact le_trans (Nat.le_add_right ..) h
  have c1 (u) : c u ≤ 1 := ind_le_one _
  have three : mean q (fun u => c u * W u u) ≤ 2 * w := by
    by_cases h0 : mean q c = 0
    · refine le_trans (mean_mono _ fun u _ => ?_) (h0.le.trans zero_le)
      exact mul_le_of_le_one_right' (mean_ind_le_one ..)
    refine (ENNReal.mul_le_mul_iff_right h0 (mean_ne_top _ c1)).1 ?_
    calc mean q c * mean q (fun u => c u * W u u) = mean q fun u' => mean q fun u => c u * c u' * W u u := by
          rw [← mean_mul_const]; congr 1; funext u'; rw [← mean_mul]; congr 1; funext u; ring
      _ ≤ mean q fun u' => mean q fun u => c u * W u u' + c u' * W u' u := mean_mono _ fun _ _ => mean_mono _ fun _ _ => one ..
      _ = mean q (fun u => c u * mean q (W u)) + mean q (fun u => c u * mean q (W u)) := by
          simp only [mean_add, mean_mul]; rw [mean_comm]; simp only [mean_mul]
      _ ≤ mean q (fun u => c u * w) + mean q (fun u => c u * w) := by gcongr <;> exact mean_mono _ fun u _ => mul_le_mul_right (two u) _
      _ = _ := by rw [mean_mul_const]; ring
  refine le_trans (mean_mono _ (g' := fun u => c u * W u u + Common.ind (Opens (keyed z u))) fun u _ => ?_) ?_
  · by_cases hu : Opens (keyed z u)
    · rw [ind_pos hu]; exact (mean_ind_le_one ..).trans le_add_self
    · simp only [c, ind_pos hu, one_mul]; exact (mean_ind_mono _ fun r _ h => h.resolve_right hu).trans le_self_add
  · rw [mean_add]
    refine (add_le_add three opens_le).trans (le_of_eq ?_)
    unfold w; push_cast; ring
end Gyre.Records.Typed.Lifted.Scrub
