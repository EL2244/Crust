import Flurry.Statement.OneTarget
import Flurry.Proof.EndLast
import Flurry.Proof.Shift
import ShortLived.Proof.ManyEndKeys
/-! # One target for all keys, the last step: uniform keys seldom meet, and they may be drawn ahead

A key id has at most U sums, and at most U offers open. Each new key vector is uniform. -/
noncomputable section
open Common
namespace Flurry.OneTarget
open Classical Finset Function Ending
open scoped ENNReal
variable {G : Setting} {φ : Type} {g : Fn G} {rho : Rho} {A : Mat} {n₀ : ℕ} {t : Vec 6 Fq} {I : Mem G → Prop}
  {K K' : Kept G} {m m' : Mem G}

/-! ## Two key ids with one public key -/
/-- The key id has a hidden piece, and v is the high part of its vector on one of its sums. -/
def Shows (g : Fn G) (m : Mem G) (K : Kept G) (kid : Dig) (v : Vec 6 (Fin 1024)) : Prop := K.plant kid ≠ none ∧
  ∃ j e x, (j, kid, e) ∈ m.opened ∧ (j, kid, x) ∈ m.sums ∧ high (keyOf g K.opens kid e x) = v
/-- Two key ids show one high part. -/
def Twins (g : Fn G) (m : Mem G) (K : Kept G) : Prop := ∃ kid kid' v, kid ≠ kid' ∧ Shows g m K kid v ∧ Shows g m K kid' v
theorem frame_twins {s s' : Mem G × Kept G} (h : Frame s s') : Twins g s'.1 s'.2 = Twins g s.1 s.2 := by
  simp only [Twins, Shows, h.1, h.2.1, h.2.2.1, h.2.2.2]
/-- A key that meets the vector of a planted key gives such a pair. -/
theorem Twins.of (h : Held g rho A n₀ t m K) {kid p} (hp : K.plant kid = some p) (e : p.1 = n₀) (tw : Twin g n₀ t m K) :
    Twins g m K := by
  obtain ⟨-, j, e', x, a, b, -, c⟩ := h.plant kid p hp
  obtain ⟨kid', j', e'', x', p', a', b', c', d', f'⟩ := tw
  refine ⟨kid', kid, high t, fun q => d' ?_, ⟨by rw [c']; nofun, j', e'', x', a', b', f'⟩, by rw [hp]; nofun, j, e', x, a, b,
    by rw [c e]⟩
  rw [q, hp] at c'; cases c'; exact e
/-- A bound on the mass of one high part of a uniform vector. -/
abbrev rare : ℝ≥0∞ := 1 / 2 ^ 15357
/-- One Open adds at most U² times that mass. -/
theorem twins_open {k} (h : Held g rho A n₀ t m K) (hI : m.Inv) (o : Opens m m' k) (hU : m.opened.length < G.U) (n sp) :
    mean (openLaw g A (mixed A G.U) m n k K sp) (fun K' => ind (Twins g m' K')) ≤ ind (Twins g m K) + G.U * (G.U * rare) := by
  have len : m.sums.length = m.opened.length := by simpa using congrArg List.length hI.sums
  have old {K' : Kept G} {u kid v} (op : K'.opens = more K.opens k u) (ne : kid ≠ k.kid) (pl : K'.plant kid = K.plant kid)
      (s : Shows g m' K' kid v) : Shows g m K kid v := by
    obtain ⟨c, j, e, x, a, b, f⟩ := s
    refine ⟨pl ▸ c, j, e, x, o.other a ne, ?_, by rwa [op, key_other ne] at f⟩
    rcases List.mem_cons.1 (o.sums ▸ b) with b | b
    · exact absurd (Prod.mk.inj (Prod.mk.inj b).2).1 ne
    · exact b
  rw [openLaw, mean_bind]
  by_cases hF : Final k.D k.i (m.Opened k.kid)
  · simp only [if_pos hF, mixed, if_pos (h.count.trans_lt hU), mean_map]
    have : Nonempty (Opening G) := ⟨k.toOpening⟩
    let w (y : Party G × Dig × Cover) := high (keyOf g K.opens y.2.1 (epsilon fun e => ∃ j, (j, y.2.1, e) ∈ m.opened) y.2.2)
    refine mean_le _ fun s _ => le_trans (mean_mono _ fun u _ => show _ ≤ ind (Twins g m K) + ind (∃ y ∈ m'.sums, ∃ y' ∈ m.sums,
      high (plain (y.2.2 - k.sum) + restOf g K k + u) = w y') from ?_) ?_
    · refine (ind_mono ?_).trans (ind_or_le _ _)
      have new {kid v} (ne : kid ≠ k.kid) (a : Shows g m' (Ending.planted g K n k sp s u) k.kid v)
          (b : Shows g m' (Ending.planted g K n k sp s u) kid v) :
          ∃ y ∈ m'.sums, ∃ y' ∈ m.sums, high (plain (y.2.2 - k.sum) + restOf g K k + u) = w y' := by
        obtain ⟨-, j', e', x', a', b', f'⟩ := old rfl ne (update_of_ne ne ..) b
        obtain ⟨-, j, e, x, a1, b1, f⟩ := a
        obtain rfl := o.same a1
        refine ⟨_, b1, _, b', ?_⟩
        rw [key_sum _ _ _ _ k.sum] at f
        erw [key_new o] at f
        obtain ⟨j'', he⟩ := epsilon_spec (p := fun e => ∃ j, (j, kid, e) ∈ m.opened) ⟨e', j', a'⟩
        have q : (epsilon fun e => ∃ j, (j, kid, e) ∈ m.opened) = e' := hI.opened.2.2.1 _ he _ a' rfl
        simp only [w]
        rw [q, f', add_assoc]; exact f
      rintro ⟨kid, kid', v, ne, a, b⟩
      by_cases c : kid = k.kid
      · exact .inr (new (fun e => ne (c.trans e.symm)) (c ▸ a) b)
      by_cases c' : kid' = k.kid
      · exact .inr (new c (c' ▸ b) a)
      · exact .inl ⟨kid, kid', v, ne, old rfl c (update_of_ne c ..) a, old rfl c' (update_of_ne c' ..) b⟩
    · rw [mean_add, mean_const]
      refine add_le_add le_rfl ((mean_list _ _ _ fun y => (mean_list (μ := rare) _ _ _ fun y' => ?_).trans
        (mul_le_mul_left (Nat.cast_le.2 (by omega : m.sums.length ≤ G.U)) _)).trans
        (mul_le_mul_left (Nat.cast_le.2 (by rw [o.sums, List.length_cons]; omega)) _))
      exact (Turn.unif_add _ fun u => ind (high u = w y')).trans_le (ShortLived.Many.EndProof.high_mass _)
  · simp only [if_neg hF, mean_pure]
    refine (mean_le _ fun s _ => ind_mono ?_).trans le_self_add
    have ne {kid v} (a : Shows g m' (Ending.shown K n k sp (image A s) s) kid v) : kid ≠ k.kid :=
      fun e => a.1 (by rw [e]; exact h.unplanted o)
    rintro ⟨kid, kid', v, d, a, b⟩
    have back {kid v} (a : Shows g m' (Ending.shown K n k sp (image A s) s) kid v) : Shows g m K kid v :=
      old (K' := Ending.shown K n k sp (image A s) s) rfl (ne a) rfl a
    exact ⟨kid, kid', v, d, back a, back b⟩
/-- What is left of the risk. -/
def risk (g : Fn G) (s : Mem G × Kept G) : ℝ≥0∞ :=
  ind (Twins g s.1 s.2) + (G.U - s.1.opened.length : ℕ) * (G.U * (G.U * rare))
theorem frame_risk {s s' : Mem G × Kept G} (h : Frame s s') : risk g s' = risk g s := by
  rw [risk, frame_twins h, h.1]; rfl
theorem risk_step (hI : Lasting I) (x : Call G) {s} (hs : Inv g rho A n₀ t I s) :
    mean (atFixed g (code A (mixed A G.U)) rho A x s) (fun r => risk g r.2) ≤ risk g s := by
  obtain ⟨m, K⟩ := s
  obtain ⟨i, h⟩ := hs
  by_cases hx : hard x
  swap
  · refine mean_le _ fun r hr => (frame_risk ?_).le
    have c := soft_step x hx (m, K) r hr
    exact ⟨c.2.1, c.2.2.1, c.1.1.opens, c.1.1.plant⟩
  cases x with
  | finish κ sp sum => exact mean_le _ fun r hr => (frame_risk (frame_finish κ sp sum r hr)).le
  | reveal κ τ salt S L sum msg => exact mean_le _ fun r hr => (frame_risk (frame_reveal κ τ salt S L sum msg r hr)).le
  | «open» n e sum =>
    obtain ⟨K', c, law⟩ | ⟨k, m', K', o, c, hU, law⟩ := open_cases g rho A (hI.inv m i) K n e sum
    · rw [law, mean_pure]; exact (frame_risk (Frame.calm c.mild.1)).le
    · rw [law, mean_bind]
      refine mean_le _ fun sp _ => ?_
      rw [mean_map]
      simp only [risk, mean_add, mean_const]
      refine (add_le_add (twins_open (h.mild c.mild) (hI.inv m i) o hU n sp) le_rfl).trans (le_of_eq ?_)
      rw [frame_twins (Frame.calm (m := m) c.mild.1), o.opened, List.length_cons, add_assoc,
        show G.U - m.opened.length = G.U - (m.opened.length + 1) + 1 by omega, Nat.cast_succ, add_mul, one_mul,
        add_comm (_ * (_ * rare))]
  | _ => simp [hard] at hx
/-- A run on uniform keys may be counted as lost once two key ids show one high part. -/
theorem worth_twins (hI : Lasting I) {fin : φ → Mem G × Kept G → ℝ≥0∞} (one : ∀ f s, fin f s ≤ 1)
    (p : Prog (Call G) Call.Reply φ) : worth (atFixed g (code A (mixed A G.U)) rho A) fin p (.empty, .empty) ≤
      worth (atFixed g (code A (mixed A G.U)) rho A) (fun f s => if Twins g s.1 s.2 then 0 else fin f s) p (.empty, .empty) +
        G.U ^ 3 * rare := by
  have : ∀ s, Inv g rho A G.U 0 I s → worth (atFixed g (code A (mixed A G.U)) rho A) fin p s ≤
      worth (atFixed g (code A (mixed A G.U)) rho A) (fun f s => if Twins g s.1 s.2 then 0 else fin f s) p s + risk g s := by
    induction p with
    | ret f =>
      intro s hs
      simp only [worth_ret]
      split_ifs with tw
      · exact (one f s).trans (le_add_left (le_add_right (if_pos tw).ge))
      · exact le_self_add
    | draw p k ih =>
      intro s hs
      rw [worth_draw, worth_draw]
      exact (mean_mono p fun b _ => ih b s hs).trans_eq (by rw [mean_add, mean_const])
    | ask x k ih =>
      intro s hs
      rw [worth_ask, worth_ask]
      refine (mean_mono _ fun r hr => ih r.1 r.2 (inv_step hI aims_none x hs r hr)).trans ?_
      rw [mean_add]; exact add_le_add le_rfl (risk_step hI x hs)
  refine (this _ (inv_start hI)).trans (add_le_add le_rfl (le_of_eq ?_))
  simp only [risk, Twins, Shows, Mem.empty, List.not_mem_nil, false_and, exists_false, and_false, ind, if_false, zero_add,
    List.length_nil, Nat.sub_zero, pow_succ, pow_zero, one_mul, mul_assoc]

/-! ## Draws ahead -/
/-- The vectors of all keys may be drawn before the run. -/
theorem ahead (fin : φ → Mem G × Kept G → ℝ≥0∞) (p : Prog (Call G) Call.Reply φ) : ∀ s,
    (mean (each G.U fun _ => unif (Vec 6 Fq)) fun k => worth (atFixed g (code A (planted A k)) rho A) fin p s) =
      worth (atFixed g (code A (mixed A G.U)) rho A) fin p s := by
  induction p with
  | ret a => intro s; simp only [worth_ret, mean_const]
  | draw q k ih => intro s; simp only [worth_draw]; rw [mean_comm]; simp only [ih]
  | ask x k ih =>
    intro s
    simp only [worth_ask]
    have calm (e : ∀ b : Fin G.U → Vec 6 Fq, atFixed g (code A (planted A b)) rho A x s = atFixed g (code A (mixed A G.U)) rho A x s) :
        (mean (each G.U fun _ => unif (Vec 6 Fq)) fun b => mean (atFixed g (code A (planted A b)) rho A x s) fun r =>
          worth (atFixed g (code A (planted A b)) rho A) fin (k r.1) r.2) =
        mean (atFixed g (code A (mixed A G.U)) rho A x s) fun r =>
          worth (atFixed g (code A (mixed A G.U)) rho A) fin (k r.1) r.2 := by
      simp only [e]; rw [mean_comm]; simp only [ih]
    by_cases hτ : s.2.count < G.U
    swap
    · exact calm fun b => Shift.step_congr g A rho x s (by funext r s'; simp only [planted, mixed, dif_neg hτ, if_neg hτ])
    rcases Shift.either_step g A rho x s with h | ⟨pre, t, e, h, h'⟩
    · exact calm fun b => h.1 ..
    have h (m : Maker) : atFixed g (code A m) rho A x s = _ := h m
    have later (b : Fin G.U → Vec 6 Fq) (u y s' v) :
        worth (atFixed g (code A (planted A (update b ⟨_, hτ⟩ u))) rho A) fin (k (e y s' v).1) (e y s' v).2 =
        worth (atFixed g (code A (planted A b)) rho A) fin (k (e y s' v).1) (e y s' v).2 :=
      Shift.after g A rho fin _ _ fun i hi => by
        have c : (e y s' v).2.2.count = _ := h' y s' v
        funext r s''
        simp only [planted]
        split_ifs with l
        · rw [update_of_ne fun q => by have := congrArg Fin.val q; dsimp only at this; omega]
        · rfl
    have now (b : Fin G.U → Vec 6 Fq) (u s') : planted A (update b ⟨_, hτ⟩ u) s.2.count t s' = PMF.pure (u - t) := by
      simp only [planted, dif_pos hτ, update_self]; rfl
    have new (s') : mixed A G.U s.2.count t s' = unif _ := if_pos hτ
    rw [mean_each_update _ ⟨_, hτ⟩]
    simp only [h, mean_bind, mean_pure, now, new, later]
    rw [mean_congr _ fun u _ => mean_comm .., mean_comm]
    refine mean_congr _ fun y _ => ?_
    rw [mean_congr _ fun u _ => mean_comm .., mean_comm]
    refine mean_congr _ fun s' _ => ?_
    simp only [ih]
    exact Turn.unif_sub t fun v => worth (atFixed g (code A (mixed A G.U)) rho A) fin (k (e y s' v).1) (e y s' v).2
end Flurry.OneTarget
