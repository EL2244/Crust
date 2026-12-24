import MoulinUnaided.Proof.Box.BaseRows
open Moulin
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal

section
variable {Ω ι : Type} [Fintype Ω] [Nonempty Ω] (Lν : Lens Ω Moulin.F) (f : Ω → ℝ≥0∞)
theorem spread_one (La : Lens Ω Moulin.F) {e : Moulin.F} (he : e ≠ 0) (c : Ω → Moulin.F) (hc : ∀ w a, c (La.put w a) = c w)
    (hf : ∀ w a ν, f (Lν.put (La.put w a) ν) = f (Lν.put w ν)) :
    avg (unif Ω) (fun w => f (Lν.put w (La.get w * e + c w))) = avg (unif Ω) f := by
  rw [La.fresh (fun w a => f (Lν.put w (a * e + c w))) fun w a => funext fun x => by rw [hc, hf], Lν.redraw f]
  exact congrArg _ (funext fun w =>
    mean_unif_equiv ((Equiv.mulRight₀ e he).trans (Equiv.addRight (c w))) fun ν => f (Lν.put w ν))
theorem mean_keys [Fintype ι] [DecidableEq ι] {e : ι → Moulin.F} (he : e ≠ 0) (F : Moulin.F → ℝ≥0∞) :
    avg (unif (ι → Moulin.F)) (fun α => F (∑ i, α i * e i)) = avg (unif Moulin.F) F := by
  obtain ⟨i, hi⟩ := ne_iff.1 he
  refine mean_unif_onto (AddMonoidHom.mk' (fun α : ι → Moulin.F => ∑ i, α i * e i) fun a b => by
    simp only [Pi.add_apply, add_mul, sum_add_distrib]) (fun y => ⟨Pi.single i (y / e i), ?_⟩) F
  simp only [AddMonoidHom.mk'_apply, Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  exact div_mul_cancel₀ y hi
theorem spread_all [Fintype ι] [DecidableEq ι] (Lβ : Lens Ω (ι → Moulin.F)) (e : Ω → ι → Moulin.F) (he : ∀ w b, e (Lβ.put w b) = e w)
    (hf : ∀ w b ν, f (Lν.put (Lβ.put w b) ν) = f (Lν.put w ν)) (h1 : ∀ w, f w ≤ 1) :
    avg (unif Ω) (fun w => f (Lν.put w (∑ i, Lβ.get w i * e w i))) ≤
      avg (unif Ω) f + avg (unif Ω) fun w => if e w = 0 then 1 else 0 := by
  rw [Lβ.fresh (fun w b => f (Lν.put w (∑ i, b i * e w i))) fun w a => funext fun x => by rw [he, hf], Lν.redraw f,
    ← mean_add]
  refine mean_mono _ fun w _ => ?_
  split_ifs with h
  · exact le_add_left (mean_le _ fun _ _ => h1 _)
  · rw [add_zero, mean_keys h fun ν => f (Lν.put w ν)]
end
theorem mean_three (p : ℕ) [NeZero p] (b : Fin 3 → ZMod p) [∀ a, Decidable (a = b)] :
    avg (unif (Fin 3 → ZMod p)) (fun a => if a = b then 1 else 0) = ((p : ℝ≥0∞) ^ 3)⁻¹ := by
  rw [← Nat.cast_pow, show p ^ 3 = Fintype.card (Fin 3 → ZMod p) by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]]
  convert mean_unif_point b
theorem mean_tk (tk₀ : Fin 3 → Fp) : avg (unif (Fin 3 → Fp)) (fun tk => if tk = tk₀ then 1 else 0) = unit :=
  mean_three Moulin.P tk₀

variable {G : Setup} {O : Table} {D : Duo G} {n : Noises G} {r : ℕ} {j : Party G} {u : Run G} {v v' : Noise}
def Noise.Near (v v' : Noise) : Prop := v.tk = v'.tk ∧ v.ψ = v'.ψ ∧ v.ψq = v'.ψq ∧ v.try = v'.try
theorem Noises.put_put (hr : r < G.runs) {A B : Type} (M : Lens Noise A) (M' : Lens Noise B) (a b) :
    (Noises.field hr M).put ((Noises.field hr M').put n b) a = n.set r (M.put (M'.put (nth n r) b) a) := by
  rw [Noises.field_put, Noises.field_put, Noises.nth_set _ _ hr]
  exact (Noises.lens hr).put_put ..
theorem Duo.plus_set_put (hu : D.1.s.runs[r]? = some u) (hl : lead u.parties = some j) (h : v.Near (nth n r)) (c) :
    (D.plus O (n.set r v)).put r j c = (D.plus O n).put r j c := by
  have e := (D.set (D.1.s.put r j ⟨[], .idle⟩)).plus_set O n h.1
    (fun u' j' hu' hl' => by
      obtain rfl : j' = j := State.Leads.unique (s := D.1.s) ⟨u', hu', hl'⟩ ⟨u, hu, hl⟩
      rw [State.put_member]; rfl)
    (fun _ _ _ _ _ _ => Known.wave_congr _ h.2.2.2 _) fun _ _ _ => Known.held_congr _ h.2.1 h.2.2.1 ..
  rw [Duo.plus_put, Duo.plus_put] at e
  simpa only [State.put_put] using congrArg (·.put r j c) e
theorem Duo.plus_put_set (hr : r < G.runs) (hu : D.1.s.runs[r]? = some u) (hl : lead u.parties = some j)
    (h : v.Near (nth n r)) (b) : (D.set (D.1.s.put r j b)).plus O (n.set r v) =
      (D.plus O n).put r j ((D.known O n r u).member v u b) := by
  rw [Duo.plus_put, Duo.plus_set_put hu hl h, Duo.onMember_lead O _ hu hl, D.known_set O n h.1, Noises.nth_set _ _ hr]
theorem Duo.plus_echo_set (hr : r < G.runs) (hu : D.1.s.runs[r]? = some u) (hl : lead u.parties = some j)
    (h : v.Near (nth n r)) (b x) : (D.set (D.1.s.echo r j b x)).plus O (n.set r v) =
      (D.plus O n).echo r j ((D.known O n r u).member v u b) x :=
  congrArg (fun s : State G => { s with tags := (j, r, b.seen, x) :: D.1.s.tags }) (Duo.plus_put_set hr hu hl h b)

theorem couples_pure {x : Call G} {o : x.Reply} {D' : Duo G} (hs : fixed O (both x D) = PMF.pure (o, D'))
    (S : Noises G → State G) (hr : ∀ n, fixed O (answer x (D.plus O n)) = PMF.pure (o, S n))
    (h : ∀ F : State G → ℝ≥0∞, (∀ s, F s ≤ 1) → avg (unif (Noises G)) (fun n => F (S n)) ≤
      avg (unif (Noises G)) (fun n => F (D'.plus O n)) + D.1.s.lawCost x * unit) : Couples O D x := fun F hF => by
  simp only [hs, hr, mean_pure]
  exact h (fun s => F (o, s)) fun _ => hF _
theorem fixed_net {s : State G} (hu : s.runs[r]? = some u) (x) {m s'} (h : s.step r j u x = pure (some (m, s'))) :
    fixed O (answer (.net r j x) s) = PMF.pure (some m, s') := by
  simp only [answer, State.inRun, hu, Option.elim, h, fixed_tried, fixed_pure, PMF.pure_map, Option.map_some]
theorem both_net (x) : fixed O (both (.net r j x) D) = (onBox G O (D.1.before D.Valid r j x) D.2).bind fun m =>
    (fixed O (answer (.net r j x) m.1.s)).map fun o => (o.1, Duo.set m o.2) := both_then O rfl
theorem entry_le (shifts : Shifts) (f : D.Facts O) (hu : D.1.s.runs[r]? = some u) {d : Auth Fp}
    (hd : ¬ Valid u.row (D.holder u.of).s (D.1.told r) d) (W : Noises G → State G)
    (hW : ∀ (n : Noises G) b c, W (n.set r (((nth n r).setβ b).setν c)) = W (n.set r ((nth n r).setν c)))
    (F : State G → ℝ≥0∞) (hF : ∀ s, F s ≤ 1) :
    avg (unif (Noises G)) (fun n => F (W (n.set r ((nth n r).setν
      (∑ b, (nth n r).β b * ((D.known O n r u).key + (d - (D.1.told r).d)).miss b))))) ≤
      avg (unif (Noises G)) (fun n => F (W n)) + unit := by
  have hr := f.run_lt hu
  obtain ⟨tk₀, h₀⟩ := not_valid shifts hd
  refine (spread_all (Noises.field hr Noise.onν) (fun n => F (W n)) (Noises.field hr Noise.onβ)
    (fun n => ((D.known O n r u).key + (d - (D.1.told r).d)).miss) (fun n b => ?_) (fun n b c => ?_) fun _ => hF _).trans
    (add_le_add_right ?_ _)
  · rw [Noises.field_put, D.known_set O n (by rfl)]
  · rw [Noises.put_put]; exact congrArg F (hW n b c)
  · rw [← mean_tk tk₀, ← (Noises.field (f.of_lt hu) Noise.onTk).law]
    refine mean_mono _ fun n _ => ?_
    split_ifs with e e'
    · rfl
    · exact absurd (h₀ _ e) e'
    all_goals exact zero_le
end MoulinUnaided.Box
