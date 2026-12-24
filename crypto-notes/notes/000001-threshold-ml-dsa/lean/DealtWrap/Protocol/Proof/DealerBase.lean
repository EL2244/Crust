import DealtWrap.Protocol.Proof.Views
/-! # Tools for the calls of the dealer and for loading -/
noncomputable section
namespace DealtWrap.Protocol
open Common Finset Classical Function
open scoped ENNReal
set_option synthInstance.maxSize 4096

/-! ## Uniform values -/
/-- One share of a uniform family, given by a value that is one to one in it. -/
theorem mean_star {ι X Y : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] (i : ι)
    (e : (ι → X) → Y → X) (hb : ∀ V, Bijective (e V)) (φ : (ι → X) → ℝ≥0∞) :
    mean (unif (ι → X)) φ = mean (unif (ι → X)) fun V => mean (unif Y) fun y => φ (update V i (e V y)) := by
  rw [mean_redraw (fun V : ι → X => V i) (fun V => update V i) (fun _ _ => by simp) (fun _ _ => by simp), mean_comm]
  exact congrArg _ (funext fun V => mean_bijective (hb V) fun x => φ (update V i x))
theorem triangle {A B : Type} [AddCommGroup A] [AddCommGroup B] [Finite A] [Finite B] (f : A → B) (k r : A × B) :
    Bijective fun y : A × B => (y.1, f y.1) - (k + (0, y.2) + r) := by
  refine Finite.injective_iff_bijective.1 fun y y' h => ?_
  have a : y.1 = y'.1 := by simpa using congrArg Prod.fst h
  refine Prod.ext a ?_
  simpa [a] using congrArg Prod.snd h
theorem sum_star {ι A B : Type} [DecidableEq ι] [AddCommGroup A] [AddCommGroup B] {s : Finset ι} {i : ι} (hi : i ∈ s) (k t : A × B)
    (b : B) (V : ι → A × B) : k + ∑ l ∈ s, update V i (t - (k + (0, b) + ∑ l ∈ s.erase i, V l)) l = (t.1, t.2 - b) := by
  rw [sum_update_of_mem hi, sdiff_singleton_eq_erase]
  generalize ∑ l ∈ s.erase i, V l = r
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> abel
/-- The sum of the free parts is uniform. -/
theorem mean_free {ι X Y : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y] {star : ι}
    {s : Finset ι} (hs : star ∈ s) (known : X × Y) (φ : X → ℝ≥0∞) :
    mean (unif (ι → X × Y)) (fun sh => φ (known + ∑ i ∈ s, sh i).1) = mean (unif X) φ := by
  rw [mean_star star _ fun V => triangle (fun _ => 0) known (∑ i ∈ s.erase star, V i)]
  simp only [sum_star hs, mean_const, mean_unif_prod]
theorem mean_in_set {A : Type} [Fintype A] [Nonempty A] (s : Set A) :
    mean (unif A) (fun a => ind (a ∈ s)) ≤ s.encard * (Fintype.card A : ℝ≥0∞)⁻¹ := by
  have f : s.Finite := Set.toFinite s
  rw [f.encard_eq_coe_toFinset_card]
  exact (mean_unif_set s _ f.encard_eq_coe_toFinset_card.le).trans_eq (by simp [div_eq_mul_inv])
/-- A part of `y` may be set from a part of `x` that nothing else reads. -/
theorem mean_swap {X Y B : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype B] [AddCommGroup B]
    (get : X → B) (put : X → B → X) (back : ∀ h b, put (put h b) (get h) = h) (got : ∀ h b, get (put h b) = b)
    (get' : Y → B) (put' : Y → B → Y) (back' : ∀ h b, put' (put' h b) (get' h) = h) (got' : ∀ h b, get' (put' h b) = b)
    (Ψ : X → Y → ℝ≥0∞) (hΨ : ∀ x b, Ψ (put x b) = Ψ x) (d e : X → B) (hd : ∀ x b, d (put x b) = b + e x) :
    (mean (unif X) fun x => mean (unif Y) fun y => Ψ x y) = mean (unif X) fun x => mean (unif Y) fun y => Ψ x (put' y (d x)) := by
  rw [mean_redraw get put back got fun x => mean (unif Y) fun y => Ψ x (put' y (d x)), mean_comm (unif B)]
  refine congrArg _ (funext fun x => ?_)
  simp only [hΨ, hd]
  rw [mean_redraw get' put' back' got']
  exact (mean_unif_equiv (Equiv.addRight (e x)) fun b => mean (unif Y) fun y => Ψ x (put' y b)).symm
/-- A message that is one to one in a hidden part, which the next state does not read. -/
theorem mean_sent {X B : Type} [Fintype X] [Nonempty X] [Fintype B] [AddCommGroup B]
    (get : X → B) (put : X → B → X) (back : ∀ h b, put (put h b) (get h) = h) (got : ∀ h b, get (put h b) = b)
    (Ψ : B → X → ℝ≥0∞) (hΨ : ∀ m x b, Ψ m (put x b) = Ψ m x) (d e : X → B) (hd : ∀ x b, d (put x b) = b + e x) :
    (mean (unif X) fun x => Ψ (d x) x) = mean (unif B) fun m => mean (unif X) fun x => Ψ m x := by
  rw [mean_redraw get put back got, mean_comm, mean_comm (unif B)]
  refine congrArg _ (funext fun x => ?_)
  simp only [hΨ, hd]
  exact mean_unif_equiv (Equiv.addRight (e x)) fun m => Ψ m x

/-! ## The two hosts -/
variable {S : Setting} {g : Ctx S} {N k : ℕ} {j : Ideal S} {x : Call S}
theorem mean_realHost (u : Real S) (F) : mean (realHost g x u) F =
    mean (lawWith tab (answer g.H g.a₀ g.s g.points x u.1) u.2) fun r => F (r.1.1, r.1.2, r.2) := mean_map ..
theorem mean_idealHost (F) : mean (idealHost g x j) F =
    mean (lawWith (low g x.slot) (simulate g.H g.a₀ g.t g.points x j.1) j.2) fun r => F (r.1.1, r.1.2, r.2) := mean_map ..
/-- A call that both sides answer alike, with no change of state. -/
theorem both_idle {c : ℕ} {F : x.Reply × Real S → ℝ≥0∞} {F' : x.Reply × Ideal S → ℝ≥0∞} (i : Inv g N (k + c) j)
    (H : ∀ r j', Inv g N k j' → mean (j'.reals g) (fun s => F (r, s)) ≤ F' (r, j') + Ψ j') (r : x.Reply)
    (e : ∀ h, answer g.H g.a₀ g.s g.points x (j.real g h).1 = pure (r, (j.real g h).1))
    (e' : (simulate g.H g.a₀ g.t g.points x j.1 : Code Empty (fun _ => Unit) _) = pure (r, j.1)) :
    mean (j.reals g) (fun s => mean (realHost g x s) F) ≤ mean (idealHost g x j) F' + Ψ j + c * δ S N := by
  have := idle i H r
  rw [mean_reals] at this
  simpa only [mean_reals, mean_realHost, mean_idealHost, e, e', lawWith_pure, mean_pure] using this
theorem sets_real (h) (n) : (j.real g h).1.sets n = (j.1.sets n).map fun G => Ring.real g ⟨G, j.1.log.vector n, h.1 n⟩ := by
  simp only [Ideal.real, Ideal.ring, Option.map_map]; rfl
theorem real_log (h) : (j.real g h).1.log = j.1.log := rfl

/-- The value that a read gives. -/
def readLaw (z : Oracle S) (T : Table S) : PMF z.Answer := (tab z T).map Prod.fst
theorem tab_eq {z : Oracle S} {T U : Table S} (e : U z = T z) : tab z U = (readLaw z T).map fun v => (v, update U z (some v)) := by
  rcases h : T z with _ | v
  · rw [readLaw, tab_none h, tab_none (e.trans h), PMF.map_comp, PMF.map_comp]; rfl
  · rw [readLaw, tab_some h, tab_some (e.trans h), PMF.pure_map, PMF.pure_map, ← e.trans h, update_eq_self]

/-! ## The facts on an attempt read few parts of the state -/
/-- The points at which the facts on an attempt need the very entry of the table. -/
def Oracle.Exact : Oracle S → Prop | .padW .. | .padV .. | .dig .. | .stream .. => True | _ => False
theorem TryInv.carry {j' : Ideal S} {a G G' x} (t : TryInv g j a G x) (hT : ∀ z : Oracle S, z.Exact → j'.1.table z = j.1.table z)
    (hV : j'.1.table (.digV a x.ctV) = some x.dgV) (hr : j'.1.log.records = j.1.log.records) (h2 : j'.2 = j.2)
    (hm : G'.members = G.members) (hs : G'.star = G.star) (hv : G'.vector = G.vector) (ho : G'.outside = G.outside) :
    TryInv g j' a G' x := by
  have all (m p) : j'.1.log.All m a p ↔ j.1.log.All m a p := by simp only [Log.All, hr]
  have e1 (k) := hT (.padW a k) trivial
  have e2 (k) := hT (.padV a k) trivial
  have e3 (k c d) := hT (.dig a k c d) trivial
  have e4 (κ) := hT (.stream a κ) trivial
  refine ⟨hV, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm]; simpa only [all, e3] using t.shut
  · rw [hm, h2]; simpa only [all, e1, e2, e3] using t.opened
  · rw [hr, hs, h2]; exact t.waiting
  · rw [hr, hs, hm, h2]; simpa only [all] using t.signed
  · rw [hr, hs, hm, h2]; simpa only [all] using t.spoiled
  · intro r rq c v mask d s
    rw [e4, hm, hv, ho]
    exact t.released r rq c v mask (by rw [Done, hm, hr] at d; exact d) s
theorem Inv.vector_none (i : Inv g N k j) {n} (new : j.1.sets n = none) : j.1.log.vector n = fun _ => none :=
  funext fun l => Option.eq_none_iff_forall_ne_some.2 fun D h => by
    obtain ⟨-, G, hG, -⟩ := i.vectors n l D h
    cases (show j.1.sets n = some G from hG).symm.trans new
theorem Inv.unrecorded (i : Inv g N k j) {a} (new : j.1.stores a = none) : j.1.log.records a = fun _ => none :=
  funext fun l => Option.eq_none_iff_forall_ne_some.2 fun y h => (i.records a l y h).1 new
theorem guess_ge : (2⁻¹ : ℝ≥0∞) ^ 256 ≤ guess S ∧ ((M : ℝ≥0∞) ^ 11)⁻¹ ≤ guess S := by
  refine ⟨le_self_add, le_trans ?_ le_add_self⟩
  split_ifs
  · refine ENNReal.inv_le_inv.2 ?_
    rw [← Nat.cast_pow, ← Nat.cast_pow]
    exact Nat.cast_le.2 (by norm_num [q])
  · rfl
end DealtWrap.Protocol
