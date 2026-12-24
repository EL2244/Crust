import Signer.MasksB
/-! Runs on the lazily drawn oracle: what a run adds to the table, and the law of hashes on fresh inputs. -/
namespace MlDsa.Complete.Fr
open Skel Skel.Prog Skel.Dist MlDsa.Orc
open Problems (Y unifNat)
open Problems (askAll)

section general
variable {X A α β ι : Type}
/-- All queries meet P. -/
def Asks (P : X → Prop) : Prog X A α → Prop
  | .ret _ => True
  | .ask x k => P x ∧ ∀ y, Asks P (k y)
  | .coin _ k => ∀ b, Asks P (k b)
theorem Asks.mono {P P' : X → Prop} (hp : ∀ x, P x → P' x) {T : Prog X A α} (h : Asks P T) : Asks P' T := by
  induction T with
  | ret a => trivial
  | ask x k ih => exact ⟨hp x h.1, fun y => ih y (h.2 y)⟩
  | coin d k ih => exact fun b => ih b (h b)
theorem Asks.bind {P : X → Prop} {T : Prog X A α} {f : α → Prog X A β} (h : Asks P T) (hf : ∀ a, Asks P (f a)) : Asks P (T.bind f) := by
  induction T with
  | ret a => exact hf a
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
  | coin d k ih => exact fun b => ih b (h b)
theorem asks_askAll (l : List X) : Asks (· ∈ l) (askAll l : Prog X A _) := by
  induction l with
  | nil => trivial
  | cons x l ih => exact ⟨List.mem_cons_self, fun _ => (ih.mono fun _ => List.mem_cons_of_mem _).bind fun _ => trivial⟩
theorem asks_mapM {P : X → Prop} {f : ι → Prog X A β} (l : List ι) (h : ∀ a ∈ l, Asks P (f a)) : Asks P (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [mapM_cons']
    exact (h a List.mem_cons_self).bind fun _ => (ih fun b hb => h b (List.mem_cons_of_mem _ hb)).bind fun _ => trivial

variable [DecidableEq X] {uY : List A}
theorem lazy_supp {τ : Table X A} {x : X} {r : A × Table X A} (h : (lazy uY τ x).Supp r) :
    look r.2 x = some r.1 ∧ (∀ e ∈ r.2, e ∈ τ ∨ e.1 = x) ∧ ∀ z y, look τ z = some y → look r.2 z = some y := by
  unfold lazy at h
  split at h
  · next y e => rw [supp_pure h]; exact ⟨e, fun _ m => .inl m, fun _ _ m => m⟩
  · next hn =>
    obtain ⟨y, -, rfl⟩ := supp_map h
    refine ⟨by simp [look], fun e m => (List.mem_cons.1 m).elim (fun z => .inr (by rw [z])) .inl, fun z w hz => ?_⟩
    simp only [look]; split
    · next e => rw [← e, hn] at hz; cases hz
    · exact hz
theorem run_keeps {T : Prog X A α} {τ : Table X A} {r} (h : (T.run (lazy uY) τ).Supp r) (z y) (e : look τ z = some y) :
    look r.2 z = some y := by
  induction T generalizing τ with
  | ret a => rw [supp_pure h]; exact e
  | ask x k ih => obtain ⟨s, a, b⟩ := supp_bind h; exact ih _ b ((lazy_supp a).2.2 z y e)
  | coin d k ih => obtain ⟨s, -, b⟩ := supp_bind h; exact ih _ b e
theorem run_adds {P : X → Prop} {T : Prog X A α} (hT : Asks P T) {τ : Table X A} {r} (h : (T.run (lazy uY) τ).Supp r) :
    ∀ e ∈ r.2, e ∈ τ ∨ P e.1 := by
  induction T generalizing τ with
  | ret a => rw [supp_pure h]; exact fun _ m => .inl m
  | ask x k ih =>
    obtain ⟨s, a, b⟩ := supp_bind h
    exact fun e m => (ih _ (hT.2 _) b e m).elim (fun m => ((lazy_supp a).2.1 e m).imp id fun (z : e.1 = x) => z ▸ hT.1) .inr
  | coin d k ih => obtain ⟨s, -, b⟩ := supp_bind h; exact ih _ (hT _) b
theorem run_gives {T : Prog X A α} (hT : NoCoin T) {τ : Table X A} {r} (h : (T.run (lazy uY) τ).Supp r) {O : X → A}
    (hO : ∀ p y, look r.2 p = some y → O p = y) : Gives O T r.1 := by
  induction T generalizing τ with
  | ret a => rw [supp_pure h]; rfl
  | ask x k ih =>
    obtain ⟨s, a, b⟩ := supp_bind h
    have e := hO _ _ (run_keeps b _ _ (lazy_supp a).1)
    show Gives O (k (O x)) _
    rw [e]; exact ih _ (hT _) b
  | coin d k ih => cases hT
theorem run_rets {p : α → Prop} {T : Prog X A α} (hT : Cover.Rets p T) {τ : Table X A} {r} (h : (T.run (lazy uY) τ).Supp r) : p r.1 := by
  induction T generalizing τ with
  | ret a => rw [supp_pure h]; exact hT
  | ask x k ih => obtain ⟨s, -, b⟩ := supp_bind h; exact ih _ (hT _) b
  | coin d k ih => obtain ⟨s, a, b⟩ := supp_bind h; exact ih _ (hT _ a) b
theorem look_none {τ : Table X A} {x : X} (h : ∀ e ∈ τ, e.1 ≠ x) : look τ x = none :=
  Classical.byContradiction fun c => have ⟨e, m, z⟩ := look_ne_none c; h e m z
theorem law_askAll (l : List X) (hn : l.Nodup) (τ : Table X A) (h : ∀ e ∈ τ, e.1 ∉ l) (G : List A → Rat) :
    ((askAll l).run (lazy uY) τ).E (fun r => G r.1) = (iid (unif uY) l.length).E G := by
  induction l generalizing τ G with
  | nil => simp [askAll, run, iid]
  | cons x l ih =>
    obtain ⟨a, b⟩ := List.nodup_cons.1 hn
    simp only [askAll, run, E_bind, List.length_cons, iid, E_map]
    rw [E_lazy_none (look_none fun e m z => h e m (z ▸ List.mem_cons_self))]
    refine E_congr _ fun y => ?_
    rw [E_run_map]
    exact ih b _ (fun e m => (List.mem_cons.1 m).elim (fun z => z ▸ a) fun m c => h e m (List.mem_cons_of_mem _ c)) fun ys => G (y :: ys)
/-- Programs on disjoint sets of fresh points are independent. -/
theorem law_mapM {P : ι → X → Prop} {f : ι → Prog X A β} {D : Dist β} (hP : ∀ a, Asks (P a) (f a))
    (hD : ∀ a (τ : Table X A), (∀ e ∈ τ, ¬ P a e.1) → ∀ G, ((f a).run (lazy uY) τ).E (fun r => G r.1) = D.E G)
    (l : List ι) (hn : l.Pairwise fun a b => ∀ x, P a x → ¬ P b x) (τ : Table X A) (h : ∀ a ∈ l, ∀ e ∈ τ, ¬ P a e.1) (G : List β → Rat) :
    ((l.mapM f).run (lazy uY) τ).E (fun r => G r.1) = (iid D l.length).E G := by
  induction l generalizing τ G with
  | nil => simp [pure_eq, run, iid]
  | cons a l ih =>
    obtain ⟨p, q⟩ := List.pairwise_cons.1 hn
    rw [mapM_cons', E_run_bind, List.length_cons, iid, E_bind, ← hD a τ (h a List.mem_cons_self)]
    refine E_congr_supp fun r hr => ?_
    rw [E_run_map, E_map]
    exact ih q _ (fun b hb e m => (run_adds (hP a) hr e m).elim (h b (List.mem_cons_of_mem _ hb) e) (p b hb _)) fun ys => G (r.1 :: ys)
theorem run_le_one (T : Prog X A α) (τ : Table X A) {g : α × Table X A → Rat} (h : ∀ r, g r ≤ 1) : (T.run (lazy uY) τ).E g ≤ 1 :=
  E_le_const _ zero_le_one' fun r _ => h r

theorem close_iid {δ : Rat} (h0 : 0 ≤ δ) {d d' : Dist α} (h : Close δ d d') (n : Nat) : Close (n * δ) (iid d n) (iid d' n) := by
  induction n with
  | zero => intro g _; simp [iid]
  | succ n ih =>
    intro g hg
    simp only [iid, E_bind, E_map]
    have a := E_mono d fun x => ih (fun l => g (x :: l)) fun l => hg _
    have b := h (fun x => (iid d' n).E fun l => g (x :: l)) fun x => ⟨E_test_nonneg _ fun l => hg _, E_test_le_one _ fun l => hg _⟩
    have c := d.E_le_const (f := fun _ => (n : Rat) * δ) (Rat.mul_nonneg Rat.natCast_nonneg h0) fun _ _ => Rat.le_refl
    rw [E_add] at a
    rw [Rat.natCast_add]
    generalize d.E (fun _ => (n : Rat) * δ) = z at a c
    grind
theorem any_iid {d : Dist α} {p : α → Prop} [DecidablePred p] {δ : Rat} (h : d.Pr (fun a => decide (p a)) ≤ δ) (n : Nat) :
    (iid d n).E (fun l => if ∃ a ∈ l, p a then 1 else 0) ≤ n * δ := by
  have h0 : 0 ≤ δ := Rat.le_trans (E_nonneg _ fun _ => ind_nonneg _) h
  induction n with
  | zero => simp [iid]
  | succ n ih =>
    simp only [iid, E_bind, E_map]
    have a : ∀ x, (iid d n).E (fun l => if ∃ a ∈ x :: l, p a then 1 else 0) ≤ ind (decide (p x)) + n * δ := fun x => by
      by_cases c : p x
      · have := (iid d n).E_le_const (f := fun l => if ∃ a ∈ x :: l, p a then (1 : Rat) else 0) zero_le_one' fun _ _ => by
          split <;> simp
        have z := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) h0
        simp only [c, decide_true, ind_true]; grind
      · simp only [c, decide_false, ind_false, Rat.zero_add, List.mem_cons, exists_eq_or_imp, false_or]; exact ih
    have b := E_mono d a
    have c := d.E_le_const (f := fun _ => (n : Rat) * δ) (Rat.mul_nonneg Rat.natCast_nonneg h0) fun _ _ => Rat.le_refl
    rw [E_add] at b
    rw [Rat.natCast_add]
    unfold Pr at h
    generalize d.E (fun _ => (n : Rat) * δ) = z at b c
    grind
end general

/-- The points of the stream of d on x. -/
def At (d : Dom) (x : Bytes) (p : XQ) : Prop := p.1 = d ∧ p.2.1 = x
theorem asks_hash (d : Dom) (x : Bytes) (n : Nat) : Asks (At d x) (hash d x n) := by
  rw [hash_eq]
  exact ((asks_askAll _).mono fun p m => ⟨(mem_pts.1 m).1, (mem_pts.1 m).2.1⟩).bind fun _ => trivial
variable [DecidableEq XQ]
theorem law_hash (d : Dom) (x : Bytes) (n : Nat) (τ : Table XQ Y) (h : ∀ e ∈ τ, ¬ At d x e.1) (G : Bytes → Rat) :
    ((hash d x n).run (lazy (FinSum.univ Y)) τ).E (fun r => G r.1) = (octets n).E G := by
  rw [hash_eq, E_run_map, law_askAll _ (nodup_pts ..) τ (fun e m c => h e m ⟨(mem_pts.1 c).1, (mem_pts.1 c).2.1⟩)
    fun ys => G (join n ys), length_pts, iid_hash]

/-- A window of 32 uniform bytes takes a given value. -/
theorem window (a b : Nat) (w : Bytes) : (octets (a + (32 + b))).E (fun x => if w = (x.drop a).take 32 then 1 else 0) ≤ 1 / 2 ^ 256 := by
  rw [octets, iid_add]
  refine E_le_const _ (by decide +kernel) fun u hu => ?_
  rw [iid_add]
  refine Rat.le_trans (E_mono_supp (g := fun v => if w = v then 1 else 0) fun v hv => E_le_const _ (by split <;> simp) fun z _ => ?_)
    (Rat.le_trans (Signer.Sd.Mk.octets_point 32 w) (by decide +kernel))
  rw [List.drop_left' (iid_length _ _ hu), List.take_left' (iid_length _ _ hv)]
/-- Some input in the table begins with f a. -/
theorem hit {α : Type} (D : Dist α) (f : α → Bytes) {p : Rat} (h : ∀ w, D.E (fun a => if w = f a then 1 else 0) ≤ p) (τ : Table XQ Y) :
    D.E (fun a => if ∃ e ∈ τ, e.1.2.1.take 32 = f a then 1 else 0) ≤ τ.length * p := by
  refine Rat.le_trans (E_le_lsum_of_cover D τ (h := fun e a => if e.1.2.1.take 32 = f a then 1 else 0) fun a _ => ?_) ?_
  · have n : ∀ e ∈ τ, (0 : Rat) ≤ if e.1.2.1.take 32 = f a then 1 else 0 := fun e _ => by split <;> simp
    split
    · next c => obtain ⟨e, m, z⟩ := c; have := le_lsum_of_mem n m; rwa [if_pos z] at this
    · exact lsum_nonneg n
  · rw [← lsum_const]
    exact lsum_le fun e _ => h _

/-- RejNTTPoly on a uniform stream is uniform, unless the stream runs out. -/
theorem close_row : Close (1 / 2 ^ 540) ((octets 1008).map fun s => (Fips.coeffs s).take 256) (iid (unifNat 8380417) 256) := fun g hg => by
  rw [E_map, plant_law 1008 256]
  have m : (iid (unifNat 8380417) 256).mass = 1 := iid_mass (Problems.PF.unifNat_mass (by decide)) _
  rw [← Problems.PF.E_one m (1 / 2 ^ 540), ← E_add]
  refine E_mono_supp fun vs hv => ?_
  have l := iid_supp hv
  refine Rat.le_trans (E_mono_supp (g := fun s => g vs + ind (decide ((Fips.coeffs s).length < 256))) fun s hs => ?_) ?_
  · by_cases c : (Fips.coeffs s).length < 256
    · have := hg vs; have := hg ((Fips.coeffs (plant s vs)).take 256)
      simp only [c, decide_true, ind_true]; grind
    · have := coeffs_plant (s := s) (octets_supp hs).2 (fun v m => Problems.PF.unifNat_supp (l.2 v m)) (by omega)
      rw [l.1] at this
      simp only [c, decide_false, ind_false, this, Rat.add_zero]; exact Rat.le_refl
  · rw [E_add, Problems.PF.E_one (octets_mass _)]
    exact Rat.add_le_add_left.2 (Rat.le_trans short_le (by decide +kernel))
end MlDsa.Complete.Fr
