import Target.Terms
/-! Programs on lazily drawn tables and on whole tables. -/
namespace MlDsa.Target
open Skel Skel.Q Skel.Dist Skel.Prog Classical Quant
variable {X K Y α β ι : Type}

theorem Large.and {p q : List K → Prop} (h : Large p) (h' : Large q) : Large fun z => p z ∧ q z :=
  have ⟨a, ha⟩ := h
  have ⟨b, hb⟩ := h'
  ⟨a ++ b, fun z n m => ⟨ha z n fun x hx => m x (List.mem_append_left _ hx), hb z n fun x hx => m x (List.mem_append_right _ hx)⟩⟩
theorem Large.imp {p q : List K → Prop} (h : Large p) (f : ∀ z, z.Nodup → p z → q z) : Large q :=
  have ⟨a, ha⟩ := h
  ⟨a, fun z n m => f z n (ha z n m)⟩
theorem Large.holds (l : List K) : Large fun z => ∀ x ∈ l, x ∈ z := ⟨l, fun _ _ m => m⟩
theorem Large.all (l : List ι) {p : ι → List K → Prop} (h : ∀ i, Large (p i)) : Large fun z => ∀ i ∈ l, p i z := by
  induction l with
  | nil => exact ⟨[], fun _ _ _ _ m => nomatch m⟩
  | cons i l ih => exact ((h i).and ih).imp fun z _ a j hj => (List.mem_cons.1 hj).elim (· ▸ a.1) (a.2 j)
theorem Large.some {p : List K → Prop} (h : Large p) : ∃ z, z.Nodup ∧ p z :=
  have ⟨a, ha⟩ := h
  have ⟨u, n, m⟩ := exists_cover a
  ⟨u, n, ha u n m⟩

section
variable [DecidableEq K] {uY : List Y}
theorem pcov_large (hY : Full uY) (P : Prog K Y α) : Large fun zs => Br.PCov zs P := by
  induction P with
  | ret x => exact ⟨[], fun _ _ _ => trivial⟩
  | ask x k ih => exact ((Large.holds [x]).and (Large.all uY ih)).imp fun z _ a => ⟨a.1 x List.mem_cons_self, fun y => a.2 y (hY.all y)⟩
  | coin d k ih =>
    exact (Large.all (d.atoms.map (·.1)) ih).imp fun z _ a b ⟨w, hw, _⟩ => a b (List.mem_map.2 ⟨(b, w), hw, rfl⟩)
theorem run_large (hY : Full uY) (y0 : Y) (P : Prog K Y α) : Large fun zs => ∀ g : α → Rat,
    (P.run (lazy uY) []).E (fun r => g r.1) = (tabs uY y0 zs).E fun h => pv h g P :=
  (pcov_large hY P).imp fun _ n c g => Br.run_pv hY y0 n g P c []
/-- The value reads the table at zs alone, and the payoff at results whose point lies in zs. -/
theorem pv_loc {zs : List K} (sel : α → K) {P : Prog K Y α} (c : Br.PCov zs (P.bind fun x => .ask (sel x) fun _ => .ret ()))
    {h h' : K → Y} (e : ∀ κ ∈ zs, h κ = h' κ) {g g' : α → Rat} (eg : ∀ x, sel x ∈ zs → g x = g' x) : pv h g P = pv h' g' P := by
  induction P with
  | ret x => exact eg x c.1
  | ask x k ih =>
    show pv h g (k (h x)) = pv h' g' (k (h' x))
    rw [← e x c.1]; exact ih _ (c.2 _)
  | coin d k ih => exact E_congr_supp fun b hb => ih b (c b hb)
theorem pv_E (h : K → Y) (d : Dist ι) (g : ι → α → Rat) (P : Prog K Y α) :
    (d.E fun b => pv h (g b) P) = pv h (fun x => d.E (g · x)) P := by
  induction P with
  | ret x => rfl
  | ask x k ih => exact ih _
  | coin d' k ih => exact (E_comm d d' _).trans (E_congr _ ih)
theorem pv_mapQ [DecidableEq X] (key : X → K) (h : K → Y) (g : α → Rat) (P : Prog X Y α) :
    pv h g (P.mapQ key) = pv (fun p => h (key p)) g P := by
  induction P with
  | ret x => rfl
  | ask x k ih => exact ih _
  | coin d k ih => exact E_congr _ ih
theorem pv_den {R : Reg K Y} (h : K → Y) (g : α → Rat) (T : QP R K Y α) : pv h g (T.den id) = ev h g T R.v0 := by
  show pv _ g ((readAll R.y0 R.pts).bind _) = _
  rw [Br.pv_bind', Br.pv_read, Br.born_congr (fun x hx => Br.rd_mem R.y0 h hx), ev_born, Reg.nrm_v0, Rat.one_mul]
theorem marginal {d : Dist β} (hd : d.mass = 1) (b : β) {zs : List K} (n : zs.Nodup) {κ : K} (m : κ ∈ zs) (g : β → Rat) :
    ((prodF (fun _ => d) (fun _ => b) zs).E fun f => g (f κ)) = d.E g := by
  rw [prodF_extract _ _ n m b]
  refine E_congr _ fun x => ?_
  simp only [setAt_self]
  rw [E_const, prodF_mass, Rat.one_mul]
  intro j
  unfold setAt
  split
  · exact E_pure ..
  · exact hd
end

/-- H and the spare oracle are one oracle on the sum of their points. -/
theorem spare_run [i : DecidableEq (Bytes ⊕ X)] [j : DecidableEq Bytes] (inH : X → Option Bytes) (U : Prog X Problems.Y α) {f : α × Table Bytes Problems.Y → Rat}
    {f' : α × Table (Bytes ⊕ X) Problems.Y → Rat} (hf : ∀ a σ ρ, (∀ x, look ρ (.inl x) = look σ x) → f (a, σ) = f' (a, ρ))
    (τ : Table X Problems.Y) (σ ρ) (h1 : ∀ x, look ρ (.inl x) = look σ x) (h2 : ∀ p, look ρ (.inr p) = look τ p) :
    ((U.via (spare inH) τ).run (lazy (FinSum.univ Problems.Y)) σ).E (fun r => f (r.1.1, r.2)) =
      ((U.mapQ (keyOf inH)).run (lazy (FinSum.univ Problems.Y)) ρ).E f' := by
  induction U generalizing τ σ ρ with
  | ret x => simp only [via, mapQ, run, E_pure]; exact hf x σ ρ h1
  | coin d k ih => simp only [via, mapQ, run, E_bind]; exact E_congr _ fun b => ih b τ σ ρ h1 h2
  | ask p k ih =>
    simp only [via, mapQ, run, E_bind, E_run_bind]
    cases hp : inH p with
    | some x =>
      rw [show spare inH τ p = .ask x fun y => .ret (y, τ) by unfold spare; rw [hp], show keyOf inH p = .inl x by unfold keyOf; rw [hp]; rfl]
      simp only [run, E_bind, E_pure]
      cases e : look σ x with
      | some y => rw [E_lazy_some e, E_lazy_some ((h1 x).trans e)]; exact ih y τ σ ρ h1 h2
      | none =>
        rw [E_lazy_none e, E_lazy_none ((h1 x).trans e)]
        exact E_congr _ fun y => ih y τ _ _ (fun z => by simp only [look, h1, Sum.inl.injEq]) fun z => by
          simp only [look, h2, reduceCtorEq, if_false]
    | none =>
      rw [show spare inH τ p = .coin (lazy (FinSum.univ Problems.Y) τ p) .ret by unfold spare; rw [hp],
        show keyOf inH p = .inr p by unfold keyOf; rw [hp]; rfl]
      simp only [run, E_bind, E_pure]
      cases e : look τ p with
      | some y => rw [E_lazy_some e, E_lazy_some ((h2 p).trans e)]; exact ih y τ σ ρ h1 h2
      | none =>
        rw [E_lazy_none e, E_lazy_none ((h2 p).trans e)]
        exact E_congr _ fun y => ih y _ σ _ (fun z => by simp only [look, h1, reduceCtorEq, if_false]) fun z => by
          simp only [look, h2, Sum.inr.injEq]
end MlDsa.Target
