import MoulinUnaided.Proof.Box.GadgetRows
import MoulinUnaided.Proof.Box.KeyingDeal
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {G : Setup} {ι α α' β δ : Type} {P : Finset (Party G)} {h : Party G}

theorem keying_law (hP : h ∈ P) {N : Named G} {c : Program (Sh G) α} {c' : Program Moulin.Fp α'} {c₀ : Program Unit β} {ψ : α → α'}
    {b : α → α} {R : α' → β → Prop} (hv : Program.Image (value P) ψ c c') (hb : Program.Image (blind h) b c c)
    (h0 : Program.Maps (fun _ => ()) R c' c₀) (ht : c'.Takes (2 ^ 24)) {o : α} (ho : N.x.out c = some o)
    (deal : α → Dealt G (Sh G)) (deal' : α' → Dealt G Moulin.Fp) (hd : ∀ a, deal' (ψ a) = (deal a).map (value P))
    (hd' : ∀ a, deal (b a) = (deal a).map (blind h)) (hf : N.Fits P c deal N.x) (E : α' → Prop)
    (hE : ∀ o', b o' = b o → E (ψ o')) (Ψ : α → δ) (out : α' → δ) (hΨ : ∀ o', b o' = b o → Ψ o' = out (ψ o'))
    {μ : PMF δ} {M : ℝ≥0∞} (hT : ∀ F, c'.total N.x.view 0 (fun a _ =>
      if N.Kept ((deal o).map (value P)) (deal' a) then if E a then F (out a) else 0 else 0) = M * avg μ F) :
    (N.again P h c deal o).map Ψ = μ := by
  refine redraw_law hP hv hb h0 ht ho ⟨hf, fun o' ho' _ _ _ => by rw [Option.some.inj (ho.symm.trans ho')]⟩
    (fun a => N.Kept ((deal o).map (value P)) (deal' a) ∧ E a) (fun x' o' ho' e => ?_) Ψ out (fun o' e _ => hΨ o' e)
    fun F => Eq.trans (congrArg _ (funext₂ fun a _ => ?_)) (hT F)
  · have e' (w p) : blind h ((deal o').point w p) = blind h ((deal o).point w p) :=
      congrArg (·.point w p) ((hd' o').symm.trans ((congrArg deal e).trans (hd' o)))
    simp only [Named.Fits, ho', Option.mem_def, Option.some.injEq, exists_eq_left', forall_eq', hd, hE o' e, and_true,
      and_assoc, share_self hP (e' _ _), share_eq P h ((deal o).point _ _), add_right_inj]
    exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun _ _ => funext_iff.symm
  · rw [← ite_and]
    exact ite_same Iff.rfl fun _ => rfl

def rowOver (r a : Row ι Moulin.Fp) : Row ι Moulin.Fp := ⟨r.tie, r.mask + a.mask, r.key + a.key, fun l k => r.prod l k + a.prod l k⟩
def moveOver (x a : Conversion Moulin.Fp) : Conversion Moulin.Fp := ⟨fun i => rowOver (x.tie i) (a.tie i), fun i => rowOver (x.ω i) (a.ω i)⟩
def entryOver (x a : Loading Moulin.Fp) : Loading Moulin.Fp := ⟨x.k + a.k, fun b => rowOver (x.key b) (a.key b)⟩
theorem rowOver_share (hP : h ∈ P) {r r' : Row ι (Sh G)} (e : r'.map (blind h) = r.map (blind h)) :
    r'.map (share P h) = rowOver (r.map (stand P h)) (r'.map (value P)) := by
  have e1 : r'.tie = r.tie := (congrArg Row.tie e :)
  have e2 : share P h ∘ r'.mask = stand P h ∘ r.mask + value P ∘ r'.mask :=
    funext fun i => share_self hP (congrArg (·.mask i) e)
  have e3 : share P h ∘ r'.key = stand P h ∘ r.key + value P ∘ r'.key :=
    funext fun i => share_self hP (congrArg (·.key i) e)
  have e4 (l k) : share P h (r'.prod l k) = stand P h (r.prod l k) + value P (r'.prod l k) :=
    share_self hP (congrArg (·.prod l k) e)
  simp only [Row.map, rowOver, e1, e2, e3, e4]
theorem moveOver_share (hP : h ∈ P) {x x' : Conversion (Sh G)} (e : x'.map (blind h) = x.map (blind h)) :
    x'.map (share P h) = moveOver (x.map (stand P h)) (x'.map (value P)) :=
  congrArg₂ Conversion.mk (funext fun i => rowOver_share hP (congrArg (·.tie i) e))
    (funext fun i => rowOver_share hP (congrArg (·.ω i) e))
theorem entryOver_share (hP : h ∈ P) {x x' : Loading (Sh G)} (e : x'.map (blind h) = x.map (blind h)) :
    x'.map (share P h) = entryOver (x.map (stand P h)) (x'.map (value P)) :=
  congrArg₂ Loading.mk (funext fun p => share_self hP (congrArg (·.k p) e))
    (funext fun b => rowOver_share hP (congrArg (·.key b) e))
theorem share_comp_blind {j : Party G} (hj : j ≠ h) : share P j ∘ blind h = share P j := funext (share_blind P hj)
theorem rowOver_plus {S : Type} {t : ι → Moulin.Fp} {r : Row ι S} (e : Row.blank t = r.map fun _ => 0) (φ : S → Moulin.Fp) (v : ι → Moulin.Fp)
    (α : Moulin.F) : rowOver (r.map φ) ((Row.blank t).plus v α) = (r.map φ).plus v α := by
  rw [show t = r.tie from congrArg Row.tie e, Row.blank_plus]
  rfl
theorem moveOver_plus {S : Type} {t} {x : Conversion S} (e : Conversion.blank t = x.map fun _ => 0) (φ : S → Moulin.Fp) (base mb ω α α') :
    moveOver (x.map φ) ((Conversion.blank t).plus base mb ω α α') = (x.map φ).plus base mb ω α α' :=
  congrArg₂ Conversion.mk (funext fun i => rowOver_plus (congrArg (·.tie i) e) φ _ _)
    (funext fun i => rowOver_plus (congrArg (·.ω i) e) φ _ _)
theorem entryOver_plus {S : Type} {t} {x : Loading S} (e : Loading.blank t = x.map fun _ => 0) (φ : S → Moulin.Fp) (k α) :
    entryOver (x.map φ) ((Loading.blank t).plus k α) = (x.map φ).plus k α :=
  congrArg₂ Loading.mk (congrArg _ (zero_add k)) (funext fun b => rowOver_plus (congrArg (·.key b) e) φ _ _)
theorem holds_curve (d : Dealt G (Sh G)) (off : Party G → Place → Moulin.Fp) (y : Party G → Auth Moulin.Fp) :
    (fun j p => ((fun p => (d.map (value P)).point (some j) (.inl p)) + y j) p + off j (.inl p)) =
      fun j => (fun p => d.holds P off (some j) (.inl p)) + y j :=
  funext₂ fun _ _ => add_right_comm _ _ _
theorem holds_none (d : Dealt G (Sh G)) (off : Party G → Place → Moulin.Fp) :
    (fun p => d.holds P off none (.inl p)) = fun p => (d.map (value P)).point none (.inl p) := funext fun _ => add_zero _

theorem reshareGives : ReshareGives := by
  intro G N P h o hG hP c ho hf
  have hv := image_handing (G := G) (value P) N.ρ N.g
  obtain ⟨t, w1, h1⟩ := total_entering N.x.view 0
  obtain ⟨M, w2, h2⟩ := total_dealing hG N (d₀ := o.deal.map (value P)) ((sure_handing N.ρ N.g).values hv ho hf.1) N.x.view w1
  obtain ⟨t', w3, h3⟩ := total_moving N.x.view w2
  let out (y : Party G → Auth Moulin.Fp) (e : Loading Moulin.Fp) (m : Conversion Moulin.Fp) : (Party G → Auth Moulin.Fp) × (Party G → Loading Moulin.Fp × Conversion Moulin.Fp) :=
    (fun j p => y j p + N.off j (.inl p), fun j => if j = h then
      (entryOver (o.entry.map (stand P h)) e, moveOver (o.move.map (stand P h)) m)
      else (o.entry.map (share P j), o.move.map (share P j)))
  let E (e : Loading Moulin.Fp) (m : Conversion Moulin.Fp) : Prop :=
    e.map (fun _ => (0 : Moulin.Fp)) = o.entry.map (fun _ => 0) ∧ m.map (fun _ => (0 : Moulin.Fp)) = o.move.map fun _ => 0
  refine keying_law hP hv (image_handing (blind h) _ _) (image_handing (0 : Moulin.Fp →ₗ[Moulin.Fp] Unit) _ _) (takes_handing hG _ _) ho
    (·.deal) (·.deal) (fun _ => rfl) (fun _ => rfl) hf (fun a => E a.entry a.move)
    (fun o' e => ⟨(congrArg (·.entry.map fun _ => (0 : Moulin.Fp)) e :), (congrArg (·.move.map fun _ => (0 : Moulin.Fp)) e :)⟩) _
    (fun a => out (fun j p => a.deal.point (some j) (.inl p)) a.entry a.move) (fun o' e => ?_)
    (M := (if E (.blank t) (.blank t') then M else 0) *
      Fintype.card (Auth Moulin.Fp × (Fin 982 → Moulin.F) × (Fin 127 → Auth Moulin.Fp) × Moving)) fun F => ?_
  · have e1 : o'.entry.map (blind h) = o.entry.map (blind h) := congrArg ReshareOut.entry e
    have e2 : o'.move.map (blind h) = o.move.map (blind h) := congrArg ReshareOut.move e
    refine Prod.ext rfl (funext fun j => ?_)
    show (_, _) = ite _ _ _
    split_ifs with hj
    · rw [hj, entryOver_share hP e1, moveOver_share hP e2]
      rfl
    · rw [← share_comp_blind (P := P) hj]
      exact Prod.ext (congrArg (Loading.map (share P j)) e1) (congrArg (Conversion.map (share P j)) e2)
  have step (k : Auth Moulin.Fp) (e : Loading Moulin.Fp) := h2 k fun y w => (conversion k.v.s.1).total N.x.view w fun m _ =>
    if E e m then F (out y e m) else 0
  have ek (k α) : ((Loading.blank t).plus k α).k = k := zero_add k
  simp only [reshare, total_bind, h1, total_pure, total_test, ek]
  simp only [h3] at step
  refine (tsum_congr fun k => tsum_congr fun α => step k _).trans ?_
  rw [mean_map, mul_assoc, ← tsum_eq_avg]
  simp only [ENNReal.tsum_mul_left, tsum_pair (X := Auth Moulin.Fp), tsum_pair (X := Fin 982 → Moulin.F), tsum_pair (X := Fin 127 → Auth Moulin.Fp)]
  by_cases hE : E (.blank t) (.blank t')
  · rw [if_pos hE]
    refine congrArg _ (tsum_congr fun k => tsum_congr fun α => tsum_congr fun ψ => tsum_congr fun ⟨mb, ω, a, a'⟩ => ?_)
    refine (if_pos hE).trans (congrArg F (Prod.ext ?_ (funext fun j => ?_)))
    · exact (holds_curve _ _ _).trans (by rw [← holds_none])
    · simp only [out, entryOver_plus hE.1, moveOver_plus hE.2]
  · rw [if_neg hE, zero_mul]
    refine mul_eq_zero_of_right _ ?_
    simp only [ENNReal.tsum_eq_zero]
    exact fun _ _ _ _ => if_neg hE
end MoulinUnaided.Box
