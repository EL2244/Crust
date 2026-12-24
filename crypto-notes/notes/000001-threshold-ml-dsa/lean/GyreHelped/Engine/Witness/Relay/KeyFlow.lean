import GyreHelped.Engine.Witness.Relay.Flow
import GyreHelped.Engine.Proof.Key.Products
/-! # Key generation passes on true inputs

On well-formed dealings of any keys `Kᵢ` and blinds, and on tapes of polynomials of degree at most `h` on which batch 1 is not void, key
generation passes the test of form, opens `ρ` and `t`, and keeps sharings of `s₁` and of each `σᵢ` (`flow_key`). -/
set_option maxRecDepth 8000
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common Polynomial
open Gyre.Circuit (KeyDraw)

variable {p : Setup} {L : Layer.LockField} {sl : Key.Slots L} {E : Rho → Mat}

theorem combine_deg {D n : ℕ} {mask : Ext Fq[X]} {R : ℕ → Fq[X]} (hm : ∀ e, (mask e).natDegree ≤ D) (hR : ∀ u, (R u).natDegree ≤ D)
    (δ : Ext Fq) (e : Fin 16) : (combine mask R n δ e).natDegree ≤ D := by
  refine mem_Lo.1 ?_
  simp only [combine, Pi.add_apply, Finset.sum_apply, Ext.scale]
  exact add_mem (mem_Lo.2 (hm e)) (Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (mem_Lo.2 (hR u)))
theorem flat_deg {D N ℓ d : ℕ} {x : Fin N → Fin ℓ → Fin d → Fq[X]} (h : ∀ i e c, (x i e c).natDegree ≤ D) (u : ℕ) :
    (Key.flat x u).natDegree ≤ D := by
  unfold Key.flat
  split_ifs
  · exact h _ _ _
  · simp
theorem sum_deg {D M : ℕ} {x : Fin M → Ext Fq[X]} (h : ∀ a e, (x a e).natDegree ≤ D) (e : Fin 16) : ((∑ a, x a) e).natDegree ≤ D := by
  rw [Finset.sum_apply]
  exact mem_Lo.1 (Submodule.sum_mem _ fun a _ => mem_Lo.2 (h a e))

section Form
variable {N M h : ℕ} {levels : List ℕ} {K : Fin N → Fin L.ℓ → L.F} {F : Key.Forms Fq[X] N M L.ℓ sl.d} (hF : FormsFor sl h levels K F)
include hF
theorem FormsFor.share_deg (δ : Ext Fq) (e : Fin 16) : (F.shareComb δ e).natDegree ≤ h :=
  combine_deg (sum_deg hF.blind) (flat_deg fun i e c => (hF.key i e c).1) δ e
theorem FormsFor.level_deg {l : ℕ} (hl : l ∈ levels) (δ : Ext Fq) (e : Fin 16) : (F.levelComb l δ e).natDegree ≤ l + h - 1 :=
  combine_deg (sum_deg fun a e => (hF.blindAt l hl a e).1) (flat_deg fun i e c => (hF.keyAt l hl i e c).1) δ e
theorem FormsFor.level_eval {l : ℕ} (hl : l ∈ levels) {s : ℕ} (hs : s < l) (δ : Ext Fq) (e : Fin 16) :
    (F.levelComb l δ e).eval (-((s : ℕ) : Fq)) = (F.shareComb δ e).eval 0 := by
  have h1 := congrFun (Key.levelComb_map (evalAt (-((s : ℕ) : Fq))) F l δ) e
  have h2 := congrFun (Key.shareComb_map (evalAt 0) F δ) e
  refine h1.symm.trans (Eq.trans ?_ h2)
  have e1 : (F.map (evalAt (-((s : ℕ) : Fq)))).blindAt l = (F.map (evalAt 0)).blind :=
    funext fun a => funext fun e => (hF.blindAt l hl a e).2 s hs
  have e2 : (F.map (evalAt (-((s : ℕ) : Fq)))).keyAt l = (F.map (evalAt 0)).key :=
    funext fun i => funext fun e => funext fun c => ((hF.keyAt l hl i e c).2 s hs).trans (hF.key i e c).2.symm
  unfold Key.Forms.levelComb Key.Forms.shareComb
  rw [e1, e2]
theorem FormsFor.laneTest (δ : Ext Fq) : Key.LaneTest levels ((((List.ofFn (F.shareComb δ)).map (·, h)) ++
    levels.flatMap fun l => (List.ofFn (F.levelComb l δ)).map (·, l + h - 1)).map (·.1)) := by
  intro e he i hi s hs
  have hl : levels.getD i 0 = levels[i] := List.getD_eq_getElem _ _ hi
  rw [hl] at hs
  have e1 : ((((List.ofFn (F.shareComb δ)).map (·, h)) ++
      levels.flatMap fun l => (List.ofFn (F.levelComb l δ)).map (·, l + h - 1)).map (·.1)) =
      List.ofFn (F.shareComb δ) ++ levels.flatMap fun l => List.ofFn (F.levelComb l δ) := by
    simp only [List.map_append, List.map_map, List.map_flatMap, comp_def, List.map_id']
  rw [e1, List.getD_append_right _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simpa using he), List.length_ofFn,
    show 16 + 16 * i + e - 16 = 16 * i + (⟨e, he⟩ : Fin 16) by simp only; omega, getD_flatMap_ofFn _ _ _ _ _ hi,
    List.getD_eq_getElem _ _ (by simpa using he), List.getElem_ofFn]
  exact hF.level_eval (List.getElem_mem hi) hs δ _
end Form

theorem atZero_ofFn {n h : ℕ} (u : Fin n → Fq[X]) :
    Key.atZero n (((List.ofFn u).map (·, h)).map (·.1)) = fun i => (u i).eval 0 := by
  funext i
  simp [Key.atZero, List.getD_eq_getElem?_getD]
theorem loLanes_one {D : ℕ} (x : Lo D) : loLanes 1 D x 0 = ((Lo D).subtype x).eval 0 := by
  simp [toLanes_apply, lanePt]
theorem ofFn_low {n D M : ℕ} (hM : D < M) {u : Fin n → Fq[X]} (hu : ∀ i, (u i).natDegree ≤ D) :
    ∀ y ∈ (List.ofFn u).map (·, D), y.1.natDegree ≤ y.2 ∧ y.1.natDegree < M := by
  intro y hy
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz
  exact ⟨hu i, (hu i).trans_lt hM⟩

attribute [local irreducible] Key.circuit Key.products batch Gyre.Circuit.matAct in
theorem flow_rest (hp : p.Ok) (hd : sl.d ≤ 32) {K : Fin p.N → Fin L.ℓ → L.F} {F : Key.Forms Fq[X] p.N p.M L.ℓ sl.d}
    (hF : FormsFor sl p.h p.levels K F) {τ τ' : ℕ → Fq[X]} (hτ : ∀ x, (τ x).natDegree ≤ p.h) (hτ' : ∀ x, (τ' x).natDegree ≤ p.h)
    {k : KeyDraw} (o : Key.Out1 (Lo p.h)) {o' : Key.Out1 (Fin 1 → Fq)} (ho : o.map (loLanes 1 p.h) = o'.drawn k) :
    Flow p.M (KeptFor sl E p.h k K F)
      (Key.rest sl p.N p.M p.h p.levels E (lanePoly 1) F τ τ' (some (o.map (Lo p.h).subtype))) := by
  have hM := OneKey.h_lt_M hp
  have hM' : p.h < p.M := by omega
  have hs1 : ∀ i, loLanes 1 p.h (o.s1 i) = fun _ => modq k.key.1 i := fun i => congrFun (congrArg (·.s1) ho) i
  have hs2 : ∀ i, loLanes 1 p.h (o.s2 i) = fun _ => modq k.key.2 i := fun i => congrFun (congrArg (·.s2) ho) i
  have hr : ∀ b, loLanes 1 p.h (o.rho b) = fun _ => ((k.2.2 b).val : Fq) := fun b => congrFun (congrArg (·.rho) ho) b
  have hρ : Key.atZero 32 (((List.ofFn (o.map (Lo p.h).subtype).rho).map (·, p.h)).map (·.1)) = fun b => ((k.2.2 b).val : Fq) := by
    rw [atZero_ofFn]; exact funext fun b => (loLanes_one _).symm.trans (congrFun (hr b) 0)
  have hρ' : Key.rhoOf (Key.atZero 32 (((List.ofFn (o.map (Lo p.h).subtype).rho).map (·, p.h)).map (·.1))) = k.2.2 := by
    rw [hρ]; exact Key.generates.2.1 k
  unfold Key.rest Key.formPlan
  refine ⟨ofFn_low hM' fun i => Lo.deg _, fun δ _ => ⟨fun y hy => ?_, ?_⟩⟩
  · rcases List.mem_append.1 hy with hy | hy
    · exact ofFn_low hM' (hF.share_deg δ) y hy
    · obtain ⟨l, hl, hy⟩ := List.mem_flatMap.1 hy
      have h1 := hp.2.2.2.2.2.2.1 l hl
      have h2 := hp.1.1
      exact ofFn_low (by omega) (hF.level_deg hl δ) y hy
  beta_reduce
  rw [if_pos (hF.laneTest δ)]
  refine ⟨ofFn_low hM' fun i => Lo.deg _, ?_⟩
  beta_reduce
  rw [if_pos (by
    intro b
    rw [hρ, ZMod.val_natCast]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (k.2.2 b).2), hρ']
  set A := E k.2.2
  have et : Gyre.Circuit.matAct A (o.map (Lo p.h).subtype).s1 + (o.map (Lo p.h).subtype).s2 =
      fun c => (Lo p.h).subtype ((Gyre.Circuit.matAct A o.s1 + o.s2) c) := Key.heldT_map _ A o.s1 o.s2
  refine ⟨by rw [et]; exact ofFn_low hM' fun i => Lo.deg _, ?_⟩
  beta_reduce
  have ht : Key.atZero (6 * 256) (((List.ofFn (Gyre.Circuit.matAct A (o.map (Lo p.h).subtype).s1 +
      (o.map (Lo p.h).subtype).s2)).map (·, p.h)).map (·.1)) = image A k.key := by
    rw [atZero_ofFn, et]
    funext c
    have e := congrFun (Key.heldT_map (LinearMap.proj (R := Fq) (φ := fun _ : Fin 1 => Fq) 0 ∘ₗ loLanes 1 p.h) A o.s1 o.s2) c
    simp only [LinearMap.comp_apply (LinearMap.proj _), hs1, hs2, LinearMap.proj_apply] at e
    rw [← loLanes_one, ← e, image, ← Key.generates.2.2]
  rw [ht]
  -- batch 2
  have hD : (Key.geo p.M p.h).D₀ = p.h := by simp [Geometry.D₀]
  have h0 : 1 - 1 ≤ p.h := Nat.zero_le _
  let K₀ : Fin p.N → Fin L.ℓ → Fin sl.d → Lo p.h := fun i e c => ⟨F.key i e c, mem_Lo.2 (hF.key i e c).1⟩
  let τ₀ : ℕ → Lo p.h := fun x => ⟨τ x, mem_Lo.2 (hτ x)⟩
  let τ₀' : ℕ → Lo p.h := fun x => ⟨τ' x, mem_Lo.2 (hτ' x)⟩
  have ev : (Key.products (loPub h0) sl p.N K₀ (sl.baseAt A o.s1) τ₀).map (Lo p.h).subtype
      (fun x i a c => (Lo p.h).subtype (x i a c)) =
      Key.products (lanePoly 1) sl p.N F.key (sl.baseAt A (o.map (Lo p.h).subtype).s1) τ := by
    rw [← Key.products_map, val_loPub]
    exact congrArg (fun b => Key.products (lanePoly 1) sl p.N F.key b τ) (Key.baseAt_map sl _ A o.s1).symm
  have el : (Key.products (loPub h0) sl p.N K₀ (sl.baseAt A o.s1) τ₀).map (loLanes 1 p.h)
      (fun x i a c => loLanes 1 p.h (x i a c)) = Key.products LinearMap.id sl p.N (fun i a c _ => sl.coords (K i a) c)
        (sl.baseAt A fun x _ => modq k.key.1 x) (loLanes 1 p.h ∘ τ₀) := by
    rw [← Key.products_map, lanes_loPub h0 (by norm_num [q]), ← Key.baseAt_map, funext hs1]
    congr 1
    funext i a c s
    rw [Subsingleton.elim s 0, loLanes_one]
    exact (hF.key i a c).2
  have hN := hp.2.2.2.1
  have hcount : p.N * 256 * sl.d ≤ 2 ^ 23 := calc
    p.N * 256 * sl.d ≤ 1024 * 256 * 32 := by gcongr
    _ = 2 ^ 23 := by norm_num
  have hlog := log_length (Key.products_asks (LinearMap.id : (Fin 1 → Fq) →ₗ[Fq] _) sl p.N (fun i a c _ => sl.coords (K i a) c)
    (sl.baseAt A fun x _ => modq k.key.1 x) (loLanes 1 p.h ∘ τ₀))
  have hb := flow_batch (M := p.M) (g := Key.geo p.M p.h) h0 (by norm_num [q]) hM (p.N * 256 * sl.d) (p.N * 256 * sl.d) τ₀ τ₀'
    (Key.products (loPub h0) sl p.N K₀ (sl.baseAt A o.s1) τ₀) (fun x i a c => (Lo p.h).subtype (x i a c))
    (fun x i a c => loLanes 1 p.h (x i a c)) (by omega) (by erw [el, hlog]; omega) (by
      erw [el]
      refine (pairs_le _ (products_pairs sl p.N _ _ _)).trans ?_
      rw [hlog]
      calc p.N * 256 * sl.d * sl.d ≤ 2 ^ 23 * 32 := by gcongr
        _ ≤ 16 ^ 8 := by norm_num)
  erw [el, ev] at hb
  refine Flow.bind (fun x ⟨x₀, e, e'⟩ => ?_) hb
  subst e
  refine ⟨fun i => ⟨Lo.deg _, (loLanes_one _).symm.trans (congrFun (hs1 i) 0)⟩, fun i m c => ?_, rfl, rfl, rfl⟩
  show (Key.sigmaOf sl p.N (fun i a c => (Lo p.h).subtype (x₀ i a c)) i m c).natDegree ≤ _ ∧
    (Key.sigmaOf sl p.N (fun i a c => (Lo p.h).subtype (x₀ i a c)) i m c).eval 0 = _
  rw [Key.sigmaOf_map]
  refine ⟨Lo.deg _, ?_⟩
  have e1 := congrFun (congrFun (congrFun (Key.sigmaOf_map sl p.N (loLanes 1 p.h) x₀) i) m) c
  rw [← loLanes_one, ← e1, e', Key.sigma_of_products]

/-- `flow_batch` on one lane, with the two images of the circuit and its result named. -/
theorem flow_lane {α β γ α₀ : Type} {M h n nC : ℕ} (h0 : 1 - 1 ≤ h) (hM : 2 * h < M) (τ τ' : ℕ → Lo h) (c : Circ 1 (Lo h) α₀)
    (gv : α₀ → α) (gl : α₀ → γ) {t t' cv cl o} (e : (Lo h).subtype ∘ τ = t) (e' : (Lo h).subtype ∘ τ' = t')
    (ev : c.map (Lo h).subtype gv = cv) (el : c.map (loLanes 1 h) gl = cl) (eo : cl.run.2 = o) (h1 : n + nC ≤ 2 ^ 24)
    (h2 : n + cl.log.length ≤ 2 ^ 24) (h3 : (cl.log.map (·.pairs.length)).sum ≤ 16 ^ 8) {Ψ : β → Prop} {k : α → Plan 1 Fq[X] β}
    (hk : ∀ a₀, gl a₀ = o → Flow M Ψ (k (gv a₀))) :
    Flow M Ψ (.deal 0 0 (.take ((batch (Key.geo M h) (lanePoly 1) n nC t t' cv).bind k))) := by
  subst e e' ev el eo
  exact Flow.bind (fun a ⟨a₀, e, e'⟩ => e ▸ hk a₀ e')
    (flow_batch (M := M) (g := Key.geo M h) h0 (by norm_num [q]) hM n nC τ τ' c gv gl h1 h2 h3)

attribute [local irreducible] Key.circuit batch in
/-- **Key generation passes**, on well-formed dealings and tapes of degree at most `h` on which batch 1 draws `k`. -/
theorem flow_key (hp : p.Ok) (hd : sl.d ≤ 32) {K : Fin p.N → Fin L.ℓ → L.F} {F : Key.Forms Fq[X] p.N p.M L.ℓ sl.d}
    (hF : FormsFor sl p.h p.levels K F) (τ : ℕ → ℕ → Fq[X]) (hτ : ∀ k x, (τ k x).natDegree ≤ p.h) {k : KeyDraw}
    (hk : DrawsKey (toLanes 1 ∘ τ 1) k) : Flow p.M (KeptFor sl E p.h k K F)
      (.deal 0 0 (Key.plan sl p.N p.M p.h p.levels E (lanePoly 1) F (τ 1) (τ 2) (τ 3) (τ 4))) := by
  obtain ⟨o', ho'⟩ := hk
  have h0 : 1 - 1 ≤ p.h := Nat.zero_le _
  let τ₀ : ℕ → Lo p.h := fun x => ⟨τ 1 x, mem_Lo.2 (hτ 1 x)⟩
  let τ₀' : ℕ → Lo p.h := fun x => ⟨τ 2 x, mem_Lo.2 (hτ 2 x)⟩
  have ev : (Key.circuit (loPub h0) τ₀).map (Lo p.h).subtype (Option.map (Key.Out1.map (Lo p.h).subtype)) =
      Key.circuit (lanePoly 1) (τ 1) := (Key.circuit_map _ _ _).symm
  have el : (Key.circuit (loPub h0) τ₀).map (loLanes 1 p.h) (Option.map (Key.Out1.map (loLanes 1 p.h))) =
      Key.circuit LinearMap.id (toLanes 1 ∘ τ 1) := by
    rw [← Key.circuit_map, lanes_loPub h0 (by norm_num [q])]; rfl
  have hlog := log_length (Key.circuit_asks (LinearMap.id : (Fin 1 → Fq) →ₗ[Fq] _) (toLanes 1 ∘ τ 1))
  rw [Key.plan]
  refine flow_lane h0 (OneKey.h_lt_M hp) τ₀ τ₀' _ _ _ rfl rfl ev el ho' (by norm_num [Key.tapeLen, Key.showLen])
    (by rw [hlog]; norm_num [Key.tapeLen, Key.showLen])
    ((pairs_le _ (circuit_pairs _)).trans (by rw [hlog]; norm_num [Key.showLen])) fun a₀ e' => ?_
  cases a₀ with
  | none => cases e'
  | some o => exact flow_rest hp hd hF (hτ 3) (hτ 4) o (Option.some.inj e')
end GyreHelped.Engine.Witness
