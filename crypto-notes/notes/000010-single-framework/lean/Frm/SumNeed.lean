import Frm.SumDrop
namespace Frm.Sum
open Skel.Dist Comp Lean.Grind
variable {Pt K Sl HX HY : Type} [CommRing K] {ks : List K} (hn : ks.Nodup) (hk : ks ≠ []) {W : List Pt} (nd : W.Nodup) {P : Pol Pt}
  (ok : P.ok W) {i : Pt} (hi : i ∈ W) (ci : P.cor i = false) (uY : List HY) {δ : Rat}

/-- Steps 1 to n open 0. Step n + 1 opens the value reported for step j + 1 times x, which is 0 on true reports. -/
def leak (W : List Pt) (HX HY : Type) (j n : Nat) : Prg Pt (Option K) Unit Unit K K HX HY :=
  onOne W n (fun _ vs x => (if vs.length = n then vs.getD j 0 else 0) * x) 0
theorem leak_blind (j n l) : Blinded (leak (K := K) W HX HY j n) P l (fun x _ => x) fun _ _ vs => ∀ y ∈ vs, y = 0 where
  start _ _ _ := nofun
  step a p m vs φ h y x x' := by
    have z : (if vs.length = n then vs.getD j 0 else 0) = 0 := by
      split
      · rw [List.getD_eq_getElem?_getD]; cases e : vs[j]? with
        | none => rfl
        | some v => exact h v (List.mem_of_getElem? e)
      · rfl
    rw [onOne_yields y]; simp only [z, Semiring.zero_mul, true_and]
    exact fun y m => (List.mem_append.1 m).elim (h y) List.mem_singleton.1
theorem claims_zero (f : List K → K → K) (n : Nat) (hf : ∀ vs x, vs.length < n → f vs x = 0) : ∀ (l : List K) (cl : List (Claim K K)),
    cl.length + l.length ≤ n → (∀ z ∈ cl, ∀ v, z.1 v = 0) → ∀ z ∈ claims f cl l, ∀ v, z.1 v = 0
  | [], _, _, h => h
  | y :: l, cl, e, h => claims_zero f n hf l _ (by simp only [List.length_append, List.length_cons, List.length_nil] at e ⊢; omega)
    fun z m => (List.mem_append.1 m).elim (h z) fun m v => by
      cases List.mem_singleton.1 m; exact hf _ _ (by rw [vals_len]; simp only [List.length_cons] at e; omega)
include hn hk nd ok hi ci in
/-- **Each claim is needed.** If the last step is a plain sum, or a conditional sum whose test leaves out the claim on step j + 1, a false
report for this step reveals x, and each simulator errs by at least 1 − 1/|ks|. -/
theorem claim_needed {j n : Nat} (hj : j < n) (kind : Nat → Kind) (keep : List (Claim K K) → List (Claim K K))
    (k1 : kind (n + 1) ≠ .silent) (k2 : kind (n + 1) = .gated → ∀ cl, cl.length = n → keep cl ⊆ cl.eraseIdx j)
    (B : BoxPar Pt K K) (hc : B.cor = P.cor) (ha : ∀ c, B.adm [1] fun v => c * v 1) {σ}
    (h : Realizes δ (schemeS (leak W HX HY j n) kind P uY ((cbox B (fun _ => True) keep).on (vault Pt ks))) σ
      (ideal (leak W HX HY j n) P B.x0 uY (vault Pt ks))) : 1 - (ks.length : Rat)⁻¹ ≤ δ := by
  let f : Unit → List K → K → K := fun _ vs x => (if vs.length = n then vs.getD j 0 else 0) * x
  let ys : List K := (List.replicate n 0).set j 1
  have ly : ys.length = n := by simp [ys]
  have vc : vals (claims (f ()) [] ys) = ys := vals_claims _ _ _
  have lc : (claims (f ()) [] ys).length = n := by rw [← vals_len, vc, ly]
  refine no_sim (vault_plain ks) B.x0 uY onOne_local (fun _ => leak_blind j n _) hn i
    (toAll (.begin () ()) W (reports W () ys (lookAt (rq W f kind () (claims (f ()) [] ys)) .ret)))
    (real_guess (vault_plain ks) uY W n f 0 kind P B keep (mass_pure _) hk i _ fun u x ps hp => ?_) h
  have hS := fun i G => (vault_plain (Pt := Pt) ks).succ u x false i 1 G (by decide)
  obtain ⟨ps1, c1, l1, a1, a2, -, e1⟩ := run_begin (α := K) (HX := HX) uY 0 kind keep hS hc (f := f) (n := n) (fun _ _ => ha _) [] nd ok ()
    (c := fun _ => none) (log := []) ⟨rfl, .inl rfl, fun z => absurd rfl z⟩ fun j m => hp j m ()
  obtain ⟨ps2, c2, l2, b1, b2, -, e2⟩ := run_reports (α := K) (HX := HX) uY 0 kind keep hS hc (f := f) (n := n) (fun _ _ => ha _) [] nd () ys
    (by simp [ly]) a1 a2
  refine ⟨ps2, c2, l2, b1.1, fun G => (e1 _ _).trans ((e2 _ _).trans ((run_look uY 0 kind keep hc (f := f) [] hi ci b1 b2 (by rw [lc]; exact k1)
    (fun g v _ z m => ?_) _ _).trans ((E_ret _ _ _ _).trans ?_)))⟩
  · have m := k2 (by rw [lc] at g; exact g) _ lc m
    have a := claims_zero (f ()) n (fun vs x h => by simp only [f, Nat.ne_of_lt h, if_false, Semiring.zero_mul]) ys [] (by simp [ly]) nofun
      z (List.mem_of_mem_eraseIdx m) v
    have b : z.2 ∈ (vals (claims (f ()) [] ys)).eraseIdx j := by
      obtain ⟨k, hk, e, rfl⟩ := List.mem_eraseIdx_iff_getElem.1 m
      exact List.mem_eraseIdx_iff_getElem.2 ⟨k, by rw [vals_len]; exact hk, e, by simp [vals]⟩
    rw [vc, List.eraseIdx_set_eq] at b
    rw [a, List.eq_of_mem_replicate (List.mem_of_mem_eraseIdx b)]
  · rw [vc]; simp only [f, ly, if_true]; simp only [ys, List.getD_eq_getElem?_getD, List.getElem?_set_self (show j < (List.replicate n (0 : K)).length by simpa using hj),
      Option.getD_some, Semiring.one_mul]
include hn hk nd ok hi ci in
/-- **The mask is needed**, in the protocol over F_sum: the second step is a plain sum with no mask. -/
theorem mask_needed_real (B : BoxPar Pt K K) (hc : B.cor = P.cor) (ha : ∀ c, B.adm [1] fun v => c * v 1) {σ}
    (h : Realizes δ (schemeS (leak W HX HY 0 1) (fun _ => .sum) P uY ((gbox B fun _ => True).on (vault Pt ks))) σ
      (ideal (leak W HX HY 0 1) P B.x0 uY (vault Pt ks))) : 1 - (ks.length : Rat)⁻¹ ≤ δ :=
  claim_needed hn hk nd ok hi ci uY Nat.zero_lt_one (fun _ => .sum) id nofun nofun B hc ha (by rw [cbox_id]; exact h)

/-- Record 1 holds x and one mask u. Step 1 opens 0, step 2 opens u plus the report times x, and later steps open u. -/
def shared (W : List Pt) (Sl HX HY : Type) (n : Nat) : Prg Pt (Option K) Unit Sl (K × K) K HX HY :=
  onOne W n (fun _ vs z => (if vs.length = 1 then vs.headD 0 else 0) * z.1 + (if vs = [] then 0 else 1) * z.2) 0
/-- The source of x with a mask that is uniform on us. -/
noncomputable def vaultM (Pt : Type) (ks us : List K) := withMask (vault Pt ks) (unif us) fun u _ x => (x, u)
theorem shared_blind (n l u) : Blinded (shared (K := K) W Sl HX HY n) P l (fun x _ => (x, u)) fun _ _ vs => vs.headD 0 = 0 where
  start _ _ _ := rfl
  step a p m vs φ h y x x' := by
    rw [onOne_yields y]
    cases vs with
    | nil => simp only [List.length_nil, Nat.zero_ne_one, if_false, if_true, List.nil_append, List.headD_cons]; grind
    | cons v l => simp only [h, ite_self, Semiring.zero_mul, true_and]; exact h
section shared
variable {us : List K} (hu : us ≠ []) (B : BoxPar Pt (K × K) K) (hc : B.cor = P.cor) (ha : ∀ c d, B.adm [1] fun v => c * (v 1).1 + d * (v 1).2)
include hn hk nd ok hi ci hu hc ha
/-- **A mask serves one step.** If steps 2 and 3 add the same mask, each simulator errs by at least 1 − 1/|ks|. -/
theorem mask_two_steps {σ} (h : Realizes δ (schemeS (shared W Unit HX HY 2) (fun _ => .sum) P uY ((gbox B fun _ => True).on (vaultM Pt ks us))) σ
      (ideal (shared W Unit HX HY 2) P B.x0 uY (vaultM Pt ks us))) : 1 - (ks.length : Rat)⁻¹ ≤ δ := by
  let f : Unit → List K → K × K → K := fun _ vs z => (if vs.length = 1 then vs.headD 0 else 0) * z.1 + (if vs = [] then 0 else 1) * z.2
  let V := vault_mask (Pt := Pt) ks (unif us) fun u _ x => (x, u)
  rw [← cbox_id] at h
  refine no_sim V B.x0 uY onOne_local (fun _ => shared_blind 2 _ _) hn i
    (toAll (.begin () ()) W (reports W () [1] (lookAt (rq W f (fun _ => .sum) () (claims (f ()) [] [1])) fun y =>
      reports W () [0] (lookAt (rq W f (fun _ => .sum) () (claims (f ()) (claims (f ()) [] [1]) [0])) fun y' => .ret (y - y')))))
    (real_guess V uY W 2 f 0 _ P B id (mass_unif hu) hk i _ fun u x ps hp => ?_) h
  have hS := fun i G => V.succ u x false i 1 G (by decide)
  obtain ⟨ps1, c1, l1, a1, a2, -, e1⟩ := run_begin (α := K) (HX := HX) uY 0 (fun _ => .sum) id hS hc (f := f) (n := 2) (fun _ _ => ha _ _) [] nd ok ()
    (c := fun _ => none) (log := []) ⟨rfl, .inl rfl, fun z => absurd rfl z⟩ fun j m => hp j m ()
  obtain ⟨ps2, c2, l2, b1, b2, -, e2⟩ := run_reports (α := K) (HX := HX) uY 0 _ id hS hc (f := f) (n := 2) (fun _ _ => ha _ _) [] nd () [1]
    (by simp) a1 a2
  obtain ⟨ps3, c3, l3, d1, d2, -, e3⟩ := run_reports (α := K) (HX := HX) uY 0 _ id hS hc (f := f) (n := 2) (fun _ _ => ha _ _) [] nd () [0]
    (by simp [claims]) b1 b2
  refine ⟨ps3, c3, l3, d1.1, fun G => (e1 _ _).trans ((e2 _ _).trans ((run_look uY 0 _ id hc (f := f) [] hi ci b1 b2 nofun nofun _ _).trans
    ((e3 _ _).trans ((run_look uY 0 _ id hc (f := f) [] hi ci d1 d2 nofun nofun _ _).trans ((E_ret _ _ _ _).trans ?_)))))⟩
  congr 2
  simp only [vals_claims]; simp [vals, f]; grind
/-- **A mask serves one slot.** If step 2 of two slots adds the same mask, each simulator errs by at least 1 − 1/|ks|. -/
theorem mask_two_slots {σ} (h : Realizes δ (schemeS (shared W Bool HX HY 1) (fun _ => .sum) P uY ((gbox B fun _ => True).on (vaultM Pt ks us))) σ
      (ideal (shared W Bool HX HY 1) P B.x0 uY (vaultM Pt ks us))) : 1 - (ks.length : Rat)⁻¹ ≤ δ := by
  let f : Bool → List K → K × K → K := fun _ vs z => (if vs.length = 1 then vs.headD 0 else 0) * z.1 + (if vs = [] then 0 else 1) * z.2
  let V := vault_mask (Pt := Pt) ks (unif us) fun u _ x => (x, u)
  rw [← cbox_id] at h
  refine no_sim V B.x0 uY onOne_local (fun _ => shared_blind 1 _ _) hn i
    (toAll (.begin false ()) W (reports W false [1] (lookAt (rq W f (fun _ => .sum) false (claims (f false) [] [1])) fun y =>
      toAll (.begin true ()) W (reports W true [0] (lookAt (rq W f (fun _ => .sum) true (claims (f true) [] [0])) fun y' => .ret (y - y'))))))
    (real_guess V uY W 1 f 0 _ P B id (mass_unif hu) hk i _ fun u x ps hp => ?_) h
  have hS := fun i G => V.succ u x false i 1 G (by decide)
  obtain ⟨ps1, c1, l1, a1, a2, a3, e1⟩ := run_begin (α := K) (HX := HX) uY 0 (fun _ => .sum) id hS hc (f := f) (n := 1) (fun _ _ => ha _ _) [] nd ok
    false (c := fun _ => none) (log := []) ⟨rfl, .inl rfl, fun z => absurd rfl z⟩ fun j m => hp j m false
  obtain ⟨ps2, c2, l2, b1, b2, b3, e2⟩ := run_reports (α := K) (HX := HX) uY 0 _ id hS hc (f := f) (n := 1) (fun _ _ => ha _ _) [] nd false [1]
    (by simp) a1 a2
  obtain ⟨ps3, c3, l3, d1, d2, -, e3⟩ := run_begin (α := K) (HX := HX) uY 0 (fun _ => .sum) id hS hc (f := f) (n := 1) (fun _ _ => ha _ _) [] nd ok
    true (ps := ps2) b1 fun j m => by rw [(b3 j).1, (a3 j).1, (b3 j).2 true nofun, (a3 j).2 true nofun]; exact hp j m true
  obtain ⟨ps4, c4, l4, g1, g2, -, e4⟩ := run_reports (α := K) (HX := HX) uY 0 _ id hS hc (f := f) (n := 1) (fun _ _ => ha _ _) [] nd true [0]
    (by simp) d1 d2
  refine ⟨ps4, c4, l4, g1.1, fun G => (e1 _ _).trans ((e2 _ _).trans ((run_look uY 0 _ id hc (f := f) [] hi ci b1 b2 nofun nofun _ _).trans
    ((e3 _ _).trans ((e4 _ _).trans ((run_look uY 0 _ id hc (f := f) [] hi ci g1 g2 nofun nofun _ _).trans ((E_ret _ _ _ _).trans ?_))))))⟩
  congr 2
  simp only [vals_claims]; simp [vals, f]; grind
end shared

end Frm.Sum
