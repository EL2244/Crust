import Aggregate.Statement.QuantumPseudo
import Aggregate.Proof.QuantumTables
import Aggregate.Proof.QuantumLattices
import Aggregate.Proof.QuantumKeys
/-! Pseudorandom functions in place of independent ones. -/
noncomputable section
namespace Aggregate.Quantum.Tables
open Classical Common Function _root_.Quantum Lazy.Proof Form
open _root_.Quantum.Extract (Ends)
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {I J Q G Z α β γ σ : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type}

/-! ## Tables that are drawn once -/
theorem pr_drawn (μ : PMF ((x : G) → RG x)) (p : Prog G RG Prop) :
    (drawn μ).Pr p = (∑' T, μ T * wp (p.via fun x => .ret (T x)) ind).toReal := by
  have (T : (x : G) → RG x) : ((lawWith (fun x (T : (x : G) → RG x) => PMF.pure (T x, T)) p T).map Prod.fst) True =
      wp (p.via fun x => .ret (T x)) ind := by
    induction p with
    | ret a => simp [lawWith, PMF.pure_map, ind, eq_comm]
    | draw ν k ih => simp only [lawWith, PMF.map_bind, PMF.bind_apply, ih, via_draw, wp_draw]
    | ask x k ih => rw [lawWith, PMF.pure_bind]; exact ih _
  exact congrArg ENNReal.toReal ((PMF.bind_apply _ _ _).trans (tsum_congr fun T => congrArg _ (this T)))
theorem pr_same {p p' : Prog G RG Prop} (u : Same p p') (μ) : (drawn μ).Pr p = (drawn μ).Pr p' := by
  simp only [pr_drawn, Same.wp' (Same.via' u _)]
theorem drawn_serves (k : Keyed V) (μ : PMF ((x : G) → RG x)) (X : Attacker Unit (G ⊕ Z) (Two RG V) Prop)
    (join : ((x : G) → RG x) → k.Key → (y : G ⊕ Z) → Two RG V y) (h₁ : ∀ T κ x, join T κ (.inl x) = T x)
    (h₂ : ∀ T κ z, join T κ (.inr z) = k.tab κ z) :
    (drawn μ).Pr ((k.serves X).shadow ()) = (drawn (μ.bind fun T => k.ω.map (join T))).Pr (X.shadow ()) := by
  simp only [pr_drawn, shadow_serves, via_draw, wp_draw, Common.tsum_bind_mul, tsum_map, Lazy.Proof.via_via]
  refine congrArg _ (tsum_congr fun T => congrArg _ (tsum_congr fun κ => congrArg (fun h => _ * wp (Prog.via h _) ind) ?_))
  funext y; cases y <;> simp only [side, h₁, h₂, Lazy.Proof.via_call, via_ret]

/-! ## Code that passes calls on -/
theorem run_same (c : Code I R α J RG β) {p p' : I → Prog Q R α} (u : ∀ i, Same (p i) (p' i)) (j) :
    Same (c.run p j) (c.run p' j) :=
  Same.bind' (Same.refl' _) fun y => Same.bind' (Same.serve' (u y.1) _ _) fun _ => Same.refl' _
theorem draw_comm {κ : Type} (ω : PMF κ) (p : Prog G RG α) (f : α → κ → Prog G RG β) :
    Same (p.bind fun a => .draw ω (f a)) (.draw ω fun x => p.bind fun a => f a x) := fun σ h s => by
  simp only [lawWith_bind, lawWith]; exact PMF.bind_comm _ _ _
theorem up_side (g : (z : Z) → V z) (p : Prog G RG α) :
    (p.via fun x => call (R := Two RG V) (.inl x)).via (side g) = p := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem beside_run (c : Code I R α J RG β) (g : (z : Z) → V z) (p : I → Prog (Q ⊕ Z) (Two R V) α) (j) :
    ((beside V c).run p j).via (side g) = c.run (fun i => (p i).via (side g)) j := by
  simp only [Code.run, beside, bind_eq, via_bind, up_side, map_eq, call_bind]
  refine congrArg _ (funext fun y => congrArg (Prog.bind · _) ?_)
  generalize y.2 = s
  induction p y.1 generalizing s with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext fun b => ih b s)
  | ask x k ih => cases x <;>
      simp only [serve_ask, Prog.via, via_bind, up_side, ih, side, call_bind, map_eq, ret_bind, ask_bind]
/-- The code answers each call that `o` marks by one call that `a` marks, and makes `n` more in its last step. -/
structure Light (c : Code I R α J RG β) (o : Q → Bool) (a : G → Bool) (P : α → Prop) (n : ℕ) : Prop where
  first : ∀ j, (c.first j).Calls a 0
  host : ∀ x s, (c.host x s).Calls a (o x).toNat
  last : ∀ r s, P r → (c.last r s).Calls a n
  point : Law.Pointwise o a 1 c.host
theorem plain_up {a : G → Bool} {p : Prog G RG α} {k} (h : Law.Plain a p k) :
    Law.Plain (Sum.elim a fun _ => true) (p.via fun x => call (R := Two RG V) (.inl x)) k := by
  induction p generalizing k with
  | ret a => trivial
  | draw μ f ih => exact h.elim
  | ask x f ih => exact ⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩
theorem calls_up {a : G → Bool} {p : Prog G RG α} {k} (h : p.Calls a k) :
    (p.via fun x => call (R := Two RG V) (.inl x)).Calls (Sum.elim a fun _ => true) k := by
  induction p generalizing k with
  | ret a => trivial
  | draw μ f ih => exact fun b => ih b (h b)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
namespace Light
variable {c : Code I R α J RG β} {o a P n} (h : Light c o a P n)
include h
theorem beside : Light (beside V c) (Sum.elim o fun _ => true) (Sum.elim a fun _ => true) P n := by
  refine ⟨fun j => calls_up (h.first j), fun x s => ?_, fun r s hr => calls_up (h.last r s hr), fun x s hx => ?_⟩
  · cases x with
    | inl x => exact calls_up (h.host x s)
    | inr z => exact ⟨le_rfl, fun _ => trivial⟩
  · cases x with
    | inl x =>
      obtain ⟨f, hf, e⟩ := h.point x s hx
      exact ⟨_, plain_up hf, (congrArg (Prog.via _) e).trans (via_bind _ _ _)⟩
    | inr z => exact ⟨call (R := Two RG V) (Sum.inr z), by exact ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
theorem caps {A : Attacker I Q R α} {j q d m} (hA : A.Caps o j q d m) (hE : ∀ i, Ends P (A.tree i)) :
    (A.inside c).Caps a j q d (m + n) :=
  one_mul m ▸ caps_inside (k := 1) A c hA hE (fun j => law_calls (h.first j))
    (fun x s => law_calls (calls_mono (h.host x s) (by omega))) (fun r s hr => law_calls (h.last r s hr))
    fun f s hf => (_root_.Quantum.plain_served h.point hf s).mono (by omega)
theorem serves {X : Attacker I (Q ⊕ Z) (Two R V) α} {j q d m} (hX : X.Caps (Sum.elim o fun _ => true) j q d m)
    (k : Keyed V) (i) : Same (c.run (k.serves X).shadow i) ((k.serves (X.inside (Tables.beside V c))).shadow i) := by
  rw [shadow_serves]
  refine Same.trans' (p' := .draw k.ω fun κ => ((Tables.beside V c).run X.shadow i).via (side (k.tab κ))) ?_
    fun σ g s => congrArg k.ω.bind (funext fun κ =>
    (Same.via' (inside_same X _ hX h.beside.point i) (side (k.tab κ)) σ g s).symm)
  simp only [beside_run]
  simp only [Code.run, shadow_serves, bind_eq, serve_draw, draw_bind]
  exact draw_comm _ _ _
end Light
theorem calls_closed (a : Empty → Bool) (p : Closed α) : p.Calls a 0 := by
  simpa using calls_inside (R := fun _ : Empty => Unit) a p
theorem signing_light (Γ : Scheme) (a) : Light (signing Γ) (fun _ => false) a (fun _ => True) 0 :=
  ⟨fun _ => calls_closed _ _, fun _ _ => calls_closed _ _, fun _ _ _ => calls_closed _ _, fun _ _ h => by cases h⟩
theorem all_eq : (Sum.elim (fun _ => true) (fun _ => true) : Q ⊕ Z → Bool) = fun _ => true :=
  funext fun x => by cases x <;> rfl
theorem signing_run (Γ : Scheme) (p : Γ.Forger (Bytes × Γ.Sig)) : Γ.euf .closed p = chance ((signing Γ).run p ()) := by
  have e : ∀ A, Γ.euf .closed A = chance _ := fun _ => rfl
  rw [e]
  simp only [Code.run, signing, bind_eq, map_eq, pure_eq, bind_assoc', ret_bind]
  refine congrArg chance (congrArg _ (funext fun k => ?_))
  generalize ([] : List (Bytes × Option Γ.Sig)) = l
  induction p k.1 generalizing l with
  | ret a => rfl
  | draw μ f ih => exact congrArg (Prog.draw μ) (funext fun b => ih b l)
  | ask x f ih => simp only [serve_ask, bind_assoc', ret_bind, ih]
theorem pr_closed (p : Closed Prop) : (drawn (.pure (·.elim))).Pr p = chance p := by
  rw [pr_drawn, chance_eq, tsum_eq_single (·.elim) fun b h => absurd (Subsingleton.elim _ _) h, PMF.pure_apply_self, one_mul]
  exact congrArg (fun q => (wp q ind).toReal) ((congrArg (Prog.via · p) (funext (·.elim))).trans (inside_closed p))

/-! ## The exchange -/
variable [Fintype Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)]
theorem pr_aside {X : Attacker Unit (G ⊕ Z) (Two RG V) Prop} {j q d n} (hX : X.Caps (fun _ => true) j q d n) {k : Keyed V}
    (hk : k.Wise (2 * j * q + n)) (μ) :
    (drawn μ).Pr ((k.serves X).shadow ()) = (drawn μ).Pr (aside (fun z => unif (V z)) (X.shadow ())) := by
  rw [shadow_serves]
  simp only [← fixSide_via]
  exact congrArg (fun ν : PMF Prop => (ν True).toReal) (congrArg μ.bind (funext fun T => congrArg (PMF.map Prod.fst)
    (independent.1 G Z _ _ _ RG V X.S (X.tree ()) X.start (fun _ => true) (fun _ => true) j q d n k.ω k.tab _ T hX.1
      (all_eq ▸ (hX.2 ()).unmark :) (fun _ => rfl) (Lifting.live_of_caps (hX.2 ()) _) hk fun x T _ => ⟨T x, rfl⟩).symm))
theorem swap_key {X : Attacker Unit (G ⊕ Z) (Two RG V) Prop} {j q d n} (hX : X.Caps (fun _ => true) j q d n)
    {k₀ : Keyed V} (hk : k₀.Wise (2 * j * q + n)) (k : Keyed V) (μ) :
    (drawn μ).Pr ((k₀.serves X).shadow ()) = (drawn μ).Pr ((k.serves X).shadow ()) + told k μ X := by
  rw [pr_aside hX hk, told, Family.gap, shadow_serves X k]
  simp only [← fixSide_via]
  exact (add_sub_cancel _ _).symm
theorem pr_whole {X : Attacker Unit (Empty ⊕ Z) (Two (fun _ => Unit) V) Prop} {j q d n} (hX : X.Caps (fun _ => true) j q d n)
    {k : Keyed V} (hk : k.Wise (2 * j * q + n)) {i : Fintype ((y : Empty ⊕ Z) → Two (fun _ => Unit) V y)} {m} :
    (drawn (.pure (·.elim))).Pr ((k.serves X).shadow ()) = (drawn (@unif _ i m)).Pr (X.shadow ()) := by
  let e : ((z : Z) → V z) ≃ ((y : Empty ⊕ Z) → Two (fun _ => Unit) V y) :=
    ⟨fun g y => Sum.rec (fun _ => ()) g y, fun T z => T (.inr z), fun _ => rfl, fun T => funext fun y => by cases y <;> rfl⟩
  rw [pr_aside hX hk, ← pr_aside (k := ⟨_, _, id⟩) hX (wise_whole _),
    drawn_serves _ _ _ (fun _ g => e g) (fun _ _ _ => rfl) fun _ _ _ => rfl, PMF.pure_bind, pr_drawn, pr_drawn, tsum_map]
  exact congrArg _ (unif_equiv e fun T => wp ((X.shadow ()).via fun x => .ret (T x)) ind)
theorem gap_drawn {I S C E : Type} [Fintype I] [Fintype S] [Nonempty S] [Fintype C] [Nonempty C] [Fintype E] [Nonempty E]
    (make : S → C → E) (p : Prog I (fun _ => E) Prop) :
    Lazy.gap make p = |(drawn (planted make)).Pr p - (drawn (unif (I → E))).Pr p| := by
  simp only [Lazy.gap, onDemand_unif, onDemand_eq make, pr_drawn, planted, tsum_map, Lazy.Proof.unif_prod]
theorem abs_swap {a b x y : ℝ} : |a + x - (b + y)| ≤ |a - b| + (|x| + |y|) := by
  rw [show a + x - (b + y) = a - b + (x - y) by ring]
  exact (abs_add_le _ _).trans (add_le_add_right (abs_sub _ _) _)
theorem euf_serves {Γ : Scheme} {X : Attacker Γ.PK ((Empty ⊕ Bytes) ⊕ Z)
    (Two (Two (fun _ => Unit) fun _ => Option Γ.Sig) V) (Bytes × Γ.Sig)} {j q d n} (hX : X.Caps Sum.isRight j q d n) :
    (X.inside (beside V (signing Γ))).Caps (fun _ => true) j q d n ∧ ∀ k : Keyed V, Γ.euf .closed (k.serves X).shadow =
      (drawn (.pure (·.elim))).Pr ((k.serves (X.inside (beside V (signing Γ)))).shadow ()) :=
  ⟨all_eq ▸ (signing_light Γ fun _ => true).beside.caps (right_eq ▸ hX :) fun _ => ends_true _, fun k =>
    (signing_run Γ _).trans ((pr_closed _).symm.trans
      (pr_same ((signing_light Γ fun _ => true).serves (right_eq ▸ hX :) k ()) _))⟩
theorem exchange : Exchange V := fun k₀ k j q d n hk => ⟨fun _ _ _ μ hX => swap_key hX hk k μ,
  fun _ _ _ _ _ _ _ _ _ _ _ make X hX => by
    rw [gap_drawn, gap_drawn, swap_key hX hk k, swap_key hX hk k]; exact abs_swap,
  fun Γ X hX => ⟨(euf_serves hX).1, by rw [(euf_serves hX).2, (euf_serves hX).2, swap_key (euf_serves hX).1 hk k]⟩⟩
theorem applies (p) (Place : Type) [Fintype Place] : Applies p Place := fun _ _ _ =>
  ⟨fun _ r hA => ⟨mixing_caps hA r, mixer_caps hA r⟩, fun _ _ write _ hA => ⟨writing_caps write hA, writer_caps write hA⟩⟩
omit [Fintype Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] in
theorem joined_light {Z' : Type} {V' : Z' → Type} (a : G → Bool) : Light (joined (I := I) (α := α) (RG := RG) (V := V) (V' := V'))
    (Sum.elim (Sum.elim a fun _ => true) fun _ => true) (Sum.elim a fun _ => true) (fun _ => True) 0 := by
  refine ⟨fun _ => trivial, ?_, fun _ _ _ => trivial, ?_⟩
  · rintro ((x | z) | z) s <;> exact ⟨le_rfl, fun _ => trivial⟩
  · rintro ((x | z) | z) s hx
    · exact ⟨call (R := Two RG (Two V V')) (.inl x), by exact ⟨hx, one_pos, fun _ => trivial⟩, rfl⟩
    · exact ⟨call (R := Two RG (Two V V')) (.inr (.inl z)), by exact ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    · exact ⟨call (R := Two RG (Two V V')) (.inr (.inr z)), by exact ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
omit [Fintype Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] in
/-- A pair of families on joined calls serves as the two do in turn. -/
theorem pair_serves {Z' : Type} {V' : Z' → Type} (k : Keyed V) (k' : Keyed V') {X : Attacker I ((G ⊕ Z) ⊕ Z') (Two (Two RG V) V') α}
    {a j q d n} (hX : X.Caps (Sum.elim (Sum.elim a fun _ => true) fun _ => true) j q d n) (i) :
    Same (((k.pair k').serves (X.inside joined)).shadow i) ((k.serves (k'.serves X)).shadow i) := by
  have run (κ κ') : (joined.run X.shadow i).via (side ((k.pair k').tab (κ, κ'))) =
      ((X.shadow i).via (side (k'.tab κ'))).via (side (k.tab κ)) := by
    simp only [Code.run, joined, bind_eq, pure_eq, ret_bind]
    induction X.shadow i with
    | ret a => rfl
    | draw μ f ih => exact congrArg (Prog.draw μ) (funext ih)
    | ask x f ih =>
      rcases x with (x | z) | z
      exacts [congrArg (Prog.ask x) (funext ih), ih _, ih _]
  simp only [shadow_serves, via_draw]
  intro σ g s
  simp only [Keyed.pair, lawWith, PMF.bind_bind, PMF.bind_map]
  refine congrArg k.ω.bind (funext fun κ => congrArg k'.ω.bind (funext fun κ' => ?_))
  rw [← run]
  exact Same.via' (inside_same _ joined hX (joined_light a).point i) _ σ g s
theorem alone : Alone V := by
  intro I S C E _ _ _ _ _ _ _ make X k k' j q d n hX X₁ X₂
  have l : Light (making (I := I) make) (fun _ => true) (Sum.elim (fun _ => true) fun _ => true) (fun _ => True) 0 :=
    ⟨fun _ _ => trivial, fun _ _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ _ => trivial,
      fun i x _ => ⟨_, by exact ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩⟩
  have x₀ := l.beside.caps (all_eq ▸ hX :) fun _ => ends_true _
  have x₁ : X₁.Caps (fun _ => true) j q d n := all_eq ▸ (joined_light _).caps x₀ fun _ => ends_true _
  have served (k : Keyed V) : (k.serves X).Caps (fun _ => true) j q d n :=
    caps_serves k (all_eq ▸ hX :) (fun _ => rfl) fun g f hf => Lifting.plain_fixSide g hf
  have x₂ (k : Keyed V) : ((k.serves X).inside (making make)).Caps (fun _ => true) j q d n :=
    all_eq ▸ l.caps (served k) fun _ => ends_true _
  obtain ⟨w, ww⟩ : ∃ k : Keyed V, ∀ N, k.Wise N := ⟨⟨_, _, id⟩, fun _ => wise_whole _⟩
  have made (k : Keyed V) : (drawn (planted make)).Pr ((k.serves X).shadow ()) = (drawn (.pure (·.elim))).Pr
      ((Keyed.serves ⟨_, unif (I → C), id⟩ ((k.serves X).inside (making make))).shadow ()) := by
    rw [pr_closed, chance_eq, shadow_serves _ ⟨_, _, id⟩, wp_draw, tsum_congr fun c => congrArg _
      (Same.wp' (Same.via' (inside_same _ _ (served k) l.point ()) _) _), pr_drawn, planted, tsum_map, Lazy.Proof.unif_prod]
    simp only [code_run, via_draw, wp_draw, Lazy.Proof.via_via, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    exact congrArg _ (tsum_congr fun c => tsum_congr fun x => mul_left_comm _ _ _)
  have pair (k' : Keyed fun _ : I => C) (k : Keyed V) : (drawn (.pure (·.elim))).Pr (((k'.pair k).serves X₁).shadow ()) =
      (drawn (.pure (·.elim))).Pr ((k'.serves ((k.serves X).inside (making make))).shadow ()) := by
    refine pr_same (Same.trans' (pair_serves k' k x₀ ()) ?_) _
    rw [shadow_serves _ k', shadow_serves _ k']
    exact Same.draw _ fun κ _ => Same.via' (Same.symm' (Same.trans' (inside_same _ _ (served k) l.point ())
      (l.serves (all_eq ▸ hX :) k ()))) _
  refine ⟨x₁, x₂ k, ?_, ?_⟩
  · have a := swap_key hX (ww _) k (planted make)
    have b := swap_key x₁ ((keys.2.2 _ _ _ _ _).1 ⟨_, unif (I → C), id⟩ w (wise_whole _) (ww _)) (k'.pair k) (.pure (·.elim))
    have c := swap_key (x₂ k) (k₀ := ⟨_, unif (I → C), id⟩) (wise_whole _) k' (.pure (·.elim))
    rw [made, made] at a
    rw [pair, pair] at b
    linarith
  · ext T
    rw [planted, PMF.map_apply]
    have := Lazy.Proof.unif_prod fun z : Unit × (I → E) => if T = z.2 then 1 else 0
    simp only [mul_ite, mul_one, mul_zero, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, tsum_ite_eq'] at this
    exact (tsum_congr fun z => by split_ifs with h₁ h₂ h₂ <;> first | rfl | exact absurd h₁ h₂ | exact absurd h₂ h₁).trans this

/-! ## The inner game -/
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ} {Y : Layout F}
  {P : Lazy.Pointwise D} {aim : (Fin U → Γ.PK) → Place} {users : Fin U → Prop}
theorem code_light {κ : Type} {first : I → Prog G RG κ} {keys : κ → Fin U → Γ.PK × Γ.SK}
    {read : κ → (z : Place ⊕ Y.J) → Prog G RG (Y.Value z)} {out : κ → F.Run U → Y.Both → β}
    {sign : κ → Fin U → Bytes → Prog G RG (Option Γ.Sig)} {salt : F.List' → Prog G RG F.Salt} {a : G → Bool} (L : ℕ)
    (hp : ∀ k z, Law.Plain a (read k z) 1) (hc : ∀ k z, (read k z).Calls a 1) (h0 : ∀ i, (first i).Calls a 0)
    (h1 : ∀ k u m, (sign k u m).Calls a 0) (h2 : ∀ l, (salt l).Calls a 0) :
    Light (code first keys read out sign salt) Sum.isRight a (fun r => (Y.names r.1).length ≤ L) L := by
  refine ⟨fun i => calls_bind (b := 0) (h0 i) fun _ => trivial, fun x s => ?_, fun r s hr =>
    calls_mono (calls_bind (b := 0) (calls_look (hc _) _) fun _ => trivial) (by omega), fun x s hx => ?_⟩
  · rcases x with c | z
    · exact calls_bind (b := 0) (host_calls (o := fun _ => false) (h1 _) h2 c s.2) fun _ => trivial
    · exact calls_bind (b := 0) (hc _ z) fun _ => trivial
  · rcases x with c | z
    · cases hx
    · exact ⟨_, hp s.1 z, rfl⟩
theorem testing_light (good L) : Light (testing (Y := Y) P aim users good) Sum.isRight (fun _ => true)
    (fun r => (Y.names r.1).length ≤ L) L :=
  code_light L (by rintro _ (β | y) <;> exact ⟨rfl, one_pos, fun _ => trivial⟩)
    (by rintro _ (β | y) <;> exact ⟨le_rfl, fun _ => trivial⟩) (fun _ => calls_inside _ _) (fun _ _ _ => calls_inside _ _)
    fun _ _ => trivial
theorem forging_light [Inhabited Γ.Sig] (u L) : Light (forging (Y := Y) P aim users u) Sum.isRight Sum.isRight
    (fun r => (Y.names r.1).length ≤ L) L :=
  code_light L (by rintro _ (β | y) <;> exact ⟨rfl, one_pos, fun _ => trivial⟩)
    (by rintro _ (β | y) <;> exact ⟨le_rfl, fun _ => trivial⟩)
    (fun _ => calls_bind (b := 0) (calls_inside _ _) fun _ _ => trivial)
    (fun _ _ _ => by split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, calls_inside _ _]) fun _ _ => trivial

theorem player_refuted (M : F.Machine U) : inner (Form.player M aim users) = (inWorld M aim fun k z s r =>
    ind (Refuted aim users (pub k) z.1 (D.shift (aim (pub k)) z.2) s r)).toReal := by
  refine le_antisymm ?_ (player_wins M aim users)
  rw [Form.inner, Player.wins, chance_eq]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (inWorld_le_one M aim fun _ _ _ _ => ind_le_one _)) ?_
  simp only [inWorld, Form.player, bind_eq, pure_eq, wp_bind, wp_ret, sample_bind, wp_draw, serve_bind, serve_ret]
  refine wp_mono _ fun keys => ENNReal.tsum_le_tsum fun z => mul_le_mul_right
    (ENNReal.tsum_le_tsum fun s => mul_le_mul_right ?_ _) _
  simp only [play, bind_eq, pure_eq, wp_bind, wp_ret, serve_bind, serve_ret, serve_serve]
  refine serve_le (Rel := fun (t : F.View U × List (F.List' × F.Salt)) v => v = t.1)
    (Bad := fun _ => False) (fun _ _ h => h.elim) ?_ _ (fun _ _ h => h.elim) ?_ _ _ rfl
  · rintro x ⟨v, log⟩ _ rfl g g' - hg
    cases x with
    | sign i m =>
      simp only [host, behind, bind_eq, pure_eq, wp_bind, wp_ret, inside_closed, serve_bind, serve_inside, serve_ret]
      exact wp_mono _ fun a => hg _ _ _ rfl
    | corrupt i => exact hg _ _ _ rfl
    | register l =>
      simp only [host, behind]
      split
      · exact hg _ _ _ rfl
      · simp only [bind_eq, pure_eq, sample_bind, serve_bind, serve_call, map_eq, serve_ret, draw_bind, ret_bind,
          wp_draw, wp_ret]
        exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right (hg _ _ _ rfl) _
  · rintro a ⟨v, log⟩ _ rfl
    refine ind_mono ?_
    rintro ⟨y, hy, ⟨-, hr, -⟩, -, hv⟩
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact ⟨x, hx, hr, hv⟩
theorem innerGame (R : Core U Y) : NoTable P aim users R := by
  intro M t e m L k hP hL hM hR hk
  have hp : ∀ (x : (Fin U → Γ.PK × Γ.SK) × P.Secret) z, Law.Plain (fun _ => true) (makes (Y := Y) (G := Empty)
      (RG := fun _ => Unit) P (aim (pub x.1)) x.2 z) 1 := by
    rintro _ (β | y) <;> exact ⟨rfl, one_pos, fun _ => trivial⟩
  have caps : (R.inside (refuting P aim users)).Caps (fun _ => true) 1 t e (m + L) :=
    around_caps hR hp (by rintro _ (β | y) <;> exact ⟨le_rfl, fun _ => trivial⟩)
      (fun _ => calls_bind (b := 0) (calls_inside _ _) fun _ _ => trivial) (fun _ _ _ => calls_inside _ _) fun _ _ => trivial
  refine ⟨fun good => (testing_light good L).caps hR.1 hR.2, caps, ?_⟩
  have key := keyed_mean (a := fun _ => true) (j := 1) k (all_eq ▸ caps :) (fun _ => rfl) (by rwa [mul_one])
    (fun x (_ : Unit) => x.elim) (fun x => x.elim) () () fun r => ind r.1
  simp only [closed_serve, wp_bind, wp_ret] at key
  rw [← (player_eq hL hM hR).2, player_refuted, chance_eq, key, refuting,
    tsum_congr fun g => congrArg _ (Same.wp' (around_via hL hM hR hp _
      (fun y => D.shift (aim (pub y.1)) fun β => P.make y.2 (g (.inl β))) (fun _ => Y.split.symm fun y => g (.inr y)) (by
        rintro y (β | z)
        · rw [hP.2]; rfl
        · exact congrArg Prog.ret (both_split _ (fun y => g (.inr y)) z).symm) ()) _), unif_two]
  simp only [inWorld, bind_eq, pure_eq, wp_bind, sample_bind, wp_draw, inside_closed, wp_ret, hP.1, tsum_map,
    Lazy.Proof.unif_prod, via_bind, via_inside, via_draw, via_ret, ← wp_tsum, Lazy.Proof.via_sample]
  refine congrArg _ (congrArg _ (funext fun keys => ?_))
  rw [tsum_rotate]
  refine tsum_congr fun c => congrArg _ ((unif_equiv Y.split.symm _).symm.trans (tsum_congr fun g => congrArg _
    (tsum_congr fun b => congrArg _ (congrArg _ (funext fun r => congrArg ind (propext (exists_congr fun y =>
      and_congr_right fun hy => ?_)))))))
  rw [(local_only hL _ _ _).1, (local_only hL _ _ _).2.2 _ _ _ (target_spec aim users hy).2.1.2.1]
  rfl

/-! ## The hash -/
section Programs
variable {C O W : Type} [Fintype C] [LinearOrder C] [Fintype O] [Inhabited O] [AddCommGroup O] [Fintype W] {K : ℕ}
  {A : Q → Type} {o : Q → Bool} {p : Program C O W K Q A α} {q d n t e m : ℕ}
theorem others_fix (g : C → O) {f : Prog (Q ⊕ C) (Two A fun _ => O) O} (h : f.Calls (·.isRight) 0) :
    fixSide (V := fun _ : C => O) g f = others f ∧ ∀ j, Law.Plain o (others f) j → Law.Plain (Sum.elim o fun _ => true) f j := by
  induction f with
  | ret a => exact ⟨rfl, fun _ _ => trivial⟩
  | draw μ k ih => exact ⟨congrArg (Prog.draw μ) (funext fun b => (ih b (h b)).1), fun _ u => u.elim⟩
  | ask x k ih => cases x with
    | inl x => exact ⟨congrArg (Prog.ask x) (funext fun r => (ih r (h.2 r)).1), fun _ u =>
        ⟨u.1, u.2.1, fun r => (ih r (h.2 r)).2 _ (u.2.2 r)⟩⟩
    | inr c => cases h.1
theorem hashed_shadow (g : C → O) (out : α → β) {ok} (hp : Spends ok p q d n t e) (ψ) :
    Same ((hashed g out p).shadow ψ) (out <$> fixSide (V := fun _ : C => O) g (p.shadow ψ)) := by
  induction p generalizing q d n t e ψ with
  | ret a => exact .refl _
  | draw μ k ih => exact .draw _ fun b hb => ih b (hp b hb) ψ
  | ask x k ih => rcases x with x | c; exacts [.ask _ fun r => ih r (hp.2 r) ψ, ih _ (hp.2 _) ψ]
  | act m op k ih => exact .draw _ fun i _ => ih i (hp.2 i) _
  | layer l f k ih =>
    rw [hashed]; rw [Spends] at hp
    split_ifs at hp ⊢ with hf
    · subst hf
      refine (same_one _ _ _).trans ?_
      have : ∀ x, fixSide (V := fun _ : C => O) g (query (Q := Q) (A := A) x) = .ret (g x) := fun _ => rfl
      have e := (fixSide_every (S := regs C O W K) (V := fun _ : C => O) g (query (Q := Q) (A := A))).trans
        ((congrArg every (funext this)).trans (every_ret (S := regs C O W K) g))
      simp only [Tree.shadow, bind_eq, fixSide_bind, e, ret_bind, adding_mulVec]
      exact ih hp.2.2 _
    · have e := (fixSide_every (S := regs C O W K) (V := fun _ : C => O) g f).trans
        (congrArg every (funext fun x => (others_fix (o := fun _ => true) g (hp.1 x).2).1))
      simp only [Tree.shadow, bind_eq, fixSide_bind, e, map_eq, bind_assoc']
      exact (Same.refl _).bind fun v => ih hp.2.2.2 _
theorem caps_spends (hp : Spends (Law.Plain o · 1) p q d n t e) (hc : Law.Calls (Sum.elim o fun _ => false) p.skel m) :
    p.Caps (Sum.elim o fun _ => true) (Law.Plain (Sum.elim o fun _ => true) · 1) (q + t) (d + e) (n + m) := by
  induction p generalizing q d n t e m with
  | ret a => trivial
  | draw μ k ih => exact fun b hb => ih b (hp b hb) (hc b hb)
  | ask x k ih =>
    have h₁ := hp.1; have h₂ := hc.1
    cases x <;> exact ⟨by simp at h₁ h₂ ⊢; omega, fun r => (ih r (hp.2 r) (hc.2 r)).mono (fun _ u => u) le_rfl le_rfl
      (by simp at h₁ h₂ ⊢; omega)⟩
  | act m op k ih => exact ⟨hp.1.trans (Extract.one_eq _ _), fun i => ih i (hp.2 i) (hc i (by simp))⟩
  | layer l f k ih =>
    rw [Spends] at hp
    split_ifs at hp with hf
    · subst hf
      exact ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, hp.1.trans (Nat.le_add_right _ _), hp.2.1.trans (Nat.le_add_right _ _),
        (ih hp.2.2 hc).mono (fun _ u => u) (by have := hp.1; omega) (by have := hp.2.1; omega) le_rfl⟩
    · exact ⟨fun x => (others_fix (fun _ => default) (hp.1 x).2).2 _ (hp.1 x).1, hp.2.1.trans (Nat.le_add_left _ _),
        hp.2.2.1.trans (Nat.le_add_left _ _), (ih hp.2.2.2 hc).mono (fun _ u => u) (by have := hp.2.1; omega)
          (by have := hp.2.2.1; omega) le_rfl⟩
theorem shadow_closing (fin : α → Prog (Q ⊕ C) (Two A fun _ => O) β) (p : Program C O W K Q A α) (ψ) :
    (closing fin p).shadow ψ = (p.shadow ψ).bind fin := by
  induction p generalizing ψ with
  | ret a => exact (Aggregate.Quantum.shadow_after _ _ _).trans (bind_ret _)
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext fun b => ih b ψ)
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b ψ)
  | act m op k ih => exact congrArg (Prog.draw _) (funext fun o => ih o _)
  | layer l f k ih => simp only [closing, Tree.shadow, bind_eq, bind_assoc', ih]
end Programs

variable [Inhabited Γ.Sig] [Fintype F.proof.In] [LinearOrder F.proof.In] [Inhabited F.proof.Out] [AddCommGroup F.proof.Out]
  {W : Type} [Fintype W] {K : ℕ} {B : Reader U Y W K} {b : Budget} {w₀ : F.proof.Wit}
theorem hashing_reads (h : B.Meets b) (k) : (B.hashing k w₀).Reads b.t b.e (b.m + b.L) b.L :=
  ⟨⟨h.1, fun pk _ _ => caps_hashed (V := F.proof.Out) _ _ (checked_spends h pk) (checked_calls h pk)⟩,
    fun pk _ _ => ends_hashed (V := F.proof.Out) _ (by exact fun _ u => u) (checked_ends h pk)⟩
theorem opened_caps (h : B.Meets b) : (B.opened w₀).Caps (Sum.elim Sum.isRight fun _ => true) 1 (b.q + b.t) (b.d + b.e)
    (b.n + b.c + (b.m + b.L)) ∧ ∀ pk, Ends (fun r => (Y.names r.1).length ≤ b.L) ((B.opened w₀).tree pk) :=
  ⟨⟨h.1, fun pk => caps_spends (spends_closing (c := 0) (fun _ => trivial) (checked_spends h pk))
    (calls_closing (L := 0) (fun _ _ => trivial) (checked_calls h pk) (ends_true _))⟩,
    fun pk => ends_closing (fun _ u => u) (checked_ends h pk)⟩
theorem opens (h : B.Meets b) {c : Around Y U I RG β} {a L} (hc : Light c Sum.isRight a (fun r => (Y.names r.1).length ≤ L) L)
    (k) (i) : Same (((B.hashing k w₀).inside c).shadow i) ((k.serves ((B.opened w₀).inside (beside _ c))).shadow i) := by
  refine Same.trans' (inside_same _ c (hashing_reads h k).1 hc.point i)
    (Same.trans' (run_same c (fun pk => ?_) i) (hc.serves (opened_caps h).1 k i))
  rw [shadow_serves]
  refine Same.draw k.ω fun κ _ => (hashed_shadow _ _ (checked_spends h pk) _).trans (.of_eq ?_)
  simp only [Reader.opened, Attacker.shadow, shadow_closing, fixSide_via, via_bind, map_eq, pure_eq, via_ret]
  rfl

theorem calls_up' {G Z α : Type} {RG : G → Type} {V : Z → Type} {a : G → Bool} {p : Prog G RG α} {k} (h : p.Calls a k) :
    (p.via fun x => call (R := Two RG V) (.inl x)).Calls (Sum.elim a fun _ => false) k := by
  induction p generalizing k with
  | ret a => trivial
  | draw μ f ih => exact fun b => ih b (h b)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem pseudo : Pseudo P aim users B b w₀ := by
  intro h N q d
  have eN : b.n + b.c + (b.m + b.L) + b.L = N := by simp only [N]; omega
  have o := opened_caps (w₀ := w₀) h
  refine ⟨fun u => ?_, fun good => ?_, hashing_reads h⟩
  · have f := forging_light (Y := Y) (P := P) (aim := aim) (users := users) u b.L
    have x₁ := f.beside.caps o.1 o.2
    rw [eN, right_eq] at x₁
    have x₂ : (openForger P aim users B w₀ u).Caps Sum.isRight 1 q d N :=
      right_eq ▸ (joined_light _).caps x₁ fun _ => ends_true _
    refine ⟨(euf_serves x₂).1, fun kf s hs => ?_, fun kh kc kf hh hc => ?_⟩
    · have a₀ : (B.opened w₀).Meets (Sum.elim (Sum.elim (· matches .sign ..) fun _ => false) fun _ => false) ⊤ q d (s + 0 + 0) :=
        ⟨h.1, fun pk => caps_of_skel ((o.1.2 pk).mono (fun _ _ => trivial) le_rfl le_rfl le_rfl)
          (calls_closing (fun _ _ => trivial) (calls_closing (fun y _ => law_calls (calls_mono
            (last_calls h _ 0 0 (fun _ => le_rfl) (fun _ => le_rfl) y) (by simp))) (hs pk) (ends_true _)) (ends_true _))⟩
      have a₁ := caps_inside (a := Sum.elim Sum.isLeft fun _ => false) (k := 1) (n := 0) (ok' := ⊤) _
        (beside (fun _ : F.proof.In => F.proof.Out) (forging P aim users u)) a₀ (fun _ => ends_true _)
        (fun _ => law_calls (calls_up' (calls_bind (b := 0) (calls_bind (b := 0) (calls_inside _ _) fun _ _ => trivial)
          fun _ => trivial))) (by
          rintro ((c | β | y) | x) s
          · refine law_calls (calls_up' (calls_mono (calls_bind (b := 0) (host_calls (o := (· matches .sign ..))
              (fun i m => ?_) (fun _ => by exact fun _ => trivial) c s.2) fun _ => trivial) (by simp)))
            dsimp only
            split_ifs
            exacts [⟨le_rfl, fun _ => trivial⟩, calls_mono (calls_inside _ _) (Nat.zero_le _)]
          all_goals exact ⟨le_rfl, fun _ => trivial⟩)
        (fun r s _ => law_calls (calls_up' (calls_mono (calls_bind (b := 0) (calls_look (c := 0)
          (by rintro (β | y) <;> exact ⟨le_rfl, fun _ => trivial⟩) _) fun _ => trivial) (by simp)))) fun _ _ _ => trivial
      have a₂ := caps_inside (a := Sum.isLeft) (k := 1) (n := 0) (ok' := ⊤) _ joined a₁ (fun _ => ends_true _)
        (fun _ => trivial) (by rintro ((x | z) | z) s <;> exact ⟨le_rfl, fun _ => trivial⟩) (fun _ _ _ => trivial)
        fun _ _ _ => trivial
      exact caps_serves (c' := Sum.isLeft) (ok := (Law.Plain Sum.isRight · 1)) kf
        ⟨h.1, fun pk => caps_of_skel (x₂.2 pk) (law_mono (a₂.2 pk).skel (by omega))⟩ (fun _ => rfl)
        fun g f hf => plain_side (fun _ _ => rfl) g hf (calls_left hf)
    · refine Eq.trans ?_ ((exchange (kc.pair kh) kf 1 _ _ N (by
        rw [mul_one]; exact (keys.2.2 _ _ _ _ _).1 kc kh hc hh)).2.2 Γ _ x₂).2
      rw [signing_run, signing_run, chance_eq, chance_eq]
      refine congrArg _ (Same.wp' (run_same _ (fun pk => Same.symm' (Same.trans' (pair_serves kc kh x₁ pk) ?_)) ()) _)
      rw [forger, shadow_serves _ kc, shadow_serves _ kc]
      exact Same.draw _ fun κ _ => Same.via' (Same.symm' (opens h f kh pk)) _
  · have f := testing_light (Y := Y) (P := P) (aim := aim) (users := users) good b.L
    have x₁ := f.beside.caps o.1 o.2
    rw [eN, ← all_eq] at x₁
    have x₂ : (openTester P aim users B w₀ good).Caps (fun _ => true) 1 q d N :=
      all_eq ▸ (joined_light _).caps x₁ fun _ => ends_true _
    refine ⟨x₂, fun kt => caps_serves kt (all_eq ▸ x₂ :) (fun _ => rfl) fun g f hf => Lifting.plain_fixSide g hf,
      fun kh ks kt hh hs => le_of_eq_of_le (gap_congr _ fun T => Same.wp' (Same.via' (Same.symm'
        (Same.trans' (pair_serves ks kh x₁ ()) ?_)) _) _) ((exchange (ks.pair kh) kt 1 _ _ N (by
          rw [mul_one]; exact (keys.2.2 _ _ _ _ _).1 ks kh hs hh)).2.1 _ _ _ _ P.make _ x₂)⟩
    rw [tester, shadow_serves _ ks, shadow_serves _ ks]
    exact Same.draw _ fun κ _ => Same.via' (Same.symm' (opens h f kh ())) _
theorem onFamilies : OnFamilies P B b w₀ := by
  intro ext ε addr narrow kf hP hL h hE hp hd hb hf
  obtain ⟨kh, wh⟩ : ∃ k : Keyed fun _ : F.proof.In => F.proof.Out, ∀ N, k.Wise N := ⟨⟨_, _, id⟩, fun _ => wise_whole _⟩
  obtain ⟨kc, wc⟩ : ∃ k : Keyed (Y.Coins P), ∀ N, k.Wise N := ⟨⟨_, _, id⟩, fun _ => wise_whole _⟩
  obtain ⟨k₀, w₀'⟩ : ∃ k : Keyed fun _ : Y.J => Y.Piece, ∀ N, k.Wise N := ⟨⟨_, _, id⟩, fun _ => wise_whole _⟩
  have bd (ks) (hs) := (((bounds (P := P) (B := B) (ks := ks) (kc := kc) (fun A => Lazy.gap P.make (A.shadow ()))
    ⟨hP, hL, h, hE, hs, wc _⟩ fun _ _ => le_rfl).2 addr hp).2 kh w₀ (wh _) hd).2 narrow hb hf
  have ps (u : Fin U) := pseudo (P := P) (aim := fun pk => addr (pk u)) (users := (· = u)) (w₀ := w₀) h
  exact ⟨fun ks hs => (bd ks hs).1.trans (add_le_add_right (Finset.sum_le_sum fun u _ => add_le_add_left
      (add_le_add_right (((ps u).1 u).2.2 kh kc kf (wh _) (wc _)).le _) _) _),
    fun kt => (bd k₀ (w₀' _)).2.trans (add_le_add_right (Finset.sum_le_sum fun u _ => add_le_add_left
      (add_le_add (((ps u).2.1 ⊤).2.2 kh k₀ kt (wh _) (w₀' _)) (((ps u).1 u).2.2 kh kc kf (wh _) (wc _)).le) _) _)⟩
end Aggregate.Quantum.Tables
