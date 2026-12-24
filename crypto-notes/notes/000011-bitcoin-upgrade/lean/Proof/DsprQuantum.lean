import Spec.Dspr
import Proof.Quantum.Hybrid
import Proof.Quantum.Plant
/-! The quantum bound of Appendix H. The three uses of Cauchy–Schwarz in Step 3 appear here as fixed weights. -/
open ENNReal Sylvanite Sylvanite.Quantum Sylvanite.Hidden Classical Upgrade.Run Upgrade.Plant
namespace Upgrade.Dspr.Q
variable {S T M Y : Type} (D : Finset M) {G : Reg (S × T × M)}

abbrev Wd (S T M Y : Type) := World (fun _ : S × T × M => Y) (Answer (T := T) (M := M) S Y) (State T M)

/-- Queries go to `O`, and requests to `H`. -/
noncomputable def world (O : State T M → S × T × M → Y) (H : S × T × M → Y) (P : S) :
    Wd S T M Y where
  O := O
  g c s := match c with
    | .query x => (O s x, s)
    | c => answer D H P c s

/-- The game of Step 1: first-stage queries go to `H`, and the rest to `H` with `F` under `P`. -/
noncomputable def split (H : S × T × M → Y) (P : S) (F : T × M → Y) :=
  world D (fun s => if s.revealed then row H P F else H) (row H P F) P

/-- A classical query is charged as a quantum one. -/
def cq (h : State T M → S × T × M → ℝ≥0∞) (s : State T M) : Call S T M → ℝ≥0∞
  | .query x => h s x
  | _ => 0

def claimed (j : T × M) (a : Option (T × M)) (s : State T M) : Prop := a = some j ∧ j ∈ s.targets

/-- Targets have distinct tweaks, which are recorded. -/
def Inv (s : State T M) : Prop := (∀ j ∈ s.targets, j.1 ∈ s.tweaks) ∧ ∀ j ∈ s.targets, ∀ i ∈ s.targets, j.1 = i.1 → j = i

variable {D} {O O' : State T M → S × T × M → Y} {H H' : S × T × M → Y} {P : S}

theorem inv_step (y s) (h : Inv s) : Inv ((world D O H P).g y s).2 := by
  cases y <;> simp only [world, answer]
  · exact h
  · split_ifs
    exacts [h, ⟨fun j m => List.mem_cons_of_mem _ (h.1 j m), h.2⟩]
  · split_ifs with c
    · exact h
    simp only [not_or] at c
    refine ⟨fun j m => ?_, fun j m i m' e => ?_⟩
    · rcases List.mem_cons.1 m with rfl | m
      exacts [List.mem_cons_self, List.mem_cons_of_mem _ (h.1 j m)]
    · rcases List.mem_cons.1 m with rfl | m <;> rcases List.mem_cons.1 m' with rfl | m'
      exacts [rfl, (c.2.1 (e.symm ▸ h.1 i m' :)).elim, (c.2.1 (e ▸ h.1 j m :)).elim, h.2 j m i m' e]
  · exact h

theorem rev_step (y s) (h : s.revealed = true) : ((world D O H P).g y s).2.revealed = true := by
  cases y <;> simp [world, answer, h]

/-- `j` can no longer become a target. -/
def Dead (j : T × M) (s : State T M) : Prop := (j.1 ∈ s.tweaks ∨ s.revealed) ∧ j ∉ s.targets

theorem dead_step (j y s) (h : Dead j s) : Dead j ((world D O H P).g y s).2 := by
  cases y <;> simp only [world, answer]
  · exact h
  · split_ifs
    exacts [h, ⟨h.1.imp_left (List.mem_cons_of_mem _), h.2⟩]
  · split_ifs with c
    · exact h
    simp only [not_or] at c
    refine ⟨h.1.imp_left (List.mem_cons_of_mem _), fun m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    exacts [h.1.elim c.2.1 c.1, h.2 m]
  · exact ⟨.inr rfl, h.2⟩

variable {A : QAttacker S T M Y G} {q : ℕ}

theorem hybrid_world (hA : A.Cost (weight 1 cost) q) {h : State T M → S × T × M → ℝ≥0∞}
    (hh : ∀ s x, O s x ≠ O' s x → 1 ≤ h s x) {u u' v v' : Option (T × M) → State T M → ℝ≥0∞} {C : ℝ≥0∞}
    (leaf : ∀ a s (x y : ℂ), u a s * ‖x‖ₑ ^ 2 + u' a s * ‖y‖ₑ ^ 2 ≤ v a s * ‖x‖ₑ ^ 2 + v' a s * ‖y‖ₑ ^ 2 + C * ‖x - y‖ₑ ^ 2)
    (s ψ) : fin (world D O H P) u A s ψ + fin (world D O' H P) u' A s ψ ≤
      fin (world D O H P) v A s ψ + fin (world D O' H P) v' A s ψ + C * (4 * q * hits (world D O' H P) h (cq h) A s ψ) :=
  hybrid hh (fun s y e => by
    cases y with
    | query x => exact ⟨hh s x fun k => e (by simp only [world, k]), le_rfl⟩
    | _ => exact (e rfl).elim) leaf hA s ψ

theorem hits_tsum (X : Wd S T M Y) {ι : Type} (c : ι → ℝ≥0∞)
    (h : ι → State T M → S × T × M → ℝ≥0∞) {g : State T M → S × T × M → ℝ≥0∞} (I : State T M → Prop)
    (hI : ∀ y s, I s → I (X.g y s).2) (le : ∀ s x, I s → ∑' i, c i * h i s x ≤ g s x) {s} (hs : I s) (ψ) :
    ∑' i, c i * hits X (h i) (cq (h i)) A s ψ ≤ hits X g (cq g) A s ψ := by
  rw [← tot_tsum]
  exact tot_mono I hI (by simp) le (fun s y k => by cases y <;> simp [cq, le _ _ k]) A hs ψ

variable [Fintype S] [Fintype T] [Fintype M] [Fintype Y] [Nonempty S] [Nonempty Y]

variable (D) in
/-- Claims of targets that are lone in `F` (`b = True`), or not. -/
noncomputable def score (b : Prop) (F : T × M → Y) (a : Option (T × M)) (s : State T M) : ℝ≥0∞ :=
  ∑ j, ind (Miss D j (F j) F ↔ b) * ind (claimed j a s)

omit [Fintype S] [Fintype Y] [Nonempty S] [Nonempty Y] in
theorem score_eq (b : Prop) (F : T × M → Y) (a s) :
    score D b F a s = ind (∃ j, claimed j a s ∧ (Miss D j (F j) F ↔ b)) := by
  cases a with
  | none => simp [score, claimed, ind]
  | some i =>
    rw [score, Finset.sum_eq_single i (fun j _ e => by simp [claimed, ind, e.symm]) (by simp)]
    by_cases c : i ∈ s.targets <;> simp [claimed, ind, c, and_assoc, -Prod.exists]

omit [Fintype S] [Fintype Y] [Nonempty S] [Nonempty Y] in
/-- Step 1 for fixed tables. -/
theorem step1 (hA : A.Cost (weight 1 cost) q) (F : T × M → Y) (ψ) :
    63 * fin (world D (fun _ => row H P F) (row H P F) P) (score D True F) A {} ψ
      + 56 * fin (split D H P F) (score D False F) A {} ψ ≤
    63 * fin (world D (fun _ => row H P F) (row H P F) P) (score D False F) A {} ψ
      + 72 * fin (split D H P F) (score D True F) A {} ψ
      + 504 * (4 * q * hits (split D H P F) (fun s x => ind (¬ s.revealed) * ind (x.1 = P))
          (cq fun s x => ind (¬ s.revealed) * ind (x.1 = P)) A {} ψ) := by
  simp only [← fin_mul]
  refine hybrid_world hA (fun s x e => ?_) (fun a s x y => ?_) _ _
  · by_cases r : s.revealed <;> by_cases p : x.1 = P <;> simp_all [ind, row]
  · have a1 := weighted 63 72 504 (by norm_num) (by norm_num) x y
    have a2 := weighted 56 63 504 (by norm_num) (by norm_num) y x
    rw [enorm_sub_rev] at a2
    simp only [score_eq]
    by_cases r : ∃ j, claimed j a s ∧ (Miss D j (F j) F ↔ True) <;>
      by_cases w : ∃ j, claimed j a s ∧ (Miss D j (F j) F ↔ False)
    · obtain ⟨i, ⟨e, _⟩, l⟩ := r; obtain ⟨j, ⟨e', _⟩, l'⟩ := w
      obtain rfl : i = j := Option.some.inj (e.symm.trans e')
      exact (l'.1 (l.2 trivial)).elim
    · rw [ind_pos r, ind_neg w]; simpa using a1
    · rw [ind_pos w, ind_neg r]; simpa using a2
    · rw [ind_neg w, ind_neg r]; simp

omit [Fintype T] [Fintype M] [Fintype Y] [Nonempty Y] in
/-- First-stage queries rarely meet the seed. -/
theorem seed_hidden (F : T × M → Y) (ψ) :
    (avg fun P => hits (split D H P F) (fun s x => ind (¬ s.revealed) * ind (x.1 = P))
      (cq fun s x => ind (¬ s.revealed) * ind (x.1 = P)) A {} ψ) ≤ (Fintype.card S : ℝ≥0∞)⁻¹ *
    avg fun P => hits (split D H P F) (fun s _ => ind (¬ s.revealed)) (cq fun s _ => ind (¬ s.revealed)) A {} ψ := by
  obtain ⟨P₀⟩ := ‹Nonempty S›
  have c : ∀ P (h : State T M → S × T × M → ℝ≥0∞), (∀ s x, s.revealed = true → h s x = 0) →
      hits (split D H P F) h (cq h) A {} ψ = hits (split D H P₀ F) h (cq h) A {} ψ := fun P h z =>
    tot_congr (fun _ => True) (·.revealed = true) (by simp) rev_step rev_step (by simp) z
      (fun s y r => by cases y <;> simp [cq, z _ _ r]) (fun s _ r => by simp [split, world, r])
      (fun y s _ r => by cases y <;> simp [split, world, answer, r]) A trivial ψ
  rw [avg, ex_congr _ fun P _ => c P _ (by simp +contextual [ind]), avg,
    ex_congr _ fun P _ => c P _ (by simp +contextual [ind]), ex_const, ← tot_mul]
  refine (hits_tsum _ _ (fun P s x => ind (¬ s.revealed) * ind (x.1 = P))
    (g := fun s _ => (Fintype.card S : ℝ≥0∞)⁻¹ * ind (¬ s.revealed)) (fun _ => True) (by simp)
    (fun s x _ => ?_) trivial ψ).trans (tot_mono' (by simp) (by simp) (fun s y => by cases y <;> simp [cq]) ..)
  exact ((ex_const_mul ..).trans (by rw [← avg, avg_eq_le, mul_comm])).le

omit [Fintype S] [Fintype T] [Fintype M] [Fintype Y] [Nonempty S] [Nonempty Y] in
/-- Step 2 for fixed tables and one target. -/
theorem planted (hA : A.Cost (weight 1 cost) q) (j : T × M) (F F' : T × M → Y) (l : Miss D j (F j) F) (ψ) :
    let h := fun (s : State T M) (x : S × T × M) => ind (s.revealed ∧ j ∈ s.targets ∧ x.2.1 = j.1) * ind (F j = F' x.2)
    216 * fin (split D H P F) (fun a s => ind (claimed j a s)) A {} ψ ≤
      280 * fin (split D H P (plant D j F F')) (fun a s => ind (claimed j a s)) A {} ψ
        + 945 * (4 * q * hits (split D H P F) h (cq h) A {} ψ) := by
  intro h
  have e : fin (split D H P (plant D j F F')) (fun a s => ind (claimed j a s)) A {} ψ = fin (world D (fun s => if s.revealed then
      (if j ∈ s.targets then row H P (plant D j F F') else row H P F) else H) (row H P F) P) (fun a s => ind (claimed j a s)) A {} ψ :=
    tot_congr Inv (Dead j) inv_step (dead_step j) (dead_step j) (fun a s d => ind_neg fun c => d.2 c.2) (by simp) (by simp)
      (fun s _ d => by
        by_cases r : s.revealed = true
        · have : j ∈ s.targets := by_contra fun k => d ⟨.inr r, k⟩
          simp [world, r, this]
        · simp [world, r])
      (fun y s i d => by
        cases y with
        | query x =>
          by_cases r : s.revealed = true
          · have : j ∈ s.targets := by_contra fun k => d ⟨.inr r, k⟩
            simp [world, r, this]
          · simp [world, r]
        | reveal => exact .inl rfl
        | request t m =>
          simp only [world, answer, row_at]
          split_ifs with c
          · exact .inl rfl
          by_cases k : plant D j F F' (t, m) = F (t, m)
          · exact .inl (by rw [k])
          obtain ⟨rfl, -⟩ := plant_ne D j k
          exact .inr (and_self_iff.2 ⟨.inl List.mem_cons_self, fun a => c (.inr ⟨_, a⟩)⟩)
        | target t m =>
          simp only [world, answer, row_at]
          split_ifs with c
          · exact .inl rfl
          by_cases k : plant D j F F' (t, m) = F (t, m)
          · exact .inl (by rw [k])
          obtain ⟨rfl, ne, -⟩ := plant_ne D j k
          refine .inr (and_self_iff.2 ⟨.inl List.mem_cons_self, fun a => ?_⟩)
          rcases List.mem_cons.1 a with a | a
          exacts [ne (congrArg Prod.snd a).symm, c (.inr (.inl (i.1 j a)))])
      A ⟨by simp, by simp⟩ ψ
  rw [e, ← fin_mul, ← fin_mul]
  have := hybrid_world (D := D) (H := row H P F) (P := P) (O := fun s => if s.revealed then
      (if j ∈ s.targets then row H P (plant D j F F') else row H P F) else H)
    (O' := fun s => if s.revealed then row H P F else H) hA (h := h) (fun s x e => by
      by_cases r : s.revealed = true <;> by_cases t : j ∈ s.targets <;> by_cases p : x.1 = P <;>
        simp only [r, t, p, row, ite_true, ite_false, ne_eq, not_true, Bool.false_eq_true] at e
      have := plant_ne D j e
      simp [h, ind, r, t, this.1, this.2.2 l])
    (u := 0) (v' := 0) (u' := fun a s => 216 * ind (claimed j a s)) (v := fun a s => 280 * ind (claimed j a s)) (C := 945)
    (fun a s x y => by
      have := weighted 216 280 945 (by norm_num) (by norm_num) y x
      rw [enorm_sub_rev] at this
      by_cases c : claimed j a s
      · simpa [ind_pos c] using this
      · simp [ind_neg c]) {} ψ
  rwa [fin_zero, fin_zero, zero_add, add_zero] at this

omit [Fintype S] [Nonempty S] in
/-- Step 2. -/
theorem step2 (hA : A.Cost (weight 1 cost) q) (hN : 32 ≤ Fintype.card Y) (hD : Fintype.card Y ≤ D.card) (ψ) :
    1080 * (avg fun F => fin (split D H P F) (score D True F) A {} ψ) ≤
      840 * (avg fun F => fin (split D H P F) (score D False F) A {} ψ) + 7560 * (4 * q * ((Fintype.card Y : ℝ≥0∞)⁻¹ *
        avg fun F => hits (split D H P F) (fun s _ => ind s.revealed) (cq fun s _ => ind s.revealed) A {} ψ)) := by
  have sc : ∀ b, (avg fun F => fin (split D H P F) (score D b F) A {} ψ) = ∑ j, avg fun F =>
      ind (Miss D j (F j) F ↔ b) * fin (split D H P F) (fun a s => ind (claimed j a s)) A {} ψ := fun b => by
    simp only [avg_eq, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun F _ => ?_)
    simp only [← fin_mul]
    exact fin_sum ..
  simp only [sc, iff_true, iff_false, Finset.mul_sum]
  refine (Finset.sum_le_sum fun j _ => le_of_eq_of_le (by norm_num)
    (odds D j hN hD _ _ fun F F' l => planted (H := H) (P := P) hA j F F' l ψ)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum (a := 8 * 945)]
  refine add_le_add (by norm_num) (mul_le_mul' (by norm_num) ?_)
  simp only [ex_const_mul, ← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  rw [← ex_const_mul]
  simp only [avg_eq (α := T × M → Y) fun F => avg _, ← Finset.mul_sum]
  rw [Finset.sum_comm, ← avg_eq]
  refine ex_mono _ fun F _ => ?_
  rw [← tot_mul]
  have := hits_tsum (A := A) (split D H P F) (fun i : (T × M) × (T × M → Y) => PMF.uniformOfFintype (T × M → Y) i.2)
    (fun i s x => ind (s.revealed ∧ i.1 ∈ s.targets ∧ x.2.1 = i.1.1) * ind (F i.1 = i.2 x.2))
    (g := fun s _ => (Fintype.card Y : ℝ≥0∞)⁻¹ * ind s.revealed) Inv inv_step (fun s x i => by
      rw [ENNReal.tsum_prod', tsum_fintype]
      have : ∀ j : T × M, (avg fun F' : T × M → Y => ind (s.revealed ∧ j ∈ s.targets ∧ x.2.1 = j.1) * ind (F j = F' x.2))
          = (Fintype.card Y : ℝ≥0∞)⁻¹ * ind (s.revealed ∧ j ∈ s.targets ∧ x.2.1 = j.1) := fun j => by
        rw [avg, ex_const_mul, ← avg, avg_apply x.2 fun y => ind (F j = y), avg_eq_le, mul_comm]
      refine (Finset.sum_congr rfl fun j _ => this j).trans_le ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_right ?_ _
      by_cases c : ∃ j : T × M, s.revealed ∧ j ∈ s.targets ∧ x.2.1 = j.1
      · obtain ⟨j, c⟩ := c
        rw [Finset.sum_eq_single j (fun k _ e => ind_neg fun c' => e (i.2 _ c'.2.1 _ c.2.1 (c'.2.2.symm.trans c.2.2))) (by simp),
          ind_pos c, ind_pos c.1]
      · rw [Finset.sum_eq_zero fun j _ => ind_neg fun k => c ⟨j, k⟩]; exact zero_le) (s := {}) ⟨by simp, by simp⟩ ψ
  rw [ENNReal.tsum_prod', tsum_fintype] at this
  exact this.trans (tot_mono' (by simp) (by simp) (fun s y => by cases y <;> simp [cq]) ..)

theorem game_eq (b : Bool) : game D A.den (some b) = avg fun P => avg fun H => avg fun F =>
    fin (world D (fun _ => row H P F) (row H P F) P) (score D b F) A {} G.init.1 := by
  have : game D A.den (some b) = avg fun H : S × T × M → Y => avg fun P : S =>
      fin (world D (fun _ => H) H P) (score D b fun x => H (P, x)) A {} G.init.1 := by
    rw [apply_eq]
    simp only [game, bind, pure, ex_bind, ex_pure]
    refine ex_congr _ fun H _ => ex_congr _ fun P _ => ?_
    have g : (world D (fun _ => H) H P).g = answer D H P := by funext c s; cases c <;> rfl
    rw [← ex_den_eq (fun x => Comp.ask (R := Answer S Y) (.query x)) (fun _ _ => by simp [world]), g]
    refine ex_congr _ fun ⟨a, s⟩ _ => ?_
    rw [score_eq]; congr 1
    cases a with
    | none => simp [claimed]
    | some j =>
      have : Lone D H P j.1 j.2 ↔ Miss D j (H (P, j)) fun x => H (P, x) := forall₂_congr fun _ _ => not_imp_not.symm
      by_cases c : j ∈ s.targets <;> cases b <;> simp [claimed, c, this, and_assoc, -Prod.exists]
  rw [this, avg, ex_comm]
  refine ex_congr _ fun P _ => ?_
  rw [← avg, ← avg_row P]; simp only [row_at]

/-- Step 3. -/
theorem combine {R W R' W' z q q₁ q₂ n : ℝ≥0∞} (s1 : 63 * R + 56 * W' ≤ 63 * W + 72 * R' + 504 * (4 * q * z))
    (s2 : 1080 * R' ≤ 840 * W' + 7560 * (4 * q * (n * q₂))) (h1 : z ≤ n * q₁) (hq : q₁ + q₂ ≤ q) (fW : W' ≤ 1) :
    R ≤ W + 32 * q ^ 2 * n := by
  replace s1 : 63 * R + 56 * W' ≤ 63 * W + 72 * R' + 504 * (4 * q * (n * q₁)) := s1.trans (by gcongr)
  have : 945 * R + 840 * W' ≤ 945 * (W + 32 * q ^ 2 * n) + 840 * W' :=
    calc _ = 15 * (63 * R + 56 * W') := by ring
      _ ≤ 15 * (63 * W + 72 * R' + 504 * (4 * q * (n * q₁))) := by gcongr
      _ = 945 * W + 1080 * R' + 7560 * (4 * q * (n * q₁)) := by ring
      _ ≤ 945 * W + (840 * W' + 7560 * (4 * q * (n * q₂))) + 7560 * (4 * q * (n * q₁)) := by gcongr
      _ = 945 * (W + 32 * q * (q₁ + q₂) * n) + 840 * W' := by ring
      _ ≤ 945 * (W + 32 * q * q * n) + 840 * W' := by gcongr
      _ = _ := by ring
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1
    (ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top (by simp) (fW.trans_lt one_lt_top).ne) this)

theorem bound (hA : A.Cost (weight 1 cost) q) (hN : 32 ≤ Fintype.card Y) (hS : Fintype.card Y ≤ Fintype.card S)
    (hD : Fintype.card Y ≤ D.card) :
    game D A.den (some true) ≤ game D A.den (some false) + 32 * q ^ 2 * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  rw [game_eq, game_eq]
  set ψ := G.init.1
  let E := fun f : S → (S × T × M → Y) → (T × M → Y) → ℝ≥0∞ => avg fun P => avg fun H => avg fun F => f P H F
  let n := (Fintype.card Y : ℝ≥0∞)⁻¹
  let W' := E fun P H F => fin (split D H P F) (score D False F) A {} ψ
  let q₁ := E fun P H F => hits (split D H P F) (fun s _ => ind (¬ s.revealed)) (cq fun s _ => ind (¬ s.revealed)) A {} ψ
  let q₂ := E fun P H F => hits (split D H P F) (fun s _ => ind s.revealed) (cq fun s _ => ind s.revealed) A {} ψ
  have comm : ∀ f, E f = avg fun H => avg fun F => avg fun P => f P H F := fun f => by
    simp only [E]; rw [avg, ex_comm]; exact ex_congr _ fun H _ => ex_comm ..
  have s1 := ex_mono (PMF.uniformOfFintype S) fun P _ => ex_mono (PMF.uniformOfFintype (S × T × M → Y)) fun H _ =>
    ex_mono (PMF.uniformOfFintype (T × M → Y)) fun F _ => step1 (D := D) (H := H) (P := P) hA F ψ
  have s2 := ex_mono (PMF.uniformOfFintype S) fun P _ => ex_mono (PMF.uniformOfFintype (S × T × M → Y)) fun H _ =>
    step2 (D := D) (H := H) (P := P) hA hN hD ψ
  simp only [ex_add, ex_const_mul] at s1 s2
  have h1 : (E fun P H F => hits (split D H P F) (fun s x => ind (¬ s.revealed) * ind (x.1 = P))
      (cq fun s x => ind (¬ s.revealed) * ind (x.1 = P)) A {} ψ) ≤ n * q₁ := by
    simp only [q₁, comm, ← ex_const_mul]
    refine ex_mono _ fun H _ => ex_mono _ fun F _ => (seed_hidden F ψ).trans ?_
    rw [ex_const_mul]
    exact mul_le_mul_left (ENNReal.inv_le_inv.2 (by exact_mod_cast hS)) _
  have hq : q₁ + q₂ ≤ q := by
    simp only [q₁, q₂, E, ← ex_add, ← tot_add]
    refine ex_le_of_le _ fun P _ => ex_le_of_le _ fun H _ => ex_le_of_le _ fun F _ => ?_
    refine (tot_le (a := 0) (b := 1) (by simp) (fun s _ => ((add_comm _ _).trans (ind_add _)).le)
      (fun s y => ?_) hA _ _).trans (by simp [ψ, Ket.nsq_eq])
    cases y <;> simp only [cq, cost, add_zero, zero_le, Nat.cast_one, mul_one]
    exact ((add_comm _ _).trans (ind_add _)).le
  have fW : W' ≤ 1 := ex_le_of_le _ fun P _ => ex_le_of_le _ fun H _ => ex_le_of_le _ fun F _ =>
    (fin_le (a := 1) (fun a s => by rw [score_eq]; exact ind_le _) ..).trans (by simp [ψ, Ket.nsq_eq])
  simp only [Bool.false_eq_true, eq_self]
  exact combine s1 s2 h1 hq fW

theorem real_le {a b : ℝ≥0∞} (hb : b ≠ ⊤) {c q N : ℕ} (hN : 0 < N) (h : a ≤ b + c * q ^ 2 * (N : ℝ≥0∞)⁻¹) :
    a.toReal - b.toReal ≤ c * q ^ 2 / N := by
  have f : (c : ℝ≥0∞) * q ^ 2 * (N : ℝ≥0∞)⁻¹ ≠ ⊤ := by finiteness
  have := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_add hb f] at this
  simp only [toReal_mul, toReal_pow, toReal_inv, toReal_natCast] at this
  rw [div_eq_mul_inv]; linarith

theorem quantum (hA : A.Cost (weight 1 cost) q) (hN : 32 ≤ Fintype.card Y) (hS : Fintype.card Y ≤ Fintype.card S)
    (hD : Fintype.card Y ≤ D.card) : right D A.den - wrong D A.den ≤ 32 * q ^ 2 / Fintype.card Y :=
  real_le (c := 32) (PMF.apply_ne_top _ _) Fintype.card_pos (bound hA hN hS hD)

end Upgrade.Dspr.Q
