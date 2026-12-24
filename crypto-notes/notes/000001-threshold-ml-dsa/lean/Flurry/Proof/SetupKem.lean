import Flurry.Proof.SetupOnce
import Flurry.Proof.SetupPair
import Common.Tools.Law
/-! # Each honest pair's key is replaced by a uniform one, at the cost of IND-CCA of the KEM -/
noncomputable section
open Common
namespace Flurry.Setup
open Classical Finset Function Strong
open scoped ENNReal
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {w : ℕ} {α : Type}
  {g : Ora G} {a : Rho × Mat} {E E' : Steps G I K Unit} {x : Party G × Party G} {c : K.CT}

/-! ## The challenge ciphertext is never decapsulated -/
abbrev State (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) :=
  Desk G I K × (Mem G × Secrets G) × Unit
/-- Equal states, in which the pair x holds the ciphertext c once the list is fixed. -/
def Holds (x : Party G × Party G) (c : K.CT) (s t : State G I K) : Prop :=
  s = t ∧ (s.1.h ≠ none → (s.1.sent x.1 x.2).map (·.1) = some c)
abbrev Alike (g : Ora G) (a : Rho × Mat) (E E' : Steps G I K Unit) (x : Party G × Party G) (c : K.CT)
    (p : Act (Desk G I K) (Below G I K) α) :=
  Both (lowK g a E) (lowK g a E') (Holds x c) p p (fun b b' s t => Holds x c s t ∧ b = b') (Holds x c)
theorem alike_up {c : K.CT} {p : Prog _ (Below G I K) α} (h : ∀ s, Flurry.run (lowK g a E') p s = Flurry.run (lowK g a E) p s) :
    Alike g a E E' x c (up p) := .up fun s t r => by
  obtain ⟨rfl, r⟩ := r
  exact ⟨Flurry.run (lowK g a E) p s.2, id, id, (PMF.map_id _).symm, (h _).trans (PMF.map_id _).symm, fun _ _ => ⟨⟨rfl, r⟩, rfl⟩⟩
theorem alike_below {c : K.CT} (y : Call G) : Alike (I := I) g a E E' x c (below y) :=
  (alike_up fun _ => by rw [run_call, run_call]; rfl).bind fun b _ => .fact (by rintro rfl; exact .last b fun _ _ h => h)
variable (same : ∀ y, (∀ n i, y ≠ .decaps n i x.2 c) → E' y = E y)
include same
theorem alike_ext {y : Ext G K} (h : ∀ n i, y ≠ .decaps n i x.2 c) : Alike g a E E' x c (ext y) :=
  alike_up fun _ => by rw [run_call, run_call, lowK, lowK, same y h]
theorem alike_signs (i m) : Alike g a E E' x c (signs i m) :=
  Both.bind (Mid := fun _ _ => Holds x c) (.modify (by rintro s _ ⟨rfl, h⟩; exact ⟨rfl, h⟩)) fun _ _ => alike_ext same (by simp)
omit same in
theorem alike_tests {n : ℕ} {p : Fin n → Prop} [DecidablePred p] (i : Fin n → Party G) (m : Fin n → Bytes) (s : Fin n → I.Sig) :
    let q := each n fun j => if p j then passes (i j) (m j) (s j) else pure ()
    Both (lowK g a E) (lowK g a E') (Holds x c) q q (fun _ _ => Holds x c) (Holds x c) := by
  refine (Both.each (E := fun _ _ _ => True) fun j => .ite _ (fun _ => ?_) fun _ => .pure fun _ _ h => ⟨h, trivial⟩).post
    fun _ _ _ _ h => h.1
  unfold passes
  refine .get fun s t h => .pre (Pre' := Holds x c) ?_ fun _ _ h => h.1
  obtain ⟨rfl, -⟩ := h
  exact (alike_up fun _ => by rw [run_askH, run_askH]).bind fun _ _ => .fact fun e => .test (by rw [e]) (fun _ _ h => h)
    fun _ => .modify (by rintro s _ ⟨rfl, h⟩; exact ⟨⟨rfl, h⟩, trivial⟩)
variable (S : Strings G K) (ek own) (hx : x ∈ pairs G) (made : ∀ n k t, ∃ b, E (.encaps n x.1 x.2 k) t = .pure ((c, b), t))
include hx made
theorem alike_host (y : Move G I K) : Alike g a E E' x c (host S True ek own y) := by
  obtain ⟨-, lt, h1, h2⟩ := mem_filter.1 hx
  cases y <;> dsimp only [host] <;> refine .get fun s t r => .pre (Pre' := Holds x c) ?_ fun _ _ h => h.1 <;>
    obtain ⟨rfl, r⟩ := r
  case core y => exact .test .rfl (fun _ _ h => h) fun _ => alike_below y
  case list h vk' ek' =>
    refine .test .rfl (fun _ _ h => h) fun _ => Both.bind (Both.each
      (E := fun i v v' => ∀ j, v j = v' j ∧ ((i, j) = x → (v j).map (·.1.1) = some c)) fun i => .each
      (E := fun j (y y' : Option ((K.CT × PairKey) × Option I.Sig)) => y = y' ∧ ((i, j) = x → y.map (·.1.1) = some c)) fun j => .ite _ (fun _ => ?_) fun n => .pure fun _ _ h => ⟨h, rfl, fun e => (n (by subst e; exact ⟨h1, lt⟩)).elim⟩)
      fun out out' => .fact fun e => ?_
    · refine Both.bind (Mid := fun b b' s t => Holds x c s t ∧ b = b' ∧ ((i, j) = x → b.1 = c)) ?_ fun _ _ => .fact ?_
      · by_cases e : (i, j) = x
        · subst e
          obtain ⟨b, made⟩ := made h (if j ∈ G.C then ek' j else ek j) ()
          refine .up fun s t r => ⟨.pure (), fun _ => ((c, b), s.2), fun _ => ((c, b), t.2), ?_, ?_, fun _ _ => ⟨r, rfl, fun _ => rfl⟩⟩
          · rw [run_call, lowK, made, PMF.pure_map, PMF.pure_map]
          · rw [run_call, lowK, same _ (by simp), made, PMF.pure_map, PMF.pure_map]
        · exact (alike_ext same (by simp)).post fun _ _ _ _ h => ⟨h.1, h.2, fun u => (e u).elim⟩
      · rintro ⟨rfl, e⟩
        exact (alike_signs same ..).bind fun _ _ => .fact fun u => .pure fun _ _ h => ⟨h, by rw [u], fun v => congrArg some (e v)⟩
    · obtain rfl : out = out' := funext fun i => funext fun j => (e i j).1
      refine Both.bind (Mid := fun _ _ => Holds x c) (.modify ?_) fun _ _ => .pure fun _ _ h => ⟨h, rfl⟩
      rintro s _ ⟨rfl, -⟩
      exact ⟨rfl, fun _ => by simpa only [Option.map_map, comp_def] using (e x.1 x.2).2 rfl⟩
  case join j ct =>
    refine .need _ (fun _ _ h => h) fun h eh => .test .rfl (fun _ _ h => h) fun ⟨_, _, inj⟩ => (alike_tests ..).bind fun _ _ =>
      .test .rfl (fun _ _ h => h) fun ok => Both.bind (Both.each (E := fun _ v v' => v = v') fun i =>
        .ite _ (fun _ => .pure fun _ _ h => ⟨h, rfl⟩) fun n1 => .ite _ (fun _ => .pure fun _ _ h => ⟨h, rfl⟩) fun n2 =>
        .ite _ (fun _ => .pure fun _ _ h => ⟨h, rfl⟩) fun p => alike_ext same fun _ _ e => ?_) fun row row' => .fact fun e => ?_
    · obtain ⟨-, -, e1, e2⟩ := Ext.decaps.inj e
      subst e1
      have := (ok trivial x.1 lt h1).symm.trans (r (by simp [eh]))
      have := inj (lt_of_le_of_ne (not_lt.1 n2) n1) lt (e2.trans (Option.some.inj this).symm)
      exact p ⟨trivial, this ▸ h1⟩
    · obtain rfl : row = row' := funext e
      exact (alike_below _).bind fun _ _ => .fact fun _ => .modify (by rintro s _ ⟨rfl, h⟩; exact ⟨⟨rfl, h⟩, rfl⟩)
  case vouch κ =>
    exact .need _ (fun _ _ h => h) fun _ _ => (alike_below _).bind fun _ _ => .fact fun _ => (alike_below _).bind fun _ _ =>
      .fact (by rintro rfl; exact .need _ (fun _ _ h => h) fun _ _ => alike_signs same ..)
  case other i m => exact .test .rfl (fun _ _ h => h) fun _ => alike_signs same ..
omit same hx made in
/-- The probability of a win of the strict game at fixed oracles and keys. -/
def value (g : Ora G) (𝒜 : Adversary G I K w) (vk : Party G → I.PK) (E : Steps G I K Unit) : ℝ≥0∞ :=
  mean (unif (Rho × Mat)) fun a => worth (lowK g a E) (fun y s => ind (Beyond y.1 (allBy g.h a.1 a.2 y.1) s.1.1))
    (front S True ek own vk 𝒜 a) (first, ())
theorem value_le (𝒜 : Adversary G I K w) (vk) : value S ek own g 𝒜 vk E ≤ value S ek own g 𝒜 vk E' := by
  refine mean_mono _ fun a _ => ?_
  rw [worth_front, worth_front]
  refine worth_le_of_rel (Holds x c) (fun o s t r => Both.out (Post := fun _ _ => Holds x c) (Fail := Holds x c) ?_ s t r _ _
    (by rintro _ _ _ _ ⟨rfl, -⟩; exact le_rfl) (by rintro _ _ ⟨rfl, -⟩; exact le_rfl)) (fun y s t F F' r hF => ?_) _ _ _
    ⟨rfl, fun h => (h rfl).elim⟩
  · unfold certified
    refine .get fun s t r => .pre (Pre' := Holds x c) ?_ fun _ _ h => h.1
    obtain ⟨rfl, -⟩ := r
    exact .need _ (fun _ _ h => h) fun _ _ => .test .rfl (fun _ _ h => h) fun _ => (alike_tests ..).bind fun _ _ =>
      .pure fun _ _ h => h
  · simp only [served, mean_map]
    exact (alike_host same S ek own hx made y).1 s t r _ _ (fun _ _ _ _ h => h.2 ▸ hF _ _ _ h.1) fun _ _ h => hF _ _ _ h
omit same made

/-! ## The challenge, drawn at the list -/
theorem value_ahead {γ : Type} {l : PMF γ} {Ec : γ → Steps G I K Unit} (𝒜 : Adversary G I K w) (vk)
    (off : ∀ c y, (∀ n k, y ≠ .encaps n x.1 x.2 k) → Ec c y = E y)
    (hit : ∀ n F, mean l (fun c => mean (Ec c (.encaps n x.1 x.2 (ek x.2)) ()) F) = mean (E (.encaps n x.1 x.2 (ek x.2)) ()) F) :
    mean l (fun c => value S ek own g 𝒜 vk (Ec c)) = value S ek own g 𝒜 vk E := by
  obtain ⟨-, -, -, h2⟩ := mem_filter.1 hx
  unfold value
  rw [mean_comm]
  refine congrArg _ (funext fun a => (worth_ahead (mark := fun z => ∃ n k, z = .inr (.encaps n x.1 x.2 k))
    (bad := fun z => ∃ n, ∃ k ≠ ek x.2, z = .inr (.encaps n x.1 x.2 k)) _ ?_ ?_ _).2 _
    (calls_front (fun z h => ?_) S True ek own (fun _ ek' => ?_) ..) (calls_front (fun z h => ?_) S True ek own (fun _ ek' => ?_) ..))
  · rintro c (y | y) s h; exacts [rfl, by rw [lowK, lowK, off c y fun n k e => by simp [e] at h]]
  · intro z s F h b
    obtain ⟨n, k, rfl⟩ := of_decide_eq_true h
    obtain rfl : k = ek x.2 := by simpa using b
    simp only [lowK, mean_map]; exact hit _ _
  · obtain ⟨n, k, e⟩ := of_decide_eq_true h; exact ⟨n, _, _, k, e⟩
  · rw [sum_eq_single x.1 (fun i _ n => sum_eq_zero fun j _ => by simp [n]) (by simp),
      sum_eq_single x.2 (fun j _ n => by simp [n]) (by simp)]
    exact Bool.toNat_le _
  · obtain ⟨n, k, -, e⟩ := of_decide_eq_true h; exact ⟨n, _, _, k, e⟩
  · refine (sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_).le
    rw [decide_eq_false]; · rfl
    rintro ⟨_, k, n, e⟩
    obtain ⟨-, -, rfl, e⟩ := Ext.encaps.inj (Sum.inr.inj e)
    exact n (by rw [← e, if_neg h2])
omit hx

/-! ## The two sides of the game against the KEM -/
theorem mean_cell {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] (i j : ι) (F : (ι → ι → β) → ℝ≥0∞) :
    mean (unif β) (fun b => mean (unif (ι → ι → β)) fun u => F (update u i (update (u i) j b))) = mean (unif _) F := by
  let f (y : β × (ι → ι → β)) : β × (ι → ι → β) := (y.2 i j, update y.2 i (update (y.2 i) j y.1))
  have inv : Involutive f := fun y => by simp [f]
  rw [← mean_unif_prod fun y => F (f y).2, ← mean_unif_equiv inv.toPerm]
  simp only [Involutive.coe_toPerm, inv _, mean_unif_prod, mean_const]
/-- The steps of the reduction, with the challenge ch, a way dec to decapsulate under the challenge key, and the keys u. -/
def planted (x : Party G × Party G) (ch : K.CT × PairKey) (dec : K.CT → P PairKey) (u : Party G → Party G → PairKey)
    (e : (y : Ext G K) → P (y.Ans I)) : (y : Ext G K) → P (y.Ans I)
  | .encaps n i j k => if (i, j) = x then pure ch else mixed (toLex · < toLex x) u e (.encaps n i j k)
  | .decaps n i j c => if j = x.2 then dec c else e (.decaps n i j c)
  | y => e y
variable (𝒜 : Adversary G I K w)
/-- The calls of the reduction, answered as in the game against the KEM. -/
def answers (k : K.DK) (c : K.CT) : (z : Bytes ⊕ K.CT) → P (Two (fun _ => Out) (fun _ => Option PairKey) z)
  | .inl y => call y
  | .inr y => if y = c then pure none else some <$> K.decaps k y
/-- One side of the game, with the real key or a uniform one. -/
def side (x : Party G × Party G) (real : Bool) : P Prop := do
  let k ← K.keygen; let c ← K.encaps k.1; let b ← sample (unif PairKey)
  (toKem S 𝒜 x (k.1, c.1, if real then c.2 else b)).via (answers k.2 c.1)
theorem cca_eq (x) : K.cca World.rom.env (toKem S 𝒜 x) = Pr (side S 𝒜 x true) - Pr (side S 𝒜 x false) := by
  rw [← World.rom_pr, ← World.rom_pr]
  refine congrArg₂ (· - ·) ?_ ?_ <;> exact congrArg _ (congrArg _ (funext fun k => congrArg _ (funext fun c => congrArg _
    (funext fun b => congrArg (Prog.via · _) (funext fun z => by cases z <;> rfl)))))
theorem at_toKem (x) (k : K.EK × K.DK) (c : K.CT × PairKey) : At ((toKem S 𝒜 x (k.1, c)).via (answers k.2 c.1)) fun g : Ora G =>
    (onH g (each G.N fun _ => I.keygen)).bind fun id => (onH g (each G.N fun _ => K.keygen)).bind fun kem =>
    (unif (Party G → Party G → PairKey)).bind fun u => (ran g (still g (planted x c
      (fun y => if y = c.1 then pure 0 else K.decaps k.2 y) u (keyed (fun i => (id i).2) fun i => (kem i).2))) ()
      (front S True (update (fun i => (kem i).1) x.2 k.1) (fun j => u j j) (fun i => (id i).1) 𝒜) fun y => Beyond y.1).map Prod.fst := by
  simp only [toKem, Common.via_bind, via_via, Common.via_call, answers, via_self, Common.via_sample]
  refine (At.front _ fun id => .front _ fun kem => .front _ fun u => at_run_via _ (fun _ => Common.via_call ..) _ _ _).congr
    fun g => congrArg _ (funext fun id => congrArg _ (funext fun kem => ?_))
  rw [onH, fx_sample]
  refine congrArg _ (funext fun u => congrArg (fun e => (ran g (still g e) () _ _).map Prod.fst) (funext fun y => ?_))
  cases y with
  | sign i m => simp only [via_via, Common.via_call, answers, via_self, planted]
  | encaps n i j e =>
    simp only [planted, mixed, via_ite, via_via, Common.via_call, answers, via_self, Common.via_map, Common.via_pure]
    congr!
  | decaps n i j y =>
    simp only [planted, via_ite, via_via, Common.via_call, answers, via_self, Common.via_map]
    split_ifs <;> simp
theorem at_side (x real) : ∃ μ, At (side S 𝒜 x real) μ ∧ ∀ g : Ora G, mean (μ g) ind =
    mean (onH g K.keygen) fun k => mean (onH g (K.encaps k.1)) fun c => mean (unif PairKey) fun b =>
    mean (onH g (each G.N fun _ => I.keygen)) fun id => mean (onH g (each G.N fun _ => K.keygen)) fun kem =>
    mean (unif (Party G → Party G → PairKey)) fun u =>
      value S (update (fun i => (kem i).1) x.2 k.1) (fun j => u j j) g 𝒜 (fun i => (id i).1)
        (still g (planted x (c.1, if real then c.2 else b) (fun y => if y = c.1 then pure 0 else K.decaps k.2 y) u
          (keyed (fun i => (id i).2) fun i => (kem i).2))) :=
  ⟨_, .front _ fun k => .front _ fun c => .front _ fun b => at_toKem S 𝒜 x k (c.1, if real then c.2 else b), fun g => by
    simp only [mean_bind, mean_map, mean_ran, value, onH, fx_sample]⟩
theorem at_hybrid (X) : ∃ μ, ∃ p, hybrid S 𝒜 X = Pr p ∧ At p μ ∧ ∀ g : Ora G, mean (μ g) ind =
    mean (onH g (each G.N fun _ => I.keygen)) fun id => mean (onH g (each G.N fun _ => K.keygen)) fun kem =>
    mean (unif (Party G → Party G → PairKey)) fun u => value S (fun i => (kem i).1) (fun j => u j j) g 𝒜 (fun i => (id i).1)
      (still g (mixed X u (keyed (fun i => (id i).2) fun i => (kem i).2))) :=
  ⟨_, _, rfl, .front _ fun _ => .front _ fun _ => .front _ fun _ => at_run_call .., fun g => by
    simp only [mean_bind, mean_map, mean_ran, value, onH, fx_sample]⟩
include hx
/-- At fixed oracles and keys, the planted challenge is the ciphertext made at the list, with its key read through f. -/
theorem planted_eq (vk sk) (kem : Party G → K.EK × K.DK) (k : K.EK × K.DK) (u) (f : K.CT × PairKey → PairKey)
    (e : (y : Ext G K) → P (y.Ans I)) (e1 : ∀ y, (∀ n k, y ≠ .encaps n x.1 x.2 k) →
      e y = mixed (toLex · < toLex x) u (keyed sk fun i => (update kem x.2 k i).2) y)
    (e2 : ∀ n, e (.encaps n x.1 x.2 k.1) = (fun c => (c.1, f c)) <$> K.encaps k.1) :
    (mean (onH g (K.encaps k.1)) fun c => value S (update (fun i => (kem i).1) x.2 k.1) own g 𝒜 vk
      (still g (planted x (c.1, f c) (fun y => if y = c.1 then pure 0 else K.decaps k.2 y) u (keyed sk fun i => (kem i).2)))) =
    value S (fun i => (update kem x.2 k i).1) own g 𝒜 vk (still g e) := by
  have ek : (fun i => (update kem x.2 k i).1) = update (fun i => (kem i).1) x.2 k.1 := funext fun i => apply_update (fun _ (y : K.EK × K.DK) => y.1) ..
  rw [ek, ← value_ahead S _ own hx (l := onH g (K.encaps k.1)) (Ec := fun c =>
    still g (planted x (c.1, f c) (K.decaps k.2) u (keyed sk fun i => (kem i).2))) 𝒜 vk (fun c y n => ?_) fun m F => ?_]
  · refine congrArg _ (funext fun c => ?_)
    have made (dec) n k t : ∃ b, still g (planted (I := I) x (c.1, f c) dec u (keyed sk fun i => (kem i).2)) (.encaps n x.1 x.2 k) t =
        .pure ((c.1, b), t) := ⟨_, by simp only [still, planted, if_true]; exact PMF.pure_map ..⟩
    have same y (n : ∀ m i, y ≠ .decaps m i x.2 c.1) : still g (planted (I := I) x (c.1, f c) (K.decaps k.2) u (keyed sk fun i => (kem i).2)) y =
        still g (planted x (c.1, f c) (fun y => if y = c.1 then pure 0 else K.decaps k.2 y) u (keyed sk fun i => (kem i).2)) y := by
      cases y with
      | decaps m i j y =>
        unfold still; dsimp only [planted]
        by_cases e : j = x.2
        · rw [if_pos e, if_pos e, if_neg (by rintro rfl; exact n m i (e ▸ rfl))]
        · rw [if_neg e, if_neg e]
      | _ => rfl
    exact le_antisymm (value_le (c := c.1) same S _ own hx (made _) ..)
      (value_le (c := c.1) (fun y n => (same y n).symm) S _ own hx (made _) ..)
  · unfold still; rw [e1 y n]
    cases y with
    | sign => rfl
    | encaps m i j k' => rw [planted, if_neg (by rintro rfl; exact n m k' rfl)]; rfl
    | decaps m i j y =>
      by_cases e : j = x.2
      · subst e; simp only [planted, mixed, keyed, if_true, update_self]
      · simp only [planted, mixed, keyed, if_neg e, update_of_ne e]
  · have e3 (k') (h : k' = k.1) : e (.encaps m x.1 x.2 k') = (fun c => (c.1, f c)) <$> K.encaps k.1 := h ▸ e2 m
    simp only [still, planted, if_true, onH, fx_pure, mean_map, mean_pure]
    rw [e3 _ (update_self x.2 k.1 fun i => (kem i).1), fx_map, mean_map]
theorem real_side : hybrid S 𝒜 (toLex · < toLex x) ≤ Pr (side S 𝒜 x true) := by
  obtain ⟨μ, p, e, h, v⟩ := at_hybrid S 𝒜 (toLex · < toLex x)
  obtain ⟨μ', h', v'⟩ := at_side S 𝒜 x true
  refine e ▸ h.le h' fun g => le_of_eq ?_
  rw [v, v']
  simp only [if_true, mean_const]
  symm
  refine Eq.trans (congrArg _ (funext fun k => (mean_comm ..).trans (congrArg _ (funext fun id => (mean_comm ..).trans
    (congrArg _ (funext fun kem => (mean_comm ..).trans (congrArg _ (funext fun u =>
      planted_eq S _ hx 𝒜 _ _ kem k u (·.2) _ (fun _ _ => rfl) (by simp [mixed, keyed]))))))))) ?_
  rw [mean_comm]
  refine congrArg _ (funext fun id => ?_)
  rw [onH_each, mean_each_update _ x.2]
theorem uniform_side : Pr (side S 𝒜 x false) ≤ hybrid S 𝒜 (toLex · ≤ toLex x) := by
  obtain ⟨μ, p, e, h, v⟩ := at_hybrid S 𝒜 (toLex · ≤ toLex x)
  obtain ⟨μ', h', v'⟩ := at_side S 𝒜 x false
  refine e ▸ h'.le h fun g => le_of_eq ?_
  rw [v, v']
  have lt := (mem_filter.1 hx).2.1
  let put (u : Party G → Party G → PairKey) (b : PairKey) := update u x.1 (update (u x.1) x.2 b)
  have other u b i j (n : (i, j) ≠ x) : put u b i j = u i j := by
    by_cases e : i = x.1
    · subst e; simp only [put, update_self]; exact update_of_ne (by rintro rfl; exact n rfl) ..
    · simp only [put, update_of_ne e]
  have diag u b : (fun j => u j j) = fun j => put u b j j :=
    funext fun j => (other u b j j (by rintro rfl; exact lt.ne rfl)).symm
  refine Eq.trans (congrArg _ (funext fun k => (mean_comm ..).trans (congrArg _ (funext fun b => (mean_comm ..).trans
    (congrArg _ (funext fun id => (mean_comm ..).trans (congrArg _ (funext fun kem => (mean_comm ..).trans
      (congrArg _ (funext fun u => planted_eq S _ hx 𝒜 _ _ kem k u (fun _ => b) (mixed (toLex · ≤ toLex x) (put u b)
        (keyed (fun i => (id i).2) fun i => (update kem x.2 k i).2)) (fun y n => ?_) (by simp [mixed, keyed, hx, put]))))))))))) ?_
  · cases y with
    | encaps m i j k' =>
      have n' : (i, j) ≠ x := by rintro rfl; exact n m k' rfl
      simp only [mixed, other u b i j n', le_iff_lt_or_eq, toLex_inj, n', or_false]
      congr!
    | _ => rfl
  · refine Eq.trans (congrArg _ (funext fun k => mean_comm ..)) ((mean_comm ..).trans (congrArg _ (funext fun id => ?_)))
    rw [onH_each, mean_each_update _ x.2]
    refine congrArg _ (funext fun k => (mean_comm ..).trans (congrArg _ (funext fun kem => ?_)))
    rw [← mean_cell x.1 x.2]
    exact congrArg _ (funext fun b => congrArg _ (funext fun u => by rw [diag u b]))
omit hx
theorem hybrid_congr {X X' : Party G × Party G → Prop} (h : ∀ y ∈ pairs G, X y ↔ X' y) : hybrid S 𝒜 X = hybrid S 𝒜 X' := by
  have same (u e) : mixed (I := I) (K := K) X u e = mixed X' u e := funext fun y => by
    cases y with
    | encaps n i j k => simp only [mixed, and_congr_right (h (i, j))]
    | _ => rfl
  simp only [hybrid, same]
theorem hybrids : Hybrids := by
  intro G I K S qI w 𝒜 _
  have all (s : Finset (Party G × Party G)) : s ⊆ pairs G → (∀ x ∈ s, ∀ y ∈ pairs G, toLex y < toLex x → y ∈ s) →
      hybrid S 𝒜 (fun _ => False) ≤ hybrid S 𝒜 (· ∈ s) + ∑ x ∈ s, K.cca World.rom.env (toKem S 𝒜 x) := by
    refine Finset.induction_on_max_value toLex s (fun _ _ => by simp) fun x s nx top ih sub down => ?_
    · have hx := sub (mem_insert_self ..)
      have lt y (hy : y ∈ s) : toLex y < toLex x := (top y hy).lt_of_ne fun e => nx (toLex_inj.1 e ▸ hy)
      have h1 := ih ((subset_insert ..).trans sub) fun z hz y hy l => (mem_insert.1 (down z (mem_insert_of_mem hz) y hy l)).resolve_left
        (by rintro rfl; exact lt_asymm l (lt z hz))
      have e1 : hybrid S 𝒜 (· ∈ s) = hybrid S 𝒜 (toLex · < toLex x) := hybrid_congr S 𝒜 fun y hy =>
        ⟨lt y, fun l => (mem_insert.1 (down x (mem_insert_self ..) y hy l)).resolve_left (by rintro rfl; exact lt_irrefl _ l)⟩
      have e2 : hybrid S 𝒜 (toLex · ≤ toLex x) = hybrid S 𝒜 (· ∈ insert x s) := hybrid_congr S 𝒜 fun y hy =>
        ⟨fun l => l.lt_or_eq.elim (down x (mem_insert_self ..) y hy) fun e => toLex_inj.1 e ▸ mem_insert_self ..,
          fun m => (mem_insert.1 m).elim (fun e => e ▸ le_rfl) (top y)⟩
      have := real_side S hx 𝒜; have := uniform_side S hx 𝒜
      rw [sum_insert nx, cca_eq]; linarith
  exact (all _ Subset.rfl fun _ _ _ hy _ => hy).trans_eq (congrArg (· + _) (hybrid_congr S 𝒜 fun _ h => iff_true_intro h))
end Flurry.Setup
