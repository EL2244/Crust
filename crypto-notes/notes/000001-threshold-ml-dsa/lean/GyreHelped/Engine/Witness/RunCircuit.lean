import GyreHelped.Engine.Witness.RunKeyPlan
import GyreHelped.Engine.Proof.Circuit.Counts
import GyreHelped.Engine.Proof.Circuit.Prepares
import GyreHelped.Engine.Proof.Circuit.Live
/-! # A signing batch ends, in the clear

Each show of the signing circuit has at most `23 κ + 23` pairs, so a batch of one group lies within the check's caps for every
count of lanes that a setup allows, and its honest path ends in a pass (`ends_sign`). So does a batch of two groups, whose tapes
interleave (`two_groups`). For each draw of hidden values there is a
tape on which every lane is live and holds the values of that draw (`exists_signTape`, from `Circuit.Live` and
`Circuit.Prepares`). -/
set_option maxRecDepth 8000
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common Circuit

variable {κ m : ℕ} {S α β : Type}

/-- Along any answers each show has at most `m` pairs. -/
def Few (m : ℕ) : Circ κ S α → Prop
  | .ret _ => True
  | .ask v k => (∀ y ∈ v, y.pairs.length ≤ m) ∧ ∀ o, Few m (k o)

theorem Few.map (g : α → β) : ∀ {c : Circ κ S α}, Few m c → Few m (c.map id g)
  | .ret _, _ => trivial
  | .ask v k, h => ⟨fun y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      simpa [Show.map] using h.1 z hz, fun o => Few.map g (h.2 o)⟩
theorem Few.bind {k : α → Circ κ S β} (hk : ∀ a, Few m (k a)) : ∀ {c : Circ κ S α}, Few m c → Few m (c.bind k)
  | .ret a, _ => hk a
  | .ask _ _, h => ⟨h.1, fun o => Few.bind hk (h.2 o)⟩
theorem Few.pair : ∀ {c : Circ κ S α} {d : Circ κ S β}, Few m c → Few m d → Few m (c.pair d)
  | .ret _, _, _, hd => hd.map _
  | .ask _ _, .ret _, hc, _ => hc.map _
  | .ask _ _, .ask _ _, hc, hd => ⟨fun y hy => (List.mem_append.1 hy).elim (hc.1 y) (hd.1 y), fun _ => Few.pair (hc.2 _) (hd.2 _)⟩
theorem Few.all : ∀ {B : ℕ} {c : Fin B → Circ κ S α}, (∀ b, Few m (c b)) → Few m (Circ.all B c)
  | 0, _, _ => trivial
  | _ + 1, _, h => ((h 0).pair (Few.all fun b => h b.succ)).map _
theorem Few.log : ∀ {c : Circ κ (Fin κ → Fq) α}, Few m c → ∀ y ∈ c.log, y.pairs.length ≤ m
  | .ret _, _ => by simp [Circ.log, Circ.run]
  | .ask v k, h => fun y hy => by
    simp only [Circ.log, Circ.run, List.flatten_cons, List.mem_append] at hy
    exact hy.elim (h.1 y) (Few.log (h.2 _) y)

section Lin
variable [AddCommGroup S] [Module Fq S]
theorem few_opens {P : Type} [DecidableEq P] (l : List P) {sh : P → Show S} (h : ∀ x, (sh x).pairs.length ≤ m)
    {k : (P → Fin κ → Fq) → Circ κ S β} (hk : ∀ a, Few m (k a)) : Few m (opens l sh >>= k) := by
  refine Few.bind hk ?_
  unfold opens
  split_ifs
  · trivial
  · exact ⟨fun y hy => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy; exact h x, fun _ => trivial⟩

/-- The count of terms of a sum. -/
def terms (x : Lin κ S) : ℕ := x.terms.length
theorem terms_add (a b : Lin κ S) : terms (a + b) = terms a + terms b := List.length_append
theorem terms_smul (c : Fq) (a : Lin κ S) : terms (c • a) = terms a := List.length_map _
theorem terms_sub (a b : Lin κ S) : terms (a - b) = terms a + terms b := (terms_add _ _).trans (by rw [terms_smul])
theorem terms_ofPub (c : Fin κ → Fq) : terms (Lin.ofPub c : Lin κ S) = 0 := rfl
theorem terms_ofHeld (y : S) : terms (Lin.ofHeld y : Lin κ S) = 0 := rfl
theorem terms_total {X : Type} (l : List X) {g : X → Lin κ S} {c : ℕ} (h : ∀ x, terms (g x) ≤ c) :
    terms (Lin.total (l.map g)) ≤ l.length * c := by
  induction l with
  | nil => exact Nat.le_of_eq (Nat.zero_mul c).symm
  | cons x l ih =>
    have := h x
    rw [List.map_cons, show Lin.total (g x :: l.map g) = g x + Lin.total (l.map g) from rfl, terms_add, List.length_cons,
      Nat.succ_mul]
    omega
theorem terms_ite (c : Prop) [Decidable c] {a : Lin κ S} {n : ℕ} (h : terms a ≤ n) : terms (if c then a else 0) ≤ n := by
  split_ifs
  · exact h
  · exact Nat.zero_le _

variable (pub : (Fin κ → Fq) →ₗ[Fq] S) (τ : ℕ → S) (an : Ans κ) (step : Fin 3 → Fq → Fq → Fq → Fq)
theorem terms_bitL (p) (w : Fin κ → Fq) : terms (bitL τ an p w) = 1 := rfl
theorem terms_tritL (p) (w : Fin κ → Fq) : terms (tritL pub τ an p w) = 2 := rfl
theorem terms_picked (a δ pick b) (w : Fin κ → Fq) : terms (pickedLin (S := S) a δ pick b w) ≤ κ := by
  simpa [terms, pickedLin] using (List.dedup_sublist ((List.finRange κ).map pick).reverse).length_le
theorem terms_xBit (i b) (w : Fin κ → Fq) : terms (xBit τ an i b w) ≤ κ := terms_picked _ _ _ _ _
theorem terms_rBit (k b) (w : Fin κ → Fq) : terms (rBit τ an k b w) ≤ κ := terms_picked _ _ _ _ _
theorem terms_mLin (i) : terms (mLin pub τ an i) ≤ 10 := by
  have := terms_total (List.finRange 6) fun b => (terms_bitL τ an (.m i b) (9 * 2 ^ b.val)).le
  simp only [mLin, terms_add, terms_tritL, terms_ofPub, List.length_finRange] at this ⊢
  omega
theorem keep_pairs (x : Lin κ S) (r : S) : (keepShow pub x r).pairs.length = terms x := List.length_map _

attribute [local irreducible] opens in
theorem prepareBy_few (A : Mat) : Few (23 * κ + 23) (prepareBy pub step A τ) := by
  rw [prepareBy_eq]
  have one {x y : S} {z : S} : (⟨[(x, y)], z⟩ : Show S).pairs.length ≤ 23 * κ + 23 := by simp
  refine few_opens _ (fun x => ?_) fun o1 => few_opens _ (fun x => ?_) fun o2 => few_opens _ (fun _ => one) fun o3 =>
    few_opens _ (fun _ => one) fun o4 => few_opens _ (fun x => ?_) fun o5 => few_opens _ (fun k => ?_) fun o6 =>
    few_opens _ (fun k => ?_) fun o7 => few_opens _ (fun _ => one) fun o8 => few_opens _ (fun k => ?_) fun o9 =>
    few_opens _ (fun _ => one) fun o10 => few_opens _ (fun k => ?_) fun o11 => few_opens _ (fun _ => one) fun o12 =>
    few_opens _ (fun k => ?_) fun o13 => trivial
  · rcases x with p | p | t <;> exact one
  · rcases x with p | ⟨c, h⟩ | t
    · exact one
    · generalize (⟨o1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ : Ans κ) = an
      have h1 := terms_total (List.finRange 23) fun b => terms_ite (13 ≤ b.val) (terms_bitL τ an (c.bit b) 1).le
      have h2 := terms_total ((List.finRange 23).rotate 13) fun b =>
        (terms_bitL τ an (c.bit b) (if 13 ≤ b.val then 1 else -1)).le
      simp only [sh2, keep_pairs, sums, List.length_rotate, List.length_finRange] at h1 h2 ⊢
      split_ifs <;> simp only [terms_add, terms_ofPub] <;> omega
    · exact one
  · generalize (⟨o1, o2, o3, o4, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ : Ans κ) = an
    rcases x with i | k | i
    · have h1 := terms_total (List.finRange 23) fun b => terms_xBit τ an i b (2 ^ b.val)
      simp only [sh5, keep_pairs, vals, List.length_finRange] at h1 ⊢
      omega
    · have h1 := terms_total (List.finRange 23) fun b => terms_rBit τ an k b (2 ^ b.val)
      simp only [sh5, keep_pairs, vals, List.length_finRange] at h1 ⊢
      omega
    · have h1 := terms_total (List.finRange 23) fun b => terms_ite (3 ≤ b.val) (terms_xBit τ an i b (2 ^ (b.val - 3)))
      have h2 := terms_mLin pub τ an i
      simp only [sh5, keep_pairs, vals, List.length_finRange, terms_sub, terms_add, terms_ofPub] at h1 ⊢
      omega
  · generalize (⟨o1, o2, o3, o4, o5, 0, 0, 0, 0, 0, 0, 0, 0⟩ : Ans κ) = an
    have h1 := terms_total (List.finRange 4) fun b => (terms_bitL τ an (.u k b) (2 ^ b.val)).le
    rw [show (sh6 pub A τ an k).pairs.length = terms (dLin pub τ an A k) from List.length_map _]
    simp only [dLin, m'Lin, uLin, List.length_finRange, terms_add, terms_smul, terms_ofPub, terms_ofHeld, terms_tritL,
      terms_bitL] at h1 ⊢
    omega
  · generalize (⟨o1, o2, o3, o4, o5, o6, 0, 0, 0, 0, 0, 0, 0⟩ : Ans κ) = an
    have h1 := terms_total (List.finRange 6) fun i : Fin 6 =>
      terms_rBit τ an k ⟨11 + i.val, by omega⟩ fun s => (table (tau0 an k s) (column i.val) : Fq)
    have h2 := terms_rBit τ an k 10 fun s => (th0 an k s : Fq)
    simp only [sh7, keep_pairs, form0, List.length_finRange, terms_add, terms_ofPub] at h1 ⊢
    omega
  · generalize (⟨o1, o2, o3, o4, o5, o6, o7, o8, 0, 0, 0, 0, 0⟩ : Ans κ) = an
    have h1 := terms_total (List.finRange 6) fun i : Fin 6 =>
      terms_rBit τ an k ⟨17 + i.val, by omega⟩ fun s => (table (tau1 an k s) (column i.val) : Fq)
    have h2 : terms (tb0 τ an step k 1) = 1 := rfl
    simp only [sh9, keep_pairs, form1, List.length_finRange, terms_add, terms_ofPub] at h1 ⊢
    omega
  · generalize (⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, 0, 0, 0⟩ : Ans κ) = an
    have h1 := terms_total (c := κ + 1) (List.finRange 3) fun i : Fin 3 => show terms (rBit τ an k ⟨i.val, by omega⟩ (2 ^ i.val) -
      bitL τ an (.u k ⟨i.val, by omega⟩) (2 ^ i.val)) ≤ _ by
        rw [terms_sub, terms_bitL]; exact Nat.succ_le_succ (terms_rBit _ _ _ _ _)
    have h2 := terms_rBit τ an k 3 6846142
    have h3 : terms (tb1 τ an step k 1) = 1 := rfl
    simp only [sh11, keep_pairs, form2, List.length_finRange, terms_sub, terms_add, terms_ofPub, terms_bitL] at h1 ⊢
    omega
  · generalize (⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, 0⟩ : Ans κ) = an
    have h1 := terms_total (c := κ + 1) (List.finRange 4) fun i : Fin 4 => show terms (rBit τ an k ⟨i.val, by omega⟩ (2 ^ i.val) -
      bitL τ an (.u k i) (2 ^ i.val)) ≤ _ by
        rw [terms_sub, terms_bitL]; exact Nat.succ_le_succ (terms_rBit _ _ _ _ _)
    have h2 : terms (tb1 τ an step k 1) = 1 := rfl
    have h3 : terms (tb2 τ an step k 16) = 1 := rfl
    simp only [sh13, keep_pairs, eLin, List.length_finRange, terms_sub, terms_add] at h1 ⊢
    omega
end Lin

/-- **A batch of one group ends**, in the clear, on any tape. -/
theorem ends_sign {c₀ : Ext Fq} (hc : ∀ j : ℕ, j ≤ 32 → c₀ ≠ Ext.of (j : Fq)) {g : Geometry} (hg : g.Ok) (A : Mat)
    (τ : ℕ → Fin g.κ → Fq) : Ends c₀ (batch g LinearMap.id (1 * Circuit.size g.κ) (1 * shows g.κ) τ 0 (groups LinearMap.id 1 A τ))
      (groups LinearMap.id 1 A τ).run.2 := by
  have hκ : g.κ ≤ 512 := by obtain ⟨h1, h2, h3, h4⟩ := hg; unfold Geometry.D₀ at h3; omega
  have h1 : Circuit.size g.κ ≤ 134872 := by rw [size_eq]; split_ifs <;> norm_num
  have h2 : shows g.κ ≤ 136408 := by rw [shows_eq]; split_ifs <;> norm_num
  have hlog := log_length (Circuit.counts g.κ 1 LinearMap.id A τ)
  refine ends_batch g (hκ.trans (by norm_num [q])) hc _ _ _ _ _ (by omega) (by rw [hlog]; omega) ?_
  refine (pairs_le (groups LinearMap.id 1 A τ).log (Few.log (Few.all fun _ => prepareBy_few _ _ _ A))).trans ?_
  rw [hlog]
  calc 1 * shows g.κ * (23 * g.κ + 23) ≤ 136408 * (23 * 512 + 23) := by gcongr; omega
    _ ≤ 16 ^ 8 := by norm_num

attribute [local irreducible] groups Circuit.size shows batch in
/-- **A batch of two groups passes**, in the clear, on true answers and on a tape that makes every lane of both groups live. -/
theorem two_groups {g : Geometry} (hg : g.Ok) (A : Mat) : ∃ (τ : ℕ → Fin g.κ → Fq) (V : List (Input g.κ)),
    let c := groups LinearMap.id 2 A τ
    let plan := batch g LinearMap.id (2 * Circuit.size g.κ) (2 * shows g.κ) τ 0 c
    (∀ V₀ e, V₀ ++ [e] <+: V → (plan.run V₀).Answers e) ∧ plan.run V = .pass c.run.2 ∧ ∀ b s, (c.run.2 b).void s = false := by
  obtain ⟨τ, hτ⟩ := lanes_live g.κ 2 A
  have hκ : g.κ ≤ 512 := by obtain ⟨h1, h2, h3, h4⟩ := hg; unfold Geometry.D₀ at h3; omega
  have h1 : Circuit.size g.κ ≤ 134872 := by rw [size_eq]; split_ifs <;> norm_num
  have h2 : shows g.κ ≤ 136408 := by rw [shows_eq]; split_ifs <;> norm_num
  have hlog := log_length (Circuit.counts g.κ 2 LinearMap.id A τ)
  have few : Few (23 * g.κ + 23) (groups LinearMap.id 2 A τ) := by
    unfold groups
    exact Few.all fun _ => prepareBy_few _ _ _ A
  have hp : ((groups LinearMap.id 2 A τ).log.map (·.pairs.length)).sum ≤ 16 ^ 8 := by
    refine (pairs_le _ (Few.log few)).trans ?_
    rw [hlog]
    calc 2 * shows g.κ * (23 * g.κ + 23) ≤ 2 * 136408 * (23 * 512 + 23) := by gcongr
      _ ≤ 16 ^ 8 := by norm_num
  obtain ⟨V, a, b⟩ := (Check.complete g (2 * Circuit.size g.κ) (2 * shows g.κ) τ 0 (groups LinearMap.id 2 A τ) (by omega)
    (by rw [hlog]; omega) hp).2 (hκ.trans (by norm_num [q]))
  exact ⟨τ, V, a, b, hτ⟩

/-- A tape on which every lane of one group is live and holds the values of the draw `δ` under its `D`. -/
theorem exists_signTape (κ : ℕ) (A : Mat) (δ : Draw) : ∃ τ : ℕ → Fin κ → Fq, ∀ s,
    ((groups LinearMap.id 1 A τ).run.2 0).void s = false ∧
      ((groups LinearMap.id 1 A τ).run.2 0).lane s = δ.lane A fun k => ((groups LinearMap.id 1 A τ).run.2 0).d k s := by
  obtain ⟨τ, hτ⟩ := lanes_live κ 1 A
  obtain ⟨Θ, -, hΘ⟩ := prepares κ 1 A Finset.univ
  obtain ⟨-, h⟩ := hΘ τ fun _ => δ
  obtain ⟨h1, h2, h3⟩ := h 0
  refine ⟨(Θ (τ, fun _ => δ)).1, fun s => ⟨by rw [h2]; exact hτ 0 s, ?_⟩⟩
  rw [(h3 s).1, if_pos ⟨Finset.mem_univ _, hτ 0 s⟩, h1]
end GyreHelped.Engine.Witness
