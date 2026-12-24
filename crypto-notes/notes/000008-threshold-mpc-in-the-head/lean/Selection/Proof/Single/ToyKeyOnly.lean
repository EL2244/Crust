import Selection.Spec.Toy
import Selection.Proof.Single.Defs
import Faest.Proof.Bits
import Faest.Proof.GFIrred
/-! Key-only forgery against the small scheme. -/
namespace Selection.Single
open Faest Scheme Toy
open Faest.Prog hiding pure bind

theorem inv_pow_nonneg (n : Nat) : (0 : Rat) ≤ 1 / 2 ^ n := by
  have := avg_nonneg (f := fun a : BitVec n => ind (a = 0)) fun _ => ind_nonneg _
  simpa [avg_ind_eq] using this

theorem inv_pow_anti {m n : Nat} (h : m ≤ n) : (1 : Rat) / 2 ^ n ≤ 1 / 2 ^ m := by
  induction h with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    have := inv_pow_nonneg n
    have : (1 : Rat) / 2 ^ (n + 1) = 1 / 2 ^ n / 2 := by simp only [Rat.pow_succ, Rat.div_def, Rat.inv_mul_rev]; grind
    grind

section
variable {S : Scheme} {α : Type}

theorem run_query (f : S.Others) (q) (k : S.All.R q → Prog S.All α) (c) (F : α × Cache S → Rat) :
    (run f (.query q k) c).expect F = (rom f q c).expect fun r => (run f (k r.1) r.2).expect F := expect_bind ..

theorem run_unif (f : S.Others) (n) (k : Fin (n + 1) → Prog S.All α) (c) (F : α × Cache S → Rat) :
    (run f (.unif n k) c).expect F = avg fun i => (run f (k i) c).expect F := expect_unif ..

theorem expect_rom_g (j x) (c : Cache S) : ∃ p : P0 (BitVec S.γ × Cache S),
    (∀ f, rom f (.g j x) c = p) ∧ All (fun r => r.2.last = c.last) p := by
  simp only [rom, Scheme.lazy]
  split
  · exact ⟨_, fun _ => rfl, rfl⟩
  · exact ⟨(bits S.γ).bind fun y => .pure (y, { c with g := ((j, x), y) :: c.g }), fun _ => rfl, fun _ => rfl⟩

theorem expect_rom_last (ι μ ctr) (c : Cache S) :
    (∃ y, ((ι, μ, ctr), y) ∈ c.last ∧ ∀ f, rom f (.last ι μ ctr) c = .pure (y, c)) ∨
    ∀ f, rom f (.last ι μ ctr) c =
      (bits S.h).bind fun y => .pure (y, { c with last := ((ι, μ, ctr), y) :: c.last }) := by
  simp only [rom, Scheme.lazy]
  split
  · rename_i y e
    obtain ⟨l₁, l₂, e, _⟩ := List.lookup_eq_some_iff.1 e
    exact .inl ⟨y, by simp [e], fun _ => rfl⟩
  · exact .inr fun _ => rfl

/-- Each call of the last hash adds an entry with a given value with probability at most `1 / 2 ^ h`. -/
theorem hit_le (f : S.Others) (P : Bits × Bits × Fin S.c → Prop) (y : BitVec S.h) {p : Prog S.All α} {n : Nat}
    (hp : p.AtMost Query.isLast n) (c : Cache S) :
    (run f p c).expect (fun r => ind (∃ e ∈ r.2.last, P e.1 ∧ e.2 = y)) ≤
      ind (∃ e ∈ c.last, P e.1) + n * (1 / 2 ^ S.h) := by
  have h0 := inv_pow_nonneg S.h
  have := potential_simulate (h := rom f) [()] (fun _ => Query.isLast) (fun _ => 1 / 2 ^ S.h) (fun _ => h0)
    (fun _ _ => True) (fun c => ind (∃ e ∈ c.last, P e.1 ∧ e.2 = y)) (fun _ _ _ _ _ => all_of_forall (fun _ => trivial) _)
    (fun q c _ _ _ => by
      cases q with
      | other q => simp [rom, Scheme.lazy, ev, Query.isLast]
      | g j x =>
        obtain ⟨p, e, hp⟩ := expect_rom_g j x c
        rw [e]; exact expect_le_on hp fun r hr => by simp [hr, Query.isLast]
      | last ι μ ctr =>
        rcases expect_rom_last ι μ ctr c with ⟨y, -, e⟩ | e <;> rw [e]
        · simp [Query.isLast]; grind
        · have := avg_ind_or_le (fun _ => ∃ e ∈ c.last, P e.1 ∧ e.2 = y) (fun a => a = y)
          rw [avg_const, avg_ind_eq] at this
          rw [expect_bind, expect_bits]
          refine Rat.le_trans (avg_mono fun a => ind_mono ?_) (Rat.le_trans this (by simp [Query.isLast]))
          simp only [List.mem_cons]
          rintro ⟨e, rfl | h, h'⟩
          · exact .inr h'.2
          · exact .inl ⟨e, h, h'⟩)
    (n := fun _ => n) (fun _ => hp) (s := c) trivial
  have h2 : ind (∃ e ∈ c.last, P e.1 ∧ e.2 = y) ≤ ind (∃ e ∈ c.last, P e.1) :=
    ind_mono fun ⟨e, h, h'⟩ => ⟨e, h, h'.1⟩
  simp only [lsum] at this
  unfold run; grind
end

variable {lam h k d γ : Nat} {α : Type}

theorem run_indep (f f' : (scheme lam h k d γ).Others) {p : Prog (scheme lam h k d γ).All α}
    (h₁ : p.AtMost (Query.otherIn isMk) 0) (h₂ : p.AtMost (Query.otherIn isSecret) 0) (c) :
    run f p c = run f' p c := by
  induction p generalizing c with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext fun i => ih i (h₁ i) (h₂ i) c)
  | query q k ih =>
    have step (e : rom f q c = rom f' q c) (h₁ : ∀ r, (k r).AtMost (Query.otherIn isMk) 0)
        (h₂ : ∀ r, (k r).AtMost (Query.otherIn isSecret) 0) : run f (.query q k) c = run f' (.query q k) c := by
      simp only [run, simulate_query, e]
      exact congrArg _ (funext fun r => ih r.1 (h₁ _) (h₂ _) r.2)
    rcases q with (_ | _) | ⟨j, x⟩ | ⟨ι, μ, ctr⟩
    · exact absurd h₂.1 (by decide)
    · exact absurd h₁.1 (by decide)
    · obtain ⟨p, e, -⟩ := expect_rom_g j x c; exact step (by rw [e, e]) h₁ h₂
    · rcases expect_rom_last ι μ ctr c with ⟨y, -, e⟩ | e <;> exact step (by rw [e, e]) h₁ h₂

def affine (t : GF lam × GF lam × GF lam) : (scheme lam h k d γ).Others := world t.1 fun x => t.2.1 * x + t.2.2

theorem mean_eq (F : (scheme lam h k d γ).Others → Rat) : mean F = avg fun t => F (affine t) := by
  have (G : GF lam → Rat) : (element lam).expect G = avg G := by
    rw [element, bind_eq, expect_bind, expect_bits]
    exact avg_bij GF.mk (fun _ _ h => by cases h; rfl) (fun b => ⟨b.val, rfl⟩) G
  simp only [mean, this, avg_prod, affine]

theorem card_field : ((card (GF lam) : Nat) : Rat) = 2 ^ lam := by simp

theorem embed_inj (hh : h ≤ lam) {a b : BitVec h} (e : embed lam a = embed lam b) : a = b := by
  have := congrArg (fun x : GF lam => x.val.setWidth h) e
  simpa [Toy.embed, BitVec.setWidth_setWidth_of_le _ hh] using this

/-- The last hash has value `ch` at a string that ends with `y`. -/
def Has (c : Cache (scheme lam h k d γ)) (y : GF lam) (ch : BitVec h) : Prop :=
  ∃ e ∈ c.last, toBits y.val <:+ e.1.1 ∧ e.2 = ch

theorem ends_le (c : Cache (scheme lam h k d γ)) :
    (avg fun y : GF lam => ind (∃ e ∈ c.last, toBits y.val <:+ e.1.1)) ≤ c.last.length * (1 / 2 ^ lam) := by
  refine avg_ind_exists_le_mul c.last (fun e (y : GF lam) => toBits y.val <:+ e.1.1) fun e _ => ?_
  rw [← card_field]
  refine avg_ind_le_of_unique fun ⟨a⟩ ⟨b⟩ ⟨r, hr⟩ ⟨s, hs⟩ => ?_
  exact congrArg GF.mk (append_toBits_inj (hr.trans hs.symm)).2

/-- The verifier up to its call of `mk`: the output is `(pub, z, ch)`. -/
def front (o : Bits × (scheme lam h k d γ).Signature) : Prog (scheme lam h k d γ).All (GF lam × GF lam × BitVec h) :=
  ((scheme lam h k d γ).chain o.2.1 o.2.2.1 (List.finRange d) (vecBits o.2.2.1)).bind fun v =>
    .query (.last (v ++ toBits o.2.1.val) o.1 (0 : Fin 1)) fun (ch : BitVec h) => .pure (o.2.1, o.2.2.2, ch)

theorem check_pair (o : Bits × (scheme lam h k d γ).Signature) : (scheme lam h k d γ).check () o.1 o.2 =
    (front o).bind fun x => .query (.other (.mk x.2.2 x.2.1)) fun (y : GF lam) => .pure (decide (y = x.1)) := by
  simp only [Scheme.check, front, bind_eq, lift_bind, bind_assoc']
  congr 1
  generalize List.finRange d = l, vecBits o.2.2.1 = v
  induction l generalizing v with
  | nil => rfl
  | cons j l ih => exact congrArg (Prog.query _) (funext fun y => ih _)

theorem front_atMost (P : (scheme lam h k d γ).Query → Bool) (n : Nat) (hg : ∀ j x, P (.g j x) = false)
    (hl : ∀ ι μ ctr, P (.last ι μ ctr) → 1 ≤ n) (o) : (front o).AtMost P n := by
  have (l : List (Fin d)) (v : Bits) : ((scheme lam h k d γ).chain o.2.1 o.2.2.1 l v).AtMost P 0 := by
    induction l generalizing v with
    | nil => trivial
    | cons j l ih => exact atMost_query.2 ⟨by simp [hg], fun y => by simpa [hg] using ih _⟩
  refine ((this _ _).bind (m := n) fun v => ?_).mono (by omega)
  exact atMost_query.2 ⟨hl _ _ _, fun _ => trivial⟩

theorem front_has (f : (scheme lam h k d γ).Others) (o c) :
    All (fun r => Has r.2 r.1.1 r.1.2.2) (run f (front o) c) := by
  rw [front, run_bind]
  refine all_bind.2 (all_of_forall (fun r => ?_) _)
  simp only [run, simulate_query]
  rcases expect_rom_last (r.1 ++ toBits o.2.1.val) o.1 (0 : Fin 1) r.2 with ⟨y, m, e⟩ | e <;> rw [e]
  · exact ⟨_, m, List.suffix_append .., rfl⟩
  · exact fun _ => ⟨_, List.mem_cons_self, List.suffix_append .., rfl⟩

noncomputable def score (t : GF lam × GF lam × GF lam)
    (r : (GF lam × GF lam × BitVec h) × Cache (scheme lam h k d γ)) : Rat :=
  ind (t.2.1 * (r.1.2.1 + embed lam r.1.2.2 * t.1) + t.2.2 = r.1.1 ∧ Has r.2 r.1.1 r.1.2.2)

variable [GF.IsField lam]

theorem affine_le (a b t : GF lam) (hbt : b ≠ 0 ∨ t ≠ 0) :
    (avg fun w => avg fun u => ind (u * (a + b * w) = t)) ≤ 2 * (1 / 2 ^ lam) := by
  have h1 : (avg fun w => ind (t = 0 ∧ a + b * w = 0)) ≤ 1 / 2 ^ lam := by
    rw [← card_field]
    exact avg_ind_le_of_unique fun w w' e e' =>
      GF.mul_left_cancel (hbt.resolve_right fun h => h e.1) (by have := e.2; have := e'.2; grind)
  have h2 (w) : (avg fun u => ind (u * (a + b * w) = t)) ≤ ind (t = 0 ∧ a + b * w = 0) + 1 / 2 ^ lam := by
    have h3 : (avg fun u => ind (a + b * w ≠ 0 ∧ u * (a + b * w) = t)) ≤ 1 / 2 ^ lam := by
      rw [← card_field]
      exact avg_ind_le_of_unique fun u u' e e' => GF.mul_right_cancel e.1 (e.2.trans e'.2.symm)
    have := avg_ind_or_le (fun _ : GF lam => t = 0 ∧ a + b * w = 0) fun u => a + b * w ≠ 0 ∧ u * (a + b * w) = t
    rw [avg_const] at this
    refine Rat.le_trans (avg_mono fun u => ind_mono ?_) (Rat.le_trans this (by grind))
    grind
  have := avg_mono h2
  rw [avg_add, avg_const] at this
  grind

/-- After the call of `mk` at `(ch, z)`. -/
theorem after_le (hh : h ≤ lam) (ch : BitVec h) (z : GF lam) {n : Nat}
    {p : GF lam → Prog (scheme lam h k d γ).All (GF lam × GF lam × BitVec h)} (hl : ∀ y, (p y).AtMost Query.isLast n)
    (hm : ∀ y, (p y).AtMost (Query.otherIn isMk) 0) (hs : ∀ y, (p y).AtMost (Query.otherIn isSecret) 0) (c) :
    (avg fun t => (run (affine t) (p (t.2.1 * (z + embed lam ch * t.1) + t.2.2)) c).expect (score t)) ≤
      n * (1 / 2 ^ h) + (c.last.length + 2) * (1 / 2 ^ lam) := by
  rw [← avg_inj (fun t : GF lam × GF lam × GF lam => (t.2.1, t.2.2, t.1 + t.2.2 * (z + embed lam ch * t.2.1)))
    (fun ⟨_, _, _⟩ ⟨_, _, _⟩ e => by simp only [Prod.mk.injEq] at e ⊢; grind), avg_prod]
  have := ends_le c
  refine Rat.le_trans (avg_mono (g := fun y => ind (∃ e ∈ c.last, toBits y.val <:+ e.1.1) +
    (n * (1 / 2 ^ h) + 2 * (1 / 2 ^ lam))) fun y => ?_) (by rw [avg_add, avg_const]; grind)
  have e (w u : GF lam) : u * (z + embed lam ch * w) + (y + u * (z + embed lam ch * w)) = y := by grind
  simp only [e, run_indep _ (affine (0, 0, 0)) (hm y) (hs y)]
  rw [← expect_avg_comm]
  have := hit_le (affine (0, 0, 0)) (fun x => toBits y.val <:+ x.1) ch (hl y) c
  refine Rat.le_trans (expect_mono (g := fun r => ind (Has r.2 y ch) + 2 * (1 / 2 ^ lam)) _ fun ⟨⟨pub, z', ch'⟩, c'⟩ => ?_)
    (by rw [expect_add, expect_const]; unfold Has; grind)
  have := inv_pow_nonneg lam
  by_cases hc : ch' = ch ∧ pub = y
  · obtain ⟨rfl, rfl⟩ := hc
    exact avg_le fun t => Rat.le_trans (ind_mono And.right) (by grind)
  · have := affine_le (z' + z) (embed lam ch' + embed lam ch) (pub + y) (by
      rw [Ne, Ne, GF.add_eq_zero_iff, GF.add_eq_zero_iff]
      have := embed_inj hh (a := ch') (b := ch); grind)
    have := ind_nonneg (Has c' y ch)
    rw [avg_prod]
    refine Rat.le_trans (avg_mono fun w => avg_mono fun u => ind_mono (q := _) fun e => ?_)
      (Rat.le_trans ‹avg _ ≤ 2 * _› (by grind))
    have := e.1; grind

theorem before_le (hh : h ≤ lam) {n : Nat} {p : Prog (scheme lam h k d γ).All (GF lam × GF lam × BitVec h)}
    (hl : p.AtMost Query.isLast n) (hm : p.AtMost (Query.otherIn isMk) 1)
    (hs : p.AtMost (Query.otherIn isSecret) 0) (c) :
    (avg fun t => (run (affine t) p c).expect (score t)) ≤ n * (1 / 2 ^ h) + (c.last.length + 2) * (1 / 2 ^ lam) := by
  have h0 := inv_pow_nonneg lam
  have h1 := inv_pow_anti hh
  induction p generalizing n c with
  | pure a =>
    have : (avg fun t => score t (a, c)) ≤ 1 / 2 ^ lam := by
      rw [avg_prod]; refine avg_le fun w => ?_
      rw [avg_prod]; refine avg_le fun u => ?_
      rw [← card_field]
      exact avg_ind_le_of_unique fun v v' e e' => by have := e.1; have := e'.1; grind
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (inv_pow_nonneg h)
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := c.last.length)) h0
    simp only [run_pure, expect_pure]; grind
  | unif m p ih =>
    simp only [run_unif]
    rw [avg_comm]; exact avg_le fun i => ih i (hl i) (hm i) (hs i) c
  | query q p ih =>
    simp only [run_query]
    rcases q with (_ | ⟨ch, z⟩) | ⟨j, x⟩ | ⟨ι, μ, ctr⟩
    · exact absurd hs.1 (by decide)
    · exact after_le hh ch z hl hm.2 hs c
    · obtain ⟨r, e, hr⟩ := expect_rom_g j x c
      simp only [e]
      rw [← expect_avg_comm]
      exact expect_le_on hr fun x hx => hx ▸ ih _ (hl _) (hm _) (hs _) _
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hl.1; omega⟩
      rcases expect_rom_last ι μ ctr c with ⟨y, -, e⟩ | e <;> simp only [e]
      · exact Rat.le_trans (ih y (n := n) (hl.2 y) (hm y) (hs y) c) (by push_cast; grind)
      · rw [← expect_avg_comm, expect_bind]
        refine expect_le _ fun y => Rat.le_trans (ih y (n := n) (hl.2 y) (hm y) (hs y) _) ?_
        simp only [List.length_cons]; push_cast; grind

theorem keyOnly_le (hh : h ≤ lam) (B : Unit → Prog (scheme lam h k d γ).All (Bits × (scheme lam h k d γ).Signature))
    {q : Nat} (hl : (B ()).AtMost Query.isLast q) (hm : (B ()).AtMost (Query.otherIn isMk) 1)
    (hs : (B ()).AtMost (Query.otherIn isSecret) 0) :
    mean (fun f => (scheme lam h k d γ).probROM f ((scheme lam h k d γ).nmaGame B)) ≤
      (q + 1) * (1 / 2 ^ h) + 2 * (1 / 2 ^ lam) := by
  have := before_le hh (p := (B ()).bind front) (hl.bind (front_atMost _ 1 (fun _ _ => rfl) fun _ _ _ _ => Nat.le_refl 1))
    (hm.bind (front_atMost _ 0 (fun _ _ => rfl) fun _ _ _ e => nomatch e))
    (hs.bind (front_atMost _ 0 (fun _ _ => rfl) fun _ _ _ e => nomatch e)) {}
  rw [mean_eq]
  refine Rat.le_trans (avg_mono fun t => ?_) (Rat.le_trans this (by simp))
  rw [probROM_eq]
  change (run (affine t) ((B ()).bind fun o => (scheme lam h k d γ).check () o.1 o.2) {}).expect _ ≤ _
  simp only [check_pair, run_bind, expect_bind]
  exact expect_mono _ fun o => expect_mono_on (front_has _ _ _) fun r hr => ind_mono fun e => ⟨of_decide_eq_true e, hr⟩

theorem toyKeyOnly : ToyKeyOnly := fun h k d γ hh B q hl hm hs => by
  have := keyOnly_le hh B hl hm hs
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a := q)) (inv_pow_nonneg 128)
  simp only [Rat.div_def] at *
  generalize ((2 : Rat) ^ 128)⁻¹ = δ at *
  grind

end Selection.Single
