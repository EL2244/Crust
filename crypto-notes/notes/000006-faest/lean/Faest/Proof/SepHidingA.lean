import Faest.Proof.SepDefs
/-! A distinguisher that collects commitments and hands them to the oracle. -/
namespace Faest.Sep.Hiding
open Prog hiding pure bind
open Ctx Ideal Ideal.Forge
variable {C : Ctx} {a : Nat} {S : Sig} {α : Type}

abbrev Item (C : Ctx) := BitVec (3 * C.P.lam) × Block × Nat × C.Com

def Opens (C : Ctx) (a : Nat) (E : C.Ciph) (x : Item C) : Prop :=
  C.aligned x.2.1 = true ∧ ∃ r, C.weak a r = true ∧ ((C.withE E).leafCommit x.1 x.2.1 x.2.2.1 r).2 = x.2.2.2

def left {X : Sig} (p : Prog S α) : Prog (S.plus X) α := p.lift fun q => ask (S := S.plus X) (.inl q)

def test (C : Ctx) (a : Nat) (col : Prog S (List (Item C))) : Prog (S.plus (C.BrkSig a)) Bool :=
  (C.trapdoor a).bind fun s => (left col).bind fun l =>
    (mapList (fun x : Item C => C.askBrk a ⟨s, x.1, x.2.1, x.2.2.1, x.2.2.2⟩) l).bind fun rs => .pure (rs.any (·.join.isSome))

theorem answer_left {X : Sig} (p : Prog S α) (x : X.Fn) : (left p).answer x = p := by
  unfold left answer; rw [lift_lift]
  exact (congrArg (p.lift ·) (funext fun q => lift_ask (S := S.plus X) _ (.inl q))).trans (lift_id p)

theorem answer_asks (f : α → BrkQ C.P a) (l : List α) (x : (C.BrkSig a).Fn) :
    (mapList (fun y => C.askBrk (S := S) a (f y)) l).answer x = .pure (l.map fun y => x (f y)) := by
  unfold answer; rw [lift_mapList, ← mapList_pure]; rfl

theorem answer_bind {X : Sig} {β : Type} (p : Prog (S.plus X) α) (f : α → Prog (S.plus X) β) (x) :
    (p.bind f).answer x = (p.answer x).bind fun a => (f a).answer x := lift_bind ..

theorem answer_trapdoor (E : C.Ciph) (s) :
    (C.trapdoor (S := S) a).answer ((C.withE E).brk a s fun _ => true) = .pure s := by
  simp only [trapdoor, bind_eq, pure_eq, answer_bind, answer_asks, pure_bind']
  show Prog.pure _ = _
  congr 1
  have : List.findIdx (·.isSome) ((allBits _).map fun y => (C.withE E).brk a s (fun _ => true) ⟨y, 0, 0, 0, 0⟩) = s.toNat := by
    rw [List.findIdx_eq (by simpa [allBits] using s.isLt)]
    refine ⟨by simp [allBits, brk], fun j hj => ?_⟩
    have := s.isLt
    simp only [allBits, List.getElem_map, List.getElem_range, brk]
    rw [ite_eq_right]; · rfl
    intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    omega
  rw [this]; simp

theorem brk_some (E : C.Ciph) (s) (x : Item C) :
    ((C.withE E).brk a s (fun _ => true) ⟨s, x.1, x.2.1, x.2.2.1, x.2.2.2⟩).join.isSome = true ↔ Opens C a E x := by
  unfold brk Opens
  rw [ite_eq_left rfl, Option.join_some]
  show (if C.aligned x.2.1 = true then _ else none).isSome = true ↔ _
  split
  · simp only [List.find?_isSome, Bool.and_true, Bool.and_eq_true, beq_iff_eq, *, true_and]
    exact ⟨fun ⟨r, _, h⟩ => ⟨r, h⟩, fun ⟨r, h⟩ => ⟨r, mem_allBits r, h⟩⟩
  · simp [*]

theorem pr_test {col : Prog S (List (Item C))} (O : C.Ciph → (q : S.Q) → Prog C.O (S.R q)) :
    (C.brkLaw a).mean (fun E x => probROM (((up (test C a col)).inWorld E x).lift (O E))) =
      icm fun E => wp (col.lift (O E)) [] fun r => ind (∃ x ∈ r.1, Opens C a E x) := by
  unfold Law.mean brkLaw
  congr 1; funext E
  simp only [expect_bind, expect_pure, inWorld, given_up]
  refine Eq.trans (congrArg _ (funext fun s => ?_)) (expect_const _ _)
  rw [test, answer_bind, answer_trapdoor, pure_bind', answer_bind, answer_left, probROM_eq, lift_bind, wp_bind]
  congr 1; funext r
  rw [answer_bind, answer_asks]
  show ind _ = _
  simp only [List.any_map, List.any_eq_true, Function.comp]
  exact ind_congr (exists_congr fun x => and_congr_right fun _ => brk_some E s x)

section counts
variable {col : Prog S (List (Item C))}

theorem atMost_asks {P : (S.plus (C.BrkSig a)).Q → Bool} (f : α → BrkQ C.P a) (l : List α) {c : Nat}
    (h : ∀ q, (if P (.inr q) then 1 else 0) ≤ c) : (mapList (fun y => C.askBrk (S := S) a (f y)) l).AtMost P (l.length * c) :=
  atMost_mapList fun _ _ => (atMost_ask (S := S.plus (C.BrkSig a)) _).mono (h _)

theorem test_asks {P : S.Q → Bool} {m} (h : col.AtMost P m) :
    (up (test C a col) : C.RAdv _ _ _).Asks (Sum.elim P fun _ => false) m := by
  refine asks_up (AtMost.bind0 (AtMost.map ((atMost_asks (c := 0) _ _ fun _ => Nat.le_refl _).mono (by simp)) _) fun s => ?_)
  exact (AtMost.lift (fun q => atMost_ask (S := S.plus (C.BrkSig a)) (.inl q)) h).bind (m := 0) fun l =>
    AtMost.map ((atMost_asks (c := 0) _ _ fun _ => Nat.le_refl _).mono (by simp)) _

theorem test_uses {m} (h : All (·.length ≤ m) col) :
    (up (test C a col) : C.RAdv _ _ _).Uses (2 ^ (C.P.lam - a) + m) := by
  refine AtMost.lift (p := Sum.isRight) (fun q => atMost_ask (S := (S.plus (C.BrkSig a)).cipher _ _) (.inl q)) ?_
  refine AtMost.bind (AtMost.map ((atMost_asks (c := 1) _ _ fun _ => Nat.le_refl _).mono (by simp [allBits])) _) fun s => ?_
  have hl : All (·.length ≤ m) (left col : Prog (S.plus (C.BrkSig a)) _) := by
    unfold left
    induction col with
    | pure l => exact h
    | unif n k ih => exact fun i => ih i (h i)
    | query q k ih => exact fun r => ih r (h r)
  have := AtMost.bind_on (p := Sum.isRight) (n := 0) (m := m)
    (atMost_lift_zero (fun q => atMost_ask (S := S.plus (C.BrkSig a)) (.inl q)) col) hl
    (f := fun l => (mapList (fun x : Item C => C.askBrk a ⟨s, x.1, x.2.1, x.2.2.1, x.2.2.2⟩) l).bind fun rs =>
      .pure (rs.any (·.join.isSome)))
    fun l hl => AtMost.map ((atMost_asks (c := 1) _ _ fun _ => Nat.le_refl _).mono (by simpa using hl)) _
  rwa [Nat.zero_add] at this
end counts

theorem opens_le (hW : Window C) (ha : a < C.P.lam) (x : Item C) :
    icm (fun E => ind (Opens C a E x)) ≤ 2 / 2 ^ (C.P.lam + a) := by
  have h1 : icm (fun E => ind (Opens C a E x)) ≤ icm fun E => lsum Enum.elems fun r : C.Key =>
      ind (C.weak a r = true) * ind (((C.withE E).leafCommit x.1 x.2.1 x.2.2.1 r).2 = x.2.2.2) :=
    icm_mono fun E => by
      simp only [← ind_and]
      exact Rat.le_trans (ind_mono fun ⟨_, r, h⟩ => ⟨r, Enum.complete r, h⟩) (ind_exists_le _ _)
  refine Rat.le_trans h1 ?_
  rw [icm, expect_lsum]
  refine Rat.le_trans (lsum_mono (g := fun r => ind (C.weak a r = true) * (2 / 2 ^ (2 * C.P.lam))) fun r _ => ?_) ?_
  · rw [expect_mul_left]
    refine Rat.mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
    have := (hW [] r x.1 x.2.1 x.2.2.1 x.2.2.2 WF.nil (fun _ h => nomatch h)).2 (Nat.zero_le _)
    rwa [cexp_nil] at this
  · have h := avg_low (Nat.le_of_lt ha)
    rw [avg, card_bitVec, Rat.natCast_pow] at h
    rw [lsum_mul_right]
    have p (n : Nat) : (0 : Rat) < 2 ^ n := Rat.pow_pos (by decide)
    have := p a; have := p C.P.lam
    rw [Nat.two_mul, Swap.pow_add', Swap.pow_add']
    unfold weak
    generalize lsum _ _ = u at *
    change u / 2 ^ C.P.lam = _ at h
    generalize (2 : Rat) ^ a = A at *
    generalize (2 : Rat) ^ C.P.lam = N at *
    have : u = N / A := by grind
    subst this
    exact Tree.Hid.le_of_eq' (by grind)

/-- A world that does not use the cipher. -/
theorem ideal_le (hg : Good C) (hW : Window C) (ha : 1 ≤ a) (ha' : a < C.P.lam) {p : Prog C.O (List (Item C))} {qs}
    (hq : qs ≤ 2 ^ 64) (h : All (·.length ≤ C.P.tau * qs) p) :
    icm (fun E => wp p [] fun r => ind (∃ x ∈ r.1, Opens C a E x)) ≤ 1 / 2 ^ 50 := by
  rw [icm, ← wp_expect_comm]
  refine expect_le_on (h.simulate _ _) fun r hr => ?_
  refine Rat.le_trans (expect_mono _ fun E => ind_exists_le _ _) ?_
  rw [expect_lsum]
  refine Rat.le_trans (lsum_le_length_mul fun x _ => opens_le hW ha' x) ?_
  have h1 : r.1.length ≤ 33 * 2 ^ 64 := Nat.le_trans hr (Nat.mul_le_mul hg.sizes.1 hq)
  have h2 : (2 : Rat) ^ 129 ≤ 2 ^ (C.P.lam + a) := pi_pow_mono (by decide) (by have := hg.params.lam_ge; omega)
  have h3 : (2 : Rat) / 2 ^ (C.P.lam + a) ≤ 2 / 2 ^ 129 := by
    rw [Rat.div_def, Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_left (inv_anti (by decide +kernel) h2) (by decide)
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h3 Rat.natCast_nonneg) ?_
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h1) (by decide +kernel)) (by decide +kernel)

def isMu (C : Ctx) (mu : C.Mu) (q : Query) : Bool := q.tag = .H4 && q.inp.drop 128 == toBits mu
def Fresh (mu : C.Mu) (c : Cache C.P.M) : Prop := ∀ q, isMu C mu q = true → c.lookup q = none

theorem isMu_zH4 (p : Block) (mu mu' : C.Mu) : isMu C mu' ⟨.H4, C.zH4 p mu⟩ = decide (mu = mu') := by
  simp only [isMu, zH4, decide_true, Bool.true_and, List.drop_left' (toBits_length p)]
  by_cases h : mu = mu' <;> simp [h]

/-- Rounds under distinct values of `μ` succeed independently. -/
theorem rounds {p : C.Mu → Prog C.O (List α)} {G : α → Prop} {q : Rat} (hq : 0 ≤ q)
    (h1 : ∀ mu c, Fresh mu c → wp (p mu) c (fun r => ind (¬∃ x ∈ r.1, G x)) ≤ q)
    (h2 : ∀ mu mu', mu ≠ mu' → (p mu).AtMost (isMu C mu') 0) (l : List C.Mu) (hl : l.Nodup) (c) (hc : ∀ mu ∈ l, Fresh mu c) :
    wp (mapList p l) c (fun r => ind (¬∃ x ∈ r.1.flatten, G x)) ≤ q ^ l.length := by
  induction l generalizing c with
  | nil => exact Rat.le_trans (ind_le_one _) (by simp)
  | cons mu l ih =>
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 hl
    have hA : All (fun r => ∀ mu' ∈ l, Fresh mu' r.2) (run (p mu) c) := by
      have : ∀ l' : List C.Mu, (∀ m ∈ l', m ∈ l) → All (fun r => ∀ mu' ∈ l', Fresh mu' r.2) (run (p mu) c) := by
        intro l' h
        induction l' with
        | nil => exact all_of_forall (fun _ _ h => nomatch h) _
        | cons m l' ih =>
          have hm := h m (.head _)
          refine ((run_lookup_of_atMost_zero (h2 mu m fun e => n1 (e ▸ hm)) c).and
            (ih fun x hx => h x (.tail _ hx))).mono fun r hr => List.forall_mem_cons.2 ⟨fun x hx => ?_, hr.2⟩
          rw [hr.1 x hx]; exact hc m (.tail _ hm) x hx
      exact this l fun _ h => h
    simp only [mapList, wp_bind, wp_pure]
    refine Rat.le_trans (wp_mono_on (g := fun r => q ^ l.length * ind (¬∃ x ∈ r.1, G x)) hA fun r hr => ?_) ?_
    · rw [Rat.mul_comm]
      refine Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_left (ih n2 _ hr) (ind_nonneg _))
      rw [← wp_mul_left]
      refine wp_mono _ _ fun r' => ?_
      rw [← ind_and]
      exact ind_mono fun h => ⟨fun ⟨x, a, b⟩ => h ⟨x, by simp [a], b⟩,
        fun ⟨x, a, b⟩ => h ⟨x, by rw [List.flatten_cons]; exact List.mem_append_right _ a, b⟩⟩
    · rw [wp_mul_left, List.length_cons, Rat.pow_succ]
      exact Rat.mul_le_mul_of_nonneg_left (h1 mu c (hc mu (.head _))) (Rat.pow_nonneg hq)

def mus (C : Ctx) (qs : Nat) : List C.Mu := (List.range qs).map (BitVec.ofNat _)

theorem mus_nodup (hg : Good C) {qs} (hq : qs ≤ 2 ^ 64) : (mus C qs).Nodup := by
  have : 2 ^ 64 ≤ 2 ^ (2 * C.P.lam) := Nat.pow_le_pow_right (by decide) (by have := hg.params.lam_ge; omega)
  rw [mus, List.Nodup, List.pairwise_map]
  refine List.nodup_range.imp_of_mem fun ha hb hne e => hne ?_
  have := congrArg BitVec.toNat e
  rw [List.mem_range] at ha hb
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

def collect (p : C.Mu → Prog S (List (Item C))) (qs : Nat) : Prog S (List (Item C)) :=
  (mapList p (mus C qs)).bind fun l => .pure l.flatten

theorem collect_length {p : C.Mu → Prog S (List (Item C))} (h : ∀ mu, All (·.length ≤ C.P.tau) (p mu)) (qs) :
    All (·.length ≤ C.P.tau * qs) (collect p qs) := by
  refine (all_mapList (l := mus C qs) fun mu _ => h mu).bind fun l ⟨h1, h2⟩ => ?_
  rw [mus, List.length_map, List.length_range] at h1
  subst h1
  show l.flatten.length ≤ C.P.tau * l.length
  generalize hl : l = l' at h2
  clear hl
  induction l' with
  | nil => simp
  | cons x l ih =>
    have := ih fun b hb => h2 b (.tail _ hb)
    have := h2 x (.head _)
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.mul_succ]; omega

theorem collect_asks {p : C.Mu → Prog S (List (Item C))} {P : S.Q → Bool} {c} (h : ∀ mu, (p mu).AtMost P c) (qs) :
    (collect p qs).AtMost P (qs * c) := by
  have := atMost_mapList (l := mus C qs) fun mu _ => h mu
  rw [mus, List.length_map, List.length_range] at this
  exact this.map _

theorem all_lift {S' : Sig} {P : α → Prop} {p : Prog S α} (h : All P p) (g : (q : S.Q) → Prog S' (S.R q)) : All P (p.lift g) := by
  induction p with
  | pure l => exact h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact all_bind.2 (all_of_forall (fun r => ih r (h r)) _)

theorem real_ge (hg : Good C) {qs} (hq : qs ≤ 2 ^ 64) {p : C.Mu → Prog S (List (Item C))} {O : (q : S.Q) → Prog C.O (S.R q)}
    {G : Item C → Prop} {q : Rat} (h0 : 0 ≤ q)
    (h1 : ∀ mu c, Fresh mu c → wp ((p mu).lift O) c (fun r => ind (¬∃ x ∈ r.1, G x)) ≤ q)
    (h2 : ∀ mu mu', mu ≠ mu' → ((p mu).lift O).AtMost (isMu C mu') 0) :
    1 - q ^ qs ≤ wp ((collect p qs).lift O) [] fun r => ind (∃ x ∈ r.1, G x) := by
  have := rounds h0 h1 h2 _ (mus_nodup hg hq) [] fun _ _ _ _ => rfl
  rw [show (mus C qs).length = qs by simp [mus]] at this
  simp only [collect, lift_bind, lift_mapList, wp_bind, lift_pure, wp_pure]
  have e := wp_add (mapList (fun mu => (p mu).lift O) (mus C qs)) [] (fun r => ind (∃ x ∈ r.1.flatten, G x))
    fun r => ind (¬∃ x ∈ r.1.flatten, G x)
  rw [show (fun r : List (List (Item C)) × Cache C.P.M => ind (∃ x ∈ r.1.flatten, G x) + ind (¬∃ x ∈ r.1.flatten, G x)) =
    fun _ => 1 from funext fun r => by by_cases h : ∃ x ∈ r.1.flatten, G x <;> simp only [ind, h] <;> grind,
    wp, expect_const] at e
  grind

/-- `H₄` at a new point, asked twice. -/
theorem wp_iv (hg : Good C) {mu c} (h : Fresh mu c) (ivpre) {F : Block × Cache C.P.M → Rat} {G : Block → Rat}
    (hF : ∀ iv c', evalIn c' (C.hash .H4 (C.zH4 ivpre mu) 128) = some iv → F (iv, c') ≤ G iv) :
    wp (C.hash .H4 (C.zH4 ivpre mu) 128) c F ≤ avg G := by
  unfold Ctx.hash at hF ⊢
  rw [wp_bind, wp_ask_miss (h _ (by simp [isMu_zH4])), ← Reg.setWidth (SimBad.le_M hg.params) G]
  exact avg_mono fun x => hF _ _ (evalIn_hash.2 ⟨x, lookup_cons_self .., rfl⟩)

end Faest.Sep.Hiding
