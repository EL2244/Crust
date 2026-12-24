import Faest.Proof.IdealSprPath
import Faest.Proof.IdealFat
/-! The potential: targets of past calls, and all targets that a later call may give. -/
namespace Faest.Ideal.Spr
open Prog hiding pure bind
open Ctx SimBad
variable {C : Ctx}

def ancs (β : Nat) : List Nat := if β = 0 then [] else β :: ancs ((β - 1) / 2)
termination_by β
decreasing_by omega

theorem ancs_length (β : Nat) : (ancs β).length = depth β := by
  induction β using Nat.strongRecOn with
  | _ β ih =>
    rw [ancs]; split
    · subst β; rfl
    · rw [List.length_cons, ih _ (by omega), ← sr_depth_parent (by omega)]

theorem mem_ancs {α β : Nat} (h0 : 0 < α) (h : isAnc α β = true) : α ∈ ancs β := by
  induction β using Nat.strongRecOn with
  | _ β ih =>
    have := isAnc_le h
    rw [ancs, ite_eq_right (by omega)]
    rcases (isAnc_iff _ _).1 h with rfl | ⟨h1, h2⟩
    · exact .head _
    · exact .tail _ (ih _ (by omega) h2)

def pairs (C : Ctx) : List (Nat × Nat × Nat) := C.tweaked.flatMap fun n => (ancs n.1).map (·, n)

theorem good_of_mem (hP : ParamsOK C.P) {n} (h : n ∈ C.tweaked) : Good C n := by
  have := hP.L_lt
  have := Params.L_ge hP
  have := hP.tau_ge
  simp only [tweaked, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at h
  rcases h with ⟨a, ha, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
  · exact ⟨by omega, by omega, fun _ _ => by omega⟩
  · have := Params.pos_lt hP hi hj
    exact ⟨by omega, this, fun _ _ => by omega⟩

theorem good_pairs (hP : ParamsOK C.P) {pr} (h : pr ∈ pairs C) : Good C pr.2 := by
  simp only [pairs, List.mem_flatMap, List.mem_map] at h
  obtain ⟨n, hn, _, _, rfl⟩ := h
  exact good_of_mem hP hn

theorem flatMap_length_le {α β : Type} (l : List α) (f : α → List β) {m : Nat} (h : ∀ a ∈ l, (f a).length ≤ m) :
    (l.flatMap f).length ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a (.head _)
    have := ih fun a ha => h a (.tail _ ha)
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul]; omega

theorem pairs_length (hP : ParamsOK C.P) : (pairs C).length ≤ 2 * C.P.L * C.D := by
  have h : C.tweaked.length ≤ 2 * C.P.L := by
    have := Params.sum_N hP
    simp only [tweaked, List.length_append, List.length_map, List.length_range, List.length_flatMap]
    have e : (List.map (fun a => C.P.N a) (List.range C.P.tau)).sum = C.P.L := this
    omega
  refine Nat.le_trans (flatMap_length_le _ _ fun n hn => ?_) (Nat.mul_le_mul_right _ h)
  rw [List.length_map, ancs_length]
  exact sr_depth_mono (by have := (good_of_mem hP hn).2.1; omega)

variable (H : D4 C → C.Ans)

def tgt (s : SprCall C) (pr : Nat × Nat × Nat) : Tgt C :=
  ⟨(H (s.ivpre, s.mu)).setWidth 128, s.nodes.getD ((C.revealed s.δ).idxOf pr.1) 0, pr.1, pr.2⟩

noncomputable def act (s : SprCall C) (F : Tgt C → Rat) : Rat :=
  lsum (pairs C) fun pr => ind (pr.1 ∈ C.revealed s.δ) * F (tgt H s pr)

noncomputable def virt (F : Tgt C → Rat) : Rat :=
  lsum (pairs C) fun pr => avg fun v => avg fun k => F ⟨v, k, pr.1, pr.2⟩

noncomputable def Lam (K qs : Nat) (l : List (SprCall C)) (F : Tgt C → Rat) : Rat :=
  lsum l (act H · F) + ((qs - l.length) * K : Nat) * virt F

variable {H} {K qs : Nat}

theorem virt_nonneg {F : Tgt C → Rat} (h : ∀ x, 0 ≤ F x) : 0 ≤ virt F :=
  lsum_nonneg fun _ _ => avg_nonneg fun _ => avg_nonneg fun _ => h _

theorem act_nonneg {F : Tgt C → Rat} (h : ∀ x, 0 ≤ F x) (s) : 0 ≤ act H s F :=
  lsum_nonneg fun _ _ => Rat.mul_nonneg (ind_nonneg _) (h _)

theorem Lam_expect {α} (p : Prog Sig.empty α) (l) (F : α → Tgt C → Rat) :
    p.expect (fun a => Lam H K qs l (F a)) = Lam H K qs l fun x => p.expect fun a => F a x := by
  simp only [Lam, act, virt, expect_add, expect_mul_left, expect_lsum, expect_avg_comm]

theorem Lam_add_le (hP : ParamsOK C.P) (hK : 1 ≤ K) {l} (hl : l.length ≤ qs) {F G : Tgt C → Rat} {c : Rat} (hc : 0 ≤ c)
    (h : ∀ x, Good C x.n → F x ≤ G x + c) :
    Lam H K qs l F ≤ Lam H K qs l G + (qs * K * (pairs C).length : Nat) * c := by
  have h1 (s) : act H s F ≤ act H s G + (pairs C).length * c := by
    rw [act, act, ← lsum_const, ← lsum_add]
    refine lsum_mono fun pr hpr => ?_
    have := h (tgt H s pr) (good_pairs hP hpr)
    by_cases e : pr.1 ∈ C.revealed s.δ
    · rw [ind_true e]; grind
    · rw [ind_false e]; grind
  have h2 : virt F ≤ virt G + (pairs C).length * c := by
    rw [virt, virt, ← lsum_const, ← lsum_add]
    refine lsum_mono fun pr hpr => ?_
    rw [← avg_const (α := Block) c, ← avg_add]
    refine avg_mono fun v => ?_
    rw [← avg_const (α := C.Key) c, ← avg_add]
    exact avg_mono fun k => h _ (good_pairs hP hpr)
  have h3 : lsum l (act H · F) ≤ lsum l (act H · G) + l.length * ((pairs C).length * c) := by
    rw [← lsum_const, ← lsum_add]; exact lsum_mono fun s _ => h1 s
  have h4 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.natCast_nonneg (a := (qs - l.length) * K))
  have h5 : l.length + (qs - l.length) * K ≤ qs * K := by
    have := Nat.mul_le_mul_left l.length hK
    have e : qs * K = l.length * K + (qs - l.length) * K := by rw [← Nat.add_mul]; congr 1; omega
    omega
  have h6 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h5)
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := (pairs C).length)) hc)
  simp only [Lam]
  rw [Rat.natCast_add] at h6
  rw [Rat.natCast_mul (qs * K)]
  grind

theorem avg_iv_le (hH : ¬FatK K H) (mu : C.Mu) {g : Block → Rat} (hg : ∀ v, 0 ≤ g v) :
    avg (fun p => g ((H (p, mu)).setWidth 128)) ≤ K * avg g := by
  have e (w : Block) : g w = lsum Enum.elems fun v => g v * ind (w = v) := by
    rw [lsum_congr (g := fun v => g w * ind (v = w)) fun v _ => by
      by_cases h : w = v
      · subst h; rfl
      · rw [ind_false h, ind_false fun q => h q.symm]; simp]
    rw [lsum_mul_left, lsum_ind_eq_of_nodup Enum.nodup, ind_true (Enum.complete _), Rat.mul_one]
  rw [avg_congr fun p => e _, avg_lsum]
  refine Rat.le_trans (lsum_mono (g := fun v => K / 2 ^ 128 * g v) fun v _ => ?_) ?_
  · rw [avg_mul_left, Rat.mul_comm _ (g v)]
    exact Rat.mul_le_mul_of_nonneg_left (avg_ivK hH mu v) (hg v)
  · rw [lsum_mul_left, avg, card_bitVec]
    simp only [Rat.div_def, Rat.natCast_pow]
    rw [Rat.mul_assoc, Rat.mul_comm _ (lsum _ _)]
    exact Rat.le_refl

theorem avg_coord {α} [Enum α] [Nonempty α] {n i : Nat} (hi : i < n) (d : α) (g : α → Rat) :
    avg (fun v : Vector α n => g (v.toList.getD i d)) = avg g := by
  have hr := (Reg.of_bij (e := fun v : Unit → α => v ()) (fun a b h => funext fun _ => h)
    fun b => ⟨fun _ => b, rfl⟩).comp
    ((Reg.restrict (β := α) (pt := fun _ : Unit => (⟨i, hi⟩ : Fin n)) fun _ _ _ => rfl).comp Reg.vecToFun)
  rw [← hr g]
  exact avg_congr fun T => congrArg g (by simp [hi])

theorem act_le (hH : ¬FatK K H) (mu δ) {F : Tgt C → Rat} (hF : ∀ x, 0 ≤ F x) :
    (avg fun p => avg fun v : Vector C.Key (C.revealed δ).length => act H ⟨mu, δ, p, v.toList⟩ F) ≤ K * virt F := by
  simp only [act, virt, avg_lsum, ← lsum_mul_left]
  refine lsum_mono fun pr _ => ?_
  by_cases e : pr.1 ∈ C.revealed δ
  · simp only [ind_true e, Rat.one_mul, tgt]
    refine Rat.le_trans (avg_mono fun p => ?_) (avg_iv_le hH mu (g := fun v => avg fun k => F ⟨v, k, pr.1, pr.2⟩)
      fun _ => avg_nonneg fun _ => hF _)
    rw [avg_coord (List.idxOf_lt_length_of_mem e) 0 fun k => F ⟨_, k, pr.1, pr.2⟩]
    exact Rat.le_refl
  · simp only [ind_false e, Rat.zero_mul, avg_zero]
    exact Rat.mul_nonneg Rat.natCast_nonneg (avg_nonneg fun _ => avg_nonneg fun _ => hF _)

noncomputable def wgt (t : Tab C.P.lam 128) (x : Tgt C) (E : C.Ciph) : Rat := ind (∃ e ∈ t, Off x E e.k) + ind (On x E)

theorem wgt_nonneg (t x) (E : C.Ciph) : 0 ≤ wgt t x E := Rat.add_nonneg (ind_nonneg _) (ind_nonneg _)

/-- The weight after one more key is used. -/
noncomputable def touch (t : Tab C.P.lam 128) (k : C.Key) (x : Tgt C) (E : C.Ciph) : Rat :=
  wgt t x E + ind ((∀ e ∈ t, e.k ≠ k) ∧ Off x E k)

theorem touch_le (hP : ParamsOK C.P) (hm : mm C < 2 ^ 128) {t : Tab C.P.lam 128} (ht : WF t) (k) {x : Tgt C}
    (hx : Good C x.n) : cexp t (touch t k x) ≤ cexp t (wgt t x) + cc C := by
  unfold touch
  rw [cexp_add]
  refine Rat.add_le_add_left.2 ?_
  by_cases h : ∀ e ∈ t, e.k ≠ k
  · exact Rat.le_trans (cexp_mono fun _ _ _ => ind_mono fun q => q.2) (off_le hP hm ht hx h)
  · exact cexp_le ht fun _ _ _ => by rw [ind_false fun q => h q.1]; exact cc_nonneg hm

theorem le_touch {t : Tab C.P.lam 128} {k x E} {P : Prop} (h : P → Off x E k ∨ ∃ e ∈ t, Off x E e.k) :
    ind P + ind (On x E) ≤ touch t k x E := by
  have h1 : ind P ≤ _ := Rat.le_trans (ind_mono (q := (∃ e ∈ t, Off x E e.k) ∨ ((∀ e ∈ t, e.k ≠ k) ∧ Off x E k)) fun p => by
    rcases h p with h | h
    · by_cases q : ∀ e ∈ t, e.k ≠ k
      · exact .inr ⟨q, h⟩
      · simp only [ne_eq, Classical.not_forall, Classical.not_not] at q
        obtain ⟨e, he, rfl⟩ := q
        exact .inl ⟨e, he, h⟩
    · exact .inl h) (ind_or_le _ _)
  unfold touch wgt; grind

theorem mk_k {κ n} (c : CipherQ κ n) (a) : (mk c a).k = c.key := by unfold mk; split <;> rfl

theorem step_le (hP : ParamsOK C.P) (hm : mm C < 2 ^ 128) {t : Tab C.P.lam 128} (ht : WF t) (c) {x : Tgt C}
    (hx : Good C x.n) : (lazyE c t).expect (fun r => cexp r.2 (wgt r.2 x)) ≤ cexp t (wgt t x) + cc C := by
  refine Rat.le_trans ?_ (touch_le hP hm ht c.key hx)
  rw [cexp_step ht c fun _ => touch t c.key x]
  refine expect_mono_on (all_lazyE ht c) fun r ⟨_, _, h⟩ => cexp_mono fun E _ _ => le_touch ?_
  rintro ⟨e, he, ho⟩
  rcases h with h | ⟨-, -, h⟩ <;> rw [h] at he
  · exact .inr ⟨e, he, ho⟩
  · rcases List.mem_cons.1 he with rfl | he
    · exact .inl (mk_k c _ ▸ ho)
    · exact .inr ⟨e, he, ho⟩

noncomputable def hand (H : D4 C → C.Ans) : Handler C.SprSig Sig.empty (List (SprCall C) × Cache C.P.M) :=
  comp C.sprOracles (eagerRO (enc4 C) H)

theorem hand_ro (q s c) : hand H (.ro q) (s, c) = (eagerRO (enc4 C) H q c).bind fun r => .pure (r.1, (s, r.2)) := by
  simp [hand, comp, sprOracles, sprAnswer]
  erw [simulate_ask]

theorem hand_new (mu δ s c) : hand H (.new mu δ) (s, c) = (bits 128).bind fun p =>
    (vec (bits C.P.lam) (C.revealed δ).length).bind fun v => .pure ((p, v.toList), (⟨mu, δ, p, v.toList⟩ :: s, c)) := by
  simp [hand, comp, sprOracles, sprAnswer, simulate_vec (simulate_bits _ _ _)]

abbrev St (C : Ctx) := (List (SprCall C) × Cache C.P.M) × Tab C.P.lam 128

noncomputable def Phi (H : D4 C → C.Ans) (K qs : Nat) (s : St C) : Rat := Lam H K qs s.1.1 fun x => cexp s.2 (wgt s.2 x)

def cls (C : Ctx) : Bool → (C.SprSig.cipher C.P.lam 128).Q → Bool
  | true => Sum.isRight
  | false => Sum.elim C.isSprNew fun _ => false

def I (qs : Nat) (s : St C) (n : Bool → Nat) : Prop :=
  WF s.2 ∧ s.1.1.length + n false ≤ qs ∧ ∀ c ∈ s.1.1, c.nodes.length = (C.revealed c.δ).length

theorem inv_step (q) (s : St C) (n) (h : I qs s n) (hn : ∀ i, cls C i q → 1 ≤ n i) :
    All (fun r => I qs r.2 (decBudget (cls C) q n)) (withLazy (hand H) q s) := by
  obtain ⟨⟨l, c⟩, t⟩ := s
  rcases q with (q | ⟨mu, δ⟩) | q
  · simp only [withLazy, hand_ro, bind_assoc', pure_bind']
    exact all_bind.2 (all_of_forall (fun r => h) _)
  · simp only [withLazy, hand_new, bind_assoc', pure_bind']
    refine all_bind.2 (all_of_forall (fun p => all_bind.2 (all_of_forall (fun v => ⟨h.1, ?_, ?_⟩) _)) _)
    · have := hn false rfl
      have := h.2.1
      show (l.length + 1) + (n false - 1) ≤ qs
      dsimp only at this; omega
    · intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · simp
      · exact h.2.2 c hc
  · exact all_bind.2 ((all_lazyE h.1 q).mono fun r hr => ⟨hr.1, h.2⟩)

theorem phi_step (hP : ParamsOK C.P) (hm : mm C < 2 ^ 128) (hK : 1 ≤ K) (hH : ¬FatK K H) (q) (s : St C) (n)
    (h : I qs s n) (hn : ∀ i, cls C i q → 1 ≤ n i) :
    (withLazy (hand H) q s).expect (fun r => Phi H K qs r.2) ≤ Phi H K qs s +
      lsum [true] fun i => if cls C i q then (qs * K * (pairs C).length : Nat) * cc C else 0 := by
  obtain ⟨⟨l, c⟩, t⟩ := s
  rcases q with (q | ⟨mu, δ⟩) | q
  · simp only [withLazy, hand_ro, bind_assoc', pure_bind', expect_bind, expect_pure, Phi, expect_const, lsum, cls]
    simp
  · simp only [withLazy, hand_new, bind_assoc', pure_bind', expect_bind, expect_pure, Phi, lsum, cls, expect_bits,
      (isUnif_bits _).vec _ _, Lam, avg_add, avg_const]
    have h1 := act_le hH mu δ (F := fun x => cexp t (wgt t x)) fun x => cexp_nonneg (wgt_nonneg t x)
    have := hn false rfl
    have := h.2.1
    have e : (qs - l.length) * K = (qs - (l.length + 1)) * K + K := by
      rw [← Nat.succ_mul]; congr 1; dsimp only at this; omega
    simp only [List.length_cons, e, Rat.natCast_add]
    simp; grind
  · simp only [withLazy, expect_bind, expect_pure, Phi, lsum, cls, Lam_expect]
    have := Lam_add_le (H := H) hP hK (l := l) (qs := qs) (by have := h.2.1; dsimp only at this; omega) (cc_nonneg hm)
      fun x hx => step_le hP hm h.1 q hx
    simpa using this

theorem phi_init (hP : ParamsOK C.P) (hm : mm C < 2 ^ 128) (hK : 1 ≤ K) :
    Phi H K qs (([], []), []) ≤ (qs * K * (pairs C).length : Nat) * (C.D * cc C) := by
  have := Lam_add_le (H := H) hP hK (l := []) (qs := qs) (Nat.zero_le _) (F := fun x => cexp [] (wgt [] x))
    (G := fun _ => 0) (Rat.mul_nonneg Rat.natCast_nonneg (cc_nonneg hm)) fun x hx => by
      rw [Rat.zero_add]
      refine Rat.le_trans (cexp_mono fun E _ _ => ?_) (on_le hP hm hx)
      unfold wgt; rw [ind_false (by simp), Rat.zero_add]; exact Rat.le_refl
  simpa [Lam, virt, avg_zero, lsum_zero, lsum, Phi] using this

/-- The weight when every key counts. -/
noncomputable def full (x : Tgt C) (E : C.Ciph) : Rat := lsum Enum.elems (fun k => ind (Off x E k)) + ind (On x E)

theorem full_nonneg (x) (E : C.Ciph) : 0 ≤ full x E :=
  Rat.add_nonneg (lsum_nonneg fun _ _ => ind_nonneg _) (ind_nonneg _)

theorem touch_full (k x) (E : C.Ciph) : touch [] k x E ≤ full x E := by
  have h1 := le_lsum_of_mem (f := fun k => ind (Off x E k)) (fun _ _ => ind_nonneg _) (Enum.complete k)
  have h2 : ind ((∀ e ∈ ([] : Tab C.P.lam 128), e.k ≠ k) ∧ Off x E k) ≤ ind (Off x E k) := ind_mono fun h => h.2
  unfold touch wgt full
  rw [ind_false (p := ∃ e ∈ _, _) (by simp)]
  grind

noncomputable def Psi (H : D4 C → C.Ans) (K qs : Nat) (s : St C) : Rat := Lam H K qs s.1.1 fun x => cexp s.2 (full x)

theorem psi_step (hH : ¬FatK K H) (q) (s : St C) (n) (h : I qs s n) (hn : ∀ i, cls C i q → 1 ≤ n i) :
    (withLazy (hand H) q s).expect (fun r => Psi H K qs r.2) ≤ Psi H K qs s +
      lsum ([] : List Bool) fun i => if cls C i q then 0 else 0 := by
  obtain ⟨⟨l, c⟩, t⟩ := s
  rcases q with (q | ⟨mu, δ⟩) | q
  · simp only [withLazy, hand_ro, bind_assoc', pure_bind', expect_bind, expect_pure, Psi, expect_const, lsum]
    simp
  · simp only [withLazy, hand_new, bind_assoc', pure_bind', expect_bind, expect_pure, Psi, lsum, expect_bits,
      (isUnif_bits _).vec _ _, Lam, avg_add, avg_const]
    have h1 := act_le hH mu δ (F := fun x => cexp t (full x)) fun x => cexp_nonneg (full_nonneg x)
    have := hn false rfl
    have := h.2.1
    have e : (qs - l.length) * K = (qs - (l.length + 1)) * K + K := by
      rw [← Nat.succ_mul]; congr 1; dsimp only at this; omega
    simp only [List.length_cons, e, Rat.natCast_add]
    simp; grind
  · simp only [withLazy, expect_bind, expect_pure, Psi, lsum, Lam_expect]
    rw [show (fun x => (lazyE q t).expect fun a => cexp a.2 (full x)) = fun x => cexp t (full x) from
      funext fun x => (cexp_step h.1 q fun _ => full x).symm, Rat.add_zero]
    exact Rat.le_refl

theorem psi_init (hP : ParamsOK C.P) (hm : mm C < 2 ^ 128) (hK : 1 ≤ K) :
    Psi H K qs (([], []), []) ≤ (qs * K * (pairs C).length : Nat) * (((2 ^ C.P.lam : Nat) + C.D) * cc C) := by
  have := Lam_add_le (H := H) hP hK (l := []) (qs := qs) (Nat.zero_le _) (F := fun x => cexp [] (full x))
    (G := fun _ => 0) (c := ((2 ^ C.P.lam : Nat) + C.D) * cc C)
    (Rat.mul_nonneg (Rat.add_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (cc_nonneg hm)) fun x hx => by
      have a := lsum_le_length_mul (l := (Enum.elems : List C.Key)) fun k _ => off_le hP hm WF.nil hx (k' := k) (by simp)
      have b := on_le hP hm hx
      rw [show (Enum.elems : List C.Key).length = 2 ^ C.P.lam from card_bitVec _] at a
      unfold full
      rw [cexp_add, cexp_lsum]
      grind
  simpa [Lam, virt, avg_zero, lsum_zero, lsum, Psi] using this

end Faest.Ideal.Spr
