import Faest.Proof.IdealBaseSym
import Faest.Proof.ProbSim
import Faest.Proof.ProbAtMost
/-! The ideal cipher conditioned on a table of pairs, and lazy sampling. -/
namespace Faest.Ideal
open Prog hiding pure bind
variable {κ n : Nat} {S : Sig} {α β σ : Type}

structure Ent (κ n : Nat) where
  fwd : Bool
  k : BitVec κ
  x : BitVec n
  y : BitVec n

abbrev Tab (κ n : Nat) := List (Ent κ n)

def Clash (e e' : Ent κ n) : Prop := e.k = e'.k ∧ (e.x = e'.x ∨ e.y = e'.y)
def WF (t : Tab κ n) : Prop := t.Pairwise fun e e' => ¬Clash e e'
def Valid (E : Cipher κ n) : Prop := ∀ k x, E.dec k (E.enc k x) = x ∧ E.enc k (E.dec k x) = x
def Agrees (E : Cipher κ n) (t : Tab κ n) : Prop := ∀ e ∈ t, E.enc e.k e.x = e.y

/-- Entries under key `k`. -/
def cnt (k : BitVec κ) (t : Tab κ n) : Nat := t.countP (·.k = k)

noncomputable def wt (t : Tab κ n) : Rat := icm fun E => ind (Agrees E t)
/-- Expectation conditioned on `t`. -/
noncomputable def cexp (t : Tab κ n) (f : Cipher κ n → Rat) : Rat := icm (fun E => ind (Agrees E t) * f E) / wt t

def find (c : CipherQ κ n) (t : Tab κ n) : Option (BitVec n) :=
  (t.find? fun e => e.k = c.key ∧ (if c.fwd then e.x else e.y) = c.blk).map fun e => if c.fwd then e.y else e.x
def mk (c : CipherQ κ n) (a : BitVec n) : Ent κ n := if c.fwd then ⟨true, c.key, c.blk, a⟩ else ⟨false, c.key, a, c.blk⟩
/-- The answers that are taken. -/
def used (c : CipherQ κ n) (t : Tab κ n) : List (BitVec n) :=
  (t.filter (·.k = c.key)).map fun e => if c.fwd then e.y else e.x

def lazyE (c : CipherQ κ n) (t : Tab κ n) : Prog Sig.empty (BitVec n × Tab κ n) :=
  match find c t with
  | some a => .pure (a, t)
  | none => (permStep n (used c t)).bind fun a => .pure (a, mk c a :: t)

/-- `h` for the queries to `S`, lazy sampling for the cipher. -/
def withLazy (h : Handler S Sig.empty σ) : Handler (S.cipher κ n) Sig.empty (σ × Tab κ n)
  | .inl q, (s, t) => (h q s).bind fun r => .pure (r.1, (r.2, t))
  | .inr c, (s, t) => (lazyE c t).bind fun r => .pure (r.1, (s, r.2))

/-- Forward calls on a list of points. -/
def reveal (k : BitVec κ) : List (BitVec n) → Tab κ n → Prog Sig.empty (List (BitVec n) × Tab κ n)
  | [], t => .pure ([], t)
  | x :: xs, t => (lazyE ⟨true, k, x⟩ t).bind fun r => (reveal k xs r.2).bind fun r' => .pure (r.1 :: r'.1, r'.2)

theorem all_valid : All Valid (idealCipher κ n) := Sym.all_perm κ n
theorem WF.nil : WF ([] : Tab κ n) := List.Pairwise.nil

theorem Valid.inj {E : Cipher κ n} (h : Valid E) {k x x'} (e : E.enc k x = E.enc k x') : x = x' := by
  rw [← (h k x).1, e, (h k x').1]

theorem agrees_cons {E : Cipher κ n} {e t} : Agrees E (e :: t) ↔ E.enc e.k e.x = e.y ∧ Agrees E t := List.forall_mem_cons

theorem wt_nonneg (t : Tab κ n) : 0 ≤ wt t := expect_nonneg _ fun _ => ind_nonneg _

theorem wt_nil : wt ([] : Tab κ n) = 1 := by
  rw [wt, icm, show (fun E : Cipher κ n => ind (Agrees E [])) = fun _ => 1 from funext fun _ => ind_true (by simp [Agrees]),
    expect_const]

theorem find_some {c : CipherQ κ n} {t a} (h : find c t = some a) :
    ∃ e ∈ t, e.k = c.key ∧ (if c.fwd then e.x else e.y) = c.blk ∧ (if c.fwd then e.y else e.x) = a := by
  obtain ⟨e, he, ha⟩ := Option.map_eq_some_iff.1 h
  have := List.find?_some he
  simp only [decide_eq_true_eq] at this
  exact ⟨e, List.mem_of_find?_eq_some he, this.1, this.2, ha⟩

theorem find_none {c : CipherQ κ n} {t} :
    find c t = none ↔ ∀ e ∈ t, e.k = c.key → (if c.fwd then e.x else e.y) ≠ c.blk := by
  simp only [find, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq, not_and]

theorem lazyE_hit {c : CipherQ κ n} {t a} (h : find c t = some a) : lazyE c t = .pure (a, t) := by
  rw [lazyE, h]

theorem lazyE_fresh {c : CipherQ κ n} {t} (h : find c t = none) :
    lazyE c t = (permStep n (used c t)).bind fun a => .pure (a, mk c a :: t) := by
  rw [lazyE, h]

theorem used_length (c : CipherQ κ n) (t) : (used c t).length = cnt c.key t := by
  simp [used, cnt, List.countP_eq_length_filter]

theorem mem_used {c : CipherQ κ n} {t a} :
    a ∈ used c t ↔ ∃ e ∈ t, e.k = c.key ∧ (if c.fwd then e.y else e.x) = a := by
  simp [used, and_assoc]

theorem used_nodup {t : Tab κ n} (h : WF t) (c) : (used c t).Nodup := by
  refine List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_ (h.filter _))
  intro a b ha hb hc e
  simp only [List.mem_filter, decide_eq_true_eq] at ha hb
  refine hc ⟨ha.2.trans hb.2.symm, ?_⟩
  split at e
  · exact .inr e
  · exact .inl e

theorem cnt_le {t : Tab κ n} (h : WF t) (k) : cnt k t ≤ 2 ^ n := by
  have := length_le_card (used_nodup h ⟨true, k, 0⟩)
  rwa [used_length, card_bitVec] at this

theorem cnt_lt_of_none {c : CipherQ κ n} {t} (h : WF t) (hc : find c t = none) : cnt c.key t < 2 ^ n := by
  have hn : (c.blk :: used ⟨!c.fwd, c.key, c.blk⟩ t).Nodup := by
    refine List.nodup_cons.2 ⟨fun hm => ?_, used_nodup h _⟩
    obtain ⟨e, he, hk, ha⟩ := mem_used.1 hm
    refine find_none.1 hc e he hk ?_
    cases hf : c.fwd <;> simpa [hf] using ha
  have := length_le_card hn
  rw [List.length_cons, used_length, card_bitVec] at this
  exact this

theorem wf_mk {c : CipherQ κ n} {t a} (h : WF t) (hc : find c t = none) (ha : a ∉ used c t) : WF (mk c a :: t) := by
  refine List.pairwise_cons.2 ⟨fun e he hx => ?_, h⟩
  have h1 := find_none.1 hc e he
  have h2 : e.k = c.key → (if c.fwd then e.y else e.x) ≠ a := fun hk e' => ha (mem_used.2 ⟨e, he, hk, e'⟩)
  unfold Clash mk at hx
  cases hf : c.fwd <;> simp only [hf, Bool.false_eq_true, ite_false, ite_true] at hx h1 h2 <;>
    rcases hx with ⟨hk, hx | hx⟩ <;> first | exact h1 hk.symm hx.symm | exact h2 hk.symm hx.symm

theorem mk_k (c : CipherQ κ n) (a) : (mk c a).k = c.key := by unfold mk; split <;> rfl

theorem enc_mk {E : Cipher κ n} (hE : Valid E) (c : CipherQ κ n) (a) :
    E.enc (mk c a).k (mk c a).x = (mk c a).y ↔ E.answer c = a := by
  unfold mk Cipher.answer
  cases c.fwd
  · exact ⟨fun h => by rw [← show E.enc c.key a = c.blk from h]; exact (hE _ _).1,
      fun h => by rw [← show E.dec c.key c.blk = a from h]; exact (hE _ _).2⟩
  · exact Iff.rfl

theorem answer_of_find {E : Cipher κ n} (hE : Valid E) {t} (h : Agrees E t) {c a} (hc : find c t = some a) :
    E.answer c = a := by
  obtain ⟨e, he, hk, hb, ha⟩ := find_some hc
  have := h e he
  unfold Cipher.answer
  cases hf : c.fwd <;> simp only [hf, Bool.false_eq_true, ite_false, ite_true] at hb ha ⊢
  · rw [← hb, ← ha, ← hk, ← this]; exact (hE _ _).1
  · rw [← hb, ← ha, ← hk, this]

theorem answer_unused {E : Cipher κ n} (hE : Valid E) {t} (h : Agrees E t) {c} (hc : find c t = none) :
    E.answer c ∉ used c t := fun hm => by
  obtain ⟨e, he, hk, ha⟩ := mem_used.1 hm
  refine find_none.1 hc e he hk ?_
  have := h e he
  unfold Cipher.answer at ha
  cases hf : c.fwd <;> simp only [hf, Bool.false_eq_true, ite_false, ite_true] at ha ⊢
  · rw [← this, ha, hk]; exact (hE _ _).2
  · exact hE.inj (by rw [this, ha, hk])

/-- Split by the answer to a new call. -/
theorem icm_split {t : Tab κ n} {c} (hc : find c t = none) (f : BitVec n → Cipher κ n → Rat) :
    icm (fun E => ind (Agrees E t) * f (E.answer c) E) =
      lsum (unusedG n (used c t)) fun a => icm fun E => ind (Agrees E (mk c a :: t)) * f a E := by
  unfold icm
  rw [← expect_lsum]
  refine expect_congr_on all_valid fun E hE => ?_
  by_cases h : Agrees E t
  · have hm := mem_unusedG.2 (answer_unused hE h hc)
    rw [lsum_congr (g := fun a => f (E.answer c) E * ind (a = E.answer c)), lsum_mul_left,
      lsum_ind_eq_of_nodup (nodup_unusedG _ _), ind_true hm, ind_true h, Rat.mul_comm]
    intro a _
    by_cases e : a = E.answer c
    · rw [ind_true e, ind_true (agrees_cons.2 ⟨(enc_mk hE c a).2 e.symm, h⟩), e, Rat.mul_comm]
    · rw [ind_false e, ind_false fun h' => e ((enc_mk hE c a).1 (agrees_cons.1 h').1).symm]; simp
  · rw [ind_false h, lsum_congr (g := fun _ => 0), lsum_zero, Rat.zero_mul]
    intro a _
    rw [ind_false fun h' => h (agrees_cons.1 h').2, Rat.zero_mul]

theorem wt_swap {t : Tab κ n} {b b' k x y y'} (hy : ∀ e ∈ t, e.k = k → e.y ≠ y ∧ e.y ≠ y') :
    wt (⟨b, k, x, y⟩ :: t) = wt (⟨b', k, x, y'⟩ :: t) := by
  let σ (a : BitVec n) := if a = y then y' else if a = y' then y else a
  have hσ : ∀ a, σ (σ a) = a := fun a => by simp only [σ]; grind
  have := Sym.icm_relabel k hσ fun F => ind (F k x = y ∧ ∀ e ∈ t, F e.k e.x = e.y)
  simp only [wt, Agrees, List.forall_mem_cons]
  rw [← this]
  congr 1; funext E
  refine ind_congr (and_congr ?_ (forall_congr' fun e => forall_congr' fun he => ?_))
  · simp only [σ]; grind
  · have := hy e he
    simp only [σ]; grind

theorem wt_cons {e : Ent κ n} {t : Tab κ n} (h : WF (e :: t)) : wt (e :: t) * (2 ^ n - cnt e.k t) = wt t := by
  obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
  have hc : find ⟨true, e.k, e.x⟩ t = none := find_none.2 fun e' he hk hx => h1 e' he ⟨hk.symm, .inl hx.symm⟩
  have := icm_split hc fun _ _ => 1
  simp only [Rat.mul_one] at this
  rw [show wt t = _ from this, lsum_congr (g := fun _ => wt (e :: t)), lsum_const, length_unusedG (used_nodup h2 _),
    used_length, Rat.mul_comm]
  · congr 1
    have := congrArg (Nat.cast : Nat → Rat) (Nat.sub_add_cancel (cnt_le h2 e.k))
    push_cast at this
    grind
  · intro a ha
    refine wt_swap fun e' he hk => ⟨fun hy => mem_unusedG.1 ha (mem_used.2 ⟨e', he, hk, hy⟩), fun hy => ?_⟩
    exact h1 e' he ⟨hk.symm, .inr hy.symm⟩

theorem wt_pos {t : Tab κ n} (h : WF t) : 0 < wt t := by
  induction t with
  | nil => rw [wt_nil]; decide
  | cons e t ih =>
    have h1 := ih (List.pairwise_cons.1 h).2
    have h2 := wt_cons h
    have h3 := wt_nonneg (e :: t)
    have : wt (e :: t) ≠ 0 := fun h0 => by rw [h0] at h2; grind
    grind

theorem cexp_nil (f : Cipher κ n → Rat) : cexp [] f = icm f := by
  rw [cexp, wt_nil, show (fun E : Cipher κ n => ind (Agrees E []) * f E) = f from
    funext fun _ => by rw [ind_true (by simp [Agrees]), Rat.one_mul]]
  grind

theorem cexp_mono {t : Tab κ n} {f g} (h : ∀ E, Valid E → Agrees E t → f E ≤ g E) : cexp t f ≤ cexp t g := by
  refine div_le_div_right' (wt_nonneg t) (expect_mono_on all_valid fun E hE => ?_)
  by_cases ha : Agrees E t
  · rw [ind_true ha, Rat.one_mul, Rat.one_mul]; exact h E hE ha
  · rw [ind_false ha, Rat.zero_mul, Rat.zero_mul]; exact Rat.le_refl

theorem cexp_congr {t : Tab κ n} {f g} (h : ∀ E, Valid E → Agrees E t → f E = g E) : cexp t f = cexp t g :=
  Rat.le_antisymm (cexp_mono fun E a b => h E a b ▸ Rat.le_refl) (cexp_mono fun E a b => h E a b ▸ Rat.le_refl)

theorem cexp_add (t : Tab κ n) (f g) : cexp t (fun E => f E + g E) = cexp t f + cexp t g := by
  simp only [cexp, icm, Rat.mul_add, expect_add, Rat.div_def, Rat.add_mul]

theorem cexp_mul_left (t : Tab κ n) (c : Rat) (f) : cexp t (fun E => c * f E) = c * cexp t f := by
  have e (a b : Rat) : a * (c * b) = c * (a * b) := by grind
  simp only [cexp, icm, e, expect_mul_left, Rat.div_def, Rat.mul_assoc]

theorem cexp_const {t : Tab κ n} (h : WF t) (c : Rat) : cexp t (fun _ => c) = c := by
  have := wt_pos h
  simp only [cexp, icm, Rat.mul_comm _ c, expect_mul_left]
  show c * wt t / wt t = c
  grind

theorem cexp_zero (t : Tab κ n) : cexp t (fun _ => 0) = 0 := by
  simp [cexp, icm, expect_const, Rat.div_def]

theorem cexp_nonneg {t : Tab κ n} {f} (h : ∀ E, 0 ≤ f E) : 0 ≤ cexp t f :=
  cexp_zero t ▸ cexp_mono fun E _ _ => h E

theorem cexp_le {t : Tab κ n} (ht : WF t) {f c} (h : ∀ E, Valid E → Agrees E t → f E ≤ c) : cexp t f ≤ c :=
  cexp_const ht c ▸ cexp_mono h

theorem cexp_lsum (t : Tab κ n) (l : List α) (f : Cipher κ n → α → Rat) :
    cexp t (fun E => lsum l (f E)) = lsum l fun a => cexp t fun E => f E a := by
  simp only [cexp, icm, ← lsum_mul_left, expect_lsum, lsum_div]

theorem cexp_avg [Enum α] (t : Tab κ n) (f : Cipher κ n → α → Rat) :
    cexp t (fun E => avg (f E)) = avg fun a => cexp t fun E => f E a := by
  simp only [cexp, icm, ← avg_mul_left, expect_avg_comm, avg_div]

theorem cexp_expect (t : Tab κ n) (p : Prog Sig.empty α) (f : Cipher κ n → α → Rat) :
    cexp t (fun E => p.expect (f E)) = p.expect fun a => cexp t fun E => f E a := by
  simp only [cexp, icm, ← expect_mul_left]
  rw [expect_comm]
  simp only [Rat.div_def, Rat.mul_comm _ (wt t)⁻¹, expect_mul_left]

theorem expect_lazyE_fresh {c : CipherQ κ n} {t} (h : WF t) (hc : find c t = none) (f) :
    (lazyE c t).expect f = lsum (unusedG n (used c t)) (fun a => f (a, mk c a :: t)) / (2 ^ n - cnt c.key t) := by
  rw [lazyE_fresh hc, expect_bind,
    expect_permStep_eq (used_nodup h c) (by rw [used_length]; exact cnt_lt_of_none h hc), used_length]
  rfl

theorem all_lazyE {t : Tab κ n} (h : WF t) (c) : All (fun r => WF r.2 ∧ find c r.2 = some r.1 ∧
    (r.2 = t ∨ find c t = none ∧ r.1 ∉ used c t ∧ r.2 = mk c r.1 :: t)) (lazyE c t) := by
  cases hc : find c t with
  | some a => rw [lazyE_hit hc]; exact ⟨h, hc, .inl rfl⟩
  | none =>
    rw [lazyE_fresh hc]
    refine (all_permStep (by rw [used_length]; exact cnt_lt_of_none h hc)).bind fun a ha =>
      ⟨wf_mk h hc ha, ?_, .inr ⟨rfl, ha, rfl⟩⟩
    unfold find mk
    cases c.fwd <;> simp

/-- One call is a martingale step. -/
theorem cexp_step {t : Tab κ n} (h : WF t) (c : CipherQ κ n) (f : BitVec n → Cipher κ n → Rat) :
    cexp t (fun E => f (E.answer c) E) = (lazyE c t).expect fun r => cexp r.2 (f r.1) := by
  cases hc : find c t with
  | some a => rw [lazyE_hit hc]; exact cexp_congr fun E hE ha => by rw [answer_of_find hE ha hc]
  | none =>
    rw [expect_lazyE_fresh h hc, cexp, icm_split hc, ← lsum_div, ← lsum_div]
    refine lsum_congr fun a ha => ?_
    have hw := wf_mk h hc (mem_unusedG.1 ha)
    have h1 := wt_cons hw
    have h2 := wt_pos hw
    have h3 := wt_pos h
    rw [mk_k] at h1
    simp only [cexp]
    rw [← h1, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
    grind

theorem all_withLazy (h : Handler S Sig.empty σ) (B : Prog (S.cipher κ n) α) (s) {t : Tab κ n} (ht : WF t) :
    All (fun r => WF r.2.2 ∧ t <:+ r.2.2) (B.simulate (withLazy h) (s, t)) := by
  refine all_simulate (I := fun r : σ × Tab κ n => WF r.2 ∧ t <:+ r.2) ?_ B ⟨ht, List.suffix_refl _⟩
  rintro (q | c) ⟨s, u⟩ ⟨h1, h2⟩
  · exact all_bind.2 (all_of_forall (fun _ => ⟨h1, h2⟩) _)
  · refine (all_lazyE h1 c).bind fun r ⟨h3, _, h4⟩ => ⟨h3, ?_⟩
    rcases h4 with h4 | ⟨_, _, h4⟩ <;> simp only [h4]
    · exact h2
    · exact h2.trans (List.suffix_cons _ _)

theorem lazyE_length (c : CipherQ κ n) (t) : All (fun r => r.2.length ≤ t.length + 1) (lazyE c t) := by
  cases hc : find c t with
  | some a => rw [lazyE_hit hc]; exact Nat.le_succ _
  | none => rw [lazyE_fresh hc]; exact all_bind.2 (all_of_forall (fun _ => Nat.le_refl _) _)

theorem withLazy_length (h : Handler S Sig.empty σ) {B : Prog (S.cipher κ n) α} {p} (hB : B.Calls p) (s) (t : Tab κ n) :
    All (fun r => r.2.2.length ≤ t.length + p) (B.simulate (withLazy h) (s, t)) := by
  unfold Calls at hB
  induction B generalizing p s t with
  | pure a => exact Nat.le_add_right _ _
  | unif m k ih => exact fun i => ih i (hB i) s t
  | query q k ih =>
    obtain ⟨h1, h2⟩ := atMost_query.1 hB
    cases q with
    | inl q => exact all_bind.2 (all_bind.2 (all_of_forall (fun r => ih _ (h2 _) _ _) _))
    | inr c =>
      have := h1 rfl
      refine all_bind.2 ((lazyE_length c t).bind fun r hr => (ih _ (h2 _) _ _).mono fun a ha => ?_)
      simp only [Sum.isRight, ite_true] at ha
      omega

/-- Eager and lazy sampling agree. -/
theorem lazy_eq (h : Handler S Sig.empty σ) (B : Prog (S.cipher κ n) α) (s) {t : Tab κ n} (ht : WF t)
    (g : α × σ → Cipher κ n → Rat) :
    cexp t (fun E => ((B.given E).simulate h s).expect fun r => g r E) =
      (B.simulate (withLazy h) (s, t)).expect fun r => cexp r.2.2 (g (r.1, r.2.1)) := by
  induction B generalizing s t with
  | pure a => rfl
  | unif m k ih =>
    show cexp t (fun E => (Prog.unif m fun i => ((k i).given E).simulate h s).expect _) =
      (Prog.unif m fun i => (k i).simulate _ _).expect _
    simp only [expect_unif, cexp_avg, ih _ _ ht]
  | query q k ih =>
    cases q with
    | inl q =>
      show cexp t (fun E => ((h q s).bind fun r => ((k r.1).given E).simulate h r.2).expect _) =
        (((h q s).bind fun r => .pure (r.1, (r.2, t))).bind _).expect _
      simp only [expect_bind, cexp_expect, ih _ _ ht, expect]
    | inr c =>
      show cexp t (fun E => (((k (E.answer c)).given E).simulate h s).expect _) =
        (((lazyE c t).bind fun r => .pure (r.1, (s, r.2))).bind _).expect _
      rw [cexp_step ht c fun a E => (((k a).given E).simulate h s).expect fun r => g r E]
      simp only [expect_bind, expect]
      exact expect_congr_on (all_lazyE ht c) fun r hr => ih _ _ hr.1

theorem all_reveal {t : Tab κ n} (h : WF t) (k xs) : All (fun r => WF r.2 ∧ r.1.length = xs.length ∧
    ∃ u, r.2 = u ++ t ∧ u.length ≤ xs.length ∧ ∀ e ∈ u, e.k = k ∧ e.x ∈ xs) (reveal k xs t) := by
  induction xs generalizing t with
  | nil => exact ⟨h, rfl, [], rfl, Nat.le_refl _, by simp⟩
  | cons x xs ih =>
    refine (all_lazyE h _).bind fun r ⟨h1, _, h2⟩ => (ih h1).bind fun r' ⟨h3, h4, u, h5, h6, h7⟩ =>
      ⟨h3, by simp [h4], ?_⟩
    rcases h2 with h2 | ⟨_, _, h2⟩
    · exact ⟨u, h2 ▸ h5, by simp; omega, fun e he => ⟨(h7 e he).1, .tail _ (h7 e he).2⟩⟩
    · refine ⟨u ++ [mk ⟨true, k, x⟩ r.1], by simp [h5, h2], by simp; omega, fun e he => ?_⟩
      rcases List.mem_append.1 he with he | he
      · exact ⟨(h7 e he).1, .tail _ (h7 e he).2⟩
      · rw [List.mem_singleton.1 he]; exact ⟨rfl, .head _⟩

theorem cexp_reveal {t : Tab κ n} (h : WF t) (k xs) (f : List (BitVec n) → Cipher κ n → Rat) :
    cexp t (fun E => f (xs.map (E.enc k)) E) = (reveal k xs t).expect fun r => cexp r.2 (f r.1) := by
  induction xs generalizing t f with
  | nil => rfl
  | cons x xs ih =>
    refine (cexp_step h ⟨true, k, x⟩ fun a E => f (a :: xs.map (E.enc k)) E).trans ?_
    simp only [reveal, expect_bind, expect]
    exact expect_congr_on (all_lazyE h _) fun r hr => ih hr.1 fun l => f (r.1 :: l)

theorem inv_anti {a b : Rat} (ha : 0 < a) (h : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := by grind
  have c := Rat.mul_le_mul_of_nonneg_left h
    (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.2 ha)) (Rat.le_of_lt (Rat.inv_pos.2 hb)))
  rwa [Rat.mul_assoc _ _ b, Rat.inv_mul_cancel b (by grind), Rat.mul_comm a⁻¹, Rat.mul_assoc,
    Rat.inv_mul_cancel a (by grind), Rat.mul_one, Rat.mul_one] at c

/-- Values at new points are hard to guess. -/
theorem cexp_window {t : Tab κ n} (h : WF t) {k} {xs : List (BitVec n)} (hx : xs.Nodup)
    (hf : ∀ e ∈ t, e.k = k → e.x ∉ xs) {m : Nat} (hm : cnt k t + xs.length ≤ m + 1) (hn : m < 2 ^ n) (ys) :
    cexp t (fun E => ind (xs.map (E.enc k) = ys)) ≤ 1 / (2 ^ n - m) ^ xs.length := by
  have hM : (0 : Rat) < 2 ^ n - m := by
    have := Rat.natCast_lt_natCast.2 hn; push_cast at this; grind
  generalize hd : (2 ^ n - m : Rat) = d at *
  induction xs generalizing t ys with
  | nil =>
    exact cexp_le h fun _ _ _ => by
      rw [List.length_nil, Rat.pow_zero, show (1 / 1 : Rat) = 1 by grind]; exact ind_le_one _
  | cons x xs ih =>
    obtain ⟨hx1, hx2⟩ := List.nodup_cons.1 hx
    have hc : find ⟨true, k, x⟩ t = none := find_none.2 fun e he hk hx => hf e he hk ((show e.x = x from hx) ▸ .head _)
    have hp : (0 : Rat) < d ^ xs.length := Rat.pow_pos hM
    have hq : (0 : Rat) ≤ 1 / d ^ xs.length := by rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.2 hp)
    refine Rat.le_trans (b := (lazyE ⟨true, k, x⟩ t).expect fun r => cexp r.2 fun E => ind (r.1 :: xs.map (E.enc k) = ys))
      (by rw [← cexp_step h ⟨true, k, x⟩ fun a E => ind (a :: xs.map (E.enc k) = ys)]; exact Rat.le_refl) ?_
    rw [expect_lazyE_fresh h hc]
    have hd' : d ≤ 2 ^ n - cnt k t := by
      have := Rat.natCast_le_natCast.2 (show cnt k t ≤ m by simp at hm; omega); grind
    have hs : lsum (unusedG n (used ⟨true, k, x⟩ t)) (fun a => cexp (mk ⟨true, k, x⟩ a :: t)
        fun E => ind (a :: xs.map (E.enc k) = ys)) ≤ 1 / d ^ xs.length := by
      refine Rat.le_trans (lsum_mono (g := fun a => 1 / d ^ xs.length * ind (a = ys.headD 0)) fun a ha => ?_) ?_
      · have hw := wf_mk h hc (mem_unusedG.1 ha)
        by_cases e : a = ys.headD 0
        · rw [ind_true e, Rat.mul_one]
          refine Rat.le_trans (cexp_mono fun E _ _ => ind_mono fun e => by rw [← e]; rfl) (ih hw hx2 ?_ ?_ ys.tail)
          · intro e he hk
            rcases List.mem_cons.1 he with rfl | he
            · exact hx1
            · exact fun hm => hf e he hk (.tail _ hm)
          · simp only [cnt, List.countP_cons, List.length_cons] at hm ⊢
            split <;> omega
        · rw [ind_false e, Rat.mul_zero]
          exact cexp_le hw fun E _ _ => by
            rw [ind_false fun e' => e (by rw [← e']; rfl)]; exact Rat.le_refl
      · rw [lsum_mul_left, lsum_ind_eq_of_nodup (nodup_unusedG _ _)]
        have := Rat.mul_le_mul_of_nonneg_left (ind_le_one (ys.headD 0 ∈ unusedG n (used ⟨true, k, x⟩ t))) hq
        rwa [Rat.mul_one] at this
    refine Rat.le_trans (div_le_div_right' (by grind) hs) ?_
    have hi := inv_anti hM hd'
    have := Rat.mul_le_mul_of_nonneg_left hi hq
    simp only [List.length_cons, Rat.pow_succ, Rat.div_def, Rat.inv_mul_rev] at this ⊢
    grind

theorem given_bind (B : Prog (S.cipher κ n) α) (f : α → Prog (S.cipher κ n) β) (E) :
    (B.bind f).given E = (B.given E).bind fun a => (f a).given E := lift_bind _ _ _

end Faest.Ideal
