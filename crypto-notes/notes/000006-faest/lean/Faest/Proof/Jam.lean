import Faest.Proof.Early
import Faest.Proof.SanityWin
import Faest.Proof.ProbSim
/-! The probability that some search for a counter fails, against any sequence of queries. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable {C : Ctx} {α β σ : Type} {S : Sig}

/-- The search for a counter after the prefix `P`. -/
def search (C : Ctx) (P : Bits) : (fuel ctr : Nat) → Prog C.O (Option (C.Key × BitVec 32))
  | 0, _ => .pure none
  | fuel + 1, ctr =>
    (C.hash .H23 (P ++ toBits (BitVec.ofNat 32 ctr)) C.P.lam).bind fun ch3 =>
      if C.admissible ch3 then .pure (some (ch3, BitVec.ofNat 32 ctr)) else search C P fuel (ctr + 1)

theorem grind_eq (ch2 : C.Ch2) (a : List C.K) (fuel ctr : Nat) :
    C.grind ch2 a fuel ctr = C.search (toBits ch2 ++ bitsK a) fuel ctr := by
  induction fuel generalizing ctr with
  | zero => rfl
  | succ fuel ih => simp only [grind, search, z3, ih]

theorem noCoin_search (P : Bits) (fuel ctr : Nat) : NoCoin (C.search P fuel ctr) := by
  induction fuel generalizing ctr with
  | zero => trivial
  | succ fuel ih =>
    refine NoCoin.bind (fun _ => trivial) fun _ => ?_
    split
    · trivial
    · exact ih _

theorem search_none (P : Bits) (fuel ctr : Nat) (hf : ctr + fuel ≤ 2 ^ 32) (c : Cache C.P.M)
    (hc : ∀ j, ctr ≤ j → j < 2 ^ 32 → c.lookup ⟨.H23, P ++ toBits (BitVec.ofNat 32 j)⟩ = none) :
    wp (C.search P fuel ctr) c (fun r => ind (r.1 = none)) = (1 - C.padm) ^ fuel := by
  induction fuel generalizing ctr c with
  | zero => simp [search, ind_true]
  | succ fuel ih =>
    have hreg := Reg.setWidth (m := C.P.M) (n := C.P.lam) (by unfold Params.M; omega)
    rw [search, Ctx.hash, bind_assoc', wp_bind, wp_ask_miss (hc ctr (Nat.le_refl _) (by omega))]
    rw [avg_congr (g := fun x : C.Ans =>
      (1 - C.padm) ^ fuel * (1 + (-1) * ind (C.admissible (x.setWidth _) = true)))]
    · rw [hreg fun y => (1 - C.padm) ^ fuel * (1 + (-1) * ind (C.admissible y = true)), avg_mul_left, avg_add,
        avg_mul_left, avg_const, Rat.pow_succ]
      unfold padm; clear hc ih; grind
    · intro x
      simp only [pure_bind']
      split
      · next h => rw [wp_pure, ind_false (by simp), ind_true h]; clear hc ih; grind
      · next h =>
        rw [ih (ctr + 1) (by omega), ind_false h]; · clear hc ih; grind
        intro j h1 h2
        rw [lookup_cons_ne, hc j (by omega) h2]
        intro e
        have := ofNat32_inj h2 (by omega) (toBits_injective (List.append_cancel_left (congrArg Query.inp e)))
        omega

/-- All `2^32` counters, kept folded. -/
@[irreducible] def full (C : Ctx) (P : Bits) : Prog C.O (Option (C.Key × BitVec 32)) := C.search P (2 ^ 32) 0
theorem full_eq (P : Bits) : C.search P (2 ^ 32) 0 = C.full P := by rw [full]
@[irreducible] noncomputable def miss (C : Ctx) : Rat := (1 - C.padm) ^ 2 ^ 32
theorem miss_eq : (1 - C.padm) ^ 2 ^ 32 = C.miss := by rw [miss]
theorem miss_nonneg : 0 ≤ C.miss := by
  rw [← miss_eq]
  have : C.padm ≤ 1 := avg_le fun _ => ind_le_one _
  exact Rat.pow_nonneg (by grind)

/-- Every counter after `P` has been tried and rejected. -/
def Dead (C : Ctx) (P : Bits) (c : Cache C.P.M) : Prop := evalIn c (C.full P) = some none
def Jammed (C : Ctx) (n : Nat) (c : Cache C.P.M) : Prop := ∃ P : Bits, P.length = n ∧ C.Dead P c

theorem Jammed.ext {n} {c c' : Cache C.P.M} (h : C.Jammed n c) (e : Ext c c') : C.Jammed n c' :=
  let ⟨P, h1, h2⟩ := h; ⟨P, h1, (evalIn_ext e h2).1⟩

/-- The probability that the search after `P` fails, given the cache. -/
noncomputable def risk (C : Ctx) (P : Bits) (c : Cache C.P.M) : Rat := wp (C.full P) c fun r => ind (r.1 = none)

theorem risk_nonneg (P c) : 0 ≤ C.risk P c := wp_nonneg _ _ fun _ => ind_nonneg _
theorem risk_dead {P c} (h : C.Dead P c) : C.risk P c = 1 := by rw [risk, wp_of_evalIn h]; exact ind_true rfl
theorem risk_step (P) {c : Cache C.P.M} {q} (h : c.lookup q = none) : (avg fun a => C.risk P ((q, a) :: c)) = C.risk P c :=
  (Transfer.wp_early _ (fun o => ind (o = none)) h).symm
theorem risk_fresh {P} {c : Cache C.P.M} (h : ∀ x : BitVec 32, c.lookup ⟨.H23, P ++ toBits x⟩ = none) : C.risk P c = C.miss := by
  rw [risk, ← full_eq, ← miss_eq]; exact search_none P _ 0 (Nat.le_refl _) c fun _ _ _ => h _

theorem wp_martingale {m} {Φ : Cache m → Rat} (h : ∀ c q, c.lookup q = none → (avg fun a => Φ ((q, a) :: c)) = Φ c)
    (p : Prog (RO m) α) (c) : wp p c (fun r => Φ r.2) = Φ c := by
  induction p generalizing c with
  | pure a => rfl
  | unif n k ih => simp only [wp_unif, ih, avg_const]
  | query q k ih =>
    change wp ((ask (S := RO m) q).bind k) c _ = _
    simp only [wp_bind, ih]
    cases hq : c.lookup q with
    | some a => rw [wp_ask_hit hq]
    | none => rw [wp_ask_miss hq]; exact h c q hq

theorem dead_le {L : List Bits} {P c} (hP : P ∈ L) (h : C.Dead P c) : 1 ≤ lsum L fun P => C.risk P c :=
  risk_dead h ▸ le_lsum_of_mem (f := fun P => C.risk P c) (fun P _ => risk_nonneg P c) hP

/-- A union bound over all prefixes of length `n`. -/
theorem wp_jammed (p : Prog C.O α) (n : Nat) :
    wp p [] (fun r => ind (C.Jammed n r.2)) ≤ 2 ^ n * (1 - C.padm) ^ 2 ^ 32 := by
  let L : List Bits := (Enum.elems : List (BitVec n)).map toBits
  have h := wp_martingale (Φ := fun c => lsum L fun P => C.risk P c)
    (fun c q hq => by rw [avg_lsum]; exact lsum_congr fun P _ => risk_step P hq) p []
  have len : L.length = 2 ^ n := by rw [List.length_map]; exact card_bitVec n
  rw [lsum_congr (g := fun _ => C.miss) fun P _ => risk_fresh fun _ => rfl, lsum_const, len] at h
  rw [miss_eq, ← show ((2 ^ n : Nat) : Rat) = 2 ^ n by simp, ← h]
  refine wp_mono _ _ fun r => ind_le_of (lsum_nonneg fun P _ => risk_nonneg _ _) fun ⟨P, h1, h2⟩ => dead_le ?_ h2
  exact List.mem_map.2 ⟨ofBits n P, Enum.complete _, toBits_ofBits h1⟩

/-! ### A union bound over the prefixes that were touched -/

def stem (x : Bits) : Bits := x.take (x.length - 32)
theorem stem_append (P : Bits) (x : BitVec 32) : stem (P ++ toBits x) = P := by simp [stem]

def stems {m} : Cache m → List Bits
  | [] => []
  | (q, _) :: c => if q.tag = .H23 ∧ stem q.inp ∉ stems c then stem q.inp :: stems c else stems c

theorem mem_stems {m} {c : Cache m} {x a} (h : c.lookup ⟨.H23, x⟩ = some a) : stem x ∈ stems c := by
  replace h := mem_of_lookup h
  induction c with
  | nil => cases h
  | cons e c ih =>
    obtain ⟨q, b⟩ := e
    rcases List.mem_cons.1 h with e | h
    · cases e; simp only [stems, true_and]; split
      · exact List.mem_cons_self
      · next h => exact Classical.not_not.1 h
    · have := ih h; simp only [stems]; split
      · exact List.mem_cons_of_mem _ this
      · exact this

theorem Dead.mem {P} {c : Cache C.P.M} (h : C.Dead P c) : P ∈ stems c := by
  rw [Dead, ← full_eq, show 2 ^ 32 = (2 ^ 32 - 1) + 1 by decide] at h
  generalize 2 ^ 32 - 1 = n at h
  rw [search] at h
  obtain ⟨_, h, _⟩ := evalIn_bind_eq_some.1 h
  obtain ⟨a, h, _⟩ := evalIn_hash.1 h
  exact stem_append P _ ▸ mem_stems h

theorem wp_touched {p : Prog C.O α} {N : Nat} (h : All (fun r => (stems r.2).length ≤ N) (Faest.run p [])) (n) :
    wp p [] (fun r => ind (C.Jammed n r.2)) ≤ N * (1 - C.padm) ^ 2 ^ 32 := by
  have mart := wp_martingale (Φ := fun c => (lsum (stems c) fun P => C.risk P c) + (-C.miss) * (stems c).length)
    (fun c q hq => by
      have step : (avg fun a => lsum (stems c) fun P => C.risk P ((q, a) :: c)) = lsum (stems c) fun P => C.risk P c := by
        rw [avg_lsum]; exact lsum_congr fun P _ => risk_step P hq
      simp only [stems]
      split
      · next h =>
        have : C.risk (stem q.inp) c = C.miss := risk_fresh fun x => by
          cases e : c.lookup ⟨.H23, stem q.inp ++ toBits x⟩ with
          | none => rfl
          | some a => exact (h.2 (stem_append (stem q.inp) x ▸ mem_stems e)).elim
        simp only [lsum_cons, avg_add, avg_const, step, risk_step _ hq, this, List.length_cons]
        push_cast; grind
      · simp only [avg_add, avg_const, step]) p []
  simp only [stems, lsum_nil, List.length_nil] at mart
  have z : (0 : Rat) + -C.miss * (0 : Nat) = 0 := by simp
  rw [z] at mart
  rw [miss_eq, ← Rat.add_zero (N * C.miss), ← mart, ← wp_const p [] (N * C.miss), ← wp_add]
  refine wp_mono_on h fun r hr => ?_
  have a := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 hr) (miss_nonneg (C := C))
  have b : ind (C.Jammed n r.2) ≤ lsum (stems r.2) fun P => C.risk P r.2 :=
    ind_le_of (lsum_nonneg fun P _ => risk_nonneg _ _) fun ⟨P, _, h2⟩ => dead_le h2.mem h2
  grind

/-- `p` touches at most `n` new prefixes. -/
def Touch {m} (p : Prog (RO m) α) (n : Nat) : Prop :=
  ∀ c, All (fun r => (stems r.2).length ≤ (stems c).length + n) (Faest.run p c)

theorem Touch.start {m} {p : Prog (RO m) α} {n} (h : Touch p n) : All (fun r => (stems r.2).length ≤ n) (Faest.run p []) :=
  (h []).mono fun _ h => by simpa [stems] using h
theorem Touch.mono {m} {p : Prog (RO m) α} {n n'} (h : Touch p n) (hn : n ≤ n') : Touch p n' :=
  fun c => (h c).mono fun _ _ => by omega
theorem Touch.bind {m} {p : Prog (RO m) α} {g : α → Prog (RO m) β} {n n'} (h : Touch p n) (hg : ∀ a, Touch (g a) n') :
    Touch (p.bind g) (n + n') :=
  fun c => all_run_bind.2 ((h c).mono fun r _ => (hg r.1 r.2).mono fun _ _ => by omega)
theorem touch_pure {m} (a : α) (n) : Touch (m := m) (.pure a) n := fun _ => Nat.le_add_right _ _
theorem touch_ask {m} (q : Query) : Touch (ask (S := RO m) q) (if q.tag = .H23 then 1 else 0) := fun c =>
  all_run_ask (fun _ _ => Nat.le_add_right _ _) fun _ _ => by
    simp only [stems]; split <;> split <;> simp_all
theorem Touch.of_atMost {m} {p : Prog (RO m) α} {n} (h : AtMost (S := RO m) (hasTag .H23) p n) : Touch p n := by
  induction p generalizing n with
  | pure a => exact touch_pure _ _
  | unif k g ih => exact fun c i => ih i (h i) c
  | query q g ih =>
    obtain ⟨h1, h2⟩ := atMost_query.1 h
    refine ((touch_ask q).bind fun r => ih r (h2 r)).mono ?_
    by_cases e : q.tag = .H23 <;> simp [hasTag, e] at h1 ⊢; omega
theorem Touch.skip {m} {p : Prog (RO m) α} {g : α → Prog (RO m) β} {n} (h : AtMost (S := RO m) (hasTag .H23) p 0)
    (hg : ∀ a, Touch (g a) n) : Touch (p.bind g) n := ((Touch.of_atMost h).bind hg).mono (by omega)

theorem search_stems (P : Bits) (fuel ctr : Nat) (c : Cache C.P.M) :
    All (fun r => (stems r.2).length ≤ (stems c).length + if P ∈ stems c then 0 else 1) (Faest.run (C.search P fuel ctr) c) := by
  induction fuel generalizing ctr c with
  | zero => exact Nat.le_add_right _ _
  | succ fuel ih =>
    rw [search, Ctx.hash, bind_assoc', all_run_bind]
    have next (a : C.Ans) (c' : Cache C.P.M) (h1 : P ∈ stems c') : All (fun r => (stems r.2).length ≤ (stems c').length)
        (Faest.run ((Prog.pure (a.setWidth C.P.lam)).bind fun ch3 => if C.admissible ch3 then .pure (some (ch3, BitVec.ofNat 32 ctr))
          else C.search P fuel (ctr + 1)) c') := by
      rw [pure_bind']; split
      · exact Nat.le_refl _
      · simpa only [ite_eq_left h1, Nat.add_zero] using ih (ctr + 1) c'
    refine all_run_ask (fun a h => ?_) fun _ a => ?_
    · exact (next a c (stem_append P _ ▸ mem_stems h)).mono fun _ _ => by omega
    · have := mem_stems (lookup_cons_self ⟨.H23, P ++ toBits (BitVec.ofNat 32 ctr)⟩ a c)
      rw [stem_append] at this
      refine (next a _ this).mono fun r hr => Nat.le_trans hr ?_
      simp only [stems, stem_append, true_and]
      by_cases e : P ∈ stems c <;> simp [e]

theorem touch_search (P : Bits) (fuel ctr : Nat) : Touch (C.search P fuel ctr) 1 :=
  fun c => (search_stems P fuel ctr c).mono fun _ h => by split at h <;> omega

/-- An invariant of the handler's state, the cache and the remaining budgets. -/
theorem budget_run {m} {ι : Type} {h : Handler S (RO m) σ} (cls : ι → S.Q → Bool) (I : σ → Cache m → (ι → Nat) → Prop)
    (hI : ∀ q s c n, I s c n → (∀ i, cls i q → 1 ≤ n i) → All (fun r => I r.1.2 r.2 (decBudget cls q n)) (Faest.run (h q s) c))
    {A : Prog S α} {n} (hA : ∀ i, AtMost (cls i) A (n i)) {s c} (hs : I s c n) :
    All (fun r => ∃ n', I r.1.2 r.2 n') (Faest.run (A.simulate h s) c) := by
  rw [Faest.run, simulate_simulate, all_bind]
  exact budget_simulate (h := comp h lazyRO) cls (fun st n => I st.1 st.2 n)
    (fun q st n hi h1 => (all_comp h q st.1 st.2 _).2 (hI q st.1 st.2 n hi h1)) hA (s := (s, c)) hs

theorem touch_simulate {m} {h : Handler S (RO m) σ} {p₁ p₂ : S.Q → Bool} {n₁ n₂}
    (hh : ∀ q s, Touch (h q s) ((if p₁ q then 1 else 0) + if p₂ q then 1 else 0))
    {A : Prog S α} (h₁ : AtMost p₁ A n₁) (h₂ : AtMost p₂ A n₂) (s) : Touch (A.simulate h s) (n₁ + n₂) := by
  induction A generalizing s n₁ n₂ with
  | pure a => exact touch_pure _ _
  | unif j k ih => exact fun c i => ih i (h₁ i) (h₂ i) s c
  | query q k ih =>
    obtain ⟨a1, a2⟩ := atMost_query.1 h₁
    obtain ⟨b1, b2⟩ := atMost_query.1 h₂
    refine ((hh q s).bind fun r => ih r.1 (a2 _) (b2 _) r.2).mono ?_
    cases e1 : p₁ q <;> cases e2 : p₂ q <;> simp [e1, e2] at a1 b1 ⊢ <;> omega

theorem after {m} {P : β × Cache m → Prop} {p : Prog (RO m) α} {g : α → Prog (RO m) β} {c}
    (h : ∀ a c, All P (Faest.run (g a) c)) : All P (Faest.run (p.bind g) c) :=
  all_run_bind.2 (all_of_forall (fun r : α × Cache m => h r.1 r.2) _)

/-- If every failing call leaves a dead prefix, so does a failing run. -/
theorem jammed_simulate {h : Handler S C.O σ} {bad : σ → Prop} {n}
    (hh : ∀ q s c, All (fun r => bad r.1.2 → bad s ∨ C.Jammed n r.2) (Faest.run (h q s) c))
    (A : Prog S α) {s c} (hs : bad s → C.Jammed n c) :
    All (fun r => bad r.1.2 → C.Jammed n r.2) (Faest.run (A.simulate h s) c) :=
  (budget_run (ι := Empty) (fun e => nomatch e) (fun s c _ => bad s → C.Jammed n c)
    (fun q s c _ hi _ => ((hh q s c).and (run_suffix _ _)).mono fun _ hr hb =>
      (hr.1 hb).elim (fun b => (hi b).ext hr.2.2) id) (n := fun e => nomatch e) (fun e => nomatch e) hs).mono
    fun _ ⟨_, h⟩ => h

/-! ### The signer of v3 -/

theorem touch_sign (k : C.Key) (pk : PK C.P) (msg : Bits) (rho : C.Key) : Touch (C.sign k pk msg rho) 1 := by
  unfold sign
  generalize 2 ^ 32 = fuel
  simp only [bind_eq, pure_eq, grind_eq]
  refine .skip (atMost_hash ..) fun _ => .skip (atMost_hash ..) fun _ => .skip (atMost_hash ..) fun _ =>
    .skip (atMost_uhash _) fun _ => .skip (atMost_hashComs _) fun _ => .skip ?_ fun _ => .skip (atMost_hash ..) fun _ =>
    .skip (atMost_hash ..) fun _ => Touch.bind (n' := 0) (touch_search _ _ _) fun g => ?_
  · exact atMost_mapList (n := 0) fun _ _ => AtMost.bind0 (atMost_hash ..) fun _ => (atMost_hash ..).map _
  · match g with
    | none => exact touch_pure _ _
    | some (_, _) => exact touch_pure _ _

theorem jammed_of_grind {c : Cache C.P.M} {ch2 : C.Ch2} {a : Vector C.K 7}
    (h : evalIn c (C.grind ch2 a.toList (2 ^ 32) 0) = some none) : C.Jammed (10 * C.P.lam + 64) c :=
  ⟨toBits ch2 ++ bitsK a.toList, by simp; omega, by rwa [grind_eq, full_eq] at h⟩

theorem jammed_of_sign {c : Cache C.P.M} {k pk msg rho} (h : evalIn c (C.sign k pk msg rho) = some none) :
    C.Jammed (10 * C.P.lam + 64) c := by
  have key := @jammed_of_grind C c
  unfold sign at h
  generalize 2 ^ 32 = fuel at h key
  simp only [bind_eq, pure_eq, evalIn_bind_eq_some] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, g, hg, h⟩ := h
  rcases g with _ | ⟨_, _⟩
  · exact key hg
  · cases h

theorem sign_jams (k pk msg rho) (c : Cache C.P.M) :
    All (fun r => r.1 = none → C.Jammed (10 * C.P.lam + 64) r.2) (Faest.run (C.sign k pk msg rho) c) :=
  (run_evalIn (noCoin_sign k pk msg rho) c).mono fun _ hr e => jammed_of_sign (e ▸ hr)

end Ctx
end Faest
