import Proof.Dsa.Open
/-! # What the checker treats as public is the same in both executions -/
namespace PQ.Dsa
open Spec Spec.Dsa Math.Dsa Top
open Spec.Keccak (little)
variable [π : Perm]

variable {T : Target} {P : Params} {cm : List Nat → Common} {C : Ctx} {s : S} {τ υ : List Bytes} {D : List Seg}

variable {π}

theorem ownWindow_ok (v : Valid P) (h : Fine T P cm τ s) {x} : Tells T P cm τ (ownWindow T P cm s x) := fun c w e => by
  unfold ownWindow at e
  split at e
  · simp only [Bool.and_eq_true, List.any_eq_true] at e
    obtain ⟨⟨e1, e2⟩, n, -, e3⟩ := e
    obtain ⟨-, m, -, b, f, -⟩ := entryOk_ok h e3
    rw [short_bytes] at b f
    have sh := (short_of v b f).2
    obtain ⟨-, -, _, _, p, q, -⟩ := made1_ok h e1
    obtain ⟨-, -, _, _, p', q', -⟩ := made1_ok h e2
    simp only [Cond.Holds, iff_true, Str.nat, q]
    refine p.1.2 ?_
    change Below _ (bitUnpack (Str.bytes τ _) _ _)
    rw [q', show _ = bitPack (small (Str.bytes τ _)) _ _ from p' sh, bitUnpack_pack fun k hk => by
      have := sh k hk
      rcases v with rfl | rfl | rfl
      · rw [show bitlen (mldsa44.η + mldsa44.η) = 3 by decide, show mldsa44.η = 2 from rfl] at *; omega
      · rw [show bitlen (mldsa65.η + mldsa65.η) = 4 by decide, show mldsa65.η = 4 from rfl] at *; omega
      · rw [show bitlen (mldsa87.η + mldsa87.η) = 3 by decide, show mldsa87.η = 2 from rfl] at *; omega]
    exact sh
  · cases e

theorem length_refusals {P s A μ ρ κ} (a : Attempt P s A μ ρ κ) : (refusals a).length = P.l + P.k := by simp [refusals, upTo]

theorem isCheck_ok (v : Valid P) (h : Fine T P cm τ s) {xs o c t x} (n : Now T P τ xs o c) (e : isCheck T P cm s xs o t x = true) :
    t < P.l + P.k ∧ (x.nat τ = 0 ↔ (refusals (n.m.attempt v))[t]? = some false) := by
  unfold isCheck at e
  split at e <;> rename_i q <;> simp only [Bool.and_eq_true, beq_iff_eq] at e
  · rw [e.1, (zOk_ok v h n e.2).2.1, refusals, List.getElem?_append_left (by simpa [upTo] using q)]
    exact ⟨by omega, by simp [upTo, q]⟩
  · obtain ⟨i, -, k⟩ := lowOk_ok v h n e.2
    rw [e.1, k, refusals, List.getElem?_append_right (by simpa [upTo] using q)]
    exact ⟨by omega, by simp [upTo, i]⟩

theorem passedBefore_ok (v : Valid P) (h : Fine T P cm τ s) {xs o c t} (n : Now T P τ xs o c) (e : passedBefore T P cm s xs o t = true) :
    ∀ u < t, (refusals (n.m.attempt v))[u]? = some false := fun u hu =>
  have := Bool.and_eq_true_iff.1 (all_range e hu)
  (isCheck_ok v h n this.1).2.1 (isZero_ok h this.2)

theorem first_of {P s A μ ρ κ} (a : Attempt P s A μ ρ κ) (h : ∀ u < P.l + P.k, (refusals a)[u]? = some false) : a.First :=
  ⟨fun i hi => by
    have := h (P.l + i) (by omega)
    rw [refusals, List.getElem?_append_right (by simp [upTo])] at this
    simpa [upTo, hi] using this, fun j hj => by
    have := h j (by omega)
    rw [refusals, List.getElem?_append_left (by simpa [upTo] using hj)] at this
    simpa [upTo, hj] using this⟩

/-- The first check that the attempt fails, and its signature if any. -/
noncomputable def Now.first {xs o c} (n : Now T P τ xs o c) (v : Valid P) : Nat := (refusals (n.m.attempt v)).findIdx id
def Now.result {xs o c} (n : Now T P τ xs o c) : Bytes :=
  (attempt P (skDecode P (vals τ xs)[0]!) (matrixOf P n.m.a) (vals τ xs)[1]! (vals τ xs)[2]! (little (vals τ xs)[3]! + c)).join.getD []

section
variable (v : Valid P) (h : Fine T P cm τ s) {xs o c} (n : Now T P τ xs o c)
include v

theorem Now.record {ys ct t r} (q : head4 ys = head4 xs) (a : Record P (vals τ ys) c ct t r) :
    n.first v < 256 ∧ integerToBytes (n.first v) 1 = integerToBytes t 1 ∧ n.result = r := by
  obtain ⟨A, a1, -, a2⟩ := a
  simp only [head4, List.cons.injEq, and_true] at q
  simp only [vals_at ys, q] at a1 a2
  simp only [← vals_at] at a1 a2
  obtain rfl := n.matrix a1
  obtain ⟨a2, a3⟩ := a2 n.sampled
  rw [firstRefused_eq (n.m.attempt v)] at a2
  have lk : P.l + P.k < 256 := by rcases v with rfl | rfl | rfl <;> decide
  exact ⟨Nat.lt_of_le_of_lt List.findIdx_le_length (length_refusals _ ▸ lk), a2, a3⟩

include h

theorem Now.passes {t x} (a : isCheck T P cm s xs o t x = true) (b : passedBefore T P cm s xs o t = true) : x.nat τ = 0 ↔ n.first v ≠ t := by
  obtain ⟨lt, a⟩ := isCheck_ok v h n a
  have b := findIdx_at (length_refusals _ ▸ lt) (passedBefore_ok v h n b)
  rw [a, Now.first, Ne, ← b, List.getElem?_eq_getElem (length_refusals _ ▸ lt)]
  simp

theorem Now.accepted {x s'} (cu : current s = some (c, xs)) (e : acceptance T P cm s x = some s') : (x.bytes τ).length = 32 * P.k ∧
    ((masks P.k (x.bytes τ)).flatMap places).length ≤ P.ω ∧ ∃ p, n.result = p ++ packHints P.ω (masks P.k (x.bytes τ)) := by
  obtain ⟨-, -, a1, l, _, _, a2, a3⟩ := acceptance_ok v h e
  cases cu.symm.trans a2
  obtain ⟨p, a3⟩ := a3 _ (expandA_eq n.m.entry)
  exact ⟨(length_bytes _).trans l, a1, p, by rw [Now.result, a3]; rfl⟩

theorem Now.counts {x y a} (e : counted T P cm s xs o x y = some a) (b : passedBefore T P cm s xs o (P.l + P.k) = true) :
    ¬ x.nat τ < y.nat τ ↔ n.result ≠ [] := by
  have f := first_of _ (passedBefore_ok v h n b)
  have lam : 0 < P.lam / 4 := by rcases v with rfl | rfl | rfl <;> decide
  rw [(counted_ok v h n e).2 f.1, Now.result, (n.m.attempt v).result]
  by_cases c : (n.m.attempt v).Second
  · rw [ite_eq_left ⟨f, c⟩]
    refine iff_of_true c fun z => ?_
    have := congrArg List.length z
    simp only [Option.join_some, Option.getD_some, sigEncode, List.length_append, Attempt.tilde, length_H, List.length_nil] at this
    omega
  · rw [ite_eq_right fun z => c z.2]; exact iff_of_false c fun z => z rfl
end

variable {π' : Perm}

theorem underway_ok (v : Valid P) (h : Two π π' T P cm C s D τ υ) {c xs o} (e : underway C s D = some (c, xs, o)) :
    current s = some (c, xs) ∧ ∃ (n : @Now π T P τ xs o c) (m : @Now π' T P υ xs o c), n.first v = m.first v ∧ n.result = m.result := by
  obtain ⟨⟨c1, ys⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨c2, xs'⟩, e2, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨o', e3, e⟩ := Option.bind_eq_some_iff.1 e
  simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨⟨⟨rfl, q⟩, so⟩, rfl, rfl, rfl⟩ := e
  obtain ⟨n⟩ := now v h.one e2 e3 so
  obtain ⟨m⟩ := now v h.two e2 e3 so
  obtain ⟨ct, t, r, a, b, -⟩ := turnOf_ok v h e1
  have a := n.record v q a
  have b := m.record v q b
  exact ⟨e2, n, m, byte_inj a.1 b.1 (a.2.1.trans b.2.1.symm), a.2.2.trans b.2.2.symm⟩

theorem statusOpen_ok (v : Valid P) (h : Two π π' T P cm C s D τ υ) {x} (e : statusOpen T P cm C s D x = true) : x.nat τ = 0 ↔ x.nat υ = 0 := by
  unfold statusOpen at e
  dsimp only at e
  split at e
  · rcases Bool.or_eq_true_iff.1 e with e | e
    · simp only [Bool.and_eq_true, List.any_eq_true] at e
      obtain ⟨o, n, hn, e⟩ := e
      rw [window_status h.one e, window_status h.two e]; exact h.look.opens o n (List.mem_range.1 hn)
    · exact iff_of_true ((ownWindow_ok v h.one _ _ e).2 rfl) ((ownWindow_ok v h.two _ _ e).2 rfl)
  · rw [Bool.and_eq_true] at e
    obtain ⟨-, -, _, _, p, q, -⟩ := made1_ok h.one e.1
    obtain ⟨-, -, _, _, p', q', -⟩ := made1_ok h.two e.1
    rw [Str.nat, Str.nat, q, q', show _ ↔ Below _ (bitUnpack (Str.bytes τ _) _ _) from p.2, shared_ok v h e.2]
    exact p'.2.symm
  · rw [Bool.and_eq_true] at e
    obtain ⟨-, -, r, _, p, q, -⟩ := made1_ok h.one e.1
    obtain ⟨-, -, r', _, p', q', -⟩ := made1_ok h.two e.1
    replace p : (unpackHintsC T 0 P.k P.ω).post _ _ := p
    replace p' : (unpackHintsC T 0 P.k P.ω).post _ _ := p'
    simp only [unpackHintsC, vals, List.map_cons, List.cons_append, List.getElem!_cons_zero, shared_ok v h e.2] at p p'
    rw [Str.nat, Str.nat, q, q']
    split at p <;> rename_i z <;> simp only [z] at p' <;> omega
  · obtain ⟨⟨c, xs, o⟩, e1, e⟩ := (Option.any_eq_true ..).1 e
    rw [Bool.and_eq_true] at e
    obtain ⟨-, n, m, y, -⟩ := underway_ok v h e1
    rw [n.passes v h.one e.1 e.2, m.passes v h.two e.1 e.2, y]
  · cases e

theorem masks_inj {k : Nat} {a b : Bytes} (ha : a.length = 32 * k) (hb : b.length = 32 * k)
    (e : ∀ i < k, places (little (part a (32 * i) 32)) = places (little (part b (32 * i) 32))) : a = b := by
  have l : ∀ {x : Bytes}, x.length = 32 * k → ∀ i < k, (part x (32 * i) 32).length = 32 := fun h i hi => by simp [part, h]; omega
  rw [← List.take_of_length_le (Nat.le_of_eq ha), ← List.take_of_length_le (Nat.le_of_eq hb), ← flatMap_part, ← flatMap_part]
  refine List.flatMap_congr fun i hi => ?_
  have hi := List.mem_range.1 hi
  have x := little_lt (part a (32 * i) 32)
  have y := little_lt (part b (32 * i) 32)
  rw [l ha i hi] at x; rw [l hb i hi] at y
  exact eq_of_little ((l ha i hi).trans (l hb i hi).symm) (places_inj x y (e i hi))

theorem length_packHints {ω : Nat} {ms : List Nat} (h : (ms.flatMap places).length ≤ ω) : (packHints ω ms).length = ω + ms.length := by
  simp only [packHints, List.length_append, List.length_map, List.length_replicate, List.length_range]; omega

theorem strOpen_ok (v : Valid P) (h : Two π π' T P cm C s D τ υ) {x} (e : strOpen T P cm C s D x = true) : x.bytes τ = x.bytes υ := by
  simp only [strOpen, Bool.or_eq_true, Bool.and_eq_true, Option.any_eq_true, Option.isSome_iff_exists, Option.bind_eq_some_iff] at e
  rcases e with ((e | ⟨s2, ⟨s1, e1, e2⟩, e⟩) | ⟨⟨⟨c, xs, o⟩, e1⟩, s', e2⟩) | ⟨⟨al, ck⟩, e⟩
  · exact shared_ok v h e
  · exact shared_ok (s := s2) v ⟨mark_ok v (commit_ok h.one e1) e2, mark_ok v (commit_ok h.two e1) e2, h.same, h.look⟩ e
  · obtain ⟨cu, n, m, -, r⟩ := underway_ok v h e1
    obtain ⟨l, a1, p, a3⟩ := n.accepted v h.one cu e2
    obtain ⟨l', b1, q, b3⟩ := m.accepted v h.two cu e2
    rw [a3, b3] at r
    have := (List.append_inj' r (by rw [length_packHints a1, length_packHints b1]; simp [masks])).2
    exact masks_inj l l' (packHints_inj (by rcases v with rfl | rfl | rfl <;> decide) a1 b1 this)
  · obtain rfl := h.look.all al
    have hh : ∀ {σ}, Fine T P cm σ s → ∀ y, hashed s C.pk y = true → y.bytes σ = H (C.pk.bytes σ) 64 := fun f y q => by
      simp only [hashed, Bool.and_eq_true, beq_iff_eq] at q; rw [hashes_ok f q.2, q.1]
    obtain ⟨m, a, -⟩ := checking_is v h.one (Ctx.muOk_ok h.one (hh h.one)) e
    obtain ⟨n, b, -⟩ := checking_is v h.two (Ctx.muOk_ok h.two (hh h.two)) e
    obtain ⟨k1, k2, k3⟩ := h.look.checks ck
    rw [a, b]
    generalize C.muOf _ τ = μ1 at *
    generalize C.muOf _ υ = μ2 at *
    generalize C.pk.bytes τ = p1 at *
    generalize C.σ.bytes τ = σ1 at *
    subst k1 k2 k3
    rw [m.same n]

theorem condOpen_ok (v : Valid P) (h : Two π π' T P cm C s D τ υ) : ∀ {c}, condOpen T P cm C s D c = true →
    (c.Holds (@Sem.sponge π _ (@sem π T P (@table π T P cm))) τ ↔ c.Holds (@Sem.sponge π' _ (@sem π' T P (@table π' T P cm))) υ) := by
  intro c e
  fun_induction condOpen T P cm C s D c with
  | case1 => rfl
  | case2 c ih => exact not_congr (ih e)
  | case3 c d i1 i2 => rw [Bool.and_eq_true] at e; exact and_congr (i1 e.1) (i2 e.2)
  | case4 x =>
    rcases Bool.or_eq_true_iff.1 e with e | e
    · simp only [Cond.Holds, Str.nat, shared_ok v h e]
    · exact statusOpen_ok v h e
  | case5 x y => rw [Bool.and_eq_true] at e; simp only [Cond.Holds, strOpen_ok v h e.1, strOpen_ok v h e.2]
  | case6 x y => rw [Bool.and_eq_true] at e; simp only [Cond.Holds, Str.nat, shared_ok v h e.1, shared_ok v h e.2]
  | case7 x y =>
    rcases Bool.or_eq_true_iff.1 e with e | e
    · rw [Bool.and_eq_true] at e; simp only [Cond.Holds, Str.nat, shared_ok v h e.1, shared_ok v h e.2]
    · obtain ⟨⟨c, xs, o⟩, e1, e⟩ := (Option.any_eq_true ..).1 e
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at e
      obtain ⟨⟨a, e2⟩, e3⟩ := e
      obtain ⟨-, n, m, -, r⟩ := underway_ok v h e1
      exact not_iff_not.1 ((n.counts v h.one e2 e3).trans (r ▸ (m.counts v h.two e2 e3).symm))
  | case8 n c =>
    change (Math.Dsa.challenge _ (take (@shake256 π (c.bytes τ)) _)).isSome ↔ (Math.Dsa.challenge _ (take (@shake256 π' (c.bytes υ)) _)).isSome
    rw [shared_ok v h e, h.look.all ‹_›]
  | case9 n c =>
    change (Math.Dsa.challenge _ (take (@shake256 π (c.bytes τ)) _)).isSome ↔ (Math.Dsa.challenge _ (take (@shake256 π' (c.bytes υ)) _)).isSome
    unfold shake256; rw [hashOpen_ok v h e]
  | case10 => cases e

theorem showsOpen_ok (v : Valid P) (h : Two π π' T P cm C s D τ υ) {tag a i j} (e : showsOpen P C tag a s D = true) (x : Args τ a i) (y : Args υ a j) :
    (@table π T P cm tag).shows i = (@table π' T P cm tag).shows j := by
  unfold showsOpen at e
  split at e
  · rw [Bool.and_eq_true] at e
    match i, j, x, y with
    | [_, _, _, _], [_, _, _, _], x, y => exact congrArg ([·]) ((Mt.eq x.2.1 e.1).trans ((shared_ok v h e.2).trans (Mt.eq y.2.1 e.1).symm))
  · cases e
  · obtain ⟨r, -, e⟩ := (Option.any_eq_true ..).1 e
    rw [Bool.and_eq_true] at e
    obtain ⟨a1, -, -, so⟩ := streams_ok (rate := 136) h.one (by decide) (by decide) e.1
    obtain ⟨a2, -⟩ := streams_ok (rate := 136) h.two (by decide) (by decide) e.1
    match i, j, x, y with
    | [_, _, _, _], [_, _, _, _], x, y =>
      refine congrArg ([·]) ?_
      rw [List.getElem!_cons_succ, List.getElem!_cons_succ, List.getElem!_cons_zero, List.getElem!_cons_zero, Mt.eq x.2.1 so, Mt.eq y.2.1 so, a1, a2]
      exact etaSeed_ok h e.2
  · cases e
  · unfold table
    split <;> first | rfl | (exfalso; simp_all; done) | (generalize cm _ = c; cases c <;> rfl)

theorem opened_ok (v : Valid P) : (opened T P cm C).Ok (marking T P cm C) (@Sem.sponge π _ (@sem π T P (@table π T P cm)))
    (@Sem.sponge π' _ (@sem π' T P (@table π' T P cm))) (@table π T P cm) (@table π' T P cm) (Alike P C π π') where
  grows := Alike.grows
  sig _ := ⟨congrArg _ (table_sig (π := π) _), congrArg _ (table_sig (π := π') _)⟩
  str e h _ := strOpen_ok v h e
  cond e h _ := condOpen_ok v h e
  shows e h x y := showsOpen_ok v h e x y
  loop {s D init s' φ l τ υ a b} e h x y := by
    obtain ⟨I1, i1, k1⟩ := loop_counted v e h.one x
    obtain ⟨I2, i2, k2⟩ := loop_counted v e h.two y
    refine ⟨fun a b => ∃ n, I1 a n ∧ I2 b n, ⟨_, i1, i2⟩, fun a b ⟨n, i1, i2⟩ => ?_⟩
    obtain ⟨ρ, a1, m1, n1⟩ := k1 a n i1
    obtain ⟨ξ, a2, m2, n2⟩ := k2 b n i2
    refine ⟨_, _, ⟨a1, a2, fun g hg => ?_, h.look.grows⟩, m1, m2, fun _ _ _ _ _ _ e b1 b2 c1 c2 =>
      ⟨_, (n1 _ _ _ _ e b1 c1).2.2, (n2 _ _ _ _ e b2 c2).2.2⟩⟩
    have l := h.len
    rcases List.mem_cons.1 hg with rfl | hg
    · exact ⟨by simp [h.one.n], seg_atom (by rw [h.one.n]; conv => rhs; rw [l]
                                             simp), nofun⟩
    rcases List.mem_cons.1 hg with rfl | hg
    · exact ⟨by simp [h.one.n], seg_atom (by rw [h.one.n]; conv => rhs; rw [l]
                                             simp [List.getElem?_append_right]), nofun⟩
    · have lt := (h.same g hg).1
      exact ⟨by simp; omega, by
        rw [Str.bytes_mono (by simpa [Str.below] using lt), Str.bytes_mono (by simpa [Str.below, ← l] using lt), (h.same g hg).2.1],
        fun z => by rw [getD_old lt, getD_old (l ▸ lt), (h.same g hg).2.2 z]⟩

end PQ.Dsa
