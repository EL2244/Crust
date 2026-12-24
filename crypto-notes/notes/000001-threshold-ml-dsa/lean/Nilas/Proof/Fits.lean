import Nilas.Statement.Fits
import Nilas.Proof.Correct
import ShortLived.Proof.Ledger
/-! # The coordinator's test before an Answer: proofs -/
noncomputable section
namespace Nilas
open Common ShortLived Classical Finset Function

namespace FitsProof
variable {Z α β : Type} {V : Z → Type}
theorem leaves_bind {Q : β → Prop} {Q' : α → Prop} (p : Prog Z V α) (f : α → Prog Z V β)
    (hp : Leaves Q' p) (h : ∀ a, Q' a → Leaves Q (f a)) : Leaves Q (p >>= f) := by
  induction p with
  | ret a => exact h a hp
  | draw q k ih => exact fun b => ih b (hp b)
  | ask z k ih => exact fun v => ih v (hp v)
theorem leaves_true (p : Prog Z V α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask z k ih => exact ih
theorem leaves_any {Q : β → Prop} (p : Prog Z V α) (f : α → Prog Z V β) (h : ∀ a, Leaves Q (f a)) : Leaves Q (p >>= f) :=
  leaves_bind (Q' := fun _ => True) p f (leaves_true p) fun a _ => h a
theorem leaves_mapM {γ : Type} (l : List γ) (f : γ → Prog Z V α) : Leaves (fun _ => True) (l.mapM f) := leaves_true _
/-- A property of every result of a program holds of its result under fixed oracles. -/
theorem leaves_fixed {Q : α → Prop} (g : (z : Z) → V z) (p : Prog Z V α) (h : Leaves Q p) :
    ∀ x ∈ (fixed g p).support, Q x := by
  induction p with
  | ret a => intro x hx; simp only [fixed, PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx; exact h
  | draw q k ih =>
    intro x hx
    simp only [fixed, PMF.support_bind, Set.mem_iUnion] at hx
    obtain ⟨b, -, hb⟩ := hx
    exact ih b (h b) x hb
  | ask z k ih => intro x hx; exact ih (g z) (h (g z)) x hx
theorem gives_of {IK : Type} {b : ℕ} {Q : α → Prop} {O : Oracles IK b} {p : Code IK b α} (h : Leaves Q p) {x : α}
    (hg : Gives O p x) : Q x := leaves_fixed O p h x (by rw [hg]; simp)
end FitsProof
open FitsProof


theorem leaves_pure' {IK : Type} {b : ℕ} {γ : Type} {Q : γ → Prop} {x : γ} (h : Q x) : Leaves Q (pure x : Code IK b γ) := h
theorem err_isOk {γ : Type} (e : Abort) : (Except.error e : Except Abort γ).isOk = false := rfl
theorem not_ok' {γ δ : Type} (e : Abort) (x : δ) : ¬ (((Except.error e : Except Abort γ), x).1.isOk = true) := by
  rw [err_isOk]; exact Bool.false_ne_true

section Steps
variable {IK : Type} (P : Params) (a : Rho × Mat)
theorem challengeOf_ball (h : Bytes → Code IK P.b Out) (mu : Bytes) (w1 : Vec 6 (ZMod 16)) :
    Leaves (fun x : Bytes × (Fin 256 → ℤ) => ∃ ct o, x = (ct, sampleInBall o)) (challengeOf h mu w1) := by
  have e : challengeOf h mu w1 = (h (mu ++ w1Encode w1) >>= fun o1 => h (take 48 o1) >>= fun o2 =>
      (pure (take 48 o1, sampleInBall o2) : Code IK P.b (Bytes × (Fin 256 → ℤ)))) := rfl
  rw [e]
  refine leaves_any _ _ fun o1 => leaves_any _ _ fun o2 => ?_
  exact leaves_pure' (Q := fun x : Bytes × (Fin 256 → ℤ) => ∃ ct o, x = (ct, sampleInBall o)) ⟨_, o2, rfl⟩
end Steps

theorem finish_zero {IK : Type} (P : Params) (O : Oracles IK P.b) (L : Committee IK) (o : Opening) (ops : List Seed) (k : KeyState)
    (ops' : List Seed) (h : o.finish P O L ops = .ok (k, ops')) : k.ledger = 0 := by
  unfold Opening.finish at h
  split_ifs at h
  dsimp only at h
  split at h
  · cases h
  · cases h; rfl

/-- The sessions whose Reveal passed at the party. -/
def Joined.shown {IK : Type} {b : ℕ} (x : Joined IK b) : Finset ℕ := {s ∈ range x.sent | (x.nonce s).isSome}

namespace Ledgers
/-! ## The start -/
section Start
variable {IK : Type} (P : Params) (a : Rho × Mat)
theorem tidy_commit {b : ℕ} {r : Run IK b} (h : r.Tidy) (e : Nonce b) :
    Run.Tidy { r with nonces := update r.nonces r.made (some e), made := r.made + 1 } := fun k hk => by
  have hk' : r.made + 1 ≤ k := hk
  show update r.nonces r.made (some e) k = none
  rw [update_of_ne (by omega)]; exact h k (by omega)
theorem begins : Begins := by
  intro IK P O a
  refine ⟨fun p L i s op x hx => gives_of (Q := fun x : Run IK P.b × Dig × Vec 6 Fq => x.1.Fresh) ?_ hx,
    fun r hr => ⟨fun S ds salt sum terms x hx => gives_of (Q := fun x : Result IK P.b Seed => x.2.Fresh) ?_ hx,
      fun ops x hx => gives_of (Q := fun x : Result IK P.b Bytes => x.2.Fresh) ?_ hx,
      fun y op x hx => gives_of (Q := fun x : Result IK P.b (Dig × Pad P.b) => x.2.Fresh) ?_ hx⟩,
    fun L o ops k ops' h => finish_zero P O L o ops k ops' h⟩
  · unfold offer
    exact leaves_any _ _ fun _ => leaves_any _ _ fun _ => ⟨fun _ _ => rfl, rfl, rfl, rfl⟩
  · unfold «open»
    split_ifs
    all_goals first | exact hr | exact leaves_any _ _ fun _ => leaves_any _ _ fun _ => hr
  · unfold finish
    split
    · split_ifs
      · exact hr
      · exact leaves_any _ _ fun _ => by split_ifs <;> exact hr
    · exact hr
  · unfold commit
    split
    · split_ifs
      · exact leaves_any _ _ fun _ => ⟨tidy_commit hr.1 _, hr.2⟩
      · exact hr
    · exact hr
end Start

/-! ## What each step of the party gives -/
section Gives
variable {IK : Type} {P : Params} {O : Oracles IK P.b} {a : Rho × Mat} {r : Run IK P.b} {o : Opened}
theorem gives_unique {α : Type} {p : Code IK P.b α} {x y : α} (hx : Gives O p x) (hy : Gives O p y) : x = y :=
  pure_inj (hx.symm.trans hy)
theorem commit_cases {y : Pair} {op : Seed} {z : Result IK P.b (Dig × Pad P.b)} (h : Gives O (commit P a y op r) z) :
    z.2 = r ∨ ∃ cm, z.2 = { r with nonces := update r.nonces r.made (some ⟨y, op, cm, none⟩), made := r.made + 1 } := by
  refine gives_of (Q := fun z : Result IK P.b (Dig × Pad P.b) =>
    z.2 = r ∨ ∃ cm, z.2 = { r with nonces := update r.nonces r.made (some ⟨y, op, cm, none⟩), made := r.made + 1 }) ?_ h
  unfold commit
  split
  · split_ifs
    · exact leaves_any _ _ fun x => .inr ⟨x.1, rfl⟩
    · exact .inl rfl
  · exact .inl rfl
theorem reveal_cases {n : ℕ} {salt : Salt} {ds : List Dig} {sum : Pad P.b} {ctx M : Bytes} {t : Vec 6 Fq}
    {y : Result IK P.b Seed} (ho : r.opened = some o) (hk : r.key = some t) (h : Gives O (reveal P a n salt ds sum ctx M r) y) :
    (¬ y.1.isOk ∧ y.2 = r) ∨ (y.1.isOk ∧ ∃ e, r.nonces n = some e ∧ e.bound = none ∧
      let mu := take 64 (hashOf O (take 64 (hashOf O (PK.of a t).encode) ++ formatted ctx M))
      let e' : Nonce P.b := { e with bound := some ⟨mu, salt, ds, sum, O (.spin o.kid mu salt ds)⟩ }
      y.2 = { r with nonces := update r.nonces n (some e'), count := r.count + 1 }) := by
  have bad : ∀ why, reveal P a n salt ds sum ctx M r = pure (.error why, r) → ¬ y.1.isOk ∧ y.2 = r := fun why e => by
    obtain rfl : y = (.error why, r) := gives_unique h (by rw [Gives, e]; rfl)
    exact ⟨not_ok' _ r, rfl⟩
  cases he : r.nonces n with
  | none => exact .inl (bad .state (by simp only [reveal, ho, hk, he]))
  | some e =>
    by_cases h1 : ds.length = P.T
    swap; · exact .inl (bad .malformed (by simp only [reveal, ho, hk, he]; rw [if_pos h1]))
    by_cases h2 : e.bound = none ∧ ds[r.place o.S]? = some e.cm
    swap; · exact .inl (bad .ownCommitment (by simp only [reveal, ho, hk, he]; rw [if_neg (not_not.2 h1), if_pos h2]))
    by_cases h3 : P.cap ≤ r.count
    · exact .inl (bad .budget (by simp only [reveal, ho, hk, he]; rw [if_neg (not_not.2 h1), if_neg (not_not.2 h2), if_pos h3]))
    by_cases h4 : 255 < ctx.length
    · exact .inl (bad .malformed (by
        simp only [reveal, ho, hk, he]; rw [if_neg (not_not.2 h1), if_neg (not_not.2 h2), if_neg h3, if_pos h4]))
    obtain rfl := gives_unique h (reveal_passes P O a salt sum M ho hk he h1 h2.1 h2.2 (not_le.1 h3) (not_lt.1 h4))
    exact .inr ⟨rfl, e, rfl, h2.1, rfl⟩
theorem answer_used {n : ℕ} {ops : List Seed} {y : Result IK P.b (Vec 5 ℤ)} (he : r.nonces n = none)
    (h : Gives O (answer P a n ops r) y) : y = (.error .ownCommitment, r) := by
  refine gives_unique h ?_
  have e : answer P a n ops r = pure (.error .ownCommitment, r) := by
    unfold answer
    split
    · rename_i h1 h2; rw [he] at h2; cases h2
    · rfl
  rw [Gives, e]; rfl
end Gives

/-! ## The invariant -/
section Invariant
variable {IK : Type} (P : Params) (O : Oracles IK P.b) (a : Rho × Mat)
/-- The digests and pads that the openings give. -/
def gotOf (k : KeyState) (ops : List Seed) : List (Dig × Pad P.b) := (k.S.zip ops).map fun x => O (.nonce k.kid x.1 x.2)
/-- The challenge of a request of Reveal under the openings. -/
def challengeFor (k : KeyState) (j : Job P.b) (ops : List Seed) : Fin 256 → ℤ := sampleInBall (hashOf O (take 48 (hashOf O
  (j.e.mu ++ w1Encode (steered P.R a.2 (ShortLived.dec (j.e.sum - turned j.e.g ((gotOf P O k ops).map (·.2)))))))))
structure Keeps (x : Joined IK P.b) : Prop where
  holds : ∃ i s, Holds O x.k i s x.r
  len : x.k.S.length = P.T
  tidy : x.r.Tidy
  jobs : ∀ s j, x.job s = some j → s < x.sent ∧ j.e.ds.length = P.T ∧
    j.e.mu = take 64 (hashOf O (take 64 (hashOf O (PK.of a x.k.t).encode) ++ formatted j.ctx j.M)) ∧
    j.e.g = O (.spin x.k.kid j.e.mu j.salt j.e.ds)
  tested : ∀ s q ops, x.asked s = some (q, ops) → ∃ j, x.job s = some j ∧ ops.length = P.T ∧
    (gotOf P O x.k ops).map (·.1) = j.e.ds ∧ q.c = challengeFor P O a x.k j ops
  comb : x.combined ⊆ x.answered
  ans : ∀ s ∈ x.answered, (x.nonce s).isSome ∧ (x.asked s).isSome
  count : x.r.count = #x.shown
  answered : x.r.answered = #x.answered
  nonces : ∀ s n, x.nonce s = some n → n < x.r.made ∧ ∃ j, x.job s = some j ∧ (s ∈ x.answered → x.r.nonces n = none) ∧
    (s ∉ x.answered → ∃ y op cm, x.r.nonces n = some ⟨y, op, cm, some ⟨j.e.mu, j.salt, j.e.ds, j.e.sum, j.e.g⟩⟩)
  inj : ∀ s s' n, x.nonce s = some n → x.nonce s' = some n → s = s'
  ledgerR : ∀ ζ, x.r.ledger ζ = ∑ s ∈ x.answered, x.charge s ζ
  ledgerK : ∀ ζ, x.k.ledger ζ = ∑ s ∈ x.combined, x.charge s ζ
  fits : ∀ s q ops, x.asked s = some (q, ops) → s ∉ x.combined →
    ∀ ζ, x.k.ledger ζ + worst * (x.open - 1) + charge q.c ζ ≤ P.B * 2 ^ 32
variable {P O a} {x : Joined IK P.b}
theorem Keeps.charge_le (h : Keeps P O a x) (s : ℕ) (ζ : Fin 128) : x.charge s ζ ≤ worst := by
  unfold Joined.charge
  cases e : x.asked s with
  | none => exact Nat.zero_le _
  | some q =>
    obtain ⟨j, -, -, -, hc⟩ := h.tested s q.1 q.2 e
    show charge q.1.c ζ ≤ worst
    rw [hc]; exact (chargeBounds _ ζ).2
theorem Keeps.mem_shown (h : Keeps P O a x) {s : ℕ} (hs : (x.nonce s).isSome) : s ∈ x.shown := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨-, j, hj, -⟩ := h.nonces s n hn
  exact mem_filter.2 ⟨mem_range.2 (h.jobs s j hj).1, hs⟩
theorem Keeps.behind (h : Keeps P O a x) (ζ : Fin 128) :
    x.r.ledger ζ = x.k.ledger ζ + ∑ s ∈ x.answered \ x.combined, x.charge s ζ := by
  rw [h.ledgerR, h.ledgerK, add_comm, sum_sdiff h.comb]
theorem Keeps.rule (h : Keeps P O a x) {s n : ℕ} {q : Asked P.b} {ops : List Seed} (hq : x.asked s = some (q, ops))
    (hn : x.nonce s = some n) (hs : s ∉ x.answered) : x.r.answered < x.r.count ∧
      ∀ ζ, x.r.ledger ζ + worst * (x.r.count - x.r.answered - 1) + charge q.c ζ ≤ P.B * 2 ^ 32 := by
  have h1 : #x.answered < #x.shown := card_lt_card ⟨fun t ht => h.mem_shown (h.ans t ht).1,
    fun c => hs (c (h.mem_shown (by rw [hn]; rfl)))⟩
  have h2 : #x.shown ≤ x.sent := (card_filter_le _ _).trans (card_range _).le
  have h3 : #x.combined ≤ #x.answered := card_le_card h.comb
  refine ⟨by rw [h.count, h.answered]; exact h1, fun ζ => ?_⟩
  have h4 := h.fits s q ops hq (fun c => hs (h.comb c)) ζ
  have h5 : ∑ s ∈ x.answered \ x.combined, x.charge s ζ ≤ worst * (#x.answered - #x.combined) := by
    have := sum_le_card_nsmul (x.answered \ x.combined) (x.charge · ζ) worst fun t _ => h.charge_le t ζ
    rwa [card_sdiff_of_subset h.comb, smul_eq_mul, mul_comm] at this
  have h6 : worst * (#x.shown - #x.answered - 1) + worst * (#x.answered - #x.combined) ≤ worst * (x.open - 1) := by
    rw [← mul_add]; exact Nat.mul_le_mul_left _ (by unfold Joined.open; omega)
  rw [h.behind, h.count, h.answered]
  omega
theorem Keeps.replies (h : Keeps P O a x) {s n : ℕ} {q : Asked P.b} {ops : List Seed} (hq : x.asked s = some (q, ops))
    (hn : x.nonce s = some n) (hs : s ∉ x.answered) : ∃ z e, Gives O (answer P a n ops x.r) (.ok z,
      { x.r with nonces := update x.r.nonces n none, spent := e :: x.r.spent, ledger := fun ζ => x.r.ledger ζ + charge q.c ζ, answered := x.r.answered + 1 }) := by
  obtain ⟨i, sh, -, -, -, o, ho, hS, hk, -⟩ := h.holds
  obtain ⟨j, hj, hl, hd, hc⟩ := h.tested s q ops hq
  obtain ⟨-, j', hj', -, hb⟩ := h.nonces s n hn
  obtain rfl : j = j' := Option.some.inj (hj.symm.trans hj')
  obtain ⟨y, op, cm, he⟩ := hb hs
  obtain ⟨h1, h2⟩ := h.rule hq hn hs
  have g := answer_gives P O a (got := gotOf P O x.k ops) ho he hl h1 (by rw [hS, hk]; rfl) hd rfl
  rw [hc] at h2 ⊢
  simp only at g
  exact ⟨_, _, g.trans (congrArg PMF.pure (if_pos h2))⟩
theorem keeps_start (h : Joined.Start P O x) : Keeps P O a x := by
  obtain ⟨r, k, i, s, rfl, hh, ⟨ht, hc, ha, hl⟩, hk, hS⟩ := h
  exact ⟨⟨i, s, hh⟩, hS, ht, fun _ _ e => (by cases e), fun _ _ _ e => (by cases e), Subset.refl _, fun _ e => (by cases e),
    (by simp [Joined.shown, hc]), (by simp [ha]), fun _ _ e => (by cases e), fun _ _ _ e => (by cases e), fun ζ => (by simp [hl]),
    fun ζ => (by simp [hk]), fun _ _ _ e => (by cases e)⟩
theorem Keeps.unsent (h : Keeps P O a x) : x.job x.sent = none ∧ x.nonce x.sent = none ∧ x.asked x.sent = none := by
  have h1 : x.job x.sent = none := by
    cases e : x.job x.sent with
    | none => rfl
    | some j => exact absurd (h.jobs _ j e).1 (lt_irrefl _)
  refine ⟨h1, ?_, ?_⟩
  · cases e : x.nonce x.sent with
    | none => rfl
    | some n => obtain ⟨-, j, hj, -⟩ := h.nonces _ n e; rw [h1] at hj; cases hj
  · cases e : x.asked x.sent with
    | none => rfl
    | some q => obtain ⟨j, hj, -⟩ := h.tested _ q.1 q.2 e; rw [h1] at hj; cases hj
theorem Keeps.combined_le (h : Keeps P O a x) : #x.combined ≤ x.sent :=
  ((card_le_card fun t ht => h.mem_shown (h.ans t (h.comb ht)).1).trans (card_filter_le _ _)).trans (card_range _).le
set_option maxRecDepth 10000 in
theorem Keeps.send (h : Keeps P O a x) {cms salt ctx M e req} (hm : x.MayReveal P true)
    (hr : x.k.reveal P O a cms salt ctx M = .ok (e, req)) :
    Keeps P O a { x with sent := x.sent + 1, job := update x.job x.sent (some ⟨e, salt, ctx, M⟩) } := by
  obtain ⟨u1, u2, u3⟩ := h.unsent
  have old : ∀ s j, x.job s = some j → update x.job x.sent (some ⟨e, salt, ctx, M⟩) s = some j := fun s j hj => by
    rw [update_of_ne (h.jobs s j hj).1.ne]; exact hj
  refine ⟨h.holds, h.len, h.tidy, fun s j hj => ?_, fun s q ops hq => ?_, h.comb, h.ans, ?_, h.answered, fun s n hn => ?_, h.inj,
    h.ledgerR, h.ledgerK, fun s q ops hq hs ζ => ?_⟩
  · by_cases es : s = x.sent
    · subst es
      simp only [update_self, Option.some.injEq] at hj
      subst hj
      simp only [KeyState.reveal] at hr
      split_ifs at hr with h1 h2
      cases hr
      exact ⟨Nat.lt_succ_self _, by rw [List.length_map, not_not.1 h1, h.len], rfl, rfl⟩
    · simp only [update_of_ne es] at hj
      exact ⟨Nat.lt_succ_of_lt (h.jobs s j hj).1, (h.jobs s j hj).2⟩
  · obtain ⟨j, hj, rest⟩ := h.tested s q ops hq
    exact ⟨j, old s j hj, rest⟩
  · rw [h.count]
    simp only [Joined.shown, range_add_one, filter_insert, u2, Option.isSome_none, Bool.false_eq_true, if_false]
  · obtain ⟨h1, j, hj, rest⟩ := h.nonces s n hn
    exact ⟨h1, j, old s j hj, rest⟩
  · have h1 := (hm.2 rfl s q ops hq hs).2 ζ
    have h2 := h.combined_le
    have e : x.sent + 1 - #x.combined - 1 = x.sent - #x.combined := by omega
    show x.k.ledger ζ + worst * (x.sent + 1 - #x.combined - 1) + charge q.c ζ ≤ _
    rw [e]; exact h1
theorem Keeps.test (h : Keeps P O a x) {s j ops q} (hj : x.job s = some j) (hn : x.asked s = none)
    (ha : Session.answer P O a x.k j.e ops = .ok q) (hf : x.k.Fits P q.1.c (x.open - 1)) :
    Keeps P O a { x with asked := update x.asked s (some q) } := by
  have na : s ∉ x.answered := fun c => by have := (h.ans s c).2; rw [hn] at this; cases this
  have same : ∀ t ∈ x.answered, ∀ ζ, Joined.charge { x with asked := update x.asked s (some q) } t ζ = x.charge t ζ := fun t ht ζ => by
    simp only [Joined.charge, update_of_ne (show t ≠ s from fun c => na (c ▸ ht))]
  refine ⟨h.holds, h.len, h.tidy, h.jobs, fun t q' ops' hq => ?_, h.comb, fun t ht => ⟨(h.ans t ht).1, ?_⟩, h.count, h.answered,
    h.nonces, h.inj, fun ζ => (h.ledgerR ζ).trans (sum_congr rfl fun t ht => (same t ht ζ).symm),
    fun ζ => (h.ledgerK ζ).trans (sum_congr rfl fun t ht => (same t (h.comb ht) ζ).symm), fun t q' ops' hq ht => ?_⟩
  · by_cases e : t = s
    · subst e
      simp only [update_self, Option.some.injEq] at hq
      subst hq
      simp only [Session.answer] at ha
      split_ifs at ha with h4
      split at ha
      · cases ha
      next hb =>
      cases ha
      have hl : ops.length = x.k.S.length := not_not.1 h4
      refine ⟨j, hj, hl.trans h.len, digests_eq ?_ ((h.jobs t j hj).2.1.trans h.len.symm) hb, ?_⟩
      · show (gotOf P O x.k ops).length = _
        rw [gotOf, List.length_map, List.length_zip, hl, min_self]
      · simp only [challengeFor, gotOf]
    · simp only [update_of_ne e] at hq
      exact h.tested t q' ops' hq
  · show (update x.asked s (some q) t).isSome
    rw [update_of_ne (show t ≠ s from fun c => na (c ▸ ht))]; exact (h.ans t ht).2
  · by_cases e : t = s
    · subst e
      simp only [update_self, Option.some.injEq] at hq
      subst hq
      exact hf.2
    · simp only [update_of_ne e] at hq
      exact h.fits t q' ops' hq ht
theorem combine_cases (Bd : Bounds) (k : KeyState) (q : Asked P.b) (zs : List (Vec 5 ℤ)) :
    ((∃ why, (k.combine P a Bd q zs).2 = .error (unblamed why)) ∧ (k.combine P a Bd q zs).1 = k) ∨
    ((¬ ∃ why, (k.combine P a Bd q zs).2 = .error (unblamed why)) ∧
      (k.combine P a Bd q zs).1 = { k with ledger := fun ζ => k.ledger ζ + charge q.c ζ }) := by
  by_cases h1 : zs.length ≠ k.S.length
  · left; simp only [KeyState.combine, if_pos h1]; exact ⟨⟨_, rfl⟩, trivial⟩
  by_cases h2 : ¬ ∀ j, k.ledger j + charge q.c j ≤ P.B * 2 ^ 32
  · left; simp only [KeyState.combine, if_neg h1, if_pos h2]; exact ⟨⟨_, rfl⟩, trivial⟩
  right
  simp only [KeyState.combine, if_neg h1, if_neg h2]
  split_ifs
  · exact ⟨fun ⟨_, e⟩ => (by cases e), rfl⟩
  · refine ⟨fun ⟨_, e⟩ => ?_, rfl⟩
    dsimp only at e
    split at e <;> cases e
theorem Keeps.combine (h : Keeps P O a x) {s q ops} (hq : x.asked s = some (q, ops)) (ha : s ∈ x.answered) (hc : s ∉ x.combined) :
    Keeps P O a { x with k := { x.k with ledger := fun ζ => x.k.ledger ζ + charge q.c ζ }, combined := insert s x.combined } := by
  have hs : ∀ ζ, x.charge s ζ = charge q.c ζ := fun ζ => by simp only [Joined.charge, hq, Option.elim]
  refine ⟨h.holds, h.len, h.tidy, h.jobs, h.tested, insert_subset ha h.comb, h.ans, h.count, h.answered, h.nonces, h.inj, h.ledgerR,
    fun ζ => ?_, fun t q' ops' hq' ht ζ => ?_⟩
  · show x.k.ledger ζ + charge q.c ζ = ∑ t ∈ insert s x.combined, x.charge t ζ
    rw [sum_insert hc, h.ledgerK, hs, add_comm]
  · have ht' : t ≠ s ∧ t ∉ x.combined := by simpa using ht
    have h1 := h.fits t q' ops' hq' ht'.2 ζ
    have h2 : charge q.c ζ ≤ worst := hs ζ ▸ h.charge_le s ζ
    have h3 : #(insert t (insert s x.combined)) ≤ x.sent := by
      refine (card_le_card fun u hu => ?_).trans (card_range x.sent).le
      rcases mem_insert.1 hu with rfl | hu
      · obtain ⟨j, hj, -⟩ := h.tested u q' ops' hq'; exact mem_range.2 (h.jobs u j hj).1
      · exact (mem_filter.1 (h.mem_shown (h.ans u (insert_subset ha h.comb hu)).1)).1
    rw [card_insert_of_notMem ht, card_insert_of_notMem hc] at h3
    show x.k.ledger ζ + charge q.c ζ + worst * (x.sent - #(insert s x.combined) - 1) + charge q'.c ζ ≤ _
    rw [card_insert_of_notMem hc]
    have e : x.open - 1 = x.sent - (#x.combined + 1) - 1 + 1 := by unfold Joined.open; omega
    rw [e, mul_add] at h1
    omega
theorem Keeps.reveal (h : Keeps P O a x) {s j n e} (hj : x.job s = some j) (hn : x.nonce s = none) (he : x.r.nonces n = some e)
    (hb : e.bound = none) : let e' : Nonce P.b := { e with bound := some ⟨j.e.mu, j.salt, j.e.ds, j.e.sum, j.e.g⟩ }
    let r' : Run IK P.b := { x.r with nonces := update x.r.nonces n (some e'), count := x.r.count + 1 }
    Keeps P O a { x with r := r', nonce := update x.nonce s (some n) } := by
  intro e' r'
  have na : s ∉ x.answered := fun c => by have := (h.ans s c).1; rw [hn] at this; cases this
  have hm : n < x.r.made := lt_of_not_ge fun c => by rw [h.tidy n c] at he; cases he
  have fresh : ∀ t, x.nonce t ≠ some n := fun t ht => by
    obtain ⟨-, j', -, h1, h2⟩ := h.nonces t n ht
    by_cases c : t ∈ x.answered
    · rw [h1 c] at he; cases he
    · obtain ⟨y, op, cm, h3⟩ := h2 c
      rw [h3] at he; cases he; cases hb
  refine ⟨h.holds, h.len, fun m hm' => ?_, h.jobs, h.tested, h.comb, fun t ht => ⟨?_, (h.ans t ht).2⟩, ?_, h.answered,
    fun t m ht => ?_, fun t t' m ht ht' => ?_, h.ledgerR, h.ledgerK, h.fits⟩
  · have hm'' : x.r.made ≤ m := hm'
    show update x.r.nonces n (some e') m = none
    rw [update_of_ne (by omega)]; exact h.tidy m hm''
  · show (update x.nonce s (some n) t).isSome
    rw [update_of_ne (show t ≠ s from fun c => na (c ▸ ht))]; exact (h.ans t ht).1
  · show x.r.count + 1 = #{t ∈ range x.sent | (update x.nonce s (some n) t).isSome}
    have e : ({t ∈ range x.sent | (update x.nonce s (some n) t).isSome} : Finset ℕ) = insert s x.shown := by
      ext t
      by_cases c : t = s
      · subst c; simp [(h.jobs t j hj).1]
      · simp [Joined.shown, update_of_ne c, c]
    rw [e, card_insert_of_notMem (by simp [Joined.shown, hn]), h.count]
  · by_cases c : t = s
    · subst c
      obtain rfl : n = m := by simpa using ht
      exact ⟨hm, j, hj, fun c => absurd c na, fun _ => ⟨e.y, e.op, e.cm, update_self ..⟩⟩
    · have ht' : x.nonce t = some m := by simpa [update_of_ne c] using ht
      have ne : m ≠ n := fun c => fresh t (c ▸ ht')
      obtain ⟨h1, j', hj', h2, h3⟩ := h.nonces t m ht'
      exact ⟨h1, j', hj', fun c => (update_of_ne ne ..).trans (h2 c), fun c => by
        obtain ⟨y, op, cm, h4⟩ := h3 c; exact ⟨y, op, cm, (update_of_ne ne ..).trans h4⟩⟩
  · by_cases c : t = s <;> by_cases c' : t' = s
    · rw [c, c']
    · subst c
      obtain rfl : n = m := by simpa using ht
      exact absurd (by simpa [update_of_ne c'] using ht') (fresh t')
    · subst c'
      obtain rfl : n = m := by simpa using ht'
      exact absurd (by simpa [update_of_ne c] using ht) (fresh t)
    · exact h.inj t t' m (by simpa [update_of_ne c] using ht) (by simpa [update_of_ne c'] using ht')
theorem Keeps.answer (h : Keeps P O a x) {s n q ops e} (hq : x.asked s = some (q, ops)) (hn : x.nonce s = some n)
    (hs : s ∉ x.answered) :
    let r' : Run IK P.b := { x.r with nonces := update x.r.nonces n none, spent := e :: x.r.spent, ledger := fun ζ => x.r.ledger ζ + charge q.c ζ, answered := x.r.answered + 1 }
    Keeps P O a { x with r := r', answered := insert s x.answered } := by
  intro r'
  refine ⟨h.holds, h.len, fun m hm => ?_, h.jobs, h.tested, h.comb.trans (subset_insert _ _), fun t ht => ?_, h.count, ?_,
    fun t m ht => ?_, h.inj, fun ζ => ?_, h.ledgerK, h.fits⟩
  · show update x.r.nonces n none m = none
    by_cases c : m = n
    · rw [c, update_self]
    · rw [update_of_ne c]; exact h.tidy m hm
  · rcases mem_insert.1 ht with rfl | ht
    · exact ⟨by rw [show x.nonce t = some n from hn]; rfl, by rw [show x.asked t = some (q, ops) from hq]; rfl⟩
    · exact h.ans t ht
  · show x.r.answered + 1 = #(insert s x.answered)
    rw [card_insert_of_notMem hs, h.answered]
  · obtain ⟨h1, j, hj, h2, h3⟩ := h.nonces t m ht
    by_cases c : t = s
    · subst c
      obtain rfl : m = n := Option.some.inj (ht.symm.trans hn)
      exact ⟨h1, j, hj, fun _ => update_self .., fun c => absurd (mem_insert_self _ _) c⟩
    · have ne : m ≠ n := fun e => c (h.inj t s n (e ▸ ht) hn)
      refine ⟨h1, j, hj, fun c' => (update_of_ne ne ..).trans (h2 ((mem_insert.1 c').resolve_left c)), fun c' => ?_⟩
      obtain ⟨y, op, cm, h4⟩ := h3 fun d => c' (mem_insert_of_mem d)
      exact ⟨y, op, cm, (update_of_ne ne ..).trans h4⟩
  · show x.r.ledger ζ + charge q.c ζ = ∑ t ∈ insert s x.answered, x.charge t ζ
    rw [sum_insert hs, h.ledgerR, add_comm]
    simp only [Joined.charge, hq, Option.elim]
theorem Keeps.commit (h : Keeps P O a x) (e : Nonce P.b) :
    Keeps P O a { x with r := { x.r with nonces := update x.r.nonces x.r.made (some e), made := x.r.made + 1 } } := by
  refine ⟨h.holds, h.len, tidy_commit h.tidy e, h.jobs, h.tested, h.comb, h.ans, h.count, h.answered, fun t m ht => ?_, h.inj,
    h.ledgerR, h.ledgerK, h.fits⟩
  obtain ⟨h1, j, hj, h2, h3⟩ := h.nonces t m ht
  refine ⟨Nat.lt_succ_of_lt h1, j, hj, fun c => (update_of_ne h1.ne ..).trans (h2 c), fun c => ?_⟩
  obtain ⟨y, op, cm, h4⟩ := h3 c
  exact ⟨y, op, cm, (update_of_ne h1.ne ..).trans h4⟩
theorem Keeps.step {Bd : Bounds} {x' : Joined IK P.b} (h : Keeps P O a x) (hs : Joined.Step P O a Bd true x x') : Keeps P O a x' := by
  cases hs with
  | send cms salt ctx M e req hm hr => exact h.send hm hr
  | test s j ops q hj hn ha hf => exact h.test hj hn ha hf
  | combine s q ops zs hq ha hc =>
    rcases combine_cases (a := a) Bd x.k q zs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_pos h1, h2]; exact h
    · rw [if_neg h1, h2]; exact h.combine hq ha hc
  | reveal s j n y hj hn hg =>
    obtain ⟨i, sh, -, -, hk, o, ho, -, hkid, -⟩ := h.holds
    obtain ⟨-, -, hmu, hsp⟩ := h.jobs s j hj
    rcases reveal_cases ho hk hg with ⟨h1, h2⟩ | ⟨h1, e, he, hb, h2⟩
    · rw [if_neg h1, h2]; exact h
    · obtain ⟨⟨mu, ds, bodies, g, sum⟩, salt, ctx, M⟩ := j
      rw [← hkid] at hsp
      dsimp only at hmu hsp
      subst hmu hsp
      have := h.reveal hj hn he hb
      rw [if_pos h1, h2]
      dsimp only at this ⊢
      exact this
  | answer s n q ops y hq hn hg =>
    by_cases c : s ∈ x.answered
    · obtain ⟨-, j, -, h1, -⟩ := h.nonces s n hn
      obtain rfl := answer_used (h1 c) hg
      rw [if_neg (not_ok' _ _)]; exact h
    · obtain ⟨z, e, g⟩ := h.replies hq hn c
      obtain rfl := gives_unique hg g
      split_ifs with hh
      · exact h.answer hq hn c
      · exact absurd rfl hh
  | commit y op z hg =>
    rcases commit_cases hg with h1 | ⟨cm, h1⟩
    · rw [h1]; exact h
    · rw [h1]; exact h.commit _
theorem keeps_reached {Bd : Bounds} (h : x.Reached P O a Bd true) : Keeps P O a x := by
  obtain ⟨x₀, h0, hr⟩ := h
  induction hr with
  | refl => exact keeps_start h0
  | tail _ hs ih => exact ih.step hs
end Invariant

theorem answers : AnswersAsked := fun IK P O a Bd x hx => by
  have h := keeps_reached hx
  refine ⟨h.behind, fun s q ops hq => ⟨fun n hn hs => ?_, fun hc zs e => ?_⟩⟩
  · obtain ⟨z, e, g⟩ := h.replies hq hn hs
    exact ⟨z, _, g⟩
  · have hf : ∀ ζ, x.k.ledger ζ + charge q.c ζ ≤ P.B * 2 ^ 32 := fun ζ => by have := h.fits s q ops hq hc ζ; omega
    simp only [KeyState.combine] at e
    split_ifs at e
    all_goals first | (cases e; done) | (split at e <;> cases e) | contradiction
end Ledgers
theorem coordinatorFits_all : CoordinatorFits := ⟨Ledgers.begins, Ledgers.answers⟩
end Nilas
