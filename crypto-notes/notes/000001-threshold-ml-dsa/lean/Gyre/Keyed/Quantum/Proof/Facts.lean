import Gyre.Keyed.Quantum.Proof.Values
/-! # What the invariant gives at each check of honest code -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators
variable {p : Setup} {π : Primitives} {T : Table p π} {z : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {enc : Use × Digest → Bytes}
  {m : Mem p π} {l l' : Log p π}

theorem same (hc : ¬ Clash l) {a b d} (ha : (a, d) ∈ l) (hb : (b, d) ∈ l) : a = b := by
  by_contra h; exact hc ⟨_, ha, .inr ⟨_, hb, h, rfl⟩⟩
theorem nonzero (hc : ¬ Clash l) {a} (ha : (a, 0) ∈ l) : False := hc ⟨_, ha, .inl rfl⟩
theorem Clash.mono (h : Clash l) (s : l ⊆ l') : Clash l' :=
  let ⟨a, ha, e⟩ := h; ⟨a, s ha, e.imp id fun ⟨b, hb, e⟩ => ⟨b, s hb, e⟩⟩
/-- Nonces of processes differ. -/
def Apart (p : Setup) (ν : ℕ → Digest) : Prop := ∀ n n', n < p.procs → n' < p.procs → ν n = ν n' → n = n'
theorem apart_of {v : Fin p.procs → Digest} (h : Function.Injective v) : Apart p (nth v) := fun n n' a b e => by
  simp only [nth, a, b, dif_pos] at e; simpa using h e
variable (S : Sound T z ν inlaid enc m l)
include S
theorem Sound.fine {x} (hx : x ∈ m.state.procs) : ∃ n, m.state.procs[n]? = some x ∧ Fine T z ν inlaid m l n x :=
  let ⟨n, h⟩ := List.getElem?_of_mem hx; ⟨n, h, S.procs n x h⟩
theorem Sound.passes (he : Function.Injective enc) {i u d s} (hi : i ∉ p.C) (h : checkedV z enc m.book i u d s) : Signed z m.state l i d u := by
  cases s with
  | none => exact h.elim
  | some s =>
    simp only [checkedV, Option.elim_some, verdict, if_neg hi] at h
    obtain ⟨-, u', d', e, hs⟩ := S.signed _ (h.2 trivial)
    cases he e; exact hs
theorem Sound.batch_eq (hc : ¬ Clash l) {x y a b} (hx : x ∈ m.state.procs) (hy : y ∈ m.state.procs) (ha : x.batch = some a) (hb : y.batch = some b)
    (e : a.sid = b.sid) : a = b ∧ x.task = y.task := by
  obtain ⟨n, -, F⟩ := S.fine hx; obtain ⟨n', -, F'⟩ := S.fine hy
  have := same hc (F.listed a ha).1 (e ▸ (F'.listed b hb).1)
  obtain ⟨e₁, e₂, e₃⟩ := Node.list.inj this
  exact ⟨by cases a; cases b; simp_all, e₁⟩
theorem Sound.job_eq (hc : ¬ Clash l) {x y} (hx : x ∈ m.state.procs) (hy : y ∈ m.state.procs) (e : x.task = y.task) :
    x.job = y.job ∧ x.key = y.key := by
  obtain ⟨n, -, F⟩ := S.fine hx; obtain ⟨n', -, F'⟩ := S.fine hy
  obtain ⟨c, hc₁, a⟩ := F.task; obtain ⟨c', hc₂, b⟩ := F'.task
  rw [← e] at b
  cases hj : x.job <;> cases hj' : y.job <;> simp only [hj, hj'] at a b
  · exact ⟨rfl, a.2.1.trans b.2.1.symm⟩
  · cases same hc a.1 b.1
  · cases same hc a.1 b.1
  · obtain ⟨e₁, -, e₃⟩ := Node.task.inj (same hc a.1 b.1)
    have e₃ := Option.some.inj e₃
    obtain ⟨e₄, e₅⟩ := Node.key.inj (same hc a.2.1 (e₃ ▸ b.2.1))
    exact ⟨e₁, Prod.ext e₄ (Prod.ext e₅ e₃)⟩
/-- One process for each address. -/
theorem Sound.one (hν : Apart p ν) (hc : ¬ Clash l) {n n' : ℕ} {x y a b} (hx : m.state.procs[n]? = some x) (hy : m.state.procs[n']? = some y)
    (ha : x.batch = some a) (hb : y.batch = some b) (e : a.sid = b.sid) (e' : x.party = y.party) : n = n' := by
  obtain ⟨rfl, -⟩ := S.batch_eq hc (List.mem_of_getElem? hx) (List.mem_of_getElem? hy) ha hb e
  have F := S.procs n x hx; have F' := S.procs n' y hy
  have := (F.listed a ha).2.1.symm.trans (e' ▸ (F'.listed a hb).2.1)
  exact hν n n' F.honest.2.1 F'.honest.2.1 (by rw [← F.honest.2.2, ← F'.honest.2.2]; exact (Prod.mk.inj (Option.some.inj this)).1)
theorem Sound.dealer_eq (hν : Apart p ν) (hc : ¬ Clash l) {sid i x y} (hx : Dealer m.state sid i x) (hy : Dealer m.state sid i y) : x = y := by
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hx.1; obtain ⟨n', hn'⟩ := List.getElem?_of_mem hy.1
  obtain ⟨a, ha, e₁⟩ := Option.map_eq_some_iff.1 hx.2.2; obtain ⟨b, hb, e₂⟩ := Option.map_eq_some_iff.1 hy.2.2
  cases S.one hν hc hn hn' ha hb (e₁.trans e₂.symm) (hx.2.1.trans hy.2.1.symm)
  exact Option.some.inj (hn.symm.trans hn')
variable (he : Function.Injective enc) {A : Set (Node p π)} (af : After T l l' A) (hc : ¬ Clash l')
include he af hc
theorem Sound.hello {task i v ek s} (hi : i ∉ p.C) (hA : .hello task i v ek ∈ A) (h : checkedV z enc m.book i .hello (T.hash (.hello task i v ek)) s) :
    ∃ y ∈ m.state.procs, y.party = i ∧ y.task = task ∧ (y.nonce, y.spare.1) = (v, ek) := by
  obtain ⟨y, hy, e, hl⟩ := S.passes he hi h
  obtain ⟨e₁, -, e₂, e₃⟩ := Node.hello.inj (same hc (af.1.subset hl) (af.2.1 _ hA))
  exact ⟨y, hy, e, e₁, Prod.ext e₂ e₃⟩
/-- No honest party objects to an honest dealer. -/
theorem Sound.objection {c i j s} (hr : m.state.record = some c) (hp : m.state.procs ≠ []) (hi : i ∉ p.C)
    (hA : .objection (c.keys i).2 (c.keys j).1 ∈ A)
    (h : checkedV z enc m.book i .objection (T.hash (.objection (c.keys i).2 (c.keys j).1)) s) : j ∈ p.C := by
  obtain ⟨c', hc', j', hj', hl⟩ := S.passes he hi h
  obtain ⟨c'', hc'', inj⟩ := S.record hp
  cases hr.symm.trans hc'; cases hr.symm.trans hc''
  obtain ⟨-, e⟩ := Node.objection.inj (same hc (af.1.subset hl) (af.2.1 _ hA))
  exact inj e ▸ hj'
theorem Sound.link {u i ek s} (hi : i ∉ p.C) (hA : .link u ek ∈ A) (h : checkedV z enc m.book i .link (T.hash (.link u ek)) s) : ek = (z.kem i).1 := by
  obtain ⟨u', hl⟩ := S.passes he hi h
  exact (Node.link.inj (same hc (af.1.subset hl) (af.2.1 _ hA))).2.symm
/-- A signed header of an honest dealer is its own. -/
theorem Sound.head {sid i k s} (hi : i ∉ p.C) (hA : .head sid i k ∈ A) (h : checkedV z enc m.book i .header (T.hash (.head sid i k)) s) :
    ∃ y, Dealer m.state sid i y ∧ y.own.map (·.1) = some k := by
  obtain ⟨y, hy, e, b, hb, o, ho, hl⟩ := S.passes he hi h
  obtain ⟨e₁, -, e₂⟩ := Node.head.inj (same hc (af.1.subset hl) (af.2.1 _ hA))
  exact ⟨y, ⟨hy, e, by rw [Option.mem_def.1 hb]; exact congrArg some e₁⟩, by rw [Option.mem_def.1 ho]; exact congrArg some e₂⟩
omit he in
/-- A parcel under the header of an honest dealer is its own. -/
theorem Sound.parcel {x y b i D h w} (hx : x ∈ m.state.procs) (hb : x.batch = some b) (hy : Dealer m.state b.sid i y) (ho : y.own.map (·.1) = h i)
    (hne : i ≠ x.party) (hA : .parcel (w i) ∈ A) (op : openedV T x.party (rows x.job b.M) b D h w) :
    y.batch = some b ∧ y.job = x.job ∧ w i = parcelAt T z ν inlaid m (rows x.job b.M) b i x.party ∧ (w i).isSome := by
  have hc₀ : ¬ Clash l := fun a => hc (a.mono af.1.subset)
  obtain ⟨b', hb', e⟩ := Option.map_eq_some_iff.1 hy.2.2
  obtain ⟨rfl, et⟩ := S.batch_eq hc₀ hy.1 hx hb' hb e
  have ej := (S.job_eq hc₀ hy.1 hx et).1
  obtain ⟨n, -, F⟩ := S.fine hy.1; obtain ⟨n', -, F'⟩ := S.fine hx
  obtain ⟨-, e₁, -, e₂⟩ := F.dealt b' hb'
  rw [hy.2.1, ej] at e₁ e₂
  have := op.2.2.2 i
  rw [← ho, e₁] at this
  obtain ⟨-, -, rfl | ⟨a, ha, -, hd⟩⟩ := this
  · exact (hne rfl).elim
  have hM : (b'.M x.party).isSome := by rw [(F'.listed b' hb).2.1]; rfl
  have hr : x.party ∈ roll (listed b'.M) := by simp [roll, listed, hM]
  simp only [headAt, List.getElem?_map, List.getElem?_idxOf hr, Option.map_some, Option.some.injEq] at hd
  have := same hc (af.1.subset (e₂ _ hM)) (hd ▸ af.2.1 _ hA)
  exact ⟨hb', ej, (Node.parcel.inj this).symm, by rw [Option.mem_def.1 ha]; rfl⟩
omit he af hc in
/-- An honest dealer's parcel unmasks to its own key. -/
theorem Sound.unmask {x b i a r} (hx : x ∈ m.state.procs) (hb : x.batch = some b) (hi : i ∉ p.C)
    (ha : parcelAt T z ν inlaid m r b i x.party = some a) (s) : unmaskV T z ν inlaid m x b i a s = some ((T.keys (b.sid, i)).1 x.party) := by
  obtain ⟨n, -, F⟩ := S.fine hx
  have h₁ : i ∉ x.objected := fun h => hi (F.objected h)
  have h₂ : (x.party, i) ∉ b.objections := fun h => ((F.listed b hb).2.2.2.2.2.1 _ h).2.2.2.elim F.honest.1 hi
  simp only [parcelAt, h₂, if_false, linkOf, F.honest.1, not_false_eq_true, if_true, Option.map_some, Option.bind_eq_some_iff,
    Option.some.injEq] at ha
  obtain ⟨-, -, rfl⟩ := ha
  have hu : (uniformKey p.C True z x.party (z.link i x.party).1).isSome := by
    simp only [uniformKey, Option.isSome_map, List.find?_isSome]
    exact ⟨i, List.mem_finRange _, by simp [hi]⟩
  obtain ⟨K, hK⟩ := Option.isSome_iff_exists.1 hu
  have d₁ : decide ((x.party, i) ∈ b.objections) = false := decide_eq_false h₂
  have d₂ : decide ((x.party, i) ∈ b.objections ∨ i ∈ x.objected ∧ s.isSome = true) = false := decide_eq_false (by simp [h₁, h₂])
  unfold unmaskV opensAt
  dsimp only
  rw [if_neg h₁, d₁, d₂, if_neg Bool.false_ne_true]
  dsimp only
  rw [hK, Option.getD_some, Option.getD_some, add_sub_cancel_right, if_pos rfl]
/-- A message that passes has the approval of the process's caller, or of `T` parties, where corrupt ones count. -/
theorem Sound.allowed {x t σ r} (hx : x ∈ m.state.procs) (hk : (.key x.key.1 x.key.2.1, x.key.2.2) ∈ l)
    (hA : σ.elim (.message t) (fun _ => .approval (r, x.key.2.2) t) ∈ A)
    (h : allowedV T z enc m.book x.approved (r, x.key.2.2) t σ) :
    (x.party, (x.key.1, x.key.2.1), t) ∈ m.state.approved ∨ p.T ≤ #p.C + #{j | (j, (x.key.1, x.key.2.1), t) ∈ m.state.approved} := by
  obtain ⟨n, -, F⟩ := S.fine hx
  cases σ with
  | none =>
    obtain ⟨a, ha, hs⟩ := F.approved _ h
    cases same hc (af.1.subset ha) (af.2.1 _ hA); exact .inl hs
  | some σ =>
    refine .inr (le_trans h ((card_le_card fun i hi => ?_).trans (card_union_le _ _)))
    by_cases c : i ∈ p.C
    · exact mem_union_left _ c
    obtain ⟨rho, t', a, k, h₁, h₂, h₃⟩ := S.passes he c (mem_filter.1 hi).2
    obtain ⟨rfl, rfl⟩ := Node.approval.inj (same hc (af.1.subset h₂) (af.2.1 _ hA))
    obtain ⟨rfl, rfl⟩ := Node.key.inj (same hc (af.1.subset h₁) (af.1.subset hk))
    exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h₃⟩)
/-- A signed statement of an honest party was made by its process in that batch. -/
theorem Sound.statement {u sid V a i s} (hi : i ∉ p.C) (hA : .statement u sid V a ∈ A)
    (h : checkedV z enc m.book i .statement (T.hash (.statement u sid V a)) s) :
    ∃ y, Dealer m.state sid i y ∧ T.hash (.statement u sid V a) ∈ y.said := by
  obtain ⟨y, hy, e, hs⟩ := S.passes he hi h
  obtain ⟨n, -, F⟩ := S.fine hy
  cases hb : y.batch with
  | none => rw [(F.idle hb).2.2.1] at hs; cases hs
  | some b =>
    obtain ⟨u', V', a', hl⟩ := F.said b hb _ hs
    exact ⟨y, ⟨hy, e, by rw [hb]; exact congrArg some (Node.statement.inj (same hc (af.1.subset hl) (af.2.1 _ hA))).2.1⟩, hs⟩
end Gyre.Keyed.Typed.Lifted
