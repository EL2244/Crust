import MoulinCores.Proof.Wire.Ends.Caller

/-! # The invariant for the first kind: the desk, and the record of the board -/
noncomputable section
namespace MoulinCores.Wire.First.Ends
open Common Common.KeyOnly Finset Function Classical Outer Reader
variable {p : Profile} {R : Rings p}

/-- The desk as a desk of the second kind. -/
def base (W : Desk R) : Wire.Desk R :=
  { book := W.book, named := fun n => (W.named n).map fun f i => (f i).holds, marks := fun _ _ => some fun _ _ => (0, default, 0),
    lead := W.lead, tested := W.tested }
/-- The label of the second kind for the same step. -/
def down : Label R → Wire.Label | .top a m => .top a m | .stage a s v => .stage a s v | .open a v | .answer a v _ => .release a v
@[simp] theorem down_attempt (l : Label R) : (down l).attempt = l.attempt := by cases l <;> rfl
@[simp] theorem down_kit (l : Label R) : (down l).kit = l.kit := by cases l <;> rfl
theorem down_masks (l : Label R) : (down l).Masks (p := p) ↔ Masks l := by cases l <;> rfl
/-- The label is no answer. -/
def Booked : Label R → Prop | .answer .. => False | _ => True
theorem down_inj {l l' : Label R} (h : Booked l) (h' : Booked l') (e : down l = down l') : l = l' := by
  cases l <;> cases l' <;> simp_all [down, Booked]

theorem base_note (W : Desk R) (named pool) {B : Book p} {x : Call p} {r : x.Reply} (h : Says W.book B x r) :
    (base W).note (fun i => (named i).holds) (fun _ _ => (0, default, 0)) B x r =
      (base (W.note named pool B x r).1, (W.note named pool B x r).2.map fun m => (m.1, down m.2)) := by
  have nm (n : ℕ) : (fun k => if k = none ∨ k = some n then some (((base W).named k).getD fun i => (named i).holds) else (base W).named k) =
      (base ((W.name none named).name n named)).named := by
    funext k
    by_cases e : k = some n
    · subst e; simp only [base, Desk.name, update_self, or_true, if_true, update_of_ne (Option.some_ne_none n)]; cases W.named n <;> rfl
    · by_cases e' : k = none
      · subst e'; simp only [base, Desk.name, update_of_ne e, update_self, true_or, if_true]; cases W.named none <;> rfl
      · simp only [base, Desk.name, update_of_ne e, update_of_ne e', e, e', or_self, if_false]
  cases x with
  | act n x =>
    cases r with
    | none => cases x <;> rfl
    | some r =>
      cases x with
      | pass => exact Prod.ext (congrArg (fun z => ({ base W with book := B, named := z } : Wire.Desk R)) (nm n)) rfl
      | «open» i j κ =>
        refine Prod.ext rfl ?_
        simp only [Wire.Desk.note, Desk.note]
        split <;> simp_all [down]
      | release i j =>
        obtain ⟨v, -, e⟩ := h
        simp only [Wire.Desk.note, Desk.note, e, Option.getD_some, Option.map_some, down]
        refine Prod.ext ?_ rfl
        simp only [base, Option.getD_some, update_eq_self]
      | _ => rfl
  | _ => rfl
theorem note_booked (W : Desk R) (named pool B x r j l) (h : (W.note named pool B x r).2 = some (j, l)) : Booked l := by
  cases x with
  | act n x =>
    cases r with
    | none => cases x <;> exact nomatch h
    | some r =>
      cases x with
      | top => cases h; trivial
      | «open» => simp only [Desk.note] at h; split at h <;> cases h; trivial
      | release => obtain ⟨v, -, e⟩ := Option.map_eq_some_iff.1 h; cases e; trivial
      | _ => exact nomatch h
  | _ => exact nomatch h

variable (C : Finset p.Party) (N : Counts) (key : Key)
/-- The facts on the desk, the vault and the noises. -/
structure Held (W : Desk R) (V : Vault p) (y : Name → p.Party → Vec 5 Fq) : Prop where
  kept : Kept C N (base W) V y
  once : ∀ a a' j w w', W.book.opens a p.last j = some w → W.book.opens a' p.last j = some w' → w.kit = w'.kit → a = a'
  pooled : ∀ a j v r, W.book.opens a p.last j = some v → W.book.At a.1 r → v.kit.1 = W.pool (r.nonce a.2).1
  crews : ∀ j n r, W.book.status j n ≠ .idle → W.book.At n r → r.program = .nonces → W.book.Under (W.pool n) r.crew
/-- What a step leaves as it stands. -/
structure Stays (W : Desk R) (V : Vault p) (y : Name → p.Party → Vec 5 Fq) (W' : Desk R) (V' : Vault p) (y' : Name → p.Party → Vec 5 Fq) :
    Prop where
  still : Still (base W) V y (base W') V' y'
  named : ∀ k, W.named k ≠ none → W'.named k = W.named k
  pool : ∀ n, n < W.book.requests.length → W'.pool n = W.pool n
  grows : Grows W.book W'.book
/-- The values and points of a lot stand. -/
def Settled (W : Desk R) : Lot → Prop
  | .pool n => W.named (some n) ≠ none ∧ W.named none ≠ none
  | .kit κ => W.named (some κ.1) ≠ none ∧ .kit κ ∈ W.book.made
  | .nonce ν => W.named (some ν.1) ≠ none ∧ .nonce ν ∈ W.book.made
/-- The job holds the values and points of the lot. -/
def Canon (W : Desk R) (V : Vault p) (J : Job R) (y : Lot) : Prop := W.book.Under y.batch J.crew ∧ match y with
  | .pool n => J.named.blind = (W.at' n 0).blind ∧ J.named.holds.gamma = (W.at' none 0).holds.gamma ∧ J.fixed.key = key.2
  | .kit κ => J.named.holds.mask = (W.at' κ.1 κ.2).holds.mask ∧ J.named.holds.cells = (W.at' κ.1 κ.2).holds.cells ∧
      J.named.screen = (W.at' κ.1 κ.2).screen ∧ J.named.factor = (W.at' κ.1 κ.2).factor ∧ J.mask = (V.kits κ).mask ∧
      J.cell = Fin.ofNat 64 (V.kits κ).cell
  | .nonce ν => J.kit.1 = W.pool ν.1 ∧ J.named.holds.product = (W.at' ν.1 ν.2).holds.product ∧ J.product = (V.nonces ν).product
/-- The record of the board follows the desk. -/
structure Follows (W : Desk R) (V : Vault p) (y : Name → p.Party → Vec 5 Fq) (Bd : Record R) (who : Label R → Finset p.Party) : Prop where
  fixed : ∀ a, Bd.fixed a = if a ∈ W.book.rounded then some (fixedOf key W V a) else none
  sent : ∀ l j, Booked l → (j ∈ who l ↔ Sent W.book j (down l))
  answers : ∀ a v e j, j ∈ who (.answer a v e) → (a, j) ∈ W.answered ∧ W.book.releases a j = some v
  jobs : ∀ l J, Bd.jobs l = some J → ∃ j r, Sent W.book j (down l) ∧ W.book.At l.attempt.1 r ∧ J = jobOf key W V y r l
  filed : ∀ l j, j ∈ who l → Bd.jobs l ≠ none
  lots : ∀ z J, Bd.lots z = some J → Settled W z ∧ Canon key W V J z
  given : Bd.given = W.deposited
  last : ∀ a j, Bd.last a j = W.book.opens a p.last j
  tested : ∀ a j, (a, j) ∈ Bd.tested → Late W.book j a
  checked : ∀ a j v, Bd.checked a j = some v → W.book.status j a.1 = .passed ∧
    (W.book.phase j a = none ∨ W.book.phase j a = some (.releasing, v))
  passes : ∀ a j, (a, j) ∈ W.checked → Bd.checked a j ≠ none
  opened : ∀ κ j a v, Bd.opened κ j = some (a, v) ↔ W.book.releases a j = some v ∧ v.kit = κ
  answered : ∀ κ j, (κ, j) ∈ Bd.answered → ∃ a v, W.book.releases a j = some v ∧ v.kit = κ ∧ (a, j) ∈ W.answered

variable {C N key} {W W' : Desk R} {V V' : Vault p} {y y' : Name → p.Party → Vec 5 Fq} {j : p.Party} {l : Label R}
theorem Held.sound (k : Held C N W V y) : W.book.Sound C := k.kept.sound
theorem Held.named (k : Held C N W V y) {j n} (h : W.book.status j n = .passed) : W.named (some n) ≠ none := fun e =>
  (k.kept.named j n h).1 (by simp [base, e])
theorem Held.keyed (k : Held C N W V y) {j n} (h : W.book.status j n = .passed) : W.named none ≠ none := fun e =>
  (k.kept.named j n h).2 (by simp [base, e])
theorem name_stays (W : Desk R) (named n k) (e : W.named k ≠ none) : (W.name n named).named k = W.named k := by
  by_cases x : k = n
  · subst x
    obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 e
    simp [Desk.name, e]
  · exact update_of_ne x ..
theorem names_stay (W : Desk R) (named n k) (e : W.named k ≠ none) : ((W.name none named).name n named).named k = W.named k := by
  rw [name_stays _ _ _ _ (by rwa [name_stays W _ _ _ e]), name_stays W _ _ _ e]
theorem at_lt {B : Book p} {n r} (h : B.At n r) : n < B.requests.length := (List.getElem?_eq_some_iff.1 h).1
theorem under_at {B : Book p} {n c} (h : B.Under n c) : ∃ r, B.At n r ∧ r.crew = c := Option.map_eq_some_iff.1 h
theorem Stays.at' (st : Stays W V y W' V' y') {k} (h : W.named k ≠ none) (i) : W'.at' k i = W.at' k i := by simp only [Desk.at', st.named k h]
theorem Stays.fixedOf (st : Stays W V y W' V' y') {a} (h : a ∈ W.book.rounded) : fixedOf key W' V' a = fixedOf key W V a := by
  obtain ⟨x, -, z⟩ := st.still.tries a h
  simp only [Ends.fixedOf, x, show W'.lead a = W.lead a from z]
theorem Stays.settled (st : Stays W V y W' V' y') {z} (h : Settled W z) : Settled W' z := by
  cases z with
  | pool n => exact ⟨by rw [st.named _ h.1]; exact h.1, by rw [st.named _ h.2]; exact h.2⟩
  | kit κ | nonce κ => exact ⟨by rw [st.named _ h.1]; exact h.1, st.grows.made h.2⟩
theorem Stays.canon (st : Stays W V y W' V' y') {J z} (h : Settled W z) (c : Canon key W V J z) : Canon key W' V' J z := by
  obtain ⟨r, hr, e⟩ := under_at c.1
  refine ⟨e ▸ (st.still.requests _ _ hr).under, ?_⟩
  have c := c.2
  cases z with
  | pool n => simpa only [st.at' h.1, st.at' h.2] using c
  | kit κ => simpa only [st.at' h.1, st.still.kits _ h.2] using c
  | nonce ν => simpa only [st.at' h.1, st.still.nonces _ h.2, st.pool ν.1 (at_lt hr)] using c
theorem Canon.agree {J J' : Job R} {z} (c : Canon key W V J z) (c' : Canon key W V J' z) : J.Agree J' z := by
  have e := c.1.unique c'.1
  have c := c.2; have c' := c'.2
  cases z with
  | pool n => exact ⟨e, c.1.trans c'.1.symm, c.2.1.trans c'.2.1.symm, c.2.2.trans c'.2.2.symm⟩
  | kit κ => exact ⟨e, c.1.trans c'.1.symm, c.2.1.trans c'.2.1.symm, c.2.2.1.trans c'.2.2.1.symm, c.2.2.2.1.trans c'.2.2.2.1.symm,
      c.2.2.2.2.1.trans c'.2.2.2.2.1.symm, c.2.2.2.2.2.trans c'.2.2.2.2.2.symm⟩
  | nonce ν => exact ⟨e, c.1.trans c'.1.symm, c.2.1.trans c'.2.1.symm, c.2.2.trans c'.2.2.symm⟩

theorem crewOf_under {r c} (h : W.book.Under l.kit.1 c) (hl : ¬ Booked l ∨ ∃ a v, l = .open a v) : W.crew r l = c := by
  obtain ⟨r', hr, rfl⟩ := under_at h
  cases l with
  | «open» a v | answer a v e => simp [Desk.crew, Desk.program, show W.book.requests[v.kit.1]? = _ from hr]
  | _ => simp [Booked] at hl
/-- What stands once a signer has sent under a label. -/
theorem Held.sender (k : Held C N W V y) (h : Sent W.book j (down l)) {r} (hr : W.book.At l.attempt.1 r) :
    l.attempt ∈ W.book.rounded ∧ j ∈ r.honest C ∧ W.named none ≠ none ∧ W.named (some l.attempt.1) ≠ none ∧
      Settled W (.nonce (r.nonce l.attempt.2)) ∧
      (Masks l → Settled W (.kit l.kit) ∧ l.kit.1 = W.pool (r.nonce l.attempt.2).1 ∧ ∃ c, W.book.Under l.kit.1 c ∧
        W.book.Under (r.nonce l.attempt.2).1 c ∧ p.signers c = p.signers r.crew) := by
  have hs := k.sound
  obtain ⟨ro, -, r', tr, hj⟩ := k.kept.sender h
  rw [down_attempt] at ro tr
  obtain rfl := hr.unique tr.1
  have pa := h.passed hs
  rw [down_attempt] at pa
  obtain ⟨c₁, c₂, rn, c₃, c₄, -⟩ := hs.carried hr (l := j) (by simp [pa]) (Request.carries_nonce tr.2.1 tr.2.2)
  refine ⟨ro, hj, k.keyed pa, k.named pa, ⟨k.named c₁, c₂⟩,
    fun hm => ?_⟩
  obtain ⟨v, o, e⟩ := h.kit hs ((down_masks l).2 hm)
  rw [down_attempt] at o; rw [down_kit] at e
  obtain ⟨-, -, -, -, r', tr', -, f⟩ := hs.opens _ _ j v o
  obtain rfl := hr.unique tr'.1
  obtain ⟨rn', b₁, b₂, -⟩ := hs.born _ c₂
  obtain rfl := b₁.unique c₃
  have po := k.pooled _ j v r o hr
  exact e ▸ ⟨⟨k.named (f rfl).1.1, k.kept.kits _ j v o⟩, po, rn'.crew, po ▸ k.crews j _ rn' (by rw [show W.book.status j (r.nonce l.attempt.2).1 = _ from c₁]; simp) b₁ b₂,
    b₁.under, c₄⟩
theorem Held.signers (k : Held C N W V y) (h : Sent W.book j (down l)) {r} (hr : W.book.At l.attempt.1 r) :
    p.signers (W.crew r l) = p.signers r.crew := by
  cases l with
  | «open» a v => obtain ⟨-, -, c, u, -, e⟩ := (k.sender h hr).2.2.2.2.2 trivial; rw [crewOf_under u (.inr ⟨_, _, rfl⟩), e]
  | answer a v e => obtain ⟨-, -, c, u, -, e⟩ := (k.sender h hr).2.2.2.2.2 trivial; rw [crewOf_under u (.inl id), e]
  | _ => rfl
theorem Stays.under (st : Stays W V y W' V' y') {n c} (h : W.book.Under n c) : W'.book.Under n c :=
  let ⟨_, hr, e⟩ := under_at h; e ▸ (st.still.requests _ _ hr).under
/-- The job of a label under which someone has sent stays as it is. -/
theorem Stays.job (st : Stays W V y W' V' y') (k : Held C N W V y) (h : Sent W.book j (down l)) {r} (hr : W.book.At l.attempt.1 r) :
    jobOf key W' V' y' r l = jobOf key W V y r l := by
  obtain ⟨ro, -, n₀, n₁, n₂, hk⟩ := k.sender h hr
  have t := (st.still.tries _ ro).2.1
  have v₁ := st.still.nonces _ n₂.2
  have cr : W'.crew r l = W.crew r l := by
    cases l with
    | «open» a v => obtain ⟨-, -, c, u, -⟩ := hk trivial; rw [crewOf_under u (.inr ⟨_, _, rfl⟩), crewOf_under (st.under u) (.inr ⟨_, _, rfl⟩)]
    | answer a v e => obtain ⟨-, -, c, u, -⟩ := hk trivial; rw [crewOf_under u (.inl id), crewOf_under (st.under u) (.inl id)]
    | _ => rfl
  by_cases hm : Masks l
  · obtain ⟨n₃, -⟩ := hk hm
    simp only [jobOf, if_pos hm, jobAt, Desk.points, st.fixedOf ro, st.at' n₀, st.at' n₁, st.at' n₂.1, st.at' n₃.1, t, v₁,
      st.still.kits _ n₃.2, cr]
  · simp only [jobOf, if_neg hm, jobAt, bare, bareNamed, Desk.points, st.fixedOf ro, st.at' n₀, st.at' n₁, st.at' n₂.1, t, v₁, cr]
theorem jobOf_crew (r : Request p) : (jobOf key W V y r l).crew = W.crew r l := by simp only [jobOf]; split_ifs <;> rfl
theorem jobOf_fixed (r : Request p) : (jobOf key W V y r l).fixed = fixedOf key W V l.attempt := by simp only [jobOf]; split_ifs <;> rfl
theorem jobOf_nonce (r : Request p) : (jobOf key W V y r l).nonce = r.nonce l.attempt.2 := by simp only [jobOf]; split_ifs <;> rfl
theorem jobOf_noise (r : Request p) : (jobOf key W V y r l).noise = y l.attempt := by simp only [jobOf]; split_ifs <;> rfl
/-- The job of an Open or an Answer holds the values of its three lots. -/
theorem Held.canon (k : Held C N W V y) (h : Sent W.book j (down l)) {r} (hr : W.book.At l.attempt.1 r) :
    ∀ z ∈ Record.lotsOf (jobOf key W V y r l) l, Settled W z ∧ Canon key W V (jobOf key W V y r l) z := by
  obtain ⟨-, -, n₀, -, n₂, hk⟩ := k.sender h hr
  have main (hm : Masks l) (hl : ¬ Booked l ∨ ∃ a v, l = .open a v) : let J := jobOf key W V y r l
      ∀ z ∈ [Lot.pool J.kit.1, .kit J.kit, .nonce J.nonce], Settled W z ∧ Canon key W V J z := by
    obtain ⟨n₃, e, c, u₃, u₂, -⟩ := hk hm
    simp only [jobOf, if_pos hm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, crewOf_under u₃ hl]
    exact ⟨⟨⟨n₃.1, n₀⟩, u₃, rfl, rfl, rfl⟩, ⟨n₃, u₃, rfl, rfl, rfl, rfl, rfl, rfl⟩, n₂, u₂, e, rfl, rfl⟩
  cases l with
  | «open» a v => exact main trivial (.inr ⟨_, _, rfl⟩)
  | answer a v e => exact main trivial (.inl id)
  | _ => exact nofun

theorem note_stays (W : Desk R) (named pool B x r) : let W' := (W.note named pool B x r).1
    W'.book = B ∧ (∀ k, W.named k ≠ none → W'.named k = W.named k) ∧ (∀ n, n < W.book.requests.length → W'.pool n = W.pool n) ∧
      W'.checked = W.checked ∧ W'.answered = W.answered ∧ W'.deposited = W.deposited := by
  cases x with
  | propose => exact ⟨rfl, fun _ _ => rfl, fun n h => update_of_ne h.ne .., rfl, rfl, rfl⟩
  | act n x =>
    cases r with
    | none => cases x <;> exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
    | some r =>
      cases x with
      | pass => exact ⟨rfl, names_stay W named n, fun _ _ => rfl, rfl, rfl, rfl⟩
      | _ => exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
  | _ => exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
theorem admits_base {x : Call p} (h : W.Admits N x) : (base W).Admits N x := by
  cases x with
  | act n x => cases x <;> first | trivial | exact h.2 | exact h
  | _ => trivial

end MoulinCores.Wire.First.Ends
