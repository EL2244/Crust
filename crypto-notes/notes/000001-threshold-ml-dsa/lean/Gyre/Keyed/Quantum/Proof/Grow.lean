import Gyre.Keyed.Quantum.Proof.Facts
/-! # The invariant under changes of the memory -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators
variable {p : Setup} {π : Primitives} {T : Table p π} {z : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {enc : Use × Digest → Bytes}
  {m m' : Mem p π} {l l' : Log p π}

/-- `y` is a later form of `x`. -/
def Like (x y : Proc p π) : Prop := y.party = x.party ∧ y.task = x.task ∧ y.nonce = x.nonce ∧ y.spare = x.spare ∧ x.said ⊆ y.said ∧
  (∀ b ∈ x.batch, y.batch = some b ∧ y.own = x.own ∧ y.out = x.out) ∧ (x.halted = true → y.halted = true)
theorem Like.refl (x : Proc p π) : Like x x := ⟨rfl, rfl, rfl, rfl, fun _ => id, fun _ h => ⟨h, rfl, rfl⟩, id⟩
structure Grow (m m' : Mem p π) : Prop where
  record : ∀ c ∈ m.state.record, m'.state.record = some c
  links : m.state.procs ≠ [] → m'.book.links = m.book.links
  procs : ∀ x ∈ m.state.procs, ∃ y ∈ m'.state.procs, Like x y
  disk : m.state.disk <+: m'.state.disk
  approved : m.state.approved ⊆ m'.state.approved
  streams : ∀ sid i x, Dealer m.state sid i x → m'.streams (sid, i) = m.streams (sid, i)
theorem Grow.dealer (G : Grow m m') {sid i x} (h : Dealer m.state sid i x) : ∃ y, Dealer m'.state sid i y ∧ y.out = x.out ∧ (x.halted = true → y.halted = true) := by
  obtain ⟨y, hy, k⟩ := G.procs x h.1
  obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.1 h.2.2
  exact ⟨y, ⟨hy, k.1.trans h.2.1, by rw [(k.2.2.2.2.2.1 b hb).1]; exact congrArg some e⟩, (k.2.2.2.2.2.1 b hb).2.2, k.2.2.2.2.2.2⟩
theorem Signed.grow (G : Grow m m') (s : l ⊆ l') {i d u} (h : Signed z m.state l i d u) : Signed z m'.state l' i d u := by
  cases u with
  | link => exact h.imp fun _ h => s h
  | hello =>
    obtain ⟨x, hx, e, h⟩ := h
    obtain ⟨y, hy, k⟩ := G.procs x hx
    exact ⟨y, hy, k.1.trans e, by rw [k.2.1, k.2.2.1, k.2.2.2.1]; exact s h⟩
  | header =>
    obtain ⟨x, hx, e, b, hb, o, ho, h⟩ := h
    obtain ⟨y, hy, k⟩ := G.procs x hx
    exact ⟨y, hy, k.1.trans e, b, (k.2.2.2.2.2.1 b hb).1, o, (k.2.2.2.2.2.1 b hb).2.1.trans ho, s h⟩
  | objection => obtain ⟨c, hc, j, hj, h⟩ := h; exact ⟨c, G.record c hc, j, hj, s h⟩
  | statement =>
    obtain ⟨x, hx, e, h⟩ := h
    obtain ⟨y, hy, k⟩ := G.procs x hx
    exact ⟨y, hy, k.1.trans e, k.2.2.2.2.1 h⟩
  | approval => obtain ⟨a, b, c, d, h₁, h₂, h₃⟩ := h; exact ⟨a, b, c, d, s h₁, s h₂, G.approved h₃⟩
  | certificate => trivial
theorem linkOf_congr {b b' : Book p.N π} (e : b'.links = b.links) : linkOf z b' = linkOf z b := by
  funext i j; simp only [linkOf, e]
theorem streamAt_congr {sid j} (e : m'.streams (sid, j) = m.streams (sid, j)) (r) : streamAt T z ν inlaid m' r sid j = streamAt T z ν inlaid m r sid j := by
  funext a; unfold streamAt; rw [rd_congr T z ν inlaid (m := m') (m' := m)]
  rintro _ _ _ _ h; cases h; exact e
theorem rd_other {x : In p π} (h : ∀ k sid i l, x ≠ .stream k sid i l) (m m' : Mem p π) : rd T z ν inlaid m x = rd T z ν inlaid m' x :=
  rd_congr T z ν inlaid x fun k sid i l e => (h k sid i l e).elim
theorem made_congr {b : Batch p π} {j} (e : m'.streams (b.sid, j) = m.streams (b.sid, j)) (e' : m'.book.links = m.book.links) (r) :
    polyAt T z ν inlaid m' r b.sid b.M j = polyAt T z ν inlaid m r b.sid b.M j ∧
    parcelAt T z ν inlaid m' r b j = parcelAt T z ν inlaid m r b j ∧ headAt T z ν inlaid m' r b j = headAt T z ν inlaid m r b j := by
  have h₁ : polyAt T z ν inlaid m' r b.sid b.M j = polyAt T z ν inlaid m r b.sid b.M j := by
    funext t; simp only [polyAt, streamAt_congr e]
  have h₂ : parcelAt T z ν inlaid m' r b j = parcelAt T z ν inlaid m r b j := by
    funext a; unfold parcelAt
    have k₁ (k sid i l) : rd T z ν inlaid m' (.kappa k sid i l) = rd T z ν inlaid m (.kappa k sid i l) := rd_other (by simp) _ _
    have k₂ (s K c sid i l κ) : rd T z ν inlaid m' (.mask s K c sid i l κ) = rd T z ν inlaid m (.mask s K c sid i l κ) := rd_other (by simp) _ _
    dsimp only
    rw [k₁]
    simp only [h₁, streamAt_congr e, linkOf_congr e', k₂]
  exact ⟨h₁, h₂, by unfold headAt; rw [h₁, h₂]⟩
theorem stored_grow {s s' : State p π} (h : s.disk <+: s'.disk) {i a k} (e : s.stored i a = some k) : s'.stored i a = some k := by
  obtain ⟨δ, hδ⟩ := h
  unfold State.stored at e ⊢
  rw [← hδ, List.find?_append, e]; rfl
/-- A process that keeps its fixed parts stays fine, if its new keys, statements and approval are. -/
theorem Fine.grow (G : Grow m m') (s : l ⊆ l') {n x y} (hx : x ∈ m.state.procs) (F : Fine T z ν inlaid m l n x)
    (e : y.party = x.party ∧ y.job = x.job ∧ y.task = x.task ∧ y.key = x.key ∧ y.s1 = x.s1 ∧ y.nonce = x.nonce ∧ y.spare = x.spare ∧
      y.batch = x.batch ∧ y.out = x.out ∧ y.coins = x.coins ∧ y.own = x.own ∧ y.mine = x.mine)
    (idle : x.batch = none → y.seen = none ∧ y.said = [] ∧ y.halted = false ∧ y.keys = (fun _ => none) ∧ y.objected = ∅)
    (obj : y.objected ⊆ p.C)
    (keys : ∀ b ∈ x.batch, ∀ i ∉ p.C, ∀ k ∈ y.keys i, ∃ w, Dealer m.state b.sid i w ∧ w.out x.party = k)
    (said : ∀ b ∈ x.batch, ∀ d ∈ y.said, ∃ u V a, (.statement u b.sid V a, d) ∈ l' ∧ (u = 7 → a = 0 → y.halted = true))
    (seen : ∀ V ∈ y.seen, ∀ i ∈ V.D, i = y.party ∨ (y.keys i).isSome)
    (app : ∀ d ∈ y.approved, ∃ a, (.message a, d) ∈ l' ∧ (x.party, (x.key.1, x.key.2.1), a) ∈ m'.state.approved) :
    Fine T z ν inlaid m' l' n y := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂⟩ := e
  have lk := G.links (List.ne_nil_of_mem hx)
  refine ⟨e₁ ▸ e₆ ▸ F.honest, ?_, fun h => ?_, fun b hb => ?_, fun b hb => ?_, obj, fun b hb i hi k hk => ?_, 
    fun b hb d hd => let ⟨u, V, a, h, _⟩ := said b (e₈ ▸ hb) d hd; ⟨u, V, a, h⟩, e₈ ▸ said, seen, e₁ ▸ e₄ ▸ app⟩
  · obtain ⟨c, hc, h⟩ := F.task
    refine ⟨c, G.record c hc, ?_⟩
    rw [e₁, e₂, e₃, e₄, e₅]
    split <;> rename_i hj <;> simp only [hj] at h
    · exact ⟨s h.1, h.2⟩
    · obtain ⟨h₁, h₂, k, hk, h₃⟩ := h
      exact ⟨s h₁, s h₂, k, stored_grow G.disk hk, h₃⟩
  · rw [e₈] at h; exact ⟨e₁₁.trans (F.idle h).1, idle h⟩
  · rw [e₈] at hb
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := F.listed b hb
    rw [e₁, e₃, e₆, e₇, linkOf_congr lk]
    refine ⟨s h₁, h₂, h₃, h₄, fun i hi a ha => ?_, h₆, h₇⟩
    obtain ⟨w, hw, a₁, a₂, a₃⟩ := h₅ i hi a ha
    obtain ⟨w', hw', k⟩ := G.procs w hw
    exact ⟨w', hw', k.1.trans a₁, k.2.1.trans a₂, by rw [k.2.2.1, k.2.2.2.1]; exact a₃⟩
  · rw [e₈] at hb
    obtain ⟨c₁, c₂, c₃⟩ := made_congr (T := T) (z := z) (ν := ν) (inlaid := inlaid)
      (G.streams b.sid x.party x ⟨hx, rfl, by rw [Option.mem_def.1 hb]; rfl⟩) lk (rows x.job b.M)
    obtain ⟨h₁, h₂, h₃, h₄⟩ := F.dealt b hb
    dsimp only
    rw [e₁, e₂, e₉, e₁₀, e₁₁, e₁₂, c₁, c₂, c₃]
    exact ⟨h₁, h₂, h₃, fun a ha => s (h₄ a ha)⟩
  · rw [e₈] at hb
    obtain ⟨w, hw, a⟩ := keys b hb i hi k hk
    obtain ⟨w', hw', a', -⟩ := G.dealer hw
    exact ⟨w', hw', by rw [a', e₁]; exact a⟩
theorem Fine.stay (G : Grow m m') (s : l ⊆ l') {n x} (hx : x ∈ m.state.procs) (F : Fine T z ν inlaid m l n x) : Fine T z ν inlaid m' l' n x :=
  F.grow G s hx ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun h => (F.idle h).2) F.objected F.keys
    (fun b hb d hd => let ⟨u, V, a, h, h'⟩ := F.halts b hb d hd; ⟨u, V, a, s h, h'⟩) F.seen fun d hd => let ⟨a, h, h'⟩ := F.approved d hd; ⟨a, s h, G.approved h'⟩
theorem Sound.grow (S : Sound T z ν inlaid enc m l) (G : Grow m m') {A} (af : After T l l' A)
    (procs : ∀ (n : ℕ) y, m'.state.procs[n]? = some y → m.state.procs[n]? = some y ∨ Fine T z ν inlaid m' l' n y)
    (signed : ∀ a ∈ m'.book.signed, a ∈ m.book.signed ∨ a.1 ∉ p.C ∧ ∃ u d, a.2 = enc (u, d) ∧ Signed z m'.state l' a.1 d u)
    (record : m.state.procs = [] → m'.state.procs ≠ [] → ∃ c ∈ m'.state.record, Function.Injective fun i => (c.keys i).1)
    (forged : m'.state.forged = false) (opened : ∀ a ∈ m'.opened, a ∈ m.opened ∨ ∃ x, Dealer m'.state a.1 a.2 x ∧ x.halted = true)
    (early : m'.state.record = none → m'.state.first = []) : Sound T z ν inlaid enc m' l' := by
  have cl (a) (ha : a ∈ m'.opened) : ∃ x, Dealer m'.state a.1 a.2 x ∧ x.halted = true := (opened a ha).elim (fun h =>
    let ⟨_, hx, hh⟩ := S.closed a h; let ⟨y, hy, k⟩ := G.dealer hx; ⟨y, hy, k.2 hh⟩) id
  refine ⟨fun a ha => (af.2.2 a ha).elim (S.log a) id, fun a ha => (signed a ha).elim (fun h => ?_) id,
    fun n y h => (procs n y h).elim (fun h => (S.procs n y h).stay G af.1.subset (List.mem_of_getElem? h)) id, fun h => ?_, forged,
    fun a ha => (cl a ha).imp fun _ => And.left, early, cl⟩
  · obtain ⟨h₁, u, d, e, h₂⟩ := S.signed a h
    exact ⟨h₁, u, d, e, h₂.grow G af.1.subset⟩
  · by_cases e : m.state.procs = []
    · exact record e h
    · obtain ⟨c, hc, i⟩ := S.record e; exact ⟨c, G.record c hc, i⟩
theorem mem_set_of {α : Type} {L : List α} {n : ℕ} {x y w : α} (hn : L[n]? = some x) (hw : w ∈ L) : w = x ∧ y ∈ L.set n y ∨ w ∈ L.set n y := by
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hw
  have ln := (List.getElem?_eq_some_iff.1 hn).1
  by_cases e : k = n
  · subst e; exact .inl ⟨Option.some.inj (hk.symm.trans hn), List.mem_of_getElem? (i := k) (by simp [ln])⟩
  · exact .inr (List.mem_of_getElem? (i := k) (by rw [List.getElem?_set_ne (Ne.symm e)]; exact hk))
theorem like_set {L : List (Proc p π)} {n : ℕ} {x y} (hn : L[n]? = some x) (k : Like x y) : ∀ w ∈ L, ∃ w' ∈ L.set n y, Like w w' := fun w hw =>
  (mem_set_of (y := y) hn hw).elim (fun h => ⟨y, h.2, h.1 ▸ k⟩) fun h => ⟨w, h, .refl _⟩
theorem get_set {α : Type} {L : List α} {n k : ℕ} {y w : α} (h : (L.set n y)[k]? = some w) : L[k]? = some w ∨ k = n ∧ w = y := by
  by_cases e : n = k
  · subst e; rw [List.getElem?_set_self'] at h
    cases hL : L[n]? <;> simp [hL] at h
    exact .inr ⟨rfl, h.symm⟩
  · rw [List.getElem?_set_ne e] at h; exact .inl h
/-- The memory after a move, and what must hold of it. -/
def Post (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) (inlaid : Prop) (enc : Use × Digest → Bytes) (m : Mem p π)
    (s : State p π) (b : Book p.N π) (l : Log p π) : Prop :=
  Clash l ∨ Grow m { m with state := s, book := b } ∧ Sound T z ν inlaid enc { m with state := s, book := b } l
theorem Grow.refl (m : Mem p π) : Grow m m :=
  ⟨fun _ h => h, fun _ => rfl, fun x h => ⟨x, h, .refl x⟩, List.prefix_refl _, fun _ => id, fun _ _ _ _ => rfl⟩
variable (S : Sound T z ν inlaid enc m l) {A} (af : After T l l' A)
include S af
theorem Post.same : Post T z ν inlaid enc m m.state m.book l' :=
  .inr ⟨.refl m, S.grow (.refl m) af (fun _ _ => .inl) (fun _ => .inl) (fun a b => (b a).elim) S.forged (fun _ => .inl) S.early⟩
/-- New signatures and approvals, with the processes as they are. -/
theorem Post.signs {s : State p π} {b : Book p.N π} (e : s.record = m.state.record ∧ s.procs = m.state.procs ∧ s.disk = m.state.disk ∧
      s.forged = false ∧ m.state.approved ⊆ s.approved ∧ b.links = m.book.links ∧ s.first = m.state.first)
    (signed : ∀ a ∈ b.signed, a ∈ m.book.signed ∨ a.1 ∉ p.C ∧ ∃ u d, a.2 = enc (u, d) ∧ Signed z s l' a.1 d u) : Post T z ν inlaid enc m s b l' := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := e
  have G : Grow m { m with state := s, book := b } :=
    ⟨fun _ h => e₁.trans h, fun _ => e₆, fun x h => ⟨x, e₂ ▸ h, .refl x⟩, e₃ ▸ List.prefix_refl _, e₅, fun _ _ _ _ => rfl⟩
  exact .inr ⟨G, S.grow G af (fun _ _ h => .inl (e₂ ▸ h)) signed (fun a b => (b (e₂.trans a)).elim) e₄ (fun _ => .inl)
    fun h => e₇.trans (S.early (e₁.symm.trans h))⟩
/-- One process changes in its moving parts. -/
theorem Post.touch {s : State p π} {b : Book p.N π} {n : ℕ} {x y} (hx : m.state.procs[n]? = some x)
    (e : s.record = m.state.record ∧ s.procs = m.state.procs.set n y ∧ m.state.disk <+: s.disk ∧
      s.forged = false ∧ m.state.approved ⊆ s.approved ∧ b.links = m.book.links)
    (signed : ∀ a ∈ b.signed, a ∈ m.book.signed ∨ a.1 ∉ p.C ∧ ∃ u d, a.2 = enc (u, d) ∧ Signed z s l' a.1 d u)
    (fix : y.party = x.party ∧ y.job = x.job ∧ y.task = x.task ∧ y.key = x.key ∧ y.s1 = x.s1 ∧ y.nonce = x.nonce ∧ y.spare = x.spare ∧
      y.batch = x.batch ∧ y.out = x.out ∧ y.coins = x.coins ∧ y.own = x.own ∧ y.mine = x.mine)
    (idle : x.batch = none → y.seen = none ∧ y.said = [] ∧ y.halted = false ∧ y.keys = (fun _ => none) ∧ y.objected = ∅)
    (obj : y.objected ⊆ p.C)
    (keys : ∀ b ∈ x.batch, ∀ i ∉ p.C, ∀ k ∈ y.keys i, ∃ w, Dealer m.state b.sid i w ∧ w.out x.party = k)
    (said : x.said ⊆ y.said ∧ ∀ b ∈ x.batch, ∀ d ∈ y.said, d ∈ x.said ∨ ∃ u V a, (.statement u b.sid V a, d) ∈ l' ∧ (u = 7 → a = 0 → y.halted = true))
    (mono : x.halted = true → y.halted = true) (seen : ∀ V ∈ y.seen, ∀ i ∈ V.D, i = y.party ∨ (y.keys i).isSome)
    (app : ∀ d ∈ y.approved, d ∈ x.approved ∨ ∃ a, (.message a, d) ∈ l' ∧ (x.party, (x.key.1, x.key.2.1), a) ∈ s.approved) :
    Post T z ν inlaid enc m s b l' := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := e
  have F := S.procs n x hx
  have G : Grow m { m with state := s, book := b } := ⟨fun _ h => e₁.trans h, fun _ => e₆, e₂ ▸ like_set hx
    ⟨fix.1, fix.2.2.1, fix.2.2.2.2.2.1, fix.2.2.2.2.2.2.1, said.1, fun c hc => ⟨fix.2.2.2.2.2.2.2.1.trans hc, fix.2.2.2.2.2.2.2.2.2.2.1,
      fix.2.2.2.2.2.2.2.2.1⟩, mono⟩, e₃, e₅, fun _ _ _ _ => rfl⟩
  refine .inr ⟨G, S.grow G af (fun k w h => ?_) signed (fun a _ => by simp [a] at hx) e₄ (fun _ => .inl) fun h => by
    obtain ⟨c, hc, -⟩ := F.task; rw [e₁.symm.trans h] at hc; cases hc⟩
  refine (get_set (e₂ ▸ h)).imp id ?_
  rintro ⟨rfl, rfl⟩
  refine F.grow G af.1.subset (List.mem_of_getElem? hx) fix idle obj keys (fun c hc d hd => (said.2 c hc d hd).elim (fun h => ?_) id)
    seen fun d hd => (app d hd).elim (fun h => ?_) id
  · obtain ⟨u, V, a, h, h'⟩ := F.halts c hc d h; exact ⟨u, V, a, af.1.subset h, fun a b => mono (h' a b)⟩
  · obtain ⟨a, h, h'⟩ := F.approved d h; exact ⟨a, af.1.subset h, e₅ h'⟩
end Gyre.Keyed.Typed.Lifted
