import Gyre.Records.Quantum.Proof.Facts
/-! # The invariant under changes of the memory -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid leaves_mono leaves_bind_all)
open scoped BigOperators
variable {p : Setup} {π : Primitives} {T : Table p π} {z : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {enc : Use × Digest → Bytes}
  {m m' : Mem p π} {l l' : Log p π}

/-- `y` is a later form of `x`. -/
structure Like (x y : Proc p π) : Prop where
  party : y.party = x.party
  duty : y.duty = x.duty
  slot : y.slot = x.slot
  nonce : y.nonce = x.nonce
  spare : y.spare = x.spare
  said : x.said ⊆ y.said
  batch : ∀ b ∈ x.batch, y.batch = some b ∧ y.own = x.own ∧ y.out = x.out
  halted : x.halted = true → y.halted = true
  told : Told x → Told y
theorem Like.refl (x : Proc p π) : Like x x := ⟨rfl, rfl, rfl, rfl, rfl, fun _ => id, fun _ h => ⟨h, rfl, rfl⟩, id, id⟩
theorem Like.num {x y : Proc p π} (k : Like x y) : y.num = x.num := by funext i; rw [Proc.num, Proc.num, k.duty]
/-- Each link that can be read from the first list and book is read from the second. -/
def Lasting (z : Seeds p.N π) (σ : Drawn p π) (b : Book p.N π) (σ' : Drawn p π) (b' : Book p.N π) : Prop :=
  ∀ a i u c ek e, linkOf z σ b a i u c ek = some e → linkOf z σ' b' a i u c ek = some e
theorem Lasting.of_eq {σ : Drawn p π} {b b' : Book p.N π} (e : b'.shown = b.shown ∧ b'.wraps = b.wraps) : Lasting z σ b σ b' :=
  fun a i u c ek v h => by simpa only [linkOf, wrapOf, e.1, e.2] using h
theorem Lasting.refl (σ : Drawn p π) (b : Book p.N π) : Lasting z σ b σ b := fun _ _ _ _ _ _ => id
theorem Lasting.trans {σ₁ σ₂ σ₃ : Drawn p π} {b₁ b₂ b₃ : Book p.N π} (h : Lasting z σ₁ b₁ σ₂ b₂) (h' : Lasting z σ₂ b₂ σ₃ b₃) : Lasting z σ₁ b₁ σ₃ b₃ :=
  fun a i u c ek e q => h' a i u c ek e (h a i u c ek e q)
theorem Wraps.stays {b b' : Book p.N π} (h : Wraps z b b') (σ : Drawn p π) : Lasting z σ b σ b' := fun _ _ _ _ _ _ => h.linkOf
structure Grow (z : Seeds p.N π) (m m' : Mem p π) : Prop where
  links : Lasting z m.state.seeds m.book m'.state.seeds m'.book
  seeds : m.state.seeds <+: m'.state.seeds
  procs : ∀ x ∈ m.state.procs, ∃ y ∈ m'.state.procs, Like x y
  disk : m.state.disk <+: m'.state.disk
  approved : m.state.approved ⊆ m'.state.approved
  dealt : m.dealt ⊆ m'.dealt
  streams : ∀ a x, DealerAt m.state a x → m'.streams a = m.streams a
  gifts : ∀ a x, DealerAt m.state a x → Told x → m'.gifts a = m.gifts a
theorem Grow.refl (m : Mem p π) : Grow z m m :=
  ⟨.refl _ _, List.prefix_refl _, fun x h => ⟨x, h, .refl x⟩, List.prefix_refl _, fun _ => id, fun _ => id, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem Grow.later (G : Grow z m m') {sid i x} (h : Dealer m.state sid i x) : ∃ y, Dealer m'.state sid i y ∧ Like x y ∧ y.out = x.out := by
  obtain ⟨y, hy, k⟩ := G.procs x h.1
  obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.1 h.2.2
  exact ⟨y, ⟨hy, k.party.trans h.2.1, by rw [(k.batch b hb).1]; exact congrArg some e⟩, k, (k.batch b hb).2.2⟩
theorem Grow.dealer (G : Grow z m m') {sid i x} (h : Dealer m.state sid i x) :
    ∃ y, Dealer m'.state sid i y ∧ y.out = x.out ∧ (x.halted = true → y.halted = true) :=
  let ⟨y, a, k, e⟩ := G.later h; ⟨y, a, e, k.halted⟩
theorem Grow.dealerAt (G : Grow z m m') {a x} (h : DealerAt m.state a x) : ∃ y, DealerAt m'.state a y ∧ Like x y :=
  let ⟨y, hy, k, _⟩ := G.later h.1; ⟨y, ⟨k.party ▸ hy, by rw [k.num, k.party]; exact h.2⟩, k⟩
theorem Grow.seed (G : Grow z m m') {n : ℕ} {a} (h : m.state.seeds[n]? = some a) : m'.state.seeds[n]? = some a := by
  obtain ⟨δ, e⟩ := G.seeds
  rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
theorem Grow.linkFor (G : Grow z m m') {x y : Proc p π} (k : y.party = x.party ∧ y.duty = x.duty ∧ y.slot = x.slot) {ek e}
    (h : linkFor z m x ek = some e) : linkFor z m' y ek = some e := by
  unfold Lifted.linkFor; rw [k.1, k.2.1, k.2.2]; exact G.links _ _ _ _ _ _ h
theorem Grow.isDealt (G : Grow z m m') {sid i} (h : m.Dealt sid i) : m'.Dealt sid i := let ⟨a, ha, e⟩ := h; ⟨a, G.dealt ha, e⟩
theorem dealerAt_self {s : State p π} {x b} (hx : x ∈ s.procs) (hb : x.batch = some b) : DealerAt s (b.sid, x.num x.party) x :=
  ⟨⟨hx, rfl, by rw [hb]; rfl⟩, rfl⟩
theorem Gave.grow (G : Grow z m m') (s : l ⊆ l') {x y b V ds} (hx : x ∈ m.state.procs) (hb : x.batch = some b) (k : Like x y)
    (h : Gave T z ν inlaid m l x b.sid V ds) : Gave T z ν inlaid m' l' y b.sid V ds := by
  obtain ⟨h₁, h₂, ⟨u, e, d, hd, h₃, h₄⟩, h₅⟩ := h
  refine ⟨k.duty ▸ h₁, k.told h₂, ⟨u, e, d, k.said hd, s h₃, s h₄⟩, fun j hj hc => ?_⟩
  rw [k.duty] at hj ⊢
  obtain ⟨w, hw, e, h₆, h₇⟩ := h₅ j hj hc
  refine ⟨w, ?_, e, s h₆, h₇⟩
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hw
  have g := G.gifts _ x (dealerAt_self hx hb) h₂
  unfold giftAt
  rw [k.duty, k.num, k.party, G.linkFor ⟨k.party, k.duty, k.slot⟩ hv, g, Option.map_some,
    rd_congr T z ν inlaid (m := m') (m' := m) (.give ..) (congrFun g _)]
  rfl
theorem Signed.grow (G : Grow z m m') (s : l ⊆ l') {i d u} (h : Signed T z ν inlaid m l i d u) : Signed T z ν inlaid m' l' i d u := by
  cases u with
  | link => obtain ⟨u, o, ek, a, b⟩ := h; exact ⟨u, o, ek, s a, G.seeds.subset b⟩
  | hello =>
    obtain ⟨x, hx, e, h⟩ := h
    obtain ⟨y, hy, k⟩ := G.procs x hx
    exact ⟨y, hy, k.party.trans e, by rw [k.num, k.duty, k.nonce, k.spare]; exact s h⟩
  | header =>
    obtain ⟨x, hx, e, b, hb, o, ho, h⟩ := h
    obtain ⟨y, hy, k⟩ := G.procs x hx
    exact ⟨y, hy, k.party.trans e, b, (k.batch b hb).1, o, (k.batch b hb).2.1.trans ho, by rw [k.num, k.duty]; exact s h⟩
  | objection => obtain ⟨ek, vk, h, h'⟩ := h; exact ⟨ek, vk, s h, h'⟩
  | statement =>
    obtain ⟨x, hx, e, h⟩ := h
    obtain ⟨y, hy, k⟩ := G.procs x hx
    exact ⟨y, hy, k.party.trans e, k.said h⟩
  | approval => obtain ⟨a, b, c, d, h₁, h₂, h₃⟩ := h; exact ⟨a, b, c, d, s h₁, s h₂, G.approved h₃⟩
  | given =>
    obtain ⟨x, hx, e, b, hb, V, ds, h, h'⟩ := h
    obtain ⟨y, hy, k⟩ := G.procs x hx
    exact ⟨y, hy, k.party.trans e, b, (k.batch b hb).1, V, ds, by rw [k.duty]; exact s h, h'.grow G s hx hb k⟩
  | certificate => trivial
  | stored => trivial
/-- What a dealer makes reads its address and its links alone. -/
theorem made_congr {x y : Proc p π} {b : Batch p π} (k : y.party = x.party ∧ y.duty = x.duty ∧ y.slot = x.slot ∧ y.out = x.out ∧ y.coins = x.coins)
    (d : m.Dealt b.sid (x.num x.party) ∧ m'.Dealt b.sid (x.num x.party))
    (e : m'.streams (b.sid, x.num x.party) = m.streams (b.sid, x.num x.party))
    (e' : ∀ a, (b.M a).isSome → (a, x.party) ∉ b.objections → linkFor z m' y (x.duty.who.keys a) = linkFor z m x (x.duty.who.keys a)) :
    polyAt T z ν inlaid m' y b = polyAt T z ν inlaid m x b ∧
    parcelAt T z ν inlaid m' y b = parcelAt T z ν inlaid m x b ∧ headAt T z ν inlaid m' y b = headAt T z ν inlaid m x b := by
  have n : y.num = x.num := by funext i; rw [Proc.num, Proc.num, k.2.1]
  have h₀ : streamAt T z ν inlaid m' y b = streamAt T z ν inlaid m x b := by
    funext a; unfold streamAt
    rw [n, k.1, k.2.1, k.2.2.2.1, rd_congr T z ν inlaid (m := m') (m' := m) (.stream ..) ⟨iff_of_true d.2 d.1, fun _ => e⟩]
  have h₁ : polyAt T z ν inlaid m' y b = polyAt T z ν inlaid m x b := by
    funext t; simp only [polyAt, h₀, k.1, k.2.1]
  have h₂ : parcelAt T z ν inlaid m' y b = parcelAt T z ν inlaid m x b := by
    funext a; unfold parcelAt
    have k₁ (v j) : rd T z ν inlaid m' (.kappa v b.sid (x.num x.party) j) = rd T z ν inlaid m (.kappa v b.sid (x.num x.party) j) :=
      rd_congr T z ν inlaid _ (iff_of_true d.2 d.1)
    have k₂ (s K c sid i l κ) : rd T z ν inlaid m' (.mask s K c sid i l κ) = rd T z ν inlaid m (.mask s K c sid i l κ) := rd_congr T z ν inlaid _ trivial
    rw [h₁, h₀, n, k.1, k.2.1, k.2.2.2.1, k.2.2.2.2]
    cases hM : b.M a with
    | none => rfl
    | some v =>
      dsimp only
      rw [k₁]
      by_cases o : (a, x.party) ∈ b.objections
      · simp only [if_pos o, k₂]
      · simp only [if_neg o, k₂, e' a (by rw [hM]; rfl) o]
  exact ⟨h₁, h₂, by unfold headAt; rw [h₁, h₂, n, k.1, k.2.1]⟩
theorem stored_grow {s s' : State p π} (h : s.disk <+: s'.disk) {i a k} (e : s.stored i a = some k) : s'.stored i a = some k := by
  obtain ⟨δ, hδ⟩ := h
  unfold State.stored at e ⊢
  rw [← hδ, List.find?_append, e]; rfl
theorem Covers.mono {σ σ' : Drawn p π} (h : σ <+: σ') {c u} (k : Covers σ c u) : Covers σ' c u :=
  fun i a b => (k i a b).imp fun _ e => h.subset e
theorem Slotted.mono (s : l ⊆ l') {n a} (h : Slotted z l n a) : Slotted z l' n a := by
  obtain ⟨h₁, h₂, label, origin, parent, f, T, ids, h₃, h₄, h₅⟩ := h
  refine ⟨h₁, h₂, label, origin, parent, f, T, ids, s h₃, h₄, ?_⟩
  cases e : a.2.2.1 <;> rw [e] at h₅
  exacts [h₅, h₅.imp fun _ h => s h]
theorem Came.grow (G : Grow z m m') (s : l ⊆ l') {k} (h : Came m.state l k) : Came m'.state l' k := by
  obtain ⟨x, hx, b, hb, V, d, h₁, h₂, h₃⟩ := h
  obtain ⟨y, hy, q⟩ := G.procs x hx
  refine ⟨y, hy, b, (q.batch b hb).1, V, d, s h₁, s h₂, ?_⟩
  rw [q.duty, q.party]
  exact h₃.imp id fun h => ⟨h.1, q.told h.2.1, h.2.2⟩
variable [Inhabited π.kem.EK]
theorem Stored.grow (G : Grow z m m') (s : l ⊆ l') {k} (h : Stored z m.state l k) : Stored z m'.state l' k :=
  ⟨h.honest, h.member, h.named.mono s, h.covers.mono G.seeds, h.came.grow G s⟩
/-- The parts of a process that no step after its dealing changes. -/
def Fixed (x y : Proc p π) : Prop := y.party = x.party ∧ y.duty = x.duty ∧ y.slot = x.slot ∧ y.s1 = x.s1 ∧ y.nonce = x.nonce ∧ y.spare = x.spare ∧
  y.batch = x.batch ∧ y.out = x.out ∧ y.coins = x.coins ∧ y.own = x.own ∧ y.mine = x.mine
/-- A process that keeps its fixed parts stays fine, if its new keys, statements and approval are. -/
theorem Fine.grow (G : Grow z m m') (s : l ⊆ l') {n x y} (hx : x ∈ m.state.procs) (F : Fine T z ν inlaid m l n x) (e : Fixed x y)
    (idle : x.batch = none → y.seen = none ∧ y.said = [] ∧ y.halted = false ∧ y.keys = (fun _ => none) ∧ y.objected = ∅)
    (obj : y.objected ⊆ p.C)
    (keys : ∀ b ∈ x.batch, ∀ i ∉ p.C, ∀ k ∈ y.keys i, ∃ w, Dealer m.state b.sid i w ∧ w.out x.party = k)
    (keyed : ∀ b ∈ x.batch, ∀ i, (y.keys i).isSome → (b.M i).isSome ∧ i ≠ x.party)
    (said : ∀ b ∈ x.batch, ∀ d ∈ y.said, ∃ u V a, (.statement u b.sid V a, d) ∈ l' ∧ (u = 7 → a = 0 → y.halted = true))
    (seen : ∀ V ∈ y.seen, (∀ i ∈ V.D, i = x.party ∨ (y.keys i).isSome) ∧ x.party ∈ V.D ∧ x.duty.who.com.T ≤ #V.D)
    (app : ∀ d ∈ y.approved, ∃ a, (.message a, d) ∈ l' ∧ (x.party, x.duty.committee, (x.duty.key.1, x.duty.key.2.1), a) ∈ m'.state.approved) :
    Fine T z ν inlaid m' l' n y := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁⟩ := e
  have nm : y.num = x.num := by funext i; rw [Proc.num, Proc.num, e₂]
  have lk {ek v} := G.linkFor (x := x) (y := y) ⟨e₁, e₂, e₃⟩ (ek := ek) (e := v)
  exact {
    honest := e₁ ▸ e₅ ▸ F.honest
    task := e₂ ▸ F.task.mono s
    member := e₁ ▸ e₂ ▸ F.member
    covers := e₂ ▸ F.covers.mono G.seeds
    slot := by rw [e₁, e₂, e₃]; exact F.slot.imp fun _ => G.seed
    share := by
      have := F.share
      rw [e₁, e₂, e₄]
      split <;> rename_i hj <;> simp only [hj] at this
      exacts [this, stored_grow G.disk this, stored_grow G.disk this]
    newcomers := by
      rw [e₂]; intro k a ha j hj hc
      obtain ⟨u, v, h₁, h₂⟩ := F.newcomers a ha j hj hc
      exact ⟨u, v, h₁.mono s, G.seeds.subset h₂⟩
    idle := fun h => by rw [e₇] at h; exact ⟨e₁₀.trans (F.idle h).1, idle h⟩
    listed := fun b hb => by
      rw [e₇] at hb
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := F.listed b hb
      rw [e₁, e₂, e₅, e₆]
      refine ⟨s h₁, h₂, h₃, h₄, fun i hi a ha => ?_, h₆, fun a ha => (h₇ a ha).imp id fun h => ?_⟩
      · obtain ⟨w, hw, a₁, a₂, a₃⟩ := h₅ i hi a ha
        obtain ⟨w', hw', k⟩ := G.procs w hw
        exact ⟨w', hw', k.party.trans a₁, k.duty ▸ a₂, by rw [k.nonce, k.spare]; exact a₃⟩
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
        rw [lk hv]; rfl
    within := e₇ ▸ e₂ ▸ F.within
    dealt := fun b hb => by
      rw [e₇] at hb
      have d : m.Dealt b.sid (x.num x.party) := ⟨_, F.address b hb, rfl⟩
      obtain ⟨c₁, c₂, c₃⟩ := made_congr (T := T) (ν := ν) (inlaid := inlaid) ⟨e₁, e₂, e₃, e₈, e₉⟩ ⟨d, G.isDealt d⟩
        (G.streams _ x (dealerAt_self hx hb)) fun a ha o => by
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (((F.listed b hb).2.2.2.2.2.2 a ha).resolve_left o)
          rw [lk hv, hv]
      obtain ⟨h₁, h₂, h₃, h₄⟩ := F.dealt b hb
      rw [c₁, c₂, c₃, nm, e₁, e₂, e₈, e₁₀, e₁₁]
      exact ⟨h₁, h₂, h₃, fun a ha => s (h₄ a ha)⟩
    address := fun b hb => by rw [nm, e₁, e₂]; exact G.dealt (F.address b (e₇ ▸ hb))
    objected := obj
    keys := fun b hb i hi k hk => by
      obtain ⟨w, hw, a⟩ := keys b (e₇ ▸ hb) i hi k hk
      obtain ⟨w', hw', a', -⟩ := G.dealer hw
      exact ⟨w', hw', by rw [a', e₁]; exact a⟩
    keyed := e₁ ▸ e₇ ▸ keyed
    said := fun b hb d hd => let ⟨u, V, a, h, _⟩ := said b (e₇ ▸ hb) d hd; ⟨u, V, a, h⟩
    halts := e₇ ▸ said
    seen := fun V hV => e₁ ▸ (seen V hV).1
    dealers := fun V hV => e₁ ▸ e₂ ▸ (seen V hV).2
    approved := e₁ ▸ e₂ ▸ app }
omit [Inhabited π.kem.EK] in
theorem Fixed.refl (x : Proc p π) : Fixed x x := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Fine.stay (G : Grow z m m') (s : l ⊆ l') {n x} (hx : x ∈ m.state.procs) (F : Fine T z ν inlaid m l n x) : Fine T z ν inlaid m' l' n x :=
  F.grow G s hx (.refl x) (fun h => (F.idle h).2) F.objected F.keys F.keyed
    (fun b hb d hd => let ⟨u, V, a, h, h'⟩ := F.halts b hb d hd; ⟨u, V, a, s h, h'⟩) (fun V h => ⟨F.seen V h, F.dealers V h⟩)
    fun d hd => let ⟨a, h, h'⟩ := F.approved d hd; ⟨a, s h, G.approved h'⟩
/-- The link keys of the memory, with the slots that are shown. -/
def Seeded (z : Seeds p.N π) (m : Mem p π) (l : Log p π) : Prop := (∀ (n : ℕ) a, m.state.seeds[n]? = some a → Slotted z l n a) ∧
  (m.state.seeds.Pairwise fun a b => ¬ (a.1 = b.1 ∧ a.2.1 = b.2.1)) ∧ ∀ c, c ∈ m.book.shown ↔ c.val < m.state.seeds.length
theorem Sound.seeded (S : Sound T z ν inlaid enc m l) (s : l ⊆ l') (e : m'.state.seeds = m.state.seeds) (e' : m'.book.shown = m.book.shown) :
    Seeded z m' l' := by
  unfold Seeded; rw [e, e']; exact ⟨fun n a h => (S.seeds n a h).mono s, S.once, S.shown⟩
/-- The stored shares of the memory. -/
def Shelved (z : Seeds p.N π) (s : State p π) (l : Log p π) : Prop := (∀ k ∈ s.disk, Stored z s l k.1) ∧
  ∀ k ∈ s.disk, ∀ k' ∈ s.disk, k.1.name = k'.1.name → k'.1 = { k.1 with party := k'.1.party }
theorem Sound.shelved (S : Sound T z ν inlaid enc m l) (G : Grow z m m') (s : l ⊆ l') (e : m'.state.disk = m.state.disk) : Shelved z m'.state l' := by
  unfold Shelved; rw [e]; exact ⟨fun k h => (S.disk k h).grow G s, S.alike⟩
/-- A new share on the disk. -/
theorem Sound.shelve (S : Sound T z ν inlaid enc m l) (G : Grow z m m') {A} (af : After T l l' A) (hc : ¬ Clash l') {k v}
    (e : m'.state.disk = m.state.disk ++ [(k, v)]) (h : Stored z m.state l' k) : Shelved z m'.state l' := by
  have all : ∀ a ∈ m'.state.disk, Stored z m.state l' a.1 := fun a ha => by
    rcases List.mem_append.1 (e ▸ ha) with q | q
    · exact (S.disk a q).grow (.refl m) af.1.subset
    · cases List.mem_singleton.1 q; exact h
  exact ⟨fun a ha => (all a ha).grow G fun _ => id, fun a ha a' ha' => S.alike_of af.1.subset (S.logged af) hc (all a ha).came (all a' ha').came
    (all a ha).named (all a' ha').named⟩
theorem Sound.grow (S : Sound T z ν inlaid enc m l) (G : Grow z m m') {A} (af : After T l l' A)
    (procs : ∀ (n : ℕ) y, m'.state.procs[n]? = some y → m.state.procs[n]? = some y ∨ Fine T z ν inlaid m' l' n y)
    (signed : ∀ a ∈ m'.book.signed, a ∈ m.book.signed ∨ a.1 ∉ p.C ∧ ∃ u d, a.2 = enc (u, d) ∧ Signed T z ν inlaid m' l' a.1 d u)
    (seeds : Seeded z m' l') (disk : Shelved z m'.state l')
    (dealt : ∀ a ∈ m'.dealt, a ∈ m.dealt ∨ ∃ x, DealerAt m'.state a.1 x ∧ a.2 = (p.C ∩ x.duty.who.com.members).image x.num)
    (opened : ∀ a ∈ m'.opened, a ∈ m.opened ∨ ∃ x, DealerAt m'.state a x ∧ x.halted = true)
    (noted : ∀ a, m'.gifts a = m.gifts a ∨ ∃ x, DealerAt m'.state a x ∧ ∃ name n, x.duty.job = .reshare name n) : Sound T z ν inlaid enc m' l' := by
  have cl (a) (ha : a ∈ m'.opened) : ∃ x, DealerAt m'.state a x ∧ x.halted = true := (opened a ha).elim (fun h =>
    let ⟨_, hx, hh⟩ := S.closed a h; let ⟨y, hy, k⟩ := G.dealerAt hx; ⟨y, hy, k.halted hh⟩) id
  exact {
    log := fun a ha => (af.2.2 a ha).elim (S.log a) id
    signed := fun a ha => (signed a ha).elim (fun h => let ⟨h₁, u, d, e, h₂⟩ := S.signed a h; ⟨h₁, u, d, e, h₂.grow G af.1.subset⟩) id
    procs := fun n y h => (procs n y h).elim (fun h => (S.procs n y h).stay G af.1.subset (List.mem_of_getElem? h)) id
    seeds := seeds.1, once := seeds.2.1, shown := seeds.2.2, disk := disk.1, alike := disk.2
    dealt := fun a ha => (dealt a ha).elim (fun h => let ⟨_, hx, e⟩ := S.dealt a h; let ⟨y, hy, k⟩ := G.dealerAt hx
      ⟨y, hy, by rw [k.num, k.duty]; exact e⟩) id
    opened := fun a ha => (cl a ha).imp fun _ => And.left
    closed := cl
    noted := fun a ha => (noted a).elim (fun e => let ⟨_, hx, h⟩ := S.noted a (e ▸ ha); let ⟨y, hy, k⟩ := G.dealerAt hx
      ⟨y, hy, k.duty ▸ h⟩) id }
omit [Inhabited π.kem.EK] in
theorem mem_set_of {α : Type} {L : List α} {n : ℕ} {x y w : α} (hn : L[n]? = some x) (hw : w ∈ L) : w = x ∧ y ∈ L.set n y ∨ w ∈ L.set n y := by
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hw
  have ln := (List.getElem?_eq_some_iff.1 hn).1
  by_cases e : k = n
  · subst e; exact .inl ⟨Option.some.inj (hk.symm.trans hn), List.mem_of_getElem? (i := k) (by simp [ln])⟩
  · exact .inr (List.mem_of_getElem? (i := k) (by rw [List.getElem?_set_ne (Ne.symm e)]; exact hk))
omit [Inhabited π.kem.EK] in
theorem like_set {L : List (Proc p π)} {n : ℕ} {x y} (hn : L[n]? = some x) (k : Like x y) : ∀ w ∈ L, ∃ w' ∈ L.set n y, Like w w' := fun w hw =>
  (mem_set_of (y := y) hn hw).elim (fun h => ⟨y, h.2, h.1 ▸ k⟩) fun h => ⟨w, h, .refl _⟩
omit [Inhabited π.kem.EK] in
theorem get_set {α : Type} {L : List α} {n k : ℕ} {y w : α} (h : (L.set n y)[k]? = some w) : L[k]? = some w ∨ k = n ∧ w = y := by
  by_cases e : n = k
  · subst e; rw [List.getElem?_set_self'] at h
    cases hL : L[n]? <;> simp [hL] at h
    exact .inr ⟨rfl, h.symm⟩
  · rw [List.getElem?_set_ne e] at h; exact .inl h
/-- The memory after a move, and what must hold of it. -/
def Post (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) (inlaid : Prop) (enc : Use × Digest → Bytes) (m : Mem p π)
    (s : State p π) (b : Book p.N π) (l : Log p π) : Prop :=
  Clash l ∨ Grow z m { m with state := s, book := b } ∧ Sound T z ν inlaid enc { m with state := s, book := b } l
/-- The book shows the same slots and keeps its links. -/
def Holding (z : Seeds p.N π) (σ : Drawn p π) (b b' : Book p.N π) : Prop := b'.shown = b.shown ∧ Lasting z σ b σ b'
omit [Inhabited π.kem.EK] in
theorem Holding.refl (σ : Drawn p π) (b : Book p.N π) : Holding z σ b b := ⟨rfl, .refl _ _⟩
omit [Inhabited π.kem.EK] in
theorem Holding.of_eq {σ : Drawn p π} {b b' : Book p.N π} (e : b'.shown = b.shown ∧ b'.wraps = b.wraps) : Holding z σ b b' := ⟨e.1, .of_eq e⟩
omit [Inhabited π.kem.EK] in
theorem Holding.trans {σ : Drawn p π} {b₁ b₂ b₃ : Book p.N π} (h : Holding z σ b₁ b₂) (h' : Holding z σ b₂ b₃) : Holding z σ b₁ b₃ :=
  ⟨h'.1.trans h.1, h.2.trans h'.2⟩
omit [Inhabited π.kem.EK] in
theorem Wraps.holding {b b' : Book p.N π} (h : Wraps z b b') (σ : Drawn p π) : Holding z σ b b' := ⟨h.shown, h.stays σ⟩
variable (S : Sound T z ν inlaid enc m l) {A} (af : After T l l' A)
include S af
theorem Post.sound : Sound T z ν inlaid enc m l' :=
  S.grow (.refl m) af (fun _ _ => .inl) (fun _ => .inl) (S.seeded af.1.subset rfl rfl) (S.shelved (.refl m) af.1.subset rfl)
    (fun _ => .inl) (fun _ => .inl) fun _ => .inl rfl
theorem Post.same : Post T z ν inlaid enc m m.state m.book l' := .inr ⟨.refl m, Post.sound S af⟩
/-- New signatures, approvals and stored shares, with the processes as they are. -/
theorem Post.stores {s : State p π} {b : Book p.N π} (e : s.seeds = m.state.seeds ∧ s.procs = m.state.procs ∧ m.state.disk <+: s.disk ∧
      m.state.approved ⊆ s.approved ∧ Holding z m.state.seeds m.book b)
    (signed : ∀ a ∈ b.signed, a ∈ m.book.signed ∨ a.1 ∉ p.C ∧ ∃ u d, a.2 = enc (u, d) ∧
      Signed T z ν inlaid { m with state := s, book := b } l' a.1 d u)
    (disk : Grow z m { m with state := s, book := b } → Shelved z s l') : Post T z ν inlaid enc m s b l' := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := e
  have G : Grow z m { m with state := s, book := b } :=
    ⟨e₁ ▸ e₅.2, e₁ ▸ List.prefix_refl _, fun x h => ⟨x, e₂ ▸ h, .refl x⟩, e₃, e₄, fun _ => id, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  exact .inr ⟨G, S.grow G af (fun _ _ h => .inl (e₂ ▸ h)) signed (S.seeded af.1.subset e₁ e₅.1) (disk G) (fun _ => .inl) (fun _ => .inl)
    fun _ => .inl rfl⟩
/-- New signatures and approvals, with the processes as they are. -/
theorem Post.signs {s : State p π} {b : Book p.N π} (e : s.seeds = m.state.seeds ∧ s.procs = m.state.procs ∧ s.disk = m.state.disk ∧
      m.state.approved ⊆ s.approved ∧ Holding z m.state.seeds m.book b)
    (signed : ∀ a ∈ b.signed, a ∈ m.book.signed ∨ a.1 ∉ p.C ∧ ∃ u d, a.2 = enc (u, d) ∧
      Signed T z ν inlaid { m with state := s, book := b } l' a.1 d u) : Post T z ν inlaid enc m s b l' :=
  Post.stores S af ⟨e.1, e.2.1, e.2.2.1 ▸ List.prefix_refl _, e.2.2.2⟩ signed fun G => S.shelved G af.1.subset e.2.2.1
/-- One process changes in its moving parts. -/
theorem Post.touch {s : State p π} {b : Book p.N π} {n : ℕ} {x y} (hx : m.state.procs[n]? = some x)
    (e : s.seeds = m.state.seeds ∧ s.procs = m.state.procs.set n y ∧ m.state.disk <+: s.disk ∧
      m.state.approved ⊆ s.approved ∧ Holding z m.state.seeds m.book b)
    (signed : ∀ a ∈ b.signed, a ∈ m.book.signed ∨ a.1 ∉ p.C ∧ ∃ u d, a.2 = enc (u, d) ∧
      Signed T z ν inlaid { m with state := s, book := b } l' a.1 d u)
    (disk : Grow z m { m with state := s, book := b } → Shelved z s l') (fix : Fixed x y)
    (idle : x.batch = none → y.seen = none ∧ y.said = [] ∧ y.halted = false ∧ y.keys = (fun _ => none) ∧ y.objected = ∅)
    (obj : y.objected ⊆ p.C)
    (keys : ∀ b ∈ x.batch, ∀ i ∉ p.C, ∀ k ∈ y.keys i, ∃ w, Dealer m.state b.sid i w ∧ w.out x.party = k)
    (keyed : ∀ b ∈ x.batch, ∀ i, (y.keys i).isSome → (b.M i).isSome ∧ i ≠ x.party)
    (said : x.said ⊆ y.said ∧ ∀ b ∈ x.batch, ∀ d ∈ y.said, d ∈ x.said ∨ ∃ u V a, (.statement u b.sid V a, d) ∈ l' ∧ (u = 7 → a = 0 → y.halted = true))
    (mono : x.halted = true → y.halted = true) (told : Told x → Told y)
    (seen : ∀ V ∈ y.seen, (∀ i ∈ V.D, i = x.party ∨ (y.keys i).isSome) ∧ x.party ∈ V.D ∧ x.duty.who.com.T ≤ #V.D)
    (app : ∀ d ∈ y.approved, d ∈ x.approved ∨
      ∃ a, (.message a, d) ∈ l' ∧ (x.party, x.duty.committee, (x.duty.key.1, x.duty.key.2.1), a) ∈ s.approved) :
    Post T z ν inlaid enc m s b l' := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := e
  have F := S.procs n x hx
  have G : Grow z m { m with state := s, book := b } := ⟨e₁ ▸ e₅.2, e₁ ▸ List.prefix_refl _, e₂ ▸ like_set hx
    ⟨fix.1, fix.2.1, fix.2.2.1, fix.2.2.2.2.1, fix.2.2.2.2.2.1, said.1, fun c hc => ⟨fix.2.2.2.2.2.2.1.trans hc, fix.2.2.2.2.2.2.2.2.2.1,
      fix.2.2.2.2.2.2.2.1⟩, mono, told⟩, e₃, e₄, fun _ => id, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  refine .inr ⟨G, S.grow G af (fun k w h => ?_) signed (S.seeded af.1.subset e₁ e₅.1) (disk G) (fun _ => .inl) (fun _ => .inl) fun _ => .inl rfl⟩
  refine (get_set (e₂ ▸ h)).imp id ?_
  rintro ⟨rfl, rfl⟩
  refine F.grow G af.1.subset (List.mem_of_getElem? hx) fix idle obj keys keyed (fun c hc d hd => (said.2 c hc d hd).elim (fun h => ?_) id)
    seen fun d hd => (app d hd).elim (fun h => ?_) id
  · obtain ⟨u, V, a, h, h'⟩ := F.halts c hc d h; exact ⟨u, V, a, af.1.subset h, fun a b => mono (h' a b)⟩
  · obtain ⟨a, h, h'⟩ := F.approved d h; exact ⟨a, af.1.subset h, e₄ h'⟩
end Gyre.Records.Typed.Lifted
