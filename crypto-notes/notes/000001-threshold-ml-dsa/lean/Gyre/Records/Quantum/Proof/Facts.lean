import Gyre.Records.Quantum.Proof.Seats
/-! # What the invariant gives at each check of honest code -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Reading
open scoped BigOperators
variable {p : Setup} {π : Primitives} [Inhabited π.kem.EK] {T : Table p π} {z : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop}
  {enc : Use × Digest → Bytes} {m : Mem p π} {l l' : Log p π}

/-- Nonces of processes differ. -/
def Nonces (p : Setup) (ν : ℕ → Digest) : Prop := ∀ n n', n < p.procs → n' < p.procs → ν n = ν n' → n = n'
theorem apart_of {v : Fin p.procs → Digest} (h : Function.Injective v) : Nonces p (nth v) := fun n n' a b e => by
  simp only [nth, a, b, dif_pos] at e; simpa using h e
omit [Inhabited π.kem.EK] in
theorem Dealer.batch {s : State p π} {sid i x} (h : Dealer s sid i x) : ∃ b, x.batch = some b ∧ b.sid = sid := Option.map_eq_some_iff.1 h.2.2
omit [Inhabited π.kem.EK] in
theorem Dealer.own {s : State p π} {x b} (hx : x ∈ s.procs) (hb : x.batch = some b) : Dealer s b.sid x.party x := ⟨hx, rfl, by rw [hb]; rfl⟩
theorem Fine.ok {n x} (F : Fine T z ν inlaid m l n x) : x.duty.who.com.Ok := F.task.who.ok
theorem Fine.num_le {n x i} (F : Fine T z ν inlaid m l n x) (hi : i ∈ x.duty.who.com.members) : x.num i ≤ p.T := F.task.who.num_le hi
theorem Fine.num_inj {n x i j} (F : Fine T z ν inlaid m l n x) (hi : i ∈ x.duty.who.com.members) (hj : j ∈ x.duty.who.com.members)
    (e : x.num i = x.num j) : i = j := F.task.who.num_inj hi hj e
theorem Fine.holds {n x a} (F : Fine T z ν inlaid m l n x) (h : (∃ w B, x.duty.job = .sign a w B) ∨ ∃ k, x.duty.job = .reshare a k) :
    Holds m.state x.party a x.duty x.s1 := by
  have := F.share
  rcases h with ⟨w, B, h⟩ | ⟨k, h⟩ <;> simpa only [h] using this
/-- The dealers in a view are listed. -/
theorem Fine.dealers_listed {n x b V} (F : Fine T z ν inlaid m l n x) (hb : x.batch = some b) (hV : x.seen = some V) {i} (hi : i ∈ V.D) :
    (b.M i).isSome := (F.seen V hV i hi).elim (fun e => by rw [e, (F.listed b hb).2.1]; rfl) fun h => (F.keyed b hb i h).1
variable (S : Sound T z ν inlaid enc m l)
include S
theorem Sound.fine {x} (hx : x ∈ m.state.procs) : ∃ n, m.state.procs[n]? = some x ∧ Fine T z ν inlaid m l n x :=
  let ⟨n, h⟩ := List.getElem?_of_mem hx; ⟨n, h, S.procs n x h⟩
theorem Sound.logged {A} (af : After T l l' A) : ∀ a ∈ l', a.2 = T.hash a.1 := fun a ha => (af.2.2 a ha).elim (S.log a) id
theorem Sound.passes (he : Function.Injective enc) {c i u d s} (hi : i ∉ p.C) (h : checkedV z enc m.book c i u d s) :
    Signed T z ν inlaid m l i d u := by
  cases s with
  | none => exact h.elim
  | some s =>
    simp only [checkedV, Option.elim_some, verdict, if_neg hi] at h
    obtain ⟨-, u', d', e, hs⟩ := S.signed _ (h.2 trivial)
    cases he e; exact hs

/-! ## Tasks, batches and addresses -/
theorem Sound.job_eq (hc : ¬ Clash l) {x y} (hx : x ∈ m.state.procs) (hy : y ∈ m.state.procs) (e : x.duty.task = y.duty.task) :
    SameTask x.duty y.duty :=
  let ⟨_, _, F⟩ := S.fine hx; let ⟨_, _, F'⟩ := S.fine hy; F.task.eq hc F'.task e
theorem Sound.root_eq (hc : ¬ Clash l) {x y} (hx : x ∈ m.state.procs) (hy : y ∈ m.state.procs) (e : x.duty.task = y.duty.task) :
    x.duty.root = y.duty.root ∧ x.duty.fit = y.duty.fit := by
  obtain ⟨n, -, F⟩ := S.fine hx; obtain ⟨n', -, F'⟩ := S.fine hy
  have k := S.job_eq hc hx hy e
  have held {a} (h : Holds m.state x.party a x.duty x.s1) (h' : Holds m.state y.party a y.duty y.s1) :
      x.duty.root = y.duty.root ∧ x.duty.fit = y.duty.fit :=
    have := S.alike _ (stored_some h).1 _ (stored_some h').1 rfl
    ⟨(congrArg (·.root) this).symm, (congrArg (·.fit) this).symm⟩
  cases hj : x.duty.job with
  | keygen _ =>
    have a := F.task.keygen hj; have b := F'.task.keygen (k.job ▸ hj)
    exact ⟨a.2.2.2.2.2.1.trans b.2.2.2.2.2.1.symm, by rw [a.2.2.2.2.2.2, b.2.2.2.2.2.2, k.who]⟩
  | sign a w B => exact held (F.holds (.inl ⟨w, B, hj⟩)) (F'.holds (.inl ⟨w, B, k.job ▸ hj⟩))
  | reshare a _ => exact held (F.holds (.inr ⟨_, hj⟩)) (F'.holds (.inr ⟨_, k.job ▸ hj⟩))
theorem Sound.batch_eq (hc : ¬ Clash l) {x y a b} (hx : x ∈ m.state.procs) (hy : y ∈ m.state.procs) (ha : x.batch = some a) (hb : y.batch = some b)
    (e : a.sid = b.sid) : a = b ∧ x.duty.task = y.duty.task := by
  obtain ⟨n, -, F⟩ := S.fine hx; obtain ⟨n', -, F'⟩ := S.fine hy
  obtain ⟨e₁, e₂, e₃⟩ := Node.list.inj (same hc (F.listed a ha).1 (e ▸ (F'.listed b hb).1))
  have w := (S.job_eq hc hx hy e₁).who
  have o {x : Proc p π} {n a} (F : Fine T z ν inlaid m l n x) (ha : x.batch = some a) : ∀ y ∈ a.objections,
      y.1 ∈ x.duty.who.com.members ∧ y.2 ∈ x.duty.who.com.members := fun y hy =>
    let k := (F.listed a ha).2.2.2.2.2.1 y hy; ⟨F.within a ha _ k.2.1, F.within a ha _ k.2.2.1⟩
  rw [← w] at e₂ e₃
  have e₂ := hellos_inj F.ok (F.within a ha) (w ▸ F'.within b hb) e₂
  have e₃ := pairs_inj F.ok (o F ha) (w ▸ o F' hb) e₃
  exact ⟨by cases a; cases b; simp_all, e₁⟩
/-- A dealer in the batch of a process has its batch and its task. -/
theorem Sound.peer (hc : ¬ Clash l) {x y b i} (hx : x ∈ m.state.procs) (hb : x.batch = some b) (hy : Dealer m.state b.sid i y) :
    y.batch = some b ∧ SameTask y.duty x.duty ∧ y.duty.task = x.duty.task ∧ (b.M i).isSome := by
  obtain ⟨b', hb', e⟩ := hy.batch
  obtain ⟨rfl, et⟩ := S.batch_eq hc hy.1 hx hb' hb e
  obtain ⟨n, -, F⟩ := S.fine hy.1
  exact ⟨hb', S.job_eq hc hy.1 hx et, et, by rw [← hy.2.1, (F.listed _ hb').2.1]; rfl⟩
/-- One process for each party in a batch. -/
theorem Sound.one (hν : Nonces p ν) (hc : ¬ Clash l) {n n' : ℕ} {x y a b} (hx : m.state.procs[n]? = some x) (hy : m.state.procs[n']? = some y)
    (ha : x.batch = some a) (hb : y.batch = some b) (e : a.sid = b.sid) (e' : x.party = y.party) : n = n' := by
  obtain ⟨rfl, -⟩ := S.batch_eq hc (List.mem_of_getElem? hx) (List.mem_of_getElem? hy) ha hb e
  have F := S.procs n x hx; have F' := S.procs n' y hy
  have := (F.listed a ha).2.1.symm.trans (e' ▸ (F'.listed a hb).2.1)
  exact hν n n' F.honest.2.1 F'.honest.2.1 (by rw [← F.honest.2.2, ← F'.honest.2.2]; exact (Prod.mk.inj (Option.some.inj this)).1)
/-- In one batch, equal numbers belong to one party. -/
theorem Sound.party_eq (hc : ¬ Clash l) {x y a b} (hx : x ∈ m.state.procs) (hy : y ∈ m.state.procs) (ha : x.batch = some a) (hb : y.batch = some b)
    (e : a.sid = b.sid) (e' : x.num x.party = y.num y.party) : x.party = y.party := by
  have k := S.job_eq hc hx hy (S.batch_eq hc hx hy ha hb e).2
  obtain ⟨n, -, F⟩ := S.fine hx; obtain ⟨n', -, F'⟩ := S.fine hy
  exact F.num_inj F.member (k.who ▸ F'.member) (e'.trans (congrFun k.num _).symm)
/-- One process for each address. -/
theorem Sound.one_at (hν : Nonces p ν) (hc : ¬ Clash l) {n n' : ℕ} {x y a b} (hx : m.state.procs[n]? = some x) (hy : m.state.procs[n']? = some y)
    (ha : x.batch = some a) (hb : y.batch = some b) (e : a.sid = b.sid) (e' : x.num x.party = y.num y.party) : n = n' :=
  S.one hν hc hx hy ha hb e (S.party_eq hc (List.mem_of_getElem? hx) (List.mem_of_getElem? hy) ha hb e e')
theorem Sound.dealer_eq (hν : Nonces p ν) (hc : ¬ Clash l) {sid i x y} (hx : Dealer m.state sid i x) (hy : Dealer m.state sid i y) : x = y := by
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hx.1; obtain ⟨n', hn'⟩ := List.getElem?_of_mem hy.1
  obtain ⟨a, ha, e₁⟩ := hx.batch; obtain ⟨b, hb, e₂⟩ := hy.batch
  cases S.one hν hc hn hn' ha hb (e₁.trans e₂.symm) (hx.2.1.trans hy.2.1.symm)
  exact Option.some.inj (hn.symm.trans hn')
theorem Sound.dealerAt_eq (hν : Nonces p ν) (hc : ¬ Clash l) {a x y} (hx : DealerAt m.state a x) (hy : DealerAt m.state a y) : x = y := by
  obtain ⟨b, hb, e₁⟩ := hx.1.batch; obtain ⟨b', hb', e₂⟩ := hy.1.batch
  exact S.dealer_eq hν hc hx.1 (S.party_eq hc hx.1.1 hy.1.1 hb hb' (e₁.trans e₂.symm) (hx.2.trans hy.2.symm) ▸ hy.1)
theorem Sound.dealt_own {x b} (hx : x ∈ m.state.procs) (hb : x.batch = some b) : m.Dealt b.sid (x.num x.party) :=
  let ⟨_, _, F⟩ := S.fine hx; ⟨_, F.address b hb, rfl⟩
theorem Sound.dealt_at {sid k} : m.Dealt sid k ↔ ∃ x, DealerAt m.state (sid, k) x := by
  refine ⟨fun ⟨a, ha, e⟩ => (S.dealt a ha).imp fun _ h => e ▸ h.1, fun ⟨x, h, e⟩ => ?_⟩
  obtain ⟨b, hb, rfl⟩ := h.batch
  exact (show _ = k from e) ▸ S.dealt_own h.1 hb
/-- A dealer at the number of a member, in the batch of a process, is a process of that member. -/
theorem Sound.at_member (hc : ¬ Clash l) {x y b i} (hx : x ∈ m.state.procs) (hb : x.batch = some b) (hi : i ∈ x.duty.who.com.members)
    (hy : DealerAt m.state (b.sid, x.num i) y) : Dealer m.state b.sid i y := by
  have k := (S.peer hc hx hb hy.1).2.1
  obtain ⟨n, -, F⟩ := S.fine hx; obtain ⟨n', -, F'⟩ := S.fine hy.1.1
  exact F.num_inj (k.who ▸ F'.member) hi ((congrFun k.num _).symm.trans hy.2) ▸ hy.1
theorem Sound.dealt_iff (hc : ¬ Clash l) {x b i} (hx : x ∈ m.state.procs) (hb : x.batch = some b) (hi : i ∈ x.duty.who.com.members) :
    m.Dealt b.sid (x.num i) ↔ ∃ y, Dealer m.state b.sid i y := by
  rw [S.dealt_at]
  refine exists_congr fun y => ⟨S.at_member hc hx hb hi, fun h => ⟨h.2.1 ▸ h, ?_⟩⟩
  rw [h.2.1, (S.peer hc hx hb h).2.1.num]
/-- No honest party deals at the number of a corrupt member. -/
theorem Sound.not_dealt (hc : ¬ Clash l) {x b i} (hx : x ∈ m.state.procs) (hb : x.batch = some b) (hi : i ∈ x.duty.who.com.members)
    (hC : i ∈ p.C) : ¬ m.Dealt b.sid (x.num i) := fun h => by
  obtain ⟨y, hy⟩ := (S.dealt_iff hc hx hb hi).1 h
  obtain ⟨n, -, F⟩ := S.fine hy.1
  exact F.honest.1 (hy.2.1 ▸ hC)
/-- The keys of a dealer that are shown are those for corrupt members, or all of them after its disclosure. -/
theorem Sound.shown_iff (hc : ¬ Clash l) {x b i} (hx : x ∈ m.state.procs) (hb : x.batch = some b) (hi : i ∈ x.duty.who.com.members) :
    m.Shown b.sid (x.num x.party) (x.num i) ↔ i ∈ p.C ∨ (b.sid, x.num x.party) ∈ m.opened := by
  obtain ⟨n, -, F⟩ := S.fine hx
  refine ⟨fun ⟨a, ha, e, h⟩ => h.imp (fun h => ?_) id, fun h => ⟨_, F.address b hb, rfl, h.imp (fun h => ?_) id⟩⟩
  · obtain ⟨y, hy, e'⟩ := S.dealt a ha
    rw [e] at hy
    have k := (S.peer hc hx hb hy.1).2.1
    rw [e', k.who, k.num] at h
    obtain ⟨j, hj, e''⟩ := mem_image.1 h
    exact F.num_inj (mem_inter.1 hj).2 hi e'' ▸ (mem_inter.1 hj).1
  · exact mem_image_of_mem _ (mem_inter.2 ⟨h, hi⟩)
theorem Sound.gifts_zero {a : Address} (h : ¬ m.Dealt a.1 a.2) : m.gifts a = 0 :=
  by_contra fun n => let ⟨x, hx, _⟩ := S.noted a n; h (S.dealt_at.2 ⟨x, hx⟩)
/-- The key that a process holds from an honest dealer lies at the dealer's address. -/
theorem Sound.key_at (hc : ¬ Clash l) {x y b i} (hx : x ∈ m.state.procs) (hb : x.batch = some b) (hy : Dealer m.state b.sid i y) {j}
    (hj : (b.M j).isSome) : y.out j = T.keys (b.sid, x.num i) (x.num j) := by
  obtain ⟨yb, k, -⟩ := S.peer hc hx hb hy
  obtain ⟨n, -, F⟩ := S.fine hy.1
  rw [(F.dealt b yb).1 j hj, hy.2.1, k.num]

/-! ## Slots and links -/
theorem Sound.entry {a} (h : a ∈ m.state.seeds) : ∃ s : Slot π, m.state.seeds[s.val]? = some a ∧ (z.kem s).1 = a.2.2.2 :=
  let ⟨n, hn⟩ := List.getElem?_of_mem h; let ⟨lt, e⟩ := (S.seeds n a hn).key; ⟨⟨n, lt⟩, hn, e⟩
theorem Sound.kem {s : Slot π} {a} (h : m.state.seeds[s.val]? = some a) : (z.kem s).1 = a.2.2.2 := (S.seeds _ a h).key.2
/-- A party has one slot for each purpose. -/
theorem Sound.slot_once {n n' : ℕ} {a a'} (h : m.state.seeds[n]? = some a) (h' : m.state.seeds[n']? = some a') (e : a.1 = a'.1)
    (e' : a.2.1 = a'.2.1) : n = n' := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h; obtain ⟨lt', rfl⟩ := List.getElem?_eq_some_iff.1 h'
  have := List.pairwise_iff_getElem.1 S.once
  rcases lt_trichotomy n n' with k | k | k
  exacts [(this n n' lt lt' k ⟨e, e'⟩).elim, k, (this n' n lt' lt k ⟨e.symm, e'.symm⟩).elim]
/-- A key lies in one slot. -/
theorem Sound.slot_key (hz : Apart z) {s s' : Slot π} {a a'} (h : m.state.seeds[s.val]? = some a) (h' : m.state.seeds[s'.val]? = some a')
    (e : a.2.2.2 = a'.2.2.2) : s = s' := hz.1 ((S.kem h).trans (e.trans (S.kem h').symm))
theorem Sound.slot_of (hz : Apart z) {s : Slot π} {a} (h : m.state.seeds[s.val]? = some a) {P} (hP : P a) (k : ∀ x, P x → x.2.2.2 = a.2.2.2) :
    m.state.seeds.slot P = some s := by
  rcases e : m.state.seeds.slot P with _ | s'
  · exact (slot_none e s h hP).elim
  · obtain ⟨x, hx, q⟩ := slot_some e
    rw [S.slot_key hz hx h (k x q)]
/-- The encapsulation to the key of a slot, for its purpose or for the purpose of its old record, is a link to that slot. -/
theorem Sound.link_slot (hz : Apart z) {s : Slot π} {j v o ek u} (h : m.state.seeds[s.val]? = some (j, v, o, ek)) (hu : v = u ∨ o = some u)
    (b a i c) : linkOf z m.state.seeds b a i u c ek = (seatOf π c i).map fun k => linkV z (tag k (decide (v ≠ u))) s := by
  unfold linkOf
  by_cases e : v = u
  · rw [S.slot_of hz h (P := fun x => x.2.2.2 = ek ∧ x.2.1 = u) ⟨rfl, e⟩ fun _ q => q.1]; simp [e]
  · rw [S.slot_of hz h (P := fun x => x.2.2.2 = ek ∧ x.2.2.1 = some u) ⟨rfl, hu.resolve_left e⟩ fun _ q => q.1]
    rcases k : m.state.seeds.slot fun x => x.2.2.2 = ek ∧ x.2.1 = u with _ | s'
    · simp [e]
    · obtain ⟨x, hx, q⟩ := slot_some k
      cases S.slot_key hz hx h q.1
      cases hx.symm.trans h
      exact (e q.2).elim
/-- A dealer reaches an honest member by a link to the member's slot. -/
theorem Sound.link_member (hz : Apart z) {x j} (hx : x ∈ m.state.procs) (hj : j ∈ x.duty.who.com.members) (hC : j ∉ p.C) :
    ∃ (s : Slot π) (o : _), m.state.seeds[s.val]? = some (j, x.duty.purpose, o, x.duty.who.keys j) ∧
      linkFor z m x (x.duty.who.keys j) = (seatOf π x.duty.who.com x.party).map fun k => linkV z (tag k false) s := by
  obtain ⟨n, -, F⟩ := S.fine hx
  obtain ⟨o, ho⟩ := F.covers j hj hC
  obtain ⟨s, hs, -⟩ := S.entry ho
  exact ⟨s, o, hs, (S.link_slot hz hs (.inl rfl) ..).trans (by simp)⟩
/-- A giver reaches an honest newcomer by a link to the newcomer's slot. -/
theorem Sound.link_newcomer (hz : Apart z) {x a k j} (hx : x ∈ m.state.procs) (ha : x.duty.job = .reshare a k) (hj : j ∈ x.duty.next.com.members)
    (hC : j ∉ p.C) : ∃ (s : Slot π) (u e : Digest) (g : Bool), Named z l x.duty.next u e ∧
      m.state.seeds[s.val]? = some (j, u, some x.duty.purpose, x.duty.next.keys j) ∧
      linkFor z m x (x.duty.next.keys j) = (seatOf π x.duty.who.com x.party).map fun k => linkV z (tag k g) s := by
  obtain ⟨n, -, F⟩ := S.fine hx
  obtain ⟨u, e, N, ho⟩ := F.newcomers a ha j hj hC
  obtain ⟨s, hs, -⟩ := S.entry ho
  exact ⟨s, u, e, _, N, hs, S.link_slot hz hs (.inr rfl) ..⟩
/-- A link key that is drawn for a record with a parent names the purpose of the parent. -/
theorem Sound.old (s : l ⊆ l') (hc : ¬ Clash l') {c u e j o ek v links} (N : Named z l' c u e) (h : (j, u, o, ek) ∈ m.state.seeds)
    (k : (.record v links, c.parent) ∈ l') : o = some v := by
  obtain ⟨n, hn⟩ := List.getElem?_of_mem h
  obtain ⟨_, _, parent, _, _, _, h₁, -, h₂⟩ := (S.seeds n _ hn).purpose
  obtain rfl := (N.com_eq hc (s h₁)).2
  cases o with
  | none => exact (nonzero hc ((show c.parent = 0 from h₂) ▸ k)).elim
  | some w => obtain ⟨_, h₂⟩ := h₂; exact congrArg some (Node.record.inj (same hc (s h₂) k)).1
/-- An honest dealer's parcel unmasks to its own key. -/
theorem Sound.unmask (hz : Apart z) (hc : ¬ Clash l) {x y b i a} (hx : x ∈ m.state.procs) (hb : x.batch = some b) (hy : Dealer m.state b.sid i y)
    (ha : parcelAt T z ν inlaid m y b x.party = some a) (s) : unmaskV T z ν inlaid m x b i a s = some (y.out x.party) := by
  obtain ⟨n, -, F⟩ := S.fine hx; obtain ⟨n', -, F'⟩ := S.fine hy.1
  obtain ⟨-, k, -⟩ := S.peer hc hx hb hy
  obtain rfl := hy.2.1
  have h₁ : y.party ∉ x.objected := fun h => F'.honest.1 (F.objected h)
  have h₂ : (x.party, y.party) ∉ b.objections := fun h => ((F.listed b hb).2.2.2.2.2.1 _ h).2.2.2.elim F.honest.1 F'.honest.1
  obtain ⟨t, o, ht, e⟩ := S.link_member hz hy.1 (k.who ▸ F.member) F.honest.1
  obtain ⟨o', ho⟩ := F.slot
  obtain rfl : t = x.slot := Fin.ext (S.slot_once ht ho rfl k.purpose)
  simp only [parcelAt, h₂, if_false, e, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
  obtain ⟨-, -, _, ⟨t, -, rfl⟩, rfl⟩ := ha
  have d₁ : decide ((x.party, y.party) ∈ b.objections) = false := decide_eq_false h₂
  have d₂ : decide ((x.party, y.party) ∈ b.objections ∨ y.party ∈ x.objected ∧ s.isSome = true) = false := decide_eq_false (by simp [h₁, h₂])
  unfold unmaskV
  dsimp only
  rw [if_neg h₁, d₂, if_neg Bool.false_ne_true]
  dsimp only
  rw [opensAt_link, d₁, k.num, add_sub_cancel_right, if_pos rfl]
/-- Two shares with one name differ in their holders alone. -/
theorem Sound.alike_of (s : l ⊆ l') (hl : ∀ a ∈ l', a.2 = T.hash a.1) (hc : ¬ Clash l') {k k' : Held p π} (C : Came m.state l' k) (C' : Came m.state l' k')
    (N : Named z l' k.record k.purpose k.committee) (N' : Named z l' k'.record k'.purpose k'.committee) (e : k.name = k'.name) :
    k' = { k with party := k'.party } := by
  have hc₀ : ¬ Clash l := fun a => hc (a.mono s)
  obtain ⟨x, hx, b, hb, V, d, h₁, h₂, h₃⟩ := C; obtain ⟨y, hy, b', hb', V', d', k₁, k₂, k₃⟩ := C'
  obtain ⟨e₁, -, rfl⟩ := Node.name.inj (same hc h₁ (e ▸ k₁))
  obtain ⟨e₂, e₃⟩ := Node.key.inj (same hc h₂ k₂)
  have t := (S.batch_eq hc₀ hx hy hb hb' e₁).2
  have j := S.job_eq hc₀ hx hy t; have r := S.root_eq hc₀ hx hy t
  suffices h : k.record = k'.record ∧ k.root = k'.root ∧ k.fit = k'.fit by
    have a := N.digests hl; have a' := N'.digests hl
    rw [← h.1] at a'
    have := a.1.trans a'.1.symm; have := a.2.trans a'.2.symm
    cases k; cases k'; simp_all
  rcases h₃ with ⟨⟨_, a₁⟩, -, a₂, a₃, a₄⟩ | ⟨⟨_, _, a₁⟩, -, a₂, -, a₃, a₄, -⟩ <;>
    rcases k₃ with ⟨⟨_, c₁⟩, -, c₂, c₃, c₄⟩ | ⟨⟨_, _, c₁⟩, -, c₂, -, c₃, c₄, -⟩
  · have := a₂.trans (j.who.trans c₂.symm)
    exact ⟨this, a₃.trans (e.trans c₃.symm), by rw [a₄, c₄, this]⟩
  · cases a₁.symm.trans (j.job.trans c₁)
  · cases a₁.symm.trans (j.job.trans c₁)
  · have := a₂.trans ((j.moved a₁).trans c₂.symm)
    exact ⟨this, a₃.trans (r.1.trans c₃.symm), by rw [a₄, c₄, this, r.2]⟩

/-! ## Signatures -/
variable (he : Function.Injective enc) {A : Set (Node p π)} (af : After T l l' A) (hc : ¬ Clash l')
include he af hc
theorem Sound.hello {c task i k v ek s} (hi : i ∉ p.C) (hA : .hello task k v ek ∈ A)
    (h : checkedV z enc m.book c i .hello (T.hash (.hello task k v ek)) s) :
    ∃ y ∈ m.state.procs, y.party = i ∧ y.duty.task = task ∧ (y.nonce, y.spare.1) = (v, ek) := by
  obtain ⟨y, hy, e, hl⟩ := S.passes he hi h
  obtain ⟨e₁, -, e₂, e₃⟩ := Node.hello.inj (same hc (af.1.subset hl) (af.2.1 _ hA))
  exact ⟨y, hy, e, e₁, Prod.ext e₂ e₃⟩
/-- No honest party objects to an honest dealer. -/
theorem Sound.objection {x i j s} (hx : x ∈ m.state.procs) (hi : i ∉ p.C) (hj : j ∈ x.duty.who.com.members)
    (hA : .objection (x.duty.who.keys i) (x.duty.who.vk j) ∈ A)
    (h : checkedV z enc m.book x.duty.who i .objection (T.hash (.objection (x.duty.who.keys i) (x.duty.who.vk j))) s) : j ∈ p.C := by
  obtain ⟨ek, vk, hl, no⟩ := S.passes he hi h
  obtain ⟨n, -, F⟩ := S.fine hx
  obtain ⟨-, rfl⟩ := Node.objection.inj (same hc (af.1.subset hl) (af.2.1 _ hA))
  exact by_contra fun hC => no j hC (F.task.who.vk_honest hj hC)
theorem Sound.link {c u i ek s} (hi : i ∉ p.C) (hA : .link u ek ∈ A) (h : checkedV z enc m.book c i .link (T.hash (.link u ek)) s) :
    ∃ o, (i, u, o, ek) ∈ m.state.seeds := by
  obtain ⟨u', o, ek', hl, hs⟩ := S.passes he hi h
  obtain ⟨rfl, rfl⟩ := Node.link.inj (same hc (af.1.subset hl) (af.2.1 _ hA))
  exact ⟨o, hs⟩
/-- A record that passes its checks. -/
theorem Sound.named {c links} (sc : Seated z.public c) (hA : namedA T c ∪ soundA (purposeV T c) c ⊆ A)
    (h : soundV T z enc m.book (purposeV T c) c links) :
    Named z l' c (purposeV T c) (recordV T c) ∧ Covers m.state.seeds c (purposeV T c) :=
  ⟨⟨af.2.1 _ (hA (.inl (.inl rfl))), af.2.1 _ (hA (.inl (.inr rfl))), sc, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩,
    fun i hi hC => S.link he af hc hC (hA (.inr ⟨i, hi, rfl⟩)) (h.2.2.2.2.2 i hi)⟩
/-- A signed header of an honest dealer is its own. -/
theorem Sound.head {x b i k s} (hx : x ∈ m.state.procs) (hb : x.batch = some b) (hi : i ∉ p.C) (hk : ∀ e, x.duty.who.com.f < e.val → k.sums e = 0)
    (hA : .head b.sid (x.num i) (k.lines x.duty.who.com) ∈ A)
    (h : checkedV z enc m.book x.duty.who i .header (T.hash (.head b.sid (x.num i) (k.lines x.duty.who.com))) s) :
    ∃ y, Dealer m.state b.sid i y ∧ y.own.map (·.1) = some k := by
  obtain ⟨y, hy, e, b', hb', o, ho, hl⟩ := S.passes he hi h
  obtain ⟨e₁, -, e₂⟩ := Node.head.inj (same hc (af.1.subset hl) (af.2.1 _ hA))
  have D : Dealer m.state b.sid i y := ⟨hy, e, by rw [Option.mem_def.1 hb']; exact congrArg some e₁⟩
  have w := (S.peer (fun a => hc (a.mono af.1.subset)) hx hb D).2.1.who
  obtain ⟨n, -, F⟩ := S.fine hy
  refine ⟨y, D, (congrArg _ (Option.mem_def.1 ho)).trans (congrArg some (head_inj (fun e he => ?_) hk (w ▸ e₂)))⟩
  cases (F.dealt b' hb').2.1.symm.trans ho
  exact if_neg (by rw [w]; omega)
omit he in
/-- A parcel under the header of an honest dealer is its own. -/
theorem Sound.parcel {x y b i D h w} (hx : x ∈ m.state.procs) (hb : x.batch = some b) (hy : Dealer m.state b.sid i y) (ho : y.own.map (·.1) = h i)
    (hne : i ≠ x.party) (hA : .parcel (w i) ∈ A) (op : openedV T x.duty.who.com x.party (x.duty.rows b.M) b D h w) :
    y.batch = some b ∧ SameTask y.duty x.duty ∧ w i = parcelAt T z ν inlaid m y b x.party ∧ (w i).isSome := by
  obtain ⟨hb', ej, -⟩ := S.peer (fun a => hc (a.mono af.1.subset)) hx hb hy
  obtain ⟨n, -, F⟩ := S.fine hy.1; obtain ⟨n', -, F'⟩ := S.fine hx
  obtain ⟨-, e₁, -, e₂⟩ := F.dealt b hb'
  have := op.2.2.2 i
  rw [← ho, e₁] at this
  obtain ⟨-, -, -, -, rfl | ⟨a, ha, -, hd⟩⟩ := this
  · exact (hne rfl).elim
  have hM : (b.M x.party).isSome := by rw [(F'.listed b hb).2.1]; rfl
  have hr : x.party ∈ roll x.duty.who.com (listed b.M) := by simp [roll, listed, hM]
  simp only [headAt, ej.who, List.getElem?_map, List.getElem?_idxOf hr, Option.map_some, Option.some.injEq] at hd
  have := same hc (af.1.subset (e₂ _ hM)) (hd ▸ af.2.1 _ hA)
  exact ⟨hb', ej, (Node.parcel.inj this).symm, by rw [Option.mem_def.1 ha]; rfl⟩
/-- A message that passes has the approval of the process's caller, or of `T` members, where corrupt ones count. -/
theorem Sound.allowed {x t σ} (hx : x ∈ m.state.procs) (hk : ∀ n, x.duty.job ≠ .keygen n)
    (hA : σ.elim (.message t) (fun _ => .approval (x.duty.committee, x.duty.key.2.2) t) ∈ A)
    (h : allowedV T z enc m.book x.duty.who x.approved (x.duty.committee, x.duty.key.2.2) t σ) :
    (x.party, x.duty.committee, (x.duty.key.1, x.duty.key.2.1), t) ∈ m.state.approved ∨
      x.duty.who.com.T ≤ #(p.C ∩ x.duty.who.com.members) +
        #{j ∈ x.duty.who.com.members | (j, x.duty.committee, (x.duty.key.1, x.duty.key.2.1), t) ∈ m.state.approved} := by
  obtain ⟨n, -, F⟩ := S.fine hx
  cases σ with
  | none =>
    obtain ⟨a, ha, hs⟩ := F.approved _ h
    cases same hc (af.1.subset ha) (af.2.1 _ hA); exact .inl hs
  | some σ =>
    refine .inr (le_trans h ((card_le_card fun i hi => ?_).trans (card_union_le _ _)))
    by_cases c : i ∈ p.C
    · exact mem_union_left _ (mem_inter.2 ⟨c, (mem_filter.1 hi).1⟩)
    obtain ⟨rho, t', a, k, h₁, h₂, h₃⟩ := S.passes he c (mem_filter.1 hi).2
    obtain ⟨rfl, rfl⟩ := Node.approval.inj (same hc (af.1.subset h₂) (af.2.1 _ hA))
    obtain ⟨rfl, rfl⟩ := Node.key.inj (same hc (af.1.subset h₁) (af.1.subset (F.task.key hk)))
    exact mem_union_right _ (mem_filter.2 ⟨(mem_filter.1 hi).1, h₃⟩)
/-- A signed statement of an honest party was made by its process in that batch. -/
theorem Sound.statement {c u sid V a i s} (hi : i ∉ p.C) (hA : .statement u sid V a ∈ A)
    (h : checkedV z enc m.book c i .statement (T.hash (.statement u sid V a)) s) :
    ∃ y, Dealer m.state sid i y ∧ T.hash (.statement u sid V a) ∈ y.said := by
  obtain ⟨y, hy, e, hs⟩ := S.passes he hi h
  obtain ⟨n, -, F⟩ := S.fine hy
  cases hb : y.batch with
  | none => rw [(F.idle hb).2.2.1] at hs; cases hs
  | some b =>
    obtain ⟨u', V', a', hl⟩ := F.said b hb _ hs
    exact ⟨y, ⟨hy, e, by rw [hb]; exact congrArg some (Node.statement.inj (same hc (af.1.subset hl) (af.2.1 _ hA))).2.1⟩, hs⟩
/-- Signed digests of gifts of an honest party were made by its process in that batch. -/
theorem Sound.given {c task sid V ds i s} (hi : i ∉ p.C) (hA : .given task sid V ds ∈ A)
    (h : checkedV z enc m.book c i .given (T.hash (.given task sid V ds)) s) :
    ∃ y, Dealer m.state sid i y ∧ y.duty.task = task ∧ Gave T z ν inlaid m l y sid V ds := by
  obtain ⟨y, hy, e, b, hb, V', ds', hl, g⟩ := S.passes he hi h
  obtain ⟨e₁, rfl, rfl, rfl⟩ := Node.given.inj (same hc (af.1.subset hl) (af.2.1 _ hA))
  exact ⟨y, e ▸ .own hy hb, e₁, g⟩

/-! ## The start of a process, and a newcomer -/
/-- What the checks at the start of a process give. -/
theorem Sound.enlist {i job c links d s} (sc : Seated z.public c) (hA : dutyA T (m.state.disk.map (·.1)) i job c ⊆ A)
    (h : enlistV T z enc m.book m.state.seeds (m.state.disk.map (·.1)) i job c links = some (d, s)) :
    i ∉ p.C ∧ d.job = job ∧ d.next = c ∧ Tasked z l' d ∧ i ∈ d.who.com.members ∧ Covers m.state.seeds d.who d.purpose ∧
      (∃ o, m.state.seeds[s.val]? = some (i, d.purpose, o, d.who.keys i)) ∧
      (∀ a, (∃ w B, job = .sign a w B) ∨ (∃ n, job = .reshare a n) → Holds m.state i a d (((m.state.stored i a).map (·.2)).getD 0)) ∧
      ∀ a n, job = .reshare a n → ∀ j ∈ d.next.com.members, j ∉ p.C →
        ∃ u e, Named z l' d.next u e ∧ (j, u, some d.purpose, d.next.keys j) ∈ m.state.seeds := by
  obtain ⟨d', hd, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  swap; · cases h
  rename_i ok
  obtain ⟨s', hs, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  obtain ⟨⟨i', u', o, ek⟩, hx, e₁, e₂, e₃⟩ := slot_some hs
  dsimp only at e₁ e₂ e₃
  subst e₁ e₂ e₃
  have hi := (S.seeds _ _ hx).honest
  have held {name next} (e : heldV T (m.state.disk.map (·.1)) i' job c name next = some d) (hA : heldA T (m.state.disk.map (·.1)) i' job name next ⊆ A) :
      d.job = job ∧ d.next = c ∧ Named z l' d.who d.purpose d.committee ∧ Covers m.state.seeds d.who d.purpose ∧
      Holds m.state i' name d (((m.state.stored i' name).map (·.2)).getD 0) ∧ (.task job d.committee (some d.key.2.2) next, d.task) ∈ l' ∧
      (.key d.key.1 d.key.2.1, d.key.2.2) ∈ l' ∧ ∀ k ∈ find (m.state.disk.map (·.1)) i' name, k.committee = d.committee := by
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 e
    have hk' := hk
    rw [find_disk] at hk'
    obtain ⟨k', hq, rfl⟩ := Option.map_eq_some_iff.1 hk'
    obtain ⟨a, e₁, e₂⟩ := stored_some hq
    refine ⟨rfl, rfl, (S.disk _ a).named.mono af.1.subset, (S.disk _ a).covers, ?_, af.2.1 _ (hA ⟨_, hk, .inr rfl⟩),
      af.2.1 _ (hA ⟨_, hk, .inl rfl⟩), fun k₂ h₂ => by cases hk.symm.trans h₂; rfl⟩
    unfold Holds; rw [hq, ← e₁, ← e₂]; rfl
  cases job with
  | sign name w B =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, -⟩ := held hd hA
    refine ⟨hi, h₁, h₂, ⟨h₃, by rw [h₁]; exact ⟨h₆, h₇⟩⟩, ok.2, h₄, ⟨o, hx⟩, ?_, nofun⟩
    rintro a (⟨_, _, e⟩ | ⟨_, e⟩) <;> cases e; exact h₅
  | keygen _ =>
    simp only [dutyV] at hd
    split at hd
    swap; · cases hd
    rename_i q
    cases hd
    obtain ⟨N, C⟩ := S.named he af hc sc (Set.subset_union_left.trans hA) q.2.2
    exact ⟨hi, rfl, rfl, ⟨N, af.2.1 _ (hA (.inr rfl)), rfl, rfl, q.1, q.2.1, rfl, rfl⟩, ok.2, C, ⟨o, hx⟩, by simp, nofun⟩
  | reshare name _ =>
    simp only [dutyV] at hd
    split at hd
    swap; · cases hd
    rename_i q
    obtain ⟨N, C⟩ := S.named he af hc sc (Set.subset_union_left.trans hA) q.2.2
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := held hd (Set.subset_union_right.trans hA)
    obtain ⟨k, hk, par⟩ := q.2.1
    have par := par.trans (h₈ k hk)
    refine ⟨hi, h₁, h₂, ⟨h₃, by rw [h₁, h₂]; exact ⟨⟨_, _, h₆, N⟩, h₇, q.1, par⟩⟩, ok.2, h₄, ⟨o, hx⟩, ?_, fun a _ _ j hj hC => ?_⟩
    · rintro a (⟨_, _, e⟩ | ⟨_, e⟩) <;> cases e; exact h₅
    · rw [h₂] at hj ⊢
      obtain ⟨o', ho⟩ := C j hj hC
      cases S.old af.1.subset hc N ho (par ▸ h₃.record)
      exact ⟨_, _, N, ho⟩
variable {j : Party p} {who c : Record p π} {key links sid V gifts cs} {a : Arrival p π} (sw : Seated z.public who) (sc : Seated z.public c)
  (hA : welcomeA T who key c sid V gifts cs ⊆ A)
  (h : welcomeV T z enc m.book m.state.seeds (m.state.disk.map (·.1)) j who key c links sid V gifts cs = some a)
include sc hA h
/-- What the checks of a newcomer give. -/
theorem Sound.arrival : j ∉ p.C ∧ j ∈ c.com.members ∧ who.com.Ok ∧ who.com.Fit ∧ c.parent = recordV T who ∧
    Named z l' c (purposeV T c) (recordV T c) ∧ Covers m.state.seeds c (purposeV T c) ∧
    m.state.seeds[a.slot.val]? = some (j, purposeV T c, some (purposeV T who), c.keys j) ∧ a.task = T.hash (movedV T who key c cs) ∧
    a.gifts = goodV T z enc m.book j who c a.task sid V gifts ∧ (∀ i, (a.gifts i).isSome → i ∈ who.com.members) ∧
    ∃ root fit, a.held = ⟨j, T.hash (.name sid V (T.hash (.key key.1 key.2))), key.1, key.2, c, purposeV T c, recordV T c, root, fit⟩ := by
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  swap; · cases h
  rename_i q
  cases h
  obtain ⟨⟨j', u', o, ek⟩, hx, e₁, e₂, e₃⟩ := slot_some hs
  dsimp only at e₁ e₂ e₃
  subst e₁ e₂ e₃
  obtain ⟨N, C⟩ := S.named he af hc sc (fun x hx => hA (.inl (.inl (hx.imp .inr id)))) q.2.2.2.2
  cases S.old af.1.subset hc N (List.mem_of_getElem? hx) (v := purposeV T who) (links := who.links)
    (by rw [q.1]; exact af.2.1 _ (hA (.inl (.inl (.inl (.inl (.inr rfl)))))))
  refine ⟨(S.seeds _ _ hx).honest, q.2.1, q.2.2.1, q.2.2.2.1, q.1, N, C, hx, rfl, rfl, fun i hi => ?_, _, _, rfl⟩
  dsimp only [goodV] at hi
  cases hg : gifts i with
  | none => simp [hg] at hi
  | some g => rw [hg, Option.elim_some] at hi; split at hi; exacts [‹_ ∧ _›.1, by cases hi]
include sw
/-- A gift of an honest party that passes the checks of a newcomer is the parcel that its process made, and it opens to the noted share. -/
theorem Sound.giver (hz : Apart z) {i g} (hi : i ∉ p.C) (hg : a.gifts i = some g) :
    ∃ x, Dealer m.state sid i x ∧ x.duty.job = .reshare c.origin cs ∧ x.duty.who = who ∧ x.duty.next = c ∧ (x.duty.key.1, x.duty.key.2.1) = key ∧
      x.duty.task = a.task ∧ a.held.root = x.duty.root ∧ a.held.fit = (x.duty.fit ∧ c.com.Fit) ∧ Gave T z ν inlaid m l x sid V g.1 ∧
      giftAt T z ν inlaid m x sid V j = some g.2 ∧ (∃ t, linkFor z m x (c.keys j) = some (linkV z t a.slot) ∧ g.2.1 = (linkV z t a.slot).1) ∧
      gotV T z ν inlaid m a j who.com c.com sid V i = some (List.ofFn (m.gifts (sid, num who.com i) (num c.com j) g.2.1)) := by
  obtain ⟨hj, hm, -, -, par, N, -, hs, et, eg, -⟩ := S.arrival he af hc sc hA h
  have hg' := hg
  rw [eg, goodV] at hg'
  cases hq : gifts i with
  | none => simp [hq] at hg'
  | some q =>
  rw [hq, Option.elim_some] at hg'
  split at hg'
  swap; · cases hg'
  rename_i k
  cases hg'
  obtain ⟨x, D, e, G⟩ := S.given he af hc hi (hA (.inr ⟨i, q, hq, .inr (by rw [et])⟩)) k.2.1
  obtain ⟨n, -, F⟩ := S.fine D.1
  obtain ⟨name, cs', hr⟩ := G.1
  obtain ⟨⟨u, e', t₁, N'⟩, t₂, -, -⟩ := (F.task.mono af.1.subset).reshare hr
  obtain ⟨e₁, e₂, e₃, e₄⟩ := Node.task.inj (same hc t₁ (e.trans et ▸ af.2.1 _ (hA (.inl (.inr (.inr (.inl rfl)))))))
  cases e₁; cases e₄
  have W := F.task.who.mono af.1.subset
  obtain ⟨ew, -⟩ := record_eq hc W.seated sw W.purpose W.record (af.2.1 _ (hA (.inl (.inl (.inl (.inl (.inl rfl)))))))
    (by rw [e₂]; exact af.2.1 _ (hA (.inl (.inl (.inl (.inl (.inr rfl)))))))
  obtain ⟨en, -⟩ := N'.eq hc N
  obtain ⟨e₅, e₆⟩ := Node.key.inj (same hc t₂ (Option.some.inj e₃ ▸ af.2.1 _ (hA (.inl (.inr (.inl rfl))))))
  have ek : (x.duty.key.1, x.duty.key.2.1) = key := Prod.ext e₅ e₆
  obtain ⟨w, hw, d, hd, hi'⟩ := G.2.2.2 j (en ▸ hm) hj
  rw [en, k.2.2] at hi'
  cases hi'
  obtain rfl := Node.gift.inj (same hc (af.1.subset hd) (af.2.1 _ (hA (.inr ⟨i, q, hq, .inl rfl⟩))))
  obtain ⟨s, u', _, b, N'', hs', el⟩ := S.link_newcomer hz D.1 hr (en ▸ hm) hj
  obtain rfl : s = a.slot := S.slot_key hz hs' hs (by rw [en])
  have hw' := hw
  simp only [giftAt, el, Option.mem_def, Option.map_eq_some_iff] at hw'
  obtain ⟨_, ⟨t, ht, rfl⟩, ew'⟩ := hw'
  have H := F.holds (.inr ⟨_, hr⟩)
  have rf : a.held.root = x.duty.root ∧ a.held.fit = (x.duty.fit ∧ c.com.Fit) := by
    obtain ⟨s, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    swap; · cases h
    cases h
    dsimp only
    rcases f : (m.state.disk.map (·.1)).find? fun h => h.name = c.origin ∧ (h.rho, h.t) = key with _ | k'
    · exact (List.find?_eq_none.1 f _ (List.mem_map_of_mem (stored_some H).1) (decide_eq_true ⟨rfl, ek⟩)).elim
    · obtain ⟨k₀, h₀, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some f)
      have q : k₀.1.name = c.origin ∧ (k₀.1.rho, k₀.1.t) = key := by simpa only [decide_eq_true_eq] using List.find?_some f
      rw [f, S.alike _ (stored_some H).1 k₀ h₀ q.1.symm]; exact ⟨rfl, rfl⟩
  refine ⟨x, D, hr, ew, en, ek, e, rf.1, rf.2, G, hw, ⟨_, by rw [← en, el, ht]; rfl, by rw [← ew']⟩, ?_⟩
  rw [gotV, hg, Option.map_some, ← ew', ← ew, ← en, ← D.2.1]
  refine congrArg (fun v => some (List.ofFn v)) (funext fun k => ?_)
  dsimp only
  rw [opensAt_link]
  exact add_sub_cancel_right _ _
end Gyre.Records.Typed.Lifted
