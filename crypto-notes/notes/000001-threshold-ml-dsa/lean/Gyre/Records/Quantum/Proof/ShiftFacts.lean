import Gyre.Records.Quantum.Proof.ShiftClaims
import Gyre.Records.Quantum.Proof.Facts
/-! # What the invariant says of the keys that honest code reads -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives}

theorem num_injOn {c : Committee p} (ok : c.Ok) : Set.InjOn (num c) c.members := fun _ hi _ hj e =>
  ok.2.2.2.2.1 hi hj (ZMod.val_injective _ e)
variable [Inhabited π.kem.EK] {δ : Shift p π} {T : Table p π} {z : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop}
  {enc : Use × Digest → Bytes} {m : Mem p π} {l₀ : Log p π}
omit [Inhabited π.kem.EK] in
/-- A longer list with no clash holds one in which each new entry is a true digest. -/
theorem after_of {l : Log p π} {A : Set (Node p π)} (h : l₀ <:+ l) (hA : ∀ x ∈ A, (x, T.hash x) ∈ l) (hc : ¬ Clash l) :
    ∃ l', After T l₀ l' A ∧ ¬ Clash l' :=
  ⟨l.filter (fun e => e.2 = T.hash e.1) ++ l₀, ⟨List.suffix_append _ _, fun x hx => List.mem_append_left _ (List.mem_filter.2 ⟨hA x hx, by simp⟩),
    fun e he => (List.mem_append.1 he).symm.imp id fun q => by simpa using (List.mem_filter.1 q).2⟩,
    fun c => hc (c.mono fun _ he => (List.mem_append.1 he).elim (fun q => (List.mem_filter.1 q).1) fun q => h.subset q)⟩
variable (S : Sound T z ν inlaid enc m l₀) {n : ℕ} {x : Proc p π} {b : Batch p π}
include S
/-- The key of an honest member travels under a link. -/
theorem Sound.finds (hx : m.state.procs[n]? = some x) {l : Party p} (hl : l ∈ x.duty.who.com.members) (hC : l ∉ p.C) :
    Finds m.state.seeds x.duty.purpose (x.duty.who.keys l) := by
  obtain ⟨o, ho⟩ := (S.procs n x hx).covers l hl hC
  obtain ⟨k, hk⟩ := List.getElem?_of_mem ho
  obtain ⟨h, -⟩ := (S.seeds k _ hk).key
  exact .inl (List.find?_isSome.2 ⟨⟨k, h⟩, List.mem_finRange _, by simp [hk]⟩)
/-- An objection of an honest member to an honest dealer passes only with a clash. -/
theorem Sound.objects (he : Function.Injective enc) (hx : m.state.procs[n]? = some x) {i : Party p} (hi : i ∉ p.C) {s} {l : Log p π}
    (hl : l₀ <:+ l) (hA : (Node.objection (x.duty.who.keys i) (x.duty.who.vk x.party),
      T.hash (.objection (x.duty.who.keys i) (x.duty.who.vk x.party))) ∈ l)
    (h : checkedV z enc m.book x.duty.who i .objection (T.hash (.objection (x.duty.who.keys i) (x.duty.who.vk x.party))) s) : Clash l := by
  by_contra hc
  obtain ⟨l', af, hc⟩ := after_of (A := {.objection (x.duty.who.keys i) (x.duty.who.vk x.party)}) hl (by rintro _ rfl; exact hA) hc
  exact (S.procs n x hx).honest.1 (S.objection he af hc (List.mem_of_getElem? hx) hi (S.procs n x hx).member rfl h)
theorem Sound.vetted_objects (he : Function.Injective enc) (hx : m.state.procs[n]? = some x) {l : Log p π} (hl : l₀ <:+ l) (M a o) :
    W T z ν inlaid m (vetted enc x.duty.who x.duty.task M a o) m.book l fun ok _ l => ok → Clash l ∨ ∀ i, (o i x.party).isSome → i ∈ p.C := by
  refine W.last (gives_vetted enc _ _ M a o) fun l' af ok => or_iff_not_imp_left.2 fun hc i hi => not_not.1 fun hC => hc ?_
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hi
  have := ok.2 i x.party
  rw [ht] at this
  exact S.objects he hx hC (hl.trans af.1) (af.2.1 _ (.inr ⟨i, x.party, hi, rfl⟩)) this.1
variable (hx : m.state.procs[n]? = some x) (hb : x.batch = some b)
include hx hb
theorem Sound.own_keys {i : Party p} (hi : (b.M i).isSome) :
    Sees m b.sid (x.num x.party) (x.num i) ∧ T.keys (b.sid, x.num x.party) (x.num i) = x.out i :=
  have F := S.procs n x hx
  ⟨⟨F.num_le (F.within b hb i hi), _, F.address b hb, rfl⟩, ((F.dealt b hb).1 i hi).symm⟩
theorem Sound.shown_corrupt {i : Party p} (hi : i ∈ x.duty.who.com.members) (hC : i ∈ p.C) : m.Shown b.sid (x.num x.party) (x.num i) :=
  ⟨_, (S.procs n x hx).address b hb, rfl, .inl (mem_image_of_mem _ (mem_inter.2 ⟨hC, hi⟩))⟩
theorem Sound.corrupt_dealer (hL : δ.Live m) {i : Party p} (hi : i ∈ x.duty.who.com.members) (hC : i ∈ p.C) (l : ℕ) :
    δ.D b.sid (x.num i) l = 0 := by
  have := hL.2.1 _ ((S.procs n x hx).address b hb) _ (mem_image_of_mem _ (mem_inter.2 ⟨hC, hi⟩))
  simp only [Shift.D, this, nth]
  split <;> rfl
theorem Sound.answer_objects (he : Function.Injective enc) (hL : δ.Live m) (l : Party p) (t) (bk : Book p.N π) (l₁ : Log p π)
    (hp : bk = m.book ∧ l₀ <:+ l₁) (hM : (b.M l).isSome) (hD : δ.D b.sid (x.num x.party) (x.num l) ≠ 0) :
    W T z ν inlaid m (signedBy enc x.duty.who l .objection (.objection (x.duty.who.keys l) (x.duty.who.vk x.party)) (some t)) bk l₁
      fun ok _ l' => ok → Clash l' := by
  obtain ⟨rfl, hl⟩ := hp
  have hC : l ∉ p.C := fun c => hL.1 (b.sid, x.num x.party) _ (.inl hD) (S.shown_corrupt hx hb ((S.procs n x hx).within b hb l hM) c)
  exact W.last (gives_signedBy enc _ _ _ _ _) fun l' af h => S.objects he hx hC (hl.trans af.1) (af.2.1 _ rfl) h
/-- No honest party deals at the number of a corrupt member. -/
theorem Sound.undealt (hc : ¬ Clash l₀) {i : Party p} (hi : i ∈ x.duty.who.com.members) (hC : i ∈ p.C) : ¬ m.Dealt b.sid (x.num i) :=
  S.not_dealt hc (List.mem_of_getElem? hx) hb hi hC
theorem Sound.member_keys (hc : ¬ Clash l₀) {i : Party p} {k : Key} (hi : i ∉ p.C) (hk : x.keys i = some k) :
    Sees m b.sid (x.num i) (x.num x.party) ∧ T.keys (b.sid, x.num i) (x.num x.party) = k := by
  have F := S.procs n x hx
  have hm := List.mem_of_getElem? hx
  obtain ⟨y, hy, rfl⟩ := F.keys b hb i hi k hk
  exact ⟨⟨F.num_le F.member, (S.dealt_iff hc hm hb (F.within b hb i (S.peer hc hm hb hy).2.2.2)).2 ⟨y, hy⟩⟩,
    (S.key_at hc hm hb hy (by rw [(F.listed b hb).2.1]; rfl)).symm⟩
/-- The parcel under the signed header of an honest dealer is the dealer's own, under a link to the member's slot. -/
theorem Sound.parcel_exact (he : Function.Injective enc) (hA : Apart z) {l₁ l₂ : Log p π} {h : Party p → Option (Head p)} {D w s A}
    (a₁ : l₀ <:+ l₁ ∧ ∀ y ∈ {y | ∃ i, ∃ k ∈ h i, y = Node.head b.sid (num x.duty.who.com i) (k.lines x.duty.who.com)}, (y, T.hash y) ∈ l₁)
    (hv : signedV T z enc m.book x.duty.who b.sid h s) (a₂ : After T l₁ l₂ A) (hw : ∀ i, .parcel (w i) ∈ A) (hc : ¬ Clash l₂)
    (ok : openedV T x.duty.who.com x.party (x.duty.rows b.M) b D h w) {i a} (hi : w i = some a) :
    i ∈ x.duty.who.com.members ∧ (i ∉ p.C → Reaches z x.slot a.ct ∧ Sees m b.sid (x.num i) (x.num x.party) ∧ ∀ K ∈ secret z a.ct,
      a.c = T.keys (b.sid, x.num i) (x.num x.party) + rd T z ν inlaid m (.mask false K a.ct b.sid (x.num i) (x.num x.party) a.kappa)) := by
  have F := S.procs n x hx
  have hm := List.mem_of_getElem? hx
  have ne : i ≠ x.party := fun e => by rw [e, ok.2.2.1] at hi; cases hi
  have op := ok.2.2.2 i
  cases hk : h i with
  | none => rw [hk] at op; rw [op.2] at hi; cases hi
  | some k =>
  rw [hk] at op
  have hM : i ∈ x.duty.who.com.members := F.within b hb i (by simpa [listed] using op.2.1)
  refine ⟨hM, fun hC => ?_⟩
  obtain ⟨l', af, hc⟩ := after_of (A := {.head b.sid (x.num i) (k.lines x.duty.who.com), .parcel (w i)}) (a₁.1.trans a₂.1) (by
    rintro _ (rfl | rfl)
    exacts [a₂.1.subset (a₁.2 _ ⟨i, k, hk, rfl⟩), a₂.2.1 _ (hw i)]) hc
  have hc₀ : ¬ Clash l₀ := fun c => hc (c.mono af.1.subset)
  have sg := hv i
  rw [hk] at sg
  obtain ⟨y, hy, ho⟩ := S.head he af hc hm hb hC op.2.2.1 (.inl rfl) sg
  obtain ⟨-, t, ha, -⟩ := S.parcel af hc hm hb hy (ho.trans hk.symm) ne (.inr rfl) ok
  have kx := S.key_at hc₀ hm hb hy (j := x.party) (by rw [(F.listed b hb).2.1]; rfl)
  obtain rfl := hy.2.1
  have h₂ : (x.party, y.party) ∉ b.objections := fun h => ((F.listed b hb).2.2.2.2.2.1 _ h).2.2.2.elim F.honest.1 hC
  obtain ⟨s, o, hs, e⟩ := S.link_member hA hy.1 (t.who ▸ F.member) F.honest.1
  obtain ⟨o', ho⟩ := F.slot
  obtain rfl : s = x.slot := Fin.ext (S.slot_once hs ho rfl t.purpose)
  rw [hi] at ha
  replace ha := ha.symm
  simp only [parcelAt, h₂, if_false, e, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
  obtain ⟨-, -, _, ⟨g, -, rfl⟩, rfl⟩ := ha
  refine ⟨⟨_, rfl⟩, ⟨F.num_le F.member, (S.dealt_iff hc₀ hm hb hM).2 ⟨y, hy⟩⟩, fun K hK => ?_⟩
  obtain rfl := Option.some.inj ((secret_link hA _ _).symm.trans hK)
  dsimp only
  rw [show decide ((x.party, y.party) ∈ b.objections) = false from decide_eq_false h₂, kx, t.num]
end Gyre.Records.Typed.Lifted
