import Refine.RangeKeys.Proof.Honest.Later
import Refine.RangeKeys.Proof.Dealings
import Refine.RangeKeys.Proof.Decisions
import Refine.RangeKeys.Proof.Combines
import Refine.RangeKeys.Proof.Card
import Refine.RangeKeys.Proof.Quiet
/-! # The honest run, carried to the crate call by call -/
noncomputable section
namespace Refine.RangeKeys.Honest
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Classical
open Refine.Nilas (terms)

section Steps
variable {α β ε ε' : Type} {e : ε → ε'} {f : α → β} {S : List ℕ}
theorem ok_of {I : α → Prop} {r : Result (core.result.Result α ε)} {s : Except ε' β} {b : β}
    (h : r ⦃ y => Gives e f I y s ⦄) (hs : s = .ok b) : ∃ a, r = ok (.Ok a) ∧ f a = b ∧ I a := by
  obtain ⟨y, e, h⟩ := spec_imp_exists h
  cases y with
  | Ok a => exact ⟨a, e, Except.ok.inj (h.1.symm.trans hs), h.2⟩
  | Err k => cases hs.symm.trans h
theorem pick_all (ne : S ≠ []) {P : ℕ → α → Prop} (h : ∀ l ∈ S, ∃ a, P l a) : ∃ x : ℕ → α, ∀ l ∈ S, P l (x l) := by
  obtain ⟨l₀, h₀⟩ := List.exists_mem_of_ne_nil S ne
  obtain ⟨a₀, -⟩ := h l₀ h₀
  exact ⟨fun l => if c : l ∈ S then (h l c).choose else a₀, fun l c => by simpa only [dif_pos c] using (h l c).choose_spec⟩
theorem signed_iff {s : Except range_keys.Abort β} {b : β} {c : Prop} [Decidable c]
    (hs : s = if c then .ok b else .error .Identity) : s ≠ .error .Identity ↔ c := by
  rw [hs]; split <;> simp [*]
end Steps

variable {X : Ext} {O : Oracles} {grp : shape.Group} {g : Group} {u : Inputs}
theorem owned_among (hg : GroupIs grp g) (T : List ℕ) (x : ℕ → Text) :
    owned (among grp T x).val = fill g T fun l => bytes (x l).val := by
  rw [among, alloc.vec.Vec.from_val, owned, List.map_map, fill, Group.parties, hg.n]
  exact List.map_congr_left fun l _ => by simp only [Function.comp]; split <;> rfl
theorem owned_all (hg : GroupIs grp g) {T : List ℕ} {x : ℕ → Text} {y : ℕ → Bytes} (h : ∀ l ∈ T, bytes (x l).val = y l) :
    owned (among grp T x).deref.val = fill g T y := by rw [deref_val, owned_among hg, fill_congr h]
theorem bytes_sentTo (qs : alloc.vec.Vec Text) (l : ℕ) : bytes (sentTo qs l).val = (owned qs.val)[l - 1]! := by
  rw [sentTo, deref_val, owned]
  by_cases c : l - 1 < qs.val.length
  · simp [c]
  · rw [getElem!_neg qs.val (l - 1) c, getElem!_neg (List.map _ qs.val) (l - 1) (by simpa using c)]; rfl
theorem indexed (hw : Wide) {rest : ℕ → Bytes} (h : ∀ l ∈ u.S, (rest l).length ≤ 2 ^ 32) :
    ∃ q : ℕ → Slice U8, ∀ l ∈ u.S, bytes (q l).val = le 4 u.v.val ++ rest l :=
  ⟨fun l => (Refine.Nilas.Witness.vecOf (le 4 u.v.val ++ rest l)).deref, fun l hl => by
    have w : 2 ^ 62 ≤ Usize.max := hw
    have := h l hl
    rw [deref_val]; exact Refine.Nilas.Witness.vecOf_bytes (by rw [List.length_append, le_length]; omega)⟩

/-- All facts on the specification. -/
structure Facts (R : Run) : Prop where
  (greets : R.Fair → R.Greets) (invites : R.Joins → R.Invites) (checks : R.Deals → R.Checks) (plans : R.Deals → R.Plans)
  (lays : R.Fair → R.Lays) (gathers : R.Deals → R.Gathers) (keys : R.Deals → R.Keys) (cards : R.Vouches → R.Cards)
  (answers : R.Deals → R.Answers) (combines : R.Fair → R.Combines) (again : R.Deals → R.Again) (decodes : R.Fair → R.Decodes)
/-- The end of a run holds the values of the specification. -/
structure Describes (R : Run) (e : Ended R.g) : Prop where
  (key : keyOf e.key = R.key ∧ KeyGood R.g e.key) (attempt : attemptOf R.g.b e.attempt = R.asked ∧ AttemptGood R.g e.attempt)
  (carded : bytes e.carded.pk.val = R.pk ∧ terms e.carded.terms = R.τ ∧ CardedGood e.carded)
  (held : ∀ l ∈ R.S, (signerOf (e.held l)).nonces[R.v]!.share = R.share R.places l)
  (z : ∀ l ∈ R.S, bytes (e.z l).val = pack (R.response l))
  (s : e.s = R.s) (y : e.y = R.y) (w : e.w = R.w) (named : nats e.named.val = [])

theorem played (U : Under X O grp g) (hs : Standard O g) (hh : Honest O g u) (F : Facts (runOf O g u))
    {given : Prop → Prop → Prop} {A : Prop} (join : ∀ c r : Prop, (c → r) → (A → c) → given c r) (hA : A → (runOf O g u).Vouches)
    (now : A → u.later = (fun _ x => x) ∧ (u.v.val + 1) * 2402 ≤ g.row.budget.val)
    {last : Ended g → Prop} (fin : ∀ e, (runOf O g u).Vouches → Describes (runOf O g u) e → last e) :
    @Played O g X grp u given last := by
  have hg := U.group
  have fair := fair_of hg.ok hs hh
  set R := runOf O g u with hR
  obtain ⟨s1, s2, s3⟩ := fair.sizes
  have ne : u.S ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (Nat.succ_pos _) s1)
  have mem : ∀ l ∈ u.S, l ∈ g.parties := fun l hl => rising_mem fair.rising hl
  have D := dealings O g grp U
  have E := decisions O g grp U
  have C := coordinates O g grp U
  have G := F.greets fair
  have nil : Slice U8 := (alloc.vec.Vec.new U8).deref
  -- Hello
  have d₁ := fun l (hl : l ∈ u.S) => (D (u.seed l 1) (u.lasting l) (u.rnd l 1) nil).1 ⟨BitVec.ofNat _ l⟩
  have me : ∀ l ∈ u.S, (⟨BitVec.ofNat _ l⟩ : Usize).val = l := fun l hl =>
    usize_mk_val _ (by have := usize_big; have := (mem_parties.1 (mem l hl)).2; have : g.n ≤ 128 := s3; omega)
  have i₁ := fun l hl => signed_iff (G.hello l hl)
  refine join _ _ (fun c₁ => ?_) fun a l hl => (i₁ l hl).2 ((hA a).once l hl)
  replace c₁ := fun l hl => (i₁ l hl).1 (c₁ l hl)
  obtain ⟨x₁, h₁⟩ := pick_all ne fun l hl => ok_of (d₁ l hl) (by rw [me l hl]; exact (G.hello l hl).trans (if_pos (c₁ l hl)))
  simp only [Prod.mk.injEq] at h₁
  refine ⟨x₁, fun l hl => (h₁ l hl).1, ?_⟩
  obtain ⟨ls, e₁, b₁⟩ := spec_imp_exists (C (replies grp u x₁) (u.seed 0 1)).1
  replace b₁ : bytes ls.deref.val = R.lives := by
    rw [deref_val, b₁, replies, owned_all hg fun l hl => (h₁ l hl).2.1.2]; rfl
  refine ⟨ls, e₁, ?_⟩
  -- Join
  have d₂ := fun l (hl : l ∈ u.S) => (D (u.seed l 2) (u.lasting l) (u.rnd l 2) ls.deref).2.1 (x₁ l).1 (u.id l) u.sh u.τ
    fun _ => (h₁ l hl).2.2
  have j₂ := fun l hl => (show (greetedOf (x₁ l).1).join O g (identityOf (u.id l)) (shapeOf u.sh) (terms u.τ) (bytes ls.deref.val)
    (bytes (u.seed l 2).val) (bytes (u.lasting l).val) (bytes (u.rnd l 2).val) = _ from
      Eq.trans (by rw [(h₁ l hl).2.1.1, b₁]; try rfl) (G.join l hl))
  have i₂ := fun l hl => signed_iff (deref_val ls ▸ j₂ l hl)
  refine join _ _ (fun c₂ => ?_) fun a l hl => (i₂ l hl).2 ((hA a).join l hl)
  replace c₂ := fun l hl => (i₂ l hl).1 (c₂ l hl)
  have joins : R.Joins := ⟨fair, c₁, c₂⟩
  have I := F.invites joins
  obtain ⟨x₂, h₂⟩ := pick_all ne fun l hl => ok_of (d₂ l hl) ((j₂ l hl).trans (if_pos (c₂ l hl)))
  simp only [Prod.mk.injEq] at h₂
  refine ⟨x₂, fun l hl => (h₂ l hl).1, ?_⟩
  obtain ⟨c₂, e₂, b₂, o₂⟩ := ok_of ((C (replies grp u x₂) (u.seed 0 2)).2.2.1 u.sh u.τ ls.deref (by
    have : (bytes u.τ.note.val).length ≤ 255 := hh.allows.2.2
    rw [bytes_length] at this; omega)) (by rw [b₁, replies, owned_all hg fun l hl => (h₂ l hl).2.1.2]; exact I.opens)
  simp only [Prod.mk.injEq] at b₂
  have q₂ : ∀ l ∈ u.S, bytes (sentTo c₂.2 l).val = R.invite l := fun l hl => by
    rw [bytes_sentTo, b₂.2]; exact (fill_at _ (mem l hl)).trans (if_pos hl)
  refine ⟨c₂, e₂, ?_⟩
  -- Deal
  have d₃ := fun l (hl : l ∈ u.S) => (D (u.seed l 3) (u.lasting l) (u.rnd l 3) (sentTo c₂.2 l)).2.2.1 (x₂ l).1 fun _ => (h₂ l hl).2.2
  have j₃ := fun l hl => (show (joinedOf (x₂ l).1).deal O g (bytes (sentTo c₂.2 l).val) (bytes (u.seed l 3).val)
    (bytes (u.lasting l).val) (bytes (u.rnd l 3).val) = _ from
      Eq.trans (by rw [(h₂ l hl).2.1.1, q₂ l hl]; try rfl) (I.deal l hl))
  have i₃ := fun l hl => signed_iff (j₃ l hl)
  refine join _ _ (fun c₃ => ?_) fun a l hl => (i₃ l hl).2 ((hA a).sealed l hl)
  replace c₃ := fun l hl => (i₃ l hl).1 (c₃ l hl)
  obtain ⟨x₃, h₃⟩ := pick_all ne fun l hl => ok_of (d₃ l hl) ((j₃ l hl).trans (if_pos (c₃ l hl)))
  simp only [Prod.mk.injEq] at h₃
  refine ⟨x₃, fun l hl => (h₃ l hl).1, ?_⟩
  beta_reduce
  extract_lets dealt short
  have of : ∀ i ∈ u.S, dealt i = some (R.dealing i) := fun i hi => by
    simp only [dealt]; rw [(h₂ i hi).2.1.1, q₂ i hi]; exact I.of i hi
  refine join _ _ (fun c₄ => ?_) fun a i hi l hl n d hd => ?_
  swap
  · rw [of i hi] at hd
    cases hd
    rw [(h₂ l hl).2.1.1]
    exact (hA a).decaps i hi l (Run.mem_rest.2 ⟨hl, n⟩)
  have deals : R.Deals := ⟨joins, c₃, fun i hi l hl => by
    have := c₄ i hi l (Run.mem_rest.1 hl).1 (Run.mem_rest.1 hl).2 _ (of i hi)
    rwa [(h₂ l (Run.mem_rest.1 hl).1).2.1.1] at this⟩
  have K := F.checks deals
  have P := F.plans deals
  have L := F.lays fair
  have Y := F.keys deals
  have W := F.answers deals
  -- Check
  obtain ⟨⟨c₃, r₃⟩, e₃, b₃, o₃⟩ := ok_of (spec_mono ((C (replies grp u x₂) (u.seed 0 3)).2.2.2.1 c₂.1
    (among grp u.S fun l => (x₃ l).2) fun _ => o₂) fun _ => And.left)
    (by rw [owned_among hg, fill_congr fun l hl => (h₃ l hl).2.1.2, b₂.1]; exact (if_pos rfl).trans K.cuts.2.2)
  have k₃ : checkingOf c₃ = R.checking := (congrArg Prod.fst b₃).trans K.cuts.1
  have q₃ : ∀ l ∈ u.S, bytes (sentTo r₃ l).val = R.shows l := fun l hl => by
    rw [bytes_sentTo, show owned r₃.val = _ from congrArg Prod.snd b₃]; exact K.cuts.2.1 l hl
  refine ⟨(c₃, r₃), e₃, ?_⟩
  obtain ⟨x₄, h₄⟩ := pick_all ne fun l hl => ok_of ((D (u.seed l 3) (u.lasting l) (u.rnd l 3) (sentTo r₃ l)).2.2.2 (x₃ l).1
    fun _ => (h₃ l hl).2.2) (by rw [(h₃ l hl).2.1.1, q₃ l hl]; exact K.check l hl)
  simp only [Prod.mk.injEq] at h₄
  refine ⟨x₄, fun l hl => (h₄ l hl).1, ?_⟩
  have gate : ∀ {α : Type} {x : coordinator.Opened} (r : Except Fault α), coOpenedOf x = R.opened → (coOpenedOf x).gate g r = r :=
    fun r e => by rw [e]; exact if_pos rfl
  have gated : ∀ {α : Type} {x : coordinator.Opened} (r : Except Stop α), coOpenedOf x = R.opened → (coOpenedOf x).gated g r = r :=
    fun r e => by rw [e]; exact if_pos rfl
  obtain ⟨c₄, e₄, b₄, o₄⟩ := ok_of (spec_mono ((C (replies grp u x₄) (u.seed 0 4)).2.2.2.2.1 c₃ (alloc.vec.Vec.new U8).deref u.salt fun _ => o₃) fun _ => And.left)
    (by rw [gated _ (congrArg Checking.opened k₃), k₃, replies, owned_all hg fun l hl => (h₄ l hl).2.1.2]; exact K.count)
  simp only [Prod.mk.injEq] at b₄
  refine ⟨c₄, e₄, ?_⟩
  -- The deal
  obtain ⟨x₅, h₅⟩ := pick_all ne fun l hl => ok_of ((E c₄.2.deref).1 (x₄ l).1 fun _ => (h₄ l hl).2.2)
    (by rw [(h₄ l hl).2.1.1, deref_val, b₄.2]; exact K.echo l hl)
  simp only [Prod.mk.injEq] at h₅
  refine ⟨x₅, fun l hl => (h₅ l hl).1, ?_⟩
  have tags : ∀ (x : ℕ → Text) d, (∀ l ∈ u.S, bytes (x l).val = (R.links l).echo O d) → ∃ t,
      coordinator.relay grp (among grp u.S x).deref = ok t ∧ ∀ l, bytes (sentTo t l).val = R.tags d l := fun x d h => by
    obtain ⟨t, e, b⟩ := spec_imp_exists (C (among grp u.S x).deref (u.seed 0 1)).2.1
    exact ⟨t, e, fun l => by rw [bytes_sentTo, b, owned_all hg h]; rfl⟩
  obtain ⟨t₅, e₅, q₅⟩ := tags (fun l => (x₅ l).2) _ fun l hl => (h₅ l hl).2.1.2
  refine ⟨t₅, e₅, ?_⟩
  obtain ⟨x₆, h₆⟩ := pick_all ne fun l hl => ok_of ((E (sentTo t₅ l)).2.1 (x₅ l).1 fun _ => (h₅ l hl).2.2)
    (by rw [(h₅ l hl).2.1.1, q₅]; exact P.spares l hl)
  simp only [Prod.mk.injEq] at h₆
  refine ⟨x₆, fun l hl => (h₆ l hl).1, ?_⟩
  -- The plan
  obtain ⟨c₆, e₆, b₆, o₆⟩ := ok_of (spec_mono ((C (replies grp u x₆) (u.seed 0 6)).2.2.2.2.2.1 c₄.1 fun _ => o₄) fun _ => And.left)
    (by rw [gated _ (congrArg Counted.opened b₄.1), b₄.1, replies, owned_all hg fun l hl => (h₆ l hl).2.1.2]; exact P.plan)
  simp only [Prod.mk.injEq] at b₆
  refine ⟨c₆, e₆, ?_⟩
  obtain ⟨x₇, h₇⟩ := pick_all ne fun l hl => ok_of ((E c₆.2.deref).2.2.1 (x₆ l).1 fun _ => (h₆ l hl).2.2)
    (by rw [(h₆ l hl).2.1.1, deref_val, b₆.2]; exact P.echo l hl)
  simp only [Prod.mk.injEq] at h₇
  refine ⟨x₇, fun l hl => (h₇ l hl).1, ?_⟩
  obtain ⟨t₇, e₇, q₇⟩ := tags (fun l => (x₇ l).2) _ fun l hl => (h₇ l hl).2.1.2
  refine ⟨t₇, e₇, ?_⟩
  obtain ⟨x₈, h₈⟩ := pick_all ne fun l hl => ok_of ((E (sentTo t₇ l)).2.2.2.1 (x₇ l).1 fun _ => (h₇ l hl).2.2)
    (by rw [(h₇ l hl).2.1.1, q₇]; exact Y.opens l hl)
  simp only [Prod.mk.injEq] at h₈
  refine ⟨x₈, fun l hl => (h₈ l hl).1, ?_⟩
  -- The key and the card
  obtain ⟨k, e₈, b₈, o₈⟩ := ok_of (spec_mono ((C (replies grp u x₈) (u.seed 0 8)).2.2.2.2.2.2.1 c₆.1 fun _ => o₆) fun _ => And.left)
    (by rw [gated _ (congrArg (·.counted.opened) b₆.1), b₆.1, replies, owned_all hg fun l hl => (h₈ l hl).2.1.2]; exact Y.key)
  simp only [Prod.mk.injEq] at b₈
  have ko : coOpenedOf k.1.counted.opened = R.opened := congrArg (·.counted.opened) b₈.1
  refine ⟨k, e₈, ?_⟩
  have d₉ := fun l (hl : l ∈ u.S) => (E k.2.deref).2.2.2.2 (x₈ l).1 (u.id l) (u.rnd l 9) fun _ => (h₈ l hl).2.2
  have j₉ := fun l hl => (show (openedOf (x₈ l).1).vouch O g (identityOf (u.id l)) (bytes k.2.deref.val) (bytes (u.rnd l 9).val) = _ from
      Eq.trans (by rw [(h₈ l hl).2.1.1, deref_val, b₈.2]; try rfl) (Y.vouch l hl))
  have i₉ := fun l hl => signed_iff (deref_val k.2 ▸ j₉ l hl)
  refine join _ _ (fun c₉ => ?_) fun a l hl => (i₉ l hl).2 ((hA a).vouch l hl)
  replace c₉ := fun l hl => (i₉ l hl).1 (c₉ l hl)
  have vouches : R.Vouches := ⟨deals, c₉⟩
  have V := F.cards vouches
  obtain ⟨x₉, h₉⟩ := pick_all ne fun l hl => ok_of (d₉ l hl) ((j₉ l hl).trans (if_pos (c₉ l hl)))
  simp only [Prod.mk.injEq] at h₉
  refine ⟨x₉, fun l hl => (h₉ l hl).1, ?_⟩
  obtain ⟨c, e₉, b₉, -⟩ := ok_of ((C (replies grp u x₉) (u.seed 0 9)).2.2.2.2.2.2.2 k.1 fun _ => o₈)
    (by rw [gate _ ko, b₈.1, replies, owned_all hg fun l hl => (h₉ l hl).2.1.2]; exact V.card)
  obtain ⟨carded, ec, bc, oc⟩ := ok_of ((cards O g).1 grp U c.deref (by rw [← bytes_length, deref_val, b₉]; exact V.check.2))
    (by rw [deref_val, b₉]; exact V.check.1)
  simp only [Prod.mk.injEq] at bc
  refine ⟨c, e₉, carded, ec, join _ _ (fun ready => ?_) fun a l hl => by
    rw [(now a).1]; exact ready_fresh U fair L (h₉ l hl).2.2 (h₉ l hl).2.1.1 (now a).2⟩
  have near := fun l hl => ready_near U fair L (h₉ l hl).2.2 (h₉ l hl).2.1.1 (ready l hl)
  have Z := F.again deals
  -- Signing
  have B := combines O g grp U k.1 fun _ => o₈
  have N := signing O g grp U
  obtain ⟨a, ea, ba, oa⟩ := ok_of (B.1 u.v u.ctx u.M hh.M) (by rw [gate _ ko, b₈.1]; exact W.request)
  replace ba := Prod.mk.inj ba
  refine ⟨a, ea, ?_⟩
  have does : ∀ {p : Step Bytes} {x : signer.Signer} {r : Result (core.result.Result Text range_keys.Abort × signer.Signer)} {m},
      r ⦃ v y => Does g p x v y ⦄ → (p (signerOf x)).1 = .ok m → ∃ v : Text × signer.Signer, r = ok (.Ok v.1, v.2) ∧
        bytes v.1.val = m ∧ signerOf v.2 = (p (signerOf x)).2 ∧ Own g v.2.session.group (SignerGood g v.2) := fun h hm => by
    obtain ⟨⟨v, y⟩, e, h1, h2, h3⟩ := spec_imp_exists h
    cases v with
    | Ok v => exact ⟨(v, y), e, Except.ok.inj (h1.1.symm.trans hm), h2, h3⟩
    | Err j => cases hm.symm.trans h1
  have p₁ : ∀ l ∈ u.S, echo O g (bytes a.2.deref.val) u.v.val (bytes u.ctx.val) (bytes u.M.val) (signerOf (u.later l (x₉ l).1)) =
      (.ok ((R.links l).echo O R.requestDig), R.staged .Echoed l (signerOf (u.later l (x₉ l).1))) :=
    fun l hl => by rw [deref_val, ba.2]; exact Z.echo l hl _ (near l hl).1
  obtain ⟨y₁, g₁⟩ := pick_all ne fun l hl => does ((N (u.later l (x₉ l).1) fun _ => (near l hl).2).1 a.2.deref u.ctx u.M u.v hh.M)
    (congrArg Prod.fst (p₁ l hl))
  refine ⟨fun l => (y₁ l).1, fun l => (y₁ l).2, fun l hl => (g₁ l hl).1, ?_⟩
  obtain ⟨t, et, qt⟩ := tags (fun l => (y₁ l).1) _ fun l hl => (g₁ l hl).2.1
  refine ⟨t, et, ?_⟩
  obtain ⟨q₁, hq₁⟩ := indexed (u := u) U.wide (rest := fun l => bytes (sentTo t l).val) fun l hl => by
    have := G.hold R.requestDig l hl
    rw [qt]
    unfold Links.hold at this
    split at this
    · cases this
    · rename_i n; rw [not_not.1 n]; have : R.g.n ≤ 128 := s3; omega
  refine ⟨q₁, hq₁, ?_⟩
  have p₂ : ∀ l ∈ u.S, «open» O g (bytes (q₁ l).val) (signerOf (y₁ l).2) =
      (.ok (pack (R.opening R.places l)), R.staged .Held l (signerOf (u.later l (x₉ l).1))) := fun l hl => by
    rw [(g₁ l hl).2.2.1, p₁ l hl, hq₁ l hl, qt]; exact Z.opens l hl _ (near l hl).1
  obtain ⟨y₂, g₂⟩ := pick_all ne fun l hl => does ((N (y₁ l).2 (g₁ l hl).2.2.2).2.1 (q₁ l)) (congrArg Prod.fst (p₂ l hl))
  refine ⟨fun l => (y₂ l).1, fun l => (y₂ l).2, fun l hl => (g₂ l hl).1, ?_⟩
  obtain ⟨⟨r, b⟩, eb, b1, b2, b3⟩ := spec_imp_exists (B.2.1 a.1 (among grp u.S fun l => (y₂ l).1).deref (u.seed 0 11) oa).1
  have asks : (keyOf k.1).open O g (attemptOf g.b a.1) (owned (among grp u.S fun l => (y₂ l).1).deref.val) (bytes (u.seed 0 11).val) =
      (.ok (R.ops R.places), R.asked) := by
    rw [owned_all hg fun l hl => (g₂ l hl).2.1, b₈.1, show attemptOf g.b a.1 = R.attempt from ba.1]; exact W.asks _
  rw [gate _ ko, asks] at b1
  rw [ko, if_pos (show R.opened.group = g.mark from rfl), asks] at b2
  obtain ⟨ops, rfl, bo⟩ : ∃ ops, r = .Ok ops ∧ bytes ops.val = R.ops R.places := by
    cases r with
    | Ok v => exact ⟨v, rfl, (Except.ok.inj b1.1).symm⟩
    | Err j => cases b1
  refine ⟨(.Ok ops, b), eb, ops, rfl, ?_⟩
  obtain ⟨q₂', hq₂⟩ := indexed (u := u) U.wide (rest := fun _ => 1 :: bytes ops.val) fun l hl => by
    have := (group_sizes hg.ok).2.2.2.2.1
    rw [List.length_cons, bo, ((F.gathers deals).ops _ L.nonce.1).1]
    show 51 * (g.f + 1) + 1 ≤ _; omega
  refine ⟨q₂', hq₂, ?_⟩
  have held : ∀ l ∈ u.S, signerOf (y₂ l).2 = R.staged .Held l (signerOf (u.later l (x₉ l).1)) := fun l hl => by rw [(g₂ l hl).2.2.1, p₂ l hl]
  obtain ⟨y₃, g₃⟩ := pick_all ne fun l hl => does ((N (y₂ l).2 (g₂ l hl).2.2.2).2.2.1 (q₂' l))
    (by rw [held l hl, hq₂ l hl, bo]; exact Z.answer l hl _ (near l hl).1)
  refine ⟨fun l => (y₃ l).1, fun l => (y₃ l).2, fun l hl => (g₃ l hl).1, ?_⟩
  beta_reduce
  extract_lets keys nonce
  have sh : ∀ e : ℕ × ℕ, e.1 ∈ R.S → e.2 < R.sh.lots R.g → short e = (R.lot e.1 e.2).x := fun e h1 h2 => by
    simp only [short, of _ h1, Option.bind_some, I.lots _ h1, List.getElem?_map, List.getElem?_range h2, Option.map_some,
      Option.getD_some]
  have nn : nonce = R.places.map fun e => (R.lot e.1 e.2).x := by
    simp only [nonce, b₈.1]
    exact List.map_congr_left fun e he => sh e (L.nonce.1.2 e he).1 (L.nonce.1.2 e he).2
  refine fin _ vouches ⟨⟨b₈.1, o₈⟩, ⟨b2, b3⟩, ⟨bc.1, bc.2, oc⟩, fun l hl => (congrArg (·.nonces[R.v]!.share) (held l hl)).trans
    (Z.share l _ (near l hl).1), fun l hl => (g₃ l hl).2.1, ?_, congrArg List.sum nn, ?_, congrArg (·.named) b₆.1⟩
  · have pm : (planOf c₆.1.plan).makers = R.makers := congrArg (·.plan.makers) b₆.1
    have dl : bytes c₄.1.deal.val = R.deal := congrArg (·.deal) b₄.1
    have kp : R.keyPlaces = R.makers.map fun i => (i, R.keyLot i) := by
      rw [Run.keyPlaces, List.zip_map_right, List.zip_eq_zipWith, List.zipWith_self, List.map_map]; rfl
    show keys.sum = R.total R.keyPlaces
    simp only [keys, pm, dl]
    rw [Run.total, kp, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    have := L.key.1.2 (i, R.keyLot i) (kp ▸ List.mem_map_of_mem hi)
    exact sh _ this.1 this.2
  · show (nonce.map _).sum = R.w
    rw [nn]; exact congrArg List.sum (List.map_map ..)

end Refine.RangeKeys.Honest
