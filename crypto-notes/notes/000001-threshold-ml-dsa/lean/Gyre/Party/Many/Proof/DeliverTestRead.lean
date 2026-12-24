import Gyre.Party.Many.Proof.DeliverTestBytes
import Gyre.Party.Bridge.Proof.DeliverTestRead
/-! # A well formed test, read by the member on bytes and by its typed process -/
noncomputable section
namespace Gyre.Party.Many.Test
open Gyre.Party.Bridge (Width wd su digestOf digestBytes bytesOf keyOf Sizes length_digestBytes keysAt mat)
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Records.Typed (In Head Parcel roll numbers ordered coefficients lines everyone mem_ordered numbers_length roll_length roll_mem)
open Gyre.Party.Bridge.Test (digest_bytes length_cut cut_zero cut_take getD_idxOf mapM_ite)
variable {p : Setup} {κ : Fixed} {K : ℕ} {H : Bytes → Out} {E : Rho → Mat} {O : Oracles} {x : Member}

/-! ## The typed test, written out -/
section Typed
variable (gt : (x : In p (primitives p κ K)) → x.Out) (E) (dk : Bytes) (t : Records.Typed.Proc p (primitives p κ K))
  (B : Records.Typed.Batch p (primitives p κ K)) (D : Finset (Party p)) (h : Party p → Option (Head p))
  (u : Party p → Option (Parcel (primitives p κ K))) (a : Party p → Option ((primitives p κ K).kem.CT × Key))
abbrev com : Reshare.Committee p := t.duty.who.com
abbrev rows : ℕ := t.duty.rows B.M
abbrev names : Members p := Records.Typed.listed B.M
/-- The keys that a process opens, where dk is the seed of its link key. -/
def keysOf (i : Party p) : Option Key := (u i).elim none fun v =>
  let e := if i ∈ t.objected then (a i).getD (v.ct, v.c) else (v.ct, v.c)
  let spare : Bool := (t.party, i) ∈ B.objections ∨ (i ∈ t.objected ∧ (a i).isSome)
  keyIn gt spare (if spare then (show Bytes from t.spare.2) else dk) B.sid (num (com t) i) (num (com t) t.party) e.1 e.2 v.kappa
def lateOf : Finset (Party p) :=
  {i | keysOf gt dk t B u a i = none ∧ (u i).isSome ∧ (t.party, i) ∉ B.objections ∧ ¬ (i ∈ t.objected ∧ (a i).isSome)}
def pointsOf (i : Party p) : Rows p Fq := match keysOf gt dk t B u a i, u i with
  | some k, some v => Keyed.spread (rows t B) (gt (.stream k B.sid (num (com t) i) (num (com t) t.party))) + Keyed.Typed.embed (rows t B) v.item
  | _, _ => if i = t.party then t.mine else 0
def matrixOf : Option Digest := match t.duty.job with | .keygen _ => none | _ => some (gt (.hash (.matrix (mat E t.duty.key.1 t.duty.key.2.1))))
/-- The public part of the test holds. -/
def Opens : Prop := t.party ∈ D ∧ (com t).T ≤ #D ∧ u t.party = none ∧ ∀ i, (h i).elim (i ∉ D ∧ u i = none) fun k =>
  i ∈ D ∧ (names B i).isSome ∧ (∀ e, (com t).f < e.val → k.sums e = 0) ∧ k.digests.length = (roll (com t) (names B)).length ∧
    (i = t.party ∨ ∃ a ∈ u i, a.item.length = (if t.party ∈ Records.seeded (com t) (names B) i then 0 else rows t B + 16) ∧
      k.digests[(roll (com t) (names B)).idxOf t.party]? = some (gt (.hash (.parcel (u i)))))
/-- The points from dealer i give the sum in the header k. -/
def Sums (i : Party p) (k : Head p) (v : Rows p Fq) : Prop := ∑ e, (com t).point t.party ^ e.val • coefficients (com t) (names B) i k.sums e =
  Engine.total (gt (.coin (gt (.hash (.gamma B.sid (num (com t) i) k.digests))))) v
def Passes : Prop := ∀ i ∈ D, ((keysOf gt dk t B u a i).isSome ∨ i = t.party) ∧ ∀ k ∈ h i, Sums gt t B i k (pointsOf gt dk t B u a i)
def firstOf : Digest := gt (.hash (.first B.sid (numbers (com t) D) (lines (com t) h (matrixOf E gt t))))
end Typed

/-! ## The test on bytes -/
variable {gt : (x : In p (primitives p κ K)) → x.Out} {dk : Bytes} {t : Records.Typed.Proc p (primitives p κ K)} {B : Records.Typed.Batch p (primitives p κ K)}
theorem keysOf_eq {u a i v} (hu : u i = some v) {sp : Bool} (hs : sp ↔ (t.party, i) ∈ B.objections ∨ (i ∈ t.objected ∧ (a i).isSome)) {e}
    (he : (if i ∈ t.objected then (a i).getD (v.ct, v.c) else (v.ct, v.c)) = e) : keysOf gt dk t B u a i =
      keyIn gt sp (if sp then (show Bytes from t.spare.2) else dk) B.sid (num (com t) i) (num (com t) t.party) e.1 e.2 v.kappa := by
  rw [keysOf, hu, Option.elim_some, ← he, show sp = decide _ from Bool.eq_iff_iff.2 (hs.trans decide_eq_true_iff.symm)]; rfl
theorem range_numbers {c : Reshare.Committee p} {G : Finset (Party p)} (nd : (numbers c G).Nodup) :
    List.range #G = (ordered c G).map fun i => (numbers c G).idxOf (num c i) :=
  List.ext_getElem (by rw [List.length_range, List.length_map, ← numbers_length c, Records.Typed.numbers_eq, List.length_map]) fun k h h' => by
    have hk : k < (numbers c G).length := by simpa [numbers_length] using h
    rw [List.getElem_range, List.getElem_map]
    exact (nd.idxOf_getElem k hk).symm.trans (congrArg (List.idxOf · _) (List.getElem_map _))
variable (x) (c : Reshare.Committee p) (D : List ℕ) (b : Bytes)
def hd (i : ℕ) : Bytes := (x.signedHeader D b (D.idxOf i)).take x.batch.headerLen
def pb (i : ℕ) : Bytes := x.parcel D b (D.idxOf i)
def headsOf (i : Party p) : Option (Head p) := if num c i ∈ D then some (headOf x.batch (hd x D b (num c i))) else none
def parcelsOf (κ : Fixed) (K : ℕ) (i : Party p) : Option (Parcel (primitives p κ K)) :=
  if num c i ∈ D ∧ num c i ≠ x.me then some (parcelIn κ K x.batch (num c i) x.me (pb x D b (num c i))) else none
def sigsOf (κ : Fixed) (K : ℕ) : Records.Sigs p (primitives p κ K) := fun i =>
  if num c i ∈ D then some (show (primitives p κ K).sig.Sig from (x.signedHeader D b (D.idxOf (num c i))).drop x.batch.headerLen) else none
variable {x c}
theorem testOf_eq {y : Shade p} (e₁ : y.batch = x.batch) (e₂ : y.me = x.me) (e₃ : y.com = c) :
    testOf κ K y D b = (setOf c D, headsOf x c D b, parcelsOf x c D b κ K, sigsOf x c D b κ K) := by simp only [testOf, e₁, e₂, e₃]; rfl
variable (gt O dk t B x) in
/-- A member that waits for its test, and a test that is well formed. -/
structure Ready (header : Bytes) (own : List Fq) (req : Request) : Prop where
  reads : Reads O gt
  sizes : Sizes κ
  ok : (com t).Ok
  seats : (∀ i ∈ (com t).members, num (com t) i < 256) ∧ ∀ i ∉ (com t).members, num (com t) i = 0
  bounds : x.task.who.T = (com t).T ∧ x.task.who.f = (com t).f ∧ 1 ≤ (com t).f
  me : x.me = num (com t) t.party
  sid : x.batch.sid = digestBytes B.sid
  listed : x.batch.listed = (roll (com t) (names B)).map (num (com t))
  inside : ∀ i, (names B i).isSome → i ∈ (com t).members
  objections : ∀ i ∈ (com t).members, (x.me, num (com t) i) ∈ x.batch.objections ↔ (t.party, i) ∈ B.objections
  size : x.batch.f = (com t).f ∧ x.batch.len = rows t B + 16 ∧ (∃ m, x.task.rows m = rows t B) ∧ rows t B ≤ p.rows
  seeds : x.spareSeed = t.spare.2 ∧ x.spareSeed.length = 64 ∧ O.linkKemSeed x.link = dk ∧ dk.length = 64
  head₀ : ∃ h u, t.own = some (h, u) ∧ header = h.lines (com t) ∧ h.digests.length = x.batch.listed.length ∧
    (∀ e, (com t).f < e.val → h.sums e = 0) ∧ Sums gt t B t.party h t.mine
  mine : Keyed.Typed.embed (rows t B) own = t.mine
  job : t.duty.job = typedJob x.task ∧ x.task.wide = wd ∧ x.s1 = t.s1
  key : (x.task.sharing.isSome ↔ x.task.kind ≠ .keygen) ∧ ∀ s ∈ x.task.sharing, s.rho = t.duty.key.1 ∧ s.t = t.duty.key.2.1
  next : x.task.kind = .reshare → ∃ c ∈ x.task.target, (everyone t.duty.next.com).map (num t.duty.next.com) = c.all ∧ t.duty.next.com.f = c.f
  formed : x.wellFormed O header b = some (D, req)
  short : b.length < 2 ^ 62
namespace Ready
variable {D b} {header : Bytes} {own : List Fq} {req : Request} (A : Ready O x gt dk t B D b header own req) {i : Party p}
include A
theorem parsed : parties b 0 x.batch.listed = some D ∧ request b (x.parcelAt D D.length) D x.batch.f = some req ∧ (com t).T ≤ D.length ∧ x.me ∈ D ∧
    (x.task.kind = .sign → x.task.fit ((x.batch.len - 16) * (D.length - x.batch.f)) ≠ 0) ∧ ∀ i ∈ D,
      (if i = x.me then hd x D b i = header else x.batch.Fits O i x.me (hd x D b i) (pb x D b i)) ∧
      x.task.who.signed O i "gyre/header" (x.batch.named O 14 i (hd x D b i)) ((x.signedHeader D b (D.idxOf i)).drop x.batch.headerLen) := by
  obtain ⟨D', h₁, e⟩ := Option.bind_eq_some_iff.1 A.formed
  obtain ⟨req', h₂, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨k₁, k₂, k₃, k₄⟩, e⟩ := Option.ite_none_right_eq_some.1 e
  cases e
  refine ⟨h₁, h₂, A.bounds.1 ▸ k₁, k₂, k₃, fun i hi => ?_⟩
  have := k₄ _ (List.idxOf_lt_length_of_mem hi)
  dsimp only at this
  rwa [getD_idxOf hi] at this
theorem member (hi : num (com t) i ∈ D) : i ∈ (com t).members := by_contra fun n => by
  have := ((parties_some A.parsed.1).2.2.2.2 _ hi).1
  rw [A.seats.2 i n] at this; cases this
theorem mem : i ∈ setOf (com t) D ↔ num (com t) i ∈ D := mem_setOf.trans (and_iff_right_of_imp A.member)
theorem mine_in : num (com t) t.party ∈ D := A.me ▸ A.parsed.2.2.2.1
theorem small (hi : num (com t) i ∈ D) : num (com t) i < 256 := A.seats.1 i (A.member hi)
theorem ne (hi : num (com t) i ∈ D) (ne : i ≠ t.party) : num (com t) i ≠ num (com t) t.party :=
  mt (num_iff A.ok (A.member hi) (A.member A.mine_in)).1 ne
theorem set : numbers (com t) (setOf (com t) D) = D ∧ ∀ i ∈ setOf (com t) D, (names B i).isSome := by
  obtain ⟨a₁, a₂⟩ := parties_numbers A.ok (D := {i | (names B i).isSome}) (fun i hi => A.inside i (mem_filter.1 hi).2)
    (Deal.roll_num .. ▸ A.listed ▸ A.parsed.1)
  exact ⟨a₁, fun i hi => (mem_filter.1 (a₂ hi)).2⟩
theorem card : D.length = #(setOf (com t) D) := by rw [← numbers_length (com t), A.set.1]
theorem nodup : D.Nodup := (parties_some A.parsed.1).2.2.2.1.imp ne_of_lt
theorem onto {a} (ha : a ∈ D) : ∃ i, num (com t) i = a := (Records.Typed.mem_numbers.1 (A.set.1.symm ▸ ha)).imp fun _ q => q.2
theorem many : (com t).T ≤ #{i | (names B i).isSome} ∧ (com t).f + 2 ≤ #{i | (names B i).isSome} := by
  have := card_le_card (s := setOf (com t) D) (t := {i | (names B i).isSome}) fun i hi => mem_filter.2 ⟨mem_univ _, A.set.2 i hi⟩
  have := A.parsed.2.2.1; have := A.card; have := A.ok.2.1; have := A.bounds.2.2
  omega
theorem few : x.batch.listed.length < 256 := by
  have : x.batch.listed ⊆ upTo 255 := fun a ha => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (A.listed ▸ ha)
    have hj := A.inside j (roll_mem.1 hj)
    exact mem_upTo.2 ⟨Records.Typed.num_pos A.ok hj, Nat.le_of_lt_succ (A.seats.1 j hj)⟩
  have := (List.subperm_of_subset (A.listed ▸ (Deal.roll_rises A.ok A.inside).imp ne_of_lt) this).length_le
  simp only [upTo, List.length_range'] at this; omega
theorem head {i} (hi : i ∈ D) : (hd x D b i).length = x.batch.headerLen ∧
    (unpack (hd x D b i) (64 * x.batch.listed.length) (16 * (x.batch.f + 1))).isSome := by
  have := (A.parsed.2.2.2.2.2 i hi).1
  split_ifs at this
  · obtain ⟨h, _, -, e, len, -⟩ := A.head₀
    rw [this, e]; exact head_parses A.size.1 A.ok.2.2.2.1 len
  · exact ⟨this.1, this.2.1⟩
theorem bytes {i} (hi : i ∈ D) : (headOf (p := p) x.batch (hd x D b i)).lines (com t) = hd x D b i :=
  (bytes_head A.size.1 A.ok.2.2.2.1 (A.head hi).1 (A.head hi).2).2
theorem zero (h : Bytes) (e : Fin (p.f + 1)) (he : (com t).f < e.val) : (headOf (p := p) x.batch h).sums e = 0 := head_zero h e (A.size.1 ▸ he)
theorem fits (hi : num (com t) i ∈ D) (ne : i ≠ t.party) :
    x.batch.Fits O (num (com t) i) (num (com t) t.party) (hd x D b (num (com t) i)) (pb x D b (num (com t) i)) := by
  have := (A.parsed.2.2.2.2.2 _ hi).1
  rwa [A.me, if_neg (A.ne hi ne)] at this
theorem parcel (hi : num (com t) i ∈ D) (ne : i ≠ t.party) :
    parcelsOf x (com t) D b κ K i = some (parcelIn κ K x.batch (num (com t) i) (num (com t) t.party) (pb x D b (num (com t) i))) := by
  rw [parcelsOf, A.me, if_pos ⟨hi, A.ne hi ne⟩]
theorem no_parcel (h : num (com t) i ∉ D ∨ i = t.party) : parcelsOf x (com t) D b κ K i = none :=
  if_neg fun q => h.elim (· q.1) fun e => q.2 (e ▸ A.me.symm)
theorem long (hi : num (com t) i ∈ D) (ne : i ≠ t.party) : parcelHead ≤ (pb x D b (num (com t) i)).length :=
  (bytes_parcel (p := p) (κ := κ) (K := K) (A.ne hi ne) (A.fits hi ne).2.2.1 (A.fits hi ne).2.2.2.2).2.1
theorem own_head : headsOf x (com t) D b t.party = t.own.map (·.1) := by
  obtain ⟨h, _, e₁, e₂, -, z, -⟩ := A.head₀
  have := (A.parsed.2.2.2.2.2 _ A.mine_in).1
  rw [if_pos A.me.symm] at this
  rw [headsOf, if_pos A.mine_in, e₁]
  exact congrArg some (Records.Typed.head_inj (A.zero _) z ((A.bytes A.mine_in).trans (this.trans e₂)))
theorem signs (hi : num (com t) i ∈ D) : x.task.who.signed O (num (com t) i) "gyre/header" (digestBytes (gt (.hash (.head B.sid (num (com t) i)
    ((headOf (p := p) x.batch (hd x D b (num (com t) i))).lines (com t)))))) ((x.signedHeader D b (D.idxOf (num (com t) i))).drop x.batch.headerLen) := by
  have len : (hd x D b (num (com t) i)).length ≤ b.length := by simp only [hd, Member.signedHeader, cut, List.length_take, List.length_drop]; omega
  rw [A.bytes hi, ← named_head A.reads A.sid (A.small hi) _ (len.trans_lt A.short)]
  exact (A.parsed.2.2.2.2.2 _ hi).2
theorem opens : Opens gt t B (setOf (com t) D) (headsOf x (com t) D b) (parcelsOf x (com t) D b κ K) := by
  refine ⟨A.mem.2 A.mine_in, A.card ▸ A.parsed.2.2.1, A.no_parcel (.inr rfl), fun i => ?_⟩
  unfold headsOf
  by_cases hi : num (com t) i ∈ D
  swap
  · rw [if_neg hi]; exact ⟨mt A.mem.1 hi, A.no_parcel (.inl hi)⟩
  rw [if_pos hi]
  have mem := A.set.2 i (A.mem.2 hi)
  refine ⟨A.mem.2 hi, mem, A.zero _, by simp [headOf, A.listed], (eq_or_ne i t.party).imp id fun ne => ⟨_, A.parcel hi ne, ?_, ?_⟩⟩
  · rw [(bytes_parcel (p := p) (κ := κ) (K := K) (A.ne hi ne) (A.fits hi ne).2.2.1 (A.fits hi ne).2.2.2.2).2.2, A.size.2.1]
    exact if_congr (Deal.seeded_iff A.ok A.inside A.listed A.size.1 mem A.many.2 (A.member A.mine_in)) rfl rfl
  · obtain ⟨-, -, f₃, f₄, f₅⟩ := A.fits hi ne
    obtain ⟨e, big, -⟩ := bytes_parcel (p := p) (κ := κ) (K := K) (A.ne hi ne) f₃ f₅
    have len : (pb x D b (num (com t) i)).length ≤ b.length := by simp only [pb, Member.parcel, cut, List.length_take, List.length_drop]; omega
    have idx : (roll (com t) (names B)).idxOf t.party = x.batch.listed.idxOf (num (com t) t.party) := by
      rw [A.listed]; exact (Deal.idx_num A.ok (fun j hj => A.inside j (roll_mem.1 hj)) (A.member A.mine_in)).symm
    have lt : x.batch.listed.idxOf (num (com t) t.party) < x.batch.listed.length :=
      List.idxOf_lt_length_of_mem ((parties_some A.parsed.1).2.2.2.2 _ A.mine_in).2.2
    rw [A.parcel hi ne, idx, headOf, List.getElem?_map, List.getElem?_range lt, Option.map_some, ← f₄]
    refine congrArg some (Eq.trans (congrArg digestOf ?_) (digest_bytes _))
    refine ((congrArg _ e.symm).trans (A.reads.digest rfl ?_ (by rw [show List.length _ = _ from congrArg _ e]; have := A.short; omega)))
    exact (List.length_take.trans (min_eq_left (le_trans (by norm_num [kemBytes, parcelHead]) big)))
/-- The first view. -/
theorem first : x.task.firstView O E x.batch D.length b = digestBytes (firstOf E gt t B (setOf (com t) D) (headsOf x (com t) D b)) := by
  obtain ⟨e₁, l₁, few, -, all⟩ := parties_some A.parsed.1
  have hs : heads b (1 + D.length) D.length x.batch.headerLen (x.batch.headerLen + sigBytes) =
      ((ordered (com t) (setOf (com t) D)).map fun i => ((headsOf x (com t) D b i).map (Head.lines (com t))).getD []).flatten := by
    rw [heads, List.flatMap_def]
    conv_lhs => rw [A.card, range_numbers (c := com t) (by rw [A.set.1]; exact A.nodup), A.set.1, List.map_map, ← A.card]
    refine congrArg _ (List.map_congr_left fun i hi => ?_)
    have hi := A.mem.1 (mem_ordered.1 hi)
    rw [headsOf, if_pos hi, Option.map_some, Option.getD_some, A.bytes hi, hd, Member.signedHeader]
    simp only [Function.comp_apply, cut, List.take_take]
    rw [min_eq_left (by omega)]
  have m : (x.task.sharing.elim [] fun s => O.digest 8 (pack (mat E s.rho s.t))) = (matrixOf E gt t).elim [] digestBytes := by
    obtain ⟨k₁, k₂⟩ := A.key
    rw [matrixOf, A.job.1, typedJob]
    rcases hs : x.task.sharing with _ | s
    · cases x.task.kind <;> rfl
    · have k := k₁.1 (by rw [hs]; rfl)
      have : O.digest 8 (pack (mat E s.rho s.t)) = digestBytes (gt (.hash (.matrix (mat E s.rho s.t)))) := A.reads.digest rfl trivial (by
        simp only [pack_length, packedLen, mat, List.length_append, List.length_ofFn, List.length_flatten, List.map_ofFn, List.sum_ofFn,
          Function.comp_def, Vector.length_toList, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        norm_num)
      rw [← (k₂ s hs).1, ← (k₂ s hs).2]
      cases e : x.task.kind <;> first | exact absurd e k | exact this
  have size : ((matrixOf E gt t).elim [] digestBytes).length ≤ 64 := by cases matrixOf E gt t <;> simp
  have hl : (heads b (1 + D.length) D.length x.batch.headerLen (x.batch.headerLen + sigBytes)).length ≤ 256 * 2 ^ 15 := by
    have : x.batch.headerLen ≤ 2 ^ 15 := by
      have := A.few; have := A.ok.2.1; have := A.parsed.2.2.1
      simp only [Batch.headerLen, packedLen, A.size.1]; omega
    rw [heads, List.length_flatMap]
    refine (List.sum_le_card_nsmul _ (2 ^ 15) fun n hn => ?_).trans (by simp; omega)
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hn
    exact (List.length_take_le _ _).trans this
  rw [Task.firstView, A.sid, firstOf, A.set.1]
  refine (congrArg (fun u => O.view _ 2 (_ ++ u)) m).trans (A.reads.view ?_ ⟨few, fun a ha => (all a ha).2.1⟩ ?_)
  · simp only [raw]
    rw [Records.Typed.lines_eq (D := setOf (com t) D) fun i => by unfold headsOf; split_ifs with q <;> simp [A.mem, q], ← cut_zero, e₁, hs, putParties]
    simp only [List.cons_append, List.append_assoc]
  · simp only [List.length_append, List.length_cons, length_digestBytes, List.length_take]; omega
/-- A key that a process accepts has the name in its parcel. -/
theorem key_name {a k} (h : keysOf gt dk t B (parcelsOf x (com t) D b κ K) a i = some k) : num (com t) i ∈ D ∧ i ≠ t.party ∧
    gt (.kappa k B.sid (num (com t) i) (num (com t) t.party)) = digestOf (cut (pb x D b (num (com t) i)) sealBytes 64) := by
  by_cases q : num (com t) i ∈ D ∧ i ≠ t.party
  · rw [keysOf, A.parcel q.1 q.2, Option.elim_some] at h
    obtain ⟨e, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h; exact ⟨q.1, q.2, e⟩
  · rw [keysOf, A.no_parcel (by tauto)] at h; cases h
/-- The key of a dealer to whom the process has not objected. -/
theorem key_at {a} (hi : num (com t) i ∈ D) (ne : i ≠ t.party) (h : i ∉ t.objected) :
    (keysAt O x D b).getD (D.idxOf (num (com t) i)) none = (keysOf gt dk t B (parcelsOf x (com t) D b κ K) a i).map bytesOf := by
  have lt := List.idxOf_lt_length_of_mem hi
  have big := A.long hi ne
  rw [keysAt, List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_mapIdx, List.getElem_idxOf, keysOf_eq (A.parcel hi ne)
      (sp := (x.me, num (com t) i) ∈ x.batch.objections) (by simp [h, A.objections i (A.member hi)]) (if_neg h), A.seeds.2.2.1, A.me, if_neg (A.ne hi ne), show x.parcel D b (D.idxOf (num (com t) i)) = pb x D b (num (com t) i) from rfl,
    unseal_eq A.reads A.sid (A.small hi) (A.small A.mine_in) A.sizes _ _ (by split_ifs; exacts [A.seeds.2.1, A.seeds.2.2.2])
      (List.length_take.trans (min_eq_left (le_trans (by norm_num [sealBytes, parcelHead]) big)))
      (length_cut (by simpa [sealBytes, parcelHead] using big)), List.take_take, cut_take (m := sealBytes) le_rfl, min_eq_left (by decide)]
  simp only [A.seeds.1, decide_eq_true_eq]
  rfl
/-- The key of a dealer that has answered an objection. -/
theorem key_new {a : Party p → Option ((primitives p κ K).kem.CT × Key)} (hi : num (com t) i ∈ D) (ne : i ≠ t.party) (h : i ∈ t.objected) {s : Bytes}
    (len : s.length = sealBytes) (ha : a i = some (s.take kemBytes, keyOf (cut s kemBytes 32))) :
    x.batch.unseal O true (num (com t) i) x.me x.spareSeed s (cut (x.parcel D b (D.idxOf (num (com t) i))) sealBytes 64) =
      (keysOf gt dk t B (parcelsOf x (com t) D b κ K) a i).map bytesOf := by
  rw [keysOf_eq (A.parcel hi ne) (sp := true) (iff_of_true rfl (.inr ⟨h, by rw [ha]; rfl⟩)) ((if_pos h).trans (congrArg (Option.getD · _) ha)), A.me,
    show x.parcel D b (D.idxOf (num (com t) i)) = pb x D b (num (com t) i) from rfl,
    unseal_eq A.reads A.sid (A.small hi) (A.small A.mine_in) A.sizes _ _ A.seeds.2.1 len (length_cut (i := sealBytes) (n := 64) (A.long hi ne)), A.seeds.1]
  rfl
/-- With the keys of the typed process, the member begins the program of the typed process, or stops if it halts. -/
theorem program {a} {got : List Bytes} {failed : Bool}
    (hg : ∀ i, num (com t) i ∈ D → i ≠ t.party →
      got.getD (D.idxOf (num (com t) i)) [] = (keysOf gt dk t B (parcelsOf x (com t) D b κ K) a i).elim (zeros 32) bytesOf)
    (hf : failed ↔ ∃ i, num (com t) i ∈ D ∧ i ≠ t.party ∧ keysOf gt dk t B (parcelsOf x (com t) D b κ K) a i = none) :
    (((List.range D.length).mapM fun k => if D.getD k 0 = x.me then some own else x.batch.receive O (D.getD k 0) x.me
        ((x.signedHeader D b k).take x.batch.headerLen) (x.parcel D b k) (got.getD k [])).elim .stop fun u => if failed then .stop else
        x.task.program H E ((x.batch.len - 16) * (D.length - x.batch.f)) x.s1 (tape D u x.batch.f)) =
      if Passes gt dk t B (setOf (com t) D) (headsOf x (com t) D b) (parcelsOf x (com t) D b κ K) a then relay (laid t.duty)
        (Reshare.program su H E (rows t B * (#(setOf (com t) D) - (com t).f)) t.s1
          (Reshare.tape (com t) (setOf (com t) D) (pointsOf gt dk t B (parcelsOf x (com t) D b κ K) a)) t.duty.kind) else .stop := by
  cases failed
  swap
  · obtain ⟨i, hi, ne, e⟩ := hf.1 rfl
    rw [if_neg fun q : Passes gt dk t B (setOf (com t) D) (headsOf x (com t) D b) (parcelsOf x (com t) D b κ K) a => by
      simpa [e, ne] using (q i (A.mem.2 hi)).1]
    generalize List.mapM (m := Option) _ _ = o
    cases o <;> rfl
  have keys (i) (hi : num (com t) i ∈ D) (ne : i ≠ t.party) : ∃ k, keysOf gt dk t B (parcelsOf x (com t) D b κ K) a i = some k :=
    Option.ne_none_iff_exists'.1 fun e => absurd (hf.2 ⟨i, hi, ne, e⟩) nofun
  obtain ⟨s₁, s₂, ⟨m, s₃⟩, s₄⟩ := A.size
  let C (i : Party p) : Prop := Sums gt t B i (headOf x.batch (hd x D b (num (com t) i))) (pointsOf gt dk t B (parcelsOf x (com t) D b κ K) a i)
  have one (i : Party p) : ∃ u : List Fq, num (com t) i ∈ D → embed (rows t B) u = pointsOf gt dk t B (parcelsOf x (com t) D b κ K) a i ∧
      (if num (com t) i = x.me then some own else x.batch.receive O (num (com t) i) x.me (hd x D b (num (com t) i)) (pb x D b (num (com t) i))
        (got.getD (D.idxOf (num (com t) i)) [])) = if C i then some u else none := by
    by_cases hi : num (com t) i ∈ D
    swap
    · exact ⟨[], fun q => absurd q hi⟩
    rcases eq_or_ne i t.party with rfl | ne
    · obtain ⟨h, _, e₁, -, -, -, sum⟩ := A.head₀
      have pts : pointsOf gt dk t B (parcelsOf x (com t) D b κ K) a t.party = t.mine := by
        rw [pointsOf, keysOf, A.no_parcel (.inr rfl)]; exact if_pos rfl
      have := A.own_head
      rw [headsOf, if_pos hi, e₁] at this
      exact ⟨own, fun _ => ⟨by rw [pts, ← A.mine, typed_embed], by
        rw [if_pos A.me.symm, if_pos (by simp only [C]; rw [pts, Option.some.inj this]; exact sum)]⟩⟩
    · obtain ⟨k, hk⟩ := keys i hi ne
      obtain ⟨u, -, e₁, e₂⟩ := receive_eq A.reads A.sid A.ok A.inside A.listed A.few s₁ A.many.2 s₂ s₄ (A.set.2 i (A.mem.2 hi)) (A.small hi)
        (A.small A.mine_in) (A.ne hi ne) (A.fits hi ne) (A.key_name hk).2.2
      have pts : pointsOf gt dk t B (parcelsOf x (com t) D b κ K) a i = Keyed.spread (rows t B) (gt (.stream k B.sid (num (com t) i) (num (com t) t.party))) +
          Keyed.Typed.embed (rows t B) (parcelIn (p := p) κ K x.batch (num (com t) i) (num (com t) t.party) (pb x D b (num (com t) i))).item := by
        rw [pointsOf, hk, A.parcel hi ne]
      refine ⟨u, fun _ => ⟨e₁.trans pts.symm, ?_⟩⟩
      rw [A.me, if_neg (A.ne hi ne), hg i hi ne, hk, Option.elim_some, e₂]
      simp only [C, pts, Sums]
  obtain ⟨U, hU⟩ := axiomOfChoice one
  have all : Passes gt dk t B (setOf (com t) D) (headsOf x (com t) D b) (parcelsOf x (com t) D b κ K) a ↔ ∀ i ∈ ordered (com t) (setOf (com t) D), C i := by
    simp only [mem_ordered]
    refine forall₂_congr fun i hi => ?_
    have hi := A.mem.1 hi
    rw [headsOf, if_pos hi, and_iff_right ((eq_or_ne i t.party).symm.imp_left fun ne => by obtain ⟨k, e⟩ := keys i hi ne; rw [e]; rfl)]
    simp [C]
  conv_lhs => rw [A.card, range_numbers (c := com t) (by rw [A.set.1]; exact A.nodup), A.set.1, List.mapM_map]
  rw [mapM_ite (C := C) (V := U) fun i hi => by
    have hi := A.mem.1 (mem_ordered.1 hi)
    rw [Function.comp_apply, getD_idxOf hi]; exact (hU i hi).2, if_congr all rfl rfl]
  by_cases q : ∀ i ∈ ordered (com t) (setOf (com t) D), C i
  swap
  · rw [if_neg q, if_neg q]; rfl
  rw [if_pos q, if_pos q, Option.elim_some, if_neg nofun]
  have fit := A.parsed.2.2.2.2.1
  have few : x.task.who.f < x.task.who.T := by rw [A.bounds.1, A.bounds.2.1]; have := A.ok.2.1; omega
  have full (k : x.task.kind ≠ .sign) := values_le k few (d := #(setOf (com t) D)) (by rw [A.bounds.1, ← A.card]; exact A.parsed.2.2.1) m
  rw [s₂, Nat.add_sub_cancel, s₁, A.card] at fit
  rw [s₃, A.bounds.2.1] at full
  rw [s₂, Nat.add_sub_cancel, s₁, A.job.2.2, show su = x.task.suite by rw [Task.suite, A.job.2.1]; rfl]
  refine program_duty H E A.job.1 A.key A.next full fit _ fun n hn => ?_
  have := tape_seated A.ok (Records.Typed.setOf_subset _ D) s₄ (v := (ordered (com t) (setOf (com t) D)).map U)
    (by rw [List.length_map, ← numbers_length (com t), Records.Typed.numbers_eq, List.length_map]) hn
  rw [A.set.1] at this
  refine this.trans (sum_congr rfl fun i hi => ?_)
  have e : entry D ((ordered (com t) (setOf (com t) D)).map U) (num (com t) i) = U i := by
    have k : D.idxOf (num (com t) i) = (ordered (com t) (setOf (com t) D)).idxOf i :=
      (congrArg (List.idxOf _) A.set.1.symm).trans (Records.Typed.numbers_idx A.ok (Records.Typed.setOf_subset _ D) (mem_setOf.1 hi).1)
    have lt := List.idxOf_lt_length_of_mem (mem_ordered (c := com t).2 hi)
    rw [entry, k, List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, List.getElem_idxOf]
  rw [← (hU i (A.mem.1 hi)).1, ← e]
end Ready
end Gyre.Party.Many.Test
