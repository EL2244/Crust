import Refine.Aggregate.Proof.Ahead
import Refine.Flat203.Proof.Game.RegModel
import Refine.Flat203.Proof.Model.Registered
import Aggregate.Registered.Witness.Accepts
import Aggregate.Registered.Proof.Complete
import Aggregate.Flat.Statement.Prover
/-! # Accepted proofs of the model, written as bytes -/
noncomputable section
namespace Refine.Registration
open Aeneas Aeneas.Std Classical Common Finset Aggregate.Iop Aggregate.Iop.Compile Refine.Flat
open Refine.Flat203 (Plain)
open Refine.Flat203.Reg (Suited most)
open Aggregate.Registered (Coins In Claim Pairs Good Tests Fits frame checked keyed register countOf pubOf digestWords cutOf)
open Aggregate.Flat3 (Val cv)
open Aggregate.Flat (Addr addr)
open Aggregate.Flat.Ring (Stream)
open Aggregate.Iop.Fields (K)
open Aggregate.Reader (wordsOf cut)
open Refine.Aggregate (bytes bytesOf bytesOf_length byte_mk fill ahead_last)

/-! ## Programs with no coin -/

section
variable {C C' V α β : Type} {G : C → V}
theorem plain_via (h : C → C') : ∀ {p : Prog C (fun _ => V) α}, Plain p → Plain (p.via fun c => call (R := fun _ => V) (h c))
  | .ret _, _ => trivial
  | .draw _ _, hp => hp.elim
  | .ask _ _, hp => fun v => plain_via h (hp v)
theorem plain_map (f : α → β) {p : Prog C (fun _ => V) α} (hp : Plain p) : Plain (f <$> p) :=
  Plain.bind (k := fun a => .ret (f a)) (fun _ => trivial) hp
theorem accepts_of_ends {R : C → Option V} (hG : ∀ c v, R c = some v → G c = v) :
    ∀ {p : Prog C (fun _ => V) Prop}, Plain p → Aggregate.Outer.Ends R p True → Accepts G p
  | .ret _, _, h => (show _ = True from h).mpr trivial
  | .draw _ _, hp, _ => hp.elim
  | .ask c k, hp, ⟨v, hv, h⟩ => by
    obtain rfl := hG c v hv
    exact accepts_of_ends hG (p := k (G c)) (hp _) h
theorem accepts_some {f : α → Prog C (fun _ => V) Prop} :
    ∀ {p : Prog C (fun _ => V) α}, Accepts G (p.bind f) → ∃ a, Accepts G (f a)
  | .ret a, h => ⟨a, h⟩
  | .draw l k, h => accepts_some (p := k l.support_nonempty.some) (h _)
  | .ask c k, h => accepts_some (p := k (G c)) h
theorem above_verdict {Φ : Prop} : ∀ {q : Prog C (fun _ => V) Prop}, Plain q → (Accepts G q → Φ) →
    (q.via fun c => (pure (G c) : Aggregate.Closed V)).Below (pure Φ)
  | .ret _, _, h => Prog.Below.pure h
  | .draw _ _, hp, _ => hp.elim
  | .ask c k, hp, h => above_verdict (q := k (G c)) (hp _) h
end

/-- A prover of the model keeps its chance where the hash is drawn first and acceptance gives Φ. -/
theorem completes_le {Stmt : Type} (S : Aggregate.ProofSystem Stmt) [inst : Fintype S.In] {x : Stmt} {n : ℕ} {ε : ℝ}
    (h : Aggregate.Hashed.Completes S x n ε) (hp : ∀ π, Plain (S.verify x π)) (Φ : (S.In → S.Out) → S.Pf → Prop)
    (hΦ : ∀ G π, Accepts G (S.verify x π) → Φ G π) :
    ∃ P : Prog S.In (fun _ => S.Out) S.Pf, P.Calls (fun _ => true) n ∧ 1 - ε ≤ Aggregate.chance (do
      let G ← sample (unif (S.In → S.Out))
      let π ← P.via fun c => pure (G c)
      pure (Φ G π)) := by
  obtain ⟨P, hc, h⟩ := h
  refine ⟨P, hc, le_trans (by exact_mod_cast h) (Prog.Below.pr (p := do
    let (π, log) ← P.serve S.oracle fun _ => none
    let (ok, _) ← (S.verify x π).serve S.oracle log
    pure ok) ?_ _)⟩
  have same := ahead_last (Q := Empty) (P >>= fun π => S.verify x π) (fun b => (pure b : Aggregate.Closed Prop)) fun _ => none
  refine Prog.Below.trans (.of_same (.trans (.of_eq ?_) same)) (Prog.Below.right _ fun G => ?_)
  · rw [serve_seq, LawfulMonad.bind_assoc]
    rfl
  · simp only [via_bind, bind_pure]
    exact Prog.Below.right _ fun π => above_verdict (hp π) (hΦ G π)

/-! ## The model's check -/

variable {E : Type} [Field E] [Algebra K E] [Fintype E] [CharP E 2] {c : Coins E} [Fact (c.hw ≤ 8)]
  {G : In c → Val} {P : Pairs} {x v : Claim} {π : List Word × List Word} {cb : List Word}

omit [CharP E 2] [Fintype E] [Algebra K E] [Field E] [Fact (c.hw ≤ 8)] in
theorem plain_register [Aggregate.Flat3.Frame] (rows : ℕ → List Word) : ∀ h i, Plain (register rows h i)
  | 0, _ => fun _ => trivial
  | h + 1, _ => by
    rw [register]
    refine Plain.bind (fun a => Plain.bind (fun b => ?_) (plain_register rows h _)) (plain_register rows h _)
    exact fun _ => trivial
theorem plain_checked (id) : Plain (checked c id v π) := by
  unfold checked
  cases c.systems.lookup (Aggregate.Registered.byte c v).val with
  | none => trivial
  | some y =>
    intro id'
    dsimp only
    split
    · exact fun _ => plain_via _ (plain_map _ (Refine.Flat203.Reg.plain_listed c _ _ _ _ _))
    · trivial
omit [CharP E 2] in
attribute [local irreducible] register in
/-- The registration, as a program that the proofs need not open. -/
theorem verify_shape (P : Pairs) (x : Claim) (π) : ∃ (q : Aggregate.Flat3.Calls (F := frame c) (Aggregate.Flat3.Dig (F := frame c)))
    (test : Prop) (_ : Decidable test), Plain q ∧ Aggregate.Registered.verify c (P, x) π = if test then
      .ask (none, .keys x.hashes) fun nm => (keyed c 0 (cv nm) q).bind fun rg =>
        .ask (none, .keys (cut (1 :: x.header (List.ofFn (cv nm) ++ List.ofFn rg)))) fun id => checked c (cv id) (x.seen π.1) π
      else .ret False :=
  ⟨_, _, _, @plain_register (frame c) ((x.listed P).leaf x.n) 23 0, rfl⟩
theorem plain_verify : Plain (Aggregate.Registered.verify c (P, x) π) := by
  obtain ⟨q, test, _, hq, e⟩ := verify_shape (c := c) P x π
  rw [e]
  split
  · intro nm
    refine Plain.bind (fun rg => ?_) (plain_via _ hq)
    exact fun _ => plain_checked _
  · trivial
omit [CharP E 2] in
theorem some_checked (h : Accepts G (Aggregate.Registered.verify c (P, x) π)) : ∃ id, Accepts G (checked c id (x.seen π.1) π) := by
  obtain ⟨q, test, _, -, e⟩ := verify_shape (c := c) P x π
  rw [e] at h
  split at h
  · obtain ⟨rg, h⟩ := accepts_some (p := keyed c 0 (cv (G (none, .keys x.hashes))) q) h
    exact ⟨_, h⟩
  · exact h.elim
omit [CharP E 2] in
theorem system_of {id} (h : Accepts G (checked c id v π)) :
    ∃ y, c.systems.lookup (Aggregate.Registered.byte c v).val = some y ∧ Tests c v π.1 := by
  unfold checked at h
  cases e : c.systems.lookup (Aggregate.Registered.byte c v).val with
  | none => rw [e] at h; exact h.elim
  | some y =>
    rw [e] at h
    refine ⟨y, rfl, by_contra fun ht => ?_⟩
    have h : Accepts G (ite _ _ _) := h
    rw [if_neg fun a => ht a.1] at h
    exact h
theorem size_of (h : v.keys.length ≤ 2 ^ 14) : v.keys.length ≤ 2 ^ v.n ∧ v.n ∈ [6, 8, 10, 12, 14] := by
  simp only [Claim.n, List.find?_cons]
  repeat' split
  all_goals simp_all
omit [CharP E 2] [Fact (c.hw ≤ 8)] in
theorem fits_of (hc : Good c) (ht : Tests c v cb) {y} (hy : c.systems.lookup (Aggregate.Registered.byte c v).val = some y) :
    Fits y.1 (pubOf y #v.signers v.index v.ct) := by
  have m := Aggregate.Registered.class_of (Aggregate.Registered.mem_of_lookup hy)
  obtain ⟨s1, s2⟩ := size_of ht.1
  obtain ⟨e1, e2⟩ := hc.shapes.2 _ (Aggregate.Registered.mem_of_lookup hy) _ s2 v.rounded rfl
  replace e1 : y.1.n = v.n := e1
  replace e2 : y.2 = v.rounded := e2
  have sub := ht.2.2.2.2.1
  refine ⟨⟨(hc.shapes.1 _ m).2.2.2.2.2.2.2, card_pos.2 ht.2.2.2.1, ?_, fun j hj => ?_⟩, rfl, rfl, rfl, rfl⟩
  · show #v.signers + (if y.2 then (cutOf y.1.n).es else 0) ≤ 2 ^ y.1.n
    have := (card_le_card sub).trans_eq (card_range _)
    rw [e1, e2]
    split_ifs with h
    · exact of_decide_eq_true h
    · omega
  · show (if j < #v.signers then v.index j else 0) < 2 ^ y.1.n
    have hj : j < #v.signers := hj
    have hl : j < (v.signers.sort (· ≤ ·)).length := by rwa [length_sort]
    rw [if_pos hj, e1, Claim.index, List.getD_eq_getElem _ _ hl]
    exact (mem_range.1 (sub ((mem_sort _).1 (List.getElem_mem hl)))).trans_le s1

/-! ## Bytes -/

/-- The words of the bitmap of s, and the object for a claim and a proof. -/
def bitmapOf (nk : ℕ) (s : Finset ℕ) : List Word :=
  (List.range (mapWords nk)).map fun a => .ofNat _ (∑ b ∈ range 64, if 64 * a + b ∈ s then 2 ^ b else 0)
@[inherit_doc bitmapOf]
def objectOf (x : Claim) (π : List Word × List Word) : Bytes := bytesOf (bitmapOf (countOf π.1) x.signers ++ (x.ct ++ π.2))

theorem isSet_iff {nk i : ℕ} {s : Finset ℕ} (w : List Word) (hi : i < 64 * mapWords nk) :
    IsSet (bytesOf (bitmapOf nk s ++ w)) i ↔ i ∈ s := by
  have hl : i / 64 < (bitmapOf nk s).length := by simp [bitmapOf]; omega
  rw [IsSet, wordsOf_bytesOf, List.getD_append _ _ _ _ hl, List.getD_eq_getElem _ _ hl]
  simp only [bitmapOf, List.getElem_map, List.getElem_range, Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt (Aggregate.Flat.testBit_sum _ 64).1, (Aggregate.Flat.testBit_sum _ 64).2, Nat.div_add_mod]
  simp [Nat.mod_lt]

/-- What a suite meets, so that accepted proofs are short. -/
def Short (c : Coins E) [Fact (c.hw ≤ 8)] : Prop := Good c ∧ Suited c ∧ ∀ y ∈ c.classes, most c.d c.hw y ≤ 2 ^ 20
theorem short_three : Short Aggregate.Registered.three :=
  ⟨Aggregate.Registered.three_good, Refine.Flat203.Reg.suited_three, by decide +kernel⟩
theorem short_one : Short Aggregate.Registered.one :=
  ⟨Aggregate.Registered.one_good, Refine.Flat203.Reg.suited_one, by decide +kernel⟩

/-- An accepted claim and proof are read back from short bytes. -/
theorem encoded (hc : Short c) (h : Accepts G (Aggregate.Registered.verify c (P, x) π)) :
    (bytesOf π.1).length ≤ 2 ^ 31 ∧ x.message.length ≤ 2 ^ 31 ∧ (objectOf x π).length ≤ 2 ^ 31 ∧
      Laid (countOf π.1) (objectOf x π) ∧ claimOf x.keys π.1 x.message (objectOf x π) = (x, π.2) ∧ x.signers.Nonempty := by
  obtain ⟨id, h⟩ := some_checked h
  obtain ⟨y, hy, ht⟩ := system_of h
  have fit := fits_of hc.1 ht hy
  have hm := Refine.Flat203.Reg.mem_classes c hy
  have long : π.2.length ≤ 2 ^ 20 := (Refine.Flat203.Reg.check_length c _ _ _ hc.2.1 hm fit
    ((Refine.Flat203.Reg.accepts_iff c G _ π.1 π.2 hc.2.1 hy fit id).1 h).2).trans (hc.2.2 _ hm)
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, -⟩ := ht
  have nk : (x.seen π.1).keys.length = countOf π.1 := List.length_replicate
  have n14 : (x.seen π.1).n ≤ 14 := by have := (size_of t1).2; simp at this; omega
  rw [nk] at t1 t3 t5
  have hw : c.hw ≤ 8 := Fact.out
  have ct : x.ct.length ≤ 10496 := t7.trans_le (Aggregate.Registered.digest_le _ _)
  have big : (x.seen π.1).n * countOf π.1 ≤ 14 * 2 ^ 14 := Nat.mul_le_mul n14 t1
  have head : (π.1.getD 0 0).val / 2 ^ 32 * (((x.seen π.1).n * countOf π.1 + 63) / 64) ≤ 1 * 2 ^ 20 :=
    Nat.mul_le_mul t2 (by omega)
  have len : (objectOf x π).length = 8 * (mapWords (countOf π.1) + (x.ct.length + π.2.length)) := by
    simp [objectOf, bitmapOf]
  have mw : mapWords (countOf π.1) = (countOf π.1 + 63) / 64 := rfl
  have signers : signersOf (countOf π.1) (objectOf x π) = x.signers := by
    ext i
    rw [signersOf, mem_filter]
    refine ⟨fun a => (isSet_iff _ (by have := mem_range.1 a.1; omega)).1 a.2, fun a => ⟨t5 a, (isSet_iff _ ?_).2 a⟩⟩
    have := mem_range.1 (t5 a)
    omega
  have body : bodyOf (countOf π.1) (objectOf x π) = x.ct ++ π.2 := by
    rw [bodyOf, objectOf, wordsOf_bytesOf, List.drop_left' (by simp [bitmapOf])]
  refine ⟨by rw [bytesOf_length]; omega, (show x.message.length ≤ 207 from t6).trans (by norm_num), by omega,
    ⟨⟨_, len⟩, by omega, fun i h1 h2 a => ?_⟩, ?_, t4⟩
  · have := mem_range.1 (t5 ((isSet_iff _ h2).1 a))
    omega
  · have d : digestWords (Claim.seen ⟨x.keys, x.signers, x.message, []⟩ π.1).n
        (Claim.seen ⟨x.keys, x.signers, x.message, []⟩ π.1).rounded = x.ct.length := t7.symm
    simp only [claimOf, keysIn, if_pos t1, signers, body, d, List.take_left', List.drop_left']

theorem pairs_ne (h : x.signers.Nonempty) : x.pairs ≠ [] := fun e => by
  have := congrArg List.length e
  rw [Claim.pairs, List.length_map, length_sort] at this
  exact (card_pos.2 h).ne' this

/-- Keys as a slice of arrays. -/
def arrayOf (pk : Bytes) : Array U8 1952#usize :=
  if h : pk.length = 1952 then .from (pk.map fun x => ⟨.ofNat _ x.val⟩) ((List.length_map _).trans h) else default
@[inherit_doc arrayOf]
def keysOf (keys : List Bytes) : Slice (Array U8 1952#usize) :=
  .from ((keys.take (2 ^ 14)).map arrayOf) (by have := Usize.cMax_bound; simp; scalar_tac)
theorem bytes_arrayOf {pk : Bytes} (h : pk.length = 1952) : bytes (arrayOf pk).val = pk := by
  rw [arrayOf, dif_pos h, Aeneas.Std.Array.from_val, bytes, List.map_map]
  exact List.map_id'' (fun x => Fin.ext ((byte_mk _).trans (Nat.mod_eq_of_lt x.2))) pk
theorem keysOf_val {keys : List Bytes} (h : Listable keys) :
    (keysOf keys).length ≤ 2 ^ 14 ∧ ((keysOf keys).val.map fun k => bytes k.val) = keys := by
  have e : (keysOf keys).val = keys.map arrayOf := (Slice.from_val ..).trans (congrArg _ (List.take_of_length_le h.2.1))
  refine ⟨by simpa [e] using h.2.1, ?_⟩
  rw [e, List.map_map]
  exact (List.map_congr_left fun pk hk => bytes_arrayOf (h.2.2 pk hk).1).trans (List.map_id _)

/-! ## One accepted claim -/

/-- The key of zeros signs, alone, the empty message. -/
def lone : Claim := ⟨[List.replicate 1952 0], {0}, [], List.replicate 1920 0⟩
theorem zero_expands : Expands (List.replicate 1952 0) := by
  obtain ⟨A, hA, -⟩ := Fips204.Twin.matrix_spec Aggregate.Flat.Live.matrix_ends
  have e := Fips204.expandA_keeps _ Fips204.Twin.bnd ⟨136, 408, 1024, 8⟩ (by unfold Fips204.Bound.Le Fips204.Twin.bnd; decide) _ hA
  rw [Expands, show (Fips204.pkDecode Fips204.ml65 (List.replicate 1952 0)).1 = List.replicate 32 0 by rw [Fips204.pkDecode]; decide +kernel]
  exact (congrArg Option.isSome e).trans rfl
set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false
theorem lone_listable : Listable lone.keys :=
  ⟨le_rfl, by decide, fun _ h => List.mem_singleton.1 h ▸ ⟨List.length_replicate, zero_expands⟩⟩
theorem lone_sized : lone.Sized :=
  ⟨by decide, singleton_nonempty 0, singleton_subset_iff.2 (mem_range.2 one_pos), by decide,
    List.length_replicate.trans (by decide), fun _ ha _ hb _ => (mem_singleton.1 ha).trans (mem_singleton.1 hb).symm,
    fun pk h => ⟨(lone_listable.2.2 pk h).1, _, (lone_listable.2.2 pk h).2⟩⟩
theorem lone_accepted (h : Aggregate.Registered.Accepts c) (P : Pairs) :
    ∃ (x : Claim) (G : In c → Val) (π : _), Listable x.keys ∧ Accepts G (Aggregate.Registered.verify c (P, x) π) :=
  let ⟨R, π, e⟩ := h.2 P lone lone_sized
  ⟨lone, fun i => (R i).getD 0, π, lone_listable, accepts_of_ends (fun _ _ hv => by rw [hv]; rfl) plain_verify e⟩

/-! ## One signed claim -/

theorem zero_read : (Aggregate.Flat.Ring.read fun _ => 0).isSome := by
  have e : Aggregate.Flat.Ring.kept (fun _ => 0) = Aggregate.Flat.Ring.draws fun _ => 0 :=
    List.filter_eq_self.2 fun d hd => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hd
      simp [Aggregate.Flat.Ring.pairAt]
  rw [Aggregate.Flat.Ring.read, e, Aggregate.Flat.Ring.draws, List.length_ofFn, if_neg (by norm_num)]
  rfl
theorem expands_of {b pk M sig} (hb : b.ntt ≤ 1024) (h : Fips204.verifyInternal Fips204.ml65 Fips204.real b pk M sig = some true) :
    pk.length = 1952 ∧ Expands pk := by
  refine ⟨(Aggregate.Half.key_ok h).1, ?_⟩
  unfold Fips204.verifyInternal Fips204.verifyMu at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨A, hA, -⟩ := h
    have e := Fips204.expandA_keeps _ b ⟨b.ball, b.bounded, 1024, b.tries⟩ ⟨le_rfl, le_rfl, hb, le_rfl⟩ _ hA
    exact (congrArg Option.isSome e).trans rfl
  · cases h
theorem signed_vector : ∃ (pk M sig : Bytes) (b : Fips204.Bound), M.length ≤ 207 ∧ b.ball ≤ Aggregate.Circuit.Rounds.Circ.Slot.capOf M ∧
    b.ntt ≤ 1024 ∧ Fips204.verifyInternal Fips204.ml65 Fips204.real b pk M sig = some true := by
  obtain ⟨pk, sk, s, -, -, -, h⟩ := Fips204.Witness.signs_published.2.1
  rw [Fips204.verify, if_neg (by simp)] at h
  obtain ⟨v, h1, h2⟩ := Option.map_eq_some_iff.1 h
  cases h2
  exact ⟨pk, _, s, _, by decide +kernel, by decide +kernel, by decide, h1⟩
omit [CharP E 2] in
/-- A test vector of the standard meets the premises on valid signatures. -/
theorem signed_met (hc : Aggregate.Registered.CompleteAt c) : ∃ (T : Addr → Stream) (x : Claim) (sig z : _),
    Listable x.keys ∧ x.Signed sig ∧ x.Filled (pairsOf T) sig z ∧ x.Sums (pairsOf T) z := by
  obtain ⟨pk, M, sig, b, hM, hb, hn, hv⟩ := signed_vector
  have listable : Listable [pk] := ⟨le_rfl, by simp, fun _ h => List.mem_singleton.1 h ▸ expands_of hn hv⟩
  have signed (ct : List Word) (h : ct.length = 1920) : Claim.Signed ⟨[pk], {0}, M, ct⟩ fun _ => sig :=
    ⟨⟨by simp, by simp, by simp, hM, h.trans rfl, fun _ a _ b _ => (mem_singleton.1 a).trans (mem_singleton.1 b).symm,
      by simpa using Aggregate.Half.key_ok hv⟩, fun i hi => by obtain rfl := mem_singleton.1 hi; exact ⟨b, hb, hv⟩⟩
  have s₀ := signed _ (List.length_replicate (a := 0))
  obtain ⟨z, hz⟩ := hc.1 (pairsOf fun _ _ => 0) _ _ s₀ fun i hi => by
    obtain rfl := mem_singleton.1 hi
    exact ⟨one_pos, zero_read⟩
  obtain ⟨ct, hct⟩ := (hc.2 _ _ _ z s₀ hz).1
  exact ⟨_, ⟨[pk], {0}, M, ct⟩, _, z, listable, signed ct (hct.1.trans rfl), hz, hct⟩

end Refine.Registration
