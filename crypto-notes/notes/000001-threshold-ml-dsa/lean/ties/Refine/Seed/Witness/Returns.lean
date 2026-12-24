import Refine.Seed.Statement.Setup
import Refine.Seed.Statement.Lock
import Refine.Seed.Statement.Batch
import Refine.Seed.Proof.Session.Words

/-! # Outside calls that return meet the premises

The claims take the outside calls as pure functions. If each call returns, with results of the shapes named here, such
functions exist: they read the call's own result. -/

noncomputable section
namespace Refine.Seed.Witness

open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical varve
open Refine.Seed.Session (Wide wide Gives)
open Function (invFun)

/-- The call returns. -/
abbrev Ends {α : Type} (x : Result α) : Prop := x ⦃ _ => True ⦄
/-- The call returns n words below 3329, for n up to 2^32. -/
abbrev Fills (x : Usize → Result (alloc.vec.Vec U16)) : Prop :=
  ∀ n : Usize, n.val ≤ 2 ^ 32 → x n ⦃ v => v.length = n.val ∧ Reduced v.val ⦄

/-- The hashes of both crates return. -/
structure HashesReturn [varve_keys.Ext] : Prop where
  part : ∀ b, Ends (hash.part b)
  post : ∀ r j b, Ends (hash.post r j b)
  node : ∀ l r, Ends (hash.node l r)
  leaf : ∀ r u b, Ends (hash.leaf r u b)
  root : ∀ b t, Ends (hash.root b t)
  capsules : ∀ b, Ends (hash.capsules b)
  run : ∀ c b, Ends (hash.run c b)
  counted : ∀ c b, Ends (hash.counted c b)
  listed : ∀ c b, Ends (hash.listed c b)
  process : ∀ j x y c, Ends (hash.process j x y c)
  drawKey : ∀ s j c a i, Ends (hash.draw_key s j c a i)
  drawWide : ∀ s j c a i, Ends (hash.draw_wide s j c a i)
  drawValues : ∀ s j c a i, Fills (hash.draw_values s j c a i)
  key : ∀ r u j h s, Ends (hash.key r u j h s)
  pad : ∀ r u j h s, Fills (hash.pad r u j h s)
  stream : ∀ r a i j s, Fills (hash.stream r a i j s)
  weigh : ∀ r a i d, Fills (hash.weigh r a i d)
  sid : ∀ c b, Ends (hash.sid c b)
  own : ∀ s, Ends (hash.own s)
  kemSeed : ∀ s, Ends (hash.kem_seed s)
  tag : ∀ r v k (l : Slice U8) c m, l.length ≤ 2 ^ 20 → Ends (varve_keys.hash.tag r v k l c m)
  mask : ∀ k t, Ends (varve_keys.hash.mask k t)
  reject : ∀ r v c, Ends (varve_keys.hash.reject r v c)
  keyHash : ∀ e, Ends (varve_keys.hash.key_hash e)
  keyLeaf : ∀ r v b, Ends (varve_keys.hash.key_leaf r v b)
  keysRoot : ∀ s r t, Ends (varve_keys.hash.keys_root s r t)
  seed : ∀ r v b, Ends (hash.seed r v b)
  batch : ∀ t n x, Ends (varve_keys.hash.batch t n x)
  go : ∀ c b, Ends (varve_keys.hash.go c b)
  read : ∀ b, Ends (varve_keys.hash.read b)
  shown : ∀ t k, Ends (varve_keys.hash.shown t k)
  matrix : ∀ x i j, varve_keys.hash.matrix_entry x i j ⦃ e => e.length = 256 ∧ Reduced e.val ⦄
/-- The digest of the empty part is not that of up to 2^29 zero bytes, as a batch needs (Batch.Ready). -/
def PartsApart [varve.Ext] : Prop := ∀ (e z : Slice U8) a, e.length = 0 → 0 < z.length → z.length ≤ 2 ^ 29 →
  (∀ x ∈ z.val, x = 0#u8) → hash.part e = ok a → hash.part z ≠ ok a

/-- What the claims need of ML-KEM-1024, which is the crate ml-kem's and has no translation: each call returns, keys and
ciphertexts have 1,568 bytes, the key of each seed passes the crate's check, Encaps takes each key that passes it, and Decaps
takes each ciphertext of 1,568 bytes under an expanded key. That the calls return includes that ml-kem's sampler of the
matrix ends, a loop on SHAKE128 with no bound. The check refuses a key with a block of zeros, which FIPS 203 does not exclude. -/
structure KemReturns [varve.Ext] : Prop where
  key : ∀ s, ext.kem_key s ⦃ k => ext.kem_key_valid k.slice = ok true ⦄
  expanded : ∀ s, Ends (ext.kem_expanded s)
  valid : ∀ k, ext.kem_key_valid k ⦃ y => y = true → k.length = 1568 ⦄
  encaps : ∀ k m, ext.encapsulate k m ⦃ r => (ext.kem_key_valid k = ok true → r.isSome) ∧ ∀ y ∈ r, y.1.length = 1568 ⦄
  decaps : ∀ d c, ext.decapsulate d c ⦃ r =>
    (∃ s z, ext.kem_expanded s = ok z ∧ z.val.val = d.val) → c.length = 1568 → r.isSome ⦄

/-- A pair whose listed key expands, under which each signature of the pair has n bytes and passes. -/
def Pairs [varve.Ext] (expand : Slice U8 → Result (Option mldsa.verify.PublicKey)) (n : ℕ)
    (y : ext.SigningKey × alloc.vec.Vec U8) : Prop := Log.SigningOk y.1 ∧ ∃ v, expand y.2.slice = ok (some v) ∧
  ∀ c m r σ, ext.sign y.1 c m r = ok (some σ) → σ.length = n ∧ ext.verify v c m σ.slice = ok true
/-- ML-DSA returns on well-formed keys, and its pairs are correct. -/
structure SignReturns [varve.Ext] : Prop where
  lasting : ∀ s, ext.lasting_pair s ⦃ r => ∀ y ∈ r, Pairs ext.lasting_key 3309 y ⦄
  phase : ∀ s, ext.phase_pair s ⦃ r => ∀ y ∈ r, Pairs ext.phase_key 4627 y ⦄
  lastingKey : ∀ b, ext.lasting_key b ⦃ r => ∀ k ∈ r, b.length = 1952 ∧ Log.PublicOk k ⦄
  phaseKey : ∀ b, ext.phase_key b ⦃ r => ∀ k ∈ r, b.length = 2592 ∧ Log.PublicOk k ⦄
  sign : ∀ k c m r, Log.SigningOk k → ext.sign k c m r ⦃ s => ∀ σ ∈ s, σ.length < 2 ^ 16 ⦄
  verify : ∀ k c m s, Log.PublicOk k → Ends (ext.verify k c m s)

/-- Each signature under a generated pair passes under the pair's listed key. Those of lasting keys have 3,309 bytes. -/
def Correct (H : Setup.Calls) : Prop :=
  (∀ s, ∀ y ∈ H.lastingPair s, ∃ v ∈ H.lastingKey y.2, ∀ c m r, ∀ σ ∈ H.sign y.1 c m r, σ.length = 3309 ∧ H.verify v c m σ) ∧
  ∀ s, ∀ y ∈ H.phasePair s, ∃ v ∈ H.phaseKey y.2, ∀ c m r, ∀ σ ∈ H.sign y.1 c m r, H.verify v c m σ

/-- The premises on outside calls at once, all but that of Setup.Places on the hash tr, and DecapsIs, CapsulesOpen, LockTop.KemIs, Takes, Spread and Scattered, which say what ML-KEM
computes. -/
def Premises [varve_keys.Ext] : Prop :=
  (∃ H, Setup.CallsAre H ∧ Setup.Laws H ∧ Correct H ∧ ∃ B : Batch.Calls, B.S = H.toSession ∧ Batch.CallsAre B ∧
    ∀ st, 2 ^ 63 ≤ Usize.max → SetupOk st → Log.KeysOk st.keys → st.plan.count.val ≠ 0 → Batch.Ready B st) ∧
  (∃ K, KemsAre K) ∧ (∃ L, LocksAre L) ∧ (∀ pl r, ∃ pd, PadIs pl r pd) ∧
  (∀ st r, ∃ ω : (setupOf Unit st).Draws Key Key, Oracles st (fun _ => dig r) r ω ()) ∧
  (∀ r v b, Ends (hash.seed r v b)) ∧
  ∀ x i j, varve_keys.hash.matrix_entry x i j ⦃ e => e.length = 256 ∧ Reduced e.val ⦄

/-! ## Reading a call -/

/-- f of the call's result, or d if it does not return. -/
def read {α β : Type} (x : Result α) (f : α → β) (d : β) : β := if h : ∃ a, x = ok a then f h.choose else d
theorem read_ok {α β : Type} {x : Result α} {a : α} (e : x = ok a) (f : α → β) (d : β) : read x f d = f a := by
  have h : ∃ a, x = ok a := ⟨a, e⟩
  rw [read, dif_pos h]
  exact congrArg f ((spec_ok (p := (· = a)) _).1 (h.choose_spec ▸ e ▸ (spec_ok (p := (· = a)) a).2 rfl))
theorem reads {α β : Type} {x : Result α} {P : α → Prop} (h : x ⦃ P ⦄) (f : α → β) (d : β) : x ⦃ a => f a = read x f d ⦄ := by
  obtain ⟨a, e, -⟩ := spec_imp_exists h
  rw [read_ok e, e]; exact (spec_ok _).2 rfl
theorem gives {x : Usize → Result (alloc.vec.Vec U16)} (h : Fills x) (n : Usize) (hn : n.val ≤ 2 ^ 32) :
    Gives (x n) n (read (x n) (fvs ·.val) []) := by
  obtain ⟨a, e, h1, h2⟩ := spec_imp_exists (h n hn)
  rw [Gives, read_ok e, e]
  exact (spec_ok _).2 ⟨h1, (Session.Proof.is_iff.2 ⟨h2, rfl⟩ :)⟩

instance {N : Usize} : Nonempty (Array U8 N) := ⟨.repeat N 0#u8⟩
instance {α : Type} : Nonempty (Slice α) := ⟨(alloc.vec.Vec.new α).slice⟩
instance {ty} : Nonempty (UScalar ty) := ⟨⟨0⟩⟩
def octs (s : Slice U8) : List ℕ := nats s.val
def digs (s : Slice (Array U8 48#usize)) : List Dig := s.val.map dig
abbrev sl := invFun octs
abbrev da := invFun dig
abbrev ka := invFun key
abbrev wa := invFun wide
abbrev num (ty : UScalarTy) : ℕ → UScalar ty := invFun UScalar.val
theorem slice_ext {α : Type} {s t : Slice α} (h : s.val = t.val) : s = t := Aeneas.Std.Slice.ext _ _ h
theorem fin_inj {N : Usize} {a b : Array U8 N} (h : ∀ i < N.val, byte a.val[i]! = byte b.val[i]!) : a = b := by
  refine Aeneas.Std.Array.ext _ _ (List.ext_getElem (by simp) fun i h1 h2 => ?_)
  have := h i (by simpa using h1)
  rw [getElem!_pos a.val i h1, getElem!_pos b.val i h2] at this
  exact UScalar.eq_of_val_eq (congrArg Fin.val this)
theorem sl_eq (s : Slice U8) : sl (nats s.val) = s :=
  Function.leftInverse_invFun (f := octs) (fun _ _ h => slice_ext (Refine.Seed.Proof.nats_injective h)) s
theorem da_eq (a) : da (dig a) = a :=
  Function.leftInverse_invFun (fun _ _ h => fin_inj fun i hi => congrFun h ⟨i, hi⟩) a
theorem ka_eq (a) : ka (key a) = a :=
  Function.leftInverse_invFun (fun _ _ h => fin_inj fun i hi => congrFun h ⟨i, hi⟩) a
theorem wa_eq (a) : wa (wide a) = a :=
  Function.leftInverse_invFun (fun _ _ h => fin_inj fun i hi => congrFun h ⟨i, hi⟩) a
theorem num_eq {ty} (x : UScalar ty) : num ty x.val = x :=
  Function.leftInverse_invFun (fun _ _ h => UScalar.eq_of_val_eq h) x
theorem digs_eq (s : Slice (Array U8 48#usize)) : invFun digs (s.val.map dig) = s :=
  Function.leftInverse_invFun (f := digs) (fun _ _ h => slice_ext (List.map_injective_iff.2
    (fun _ _ e => fin_inj fun i hi => congrFun e ⟨i, hi⟩) h)) s
theorem arr_eq (a : Array U8 64#usize) : invFun (fun a : Array U8 64#usize => nats a.val) (nats a.val) = a :=
  Function.leftInverse_invFun (f := fun a : Array U8 64#usize => nats a.val)
    (fun _ _ h => Aeneas.Std.Array.ext _ _ (Refine.Seed.Proof.nats_injective h)) a

variable [varve_keys.Ext]

/-- The functions that read the calls. -/
def calls : Setup.Calls where
  part b := read (hash.part (sl b)) dig 0
  post r j b := read (hash.post (da r) (num _ j) (sl b)) dig 0
  sign k c m r := if Log.SigningOk k then read (ext.sign k (sl c) (sl m) (ka r)) (·.map fun y => nats y.val) none else none
  verify k c m s := read (ext.verify k (sl c) (sl m) (sl s)) id false
  node l r := read (hash.node (da l) (da r)) dig 0
  leaf r u b := read (hash.leaf (da r) (num _ u) (sl b)) dig 0
  root b t := read (hash.root (sl b) (da t)) dig 0
  capsules b := read (hash.capsules (sl b)) dig 0
  run c b := read (hash.run (da c) (sl b)) dig 0
  counted c b := read (hash.counted (da c) (sl b)) dig 0
  listed c b := read (hash.listed (da c) (sl b)) dig 0
  process j x y c := read (hash.process (num _ j) (wa x) (ka y) (da c)) key 0
  drawKey s j c a i := read (hash.draw_key (ka s) (num _ j) (da c) (num _ a) (num _ i)) key 0
  drawWide s j c a i := read (hash.draw_wide (ka s) (num _ j) (da c) (num _ a) (num _ i)) wide 0
  drawValues s j c a i n := read (hash.draw_values (ka s) (num _ j) (da c) (num _ a) (num _ i) (num _ n)) (fvs ·.val) []
  key r u j h s := read (hash.key (da r) (num _ u) (num _ j) (num _ h) (ka s)) key 0
  pad r u j h s n := read (hash.pad (da r) (num _ u) (num _ j) (num _ h) (ka s) (num _ n)) (fvs ·.val) []
  stream r a i j s n := read (hash.stream (da r) (num _ a) (num _ i) (num _ j) (ka s) (num _ n)) (fvs ·.val) []
  weigh r a i d n := read (hash.weigh (da r) (num _ a) (num _ i) (invFun digs d) (num _ n)) (fvs ·.val) []
  kemKey s := read (ext.kem_key (wa s)) (nats ·.val) []
  kemExpanded s := read (ext.kem_expanded (wa s)) (nats ·.val.val) []
  kemValid k := if octs (sl k) = k then read (ext.kem_key_valid (sl k)) id false else false
  encaps k m := (read (ext.encapsulate (sl k) (ka m)) (·.map fun y => (nats y.1.val, key y.2.val)) none).getD ([], 0)
  decaps d c := (read (ext.decapsulate (sl d) (sl c)) (·.map fun y => key y.val) none).getD 0
  phasePair s := read (ext.phase_pair (ka s)) (·.map fun y => (y.1, nats y.2.val)) none
  phaseKey b := read (ext.phase_key (sl b)) id none
  sid c b := read (hash.sid (ka c) (sl b)) dig 0
  own s := read (hash.own (wa s)) key 0
  kemSeed s := read (hash.kem_seed (wa s)) wide 0
  lastingPair s := read (ext.lasting_pair (ka s)) (·.map fun y => (y.1, nats y.2.val)) none
  lastingKey b := if octs (sl b) = b then read (ext.lasting_key (sl b)) id none else none

theorem valid_iff (k : Slice U8) (hk : KemReturns) : calls.kemValid (nats k.val) = true ↔ ext.kem_key_valid k = ok true := by
  obtain ⟨y, e, -⟩ := spec_imp_exists (hk.valid k)
  simp only [calls, sl_eq, octs, if_true, read_ok e, id]
  exact ⟨fun h => h ▸ e, fun h => (read_ok e id false).symm.trans (read_ok h id false)⟩

theorem calls_are (hh : HashesReturn) (hk : KemReturns) (hs : SignReturns) : Setup.CallsAre calls := by
  refine ⟨⟨⟨?_, ?_, fun k c m r h => ?_, fun k c m s h => ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, fun k m h => ?_, fun s k c h hc => ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  case refine_23 =>
    obtain ⟨r, e, h1, -⟩ := spec_imp_exists (hk.encaps k m)
    obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 (h1 ((valid_iff k hk).1 h))
    simp only [calls, sl_eq, ka_eq, read_ok e]
    rw [e]; exact (spec_ok _).2 rfl
  case refine_24 =>
    obtain ⟨z, ez, -⟩ := spec_imp_exists (hk.expanded (wa s))
    obtain ⟨r, e, h1⟩ := spec_imp_exists (hk.decaps k c)
    simp only [calls, read_ok ez] at h
    obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 (h1 ⟨_, z, ez, (Refine.Seed.Proof.nats_injective h).symm⟩ hc)
    simp only [calls, sl_eq, read_ok e]
    rw [e]; exact (spec_ok _).2 rfl
  all_goals intros
  all_goals simp only [calls, sl_eq, da_eq, ka_eq, wa_eq, num_eq, digs_eq, octs, if_true, *]
  · exact reads (hh.part ..) _ _
  · exact reads (hh.post ..) _ _
  · exact reads (hs.sign _ _ _ _ ‹_›) _ _
  · exact reads (hs.verify _ _ _ _ ‹_›) id _
  · exact reads (hh.node ..) _ _
  · exact reads (hh.leaf ..) _ _
  · exact reads (hh.root ..) _ _
  · exact reads (hh.capsules ..) _ _
  · exact reads (hh.run ..) _ _
  · exact reads (hh.counted ..) _ _
  · exact reads (hh.listed ..) _ _
  · exact reads (hh.process ..) _ _
  · exact reads (hh.drawKey ..) _ _
  · exact reads (hh.drawWide ..) _ _
  · exact gives (hh.drawValues _ _ _ _ _) _ ‹_›
  · exact reads (hh.key ..) _ _
  · exact gives (hh.pad _ _ _ _ _) _ ‹_›
  · exact gives (hh.stream _ _ _ _ _) _ ‹_›
  · exact gives (hh.weigh _ _ _ _) _ ‹_›
  · exact reads (hk.key _) _ _
  · exact reads (hk.expanded _) _ _
  · exact reads (hk.valid _) id _
  · exact reads (hs.phase _) _ _
  · exact reads (hs.phaseKey _) id _
  · exact reads (hh.sid ..) _ _
  · exact reads (hh.own _) _ _
  · exact reads (hh.kemSeed _) _ _
  · exact reads (hs.lasting _) _ _
  · exact reads (hs.lastingKey _) id _

omit [varve_keys.Ext] in
theorem mem_read {α β : Type} {x : Result (Option α)} {P : Option α → Prop} (h : x ⦃ P ⦄) {f : α → β} {y : β}
    (hy : y ∈ read x (·.map f) none) : ∃ a, x = ok (some a) ∧ P (some a) ∧ y = f a := by
  obtain ⟨r, e, hr⟩ := spec_imp_exists h
  rw [read_ok e] at hy
  obtain ⟨a, rfl, rfl⟩ := Option.map_eq_some_iff.1 hy
  exact ⟨a, e, hr, rfl⟩
omit [varve_keys.Ext] in
theorem mem_read' {α : Type} {x : Result (Option α)} {P : Option α → Prop} (h : x ⦃ P ⦄) {y : α}
    (hy : y ∈ read x id none) : x = ok (some y) ∧ P (some y) := by
  obtain ⟨r, e, hr⟩ := spec_imp_exists h
  rw [read_ok e] at hy
  obtain rfl : r = some y := hy
  exact ⟨e, hr⟩
omit [varve_keys.Ext] in
theorem post {α : Type} {x : Result α} {P : α → Prop} {a : α} (h : x ⦃ P ⦄) (e : x = ok a) : P a := (spec_ok _).1 (e ▸ h)

theorem valid_bytes {k : List ℕ} (hk : KemReturns) (h : calls.kemValid k = true) :
    nats (sl k).val = k ∧ ext.kem_key_valid (sl k) = ok true := by
  have e : nats (sl k).val = k := by
    by_contra c
    simp only [calls, octs, c, if_false] at h
    cases h
  exact ⟨e, (valid_iff _ hk).1 (e.symm ▸ h)⟩

theorem laws (hk : KemReturns) (hs : SignReturns) : Setup.Laws calls := by
  have len : ∀ k, calls.kemValid k = true → k.length = 1568 := fun k h => by
    obtain ⟨e, v⟩ := valid_bytes hk h
    rw [← e, nats_length]; exact post (hk.valid _) v rfl
  refine ⟨⟨fun s => ?_, fun k m h => ?_, fun s y hy => ?_, fun k c m r y hy => ?_, fun s y hy => ?_, fun b k h => ?_⟩, len,
    fun b k h => ?_, fun s y hy => ?_⟩
  · obtain ⟨k, e, v⟩ := spec_imp_exists (hk.key (wa s))
    have : calls.kemValid (calls.kemKey s) = true := by
      rw [show calls.kemKey s = nats k.slice.val from read_ok e (nats ·.val) []]; exact (valid_iff _ hk).2 v
    exact ⟨len _ this, this⟩
  · obtain ⟨r, e, h1, h2⟩ := spec_imp_exists (hk.encaps (sl k) (ka m))
    obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 (h1 (valid_bytes hk h).2)
    simp only [calls, read_ok e, Option.map_some, Option.getD_some, nats_length]
    exact h2 y rfl
  · obtain ⟨a, -, h, rfl⟩ := mem_read (hs.phase _) hy
    obtain ⟨-, v, e, -⟩ := h a rfl
    rw [nats_length]; exact (post (hs.phaseKey _) e v rfl).1
  · simp only [calls] at hy
    split_ifs at hy with g
    · obtain ⟨a, -, h, rfl⟩ := mem_read (hs.sign _ _ _ _ g) hy
      rw [nats_length]; exact h a rfl
    · cases hy
  · obtain ⟨a, -, h, rfl⟩ := mem_read (hs.phase _) hy
    exact (h a rfl).1
  · exact ((mem_read' (hs.phaseKey _) h).2 k rfl).2
  · simp only [calls] at h
    split_ifs at h with g
    · obtain ⟨h1, h2⟩ := (mem_read' (hs.lastingKey _) h).2 k rfl
      exact ⟨by rw [← g, octs, nats_length]; exact h1, h2⟩
    · cases h
  · obtain ⟨a, -, h, rfl⟩ := mem_read (hs.lasting _) hy
    exact (h a rfl).1

theorem passes (hs : SignReturns) {expand n} {a : ext.SigningKey × alloc.vec.Vec U8} (h : Pairs expand n a) :
    ∃ v, expand a.2.slice = ok (some v) ∧ ∀ c m r, ∀ σ ∈ calls.sign a.1 c m r, σ.length = n ∧ calls.verify v c m σ := by
  obtain ⟨g, v, e, h⟩ := h
  refine ⟨v, e, fun c m r σ hσ => ?_⟩
  simp only [calls, g, if_true] at hσ
  obtain ⟨s, es, -, rfl⟩ := mem_read (hs.sign _ _ _ _ g) hσ
  obtain ⟨h1, h2⟩ := h _ _ _ s es
  exact ⟨by rw [nats_length]; exact h1, by
    simp only [calls, show nats s.val = nats s.slice.val from rfl, sl_eq, read_ok h2, id]⟩

theorem correct (hs : SignReturns) : Correct calls := by
  refine ⟨fun s y hy => ?_, fun s y hy => ?_⟩
  · obtain ⟨a, -, h, rfl⟩ := mem_read (hs.lasting _) hy
    obtain ⟨v, e, h⟩ := passes hs (h a rfl)
    refine ⟨v, ?_, h⟩
    simp only [calls, show nats a.2.val = nats a.2.slice.val from rfl, sl_eq, octs, if_true, read_ok e, id, Option.mem_def]
  · obtain ⟨a, -, h, rfl⟩ := mem_read (hs.phase _) hy
    obtain ⟨v, e, h⟩ := passes hs (h a rfl)
    refine ⟨v, ?_, fun c m r σ hσ => (h c m r σ hσ).2⟩
    simp only [calls, show nats a.2.val = nats a.2.slice.val from rfl, sl_eq, read_ok e, id, Option.mem_def]

theorem kems (hh : HashesReturn) (hk : KemReturns) : ∃ K, KemsAre K := by
  let w := invFun fun a : Array U8 64#usize => nats a.val
  refine ⟨⟨fun s => read (hash.kem_seed (w s)) (nats ·.val) [], fun s => read (ext.kem_expanded (w s)) (nats ·.val.val) [],
    fun d c => read (ext.decapsulate (sl d) (sl c)) (·.map fun y => key y.val) none⟩, ?_, ?_, ?_⟩ <;> intros <;>
    simp only [w, arr_eq, sl_eq]
  · exact reads (hh.kemSeed _) _ _
  · exact reads (hk.expanded _) _ _
  · exact reads (hk.decaps _ _) _ _

theorem locks (hh : HashesReturn) (hk : KemReturns) : ∃ L, LocksAre L := by
  refine ⟨{
    tag := fun r v k l c m => read (varve_keys.hash.tag (da r) (num _ v) (ka k) (sl l) (sl c) (ka m)) key 0
    mask := fun k t => read (varve_keys.hash.mask (ka k) (sl t)) key 0
    reject := fun r v c => read (varve_keys.hash.reject (da r) (num _ v) (sl c)) key 0
    keyHash := fun e => read (varve_keys.hash.key_hash (sl e)) key 0
    keyLeaf := fun r v b => read (varve_keys.hash.key_leaf (da r) (num _ v) (sl b)) dig 0
    keysRoot := fun s r t => read (varve_keys.hash.keys_root (da s) (da r) (da t)) dig 0
    encaps := fun e c => read (ext.encapsulate (sl e) (ka c)) (·.map fun y => (nats y.1.val, key y.2.val)) none
    decaps := fun d c => read (ext.decapsulate (sl d) (sl c)) (·.map fun y => key y.val) none
    kemValid := fun e => read (ext.kem_key_valid (sl e)) id false }, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun e c x h => ?_⟩
  case refine_10 =>
    obtain ⟨a, -, g, rfl⟩ := mem_read (hk.encaps _ _) h
    rw [nats_length]; exact g.2 a rfl
  all_goals intros
  all_goals simp only [sl_eq, da_eq, ka_eq, num_eq]
  · exact reads (hh.tag _ _ _ _ _ _ ‹_›) _ _
  · exact reads (hh.mask ..) _ _
  · exact reads (hh.reject ..) _ _
  · exact reads (hh.keyHash _) _ _
  · exact reads (hh.keyLeaf ..) _ _
  · exact reads (hh.keysRoot ..) _ _
  · exact reads (hk.encaps ..) _ _
  · exact reads (hk.decaps ..) _ _
  · exact reads (hk.valid _) id _

theorem pads (hh : HashesReturn) (pl : setup.Plan) (r : Array U8 48#usize) : ∃ pd, PadIs pl r pd := by
  refine ⟨fun u j h k => read (hash.pad r (num _ u) (num _ j) (num _ h) (ka k) (num _ (padLen pl u + 21))) (fvs ·.val) [],
    fun u j h κ n hn => ?_⟩
  have : padLen pl u.val ≤ 226 := by unfold padLen; split_ifs <;> omega
  obtain ⟨a, e, h1, h2⟩ := spec_imp_exists (hh.pad r u j h κ n (by omega))
  simp only [← hn, num_eq, ka_eq, read_ok e]
  rw [e]; exact (spec_ok _).2 ⟨h1, h2, rfl⟩

theorem oracles (hh : HashesReturn) (st : setup.Setup) (r : Array U8 48#usize) :
    ∃ ω : (setupOf Unit st).Draws Key Key, Oracles st (fun _ => dig r) r ω () := by
  have e32 : ∀ u : U32, (r32 u.val).val = u.val := fun u => Nat.mod_eq_of_lt (by scalar_tac)
  have e64 : ∀ u : U64, (v64 u.val).val = u.val := fun u => Nat.mod_eq_of_lt (by scalar_tac)
  have e8 : ∀ j : U8, (fv j).val = j.val := fun j => ZMod.val_natCast_of_lt (by scalar_tac)
  refine ⟨{
    secret := fun _ => 0, part := fun _ _ => 0, coef := fun _ _ _ => 0, freshSeed := fun _ _ => 0, freshTail := fun _ _ => 0
    key := fun _ v j h κ => read (hash.key r (num _ v.val) (num _ j.val) (num _ h.val) (ka κ)) key 0
    pad := fun _ v j h κ => pairOf (padLen st.plan v.val - 21)
      (read (hash.pad r (num _ v.val) (num _ j.val) (num _ h.val) (ka κ) (num _ (padLen st.plan v.val + 21))) (fvs ·.val) [])
    seed := fun _ u y => read (hash.seed r (num _ u.val) (sl (pack12 (List.ofFn fun i : Fin 21 => (y i).val)))) key 0 },
    rfl, fun u j h κ => ?_, fun u j h κ n hn => ?_, fun v b y hb => ?_⟩
  · simp only [e32, e8, num_eq, ka_eq]
    exact reads (hh.key ..) _ _
  · have : padLen st.plan u.val ≤ 226 := by unfold padLen; split_ifs <;> omega
    obtain ⟨a, e, h1, h2⟩ := spec_imp_exists (hh.pad r u j h κ n (by omega))
    rw [e]
    refine (spec_ok _).2 ⟨h1, h2, ?_⟩
    show pairOf _ _ = pairOf _ (read (hash.pad r (num _ (r32 u.val).val) (num _ (fv j).val) (num _ (fv h).val) (ka (key κ))
      (num _ (padLen st.plan (r32 u.val).val + 21))) (fvs ·.val) [])
    congr 1
    rw [e32, e8, e8, ← hn, num_eq, num_eq, num_eq, num_eq, ka_eq, read_ok e]
  · show hash.seed r v b ⦃ o => key o =
      read (hash.seed r (num _ (v64 v.val).val) (sl (pack12 (List.ofFn fun i : Fin 21 => (y i).val)))) key 0 ⦄
    rw [e64, num_eq, ← hb, sl_eq]
    exact reads (hh.seed ..) _ _

theorem batches (hh : HashesReturn) (h : Session.CallsAre calls.toSession) :
    ∃ B : Batch.Calls, B.S = calls.toSession ∧ Batch.CallsAre B := by
  let w := invFun fun a : Array U8 16#usize => nats a.val
  have e : ∀ a : Array U8 16#usize, w (nats a.val) = a := Function.leftInverse_invFun
    (f := fun a : Array U8 16#usize => nats a.val) fun _ _ h => Aeneas.Std.Array.ext _ _ (Refine.Seed.Proof.nats_injective h)
  refine ⟨{
    S := calls.toSession
    batch := fun t n x => read (varve_keys.hash.batch (da t) (num _ n) (w x)) dig 0
    go := fun c b => read (varve_keys.hash.go (da c) (sl b)) dig 0
    read := fun b => read (varve_keys.hash.read (sl b)) dig 0
    keyLeaf := fun r v b => read (varve_keys.hash.key_leaf (da r) (num _ v) (sl b)) dig 0
    keysRoot := fun s r t => read (varve_keys.hash.keys_root (da s) (da r) (da t)) dig 0
    shown := fun t k => read (varve_keys.hash.shown (da t) (da k)) dig 0
    matrix := fun x i j => read (varve_keys.hash.matrix_entry (sl x) (num _ i) (num _ j)) (fvs ·.val) [] },
    rfl, h, ?_, ?_, ?_, ?_, ?_, ?_, fun x i j => ?_⟩
  case refine_7 =>
    obtain ⟨a, ea, h1, h2⟩ := spec_imp_exists (hh.matrix x i j)
    simp only [Gives, sl_eq, num_eq, read_ok ea]
    rw [ea]; exact (spec_ok _).2 ⟨h1, (Session.Proof.is_iff.2 ⟨h2, rfl⟩ :)⟩
  all_goals intros
  all_goals simp only [sl_eq, da_eq, num_eq, e]
  · exact reads (hh.batch ..) _ _
  · exact reads (hh.go ..) _ _
  · exact reads (hh.read _) _ _
  · exact reads (hh.keyLeaf ..) _ _
  · exact reads (hh.keysRoot ..) _ _
  · exact reads (hh.shown ..) _ _

theorem zeros_apart (hh : HashesReturn) (ha : PartsApart) {m : ℕ} (h0 : 0 < m) (hm : m ≤ 2 ^ 29) :
    calls.part [] ≠ calls.part (List.replicate m 0) := by
  let e : Slice U8 := (alloc.vec.Vec.new U8).slice
  let z : Slice U8 := .from (List.replicate m 0#u8) (by simp; scalar_tac)
  have ez : z.val = List.replicate m 0#u8 := by simp [z]
  obtain ⟨a, ea, -⟩ := spec_imp_exists (hh.part e)
  obtain ⟨b, eb, -⟩ := spec_imp_exists (hh.part z)
  have ne : calls.part (nats e.val) ≠ calls.part (nats z.val) := by
    simp only [calls, sl_eq, read_ok ea, read_ok eb]
    intro h
    obtain rfl : a = b := (da_eq a).symm.trans ((congrArg da h).trans (da_eq b))
    exact ha e z a rfl (by simpa [ez]) (by simpa [ez]) (fun x hx => List.eq_of_mem_replicate (ez ▸ hx)) ea eb
  rwa [ez, show nats (List.replicate m 0#u8) = List.replicate m 0 by simp [nats]] at ne

omit [varve_keys.Ext] in
theorem pack12_zeros : ∀ w, pack12 (List.replicate w 0) = List.replicate (packedLen w) 0
  | 0 => rfl
  | 1 => rfl
  | w + 2 => by
    rw [List.replicate_succ, List.replicate_succ, pack12, pack12_zeros w,
      show packedLen (w + 2) = packedLen w + 1 + 1 + 1 by unfold packedLen; omega]
    rfl

/-- A setup with keyed views is ready for a batch. -/
theorem batch_ready (hh : HashesReturn) (hk : KemReturns) (hs : SignReturns) (ha : PartsApart) {B : Batch.Calls}
    (e : B.S = calls.toSession) (st : setup.Setup) (big : 2 ^ 63 ≤ Usize.max) (h : SetupOk st) (keys : Log.KeysOk st.keys) (c : st.plan.count.val ≠ 0) :
    Batch.Ready B st := by
  have k : st.plan.count.val ≤ 2 ^ 14 := h.2.2.2.2.2.2.2.1
  have f : st.f.val ≤ 128 := by obtain ⟨h1, h2, h3, -⟩ := h; omega
  have w1 : 0 < Batch.width st := Nat.div_pos (by show _ ≤ st.plan.count.val * 8224 + _; omega) (by omega)
  have w2 : Batch.width st ≤ 2 ^ 28 := (Nat.div_le_self ..).trans (by show st.plan.count.val * 8224 + _ ≤ _; omega)
  refine ⟨big, h, keys, e ▸ (laws hk hs).1, e ▸ fun x hx => ?_, e ▸ zeros_apart hh ha (m := 1) (by omega) (by omega), e ▸ ?_⟩
  · obtain ⟨a, v⟩ := valid_bytes hk hx
    rw [← a, nats_length]; exact post (hk.valid _) v rfl
  · rw [show Session.packF (List.replicate (Batch.width st) 0) = _ by
      simpa [Session.packF, residues] using pack12_zeros (Batch.width st)]
    exact zeros_apart hh ha (by unfold packedLen; omega) (by unfold packedLen; omega)

/-- Calls that return, with parts apart, meet the premises. -/
theorem premises (hh : HashesReturn) (hk : KemReturns) (hs : SignReturns) (ha : PartsApart) : Premises :=
  ⟨⟨calls, calls_are hh hk hs, laws hk hs, correct hs, (batches hh (calls_are hh hk hs).1).imp fun _ h =>
    ⟨h.1, h.2, batch_ready hh hk hs ha h.1⟩⟩, kems hh hk, locks hh hk, pads hh, oracles hh, hh.seed, hh.matrix⟩

end Refine.Seed.Witness
