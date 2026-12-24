import Refine.Pingo.Keys
import Refine.Pingo.Witness.Seeds
/-! # Key generation can start, and a store can load -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Coin (Row)
open List (range replicate)
namespace Witness.Keys

def zeros (n : ℕ) (h : n ≤ 2 ^ 16 := by norm_num) : alloc.vec.Vec U8 := .from (replicate n 0#u8) (by have := usize_big; simp; omega)
theorem zeros_val (n h) : (zeros n h).val = replicate n 0#u8 := alloc.vec.Vec.from_val ..
theorem zeros_bytes (n h) : bytes (zeros n h).val = replicate n 0 := by rw [zeros_val]; simp [bytes]; exact .inr rfl
def secret : zeroize.Zeroizing (Std.Array U8 32#usize) := ⟨.repeat _ 0#u8⟩
/-- Both schemes give constant values and accept all. -/
@[reducible] def calls : Keys := { idle with
  kem_public _ := ok (zeros 1568)
  kem_valid _ := ok true
  encaps _ _ := ok (some (zeros 1568, secret))
  decaps _ _ := ok (some secret)
  identity _ := ok (zeros 2592)
  sign _ _ _ _ := ok (some (zeros 4627))
  verify _ _ _ _ := ok true }
def crypto : Crypto := ⟨fun _ => replicate 1568 0, fun _ => replicate 2592 0, fun _ => true, fun _ _ => some (replicate 1568 0, bytes secret.val.val),
  fun _ _ => some (bytes secret.val.val), fun _ _ _ _ => some (replicate 4627 0), fun _ _ _ _ => true⟩
theorem obeys : @Obeys calls crypto := by
  have short (n h) (b : n < 2 ^ 16) : (zeros n h).length < 2 ^ 16 := by rw [alloc.vec.Vec.length, zeros_val, List.length_replicate]; exact b
  refine @Obeys.mk calls crypto (fun _ => ?_) (fun _ => ?_) (fun _ => rfl) (fun _ _ => ?_) (fun _ _ => ?_) (fun _ _ _ _ => ?_) fun _ _ _ _ => rfl
  · exact (spec_ok _).2 ⟨zeros_bytes .., short _ _ (by norm_num)⟩
  · exact (spec_ok _).2 ⟨zeros_bytes .., short _ _ (by norm_num)⟩
  · exact (spec_ok _).2 ⟨congrArg (fun b => some (b, bytes secret.val.val)) (zeros_bytes 1568 (by norm_num)), by rintro _ ⟨⟩; exact short 1568 (by norm_num) (by norm_num)⟩
  · exact (spec_ok _).2 rfl
  · exact (spec_ok _).2 (congrArg some (zeros_bytes 4627 (by norm_num)))

def first : Row := Coin.rows[0]'(by decide)
def keysOf (j : ℕ) : Bytes := replicate 4160 (.ofNat 256 j)
/-- Five parties, each with keys of one repeated byte. -/
def desc : Bytes := head first ++ (range 5).flatMap keysOf
theorem head_length : (head first).length = 161 := by simp [head, le_length, List.range_succ]
theorem keys_at (j : ℕ) (h : j < 5) : slice (desc.drop 161) 4160 j = keysOf j := by
  rw [desc, List.drop_left' head_length, Rl.slice_flat keysOf 4160 (range 5) j (by simpa using h) fun _ _ => List.length_replicate, List.getElem_range]
theorem desc_length : desc.length = 161 + 4160 * 5 := by
  rw [desc, List.length_append, head_length, Rl.flat_length keysOf 4160 _ fun _ _ => List.length_replicate, List.length_range]
theorem apart (a b : ℕ) {x y : Fin 256} (ha : 0 < a) (h : x ≠ y) : replicate a x ≠ replicate b y := fun e =>
  h (List.eq_of_mem_replicate (e ▸ List.mem_replicate.2 ⟨by omega, rfl⟩))
theorem set_up : Eats (setup crypto desc) [] first := by
  have f : (Coin.rows.take 10).find? (fun ρ => desc.length = 161 + 4160 * ρ.N ∧ desc.take 161 = head ρ) = some first :=
    List.find?_cons_of_pos (a := first) (decide_eq_true ⟨desc_length, List.take_left' head_length⟩)
  refine (Eats.orElse f).bind0 ((Eats.need fun j hj => ⟨rfl, fun l hl => ?_⟩).bind0 (.pure _))
  have hj : j < 5 := hj
  have ne : (Fin.ofNat 256 j) ≠ .ofNat 256 l := fun e => by have := congrArg Fin.val e; simp only [Fin.ofNat] at this; omega
  rw [kemOf, kemOf, identityOf, identityOf, keys_at j hj, keys_at l (by omega), keysOf, keysOf, List.drop_replicate, List.drop_replicate,
    List.take_replicate, List.take_replicate]
  exact ⟨apart _ _ (by norm_num) ne, apart _ _ (by norm_num) ne⟩

theorem begins (seed fresh : Bytes) : ∃ y, Eats (begin crypto seed (didOf desc) 0 desc fresh) [] y := by
  have e : slice (desc.drop 161) 4160 0 = enrolled crypto seed := by
    rw [keys_at 0 (by norm_num), keysOf, enrolled]; exact List.replicate_add 2592 1568 _
  refine Eats.some0 set_up (Eats.some0 (Eats.need rfl) ?_)
  rw [dif_pos ⟨show 0 < first.N by decide, e⟩]
  have many {ι β : Type} (l : List ι) (f : ι → P β) (h : ∀ i, ∃ v, Eats (f i) [] v) : ∃ v, Eats (l.mapM f) [] v :=
    ⟨_, Eats.mapM0 l (fun i => (h i).choose) fun i _ => (h i).choose_spec⟩
  have last {β δ : Type} {p : P β} {f : β → δ} (h : ∃ v, Eats p [] v) : ∃ w, Eats (p >>= fun x => pure (f x)) [] w := ⟨_, h.choose_spec.last⟩
  exact last (many _ _ fun j => last ⟨_, .orElse rfl⟩)

def record : Record := ⟨didOf desc, replicate 64 0, replicate 64 0, replicate 64 0, replicate 32 0, replicate 2816 0, replicate 1536 0⟩
theorem record_formed : Rl.Formed record := by
  have z (n b : ℕ) (h : 0 < b) : (replicate n 0).length = n ∧ ∀ v ∈ replicate n 0, v < b :=
    ⟨List.length_replicate, fun v hv => List.eq_of_mem_replicate hv ▸ h⟩
  have a := z 2816 1024 (by norm_num)
  have b := z 1536 Common.q (by norm_num [Common.q])
  unfold record
  generalize replicate 2816 0 = u at a ⊢
  generalize replicate 1536 0 = w at b ⊢
  exact ⟨Rl.hashed_length .., rfl, rfl, rfl, rfl, a, b⟩
def cert : Bytes := replicate (4627 * first.N) 0
def party : Keyed first := ⟨[], [], [], ⟨0, by decide⟩, fun _ => replicate 32 0⟩
theorem verifies : Eats (verified crypto desc record.bytes cert) [] (first, record) :=
  Rl.verified_eats set_up record_formed rfl List.length_replicate fun _ _ => rfl

/-- A slice that holds given bytes. -/
theorem slice_of (b : Bytes) (h : b.length < 2 ^ 31) : ∃ s : Slice U8, bytes s.val = b :=
  ⟨.from (b.map fun x => ⟨BitVec.ofFin x⟩) (by have := usize_big; simp; omega), by
    simp [bytes, List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id _)⟩
theorem digest_of (b : Bytes) (h : b.length = 64) : ∃ a : Digest, bytes a.val = b := ⟨arr _ (fix 64 b), (bytes_arr ..).trans (ofFn_fix 64 b h)⟩
end Witness.Keys
open Witness.Keys

/-- The laws on the two schemes can be met, and then start, verify and load of the code give values on some bytes, with a store. -/
theorem Witness.keys (hw : Words64) : ∃ (_ : Keys) (C : Crypto) (desc x cert stored : Slice U8) (ρ : Row) (r : Record) (k : Keyed ρ), Obeys C ∧
    (∃ served, ∀ seed fresh, ∃ y, keygen.KeyGen.start seed served 0#usize desc fresh = ok (.Ok y)) ∧
    (∃ kid g, keygen.verify desc kid x cert = ok (.Ok g) ∧ IsRecord g ρ r) ∧
    ∃ kid s, keygen.load desc (kid, 0#usize) stored cert = ok (.Ok s) ∧ IsStore s ρ r k := by
  let _ := calls
  have held : party.held.length = 6 := by decide +kernel
  have l := Rl.loaded_ok verifies record_formed party (by decide) fun _ _ => List.length_replicate
  obtain ⟨d, hd⟩ := slice_of desc (by rw [desc_length]; norm_num)
  obtain ⟨x, hx⟩ := slice_of record.bytes (by rw [record_formed.length]; norm_num)
  obtain ⟨c, hc⟩ := slice_of cert (by rw [cert, List.length_replicate]; decide)
  dsimp only at l
  generalize e : two party.i ++ _ ++ _ ++ _ = m at l
  obtain ⟨s, hs⟩ := slice_of m (by
    rw [← e]
    simp only [List.length_append, two_length, record_formed.length, tagOf, Rl.hashed_length,
      Rl.flat_length party.seed 32 _ fun _ _ => List.length_replicate, held]; norm_num)
  have ends {α β} {R : α → β → Prop} {p : Result (core.result.Result α Abort)} {v} (h : Glaze.Runs p (some (.ok v)) (Res R)) :
      ∃ a, p = ok (.Ok a) ∧ R a v := by
    obtain ⟨_ | _, e, h⟩ := spec_imp_exists h
    exacts [⟨_, e, h⟩, h.elim]
  obtain ⟨-, a⟩ := loads crypto obeys hw tabulates
  obtain ⟨_, b, -⟩ := generates crypto obeys hw tabulates
  obtain ⟨kid, -, hk⟩ := spec_imp_exists (Kg.kid_spec x)
  have a1 := (a d x c).1 kid
  have a2 := (a d s c).2 kid 0#usize
  obtain ⟨served, hv⟩ := digest_of (didOf desc) (Rl.hashed_length ..)
  rw [hk, hd, hx, hc, underKid, run_bind, run_need, if_pos rfl, Option.bind_eq_bind, Option.bind_some] at a1
  dsimp only at a1
  rw [hk, hd, hx, hc, hs, show (0#usize).val = party.i.val from rfl] at a2
  have v : (verified crypto desc record.bytes cert []).run = some (.ok ((first, record), [])) := by
    have := verifies []; rwa [List.append_nil] at this
  rw [v] at a1
  rw [l] at a2
  have a1 := ends a1
  have a2 := ends a2
  refine ⟨calls, crypto, d, x, c, s, first, record, _, obeys, ⟨served, fun seed fresh => ?_⟩, ⟨kid, a1.imp fun _ h => ⟨h.1, h.2.1⟩⟩, kid, a2⟩
  obtain ⟨y, hy⟩ := begins (bytes seed.val) (bytes fresh.val)
  have b := b seed served 0#usize d fresh
  have hy := hy []
  rw [List.append_nil] at hy
  rw [hd, hv, show (0#usize).val = 0 from rfl, hy] at b
  exact (ends b).imp fun _ h => h.1

end Refine.Pingo
