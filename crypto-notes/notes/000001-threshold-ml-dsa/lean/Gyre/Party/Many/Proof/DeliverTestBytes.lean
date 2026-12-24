import Gyre.Party.Bridge.Proof.DeliverTestBytes
import Gyre.Party.Many.Proof.AlgebraDeal
import Gyre.Party.Many.Proof.Numbers
import Gyre.Party.Many.Proof.Relay
/-! # The test on bytes: headers, parcels, keys and points as typed values -/
noncomputable section
namespace Gyre.Party.Many.Test
open Gyre.Party.Bridge (Width wd Seed32 bitsOf bytesOf keyOf digestOf digestBytes Sizes length_digestBytes digestBytes_inj)
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Records.Typed (In Head roll coefficients)
open Gyre.Party.Bridge.Test (bytes_key bytes_digest xor_bytes length_cut cut_add cut_all cut_zero chunks)
variable {p : Setup} {κ : Fixed} {K : ℕ} {B : Batch} {com : Reshare.Committee p}

/-! ## Headers and parcels -/
theorem ofFn_sums {f : ℕ} (hf : f ≤ p.f) (v : List Fq) (h : v.length = 16 * (f + 1)) :
    ((List.ofFn fun k : Fin (p.f + 1) => fun e : Fin 16 => v.getD (16 * k.val + e.val) 0).take (f + 1)).map List.ofFn =
      (List.range (f + 1)).map fun j => (v.drop (16 * j)).take 16 := by
  refine List.ext_getElem (by simp; omega) fun k _ hk => ?_
  have hk : k < f + 1 := by simpa using hk
  rw [List.getElem_map, List.getElem_take, List.getElem_ofFn, List.getElem_map, List.getElem_range]
  refine List.ext_getElem (by simp [h]; omega) fun e he _ => ?_
  have he : e < 16 := by simpa using he
  rw [List.getElem_ofFn, List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by dsimp only; omega)]
/-- A header that parses is the bytes of its typed form. -/
theorem bytes_head (hf : B.f = com.f) (le : com.f ≤ p.f) {h : Bytes} (len : h.length = B.headerLen)
    (ok : (unpack h (64 * B.listed.length) (16 * (B.f + 1))).isSome) :
    ((headOf (p := p) B h).digests.map digestBytes).flatten = h.take (64 * B.listed.length) ∧ (headOf (p := p) B h).lines com = h := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ok
  obtain ⟨l, e, -⟩ := unpack_some hv
  have d : ((headOf (p := p) B h).digests.map digestBytes).flatten = h.take (64 * B.listed.length) := by
    rw [← chunks, headOf, List.map_map]
    refine congrArg _ (List.map_congr_left fun k hk => bytes_digest (length_cut ?_))
    have := List.mem_range.1 hk
    rw [len, Batch.headerLen]; omega
  refine ⟨d, ?_⟩
  rw [Head.lines, d]
  simp only [headOf, hv, Option.getD_some]
  rw [← hf, ofFn_sums (hf ▸ le) v l, chunks, ← l, List.take_length, e, ← cut_zero]
  exact (congrArg _ (congrArg (cut h · _) (Nat.zero_add _).symm)).trans ((cut_add ..).symm.trans ((congrArg _ len.symm).trans (cut_all h)))
/-- The sums of a header vanish above the bound of its batch. -/
theorem head_zero (h : Bytes) (e : Fin (p.f + 1)) (he : B.f < e.val) : (headOf (p := p) B h).sums e = 0 := by
  funext k
  simp only [headOf]
  rcases hv : unpack h (64 * B.listed.length) (16 * (B.f + 1)) with _ | v
  · rfl
  · exact List.getD_eq_default _ _ (by rw [Option.getD_some, (unpack_some hv).1]; omega)
theorem head_parses (hf : B.f = com.f) (le : com.f ≤ p.f) {h : Head p} (len : h.digests.length = B.listed.length) :
    (h.lines com).length = B.headerLen ∧ (unpack (h.lines com) (64 * B.listed.length) (16 * (B.f + 1))).isSome := by
  have m : min (com.f + 1) (p.f + 1) = com.f + 1 := by omega
  refine ⟨by rw [Records.Typed.head_length, len, Batch.headerLen, hf, m, mul_comm, mul_comm (com.f + 1)], ?_⟩
  have := unpack_pack (h.digests.map digestBytes).flatten [] (((List.ofFn h.sums).take (com.f + 1)).map List.ofFn).flatten
  rw [List.append_nil, Records.Typed.sums_length, m, Bridge.length_rows (n := 64) (by simp), List.length_map, len, mul_comm, mul_comm (com.f + 1)] at this
  rw [Head.lines, hf, this]; rfl
theorem bytes_parcel {i l : ℕ} (ne : i ≠ l) {b : Bytes} (len : b.length = B.parcelLen i l) (ok : l ∉ B.seeded i → (unpack b parcelHead B.len).isSome) :
    parcelBytes (p := p) κ K (parcelIn κ K B i l b) = b ∧ parcelHead ≤ b.length ∧
      (parcelIn (p := p) κ K B i l b).item.length = if l ∈ B.seeded i then 0 else B.len := Bridge.Test.bytes_parcel (κ := κ) ne len ok

/-! ## Values of the oracles -/
/-- The oracles that a test calls read the typed table. -/
structure Reads (O : Oracles) (gt : (x : In p (primitives p κ K)) → x.Out) : Prop where
  digest : ∀ {x k b}, raw κ K wd (.hash x) = some (.digest, byte k :: b) → Fits κ K (In.hash x) → b.length + 1 < 2 ^ 64 →
    O.digest k b = digestBytes (gt (.hash x))
  view : ∀ {x V k b}, raw κ K wd (.hash x) = some (.view, V ++ byte k :: b) → Fits κ K (In.hash x) → (V ++ byte k :: b).length < 2 ^ 64 →
    O.view V k b = digestBytes (gt (.hash x))
  challenge : ∀ d, O.challenge (digestBytes d) = gt (.coin d)
  kappa : ∀ k sid {i l}, i < 256 → l < 256 → O.keyName (bytesOf k) (digestBytes sid) i l = digestBytes (gt (.kappa k sid i l))
  mask : ∀ f k sid {i l}, i < 256 → l < 256 → ∀ y {ct : Bytes}, ct.length = kemBytes →
    O.keyMask f (bytesOf k) (digestBytes sid) i l (digestBytes y) ct = bytesOf (gt (.mask f k ct sid i l y))
  points : ∀ k sid {i l}, i < 256 → l < 256 → O.points (bytesOf k) (digestBytes sid) i l = nth (gt (.stream k sid i l))
  decaps : O.decapsulate = κ.decapsulate
section Values
variable {gt : (x : In p (primitives p κ K)) → x.Out} {O : Oracles} (hO : Reads O gt) {sid : Digest} (hs : B.sid = digestBytes sid) {i l : ℕ} (hi : i < 256)
include hO hs hi
theorem named_head (h : Bytes) (len : h.length < 2 ^ 62) : B.named O 14 i h = digestBytes (gt (.hash (.head sid i h))) := by
  rw [Batch.named, hs]
  exact hO.digest rfl hi (by simp only [List.length_append, List.length_cons, length_digestBytes]; omega)
theorem gamma_head {h : Bytes} {d : List Digest} (e : (d.map digestBytes).flatten = h.take (64 * B.listed.length))
    (len : d.length < 256) : B.gamma O i h = gt (.coin (gt (.hash (.gamma sid i d)))) := by
  rw [Batch.gamma, Batch.named, hs, ← e, hO.digest (x := .gamma sid i d) (b := digestBytes sid ++ byte i :: _) rfl ⟨hi, len⟩ (by
    rw [List.length_append, List.length_cons, length_digestBytes, Bridge.length_rows (n := 64) (by simp), List.length_map]; omega), hO.challenge]
/-- The key in a seal, as the typed process reads it. -/
def keyIn (gt : (x : In p (primitives p κ K)) → x.Out) (spare : Bool) (seed : Bytes) (sid : Digest) (i l : ℕ) (ct : Bytes) (c : Key) (name : Digest) :
    Option Key :=
  let k : Key := c - gt (.mask spare ((primitives p κ K).opens seed ct) ct sid i l name)
  if gt (.kappa k sid i l) = name then some k else none
variable (hl : l < 256)
include hl
theorem unseal_eq (hκ : Sizes κ) (spare : Bool) (seed : Bytes) {sealed name : Bytes} (h₀ : seed.length = 64)
    (h₁ : sealed.length = sealBytes) (h₂ : name.length = 64) : B.unseal O spare i l seed sealed name =
      (keyIn gt spare seed sid i l (sealed.take kemBytes) (keyOf (cut sealed kemBytes 32)) (digestOf name)).map bytesOf := by
  have ct : (sealed.take kemBytes).length = kemBytes := by rw [List.length_take, h₁]; rfl
  obtain ⟨k, hk, lk⟩ := hκ.decap seed _ h₀ ct
  have opens : (primitives p κ K).opens seed (sealed.take kemBytes) = keyOf k := by
    simp only [primitives, Bridge.prims, Option.mem_def.1 hk, Option.getD_some]
  unfold Batch.unseal keyIn
  rw [hO.decaps, Option.mem_def.1 hk, opens]
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  rw [hs]
  conv_lhs => rw [← bytes_key lk, ← bytes_digest h₂, ← bytes_key (length_cut (b := sealed) (i := kemBytes) (n := 32) h₁.ge)]
  rw [hO.mask _ _ _ hi hl _ ct, xor_bytes, hO.kappa _ _ hi hl]
  simp only [digestBytes_inj]
  split_ifs <;> rfl
theorem stream_eq {r : ℕ} (len : B.len = r + 16) (k : Key) :
    (B.stream O (bytesOf k) i l).length = r + 16 ∧ embed (p := p) r (B.stream O (bytesOf k) i l) = Keyed.spread r (gt (.stream k sid i l)) := by
  rw [Batch.stream, hs, hO.points _ _ hi hl, len]
  refine ⟨by simp, funext fun t => ?_⟩
  have := t.isLt
  simp only [embed, Keyed.spread]
  split_ifs <;> first | rfl | omega | (rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp)
end Values
/-- Under a key with the right name, the member receives the points that the typed process computes, if they give the sum. -/
theorem receive_eq {gt : (x : In p (primitives p κ K)) → x.Out} {O : Oracles} (hO : Reads O gt) {sid : Digest} (hs : B.sid = digestBytes sid)
    (ok : com.Ok) {M : Members p} (hM : ∀ i, (M i).isSome → i ∈ com.members) (hB : B.listed = (roll com M).map (num com)) (card : B.listed.length < 256)
    (hf : B.f = com.f) (many : com.f + 2 ≤ #{i | (M i).isSome}) {r : ℕ} (len : B.len = r + 16) (hr : r ≤ p.rows) {i l : Party p} (hi : (M i).isSome)
    (si : num com i < 256) (sl : num com l < 256) (ne : num com i ≠ num com l) {h b : Bytes} (fits : B.Fits O (num com i) (num com l) h b)
    {k : Key} (hk : gt (.kappa k sid (num com i) (num com l)) = digestOf (cut b sealBytes 64)) :
    let P : Rows p Fq := Keyed.spread r (gt (.stream k sid (num com i) (num com l))) + Keyed.Typed.embed r (parcelIn (p := p) κ K B (num com i) (num com l) b).item
    ∃ v : List Fq, v.length = r + 16 ∧ embed r v = P ∧ B.receive O (num com i) (num com l) h b (bytesOf k) =
      if ∑ e, com.point l ^ e.val • coefficients com M i (headOf (p := p) B h).sums e =
        Engine.total (gt (.coin (gt (.hash (.gamma sid (num com i) (headOf (p := p) B h).digests))))) P then some v else none := by
  intro P
  obtain ⟨f₁, f₂, f₃, -, f₅⟩ := fits
  obtain ⟨-, big, item⟩ := bytes_parcel (p := p) (κ := κ) (K := K) ne f₃ f₅
  obtain ⟨s₁, s₂⟩ := stream_eq hO hs si sl len k
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 f₂
  have lu := (unpack_some hu).1
  obtain ⟨v, hv, v₁, v₂⟩ : ∃ v, (if num com l ∈ B.seeded (num com i) then B.stream O (bytesOf k) (num com i) (num com l) else
      List.zipWith (· + ·) (B.stream O (bytesOf k) (num com i) (num com l)) ((unpack b parcelHead B.len).getD [])) = v ∧ v.length = r + 16 ∧
      embed r v = P := by
    refine ⟨_, rfl, ?_⟩
    simp only [P, parcelIn, typed_embed] at item ⊢
    split_ifs at item ⊢
    · exact ⟨s₁, by rw [s₂]; funext t; simp [embed]⟩
    · exact ⟨by rw [List.length_zipWith, s₁, item, len, min_self], by rw [embed_add r (by rw [s₁, item, len]), s₂]⟩
  refine ⟨v, v₁, v₂, ?_⟩
  have sums := Deal.through_coefficients (i := i) ok hM (by omega) (v := (headOf (p := p) B h).sums) (fun e he => head_zero h e (hf ▸ he)) l
  conv_lhs at sums => simp only [headOf, hu, Option.getD_some]; rw [← hf, ofFn_sums (hf ▸ ok.2.2.2.1) u lu]
  unfold Batch.receive
  dsimp only
  rw [hv, gamma_head hO hs si (bytes_head hf ok.2.2.2.1 f₁ f₂).1 (by simpa [headOf] using card), total_eq hr _ v₁, v₂, hu, Option.getD_some,
    Deal.seeded_readers ok hM hB hf hi many, sums, hs, hO.kappa _ _ si sl, hk,
    bytes_digest (length_cut (by simp only [parcelHead, sealBytes] at *; omega))]
  simp only [true_and, List.ofFn_inj]
  exact if_congr eq_comm rfl rfl

/-! ## The program after a test -/
section Program
open Gyre.Records.Typed (numbers everyone Duty numbers_length)
variable {D : Finset (Party p)}
theorem tape_seated (ok : com.Ok) (hD : D ⊆ com.members) {r : ℕ} (hr : r ≤ p.rows) {v : List (List Fq)} (len : v.length = #D) {x : ℕ}
    (hx : x < r * (#D - com.f)) : tape (numbers com D) v com.f x =
      Reshare.tape com D (fun i => embed r (entry (numbers com D) v (num com i))) x := by
  have row : x / (#D - com.f) < r := Nat.div_lt_of_lt_mul (mul_comm r _ ▸ hx)
  rw [tape, zip_eq (numbers_nodup ok hD) (by rw [len, numbers_length]), List.map_map, sum_numbers, numbers_length, Reshare.tape]
  exact sum_congr rfl fun i _ => by simp only [Function.comp, cast_num, nth_embed_row (row.trans_le hr), if_pos row]
theorem gift_congr {f : ℕ} {τ τ' : ℕ → Fq} (h : ∀ a < 1280 * f, τ a = τ' a) (s1 : Vec 5 Fq) (j : ℕ) : gift f s1 τ j = gift f s1 τ' j := by
  unfold gift
  congr 1
  funext i
  exact congrArg _ (sum_congr rfl fun k hk => by rw [h _ (by have := mem_range.1 hk; have := i.isLt; omega)])
/-- The program of a task on bytes is that of its typed duty, with the gifts in the order of numbers. -/
theorem program_duty (H E) {π : Records.Primitives} {x : Task} {d : Duty p π} (job : d.job = typedJob x)
    (key : (x.sharing.isSome ↔ x.kind ≠ .keygen) ∧ ∀ s ∈ x.sharing, s.rho = d.key.1 ∧ s.t = d.key.2.1)
    (next : x.kind = .reshare → ∃ c ∈ x.target, (everyone d.next.com).map (num d.next.com) = c.all ∧ d.next.com.f = c.f)
    {n : ℕ} (full : x.kind ≠ .sign → x.values ≤ n) (fit : x.kind = .sign → x.fit n ≠ 0) (s1 : Vec 5 Fq) {τ τ' : ℕ → Fq} (h : ∀ a < n, τ a = τ' a) :
    x.program H E n s1 τ = relay (laid d) (Reshare.program x.suite H E n s1 τ' d.kind) := by
  have plain (q : x.kind ≠ .reshare) (c) : relay (laid d) c = c := relay_id (fun u => by
    unfold laid; split
    · rename_i e; rw [job, typedJob] at e; split at e <;> first | exact absurd ‹_› q | cases e
    · rfl) _
  rcases k : x.kind with _ | _ | _
  · have e : d.job = .keygen (byte x.attempts, byte x.atOnce) := by rw [job, typedJob, k]
    rw [plain (by simp [k]), Duty.kind, e, Reshare.program_keygen, ← programIn_congr _ H E h, ← Engine.program_eq]
    exact program_eq H E (task := .keygen) k (fun _ => full (by simp [k])) fit s1 τ
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (key.1.2 (by simp [k]))
    have e : d.job = .sign (digestOf s.name) (x.atOnce - 1) x.attempts := by rw [job, typedJob, k, hs]
    rw [plain (by simp [k]), Duty.kind, e, Reshare.program_sign, ← programIn_congr _ H E h, ← Engine.program_eq]
    exact program_eq H E (task := .sign _ _ _) ⟨k, ⟨s, hs, key.2 s hs⟩, rfl, rfl⟩ (by simp [k]) fit s1 τ
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (key.1.2 (by simp [k]))
    obtain ⟨c, hc, all, f⟩ := next k
    have e : d.job = .reshare (digestOf s.name) (byte x.attempts, byte x.atOnce) := by rw [job, typedJob, k, hs]
    have := full (by simp [k])
    simp only [Task.values, k, Option.mem_def.1 hc, Option.elim_some] at this
    rw [Duty.kind, e, Reshare.program_reshare, if_pos (by omega), relay_moveRest]
    simp only [laid, e, gifts_relaid all]
    simp only [Task.program, k, Option.mem_def.1 hc, Reshare.moveRest, f]
    rw [funext (gift_congr (fun a ha => h a (by omega)) s1)]
end Program
end Gyre.Party.Many.Test
