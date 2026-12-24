import Shamir.Spec.Witnesses
import Shamir.EndToEnd.Menu
import Shamir.Protocol.Sanity
import Rep3.EndToEnd.Streams
import Faest.Proof.Tables.OK
/-! The statements of Shamir/Spec/Witnesses.lean. -/
namespace Faest.Shamir
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined Batch
open List (finRange range)
namespace Kept

def branch : List Instr := [.opening [], .layer [zeroProduct 0], .check, .layer [zeroProduct 1], .check, .opening []]

theorem branch_eq {b} (h : keptListing.Branch b) : b = branch := by
  cases h with | step _ _ h => cases h with | step _ _ h => cases h with | step _ _ h => cases h with | step _ _ h =>
    cases h with | step _ _ h => cases h with | step _ _ h => cases h; rfl

theorem listing_valid : keptListing.Valid secretProgram where
  wellFormed b h := by
    rw [branch_eq h]
    have layer (k before) : (Instr.layer [zeroProduct k]).Allowed secretProgram.inputs secretProgram.coins before := fun p hp => by
      cases List.mem_singleton.1 hp
      refine ⟨fun l hl => ?_, nofun⟩
      simp only [Product.operands, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> exact ⟨fun _ _ _ => by simp [zeroProduct], fun _ _ _ _ => rfl⟩
    refine ⟨fun before i after e => ?_, by decide, ⟨_, rfl, rfl⟩, fun before p after e m => ?_⟩
    · match before, e with
      | [], e => cases e; exact ⟨rfl, nofun⟩
      | [_], e => cases e; exact layer _ _
      | [_, _], e => cases e; trivial
      | [_, _, _], e => cases e; exact layer _ _
      | [_, _, _, _], e => cases e; trivial
      | [_, _, _, _, _], e => cases e; exact ⟨rfl, nofun⟩
      | _ :: _ :: _ :: _ :: _ :: _ :: _, e => simp [branch] at e
    · have : p ∈ products _ := e ▸ List.mem_append_right before (.head after)
      simp only [branch, products, Instr.products, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
        List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl <;> cases m
  computes _ _ _ := rfl

def path : List (Op 5) := keptSettings.path secretProgram.inputs branch

def reading (op : Op 5) : Bool := op matches .input .. | .draw .. | .layer ..
def count : Nat → Nat | 1 => 12 | 6 => 1 | 8 => 14 | 14 => 1528 | 28 => 1 | 30 => 12 | _ => 0
def bitsIn : Op 5 → List (Party × Nat) | .input b _ => b | _ => []
def certOk : Op 5 → Bool
  | .certify _ s _ fresh => s == 11 && bitCount fresh ≤ 128 * 1600
  | _ => true

theorem length_eq : path.length = 47 := by decide +kernel

theorem shape : ∀ r < 47, let op := opAt path r
    (reading op → r ∈ [0, 1, 6, 8, 14, 28, 30]) ∧ op.draws.length = count r ∧ op.products.length ≤ 1 ∧
    op.batches = (if r = 1 then 2048 else 0) ∧ (∀ x ∈ bitsIn op, x.2 = 0) ∧ (r = 6 ∨ r = 28 → ∀ e ∈ op.draws, e.2.size ≤ 2) := by decide +kernel

def rising : Nat → List Nat → Bool | _, [] => true | a, b :: l => a < b && rising b l

theorem rising_nodup : ∀ l a, rising a l → l.Nodup ∧ ∀ x ∈ l, a < x
  | [], _, _ => ⟨.nil, nofun⟩
  | b :: l, a, h => by
    simp only [rising, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨u, v⟩ := rising_nodup l b h.2
    exact ⟨List.nodup_cons.2 ⟨fun m => Nat.lt_irrefl _ (v _ m), u⟩, List.forall_mem_cons.2 ⟨h.1, fun x m => Nat.lt_trans h.1 (v x m)⟩⟩

theorem early : ∀ r < 15, ∀ id ∈ (opAt path r).taken, id ∈ (path.take r).flatMap Op.stocked := by decide +kernel
theorem taken : path.flatMap Op.taken = (path.take 15).flatMap Op.stocked := by decide +kernel
theorem stocked : path.flatMap Op.stocked = (path.take 15).flatMap Op.stocked := by decide +kernel
theorem nodup : ((path.take 15).flatMap Op.stocked).Nodup := (rising_nodup _ 0 (by decide +kernel)).1
theorem certs : path.all certOk = true := by decide +kernel

def Form : Op 5 → Prop
  | .certify _ _ w fresh => w = ⟨.plain (bitCount fresh), (256 + ·)⟩
  | .layer ps king _ u => (∃ k, king = .each k) ∧ u.hashed = .plain 0 ∧ Three.maskedOf ps = []
  | _ => True

theorem forms : ∀ op ∈ path, Form op := by
  have cert (before m a b) : ∀ op ∈ keptSettings.certify before m a b, Form op := by simp [Settings.certify, Form, keptSettings]
  have rev (b) (op : Op 5) (h : Form op) : ∀ o ∈ reveal b op, Form o := by cases b <;> simp [reveal, h] <;> trivial
  have check (before) : ∀ op ∈ keptSettings.ops secretProgram.inputs before .check, Form op := fun op h => by
    simp only [Settings.ops, Settings.stage, List.mem_append, List.mem_flatMap, List.mem_cons] at h
    rcases h with ⟨m, -, h | rfl | h⟩ | rfl | h
    · split at h
      · exact cert _ _ _ _ _ h
      · split at h
        · cases h
        · exact cert _ _ _ _ _ h
    · trivial
    · split at h
      · exact rev _ _ (by trivial) _ h
      · cases List.mem_singleton.1 h; trivial
    · trivial
    · exact rev _ _ (by trivial) _ h
  have opening (before) : ∀ op ∈ keptSettings.ops secretProgram.inputs before (.opening []), Form op := fun op h => by
    rcases List.mem_append.1 h with h | h
    · split at h
      · cases h
      · exact cert _ _ _ _ _ h
    · exact rev _ _ (by trivial) _ h
  have layer (before k) : ∀ op ∈ keptSettings.ops secretProgram.inputs before (.layer [zeroProduct k]), Form op :=
    List.forall_mem_cons.2 ⟨⟨⟨fun _ b => if before.length = 1 then (if b = 0 then 0 else 2) else 3, rfl⟩, rfl, rfl⟩, List.forall_mem_cons.2 ⟨trivial, nofun⟩⟩
  simp only [path, branch, Settings.path, Settings.opsFrom, List.forall_mem_cons, List.forall_mem_append]
  exact ⟨trivial, opening _, layer _ _, check _, layer _ _, check _, opening _, nofun⟩

theorem supply : ∀ r ∈ [0, 1, 6, 8, 14, 28, 30], (opAt path r).supply = keptSupply r := by
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> with_unfolding_all rfl

theorem beyond {r} (h : 47 ≤ r) : opAt path r = .take [] := by simp [opAt, length_eq, h]

theorem drawing {r t e} (h : (opAt path r).draws[t]? = some e) : r ∈ [1, 6, 8, 14, 28, 30] ∧ t < count r ∧
    (opAt path r).supply = keptSupply r ∧ (r = 6 ∨ r = 28 → e.2.size ≤ 2) := by
  have l : r < 47 := Nat.lt_of_not_le fun le => by rw [beyond le] at h; cases h
  obtain ⟨a, b, -, -, -, c⟩ := shape r l
  have rd : reading (opAt path r) := by generalize opAt path r = op at h; cases op <;> first | rfl | cases h
  have t' : t < count r := b ▸ (List.getElem?_eq_some_iff.1 h).1
  refine ⟨?_, t', supply r (a rd), fun x => c x e (List.mem_of_getElem? h)⟩
  rcases List.mem_cons.1 (a rd) with rfl | m
  · cases t'
  · exact m

theorem count_le (r) : count r ≤ 2048 := by unfold count; split <;> decide

theorem spot {G : Committee 5} (ν : G.ν = 3) {r s F t k p} (h : G.Reads (opAt path r) s F t k p) :
    r < 47 ∧ t < 2048 ∧ k < 5 ∧ p < 5 ∧ (opAt path r).supply = keptSupply r := by
  have rd : reading (opAt path r) := by
    have := Set.reading_of h
    generalize opAt path r = op at this; cases op <;> first | rfl | cases this
  have l : r < 47 := Nat.lt_of_not_le fun le => by rw [beyond le] at rd; cases rd
  obtain ⟨a, b, c, d, e, -⟩ := shape r l
  have := count_le r
  refine ⟨l, ?_, by cases h <;> omega, by cases h <;> omega, supply r (a rd)⟩
  cases h with
  | input p x m => rw [x] at e; have := e _ m; simp only at this; omega
  | own | share | pad => split at d <;> omega
  | group _ _ x | additive _ _ _ x | zero _ _ x => have := (List.getElem?_eq_some_iff.1 x).1; omega

theorem fits (seeded roles hash) : Committee.Fits ⟨shamir 5, seeded, roles, hash⟩ (2 ^ 29) path := by
  refine ⟨fun r s F t k p h z hz m hm => ?_,
    apart_of_places (fun r _ t k p => 128 * (((r * 2048 + t) * 5 + k) * 5 + p)) (fun r s F t k p h => by rw [(spot rfl h).2.2.2.2]; rfl)
      fun r r' s F F' t t' k k' p p' h h' ne => ?_,
    fun _ r t e h z hz o ho => ?_, fun _ => once_of_origins (fun r t => ((keptSupply r).origin t 0).headD ⟨0, 0, 0, 0⟩) (fun r t e h => ?_)
      fun r r' t t' e e' h h' ne => ?_,
    fun ps k u m p _ w => by obtain ⟨⟨k, rfl⟩, -⟩ := forms _ m; exact Kings.each_pieces ..,
    fun ps k v u m => by obtain ⟨-, a, b⟩ := forms _ m; rw [a, b]; exact Layout.plain_keeps (Nat.le_refl _), by rw [stocked]; exact nodup, by rw [taken]; exact nodup, fun r id m => ?_, fun c s mono fresh m => ?_⟩
  · obtain ⟨a, b, c, d, e⟩ := spot rfl h
    have := F.size_le
    have : 128 * (((r * 2048 + t) * 5 + k) * 5 + p) + F.size ≤ 536870912 := by omega
    rw [e] at hm
    obtain rfl := List.mem_singleton.1 hm
    omega
  · obtain ⟨a, b, c, d, e⟩ := spot rfl h
    obtain ⟨a', b', c', d', e'⟩ := spot rfl h'
    have := F.size_le; have := F'.size_le
    simp only [Apart, ne_eq, Prod.mk.injEq] at *; omega
  · obtain ⟨a, b, c, d⟩ := drawing h
    have := e.2.size_le
    have one : (opAt path 1).batches = 2048 := (shape 1 (by decide)).2.2.2.1
    have bat : (shamir 5).batch = 9 := rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at a
    rw [c] at ho
    obtain rfl := List.mem_singleton.1 ho
    rcases a with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [count, one, bat] at * <;> omega
  · obtain ⟨a, b, c, d⟩ := drawing h
    have := e.2.size_le
    refine ⟨by rw [c]; rfl, ?_⟩
    simp only [keptSupply, Origin.onwards, List.headD_cons]
    split <;> omega
  · obtain ⟨a, b, c, d⟩ := drawing h
    obtain ⟨a', b', c', d'⟩ := drawing h'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at a a'
    clear h h' c c'
    rcases a with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases a' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [keptSupply, Origin.onwards, count, Apart] at * <;> omega
  · by_cases l : r < 15
    · exact early r l id m
    by_cases l' : r < 47
    · have : id ∈ path.flatMap Op.taken := List.mem_flatMap.2 ⟨_, by simp [opAt, length_eq, l'], m⟩
      obtain ⟨o, a, b⟩ := List.mem_flatMap.1 (by rwa [taken] at this)
      exact List.mem_flatMap.2 ⟨o, (List.take_subset_take_left _ (by omega)) a, b⟩
    · rw [beyond (by omega)] at m; cases m
  · have := List.all_eq_true.1 certs _ m
    simp only [certOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    obtain ⟨rfl, a⟩ := this
    obtain rfl : mono = _ := forms _ m
    refine ⟨by decide, Layout.plain_keeps (Nat.le_refl _), fun j h => ?_⟩
    simp only [Layout.plain] at h ⊢
    exact ⟨by omega, by omega, fun j' h' e => by omega⟩

end Kept

theorem keptValid : KeptValid := fun seeded roles hash =>
  ⟨Kept.listing_valid, fun _ _ _ => Three.plainPlanValid _, fun _ h => Kept.branch_eq h ▸ Kept.fits seeded roles hash⟩

namespace Mixed

/-- The bits that make the coordinates of `v`. -/
def bits (v : K) (i : Nat) : Bool := if i = 0 then K.coord v 0 ^^ K.coord v 1 else i = 1 && K.coord v 1

theorem gather_bits (v : K) {α} (sums : Sums α) (x : α → Bool) (f : Nat → α) (h : ∀ b, sums b = (mixed 0 b).map f)
    (hx : ∀ i, i < 2 → x (f i) = bits v i) : gather .F4 sums x = Subfield.F4.proj v := by
  have a := hx 0 (by decide); have b := hx 1 (by decide)
  refine Subfield.decode_congr _ fun i hi => ?_
  rw [getD_sums _ _ hi, h]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by have : i < 2 := hi; omega
  all_goals simp [mixed, a, b, bits, Subfield.encode, Subfield.size, List.range_succ]

theorem keeps : Layout.Keeps ⟨1, fun _ => mixed 0⟩ 2 := fun x y hx hy e => by
  have e := congrArg (Subfield.big.encode <| ·.headD 0) e
  simp only [Layout.elements, List.range_one, List.map_cons, List.headD_cons, Layout.element, gather] at e
  rw [Subfield.encode_decode _ (by simp), Subfield.encode_decode _ (by simp)] at e
  have e (b) (h : b < 128) := List.map_inj_left.1 e b (List.mem_range.2 h)
  have a := e 0 (by omega)
  have b := e 1 (by omega)
  simp only [mixed, List.foldr_cons, List.foldr_nil, Bool.xor_false, Nat.zero_add] at a b
  rw [b, Bool.xor_left_inj] at a
  refine List.ext_getElem (hx.trans hy.symm) fun i h h' => ?_
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simpa [h, h'] using a
  · simpa [h, h'] using b

theorem step (s r) : (r = 0 ∧ opAt (mixedPath s) r = .draw [(.wire (.mask []), .F4)] (mixedSupply s 0)) ∨
    (r = 2 ∧ opAt (mixedPath s) r = .layer [{ zeroProduct 0 with masked := true }] (.each fun _ _ => 0) false (mixedSupply s 2)) ∨
    ((opAt (mixedPath s) r).draws = [] ∧ (opAt (mixedPath s) r).products = [] ∧ (opAt (mixedPath s) r).batches = 0 ∧
      ∀ b u, opAt (mixedPath s) r ≠ .input b u) := by
  match r with
  | 0 => exact .inl ⟨rfl, rfl⟩
  | 1 => exact .inr (.inr ⟨rfl, rfl, rfl, nofun⟩)
  | 2 => exact .inr (.inl ⟨rfl, rfl⟩)
  | _ + 3 => exact .inr (.inr ⟨rfl, rfl, rfl, nofun⟩)

def lane : StreamId 3 → Nat | .group _ => 0 | _ => 2

/-- What is read: in steps 0 and 2 only, under the first index, and with small indices. -/
theorem spot {G : Committee 3} (ν : G.ν = 2) {r s F t k p} (h : G.Reads (opAt (mixedPath G.seeded) r) s F t k p) :
    (opAt (mixedPath G.seeded) r).supply = mixedSupply G.seeded r ∧ (r = 0 ∨ r = 2) ∧ t = 0 ∧ k < 4 ∧ p < 4 ∧
      (G.seeded → F = .F4 ∧ p = 0 ∧ k = if r = 2 then 3 else lane s) := by
  rcases step G.seeded r with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨a, b, c, d⟩
  · rw [e] at h ⊢
    refine ⟨rfl, .inl rfl, ?_⟩
    cases h with
    | input _ x => cases x
    | own _ _ x | share _ _ _ _ x | pad _ _ _ x =>
      simp only [Op.batches, mixedSupply] at x
      cases hs : G.seeded <;> simp [hs] at x ⊢; omega
    | @group t e _ _ x | @additive t e _ _ _ x =>
      match t, x with
      | 0, x => obtain rfl := Option.some.inj x; simp [ν, lane]
    | zero _ _ x => cases x
  · rw [e] at h ⊢
    refine ⟨rfl, .inr rfl, ?_⟩
    cases h with
    | input _ x => cases x
    | own _ _ x | share _ _ _ _ x | pad _ _ _ x =>
      simp only [Op.batches, mixedSupply] at x
      cases hs : G.seeded <;> simp [hs] at x ⊢; omega
    | group _ _ x | additive _ _ _ x => cases x
    | @zero t q _ _ x =>
      match t, x with
      | 0, x => obtain rfl := Option.some.inj x; simp [ν, zeroProduct]
  · cases h with
    | input _ x => exact absurd x (d _ _)
    | own _ _ x | share _ _ _ _ x | pad _ _ _ x => omega
    | group _ _ x | additive _ _ _ x => rw [a] at x; cases x
    | zero _ _ x => rw [b] at x; cases x

theorem drawn {s r t e} (h : (opAt (mixedPath s) r).draws[t]? = some e) : r = 0 ∧ t = 0 ∧ e.2 = .F4 := by
  rcases step s r with ⟨rfl, x⟩ | ⟨rfl, x⟩ | ⟨a, -⟩
  · rw [x] at h
    match t, h with
    | 0, h => obtain rfl := Option.some.inj h; exact ⟨rfl, rfl, rfl⟩
  · rw [x] at h; cases h
  · rw [a] at h; cases h

end Mixed

theorem mixedFits : MixedFits := fun seeded roles hash => by
  refine ⟨fun r s F t k p h b hb m hm => ?_, ?_, fun hs r t e h b hb o ho => ?_, fun hs v => ?_, fun ps k u m => ?_, fun ps k via u m => ?_,
    List.nodup_nil, List.nodup_nil, fun r id m => ?_, fun c s w fresh m => ?_⟩
  · obtain ⟨e, hr, -, hk, hp, -⟩ := Mixed.spot rfl h
    have := F.size_le
    rw [e] at hm
    cases seeded <;> simp only [mixedSupply, consecutive, mixed, Bool.false_eq_true, ite_true, ite_false] at hm
    · obtain rfl := List.mem_singleton.1 hm; omega
    · split at hm <;> simp at hm <;> omega
  · cases seeded
    · refine apart_of_places (fun r _ _ k p => 128 * (4 * (4 * r + k) + p)) (fun r s F t k p h => by rw [(Mixed.spot rfl h).1]; rfl)
        fun r r' s F F' t t' k k' p p' h h' ne => ?_
      obtain ⟨-, a, b, c, d, -⟩ := Mixed.spot rfl h
      obtain ⟨-, a', b', c', d', -⟩ := Mixed.spot rfl h'
      have := F.size_le; have := F'.size_le
      simp only [Apart, ne_eq, Prod.mk.injEq] at *; omega
    · refine fun v => ⟨fun s m => if m < 2 then Mixed.bits (v 0 s 0 (Mixed.lane s) 0) m else Mixed.bits (v 2 s 0 3 0) (m - 2),
        fun r s F t k p h => ?_⟩
      obtain ⟨e, hr, rfl, -, -, x⟩ := Mixed.spot rfl h
      obtain ⟨rfl, rfl, rfl⟩ := x rfl
      rw [e]
      refine Mixed.gather_bits _ _ _ (r + ·) (fun b => ?_) fun i hi => ?_
      · simp only [mixedSupply, ite_true, mixed]; split <;> simp
      · rcases hr with rfl | rfl <;> simp [hi, Nat.not_lt.2 (Nat.le_add_right 2 i)]
  · obtain ⟨rfl, rfl, -⟩ := Mixed.drawn h
    obtain rfl : seeded = false := hs
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 ho
    exact ⟨Nat.zero_le _, Nat.one_pos, (by decide : 0 < (shamir 3).batch)⟩
  · refine ⟨fun _ _ _ => ⟨bvOfFn 128 (Mixed.bits (v 0 0))⟩, fun r t e h => ?_⟩
    obtain ⟨rfl, rfl, e⟩ := Mixed.drawn h
    rw [e]
    exact Mixed.gather_bits _ _ _ (⟨0, 0, 0, ·⟩) (fun _ => rfl) fun i hi => by simp only [getLsbD_bvOfFn]; simp [show i < 128 by omega]
  · simp [mixedPath] at m
  · simp only [mixedPath, List.mem_cons, reduceCtorEq, false_or, Op.layer.injEq, List.not_mem_nil, or_false] at m
    obtain ⟨rfl, -, -, rfl⟩ := m
    exact Mixed.keeps
  · match r, m with
    | 0, m | 1, m | 2, m | _ + 3, m => cases m
  · simp only [mixedPath, List.mem_cons, reduceCtorEq, false_or, or_false, Op.certify.injEq, List.not_mem_nil] at m
    obtain ⟨-, rfl, rfl, rfl⟩ := m
    exact ⟨by decide, Mixed.keeps, fun j h => ⟨Nat.one_pos, Nat.one_lt_two, fun j' h' _ => by simp only at h h'; omega⟩⟩

namespace E2E

def closed (t : Nat) (h : 0 < 2 * t - 1) (dealt : Bool) : Scenario where
  G := ⟨faest .em128f (ParamSet.regenTables .em128f) true, 2 * t - 1, t, t - 1, false⟩
  someone := ⟨0, h⟩
  H := shakeHash _
  prf := ⟨fun _ _ => ⟨default, default, default, default⟩, fun _ _ => default⟩
  seedLabel _ := []
  pairLabel _ := []
  counter := BitVec.ofNat 128
  dealt := dealt
  retries := 63
  d := 0
  ids := []
  length := streamBits .em128f
  hash _ := (0, 0)
  protocol _ _ _ _ _ _ := .stop
  corrupt := (finRange _).take (t - 1)
  qp := 2 ^ 32

theorem closedDeployments : ClosedDeployments := fun t ht dealt seeded via parts => by
  have h : 2 ≤ t ∧ t ≤ 11 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; omega
  have p : 0 < 2 * t - 1 := by omega
  have len : (closed t p dealt).corrupt.length = t - 1 := by simp [closed]; omega
  have := deploymentExists (closed t p dealt) .em128f _ true _ t _ rfl rfl (by dsimp only [closed]; exact isShake_shakeHash _) h.1
    (Nat.le_refl _) (by omega) (by omega) (show 63 < 64 by omega) rfl seeded via parts
  refine ⟨closed t p dealt, _, rfl, regenTables_ok .em128f true, by dsimp only [closed], rfl, (List.nodup_finRange _).sublist (List.take_sublist ..), len, rfl, rfl, rfl,
    Rep3.E2E.binary_injective (by decide),    this.1, this.2.1, ⟨finRange _, Vector.ofFn fun q => ⟨q.val, by have : q.val < t := q.isLt; show _ < 2 * t - 1; omega⟩, 1024, false, false, false⟩, ?_, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  clear len this
  rcases ht with rfl | rfl <;> cases dealt <;> revert p h <;> decide +kernel

end E2E
end Faest.Shamir
