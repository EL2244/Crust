import Refine.NunatakCores.Proof.Party
import Refine.NunatakCores.Witness.Keys
import Refine.NunatakCores.Witness.Views
/-! # A holder that fits, takes a batch and answers Start -/
noncomputable section
namespace Refine.NunatakCores.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Refine.NunatakCores.Proof Classical
open nunatak_cores.profile (Profile)
open nunatak_cores.party (Party Approval)
open Common (Bytes)

/-- Two of three in the exact form, with one block. -/
def oneBlock : Profile := { twoOfThree with stages := 1#usize }
theorem oneBlock_row : Row oneBlock := ⟨row.row, row.holders, .inl rfl, row.slots, row.approvers⟩
def zero64 : Array U8 64#usize := Array.repeat 64#usize 0#u8
def one {T : Type} (x : T) : alloc.vec.Vec T := copies 1 x (by omega)
theorem one_val {T : Type} (x : T) : (one x).val = [x] := copies_val ..
/-- One attempt of holders 0 and 1, with a new nonce and a new block. -/
def oneOrder : items.Order := ⟨3#u32, 0#u32, one (copies 2 none (by omega))⟩
theorem oneOrder_named : named oneOrder = [[none, none]] := by simp [named, oneOrder, one_val, copies_val]
theorem oneOrder_ordered : Ordered oneBlock oneOrder := by
  have c : carried oneOrder = [] := by simp [carried, oneOrder_named]
  refine ⟨by simp [oneOrder_named], by simp [oneOrder_named, oneBlock], by simp [c], by simp [c], by simp [batchesOf, c, firsts], ?_⟩
  show Approve oneBlock 3 0
  simp [Approve, members, oneBlock, twoOfThree]
theorem signs_zero : Signs oneBlock 0 3 := ⟨by show (members 3).card = 2; decide +kernel, by show 3 < 2 ^ 3; omega, by decide⟩
/-- An item and an attempt of zeros. -/
def zeroItem (part : Usize) (n : ℕ) (h : n ≤ 2 ^ 20) : items.Item := ⟨zero64, 3#u32, 7#u32, part, copies n 0#u32 h, .new _,
  copies (1536 - n) 0#u8 (by omega), copies 1280 0#u8 (by omega)⟩
def zeroAttempt : items.Attempt := ⟨false, copies 1536 0#u32 (by omega), copies 4 (copies 48 0#u64 (by omega)) (by omega),
  copies 2 .ZERO (by omega), copies 2 .ZERO (by omega), (.ZERO, .ZERO), copies 1280 0#i32 (by omega), copies 1280 0#u32 (by omega)⟩
def zeroMade : items.Made := ⟨zero64, .from [(0#usize, zeroItem 0#usize 1280 (by omega)), (1#usize, zeroItem 1#usize 1536 (by omega))]
  (by have := @usize_big; simp; omega), one zeroAttempt⟩

theorem red_zeros (n : ℕ) : Red (List.replicate n 0#u32) := fun x hx => List.eq_of_mem_replicate hx ▸ by decide
theorem zeroAttempt_fits : FitAttempt oneBlock zeroAttempt := by
  have d : deg oneBlock = 2 := by show degree 3 = 2; decide +kernel
  have z := SeedEngine.Proof.isF_zero.1
  refine ⟨?_, ⟨?_, fun v hv => ?_⟩, ⟨?_, fun x hx => ?_⟩, ?_, z, ?_, fun _ => ⟨fun m hm => ?_, ?_, ?_⟩⟩ <;>
    simp only [zeroAttempt, copies_val, List.length_replicate] at *
  · rw [List.eq_of_mem_replicate hv, copies_val, List.length_replicate, d]
  · rfl
  · exact List.eq_of_mem_replicate hx ▸ z
  · rfl
  · rw [List.eq_of_mem_replicate hm]; decide
  · exact red_zeros _

/-- **What a batch leaves can fit:** an order with one attempt, its two new items and the attempt. -/
theorem made_fits : Ordered oneBlock oneOrder ∧ FitMade oneBlock 0 oneOrder zeroMade ∧
    New (⟨[], []⟩ : Memory pool.Flight) oneOrder (bytes zeroMade.digest.val) := by
  have held (part : Usize) (n h) (hp : part.val ≤ 1) (hn : n = if part.val = 0 then 1280 else 1536) : FitHeld oneBlock 0 (zeroItem part n h) :=
    ⟨⟨hp, ⟨by simp only [zeroItem, copies_val, List.length_replicate]; exact hn, by simp only [zeroItem, copies_val]; exact red_zeros _⟩,
      fun _ _ => by simp only [zeroItem, copies_val, List.length_replicate]⟩,
      fun y hy => by simp only [zeroItem, copies_val] at hy; rw [List.eq_of_mem_replicate hy]; decide⟩
  refine ⟨oneOrder_ordered, ⟨fun x hx => ?_, by simp [zeroMade], by simp [zeroMade, one_val, oneOrder_named], fun a ha => ?_⟩, ?_⟩
  · simp only [zeroMade, alloc.vec.Vec.from_val, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨held _ _ _ (by simp) rfl, rfl, rfl⟩
    · exact ⟨held _ _ _ (by simp) rfl, rfl, rfl⟩
  · simp only [zeroMade, one_val, List.mem_singleton] at ha
    exact ha ▸ ⟨zeroAttempt_fits, signs_zero⟩
  · simp [New, Memory.Knows, Memory.names, Memory.keys, batchesOf, firsts, carried, oneOrder_named]

theorem ready_two {φ : Type} (o : items.Order) (g : Bytes) (x y : items.Item) (a : items.Attempt) (hv : a.void = false)
    (hn : namesOf o g 0 = [(g, 0), (g, 1)]) : (Memory.ready o g (⟨[⟨(g, 1), y, .locked⟩, ⟨(g, 0), x, .locked⟩], []⟩ : Memory φ) (a, 0)).attempts =
    [⟨(g, 0), o.signers.val, o.approvers.val, none, [(g, 0), (g, 1)], a, none⟩] := by
  have f0 (s t) : Memory.find (⟨[⟨(g, 1), y, s⟩, ⟨(g, 0), x, t⟩], []⟩ : Memory φ) (g, 0) = some 1 := by simp [Memory.find, List.range_succ]
  have f1 (s t) : Memory.find (⟨[⟨(g, 1), y, s⟩, ⟨(g, 0), x, t⟩], []⟩ : Memory φ) (g, 1) = some 0 := by simp [Memory.find, List.range_succ]
  simp [Memory.ready, hn, hv, Memory.bind, f0, f1, Memory.put, Option.filter, List.zipIdx]
/-- After this pass one attempt is ready. -/
theorem made_passes (φ : Type) : ∃ names, ((⟨[], []⟩ : Memory φ).pass oneOrder zeroMade).attempts =
    [⟨(List.replicate 64 0, 0), 3, 0, none, names, zeroAttempt, none⟩] := by
  have g : bytes zero64.val = List.replicate 64 0 := by simp [zero64, bytes]; rfl
  rw [← g]
  refine ⟨_, .trans ?_ (ready_two oneOrder (bytes zero64.val) (zeroItem 0#usize 1280 (by omega)) (zeroItem 1#usize 1536 (by omega))
    zeroAttempt rfl (by simp [namesOf, oneOrder_named]))⟩
  simp [Memory.pass, zeroMade, one_val]

/-- Start on the one attempt, if it is ready and if it is not. -/
theorem starting (P : Party) (A : Approval) (h : Signer.Under P A) {a : Opened Flying} (e : (memory flying P.pool).attempts = [a])
    (k : a.key = (List.replicate 64 0, 0)) (z : a.approvers = 0) : ∃ m, Signer.signs P A (List.replicate 10 0) =
      some (if a.flight.isSome then .error .Order else
        .ok (topMessage P.share (Signer.layer P) a.signers (first a.key.1 0 (bytes A.message.val)) a.data), m) ∧
      (a.flight = none → ∃ f, m.attempts = [{ a with flight := some f }]) := by
  have found : (memory flying P.pool).attempt (List.replicate 8 0) 0 = some 0 := by
    simp only [Memory.attempt, e, List.findIdx?_cons, k]
    rw [if_pos (by decide +kernel)]
  have ent : Signer.entry P A (memory flying P.pool) (List.replicate 10 0) = some (Signer.start P A (memory flying P.pool) 0 a) := by
    have : ((List.replicate 10 (0 : Fin 256)).drop 1).take 8 = List.replicate 8 0 := rfl
    simp only [Signer.entry, this]
    rw [if_neg (by simp), show ((List.replicate 10 (0 : Fin 256)).getD 9 0).val = 0 from rfl, found]
    simp [e]
  rw [Signer.signs, if_pos h, show (List.replicate 10 0 : Bytes) = 0 :: List.replicate 9 0 from rfl, Signer.entries]
  swap
  · simp
  rw [show (0 :: List.replicate 9 0 : Bytes) = List.replicate 10 0 from rfl, ent, Signer.start]
  rcases f : a.flight with _ | f
  · simp [z, Signer.entries, Signer.fly, e, k]
  · simp


/-- **Under each row, new gives each holder a party that fits.** -/
theorem party [nunatak_cores.Ext] (W : Words64) (p : Profile) (h : Row p) (j : Usize) (hj : j.val < p.n.val) : ∃ sh k P, Party.new sh k = .ok (.Ok P) ∧
    FitParty P ∧ P.share.group.profile = p ∧ P.share.me = j ∧ P.work = none ∧ memory id P.pool = ⟨[], []⟩ := by
  obtain ⟨sh, k, hs, hk, ha, e, e', -⟩ := share p h j hj
  obtain ⟨r, er, hr⟩ := spec_imp_exists ((starts_holds W).2.1 sh k hs hk)
  rcases r with P | why
  · obtain ⟨a, b, -, -, c, d, -⟩ := hr
    exact ⟨sh, k, P, er, a, b ▸ e, b ▸ e', c, d⟩
  · exact absurd ha hr.2

/-- **After a pass, Start gets the top with its 768 bytes.** Control: a second Start on this attempt is refused. -/
theorem answers [nunatak_cores.Ext] (W : Words64) : ∃ (P P' P'' : Party) (A : Approval) (b : Slice U8) (top : alloc.vec.Vec U8),
    FitParty P ∧ memory id P.pool = (⟨[], []⟩ : Memory _).pass oneOrder zeroMade ∧
    Party.sign P A b = .ok (.Ok top, P') ∧ top.val.length = 768 ∧ Party.sign P' A b = .ok (.Err .Order, P'') := by
  obtain ⟨-, -, Q, -, hQ, ep, ej, ew, em⟩ := party W oneBlock oneBlock_row 0#usize (by decide)
  have nil : Q.pool.items.val = [] ∧ Q.pool.attempts.val = [] := by simpa [memory] using em
  have em' : memory flying Q.pool = ⟨[], []⟩ := by simp [memory, nil]
  have go (φ : Type) (ρ : pool.Flight → φ) := spec_imp_exists (((pools_holds φ ρ Q.pool Q.limits).2.2.2.2.2.2.2.2 oneOrder
    (by simp [oneOrder_named]) (by simp [oneOrder_named])).2 zeroMade (by simp [zeroMade, one_val, oneOrder_named])
    (by simp [memory, nil, zeroMade]) (by simp [memory, nil]))
  obtain ⟨r, e1, h1⟩ := go _ id
  obtain ⟨r', e2, h2⟩ := go _ flying
  obtain rfl : r = r' := by simpa [e1] using e2
  rw [em] at h1
  rw [em'] at h2
  obtain ⟨ho, hm, hn⟩ := made_fits
  have hP : FitParty { Q with pool := r } := ⟨hQ.share, hQ.keys, hQ.layer, hQ.limits, by
    show FitMemory Q.share.group.profile Q.share.me.val (memory id r)
    rw [h1, ep, ej]
    exact FitMemory.pass (by have := hQ.pool; rwa [ep, ej, em] at this) ho (by simp [carriedAt, oneOrder_named]) hm hn, by simp [ew]⟩
  let A : Approval := ⟨Q.share.group.kid, Q.share.group.tr, zero64, zero64⟩
  let b : Slice U8 := (copies 10 0#u8 (by omega)).deref
  have eb : bytes b.val = List.replicate 10 0 := by simp [b, copies_val, bytes]; rfl
  obtain ⟨names, ea⟩ := made_passes Flying
  obtain ⟨m, s1, f1⟩ := starting { Q with pool := r } A ⟨rfl, rfl⟩ (h2 ▸ ea) rfl rfl
  obtain ⟨f, f1⟩ := f1 rfl
  obtain ⟨⟨x, P'⟩, e3, h3, e4, e5, hP'⟩ := spec_imp_exists (((signing_holds W).1 _ A b hP).2.2 _ _ (eb ▸ s1))
  obtain ⟨m', s2, -⟩ := starting P' A (by rw [e4]; exact ⟨rfl, rfl⟩) (e5 ▸ f1) rfl rfl
  obtain ⟨⟨y, P''⟩, e6, h6, -⟩ := spec_imp_exists (((signing_holds W).1 _ A b hP').2.2 _ _ (eb ▸ s2))
  rcases x with top | why
  swap
  · cases h3
  rcases y with _ | why
  · cases h6
  cases h6
  refine ⟨_, P', P'', A, b, top, hP, h1, e3, ?_, e6⟩
  have := (lengths_holds Q.share (Signer.layer { Q with pool := r }) 3 (first (List.replicate 64 0) 0 (bytes A.message.val))
    (ep ▸ oneBlock_row) (by rw [ep, ej]; exact signs_zero)).1 zeroAttempt
  rw [← bytes_length, show bytes top.val = _ from h3, this]
  simp [sentBytes, replyBytes]

end Refine.NunatakCores.Witness
