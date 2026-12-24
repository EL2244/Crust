import Refine.MoulinSealed.Witness.Round
/-! # A sealed message leaves on both sides -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le span_loop slice_eq array_eq
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority

/-- For all tables and pair keys, a batch of three parties mirrors a process in round 5. The reading codes 256 common parts and 256 private
parts one to one. On each such reply both inner steps send, the premises of the claim seals hold for a message that is not empty, the same
sealed message leaves on both sides, and the batch mirrors the process again. -/
def Departs : Prop := System.Platform.numBits = 64 → ∀ (X : Tables) (keys : Party three → Dig) (hedge : Dig),
  ∃ (R : Reading three) (I : prepare.Program Unit) (D : Sealed.Form three Unit) (l : Sessions.Shares three) (a : Proc three) (s : sealed.party.Prepare Unit)
    (r : Fin 256 → Broadcast three) (tags : Fin 256 → Party three → Sessions.Mac),
  R.X = X ∧ Distinct R ∧ (fun c => R.common (r c)).Injective ∧ (fun d => R.own 0 (tags d)).Injective ∧ Mirrors R 0 keys a s R.listed R.listed ∧
  ∀ c d, ∃ incoming list q, ∃ (m : Octets) (u : Message three),
    let y := innerStep R 0 keys hedge D l a (r c) 0 (tags d) list; let b := nextProc R 0 keys hedge D l a (r c) 0 (tags d) list
    Hands R 0 keys hedge I s incoming (r c) 0 (tags d) (dueAt R 0 keys a) list q ∧ (r c).request.1 = [] ∧ y.1.1 = .sent u ∧ ¬ commits y.2 ∧
    q.1 = .Ok (.Send m) ∧ m.val ≠ [] ∧ bytes m.val = b.bytes 0 D u (R.asks 0 keys hedge (.seeds a.source a.first)) y.1.2 ∧ y.2.batch.isSome ∧ b.waits ∧
    (after s.inner R.listed R.listed).toFinset = taggers b.t b.depth ∧
    ∃ z out s', sealed.party.Prepare.round (X := X.ext) I s incoming = ok (.Ok (.Send out), s') ∧ bytes out.val = closedBytes z ∧
      R.runs 0 keys hedge (a.take 0 D l [] (.reply (r c) 0 (tags d) (dueAt R 0 keys a) list)) = some (.sealed z, b) ∧
      Mirrors R 0 keys b s' R.listed R.listed
theorem value_through {Q Q' : Type} {A : Q → Type} {A' : Q' → Type} {α : Type} (ans : (q : Q') → A' q) (h : (x : Q) → Prog Q' A' (A x)) (p : Prog Q A α) :
    value ans (p.via h) = value (fun x => value ans (h x)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask z k ih => exact (value_bind ans (h z) _).trans (ih _)
def coded (X : Tables) : Reading three := { reading with X := X, common := fun r => [r.sid 0], own := fun _ t => [t 0 0] }
def job : Task three := .batch Finset.univ ⟨0, 0, 0, 0, 0⟩ ⟨4, 0, 0⟩
/-- A run that waits, and sends again on each reply. -/
def waiting : Sessions.Batch three := ⟨0, ⟨job, [{}, {}, {}, {}]⟩, ⟨0, 0, 0⟩, [({}, {})], some fun _ _ => .send {} fun _ _ => .fail, none⟩
def form : Sealed.Form three Unit := ⟨.ret ((), fun _ => true), fun _ _ => 3, ⟨fun _ _ _ => 1, fun _ _ _ _ _ => 7, fun _ _ _ => by decide⟩⟩
def process : Proc three := { t := job, source := (0, 0), nonce := 0, past := [{}, {}, {}], memory := { batch := some waiting } }
def slice (y : Bytes) (h : y.length ≤ 2 ^ 10 := by simp) : Slice U8 := (octets y h).deref
theorem slice_bytes (y h) : bytes (slice y h).val = y := by rw [slice, show (octets y h).deref.val = _ from Slice.from_val .., octets_bytes]
def opened (keys : Party three → Dig) : channel.Channel := { seat with
  group := { seat.group with holders := vecOf [0#usize, 1#usize, 2#usize] }, round := 5#usize, fields := vecOf [heard], listed := vecOf [alloc.vec.Vec.new U8],
  pair_keys := octets (reading.listed.flatMap fun j => List.ofFn (keys j)) (by rw [flat_length]; decide) }
def widths : Std.Array gauss.widths.Gaussian 2#usize := .repeat _ ⟨0#usize, 0#u64⟩
def sizes : params.Params := ⟨0#u32, 0#u32, .Fips204, .repeat _ 0#i64, .repeat _ 0#u64, .repeat _ 0#u64, .repeat _ 0#u64, .repeat _ 0#u64, 0#i32, widths⟩
def batch (keys : Party three → Dig) : prepare.Prepare Unit :=
  ⟨⟨opened keys, ⟨(opened keys).group, 4#usize, .repeat _ 0#usize, 4#usize, sizes, true, .new _⟩, sizes, alloc.vec.Vec.new U8, ⟨arr _ 0, .new _, widths⟩,
      ⟨.new _, .new _, .new _⟩⟩,
    ⟨⟨arr _ 0, .new _⟩, .new _, .repeat _ 0#u8⟩, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new U8, alloc.vec.Vec.new U8, .Early ()⟩
theorem steps_on (ans) (c r handed tags) (hr : r.request.1 = []) : let y := value ans (Sessions.step (V := Unit) form.level 0 [] c process.memory 0 (.inr
    (.reply r handed tags)) : Sessions.Code three _)
    y.1.1 = .sent {} ∧ y.2.phases 0 = none ∧ ∃ b ∈ y.2.batch, b.wait.isSome ∧ b.log.head?.map (·.1.step) = some .other := by
  simp only [Sessions.step, process, hr, ne_eq, not_true_eq_false, if_false, if_true, Sessions.replyBefore, Sessions.hear, waiting, List.head?_cons, value_bind]
  simp only [Bool.false_eq_true, false_and, if_false, Finset.erase_empty, Finset.filter_empty, Finset.min_empty]
  exact ⟨rfl, rfl, _, rfl, rfl, rfl⟩
theorem departs (J : System.Platform.numBits = 64 → ∀ X keys hedge, JoinClaim (coded X) 0 keys hedge sevens form []) : Departs := by
  intro bits X keys hedge
  have hw : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, bits]
  let R := coded X
  let due := R.due 0 keys 0 Finset.univ
  let p := batch keys
  have all : R.listed.toFinset = Finset.univ := show reading.listed.toFinset = Finset.univ by decide
  have z : digest (arr _ 0) = 0 := fixed_arr 64#usize 0
  have da : dueAt R 0 keys process = some due := if_neg (by decide)
  let s : sealed.party.Prepare Unit := ⟨p, ⟨true, octets (List.ofFn due), alloc.vec.Vec.new U8⟩, false⟩
  have M : Mirrors R 0 keys process s R.listed R.listed :=
    ⟨⟨⟨seated.rising, seated.few, seated.old, ⟨rfl, rfl⟩, ⟨fun _ _ => rfl, nofun⟩, rfl, octets_bytes _ (by rw [flat_length]; decide)⟩, nofun,
        by simp [s, p, batch, opened, R, coded, reading], seated.rising, fun _ => rfl, nofun⟩,
      all, by decide, z.symm, z.symm, rfl, by rw [da]; exact ⟨rfl, octets_bytes _ (by simp)⟩, rfl, rfl, rfl⟩
  refine ⟨R, sevens, form, [], process, s, fun c => { sid := fun _ => c }, fun d _ _ => d, rfl,
    show Distinct reading from ⟨by decide, rfl, by decide⟩, fun _ _ e => List.head_eq_of_cons_eq e, fun _ _ e => List.head_eq_of_cons_eq e, M, fun c d => ?_⟩
  let x : Dig := R.asks 0 keys hedge (.hash (.part 0 (fun _ _ => d) (some due)))
  let list : Bytes := R.listed.flatMap fun _ => List.ofFn x
  have ll : list.length = 192 := flat_length ..
  have gr : Grouped reading p.early.ch.group reading.listed [] := ⟨seated.rising, seated.few, seated.old, ⟨rfl, rfl⟩, seated.number⟩
  have size : p.early.ch.group.size = ok 3#usize := by
    obtain ⟨n, e, hn⟩ := spec_imp_exists gr.size_spec
    rw [e, show n = 3#usize from UScalar.eq_of_val_eq hn]
  obtain ⟨q, eq, m, hq, hm⟩ := spec_imp_exists (round_sends hw X (onChannel p { p.early.ch with tail := octets list (by omega) }) (y := slice [1, 0, 0, 0, c,
      d]) rfl rfl
    size rfl (fun e => by simp [onChannel, octets] at e; have := congrArg List.length e; simp [ll] at this) rfl rfl
    (slice_bytes ..))
  obtain ⟨s1, s2, b, s3, s4, s5⟩ := steps_on (fun n => value (R.asks 0 keys hedge) (needs 0 process.rid process.th
    (nextHash R 0 keys hedge process { sid := fun _ => c } fun _ => x) n)) (R.runs 0 keys hedge (process.coins 0 fun _ => c)) { sid := fun _ => c } 0 (fun _
        _ => d) rfl
  rw [← value_through] at s1 s2 s3
  have n2 : (nextProc R 0 keys hedge form [] process { sid := fun _ => c } 0 (fun _ _ => d) fun _ => x).memory.phases 0 = none := s2
  have n3 : (nextProc R 0 keys hedge form [] process { sid := fun _ => c } 0 (fun _ _ => d) fun _ => x).memory.batch = some b := s3
  have H : Hands R 0 keys hedge sevens s (slice ([1, 0, 0, 0, c, d] ++ List.ofFn due ++ list) (by simp [ll])) { sid := fun _ => c } 0 (fun _ _ => d) (dueAt R
      0 keys process)
      (fun _ => x) q := ⟨by rw [da], [1, 0, 0, 0, c, d], slice [1, 0, 0, 0, c, d], octets list (by omega), ⟨by rw [da, slice_bytes]; rfl, rfl⟩, rfl,
    bytes_injective (by rw [bytes_take, slice_bytes, slice_bytes]; rfl), octets_bytes _ (by omega), eq⟩
  have nc : ¬ commits (innerStep R 0 keys hedge form [] process { sid := fun _ => c } 0 (fun _ _ => d) fun _ => x).2 := by
    rw [commits, show (innerStep ..).2.batch = some b from s3]
    cases e : b.log.head? <;> simp [e] at s5 ⊢; simp [s5]
  have waits : (nextProc R 0 keys hedge form [] process { sid := fun _ => c } 0 (fun _ _ => d) fun _ => x).waits := by rw [Proc.waits, n2, n3]; exact s4
  have tg : (after s.inner R.listed R.listed).toFinset = taggers job (nextProc R 0 keys hedge form [] process { sid := fun _ => c } 0 (fun _ _ => d) fun _ =>
      x).depth := by
    rw [Proc.depth, n3]; exact all
  have held : (innerStep R 0 keys hedge form [] process { sid := fun _ => c } 0 (fun _ _ => d) fun _ => x).2.batch.isSome := by
    rw [show (innerStep ..).2.batch = some b from s3]; rfl
  refine ⟨_, _, q, m, {}, H, rfl, s1, nc, hq, fun e => by simp [e] at hm, hm, held, waits, tg, ?_⟩
  obtain ⟨⟨_, s'⟩, e, z, out, h1, h2, h3, h4⟩ := spec_imp_exists ((J bits X keys hedge).seals [] process s _ _ _ _ 0 _ _ q m {} M rfl H rfl s1
    (by rw [if_neg fun u => nc u.2]; exact hq) hm held tg)
  rw [if_neg fun u => nc u.2] at h2 h4
  cases h2
  exact ⟨z, out, s', e, h3, h1.trans (by rw [decide_eq_true fun u => nc u.2]; rfl), h4 waits⟩
end Refine.MoulinSealed
