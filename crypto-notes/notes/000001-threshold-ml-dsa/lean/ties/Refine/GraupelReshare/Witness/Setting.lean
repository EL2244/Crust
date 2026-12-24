import Refine.GraupelReshare.Proof.Hash
import Refine.GraupelReshare.Proof.LeadTags
import Refine.Graupel.Witness.Deploy
/-! # The premises can be met, and each state of a run is reached -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
open Refine.Graupel.Witness (ok_of slice bytes_slice fits)
namespace Witness
/-- The call returns Ok z. -/
abbrev Gives {σ : Type} (call : Result (core.result.Result σ graupel.Abort)) (z : σ) : Prop := call = .ok (.Ok z)
/-- There is a setting on the crate's own hashes, with committees of 2 of 3. In it there are messages on which an old
signer passes all its rounds, and on which a new party (in the proof the lowest, which reads streams alone) passes all its rounds, stores a share and, on its expected tags, marks it
or refuses as the last 16 bytes of these tags say. Under the name of this share the same state refuses to store, and the same start refuses. Each share of three parties is marked by some kept record,
which refuses the same share under another number.
The old signer holds a share of the model's set-up, whose handle is the hash of its table. ML-KEM is a stand-in with
a constant secret, the table is zero, and the messages are made to pass the tests, not by other parties. -/
def Reaches : Prop := ∃ (C : Setting) (K : graupel_reshare.Ext), C.X = Hash.own K ∧ Hash.StandardPrf C.F.prf ∧
  (∀ r : C.L.Place, C.L.t r = 2 ∧ C.L.n r = 3) ∧ Refine.Graupel.Hash.StandardHash (fun x => C.F.hash (.inl x)) ∧
  (∃ τ, Hash.StandardHash τ (fun x => C.F.hash (.inr x)) ∧
    ∀ pub T N, C.F.hash (.inl (.sharing pub T N)) = C.F.hash (.inr (.group pub T N (τ pub)))) ∧ Hash.StandardWeights C.W ∧
  (∃ k host old new x₁ seed s₁ x₂ s₂ x₃ m, (∃ y g, C.Keeps (cores (kem := C.M.kem) C.F C.ek C.table y (0, 0)) g k) ∧
    Gives (@graupel_reshare.start_old C.X k host old new x₁ seed) s₁ ∧
    Gives (@graupel_reshare.OldGreeted.join C.X s₁.1 x₂) s₂ ∧ Gives (@graupel_reshare.OldJoined.deal C.X s₂.1 C.loaded.ring x₃) m) ∧
  (∃ host hk i names k old new x₁ seed s₁ x₂ s₂ x₄ s₄ x₅ s₅ x₆ s₆ x₇ s₇, names.val = [] ∧
    Gives (@graupel_reshare.start_new C.X _ host hk i names k C.loaded old new x₁ seed) s₁ ∧
    Gives (@graupel_reshare.NewGreeted.join C.X s₁.1 x₂) s₂ ∧ Gives (@graupel_reshare.NewJoined.add C.X s₂.1 C.loaded.ring x₄) s₄ ∧
    Gives (@graupel_reshare.NewAdded.weigh C.X s₄.1 x₅) s₅ ∧ Gives (@graupel_reshare.NewWeighed.list C.X _ s₅.1 C.loaded x₆) s₆ ∧
    Gives (@graupel_reshare.NewListed.store C.X s₆.1 C.loaded.ring names x₇) s₇ ∧
    (∀ own : Slice (Str 129#usize), (∃ n ∈ own.val, n.val.drop 64 = s₇.1.committee.val ++ [s₇.1.party]) →
      @graupel_reshare.NewListed.store C.X s₆.1 C.loaded.ring own x₇ = .ok (.Err .BadTask) ∧
      @graupel_reshare.start_new C.X _ host hk i own k C.loaded old new x₁ seed = .ok (.Err .BadTask)) ∧
    graupel_reshare.NewStored.finish s₇.2.1 s₇.1 s₇.2.1.expected.val.deref = .ok
      (if AllZero (s₇.2.1.expected.val.val.drop (s₇.2.1.expected.val.length - 16)) then (.Err .Malformed, s₇.1)
      else (.Ok (), { s₇.1 with mark := true }))) ∧
  ∀ k : graupel.key.KeyShare, Sizes k.group → k.group.parties.val = 3 →
    ∃ x y, KeptOk x ∧ graupel_reshare.NewStored.finish x k y = .ok (.Ok (), { k with mark := true }) ∧ ∀ p ≠ k.party,
      graupel_reshare.NewStored.finish x { k with party := p } y = .ok (.Err .BadTask, { k with party := p })
/-- The claim on round 7 fails on a false list of names. For a machine that holds a share and passes no name, the model
drops the run, and the code stores. -/
def Control : Prop := ¬ ∀ (C : Setting) c g r st names (x : Slice U8), c.table = C.table → C.NewListed c g r st → names.val = [] →
  C.Advances c g r (@graupel_reshare.NewListed.store C.X st C.loaded.ring names x)
    (fun m => (∃ l, m = .lists l) ∧ C.Encodes c r (bytes x.val) m) (·.2.2.val.val) (fun _ _ _ => True) (C.failed c r)

/-- The list with no name is true for a machine that holds no share. -/
def noNames : Slice (Str 129#usize) := .from [] (Nat.zero_le _)
theorem stands_nil {C : Setting} {c : Core C.E C.L} {names : Slice (Str 129#usize)} {a} (e : names.val = []) (h : c.held = none) :
    C.Stands c names a := by simp [Setting.Stands, Taken, e, h]
theorem noNames_val : noNames.val = [] := Slice.from_val _ _

/-! ## Messages that pass the model's tests -/
section
variable {C : Setting} {c : Core C.E C.L} {g : Reshare.Ring C.M.kem} {r : ℕ} {o : Role C.L}
theorem advance_ok {σ : Type} {call : Result (core.result.Result σ graupel.Abort)} {Fits sent Next kind other}
    (h : C.Advances c g r call Fits sent Next kind other) (m) (hm : Fits m) {y c'} (e : (C.run c g (advance c r m)).1 = (y, c'))
    (hy : y ≠ .dropped) : ∃ z g', Gives call z ∧ Next c' g' z := by
  obtain ⟨out, e1, e2⟩ := ok_of (h.1 m hm)
  rw [e] at e2
  rcases out with z | k
  exacts [⟨z, _, e1, e2.2⟩, (hy e2.1).elim]
theorem on_ite {n : ℕ} {α : Type} (P : Fin n → Prop) [DecidablePred P] (f : Fin n → α) : On P fun k => if P k then some (f k) else none :=
  fun k => by dsimp only; split <;> simp_all
theorem short {n m : ℕ} (u : Fin n → Option (Fin m → Fin 256)) (h : m * n ≤ 2 ^ 30) : (row (entries u)).length ≤ 2 ^ 30 :=
  (Refine.Graupel.Hash.row_entries_le u).trans h
theorem put_runs (s : Stage C.L) : (c.put r s).runs r = s := by simp [Core.put]
theorem greeted_ok {tid nonce} (h : c.runs r = .greeted o tid nonce) (hme : o.me ∈ members o.q) : ∃ (x : Slice U8), ∃ u caps t rid,
    C.Encodes c r (bytes x.val) (.greetings u caps) ∧
    (C.run c g (advance c r (.greetings u caps))).1 = (.tags t, c.put r (.joined o rid)) := by
  let u : Number → Option Digest := fun k => if k ∈ members o.q then some nonce else none
  let caps : Number → Option Capsule := fun k => if o.q.Keyed o.me k then some 0 else none
  have hu : On (· ∈ members o.q) u := on_ite _ _
  obtain ⟨t, rid, e⟩ : ∃ t rid, (C.run c g (advance c r (.greetings u caps))).1 = (.tags t, c.put r (.joined o rid)) := by
    unfold advance
    simp only [h]
    rw [if_pos ⟨fun k => (hu k).trans Lead.mem_members, if_pos hme, on_ite _ _⟩]
    simp only [run_bind, run_map, run_digest]
    exact ⟨_, _, rfl⟩
  exact ⟨slice (row (entries u) ++ row (entries caps)) (fits (by
    have := short u (by decide); have := short caps (by decide); rw [List.length_append]; omega)), u, caps, t, rid,
    ⟨o, by rw [Setting.role, h]; rfl, hu, on_ite _ _, bytes_slice ..⟩, e⟩
theorem tags_ok (P : Number → Prop) (rid t view) : ∃ (x : Slice U8), ∃ y : Number → Option Key, On (fun k => P k ∧ k ≠ o.me) y ∧
    bytes x.val = row (entries y) ∧ C.run c g (o.heard r P rid t view y) = (True, g) := by
  let y : Number → Option Key := fun k => if P k ∧ k ≠ o.me then some (C.tagOf g r o rid t view k k) else none
  refine ⟨slice (row (entries y)) (fits ((short y (by decide)).trans (by decide))), y, on_ite _ _, bytes_slice .., ?_⟩
  rw [run_heard C c g 0 r o P rid t view y (on_ite _ _)]
  exact Prod.ext (eq_true fun k hk => if_pos hk) rfl
theorem joined_ok {rid} (h : c.runs r = .joined o rid) (hme : o.me.val < 128) : ∃ (x : Slice U8), ∃ y p d,
    C.Encodes c r (bytes x.val) (.tags y) ∧ (C.run c g (advance c r (.tags y))).1 = (.points p d, c.put r .idle) := by
  obtain ⟨x, y, on, hy, hh⟩ := tags_ok (c := c) (g := g) (r := r) (o := o) (fun k => o.q.Old k ∨ o.q.New k) rid .joined rid
  refine ⟨x, y, ?_⟩
  unfold advance; simp only [h]; rw [if_neg (by omega)]
  simp only [run_bind, hh, if_true, run_map]
  exact ⟨_, _, ⟨o, by rw [Setting.role, h]; rfl, fun k => (on k).trans (by simp [hme, or_comm]), hy⟩, rfl⟩
theorem near_ok {rid} (h : c.runs r = .joined o rid) (hme : 128 ≤ o.me.val) (near : o.me.party ∈ Reshare.low (C.L.t o.q.new)) :
    ∃ (x : Slice U8), ∃ t b p, x.length ≤ 2 ^ 30 ∧ C.Encodes c r (bytes x.val) (.points (fun _ => none) t) ∧
      (C.run c g (advance c r (.points (fun _ => none) t))).1 = (.bytes b, c.put r (.added o rid p b)) := by
  have on : On (fun j => j ∈ o.q.signers ∧ o.me.party ∉ Reshare.low (C.L.t o.q.new)) (fun _ : Party => (none : Option Point)) :=
    fun j => by simp [near]
  obtain ⟨x, y, ot, hy, hh⟩ := tags_ok (c := c) (g := g) (r := r) (o := o) o.q.Old rid .dealt rid
  refine ⟨x, y, ?_⟩
  unfold advance; simp only [h]; rw [if_pos ⟨hme, on⟩]
  simp only [run_bind, hh, if_true, run_pure]
  exact ⟨_, _, by rw [Slice.length, ← bytes_length, hy]; exact short y (by decide),
    ⟨o, by rw [Setting.role, h]; rfl, ot, on, by simp [hy, pointsBytes, entries]⟩, rfl⟩
theorem added_ok {rid p b} (h : c.runs r = .added o rid p b) (hme : o.me.party.val < C.L.n o.q.new) : ∃ (x : Slice U8), ∃ l t view w,
    C.Encodes c r (bytes x.val) (.bytes l) ∧
    (C.run c g (advance c r (.bytes l))).1 = (.tags t, c.put r (.weighed o rid view p w)) := by
  let l : ByParty Digest := fun k => if k.val < C.L.n o.q.new then some b else none
  refine ⟨slice (row (entries l)) (fits ((short l (by decide)).trans (by decide))), l, ?_⟩
  unfold advance; simp only [h]; rw [if_pos ⟨on_ite _ _, if_pos hme⟩]
  simp only [run_bind, run_map, run_digest, run_oracle]
  exact ⟨_, _, _, ⟨o, by rw [Setting.role, h]; rfl, on_ite _ _, bytes_slice ..⟩, rfl⟩
theorem weighed_ok {rid view p w} (h : c.runs r = .weighed o rid view p w) (hme : 128 ≤ o.me.val) : ∃ (x : Slice U8), ∃ y v,
    C.Encodes c r (bytes x.val) (.tags y) ∧ (C.run c g (advance c r (.tags y))).1 = (.list v, c.put r (.listed o rid view p.1 v)) := by
  obtain ⟨x, y, on, hy, hh⟩ := tags_ok (c := c) (g := g) (r := r) (o := o) o.q.New rid .weights view
  refine ⟨x, y, ?_⟩
  unfold advance; simp only [h, run_bind, hh, if_true, run_pure]
  exact ⟨_, ⟨o, by rw [Setting.role, h]; rfl, fun k => (on k).trans (by simp [hme.not_gt]), hy⟩, rfl⟩
theorem passes (v : Values) : Passes 2 3 fun k => (if k.val < 3 then some (point k • v) else none).getD 0 := by
  have e : ({j | j.val < 2} : Finset Party) = {0, 1} := by decide +kernel
  have i1 : Ring.inverse (point 0 - point 1) = -1 := by
    rw [show point 0 - point 1 = ((-1 : ZQˣ) : ZQ) by simp [point]; norm_num, Ring.inverse_unit]; simp
  have i2 : Ring.inverse (point 1 - point 0) = 1 := by rw [show point 1 - point 0 = 1 by simp [point]; norm_num, Ring.inverse_one]
  have a (x : ZQ) : ∑ j : Party with j.val < 2, basis point {j | j.val < 2} x j •
      (if j.val < 3 then some (point j • v) else none).getD 0 = x • v := by
    rw [e, sum_pair (by decide), basis, basis, show ({0, 1} : Finset Party).erase 0 = {1} by decide,
      show ({0, 1} : Finset Party).erase 1 = {0} by decide, prod_singleton, prod_singleton, i1, i2, if_pos (by decide),
      if_pos (by decide), Option.getD_some, Option.getD_some, smul_smul, smul_smul, ← add_smul]
    congr 1; simp [point]; ring
  exact ⟨fun k hk => by beta_reduce; rw [a, if_pos hk]; rfl, fun w => by beta_reduce; rw [a]; simp⟩
end

/-! ## The setting -/
def line : Line := ⟨1, fun _ => 2, fun _ => 3⟩
/-- A stand-in for ML-KEM, with a key for each seed and a capsule that shows its coins. -/
def kem : Mlkem := ⟨fun s i => s (.ofNat 64 i), fun _ => True, fun _ u => (fun i => u (.ofNat 32 i), 0), fun _ _ => 0⟩
def vec (x : Bytes) : alloc.vec.Vec U8 := if h : x.length ≤ 2 ^ 30 then .from (unbytes x) (by simpa using fits (by omega)) else .new _
theorem bytes_vec {x : Bytes} (h : x.length ≤ 2 ^ 30) : bytes (vec x).val = x := by rw [vec, dif_pos h]; simp
theorem are_vec {n : ℕ} (x : Fin n → Fin 256) (h : n ≤ 2 ^ 30) : Are (vec (List.ofFn x)).val x := bytes_vec (by rwa [List.length_ofFn])
def calls : graupel_reshare.Ext :=
  { toExt := Refine.Graupel.Hash.own
    ext_public_key s := .ok (vec (List.ofFn (kem.ek (fixed 64 s.val)))), ext_valid_key _ := .ok true
    ext_encapsulate _ c := .ok (some (vec (List.ofFn (kem.encaps 0 (fixed 32 c.val)).1), ⟨arr 32#usize 0⟩))
    ext_decapsulate _ _ := .ok (some ⟨arr 32#usize 0⟩)
    hash_committee := default, hash_reshare_task := default, hash_reshare_id := default, hash_reshare_view := default
    hash_reshare_handle := default, hash_reshare_weights := default, hash_stored_pair_key := default, hash_record := default
    hash_reshare_coin_key := default, hash_reshare_draw := default, hash_pair_key_part := default, hash_echo := default
    hash_reshare_point _ _ _ _ _ _ _ _ := .fail .panic }
def seed (s : Seat line) : Host := fun _ => .ofNat 256 (128 * s.1.val + s.2.val)
def keyOf (s : Seat line) : Capsule := kem.ek (seed s)
def table : Table := ⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0⟩
def cipher (x : Ciphertext) : graupel_fhe.opening.Ciphertext := ⟨⟨(slots_of x.1).choose⟩, ⟨(slots_of x.2).choose⟩⟩
def loaded : graupel.table.Table Unit := ⟨arr 64#usize 0, (), Refine.Graupel.Witness.ring_exists.choose, cipher 0,
  .from (List.ofFn fun z => cipher (zeroRow table z)) (by simp)⟩
def runHash (x : RunInput line) : Digest := (Hash.runInput 0 x).elim 0 fun y =>
  fix 64 (Fips204.Keccak.sha3 64 (Refine.Graupel.Hash.hashBytes y))
theorem runHash_standard : Hash.StandardHash 0 runHash := fun x y h => by unfold runHash; rw [h]; rfl
def signHash (x : HashInput Refine.Graupel.Witness.evaluator) : Digest := match Refine.Graupel.Hash.hashInput x, x with
  | some y, _ => fix 64 (Fips204.Keccak.sha3 64 (Refine.Graupel.Hash.hashBytes y))
  | none, .sharing pub T N => runHash (.group pub T N 0)
  | none, _ => 0
theorem signHash_standard : Refine.Graupel.Hash.StandardHash signHash := fun x y h => by unfold signHash; rw [h]
def weights : (z : Oracles) → z.Ans
  | .inl z => Refine.Graupel.Hash.table Refine.Graupel.Witness.reading z
  | .inr (rid, x) => fun l k => Refine.Graupel.Hash.xof "graupel/reshare-weights" [List.ofFn rid, row (entries x)] (46080 * l.val + k.val)
def setting : Setting where
  E := Refine.Graupel.Witness.evaluator
  X := Hash.own calls
  M := kem
  F := ⟨Sum.elim signHash runHash, Hash.exists_prf.choose⟩
  W := weights
  ek := keyOf
  kems := ⟨fun s => (spec_ok _).2 (are_vec _ (by decide)), fun _ _ _ => (spec_ok _).2 (by simp [kem]),
    fun _ _ _ _ _ => (spec_ok _).2 ⟨_, _, rfl, are_vec _ (by decide), bytes_arr 32#usize _⟩,
    fun _ _ _ _ => (spec_ok _).2 ⟨_, rfl, bytes_arr 32#usize _⟩⟩
  hashes := Hash.hashes _ _ _ _ runHash_standard
  weighs := Hash.weighs _ _ fun _ _ _ _ _ => rfl
  prfs := Hash.prfs _ _ Hash.exists_prf.choose_spec
  sizes _ := by simp [line]
  valid _ _ := trivial
  apart s s' _ _ h := by
    have := congrArg Fin.val (congrFun h 0)
    have a : s.1.val < 2 := s.1.2
    have b : s'.1.val < 2 := s'.1.2
    have := s.2.2; have := s'.2.2
    simp only [keyOf, kem, seed, Fin.val_ofNat] at *
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  table := table
  loaded := loaded
  ring := Refine.Graupel.Witness.ring_exists.choose_spec
  zero z := ⟨cipher (zeroRow table z), by fin_cases z <;> simp [loaded], (slots_of _).choose_spec, (slots_of _).choose_spec⟩
  key_id g x h1 h2 h3 := Hash.group_id _ _ runHash_standard g x _ h1 (by rw [h2]; exact fixed_arr 64#usize _) h3
end Witness
end Refine.GraupelReshare
