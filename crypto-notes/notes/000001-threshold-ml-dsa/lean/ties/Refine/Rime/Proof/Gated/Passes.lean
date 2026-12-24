import Refine.Rime.Proof.Session
import Refine.Rime.Proof.KeygenLoops
import Refine.Rime.Proof.Gated.Steps
/-! # session.rs: tags and gates -/
noncomputable section
namespace Rime.Tie.Gated
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Encoding Sess Keygen
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}
variable {x : session.Signer} {g : Group (G φ κ)} {a : Held (G φ κ)}

section
omit [Form]
theorem xor_swap {n : ℕ} (s y z : B n) : xor (xor s y) z = xor (xor s z) y :=
  funext fun i => Fin.ext (by simp only [xor, Nat.xor_assoc, Nat.xor_comm (y i).val])
theorem xor_nil {n : ℕ} (s : B n) : xor s 0 = s := funext fun i => Fin.ext (by simp [xor])
theorem each_ok {Z : Type} (f : Z → Result Z) (h : ∀ x, ∃ y, f x = .ok y) : ∀ l, ∃ m, zeroize.each f l = .ok m
  | [] => ⟨_, rfl⟩
  | x :: l => by
    obtain ⟨y, hy⟩ := h x
    obtain ⟨m, hm⟩ := each_ok f h l
    exact ⟨⟨y :: m.val, by simp [m.property]⟩, by simp only [zeroize.each, hy, hm, bind_tc_ok]⟩
theorem wipe_bytes (v : alloc.vec.Vec U8) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (rime.zeroize.Zeroize.Blanket rime.U8.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ := by
  obtain ⟨m, hm⟩ := each_ok (rime.zeroize.Zeroize.Blanket rime.U8.Insts.ZeroizeDefaultIsZeroes).zeroize (fun _ => ⟨_, rfl⟩) v.val
  simp only [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm, bind_tc_ok, spec_ok]
theorem drop_nil : (0 : B 80).drop 32 48 = 0 := funext fun i => by unfold B.drop B.slice; split <;> rfl
theorem gate_bytes (t : B 80) : (t.drop 32 48).bytes = t.bytes.drop 32 :=
  List.ext_getElem (by simp) fun i h1 h2 => by
    have : i < 48 := by simpa using h1
    simp [B.bytes, B.drop, B.slice, show 32 + i < 80 by omega]
theorem tag_bytes (t : B 80) : (t.take 32).bytes = t.bytes.take 32 :=
  List.ext_getElem (by simp) fun i h1 h2 => by
    have : i < 32 := by simpa using h1
    simp [B.bytes, B.take, B.slice, show i < 80 by omega]
theorem tag_cut (b : Block) : (b.cut 0 80).take 32 = b.cut 0 32 := funext fun i => by
  have := i.isLt
  simp [B.take, B.slice, Block.cut, show i.val < 80 by omega]
theorem foldl_xor {ι : Type} (f : ι → Seed) (y : Seed) : ∀ (l : List ι) (s : Seed),
    l.foldl (fun s j => xor s (f j)) (xor s y) = xor (l.foldl (fun s j => xor s (f j)) s) y
  | [], _ => rfl
  | j :: l, s => by rw [List.foldl_cons, List.foldl_cons, xor_swap, foldl_xor f y l]
/-- The gates of the members of S, in any order. -/
theorem gated_eq {n : ℕ} (S : Finset (Fin n)) (t : Fin n → B 80) (sd : Seed) (l : List (Fin n)) :
    l.foldr (fun j s => xor s ((if j ∈ S then t j else 0).drop 32 48)) sd =
      (l.filter (· ∈ S)).foldl (fun s j => xor s ((t j).drop 32 48)) sd := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldr_cons, ih]
    by_cases c : j ∈ S
    · rw [if_pos c, List.filter_cons_of_pos (by simpa using c), List.foldl_cons, foldl_xor]
    · rw [if_neg c, List.filter_cons_of_neg (by simpa using c), drop_nil, xor_nil]
end
theorem beside_length {S : SignerSet (G φ κ)} {i : Fin ρ.n} (h : i ∈ S.1) : (beside i S).length + 1 = ρ.t := by
  have : S.1.card = ρ.t := S.2
  have := Finset.card_pos.2 ⟨i, h⟩
  rw [beside, listOf_length, Finset.card_erase_of_mem h]; omega
theorem beside_ne {S : SignerSet (G φ κ)} {i j : Fin ρ.n} (h : j ∈ beside i S) : j ≠ i := Finset.ne_of_mem_erase ((mem_listOf ..).1 h)
theorem party_at {l : List U16} {L : List (Fin ρ.n)} (h : AreParties l L) {k : ℕ} (hk : k < L.length) (hk' : k < l.length) :
    IsParty l[k] L[k] := by
  have := congrArg (·[k]?) h
  simpa [IsParty, nats, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk'] using this

variable [X : rime.Ext]
theorem pass_spec (hX : Computes φ O) (h : Ready O x g a) {u w : U16} {j : Fin ρ.n} (hj : j ≠ a.i)
    (e : (u = x.share.i ∧ IsParty w j) ∨ (IsParty u j ∧ w = x.share.i)) (ssid : Array U8 64#usize) :
    session.Signer.pass x u w ssid ⦃ r => bytes r.val = (passAt a j u.val (dig ssid)).bytes ⦄ := by
  have hp : x.share.i.val = a.i.val + 1 := h.party
  unfold session.Signer.pass
  refine spec_bind (Pₘ := fun o => IsParty o j) ?_ fun o ho => spec_bind (h.pair j o ho hj) fun k hk => ?_
  · obtain ⟨rfl, e⟩ | ⟨e, rfl⟩ := e
    · rw [if_pos rfl]; exact (spec_ok _).2 e
    · rw [if_neg fun c => hj (Fin.ext (by have : u.val = j.val + 1 := e; rw [c] at this; omega))]; exact (spec_ok _).2 e
  simp only [lift, bind_tc_ok]
  refine spec_bind (hX.f _ _ _ _ ssid (by simp; scalar_tac) (by simp)) fun y hy => ?_
  have lw : y.val.length = 1 := by simpa using congrArg List.length hy
  step as ⟨blk, hb⟩
  have eb : fixed 136 blk.val = φ.F (a.pairKeys j) 4 u.val (dig ssid) := by
    have := congrArg (·[0]?) hy
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show 0 < y.val.length by omega), Option.map_some] at this
    rw [hb, ← hk, ← show frame.TAG.val = 4 by unfold frame.TAG; rfl]
    simpa using this
  refine spec_mono (cut_spec _ _ _ (by simp)) fun r hr => ?_
  rw [passAt, ← block_cut eb (by simp) (l := r.val) (by simpa using hr), bytes_fixed (n := 80) _ r.property]
variable {S : SignerSet (G φ κ)} {os : Slice U16}
theorem add_gates_spec (hX : Computes φ O) (h : Ready O x g a) (ho : AreParties os.val (beside a.i S)) (ssid : Array U8 64#usize)
    (s : Slice U8) {sd : Seed} (hs : bytes s.val = sd.bytes) : session.Signer.add_gates x x.share.i os ssid s ⦃ r =>
      bytes r.val = (valueAt a S sd (dig ssid)).1.bytes ⦄ := by
  have lo : os.val.length = (beside a.i S).length := by simpa using congrArg List.length ho
  rw [show (valueAt a S sd (dig ssid)).1 = _ from gated_eq (S.1.erase a.i) (fun j => passAt a j (j.val + 1) (dig ssid)) sd _]
  unfold session.Signer.add_gates session.Signer.add_gates_loop
  refine list_loop stepsSize (beside a.i S).length _ (fun k (y : Slice U8) => bytes y.val =
    (((beside a.i S).take k).foldl (fun s j => xor s ((passAt a j (j.val + 1) (dig ssid)).drop 32 48)) sd).bytes) _ _ _ _
    (by simpa using lo) hs (fun i it it' y k hk ei e hy => ?_) fun it it' y e hy => ?_ <;>
    unfold session.Signer.add_gates_loop.body <;> simp only [e, bind_tc_ok]
  swap; · exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_length] at hy⟩
  obtain rfl : i.val = k := by simpa using ei
  step as ⟨u, hu⟩
  have pu : IsParty u (beside a.i S)[i.val] := hu ▸ party_at ho hk (by omega)
  refine spec_bind (pass_spec hX h (beside_ne (List.getElem_mem hk)) (.inr ⟨pu, rfl⟩) ssid) fun w hw => ?_
  unfold gate.PASS gate.GATE
  step as ⟨n, hn⟩
  step as ⟨t, ht, _⟩
  refine spec_bind (xor_spec _ _ (by rw [of_bytes hy, ht]; simp [hn])) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
  rw [hr, hy, List.take_succ_eq_append_getElem hk, List.foldl_append, List.foldl_cons, List.foldl_nil, bytes_xor, gate_bytes, ← pu, ← hw, ht,
    bytes_drop, hn, to_slice_val]
theorem gate_spec (hX : Computes φ O) (h : Ready O x g a) {s : U16} (hs : IsSet s S.1) (hi : a.i ∈ S.1) (ssid : Array U8 64#usize)
    (w : alloc.vec.Vec U8) {sd : Seed} (hw : bytes w.val = sd.bytes) : session.Signer.gate x s ssid w ⦃ r =>
      bytes r.val = valueBytes a.i S (valueAt a S sd (dig ssid)) ⦄ := by
  have := big; have := sizes ρ h.keyed.row.mem; have lb := beside_length hi
  have hp : x.share.i.val = a.i.val + 1 := h.party
  unfold session.Signer.gate
  refine spec_bind (others_in_model (n := ρ.n) (by omega) hs h.party) fun os (ho : AreParties _ (beside a.i S)) => ?_
  have lo : os.val.length = (beside a.i S).length := by simpa only [nats_length, List.length_map] using congrArg List.length ho
  have tn : ρ.t ≤ ρ.n := by have := Finset.card_le_univ S.1; rw [S.2, Fintype.card_fin] at this; exact this
  have pass : gate.PASS.val = 80 := by unfold gate.PASS; rfl
  have head : gate.GATE.val = 48 := by unfold gate.GATE; rfl
  refine spec_bind (Usize.mul_spec (by simp only [pass, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega)) fun n hn => ?_
  simp only [pass, alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hn
  refine spec_bind (Usize.add_spec (by omega)) fun room _ => ?_
  refine spec_bind (extend_spec _ _ (by simpa [deref_val] using w.property)) fun w' hw' => spec_bind (wipe_bytes w) fun _ _ => ?_
  replace hw : bytes w'.val = sd.bytes := by rw [hw', with_capacity_val, deref_val, List.nil_append, hw]
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (add_gates_spec hX h (S := S) (by rw [deref_val]; exact ho) ssid _ (sd := sd) hw) fun y hy => ?_
  unfold session.Signer.put_passes session.Signer.put_passes_loop
  refine spec_mono (grow_loop stepsSize (fun v : alloc.vec.Vec U8 => bytes v.val) (beside a.i S)
    (fun j => (passAt a j (a.i.val + 1) (dig ssid)).bytes) _ _ _ _ (by simpa using lo) (fun i it it' z k hk ei e hz => ?_)
    fun it it' z e => ?_) fun r hr => ?_
  · obtain rfl : i.val = k := by simpa using ei
    unfold session.Signer.put_passes_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index _ i (by rw [deref_val]; omega)) fun u hu => ?_
    have pu : IsParty u (beside a.i S)[i.val] := by
      rw [hu, deref_val, getElem!_pos _ _ (by omega)]; exact party_at ho hk (by omega)
    refine spec_bind (pass_spec hX h (beside_ne (List.getElem_mem hk)) (.inl ⟨rfl, pu⟩) ssid) fun t ht =>
      spec_bind (full_spec _) fun t' ht' => ?_
    have ly := of_bytes hy
    rw [row_length] at hz
    refine spec_bind (extend_spec _ _ (by simp [ht'] at hz ly ⊢; omega)) fun z' hz' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hz', bytes_append, ht', ht, hp]
  · unfold session.Signer.put_passes_loop.body
    simp [e]
  · rw [hr, valueBytes, ← hy]
    refine congrArg₂ _ (by simp) (List.flatMap_congr fun j hj => ?_)
    simp only [valueAt, passes, if_pos ((mem_listOf ..).1 hj)]; rfl
theorem untagged_spec (hX : Computes φ O) (h : Ready O x g a) (ho : AreParties os.val (beside a.i S)) (l : Slice U8) {t : Fin ρ.n → Key}
    (hl : bytes l.val = (beside a.i S).flatMap fun j => (t j).bytes) (ssid : Array U8 64#usize) :
    session.Signer.untagged x x.share.i os l ssid ⦃ r =>
      r.val = leastIn (beside a.i S) fun j => t j ≠ (φ.F (a.pairKeys j) 4 (j.val + 1) (dig ssid)).cut 0 32 ⦄ := by
  have lo : os.val.length = (beside a.i S).length := by simpa using congrArg List.length ho
  have ll := of_bytes hl
  rw [row_length] at ll
  have := l.property
  unfold session.Signer.untagged session.Signer.untagged_loop
  refine first_loop _ _ _ _ (by simpa using lo) (fun i it it' y hk e => ?_) fun it it' y e => ?_ <;>
    unfold session.Signer.untagged_loop.body <;> simp only [e, bind_tc_ok]
  swap; · exact (spec_ok _).2 rfl
  step as ⟨p, hp⟩
  step as ⟨p', hp'⟩
  step as ⟨q, hq⟩
  step as ⟨s, hs, _⟩
  step as ⟨u, hu⟩
  have pu : IsParty u (beside a.i S)[i.val] := hu ▸ party_at ho hk (by omega)
  refine spec_bind (pass_spec hX h (beside_ne (List.getElem_mem hk)) (.inr ⟨pu, rfl⟩) ssid) fun w hw => ?_
  step as ⟨s', hs', _⟩
  refine spec_bind (same_spec _ _) fun b hb => ?_
  have e1 : bytes s.val = (t (beside a.i S)[i.val]).bytes := by
    rw [hs, List.slice, bytes_take, bytes_drop, hl, hp, show q.val - 32 * i.val = 32 by omega, row_slot _ _ (List.getElem?_eq_getElem hk)]
  have e2 : bytes s'.val = ((φ.F (a.pairKeys (beside a.i S)[i.val]) 4 ((beside a.i S)[i.val].val + 1) (dig ssid)).cut 0 32).bytes := by
    rw [← tag_cut, tag_bytes, ← pu, ← show _ = B.bytes (Block.cut _ 0 80) from hw, hs']; simp [List.slice, bytes_take]
  replace hb : b = true ↔ t (beside a.i S)[i.val] = (φ.F (a.pairKeys (beside a.i S)[i.val]) 4 ((beside a.i S)[i.val].val + 1) (dig ssid)).cut 0 32 := by
    rw [hb, decide_eq_true_eq, ← Rust.bytes_inj, e1, e2, inj_B]
  refine spec_ite (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, (if_neg fun w => c (by simpa [hb, UScalar.eq_equiv] using w)).symm⟩
  step as ⟨u', hu'⟩
  exact ⟨_, rfl, by rw [if_pos (by simpa [hb, UScalar.eq_equiv] using c), hu', ← hu]; exact pu⟩
end Rime.Tie.Gated
