import Refine.Gyre.Proof.Task
/-! # transport.rs: sealed keys, links and objections -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Common gyre Rust
open _root_.Gyre Classical
set_option linter.unusedSectionVars false

variable [X : Ext] {O : Party.Oracles}
theorem seal_bytes_spec (hA : Answers O) : transport.SEAL_BYTES ⦃ n => n.val = 1600 ⦄ := by
  unfold transport.SEAL_BYTES; step*
theorem objection_bytes_spec : transport.OBJECTION_BYTES ⦃ n => n.val = 4629 ⦄ := by
  unfold transport.OBJECTION_BYTES
  have sb : task.ID_SIG_BYTES.val = 4627 := by unfold task.ID_SIG_BYTES; rfl
  step*
@[step] theorem link_to_spec (link : Array U8 64#usize) (key : Slice U8) (hA : Answers O) :
    transport.link_to link key ⦃ r => r.map (fun a => (bytes a.1.val, bytes a.2.val.val)) = Party.linkTo O (bytes link.val) (bytes key.val) ∧
      ∀ a ∈ r, a.1.val.length = 1568 ⦄ := by
  unfold transport.link_to
  step as ⟨a, ea⟩; step as ⟨c, ec⟩
  refine spec_mono (encapsulate_spec hA key c) fun r h => ?_
  rwa [ec, ea, of_link_key_val] at h
@[step] theorem link_record_spec (me : task.Identity) (link purpose : Array U8 64#usize) (hedge : Array U8 64#usize)
    (hA : Answers O) :
    transport.link_record me link purpose hedge ⦃ v =>
      bytes v.val = Party.linkRecord O (identity me (bytes hedge.val)) (bytes link.val) (bytes purpose.val) ⦄ := by
  unfold transport.link_record
  have big := @usize_big
  step as ⟨a, ea⟩; step as ⟨k0, ek0⟩; step as ⟨k, ek, lk⟩
  refine spec_bind (link_statement_spec purpose k.deref (by rw [deref_val]; omega) hA) fun d ed => ?_
  step as ⟨s, es⟩
  have ls : s.val.length = 4627 := by rw [← bytes_length, es, sign_length hA]
  step as ⟨v, ev⟩
  · rw [deref_val]; omega
  rw [ev, bytes_append, deref_val, es, ed, deref_val, ek, ek0, ea, link_bytes, identity_sign_eq]; rfl
theorem xor_spec (a b : Array U8 32#usize) : transport.xor a b ⦃ r => bytes r.val = Party.xor (bytes a.val) (bytes b.val) ⦄ := by
  unfold transport.xor transport.xor_loop
  refine spec_mono (fill_loop _ (fun j (x : U8) => x = a.val[j]! ^^^ b.val[j]!) _ _ _ (by simp) (by simp) ?_ ?_) fun r h => ?_
  · intro i it it' x _ hi e _ _
    have hi : i.val < 32 := by simpa using hi
    simp only [transport.xor_loop.body, e, bind_tc_ok]
    step as ⟨u, eu⟩; step as ⟨v, ev⟩; step as ⟨w, ew⟩
    have : w = a.val[i.val]! ^^^ b.val[i.val]! := by
      rw [getElem!_pos a.val _ (by scalar_tac), getElem!_pos b.val _ (by scalar_tac), ← eu, ← ev]
      exact UScalar.eq_of_val_eq (by simpa using ew)
    refine spec_bind (Array.update_spec x i w (by scalar_tac)) fun y ey => (spec_ok _).2 (by rw [ey, this])
  · intro it it' x e
    simp [transport.xor_loop.body, e]
  · refine List.ext_getElem (by simp [Party.xor]) fun j h1 h2 => ?_
    have hj : j < 32 := by simpa using h1
    have := h.1 j (by simp) (by simpa using hj)
    rw [getElem!_pos r.val _ (by scalar_tac), getElem!_pos a.val _ (by scalar_tac), getElem!_pos b.val _ (by scalar_tac)] at this
    simp only [Party.xor, bytes, List.getElem_map, List.getElem_zipWith, this]
    refine Fin.ext ?_
    show _ = ((a.val[j]'(by scalar_tac)).val ^^^ (b.val[j]'(by scalar_tac)).val) % 256
    rw [Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) (by scalar_tac) (by scalar_tac))]
    simp [byte]
theorem transport_mask_spec (spare : Bool) (k : Array U8 32#usize) (c : Slice U8) (s : deal.Shape) (i l : U32) (n : Array U8 64#usize)
    (hA : Answers O) : transport.mask spare k c s i l n ⦃ r =>
      bytes r.val = O.keyMask spare (bytes k.val) (bytes s.session.val) i.val l.val (bytes n.val) (bytes c.val) ⦄ := by
  unfold transport.mask
  cases spare
  · exact key_mask_spec hA ..
  · exact spare_mask_spec hA ..
theorem put_seal_spec (out : alloc.vec.Vec U8) (s : deal.Shape) (B : Party.Batch) (hs : BatchIs s B) (i l : U32)
    (seed : Array U8 32#usize) (spare : Bool) (o : Option (alloc.vec.Vec U8 × zeroize.Zeroizing (Array U8 32#usize))) (ho : ∀ a ∈ o, a.1.val.length = 1568)
    (hn : out.val.length + 1600 ≤ Usize.max) (hA : Answers O) :
    transport.put_seal out s i l seed spare o ⦃ v => bytes v.val = bytes out.val ++
      B.seal O spare (bytes seed.val) i.val l.val (o.map fun a => (bytes a.1.val, bytes a.2.val.val)) ∧
      v.val.length = out.val.length + 1600 ⦄ := by
  unfold transport.put_seal
  rcases o with _ | ⟨ct, k⟩
  · step as ⟨a, ea⟩
    have e : a.val = List.replicate 1600 0#u8 := by rw [ea, to_slice_val, Array.repeat_val]; rfl
    have : a.val.length = 1600 := by rw [e, List.length_replicate]
    step as ⟨v, ev⟩
    exact ⟨by rw [ev, bytes_append, e, bytes, bytes, List.map_replicate]; rfl, by rw [ev, List.length_append, this]⟩
  · have := ho _ rfl
    dsimp only at this
    step as ⟨key, ek⟩; step as ⟨n, en⟩; step as ⟨o1, e1⟩
    · rw [deref_val]; omega
    step as ⟨k', ek'⟩
    refine spec_bind (transport_mask_spec spare k' _ s i l n hA) fun a ea => spec_bind (xor_spec key a) fun x ex => ?_
    have l1 : o1.val.length = out.val.length + 1568 := by rw [e1, List.length_append, deref_val, this]
    step as ⟨y, ey⟩; step as ⟨v, ev⟩
    refine ⟨?_, by scalar_tac⟩
    rw [ev, e1, ey, bytes_append, bytes_append, to_slice_val, ex, ea, en, ek, ek', deref_val, hs.sid, List.append_assoc]; rfl
theorem flatten_cut {l : List Bytes} {n k : ℕ} (h : ∀ x ∈ l, x.length = n) (hk : k < l.length) :
    Party.cut l.flatten (k * n) n = l.getD k [] := by
  induction l generalizing k with
  | nil => cases hk
  | cons x l ih =>
    have hx := h x List.mem_cons_self
    cases k with
    | zero => simp [Party.cut, ← hx]
    | succ k =>
      have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (Nat.lt_of_succ_lt_succ hk)
      rw [List.getD_cons_succ, ← this, Party.cut, Party.cut, List.flatten_cons, Nat.succ_mul, Nat.add_comm, ← hx,
        ← List.drop_drop, List.drop_left]
theorem flatten_length {l : List Bytes} {n : ℕ} (h : ∀ x ∈ l, x.length = n) : l.flatten.length = l.length * n := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.flatten_cons, List.length_append, ih fun y hy => h y (List.mem_cons_of_mem _ hy), h x List.mem_cons_self,
      List.length_cons, Nat.succ_mul, Nat.add_comm]
theorem Sane.nodup {B : Party.Batch} (hB : Sane B) : B.listed.Nodup := hB.rising.imp Nat.ne_of_lt
theorem Sane.few {B : Party.Batch} (hB : Sane B) : B.listed.length ≤ 128 := by
  have := List.Nodup.length_le_of_subset (l₂ := List.range' 1 128) (Sane.nodup hB) fun i hi => by
    have := hB.range i hi; rw [List.mem_range'_1]; omega
  simpa using this
theorem put_fresh_spec (out : alloc.vec.Vec U8) (s : deal.Shape) (B : Party.Batch) (hs : BatchIs s B) (hB : Sane B) (i l : U32)
    (hl : l.val ∈ B.listed) (seed : Array U8 32#usize) (hn : out.val.length + 1600 ≤ Usize.max) (hA : Answers O) :
    transport.put_fresh out s i l seed ⦃ v => bytes v.val = bytes out.val ++ B.fresh O (bytes seed.val) i.val l.val ∧
      v.val.length = out.val.length + 1600 ⦄ := by
  unfold transport.put_fresh
  have big := @usize_big
  have few := Sane.few hB
  refine spec_bind (place_spec _ l (by rw [deref_val, hs.listed]; exact Sane.nodup hB)) fun p ep => ?_
  rw [deref_val, hs.listed] at ep
  have hp : p.val < B.listed.length := ep ▸ List.idxOf_lt_length_of_mem hl
  have ls : s.spare.val.length = B.listed.length * 1568 := by
    rw [← bytes_length, hs.spare.1, flatten_length hs.spare.2.2, hs.spare.2.1]
  step as ⟨n, en⟩; step as ⟨a, ea⟩; step as ⟨c, ec⟩; step as ⟨n1, en1⟩; step as ⟨b, eb⟩; step as ⟨k, ek⟩
  refine spec_bind (encapsulate_spec hA k c) fun o eo => spec_mono (put_seal_spec out s B hs i l seed true o eo.2 hn hA) fun v ev => ?_
  rwa [eo.1, ek, eb, en1, cut_slice, ea, en, hs.spare.1, flatten_cut hs.spare.2.2 (hs.spare.2.1 ▸ hp), ec, hs.sid, ep] at ev
theorem code_spec (a b : U32) (ha : a.val < 256) (hb : b.val < 256) : transport.code a b ⦃ r => r.val = 256 * a.val + b.val ⦄ := by
  unfold transport.code; step*
@[step] theorem objected_spec (s : deal.Shape) (B : Party.Batch) (hs : BatchIs s B) (dealer member : U32)
    (hd : dealer.val < 256) (hm : member.val < 256) :
    transport.objected s dealer member ⦃ b => b = true ↔ (member.val, dealer.val) ∈ B.objections ⦄ := by
  unfold transport.objected
  refine spec_bind (code_spec _ _ hm hd) fun c ec => spec_bind (place_absent _ c) fun p ⟨h1, h2⟩ => (spec_ok _).2 ?_
  rw [deref_val] at h1 h2
  rw [hs.objections.1, ec] at h1
  have : 256 * member.val + dealer.val ∈ B.objections.map (fun a => 256 * a.1 + a.2) ↔ (member.val, dealer.val) ∈ B.objections := by
    refine ⟨fun h => ?_, fun h => List.mem_map.2 ⟨_, h, rfl⟩⟩
    obtain ⟨⟨x, y⟩, h, e⟩ := List.mem_map.1 h
    have := hs.objections.2 _ h
    dsimp only at this e
    rwa [show member.val = x by omega, show dealer.val = y by omega]
  rw [← this, ← not_iff_not, ← h1]
  simp only [decide_eq_true_eq, UScalar.lt_equiv, vec_len_val]; omega
theorem listed_at {s : deal.Shape} {B : Party.Batch} (hs : BatchIs s B) {k : ℕ} (hk : k < s.listed.val.length) :
    B.listed.getD k 0 = (s.listed.val[k]).val ∧ (s.listed.val[k]).val ∈ B.listed := by
  rw [← hs.listed]
  exact ⟨by simp [nats, List.getD_eq_getElem?_getD, hk], List.mem_map.2 ⟨_, List.getElem_mem hk, rfl⟩⟩
/-- A loop that appends 1,600 bytes at each turn. -/
theorem seal_loop (body : Span × alloc.vec.Vec U8 → Result (ControlFlow (Span × alloc.vec.Vec U8) (alloc.vec.Vec U8)))
    (g : ℕ → Bytes) (n : Usize) (s : alloc.vec.Vec U8) (h0 : s.val = [])
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec U8), i.val < n.val → nextOf it = .ok (some i, it') → x.val.length = i.val * 1600 →
      body (it, x) ⦃ r => ∃ x', r = .cont (it', x') ∧ bytes x'.val = bytes x.val ++ g i.val ∧ x'.val.length = x.val.length + 1600 ⦄)
    (hd : ∀ it it' x, nextOf it = .ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => bytes r.val = (List.range n.val).flatMap g ∧ ∀ k < n.val, (g k).length = 1600 ⦄ := by
  refine index_loop body (fun k x => (bytes x.val = (List.range k).flatMap g ∧ ∀ j < k, (g j).length = 1600) ∧ x.val.length = k * 1600)
    _ _ _ s (by simp) (by simp [h0]) ?_ ?_
  · rintro i it it' x hi e ⟨⟨h1, h3⟩, h2⟩
    refine spec_mono (hs i it it' x hi e h2) ?_
    rintro _ ⟨x', rfl, h, h'⟩
    have := congrArg List.length h
    simp only [bytes_length, List.length_append] at this
    refine ⟨_, rfl, ⟨by rw [h, h1, List.range_succ, List.flatMap_append, List.flatMap_singleton], fun j hj => ?_⟩, by omega⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
    exacts [h3 j c, by omega]
  · rintro it it' x e h
    exact spec_mono (hd it it' x e) fun _ e => ⟨x, e, h.1⟩
/-- One sealed key of 1,600 bytes for each listed party. -/
@[step] theorem seals_spec (s : deal.Shape) (B : Party.Batch) (hs : BatchIs s B) (hB : Sane B) (c : task.Committee)
    (hl : ∀ l ∈ B.listed, Entry c l) (hk : Keyed c) (dealer : U32) (hd : dealer.val < 256) (seed : Array U8 32#usize)
    (link : Array U8 64#usize) (hA : Answers O) :
    transport.seals s c dealer seed link ⦃ v =>
      bytes v.val = (B.seals O (committee c) dealer.val (bytes seed.val) (bytes link.val)).flatten ∧
      ∀ x ∈ B.seals O (committee c) dealer.val (bytes seed.val) (bytes link.val), x.length = 1600 ⦄ := by
  unfold transport.seals transport.seals_loop
  have big := @usize_big
  have few := Sane.few hB
  have ll : s.listed.val.length = B.listed.length := by rw [← hs.listed]; simp [nats]
  refine spec_bind (seal_bytes_spec hA) fun n en => ?_
  step as ⟨m, em⟩
  let g (l : ℕ) := if l = dealer.val then Party.zeros Party.sealBytes else if (l, dealer.val) ∈ B.objections then
    B.fresh O (bytes seed.val) dealer.val l else B.seal O false (bytes seed.val) dealer.val l
      (Party.linkTo O (bytes link.val) ((committee c).linkKey l))
  refine spec_mono (seal_loop _ (fun k => g (B.listed.getD k 0)) _ _ rfl ?_ ?_) fun r h => ?_
  · intro i it it' x hi e hx
    have hi : i.val < s.listed.val.length := by simpa using hi
    obtain ⟨e1, e2⟩ := listed_at hs hi
    simp only [transport.seals_loop.body, e, bind_tc_ok, e1, g]
    step as ⟨p, ep⟩
    rw [← ep] at e2 ⊢
    have := hB.range _ e2
    split <;> rename_i h1
    · refine spec_bind (put_seal_spec x s B hs dealer p seed false none nofun (by omega) hA) fun y ey => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [if_pos (by rw [h1])]; exact ey
    rw [if_neg fun h => h1 (UScalar.eq_of_val_eq h)]
    refine spec_bind (objected_spec s B hs dealer p hd (by omega)) fun b eb => ?_
    split <;> rename_i h2
    · refine spec_bind (put_fresh_spec x s B hs hB dealer p e2 seed (by omega) hA) fun y ey => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [if_pos (eb.1 h2)]; exact ey
    refine spec_bind (committee_link_key_spec c p (hl _ e2) hk hA) fun k ek => spec_bind (link_to_spec link k hA) fun o eo =>
      spec_bind (put_seal_spec x s B hs dealer p seed false o eo.2 (by omega) hA) fun y ey => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [if_neg (mt eb.2 h2), ← ek.1, ← eo.1]; exact ey
  · intro it it' x e
    simp [transport.seals_loop.body, e]
  rw [vec_len_val, ll] at h
  refine ⟨by rw [h.1, flatMap_getD]; rfl, fun x hx => ?_⟩
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hl
  have := h.2 k hk
  rwa [List.getD_eq_getElem _ _ hk] at this
/-- The coordinator's copy of the seals after a disclosure: fresh ones where a party objected, and else those sent. -/
@[step] theorem seals_again_spec (s : deal.Shape) (B : Party.Batch) (hs : BatchIs s B) (hB : Sane B) (dealer : U32)
    (hd : dealer.val < 256) (seed : Array U8 32#usize) (sent : Slice U8) (hsent : B.listed.length * 1600 ≤ sent.val.length) (hA : Answers O) :
    transport.seals_again s dealer seed sent ⦃ v => bytes v.val = (B.listed.mapIdx fun k l =>
      if (l, dealer.val) ∈ B.objections then B.fresh O (bytes seed.val) dealer.val l else Party.cut (bytes sent.val) (k * 1600) 1600).flatten ⦄ := by
  unfold transport.seals_again transport.seals_again_loop
  have big := @usize_big
  have few := Sane.few hB
  have ll : s.listed.val.length = B.listed.length := by rw [← hs.listed]; simp [nats]
  refine spec_mono (seal_loop _ (fun k => if (B.listed.getD k 0, dealer.val) ∈ B.objections then
    B.fresh O (bytes seed.val) dealer.val (B.listed.getD k 0) else Party.cut (bytes sent.val) (k * 1600) 1600) _ _ rfl ?_ ?_) fun r h => ?_
  · intro i it it' x hi e hx
    have hi : i.val < s.listed.val.length := by simpa using hi
    obtain ⟨e1, e2⟩ := listed_at hs hi
    simp only [transport.seals_again_loop.body, e, bind_tc_ok, e1]
    step as ⟨p, ep⟩
    rw [← ep] at e2 ⊢
    have := hB.range _ e2
    refine spec_bind (objected_spec s B hs dealer p hd (by omega)) fun b eb => ?_
    split <;> rename_i h2
    · step as ⟨p', ep'⟩
      rw [ep', ← ep]
      refine spec_bind (put_fresh_spec x s B hs hB dealer p e2 seed (by omega) hA) fun y ey => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [if_pos (eb.1 h2)]; exact ey
    refine spec_bind (seal_bytes_spec hA) fun n en => ?_
    step as ⟨a, ea⟩; step as ⟨j, ej⟩
    refine spec_bind (seal_bytes_spec hA) fun n1 en1 => ?_
    step as ⟨a1, ea1⟩
    have e3 : a1.val = a.val + 1600 := by rw [ea1, ea, ej, en, en1]; ring
    rw [en] at ea
    step as ⟨y, ey, ly⟩; step as ⟨z, ez⟩
    exact ⟨_, rfl, by rw [if_neg (mt eb.2 h2), ez, bytes_append, ey, e3, cut_slice, ea], by scalar_tac⟩
  · intro it it' x e
    simp [transport.seals_again_loop.body, e]
  rw [h.1, vec_len_val, ll, List.flatMap_def]
  exact congrArg _ (List.ext_getElem (by simp) fun k h1 h2 => by
    have : k < B.listed.length := by simpa using h1
    simp [List.getD_eq_getElem?_getD, this])
theorem open_seal_spec (spare : Bool) (s : deal.Shape) (B : Party.Batch) (hs : BatchIs s B) (i l : U32) (seed : Array U8 64#usize)
    (sl : Slice U8) (nm : Array U8 64#usize) (hl : 1600 ≤ sl.val.length) (hA : Answers O) :
    transport.open_seal spare s i l seed sl nm ⦃ r =>
      r.map (bytes ·.val) = B.unseal O spare i.val l.val (bytes seed.val) (bytes sl.val) (bytes nm.val) ⦄ := by
  unfold transport.open_seal Party.Batch.unseal
  step as ⟨n, en⟩; step as ⟨c, ec⟩; step as ⟨o, eo⟩
  have e : bytes c.val = (bytes sl.val).take 1568 := by rw [ec, en, List.slice, List.drop_zero, Nat.sub_zero, bytes_take]
  rw [← e, ← eo]
  cases o with
  | none => simp only [branch_none, bind_tc_ok, from_residual_eq]; exact (spec_ok _).2 rfl
  | some k =>
    simp only [branch_some, bind_tc_ok]
    step as ⟨n1, en1⟩; step as ⟨a, ea⟩; step as ⟨k', ek'⟩; step as ⟨n2, en2⟩; step as ⟨c1, ec1⟩
    have : c1.val = c.val := by rw [ec1, ec, en, en2]
    refine spec_bind (transport_mask_spec spare k' _ s i l nm hA) fun m em => spec_bind (xor_spec a m) fun key ek => ?_
    step as ⟨a2, e2⟩; step as ⟨b, eb⟩
    rw [ea, en1, em, this, hs.sid, ek'] at ek
    rw [hs.sid] at e2
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, ← ek, ← e2, array_bytes, eb]
    by_cases h : a2 = nm <;> simp [h]
@[step] theorem unseal_spec (s : deal.Shape) (B : Party.Batch) (hs : BatchIs s B) (i l : U32) (spare : Array U8 64#usize)
    (sl : Slice U8) (nm : Array U8 64#usize) (hl : 1600 ≤ sl.val.length) (hA : Answers O) :
    transport.unseal s i l spare sl nm ⦃ r =>
      r.map (bytes ·.val) = B.unseal O true i.val l.val (bytes spare.val) (bytes sl.val) (bytes nm.val) ⦄ :=
  open_seal_spec true s B hs i l spare sl nm hl hA
@[step] theorem unseal_link_spec (s : deal.Shape) (B : Party.Batch) (hs : BatchIs s B) (i l : U32) (link : Array U8 64#usize)
    (sl : Slice U8) (nm : Array U8 64#usize) (hl : 1600 ≤ sl.val.length) (hA : Answers O) :
    transport.unseal_link s i l link sl nm ⦃ r =>
      r.map (bytes ·.val) = B.unseal O false i.val l.val (O.linkKemSeed (bytes link.val)) (bytes sl.val) (bytes nm.val) ⦄ := by
  unfold transport.unseal_link
  step as ⟨z, ez⟩; step as ⟨a, ea⟩
  have ea : bytes a.val = O.linkKemSeed (bytes link.val) := by rw [ea, ez]
  refine spec_bind (open_seal_spec false s B hs i l a sl nm hl hA) fun o eo => ?_
  cases o with
  | none =>
    step as ⟨z1, ez1⟩; step as ⟨b, eb⟩
    have eb : bytes b.val = O.linkKemSeed (bytes link.val) := by rw [eb, ez1]
    exact eb ▸ open_seal_spec false s B hs i l b sl nm hl hA
  | some k => exact (spec_ok _).2 (ea ▸ eo)
theorem objection_statement_spec (c : task.Committee) (by' against : U32) (hb : Entry c by'.val) (ha : Entry c against.val)
    (hk : Keyed c) (hA : Answers O) : transport.objection_statement c by' against ⦃ d =>
      bytes d.val = Party.objectionText O (committee c) by'.val against.val ⦄ := by
  unfold transport.objection_statement
  have big := @usize_big
  obtain ⟨h1, h2⟩ := ha
  refine spec_bind (committee_link_key_spec c by' hb hk hA) fun k ek => ?_
  step as ⟨b, eb⟩; step as ⟨i, ei⟩
  have ei : i.val = against.val := by rw [ei]; simp
  step as ⟨j, ej⟩; step as ⟨v, ev⟩
  have : v.val.length = 2592 := hk.keys _ (ev ▸ List.getElem_mem _)
  step as ⟨b1, e1⟩
  · rw [deref_val]; scalar_tac
  step as ⟨d, ed⟩
  rw [ed, deref_val, e1, eb, bytes_append, ek.1, deref_val, ev, of_objection_val, ← strings_getD, ej, ei]; rfl
@[step] theorem put_objection_spec (out : alloc.vec.Vec U8) (me : task.Identity) (c : task.Committee) (by' against : U32)
    (hedge : Array U8 64#usize) (hb : Entry c by'.val) (ha : Entry c against.val) (hk : Keyed c) (hA : Answers O)
    (ho : out.val.length + 4629 ≤ Usize.max) :
    transport.put_objection out me c by' against hedge ⦃ v => bytes v.val = bytes out.val ++
      (Party.byte by'.val :: Party.byte against.val ::
        (identity me (bytes hedge.val)).sign O "gyre/objection" (Party.objectionText O (committee c) by'.val against.val)) ⦄ := by
  unfold transport.put_objection
  step as ⟨i, ei⟩; step as ⟨o1, e1⟩; step as ⟨j, ej⟩
  have l1 : o1.val.length = out.val.length + 1 := by rw [e1]; simp
  step as ⟨o2, e2⟩
  have l2 : o2.val.length = out.val.length + 2 := by rw [e2]; simp [l1]
  refine spec_bind (objection_statement_spec c by' against hb ha hk hA) fun a ea => ?_
  step as ⟨s, es⟩
  have ls : s.val.length = 4627 := by rw [← bytes_length, es, sign_length hA]
  step as ⟨v, ev⟩
  · rw [deref_val]; omega
  rw [ev, e2, e1, deref_val, bytes_append, es, ea, objection_bytes, identity_sign_eq, ei, ej]
  simp [cast8]
@[step] theorem put_answers_spec (out : alloc.vec.Vec U8) (s : deal.Shape) (B : Party.Batch) (hs : BatchIs s B) (hB : Sane B)
    (dealer : U32) (seed : Array U8 32#usize) (codes : Slice U32) (l : List (ℕ × ℕ)) (hc : nats codes.val = l.map fun a => 256 * a.1 + a.2)
    (hl : ∀ a ∈ l, a.1 ∈ B.listed ∧ a.2 < 256) (hn : out.val.length + codes.val.length * 1600 ≤ Usize.max) (hA : Answers O) :
    transport.put_answers out s dealer seed codes ⦃ v => bytes v.val = bytes out.val ++
      (l.filter (·.2 = dealer.val)).flatMap fun a => B.fresh O (bytes seed.val) dealer.val a.1 ⦄ := by
  unfold transport.put_answers transport.put_answers_loop
  have ll : codes.val.length = l.length := by simpa [nats] using congrArg List.length hc
  refine index_loop _ (fun k (x : alloc.vec.Vec U8) => x.val.length ≤ out.val.length + k * 1600 ∧ bytes x.val = bytes out.val ++
    ((l.take k).filter (·.2 = dealer.val)).flatMap fun a => B.fresh O (bytes seed.val) dealer.val a.1) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' x hk e ⟨h1, h2⟩
    have hk : k.val < codes.val.length := by simpa using hk
    have ek : (codes.val[k.val]).val = 256 * (l[k.val]).1 + (l[k.val]).2 := by
      have := congrArg (·[k.val]?) hc
      simpa [nats, hk, ll ▸ hk] using this
    have := hl _ (List.getElem_mem (ll ▸ hk))
    simp only [transport.put_answers_loop.body, e, bind_tc_ok]
    rw [List.take_add_one, List.getElem?_eq_getElem (ll ▸ hk), List.filter_append, List.flatMap_append, ← List.append_assoc, ← h2]
    step as ⟨i, ei⟩; step as ⟨j, ej⟩
    have ej : j.val = (l[k.val]).2 := by rw [ej, ei, ek]; omega
    split <;> rename_i h
    · step as ⟨i1, ei1⟩; step as ⟨p, ep⟩
      have ep : p.val = (l[k.val]).1 := by rw [ep, ei1, ek]; omega
      refine spec_bind (put_fresh_spec x s B hs hB dealer p (ep ▸ this.1) seed (by omega) hA) fun y ey => (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      simp [ey.1, ← ej, h, ep]
    · refine (spec_ok _).2 ⟨_, rfl, h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _), ?_⟩
      have : ¬ (l[k.val]).2 = dealer.val := fun g => h (UScalar.eq_of_val_eq (ej.trans g))
      simp [this]
  · rintro it it' x e ⟨-, h⟩
    simp only [transport.put_answers_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ll])] at h⟩

theorem objection_holds_spec (c : task.Committee) (within : Slice U32) (b : Slice U8) (i : Usize) (hi : i.val + 4629 ≤ b.val.length)
    (hw : ∀ j ∈ within.val, Entry c j.val) (hk : Keyed c) (hA : Answers O) :
    transport.objection_holds c within b i ⦃ r => let x := Party.cut (bytes b.val) i.val 4629
      r = true ↔ (x.getD 0 0).val ≠ (x.getD 1 0).val ∧ (x.getD 0 0).val ∈ nats within.val ∧ (x.getD 1 0).val ∈ nats within.val ∧
        (committee c).signed O (x.getD 0 0).val "gyre/objection" (Party.objectionText O (committee c) (x.getD 0 0).val (x.getD 1 0).val)
          (x.drop 2) ⦄ := by
  unfold transport.objection_holds
  have := b.property
  step as ⟨x, ex⟩; step as ⟨u, eu⟩; step as ⟨j, ej⟩; step as ⟨y, ey⟩; step as ⟨v, ev⟩
  have e0 : ((Party.cut (bytes b.val) i.val 4629).getD 0 0).val = u.val := by
    rw [eu, ex, List.getD_eq_getElem _ _ (by simp [Party.cut]; omega)]; simp [Party.cut, bytes]
  have e1 : ((Party.cut (bytes b.val) i.val 4629).getD 1 0).val = v.val := by
    rw [ev, ey, List.getD_eq_getElem _ _ (by simp [Party.cut]; omega)]; simp [Party.cut, bytes, ej]
  simp only [e0, e1]
  have mem {z : U32} (h : z.val ∈ nats within.val) : Entry c z.val := by
    obtain ⟨w, hw', e⟩ := List.mem_map.1 h
    exact e ▸ hw w hw'
  split <;> rename_i h1
  · exact (spec_ok _).2 ⟨nofun, fun h => absurd (congrArg _ h1) h.1⟩
  refine spec_bind (place_absent within u) fun p ⟨hp, _⟩ => ?_
  split <;> rename_i h2
  · exact (spec_ok _).2 ⟨nofun, fun h => absurd h.2.1 (hp.1 (by scalar_tac))⟩
  refine spec_bind (place_absent within v) fun p' ⟨hp', _⟩ => ?_
  split <;> rename_i h3
  · exact (spec_ok _).2 ⟨nofun, fun h => absurd h.2.2.1 (hp'.1 (by scalar_tac))⟩
  have h2 : u.val ∈ nats within.val := by by_contra g; exact h2 (by have := hp.2 g; scalar_tac)
  have h3 : v.val ∈ nats within.val := by by_contra g; exact h3 (by have := hp'.2 g; scalar_tac)
  refine spec_bind (objection_statement_spec c u v (mem h2) (mem h3) hk hA) fun a ea => ?_
  step as ⟨k, ek⟩
  refine spec_bind objection_bytes_spec fun n en => ?_
  step as ⟨k1, ek1⟩; step as ⟨s, es⟩
  refine spec_mono (committee_signed_spec c u _ a s (mem h2) hA) fun r er => ?_
  have : bytes s.val = (Party.cut (bytes b.val) i.val 4629).drop 2 := by
    rw [es, show k1.val = k.val + 4627 by omega, cut_slice, ek, Party.cut, Party.cut, List.drop_take, List.drop_drop]
  rw [er, ea, this, objection_bytes]
  exact ⟨fun h => ⟨fun g => h1 (UScalar.eq_of_val_eq g), h2, h3, h⟩, fun h => h.2.2.2⟩
/-- The objections at place `i`, as codes `256 by + against`. -/
@[step] theorem objections_at_spec (c : task.Committee) (within : Slice U32) (b : Slice U8) (i : Usize)
    (hw : ∀ j ∈ within.val, Entry c j.val) (hk : Keyed c) (hA : Answers O) :
    transport.objections_at c within b i ⦃ r => r.map (nats ·.val) =
      (Party.objections O (committee c) (nats within.val) (bytes b.val) i.val).map (·.map fun a => 256 * a.1 + a.2) ⦄ := by
  unfold transport.objections_at Party.objections
  have := b.property
  simp only [bytes_length, show 2 + Party.sigBytes = 4629 from rfl]
  split <;> rename_i h1
  · exact (spec_ok _).2 (by rw [if_neg fun h => absurd h.1 (by scalar_tac)]; rfl)
  step as ⟨a, ea⟩
  refine spec_bind objection_bytes_spec fun n en => ?_
  step as ⟨r, er⟩
  split <;> rename_i h2
  · exact (spec_ok _).2 (by rw [if_neg fun h => absurd h.2.1 (by scalar_tac)]; rfl)
  step as ⟨a1, ea1⟩
  refine spec_bind objection_bytes_spec fun n1 en1 => ?_
  step as ⟨m, em⟩
  have h1 : i.val ≤ b.val.length := by scalar_tac
  have h2 : (b.val.length - i.val) % 4629 = 0 := by scalar_tac
  have em : (b.val.length - i.val) / 4629 = m.val := by scalar_tac
  rw [em]
  let x (k : ℕ) := Party.cut (bytes b.val) (i.val + k * 4629) 4629
  let code (k : ℕ) := 256 * ((x k).getD 0 0).val + ((x k).getD 1 0).val
  let P (k : ℕ) := ((x k).getD 0 0).val ≠ ((x k).getD 1 0).val ∧ ((x k).getD 0 0).val ∈ nats within.val ∧
    ((x k).getD 1 0).val ∈ nats within.val ∧ (committee c).signed O ((x k).getD 0 0).val "gyre/objection"
      (Party.objectionText O (committee c) ((x k).getD 0 0).val ((x k).getD 1 0).val) ((x k).drop 2)
  have pos (k : ℕ) (h : P k) : 0 < code k := by
    obtain ⟨w, hw', e⟩ := List.mem_map.1 h.2.1
    have := (hw w hw').1
    simp only [code]; omega
  refine spec_bind (Pₘ := fun (s : alloc.vec.Vec U32 × Bool) => nats s.1.val = (List.range m.val).map code ∧
    (s.2 = true ↔ ((List.range m.val).map code).Pairwise (· < ·) ∧ ∀ k < m.val, P k)) ?_ ?_
  · unfold transport.objections_at_loop
    refine index_loop _ (fun k (s : alloc.vec.Vec U32 × Bool × U32) => nats s.1.val = (List.range k).map code ∧
      s.2.2.val = (if k = 0 then 0 else code (k - 1)) ∧
      (s.2.1 = true ↔ ((List.range k).map code).Pairwise (· < ·) ∧ ∀ j < k, P j)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
    · rintro k it it' ⟨out, ok, last⟩ hk' e ⟨g1, g2, g3⟩
      dsimp only at g1 g2 g3
      have lo : out.val.length = k.val := by simpa [nats] using congrArg List.length g1
      simp only [transport.objections_at_loop.body, e, bind_tc_ok]
      refine spec_bind objection_bytes_spec fun n en => ?_
      step as ⟨j, ej⟩; step as ⟨h, eh⟩
      have eh : h.val = i.val + k.val * 4629 := by rw [eh, ej, en]
      step as ⟨y, ey⟩; step as ⟨u, eu⟩; step as ⟨j1, ej1⟩; step as ⟨z, ez⟩; step as ⟨v, ev⟩
      have e0 : ((x k.val).getD 0 0).val = u.val := by
        rw [eu, ey, List.getD_eq_getElem _ _ (by simp [x, Party.cut]; omega)]; simp [x, Party.cut, bytes, eh]
      have e1 : ((x k.val).getD 1 0).val = v.val := by
        rw [ev, ez, List.getD_eq_getElem _ _ (by simp [x, Party.cut]; omega)]; simp [x, Party.cut, bytes, ej1, eh]
      refine spec_bind (code_spec u v (e0 ▸ Fin.is_lt _) (e1 ▸ Fin.is_lt _)) fun t et => ?_
      have et : t.val = code k.val := by simp only [code, e0, e1, et]
      have step : ((List.range (k.val + 1)).map code).Pairwise (· < ·) ∧ (∀ j < k.val + 1, P j) ↔
          last.val < t.val ∧ ok = true ∧ P k.val := by
        rw [g3, g2, et, List.range_succ, List.map_append, List.pairwise_append, Nat.forall_lt_succ_right]
        simp only [List.map_singleton, List.pairwise_singleton, List.mem_singleton, forall_eq, true_and, List.forall_mem_map, List.mem_range]
        refine ⟨fun ⟨⟨a, b⟩, c', d⟩ => ⟨?_, ⟨a, c'⟩, d⟩, fun ⟨a, ⟨b, c'⟩, d⟩ => ⟨⟨b, fun j hj => ?_⟩, c', d⟩⟩
        · split
          · exact pos _ d
          · exact b _ (by omega)
        · rw [if_neg (by omega)] at a
          rcases Nat.lt_or_eq_of_le (show j ≤ k.val - 1 by omega) with g | g
          · have := List.pairwise_iff_getElem.1 b j (k.val - 1) (by simp; omega) (by simp; omega) g
            simp only [List.getElem_map, List.getElem_range] at this
            exact this.trans a
          · rwa [g]
      refine spec_bind (Pₘ := fun (s : Bool × Span) => s.2 = it' ∧ (s.1 = true ↔ last.val < t.val ∧ ok = true ∧ P k.val)) ?_ ?_
      · split <;> rename_i q1
        · exact (spec_ok _).2 ⟨rfl, nofun, fun h => absurd h.1 (by scalar_tac)⟩
        split <;> rename_i q2
        · refine spec_bind (objection_holds_spec c within b h (by omega) hw hk hA) fun r er => (spec_ok _).2 ⟨rfl, ?_⟩
          rw [eh] at er
          exact er.trans ⟨fun g => ⟨by scalar_tac, q2, g⟩, fun g => g.2.2⟩
        · exact (spec_ok _).2 ⟨rfl, nofun, fun h => absurd h.2.1 q2⟩
      rintro ⟨ok2, _⟩ ⟨rfl, q⟩
      step as ⟨o, eo⟩
      exact ⟨_, rfl, by rw [eo, List.range_succ, List.map_append, ← g1]; simp [nats, et], by simpa using et, q.trans step.symm⟩
    · rintro it it' ⟨out, ok, last⟩ e ⟨g1, -, g3⟩
      simp only [transport.objections_at_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g1, g3⟩
  rintro ⟨out, ok⟩ ⟨g1, g2⟩
  have iff : ok = true ↔ i.val ≤ b.val.length ∧ (b.val.length - i.val) % 4629 = 0 ∧
      (((List.range m.val).map x).map fun r => 256 * (r.getD 0 0).val + (r.getD 1 0).val).Pairwise (· < ·) ∧
      ∀ r ∈ (List.range m.val).map x, (r.getD 0 0).val ≠ (r.getD 1 0).val ∧ (r.getD 0 0).val ∈ nats within.val ∧
        (r.getD 1 0).val ∈ nats within.val ∧ (committee c).signed O (r.getD 0 0).val "gyre/objection"
          (Party.objectionText O (committee c) (r.getD 0 0).val (r.getD 1 0).val) (r.drop 2) := by
    rw [List.map_map, List.forall_mem_map]
    simp only [List.mem_range]
    exact g2.trans ⟨fun h => ⟨h1, h2, h⟩, fun h => h.2.2⟩
  cases ok
  · exact (spec_ok _).2 (by rw [if_neg fun h => nomatch iff.2 h]; rfl)
  · refine (spec_ok _).2 ?_
    rw [if_pos (iff.1 rfl), Option.map_some, Option.map_some, List.map_map, List.map_map]
    exact congrArg _ g1
end Refine.Gyre
