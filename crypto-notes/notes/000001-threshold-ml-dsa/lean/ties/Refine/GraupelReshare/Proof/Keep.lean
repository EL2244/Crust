import Refine.GraupelReshare.Proof.LeadTags
import Refine.GraupelReshare.Proof.Poly
import Refine.GraupelReshare.Proof.Weigh
import Refine.GraupelReshare.Proof.Task
/-! # Round 7: the tags on the handle, and the stored pair keys -/
noncomputable section
namespace Refine.GraupelReshare.Keep
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
open Small Poly
variable (C : Setting) (c : Core C.E C.L) (g : Reshare.Ring C.M.kem) (r : ℕ) (x : graupel_reshare.Run) (o : Role C.L) (rid : Digest)
/-- The tags on the handle in the pairs with the other new parties, from the party itself or to it. -/
def storedTags (handle : Digest) (own : Bool) (k : Number) : Option Key :=
  if o.q.New k ∧ k ≠ o.me then some (C.tagOf g r o rid .stored handle k (if own then o.me else k)) else none
theorem tags_loop_spec (handle : Str 64#usize) (hx : C.Joined c g r x o rid) (old e : Usize) (z₀ z : zeroize.Zeroizing (alloc.vec.Vec U8))
    (hold : old.val = #o.q.signers) (he : e.val = #o.q.signers + C.L.n o.q.new) (hz₀ : z₀.val.val = []) (hz : z.val.val = []) :
    @graupel_reshare.NewListed.store_loop0 C.X ⟨old, e⟩ x.task.id x.task.old x.task.new.threshold x.task.new.order x.task.new.keys
      x.task.signers x.place x.numbers x.lasting x.fresh x.keys x.id handle z₀ z ⦃ tags owed =>
      bytes tags.val.val = row (entries (storedTags C g r o rid (dig handle) true)) ∧
      bytes owed.val.val = row (entries (storedTags C g r o rid (dig handle) false)) ⦄ := by
  have := usize_big
  have hN := (C.sizes o.q.new).2.2
  have hS := card_le o.q.signers
  have hcard := card_members (q := o.q) hN
  have hsupp (b) : ∀ j ∉ members o.q, storedTags C g r o rid (dig handle) b j = none := fun j hj =>
    if_neg fun h => hj (mem_members.2 (.inr h.1))
  have hme : o.me ∈ members o.q := hx.1.2.2.2.2.1
  have hpl : x.place.val = place (members o.q) o.me := hx.1.2.2.2.2.2.2.1
  unfold graupel_reshare.NewListed.store_loop0
  refine index_loop _ (fun k (s : zeroize.Zeroizing (alloc.vec.Vec U8) × zeroize.Zeroizing (alloc.vec.Vec U8)) => old.val ≤ k ∧
      bytes s.1.val.val = row (((members o.q).sort.take k).filterMap (storedTags C g r o rid (dig handle) true)) ∧
      bytes s.2.val.val = row (((members o.q).sort.take k).filterMap (storedTags C g r o rid (dig handle) false))) _ _ _ _
    (by omega) ?_ ?_ ?_
  · have (b : Bool) : ((members o.q).sort.take old.val).filterMap (storedTags C g r o rid (dig handle) b) = [] :=
      List.filterMap_eq_nil_iff.2 fun j hj => if_neg fun h => Weigh.sort_old C hN (hold ▸ hj) h.1
    exact ⟨le_rfl, by rw [this, hz₀]; rfl, by rw [this, hz]; rfl⟩
  · rintro k it it' ⟨tags, owed⟩ hk hit ⟨hk0, h1, h2⟩
    dsimp only at h1 h2
    obtain ⟨i, hi, ek⟩ : ∃ i : Party, i.val < C.L.n o.q.new ∧ k.val = #o.q.signers + i.val :=
      ⟨⟨k.val - #o.q.signers, by omega⟩, by simp; omega, by simp; omega⟩
    have htake : (members o.q).sort.take (k.val + 1) = (members o.q).sort.take k.val ++ [newNo i] := by
      rw [List.take_add_one, ek, Weigh.sort_new C hi]; rfl
    have hmi : newNo i ∈ members o.q := new_mem.2 hi
    have hpi : k.val = place (members o.q) (newNo i) := by rw [ek, place_new hi]
    have len (b) : (row (((members o.q).sort.take k.val).filterMap (storedTags C g r o rid (dig handle) b))).length ≤ 32 * 256 :=
      (row_filterMap_length_le _ _).trans (Nat.mul_le_mul_left _ (by rw [List.length_take]; omega))
    have l1 : tags.val.val.length ≤ 32 * 256 := by rw [← bytes_length, h1]; exact len _
    have l2 : owed.val.val.length ≤ 32 * 256 := by rw [← bytes_length, h2]; exact len _
    simp only [graupel_reshare.NewListed.store_loop0.body, hit, bind_tc_ok, Std.uncurry_apply_pair, lift, Residues.zz_mut]
    split
    · rename_i hkp
      have hne : newNo i ≠ o.me := fun e => by
        have : k = x.place := UScalar.eq_of_val_eq (by rw [hpl, ← e, hpi])
        simp [this] at hkp
      have hnew : o.q.New (newNo i) := (mem_members.1 hmi).resolve_left fun h => by simp [Request.Old, new_val] at h
      have hw : bytes (Array.make 6#usize [115#u8, 116#u8, 111#u8, 114#u8, 101#u8, 100#u8]).to_slice.val =
          ascii (tagName .stored) := by decide
      step with tag_spec C c g r x o k _ handle (newNo i) rid .stored hx hmi hne hpi hw as ⟨a, ha⟩
      step as ⟨tags', ht⟩
      step with tag_from_spec C c g r x o k _ handle (newNo i) rid .stored hx hmi hne hpi hw as ⟨a', ha'⟩
      step as ⟨owed', ho⟩
      have e (b) : [newNo i].filterMap (storedTags C g r o rid (dig handle) b) =
          [C.tagOf g r o rid .stored (dig handle) (newNo i) (if b then o.me else newNo i)] := by
        rw [List.filterMap_cons, storedTags, if_pos ⟨hnew, hne⟩]; rfl
      refine ⟨_, rfl, by omega, ?_, ?_⟩
      · rw [ht, bytes_append, h1, htake, List.filterMap_append, row_append, e, row_single, to_slice_val, ha]; rfl
      · rw [ho, bytes_append, h2, htake, List.filterMap_append, row_append, e, row_single, to_slice_val, ha']; rfl
    · rename_i hkp
      have hne : newNo i = o.me := Coord.place_inj hmi hme (by rw [← hpi, ← hpl]; simpa using hkp)
      have e (b) : [newNo i].filterMap (storedTags C g r o rid (dig handle) b) = [] := by
        rw [List.filterMap_cons, storedTags, if_neg fun h => h.2 hne]; rfl
      exact ok_of ⟨_, rfl, by omega, by rw [h1, htake, List.filterMap_append, e, List.append_nil],
        by rw [h2, htake, List.filterMap_append, e, List.append_nil]⟩
  · rintro it it' ⟨tags, owed⟩ hit ⟨-, h1, h2⟩
    simp only [graupel_reshare.NewListed.store_loop0.body, hit, bind_tc_ok, Std.uncurry_apply_pair]
    rw [he, ← hcard, Coord.take_all, ← entries_eq_sort (hsupp _)] at h1 h2
    exact ok_of ⟨_, rfl, h1, h2⟩

/-- The stored key with new party j, and zero bytes at the own place. -/
def storedKey (i j : Party) : Key := if j = i then 0 else C.F.prf (g.made r (newNo j)) (.stored rid (min i j) (max i j))
theorem keys_loop_spec (hx : C.Joined c g r x o rid) (old e : Usize) (party : U8) (z : zeroize.Zeroizing (alloc.vec.Vec U8))
    (i : Party) (hi : o.me = newNo i) (hold : old.val = #o.q.signers) (he : e.val = C.L.n o.q.new + 1) (hp : party.val = i.val + 1)
    (hz : z.val.val = List.replicate (32 * C.L.n o.q.new) 0#u8) :
    @graupel_reshare.NewListed.store_loop1 C.X ⟨1#usize, e⟩ x.task.id x.task.old x.task.new.threshold x.task.new.order
      x.task.new.keys x.task.signers x.place x.numbers x.lasting x.fresh x.keys x.id old party z ⦃ v =>
      v.val.val.length = 32 * C.L.n o.q.new ∧ ∀ j : Party, j.val < C.L.n o.q.new →
        Are ((v.val.val.drop (32 * j.val)).take 32) (storedKey C g r rid i j) ⦄ := by
  have := usize_big
  have hN := (C.sizes o.q.new).2.2
  have hS := card_le o.q.signers
  have hpk : graupel.pads.PAIR_KEY.val = 32 := by unfold graupel.pads.PAIR_KEY; rfl
  have ep : (UScalar.cast .Usize party).val = i.val + 1 := by scalar_tac
  unfold graupel_reshare.NewListed.store_loop1
  refine index_loop _ (fun k (v : zeroize.Zeroizing (alloc.vec.Vec U8)) => 1 ≤ k ∧ v.val.val.length = 32 * C.L.n o.q.new ∧
      ∀ j : Party, j.val < C.L.n o.q.new →
        Are ((v.val.val.drop (32 * j.val)).take 32) (if j.val + 1 < k then storedKey C g r rid i j else 0)) _ _ _ _
    (by simp; omega) ⟨le_rfl, by simp [hz], fun j hj => ?_⟩ ?_ ?_
  · rw [if_neg (by simp), hz, List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)]; rfl
  · rintro k it it' v hk hit ⟨hk0, h1, h2⟩
    obtain ⟨m, em⟩ : ∃ m : Party, k.val = m.val + 1 := ⟨⟨k.val - 1, by omega⟩, by simp; omega⟩
    have hm : m.val < C.L.n o.q.new := by omega
    simp only [graupel_reshare.NewListed.store_loop1.body, hit, bind_tc_ok, Std.uncurry_apply_pair, lift, Residues.zz_mut,
      Residues.zz_new, Residues.zz_get, full_index]
    split
    · rename_i hkp
      have hne : m ≠ i := fun e => by
        have : k = UScalar.cast .Usize party := UScalar.eq_of_val_eq (by rw [ep, em, e])
        simp [this] at hkp
      have order : (if k < UScalar.cast .Usize party then .ok (k, UScalar.cast .Usize party)
          else .ok (UScalar.cast .Usize party, k) : Result (Usize × Usize)) ⦃ a b =>
          a.val = (min i m).val + 1 ∧ b.val = (max i m).val + 1 ⦄ := by
        split
        · have : m ≤ i := Fin.le_def.2 (by scalar_tac)
          exact ok_of ⟨by rw [min_eq_right this, em], by rw [max_eq_left this, ep]⟩
        · have : i ≤ m := Fin.le_def.2 (by scalar_tac)
          exact ok_of ⟨by rw [min_eq_left this, ep], by rw [max_eq_right this, em]⟩
      step with order as ⟨lo, hi', e1, e2⟩
      step as ⟨i5, h5⟩
      step as ⟨i6, h6⟩
      have hmm : newNo m ∈ members o.q := new_mem.2 hm
      have hne' : newNo m ≠ o.me := fun e => hne (newNo_inj (e.trans hi))
      step with key_spec C c g r x o i6 (newNo m) rid hx hmm hne' (by rw [place_new hm]; omega) as ⟨s, hs⟩
      have hnew : o.q.New (newNo m) := (mem_members.1 hmm).resolve_left fun h => by simp [Request.Old, new_val] at h
      rw [Setting.pairKey, if_pos ⟨hne', .inl hnew⟩] at hs
      unfold graupel_reshare.hash.stored_pair_key
      step with C.prfs.stored s x.id lo hi' _ _ _ hs e1 e2 as ⟨a, ha⟩
      rw [hx.2.1] at ha
      step as ⟨i7, h7⟩
      step as ⟨i8, h8⟩
      step as ⟨i9, h9⟩
      have e8 : i8.val = 32 * m.val := by rw [h8, hpk]; omega
      have e9 : i9.val = 32 * m.val + 32 := by rw [h9, hpk]; omega
      step as ⟨s1, back, hs1, hs1', hback⟩
      have l1 : s1.length = a.to_slice.length := by rw [hs1']; simp; omega
      step as ⟨s3, hs3⟩
      have put : Put 32 m.val (back s3).val v.val.val a.val := by
        have e : (back s3).val = v.val.val.setSlice! (32 * m.val) a.val := by
          rw [hback, hs3, e8]; simp [alloc.vec.Vec.setSlice!]; rfl
        rw [e]
        exact put_setSlice (by omega) (by simp)
      refine ⟨_, rfl, by omega, put.1.trans h1, fun j hj => ?_⟩
      by_cases e : j = m
      · subst e
        rw [if_pos (by omega), storedKey, if_neg hne]
        show Are (chunk 32 j.val (back s3).val) _
        rw [put.2.1]; exact ha
      · have hjm : j.val ≠ m.val := fun h => e (Fin.ext h)
        rw [if_congr (show j.val + 1 < k.val + 1 ↔ j.val + 1 < k.val by omega) rfl rfl]
        show Are (chunk 32 j.val (back s3).val) _
        rw [put.2.2 _ hjm]; exact h2 j hj
    · rename_i hkp
      have hne : m = i := Fin.ext (by have : k.val = (UScalar.cast .Usize party).val := by simpa using hkp
                                      omega)
      refine ok_of ⟨_, rfl, by omega, h1, fun j hj => ?_⟩
      have := h2 j hj
      by_cases e : j = m
      · rw [if_neg (by rw [e]; omega)] at this
        rwa [if_pos (by rw [e]; omega), storedKey, if_pos (e.trans hne)]
      · have : j.val ≠ m.val := fun h => e (Fin.ext h)
        rwa [if_congr (show j.val + 1 < k.val + 1 ↔ j.val + 1 < k.val by omega) rfl rfl]
  · rintro it it' v hit ⟨-, h1, h2⟩
    simp only [graupel_reshare.NewListed.store_loop1.body, hit, bind_tc_ok, Std.uncurry_apply_pair]
    exact ok_of ⟨_, rfl, h1, fun j hj => by simpa only [if_pos (show j.val + 1 < e.val by omega)] using h2 j hj⟩
/-- The list that the record of a share hashes. -/
def keyList (i : Party) (N : ℕ) : ByParty Key := fun j => if j.val < N then some (storedKey C g r rid i j) else none
theorem on_keyList (i : Party) (N : ℕ) : On (·.val < N) (keyList C g r rid i N) := fun j => by
  by_cases h : j.val < N <;> simp [keyList, h]
theorem row_of_pieces {v : List U8} {N : ℕ} {L : ByParty Key} (hN : N ≤ 128) (hL : On (·.val < N) L) (hl : v.length = 32 * N)
    (h : ∀ j : Party, j.val < N → ∀ κ ∈ L j, Are ((v.drop (32 * j.val)).take 32) κ) : bytes v = row (entries L) := by
  have main : ∀ k ≤ N, bytes (v.take (32 * k)) = row ((entries L).take k) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      obtain ⟨κ, e⟩ := Option.isSome_iff_exists.1 ((hL ⟨k, by omega⟩).2 (show k < N by omega))
      have := entries_place (on_below.1 hL) (j := ⟨k, by omega⟩) (by simp; omega)
      rw [place_below (n := N) (show k < N by omega), e] at this
      rw [Prepared.take_piece, bytes_append, ih (by omega), List.take_add_one (i := k), show (entries L)[k]? = some κ from this, row_append,
        show bytes ((v.drop (32 * k)).take 32) = List.ofFn κ from h ⟨k, by omega⟩ (show k < N by omega) κ e]
      simp [row]
  have := main N le_rfl
  rwa [List.take_of_length_le hl.le, List.take_of_length_le (by rw [entries_length (on_below.1 hL), card_below _ hN])] at this

/-- The key store after round 7. -/
def kept (handle : Digest) (share : RQ) (i : Party) (N : ℕ) : Reshare.Ring C.M.kem := { g with
  held := fun j => if j = i then C.F.prf g.hk (.coinKey handle (C.F.hash (.inr (.record share (keyList C g r rid i N)))))
    else storedKey C g r rid i j }
theorem advance_lists {view : Digest} {share : RQ} {v : Values} (hrun : c.runs r = .listed o rid view share v)
    (hc : c.held = none) (l : ByParty Values) (hl : On (·.val < C.L.n o.q.new) l) : C.run c g (advance c r (.lists l)) =
      if l o.me.party = some v ∧ Passes (C.L.t o.q.new) (C.L.n o.q.new) fun k => (l k).getD 0 then
        ((.stored (storedTags C g r o rid (C.F.hash (.inr (.handle view l))) true), { c.put r .idle with
          held := some ⟨⟨o.me.party, C.L.t o.q.new, C.L.n o.q.new, c.table, C.F.hash (.inr (.group c.table.toPublished
            (C.L.t o.q.new) (C.L.n o.q.new) (C.F.hash (.inr (.handle view l))))), share, 0⟩, fun _ => .idle, fun _ => none⟩ }),
          kept C g r rid (C.F.hash (.inr (.handle view l))) share c.seat.2 (C.L.n o.q.new))
      else ((.dropped, c.put r .idle), g) := by
  simp only [advance, hrun, hc, hl, Option.isNone_none, true_and, and_true]
  split
  · have keep : ∀ h, C.run c g (Reshare.keys (.keep r rid h share (C.L.n o.q.new))) =
        ((), kept C g r rid h share c.seat.2 (C.L.n o.q.new)) := fun h => by
      rw [run_keys]
      refine congrArg (fun f => ((), ({ g with held := f } : Reshare.Ring C.M.kem))) (funext fun j => ?_)
      exact if_ctx_congr Iff.rfl (fun _ => rfl) fun e => by rw [storedKey, if_neg e]
    rw [run_bind, run_digest, run_bind]
    erw [keep]
    simp only [run_bind, run_digest, run_map, run_tags]
    congr 3
    funext k
    exact if_ctx_congr Iff.rfl (fun h => by
      simp only [Setting.tagOf, Setting.pairKey, if_pos (show o.q.Keyed o.me k from ⟨h.2, .inl h.1⟩)]; rfl) fun _ => rfl
  · rfl

theorem cast8 (y : Usize) (n : ℕ) (e : y.val = n) (h : n ≤ 128) : (UScalar.cast .U8 y).val = n := by scalar_tac
theorem stores (h : c.table = C.table) : C.Stores c g r := by
  rintro st names x o ⟨o', rid, view, share, v, hrun, hJ, ht, hshare, hview, hlist⟩ stands ho
  have hrole : C.role c r = some o' := by simp [Setting.role, hrun]
  obtain rfl : o' = o := by rw [hrole] at ho; exact Option.some.inj ho
  obtain ⟨t2, tn, hN⟩ := C.sizes o'.q.new
  have := usize_big
  have hS := card_le o'.q.signers
  obtain ⟨⟨-, hsn, hsig, -, hmem, hparty, hplace, -, hlast, -⟩, hid, -⟩ := id hJ
  have hmeq : o'.me = newNo o'.me.party := by
    rcases number_cases o'.me with ⟨a, ha⟩ | ⟨a, ha⟩
    · have := ht.1; rw [ha, old_val] at this; omega
    · rw [ha, new_party]
  have hpn : o'.me.party.val < C.L.n o'.q.new := new_mem.1 (hmeq ▸ hmem)
  have hold : st.run.task.signers.len.val = #o'.q.signers := by rw [vec_len_val, ← bytes_length, hsig, numbers_length]
  have hn : st.run.task.new.keys.len.val = C.L.n o'.q.new := by
    have := congrArg List.length hsn.2.2
    rwa [List.length_map, List.length_map, List.length_range, ← vec_len_val] at this
  have hpl : st.run.place.val = #o'.q.signers + o'.me.party.val := by
    rw [hplace, ← place_new hpn, ← hmeq]
  have hT : (UScalar.cast .Usize st.run.task.new.threshold).val = C.L.t o'.q.new := by rw [← hsn.1]; scalar_tac
  have read := read_lists_spec x st.run.task.new.keys.len (by omega)
  rw [hn] at read
  obtain ⟨com, ecom, hcom⟩ := spec_imp_exists (committee_hash_spec C _ _ hsn)
  obtain ⟨i3, e3, h3⟩ := spec_imp_exists (show st.run.place - st.run.task.signers.len ⦃ i => i.val = o'.me.party.val ⦄ by step as ⟨i, hi⟩; omega)
  obtain ⟨i4, e4, h4⟩ := spec_imp_exists (show i3 + 1#usize ⦃ i => i.val = o'.me.party.val + 1 ⦄ by step as ⟨i, hi⟩; omega)
  have ep : (UScalar.cast .U8 i4).val = o'.me.party.val + 1 := cast8 _ _ h4 (by omega)
  obtain ⟨tk, etk, htk⟩ := spec_imp_exists (taken_spec names com (UScalar.cast .U8 i4) _ ep)
  rw [hcom, hparty] at htk
  by_cases held : c.held.isSome
  · have refused : @graupel_reshare.NewListed.store C.X st C.loaded.ring names x = .ok (.Err .BadTask) := by
      unfold graupel_reshare.NewListed.store
      simp only [lift, bind_tc_ok, ecom, e3, e4, etk, htk.2 (stands.2 held), if_true]
    rw [refused]
    refine ⟨?_, fun _ => ok_of (by rw [if_pos held])⟩
    rintro m ⟨⟨l, rfl⟩, -⟩
    refine ok_of ⟨?_, (if_pos held).symm⟩
    simp only [advance, hrun]
    rw [if_neg fun d => by have := d.2.2.2; rw [Option.isNone_iff_eq_none] at this; simp [this] at held]
    rfl
  have hc : c.held = none := Option.not_isSome_iff_eq_none.1 held
  obtain rfl : tk = false := Bool.eq_false_iff.2 fun z => held (stands.1 (htk.1 z))
  simp only [if_neg held]
  refine ⟨?_, fun hno => ?_⟩
  swap
  · unfold graupel_reshare.NewListed.store
    simp only [lift, bind_tc_ok, ecom, e3, e4, etk, Bool.false_eq_true, if_false]
    step with read as ⟨out, hout⟩
    rcases out with y | e
    · obtain ⟨l, a, b, -⟩ := hout
      exact (hno (.lists l) ⟨⟨l, rfl⟩, o', hrole, a, b⟩).elim
    · simp [hout.1, Residues.residual_eq]
  rintro m ⟨⟨l, rfl⟩, o, ho', hon, hx⟩
  obtain rfl : o' = o := by rw [hrole] at ho'; exact Option.some.inj ho'
  have same : ∀ l', On (·.val < C.L.n o'.q.new) l' → bytes x.val = listsBytes l' → l' = l := fun l' a b => funext fun j => by
    by_cases hj : j.val < C.L.n o'.q.new
    · have e := listBytes_inj ((lists_piece a hj).symm.trans (by rw [← b, hx, lists_piece hon hj]))
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 ((a j).2 hj)
      obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.1 ((hon j).2 hj)
      rw [hu, hu'] at e ⊢; exact congrArg some e
    · rw [Option.not_isSome_iff_eq_none.1 (mt (a j).1 hj), Option.not_isSome_iff_eq_none.1 (mt (hon j).1 hj)]
  have hlx : x.val.length = 840 * C.L.n o'.q.new := by rw [← bytes_length, hx, lists_length hon hN]
  have hll : st.list.len.val = 840 := by rw [vec_len_val, ← bytes_length, hlist, listBytes_length]
  rw [advance_lists C c g r o' rid hrun hc l hon]
  simp only [Setting.failed, hrun]
  unfold graupel_reshare.NewListed.store
  simp only [lift, bind_tc_ok, ecom, e3, e4, etk, Bool.false_eq_true, if_false]
  step with read as ⟨out, hout⟩
  rcases out with y | e
  swap
  · exact (hout.2 l hon hx).elim
  obtain ⟨l', a, b, hy⟩ := hout
  obtain rfl := same l' a b
  simp only [Coord.branch_ok, bind_tc_ok]
  have e1 := h3
  step with piece_spec x st.list.len i3 (by rw [hll, e1]; show _ ≤ x.val.length; omega) (by omega) as ⟨s, hs⟩
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 ((hon o'.me.party).2 hpn)
  have own : s.val = st.list.slice.val ↔ l' o'.me.party = some v := by
    rw [← bytes_inj, hs, hll, e1, bytes_take, bytes_drop, hx, lists_piece hon hpn, show st.list.slice.val = st.list.val from rfl,
      hlist, hu, Option.getD_some, Option.some.injEq]
    exact ⟨listBytes_inj, fun e => by rw [e]⟩
  simp only [vec_full, bind_tc_ok]
  rw [ne_of_eq _ (slice_eq s _)]
  simp only [bind_tc_ok, own]
  by_cases c1 : l' o'.me.party = some v
  swap
  · simp [c1]
  have hd : y.deref.val = y.val := by simp [alloc.vec.Vec.deref]
  simp only [c1, decide_true, Bool.not_true, Bool.false_eq_true, if_false, true_and, ne_eq, not_true_eq_false]
  step with one_polynomial_spec _ C.ring y.deref (UScalar.cast .Usize st.run.task.new.threshold) _ _ (hd ▸ hy)
    (by omega) (by omega) hN as ⟨b1, hb1⟩
  rw [hT] at hb1
  split
  swap
  · rename_i c2
    have c2' := mt hb1.2 c2
    refine ok_of ⟨by rw [if_neg fun p => c2' p.1], ?_⟩
    rw [if_pos (by simpa [Poly.valueAt] using c2')]
  rename_i c2
  step with small_at_zero_spec _ C.ring y.deref (UScalar.cast .Usize st.run.task.new.threshold) _ _ (hd ▸ hy)
    (by omega) (by omega) hN as ⟨b2, hb2⟩
  rw [hT] at hb2
  split
  swap
  · rename_i c3
    refine ok_of ⟨by rw [if_neg fun p => c3 (hb2.2 p.2)], ?_⟩
    rw [if_neg fun ⟨k, a, b⟩ => b (hb1.1 c2 k a)]
  rename_i c3
  rw [if_pos ⟨hb1.1 c2, hb2.1 c3⟩]
  unfold graupel_reshare.new_handle graupel_reshare.hash.reshare_handle
  step with C.hashes.handle st.view x (by simp only [Slice.length, hlx]; omega) as ⟨handle, hh⟩
  have eh := hh l' _ hon hx
  rw [hview] at eh
  simp only [Residues.zz_new, Residues.zz_get, bind_tc_ok, graupel_reshare.moved, lift]
  have htag : graupel_reshare.TAG.val = 32 := tag_val
  step as ⟨cap₀, hcap₀⟩
  step as ⟨cap, hcap⟩
  step as ⟨i2, h2⟩
  step with tags_loop_spec C c g r st.run o' rid handle hJ _ i2 ⟨alloc.vec.Vec.with_capacity U8 cap₀⟩ ⟨alloc.vec.Vec.with_capacity U8 cap⟩
    hold (by omega) rfl rfl as ⟨tags, owed, htags, howed⟩
  have hpk : graupel.pads.PAIR_KEY.val = 32 := by unfold graupel.pads.PAIR_KEY; rfl
  have et : (UScalar.cast .U8 (UScalar.cast .Usize st.run.task.new.threshold)).val = C.L.t o'.q.new := cast8 _ _ hT (by omega)
  have en : (UScalar.cast .U8 st.run.task.new.keys.len).val = C.L.n o'.q.new := cast8 _ _ hn hN
  step as ⟨i5, h5⟩
  step as ⟨zero, hzero⟩
  step as ⟨i6, h6⟩
  step with keys_loop_spec C c g r st.run o' rid hJ _ i6 _ ⟨zero⟩ o'.me.party hmeq hold (by omega) ep
    (by rw [hzero, h5, hpk, hn]) as ⟨pk, hpk1, hpk2⟩
  obtain ⟨r1, r2⟩ := ringBytes_of_limbs hshare
  have ds : st.share.val.deref.val = st.share.val.val := by simp [alloc.vec.Vec.deref]
  step with sharing_write_spec st.share.val.deref (by simp only [Slice.length, ds, hshare.1]) (by simp only [Slice.length, ds, hshare.1]; omega)
    (ds ▸ r1) as ⟨w, hw⟩
  unfold graupel_reshare.hash.record graupel_reshare.hash.reshare_coin_key
  step with C.hashes.record w.val.deref pk.val.deref share (keyList C g r rid o'.me.party (C.L.n o'.q.new)) _ (on_keyList C g r rid _ _)
    (by rw [← r2, ← ds, ← hw]; simp [alloc.vec.Vec.deref])
    (by rw [show pk.val.deref.val = pk.val.val by simp [alloc.vec.Vec.deref]]
        refine row_of_pieces hN (on_keyList C g r rid _ _) hpk1 fun j hj κ e => ?_
        rw [keyList, if_pos hj] at e
        exact Option.some.inj e ▸ hpk2 j hj) as ⟨record, hrec⟩
  rw [Setting.coin, if_neg (by have := ht.1; omega)] at hlast
  step with C.prfs.coin_key st.run.lasting.val.slice handle record g.hk hlast as ⟨coin, hcoin⟩
  simp only [graupel.key.KeyShare.new, bind_tc_ok]
  refine spec_bind (to_vec_spec _) fun sent hsent => ?_
  obtain rfl : sent = tags.val := alloc.vec.Vec.ext _ _ (by rw [hsent]; simp [alloc.vec.Vec.deref])
  have count (f : Number → Key) : (row (entries fun k => if o'.q.New k ∧ k ≠ o'.me then some (f k) else none)).length =
      32 * (C.L.n o'.q.new - 1) := by
    rw [Relay.row_on_length (T := (news o'.q).erase o'.me) fun k => by
      dsimp only; rw [mem_erase, Lead.mem_news']; split
      exacts [iff_of_true rfl (And.symm ‹_›), iff_of_false Bool.false_ne_true fun h => ‹¬ _› h.symm], card_erase_of_mem (Lead.mem_news.2 ⟨_, hmeq, hpn⟩), Lead.card_news hN]
  have lt : tags.val.val.length = 32 * (C.L.n o'.q.new - 1) := by rw [← bytes_length, htags]; exact count _
  have lo : owed.val.val.length = 32 * (C.L.n o'.q.new - 1) := by rw [← bytes_length, howed]; exact count _
  refine ok_of ⟨by rw [htags, eh]; rfl, ⟨_, rfl, ⟨⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩,
      by dsimp only; omega, by dsimp only; omega, ⟨_, hshare⟩, by dsimp only; omega⟩, fun z hz => ?_, hparty ▸ ep, hshare,
      fun j hj hne => ?_, ?_⟩, et, en, rfl, rfl, hsn.2.1, hcom, rfl, rfl, fun l'' ⟨o, ho', a, b⟩ => ?_, rfl, rfl, rfl,
      ⟨_, by omega, by omega, lt, lo⟩, lo, ?_⟩
  · refine spec_mono (C.key_id _ z (by exact ht.2.1) (by exact ht.2.2) hz) fun d e => ?_
    rw [e, h, ← eh]; dsimp only; rw [et, en]
  · have hne' : j ≠ c.seat.2 := hne
    show Are _ (if j = c.seat.2 then _ else _)
    rw [if_neg hne', ← hparty]
    exact hpk2 j (en ▸ hj)
  · show Are _ (if c.seat.2 = c.seat.2 then _ else _)
    rw [if_pos rfl, ← hparty, ← hrec, ← eh]
    exact hcoin
  · obtain rfl : o' = o := by rw [hrole] at ho'; exact Option.some.inj ho'
    exact hh l'' _ a b
  · rw [howed, hid]
    congr 2
    funext k
    exact if_ctx_congr Iff.rfl (fun h => by
      simp only [Setting.tagOf, Setting.pairKey, if_pos (show o'.q.Keyed o'.me k from ⟨h.2, .inl h.1⟩)]; rfl) fun _ => rfl
end Refine.GraupelReshare.Keep
