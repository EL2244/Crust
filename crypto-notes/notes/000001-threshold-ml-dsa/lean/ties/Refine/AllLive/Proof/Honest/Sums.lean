import Refine.AllLive.Proof.Honest.Model
import Refine.AllLive.Proof.Ends
/-! # The honest run on the code gives the signature of the plain sums -/
noncomputable section
namespace AllLive.Tie
open Classical Finset Aeneas Aeneas.Std Aeneas.Std.WP Result Rust all_live
open Common hiding fixed
open AllLive (Row Record Dealt Signer Committed Session Flagged rows H deal encapsulate commit reveal flag respond)

/-! ## Runs that may stop -/
section
variable {α β γ δ σ : Type} {x : OptionT Result α} {o : Option β} {P : α → β → Prop} {Q : γ → δ → Prop}
/-- The run x returns, and stops just where o is none. -/
def Tracks (x : OptionT Result α) (o : Option β) (P : α → β → Prop) : Prop := ∃ y, x.run = ok y ∧ Option.Rel P y o
/-- The run x returns and does not stop. -/
def Sure (x : OptionT Result α) (P : α → Prop) : Prop := ∃ a, x.run = ok (some a) ∧ P a
theorem then_some {f : α → OptionT Result γ} {a} (h : x.run = ok (some a)) : (x >>= f).run = (f a).run := by
  show x.run >>= _ = _
  rw [h, bind_tc_ok]; rfl
theorem then_none {f : α → OptionT Result γ} (h : x.run = ok none) : (x >>= f).run = ok none := by
  show x.run >>= _ = _
  rw [h, bind_tc_ok]; rfl
theorem Tracks.bind {f : α → OptionT Result γ} {g : β → Option δ} (h : Tracks x o P)
    (k : ∀ a b, P a b → o = some b → Tracks (f a) (g b) Q) : Tracks (x >>= f) (o >>= g) Q := by
  obtain ⟨y, e, r⟩ := h
  cases r with
  | none => exact ⟨none, then_none e, .none⟩
  | some p => obtain ⟨z, e', r⟩ := k _ _ p rfl; exact ⟨z, (then_some e).trans e', r⟩
theorem Sure.bind {P : α → Prop} {f : α → OptionT Result γ} {o : Option δ} (h : Sure x P) (k : ∀ a, P a → Tracks (f a) o Q) :
    Tracks (x >>= f) o Q := by
  obtain ⟨a, e, p⟩ := h
  obtain ⟨z, e', r⟩ := k a p
  exact ⟨z, (then_some e).trans e', r⟩
theorem Sure.then {P : α → Prop} {R : γ → Prop} {f : α → OptionT Result γ} (h : Sure x P) (k : ∀ a, P a → Sure (f a) R) :
    Sure (x >>= f) R := by
  obtain ⟨a, e, p⟩ := h
  obtain ⟨z, e', r⟩ := k a p
  exact ⟨z, (then_some e).trans e', r⟩
theorem tracks_parties : ∀ {n : ℕ} {f : Fin n → OptionT Result α} {g : Fin n → Option β} {P : Fin n → α → β → Prop},
    (∀ i, Tracks (f i) (g i) (P i)) → Tracks (parties f) (Common.each n g) fun v w => ∀ i, P i (v i) (w i) ∧ g i = some (w i)
  | 0, _, _, _, _ => ⟨some Fin.elim0, rfl, .some fun i => i.elim0⟩
  | _ + 1, _, _, _, h => (h 0).bind fun _ _ p e => (tracks_parties fun i => h i.succ).bind fun _ _ q _ =>
    ⟨_, rfl, .some (Fin.cases ⟨p, e⟩ q)⟩
theorem sure_parties : ∀ {n : ℕ} {f : Fin n → OptionT Result α} {P : Fin n → α → Prop},
    (∀ i, Sure (f i) (P i)) → Sure (parties f) fun v => ∀ i, P i (v i)
  | 0, _, _, _ => ⟨Fin.elim0, rfl, fun i => i.elim0⟩
  | _ + 1, _, _, h => (h 0).then fun _ p => (sure_parties fun i => h i.succ).then fun _ q => ⟨_, rfl, Fin.cases p q⟩
theorem sure_passes {x : Result (Res α)} {p : Res α → Prop} {P : α → Prop} (h : x ⦃ v => p v ⦄) (k : ∀ v, p v → Gives v P) :
    Sure (passes x) P := by
  obtain ⟨v, e, hv⟩ := spec_imp_exists h
  obtain ⟨a, rfl, pa⟩ := k v hv
  exact ⟨a, by rw [passes, OptionT.run_mk, e, bind_tc_ok], pa⟩
theorem tracks_passes {x : Result (Res α)} {p : Res α → Prop} (h : x ⦃ v => p v ⦄)
    (k : ∀ v, p v → match o with | none => ∃ w, Refuses v w | some b => Gives v (P · b)) : Tracks (passes x) o P := by
  obtain ⟨v, e, hv⟩ := spec_imp_exists h
  cases o with
  | none => obtain ⟨_, _, rfl, -⟩ := k v hv; exact ⟨none, by rw [passes, OptionT.run_mk, e, bind_tc_ok], .none⟩
  | some b => obtain ⟨a, rfl, pa⟩ := k v hv; exact ⟨some a, by rw [passes, OptionT.run_mk, e, bind_tc_ok], .some pa⟩
theorem sure_steps {x : Result (Res α × σ)} {p : Res α × σ → Prop} {P : α → Prop} (S : σ → δ → Prop) {d} (h : x ⦃ v => p v ⦄)
    (k : ∀ v, p v → Gives v.1 P ∧ S v.2 d) : Sure (steps x) fun y => P y.1 ∧ S y.2 d := by
  obtain ⟨⟨v, s⟩, e, hv⟩ := spec_imp_exists h
  obtain ⟨⟨a, rfl, pa⟩, ps⟩ := k _ hv
  exact ⟨(a, s), by rw [steps, OptionT.run_mk, e, bind_tc_ok], pa, ps⟩
theorem sure_gathered {n : ℕ} (hn : n ≤ 25) (f : Fin n → alloc.vec.Vec U8) {b : Fin n → Bytes} (h : ∀ i, bytes (f i).val = b i) :
    Sure (gathered f) fun s => s.length = n ∧ owned s.val = List.ofFn b := by
  have fit : (List.ofFn f).length ≤ Usize.max := by have := usize_big; rw [List.length_ofFn]; omega
  refine ⟨.from (List.ofFn f) fit, ?_, by simp [Slice.length], ?_⟩
  · rw [gathered, listed, dif_pos fit]; exact bind_tc_ok ..
  · simp only [owned, Slice.from_val, List.map_ofFn]; exact congrArg _ (funext h)
theorem each_none : ∀ {n : ℕ}, 1 ≤ n → Common.each n (fun _ => (none : Option β)) = none
  | _ + 1, _ => rfl
end

section
variable {φ : Fns} {O : Oracles} [all_live.Ext] {R : (r : Row) → Links r} {desk} (M : Claims φ O R)
  (D : CoordinatorClaims φ O R desk) {r : Row} (hr : r ∈ rows)
include M D hr

/-- From the accept bits to the end. -/
theorem last_round (v : Drawn r) {g s} {x : r.Party → party.Signer} {f : r.Party → party.Flagged × alloc.vec.Vec U8} {a : r.Party → Signer r}
    {fl : r.Party → Flagged r} {d : Desk r} {lb}
    (hg : (R r).group g v.record) (hx : ∀ i, (R r).signer (x i) (a i)) (hs : desk r s v.record d) (st : d.stage = 3)
    (hf : ∀ i, (R r).flagged (f i).1 (a i) (fl i) ∧ bytes (f i).2.val = bitsBytes (v.bits i))
    (hp : ∀ k, pickOf φ O v.record d k = v.pick O k) (hi : ∀ i, (a i).i = i) (hk : ∀ i j, (a i).keys j = (a j).keys i)
    (ha : ∀ i, (a i).x = v.x i) (hl : ∀ i, fl i = ⟨lb, v.y i, fun k => (v.pick O k).map fun p => ⟨p.ct, p.c⟩, v.bits i⟩) (b : Bytes) :
    Sure ((gathered fun i => (f i).2) >>= fun bits => steps (s.flagged g bits) >>= fun
      | (none, _) => pure (b, none)
      | (some request, s) =>
        (parties fun i => passes ((x i).respond (f i).1 request.deref)) >>= gathered >>= fun responses =>
        steps (s.responded g responses) >>= fun (σ, _) => pure (b, σ.map fun σ => bytes σ.val))
      fun y => y = (b, v.signature O) := by
  have hN := (tame hr).sizes.2.2
  refine (sure_gathered hN _ fun i => (hf i).2).then fun bits ⟨l, e⟩ => ?_
  have all : (fun k : Fin r.K => (List.range r.N).all fun j => bitsOf r.K ((owned bits.val).getD j []) k) =
      fun k => decide (∀ i, v.bits i k) := funext fun k => by
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, e]
    exact ⟨fun h i => by have := h i.val (List.mem_range.2 i.isLt); rwa [getD_ofFn, bitsOf_bitsBytes] at this,
      fun h j hj => by rw [getD_ofFn _ ⟨j, List.mem_range.1 hj⟩, bitsOf_bitsBytes]; exact h _⟩
  have asked : askedOf φ O v.record d (fun k => decide (∀ i, v.bits i k)) = v.asked O := by
    simp only [askedOf, Drawn.asked, hp, Bool.decide_and, Bool.decide_eq_true]
  have good : firstBadBits (owned bits.val) r.K = none := List.find?_eq_none.2 fun j hj k => of_decide_eq_true k (by
    rw [e, List.length_ofFn, List.mem_range] at hj
    exact ⟨_, e ▸ getD_ofFn _ ⟨j, hj⟩⟩)
  refine (sure_steps (desk r · v.record) (D.flagged r hr s _ d g hs hg bits) fun y k => by
    rw [if_neg (fun c => c.elim (· st) (· l)), good] at k
    simp only [all, asked] at k
    exact k).then ?_
  rintro ⟨_ | request, s⟩ ⟨ho, hs⟩ <;> dsimp only at ho hs ⊢ <;> split at ho <;> try cases ho
  · next c => exact ⟨_, rfl, by rw [Drawn.signature, c]; rfl⟩
  next c =>
  have ho : bytes request.val = wantBytesList (v.asked O) := Option.some.inj ho
  have sorted : (v.asked O).Pairwise (· < ·) := ((List.pairwise_lt_finRange _).filter _).sublist (List.take_sublist ..)
  have mem (k) (h : k ∈ v.asked O) : (∀ i, v.bits i k) ∧ (v.pick O k).isSome :=
    of_decide_eq_true (List.mem_filter.1 (List.mem_of_mem_take h)).2
  have want : IsWant (bytes request.deref.val) (v.asked O).toFinset := ⟨by simpa [List.toFinset_nonempty_iff] using c,
    (List.toFinset_card_le _).trans (List.length_take_le ..), by rw [deref_val, ho, wantBytes, listOf_toFinset sorted]; rfl⟩
  let z (i : r.Party) (k : Fin r.K) : Vec 5 Fq := (answerAt O (a i) (fl i) k).getD 0
  have ez (i k p) (h : v.pick O k = some p) : answerAt O (a i) (fl i) k =
      some (modq ((v.y i k).1 + scale p.c (v.x i).1) + ∑ j, signedMask O (a i) lb k.val j) := by
    rw [answerAt, hl, ha]; simp only [h, Option.map_some]
  refine ((sure_parties (P := fun i (out : alloc.vec.Vec U8) =>
    bytes out.val = (v.asked O).flatMap fun k => bitPack 23 fun m => (z i k m).val) fun i => ?_).then fun _ h =>
    sure_gathered hN _ h).then fun zs ⟨l, e⟩ => ?_
  · refine sure_passes (M.respond r hr _ _ _ _ _ (hx i) (hf i).1 request.deref) fun y k => ?_
    have bits : ∀ k ∈ (v.asked O).toFinset, (fl i).bits k := fun k h => by rw [hl]; exact (mem k (List.mem_toFinset.1 h)).1 i
    rw [if_neg (own _)] at k
    have k := k.2 _ want
    rw [if_neg (not_not.2 bits), run_respond _ _ ⟨want.1, want.2.1, bits⟩] at k
    obtain ⟨_, ⟨⟩, out, rfl, ko⟩ := k
    refine ⟨out, rfl, ko.trans ?_⟩
    rw [responses_listOf, listOf_toFinset sorted]
    refine List.flatMap_congr fun k h => ?_
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (mem k h).2
    simp only [answerBytes, z, ez i k p hp, Option.elim_some, Option.getD_some]
  have fit : firstOff (owned zs.val) (3680 * (v.asked O).length) = none := by
    rw [e]; exact firstOff_none fun j => Fips204.length_flatMap_const _ _ _ fun _ => by rw [bitPack_length]
  have read (j : r.Party) (m hm i) : responseOf ((owned zs.val).getD j.val []) m i = (z j ((v.asked O)[m]'hm) i).val := by
    rw [e, getD_ofFn, responseOf_flatMap]
  have narrow : firstWideAll (owned zs.val) (v.asked O).length = none :=
    List.findSome?_eq_none_iff.2 fun m hm => List.find?_eq_none.2 fun j hj k => by
      rw [e, List.length_ofFn, List.mem_range] at hj
      obtain ⟨i, hi⟩ := of_decide_eq_true k
      rw [read ⟨j, hj⟩ m (List.mem_range.1 hm)] at hi
      exact absurd (ZMod.val_lt _) (not_lt.2 hi)
  have sig : firstSignature φ O v.record (flaggedDesk d (v.asked O) fun k => decide (∀ i, v.bits i k)) (owned zs.val) = v.signature O := by
    refine findSome_range _ (v.asked O) _ fun m hm => ?_
    obtain ⟨p, hp'⟩ := Option.isSome_iff_exists.1 (mem _ (List.getElem_mem hm)).2
    rw [show pickOf φ O v.record (flaggedDesk ..) _ = pickOf φ O v.record d _ from rfl, hp, hp', Option.bind_some, Option.bind_some]
    refine congrArg _ ?_
    simp only [read _ m hm, ZMod.natCast_zmod_val, z, ez _ _ p hp', Option.getD_some]
    rw [sum_add_distrib, masks_cancel a hi hk, add_zero, sum_responses]; rfl
  refine (sure_steps (desk r · v.record) (D.responded r hr s _ _ g hs hg zs) fun y k => by
    rw [if_neg (fun c => c.elim (· rfl) (· l))] at k
    rw [show (flaggedDesk d (v.asked O) fun k => decide (∀ i, v.bits i k)).asked = v.asked O from rfl, fit, narrow, sig] at k
    exact k).then ?_
  rintro ⟨σ, _⟩ ⟨h, -⟩
  exact ⟨_, rfl, congrArg _ h⟩

theorem tracks (seeds coins fresh) (ctx msg : Slice U8)
    (kem : ∀ i, let ek i := φ.ek (seeds i); let c := run (κ := φ) O (encapsulate (dealt φ r (seedFor O r coins ek)) ek i)
      φ.dec (seeds i) c.1 = c.2) :
    Tracks (honest r seeds coins fresh ctx msg) (plainRun φ O r seeds coins fresh (bytes ctx.val) (bytes msg.val))
      fun y v => y = (recordBytes r v.record, v.signature O) := by
  have ⟨h1, h2, hN⟩ := (tame hr).sizes
  unfold honest plainRun
  obtain ⟨row, e, hrow⟩ := find_ok (Y := ⟨φ, r, ∅, 0, 0⟩) M hr
  refine Sure.bind (P := (IsRow · r)) ⟨row, e, hrow⟩ fun row hrow => ?_
  refine ((sure_parties (P := fun i (k : alloc.vec.Vec U8) => bytes k.val = bs (φ.ek (seeds i))) fun i => ?_).then fun _ h =>
    sure_gathered hN _ h).bind fun keys ⟨l, e⟩ => ?_
  · obtain ⟨k, e, h⟩ := spec_imp_exists (M.enrol (arr 64#usize (seeds i)))
    exact ⟨k, by rw [OptionT.run_lift, e]; exact bind_tc_ok .., dig_arr (seeds i) ▸ h⟩
  refine (tracks_passes (P := fun out d => bytes out.1.val = recordBytes r d.record ∧
    owned out.2.val = (List.finRange r.N).map fun i => parcelBytes (d.parcels i))
    (M.deal r hr row hrow keys (arr 64#usize coins)) fun y k => ?_).bind ?_
  · rw [if_neg (not_not.2 l), e, dig_arr] at k
    split at k
    · next j ej =>
      rw [run_deal, if_neg fun c => by rw [firstBad_none c] at ej; cases ej]
      exact ⟨_, k⟩
    · simp only [getD_ofFn, fix_ofFn] at k
      split at k <;> rename_i c <;> rw [c]
      exacts [⟨_, k⟩, k]
  rintro ⟨record, parcels⟩ d ⟨hrec, hpar⟩ hd
  dsimp only at hrec hpar ⊢
  have fits := dealt_fits hd
  have hb : bytes record.deref.val = recordBytes r d.record := by rw [deref_val, hrec]
  rw [run_groupOf]
  let a (i : r.Party) : Signer r := ⟨⟨gidOf φ O d.record, pkOf O d.record, tOf d.record⟩, i, d.x i, d.keys i⟩
  refine (sure_parties (P := fun i x => (R r).signer x (a i)) fun i => ?_).bind fun x hx => ?_
  · have lt := i.isLt
    have iv : (u16 (i.val + 1)).val = i.val + 1 := u16_val (by omega)
    have lp : parcels.val.length = r.N := by simpa [owned] using congrArg List.length hpar
    have hp : bytes parcels.val[i.val]!.deref.val = parcelBytes (d.parcels i) := by
      rw [deref_val, ← owned_getD _ (by omega), hpar, ← List.ofFn_eq_map, getD_ofFn]
    obtain ⟨pl, pp⟩ := parcelOf_parcelBytes (d.parcels i)
    refine sure_passes (M.load _ _ _ _) fun y k => ?_
    have k := k.2 r hr d.record fits hb
    rw [dif_neg (by omega), if_neg (not_not.2 (by rw [Slice.length, ← bytes_length, hp, pl]))] at k
    simp only [iv, Nat.add_sub_cancel, Fin.eta, dig_arr, hp, pp, load_dealt hd hr i _ (kem i)] at k
    obtain ⟨x, rfl, k, -⟩ := k
    exact ⟨x, rfl, k⟩
  refine (sure_passes (P := ((R r).group · d.record)) (M.read _) fun y k => ?_).bind fun g hg => ?_
  · obtain ⟨g, rfl, k, -⟩ := k.2 r hr d.record fits hb
    exact ⟨g, rfl, k⟩
  refine (tracks_parties (P := fun i y c => (R r).committed y.1 (a i) c.1 ∧ bytes y.2.val = commitBytes (c.1.cm, c.2)) fun i =>
    tracks_passes (M.commit r hr _ _ (hx i) (arr 48#usize (fresh i))) fun y k => ?_).bind fun c m hc _ => ?_
  · rw [seed_arr] at k
    split at k <;> rename_i c <;> rw [c]
    exacts [⟨_, k⟩, k]
  refine (sure_gathered hN _ fun i => (hc i).1.2).bind fun commits ⟨l, e⟩ => ?_
  refine (sure_passes (D.committed r hr g _ hg commits) fun y k => by
    rw [if_neg (not_not.2 l), e, firstOff_none fun j => by rw [commitBytes, List.length_append, List.length_ofFn, wrapsBytes_length],
      committedDesk_eq] at k
    exact k).bind fun s hs => ?_
  by_cases long : 256 ≤ ctx.length
  · obtain ⟨⟨y, s⟩, e, k⟩ := spec_imp_exists (D.reveal r hr s _ _ g hs hg ctx msg)
    rw [if_pos (.inr long)] at k
    obtain ⟨⟨_, rfl, -⟩, -⟩ := k
    have no (i) : run (κ := φ) O (reveal (a i) (m i).1 (bytes ctx.val) (bytes msg.val) (fun j => (m j).1.cm) (∑ j, (m j).2)) = none := by
      unfold reveal; rw [if_neg fun c => absurd c.1 (by rw [bytes_length]; exact not_lt.2 long)]; rfl
    refine ⟨none, then_none (by rw [steps, OptionT.run_mk, e, bind_tc_ok]), ?_⟩
    simp only [a] at no
    simp only [no, Option.bind_eq_bind, Option.bind_none, each_none (h1.trans h2)]
    exact .none
  refine (sure_steps (desk r · d.record) (D.reveal r hr s _ _ g hs hg ctx msg) fun y k => by
    rw [if_neg (fun c => c.elim (· rfl) long)] at k; exact k).bind ?_
  rintro ⟨request, s⟩ ⟨hq, hs⟩
  dsimp only at hq hs ⊢
  generalize hmu : muOf φ O d.record (bytes ctx.val) (bytes msg.val) = mu at hs ⊢
  generalize hcm : (fun j => (m j).1.cm) = cms at hq hs ⊢
  generalize hsum : ∑ j, (m j).2 = sum at hq hs ⊢
  let e : Session r := ⟨mu, run (κ := φ) O (H (.session (gidOf φ O d.record) mu cms sum) : AllLive.Code r φ.kem Dig), cms, sum⟩
  have he (i) : run (κ := φ) O (reveal (a i) (m i).1 (bytes ctx.val) (bytes msg.val) cms sum) = some e := by
    unfold reveal
    rw [if_pos ⟨by rw [bytes_length]; exact not_le.1 long, by rw [← hcm]⟩]
    subst hmu; rfl
  obtain ⟨ql, qq⟩ := revealOf_revealBytes cms sum
  refine (sure_parties (P := fun i y => (R r).revealed y.1 (a i) ((m i).1, e) ∧ bytes y.2.val = bs (m i).1.sd) fun i =>
    sure_passes (M.reveal r hr _ _ _ _ _ (hx i) (hc i).1.1 request.deref ctx msg) fun y k => ?_).bind fun v hv => ?_
  · rw [if_neg (own _), if_neg (not_not.2 (by rw [Slice.length, ← bytes_length, deref_val, hq, ql]))] at k
    simp only [deref_val, hq, qq, he] at k
    rw [if_neg (not_not.2 (by rw [← hcm])), if_neg long] at k
    obtain ⟨_, ⟨⟩, y, rfl, k1, -, k2⟩ := k
    exact ⟨y, rfl, k1, k2⟩
  generalize hsd : (fun j => (m j).1.sd) = sds
  have true_seeds : firstFalseSeed φ O (gidOf φ O d.record) sds cms = none :=
    List.find?_eq_none.2 fun j _ k => of_decide_eq_true k (by rw [← hsd, ← hcm]; exact (commit_some (hc j).2).1)
  refine (sure_gathered hN _ (b := fun i => bs (sds i)) fun i => by rw [← hsd]; exact (hv i).2).bind fun seeds' ⟨l, e'⟩ => ?_
  refine (sure_steps (desk r · d.record) (D.revealed r hr s _ _ g hs hg seeds') fun y k => by
    rw [if_neg (fun c => c.elim (· rfl) (· l)), e', firstOff_none fun _ => List.length_ofFn] at k
    simp only [getD_ofFn, show ∀ j, part (bs (sds j)) 0 48 = sds j from fun j => by rw [← List.append_nil (bs _), part_bs],
      true_seeds] at k
    exact k).bind ?_
  rintro ⟨request, s⟩ ⟨hq, hs⟩
  dsimp only at hq hs ⊢
  simp only [a] at he
  simp only [he, Option.bind_eq_bind, Option.bind_some]
  refine (tracks_parties (P := fun i y f => (R r).flagged y.1 (a i) f ∧ bytes y.2.val = bitsBytes f.bits) fun i =>
    tracks_passes (M.flag r hr _ _ _ _ _ _ (hx i) (hv i).1 request.deref) fun y k => ?_).bind fun f fl hf _ => ?_
  · rw [if_neg (own _), if_neg (not_not.2 (by rw [Slice.length, ← bytes_length, deref_val, hq, seedsBytes, each_length])),
      deref_val, hq, seedsOf_seedsBytes, show firstFalseSeed φ O (a i).g.gid sds e.cms = none from true_seeds] at k
    dsimp only at k
    split at k <;> rename_i c <;> rw [c]
    exacts [⟨_, k⟩, k]
  let w : Drawn r := ⟨d.record, mu, d.x, fun i => (m i).1.y, fun i => (fl i).bits⟩
  have opens (k) : sum k - ∑ j, run (κ := φ) O (H (.commitPad (gidOf φ O d.record) j (sds j) k) : AllLive.Code r φ.kem _) =
      ∑ i, r.cell (image (O.mat d.record.rho) ((m i).1.y k)) := by
    rw [← hsum, ← hsd, Finset.sum_apply, sum_congr rfl fun i _ => (commit_some (hc i).2).2 k, sum_add_distrib]
    exact add_sub_cancel_right ..
  have picks (k) : steerAt O.fips r (O.mat d.record.rho) (tOf d.record) mu (r.opened (sum k - ∑ j, run (κ := φ) O
      (H (.commitPad (gidOf φ O d.record) j (sds j) k) : AllLive.Code r φ.kem _))) = w.pick O k := by rw [opens]; rfl
  obtain ⟨y, ey, rfl⟩ := last_round M D hr w (a := a) (fl := fl) hg hx hs rfl (fun i => (hf i).1) picks (fun _ => rfl) (dealt_keyed hd).2 (fun _ => rfl) (fun i => by
      have := (hf i).2
      rw [run_flag (a i) _ e sds true_seeds (P := w.pick O) (funext fun k => (picks k).symm) rfl] at this
      obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 this
      rw [← h]; simp only [w, ← h]; rfl) (bytes record.val)
  exact ⟨_, ey, .some (by rw [hrec])⟩
end

theorem sums_of (h : Refines) : Sums := by
  intro φ O _ hX r hr seeds coins fresh ctx msg kem o
  obtain ⟨R, desk, M, D, -⟩ := h φ O hX
  refine ⟨?_, fun v hv => ?_⟩
  · obtain ⟨y, e, k⟩ := tracks M D hr seeds coins fresh ctx msg kem
    rw [e]
    change Option.Rel _ y o at k
    clear_value o
    cases k with
    | none => rfl
    | some k => rw [k]; rfl
  · obtain ⟨d, hd, hv⟩ := Option.bind_eq_some_iff.1 hv
    obtain ⟨_, -, hv⟩ := Option.bind_eq_some_iff.1 hv
    obtain ⟨_, -, hv⟩ := Option.bind_eq_some_iff.1 hv
    cases hv
    exact (dealt_keyed hd).1
end AllLive.Tie
