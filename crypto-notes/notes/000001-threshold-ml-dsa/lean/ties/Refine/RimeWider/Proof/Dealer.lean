import Refine.RimeWider.Proof.Dealer.Pieces
/-! # The dealer -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (slice_index)

namespace Dealer
theorem need_pos {p : Prop} (h : p) (w : Why) : need p w = .ok () := if_pos h
theorem need_neg {p : Prop} (h : ¬ p) (w : Why) : need p w = .error w := if_neg h
theorem ok_bind {α β : Type} (a : α) (f : α → Except Why β) : (Except.ok a >>= f) = f a := rfl
theorem error_bind {α β : Type} (w : Why) (f : α → Except Why β) : (Except.error w >>= f) = .error w := rfl
theorem blame_eq {l : List ℕ} {P : ℕ → Prop} {p : ℕ → Bool} (hp : ∀ a, p a = true ↔ ¬ P a) {o : Option ℕ} (h : l.find? p = o) :
    blame l P = o.elim (.ok ()) fun j => .error (.party j) := by
  rw [blame, show (fun a => decide (¬ P a)) = p from funext fun a => Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (hp a).symm), h]
  cases o <;> rfl

/-- The loop over the parties makes their parcels. -/
theorem parcels_spec [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {ρ : Row} (hF : Fills φ ρ) (hρ : ρ ∈ rows) (e : Values)
    (hl : e.val.length = ρ.N) (he : ∀ j ∈ ρ.parties, (owned e.val)[j - 1]!.length = 4160 ∧ φ.valid ((owned e.val)[j - 1]!.drop 2592))
    (dk head : Array U8 64#usize) (holders : alloc.vec.Vec U64) (hh : IsSets holders.val (ρ.holders φ)) (seeds : alloc.vec.Vec U8)
    (hs : bytes seeds.val = (List.range (ρ.holders φ).length).flatMap fun m => φ.H "deal" [bytes dk.val, le 1 1, le 8 m] 32)
    (n : U16) (hn : n.val = ρ.N + 1) :
    dealer.deal_loop ⟨1#u16, n⟩ e dk holders seeds head (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) ⦃ v keys =>
      (owned v.val = ρ.parties.map fun i =>
        let held := (ρ.held φ i).flatMap fun m => φ.H "deal" [bytes dk.val, le 1 1, le 8 m] 32
        let y := φ.enc ((owned e.val)[i - 1]!.drop 2592) (φ.H "deal" [bytes dk.val, le 1 3, le 8 i] 32)
        y.1 ++ Rime.xorBytes (held ++ φ.H "seeds" [bytes head.val, le 2 i, held]) (φ.H "parcel-pad" [y.2] (held.length + 64))) ∧
      (keys.val.map (bytes ·.val) = ρ.parties.map fun i =>
        (φ.enc ((owned e.val)[i - 1]!.drop 2592) (φ.H "deal" [bytes dk.val, le 1 3, le 8 i] 32)).2) ∧
      ∀ p ∈ v.val, p.val.length < 2 ^ 31 ⦄ := by
  have big := usize_big
  have ⟨_, _, n64, _⟩ := (tame hρ).sizes
  have within : ∀ S ∈ ρ.holders φ, S ⊆ Finset.Icc 1 64 := fun S hS =>
    (holders_mem hF hρ hS).2.trans (Finset.Icc_subset_Icc_right n64)
  generalize eP : (fun i => let held := (ρ.held φ i).flatMap fun m => φ.H "deal" [bytes dk.val, le 1 1, le 8 m] 32
      let y := φ.enc ((owned e.val)[i - 1]!.drop 2592) (φ.H "deal" [bytes dk.val, le 1 3, le 8 i] 32)
      y.1 ++ Rime.xorBytes (held ++ φ.H "seeds" [bytes head.val, le 2 i, held]) (φ.H "parcel-pad" [y.2] (held.length + 64))) = P
  generalize eQ : (fun i => (φ.enc ((owned e.val)[i - 1]!.drop 2592) (φ.H "deal" [bytes dk.val, le 1 3, le 8 i] 32)).2) = Q
  unfold dealer.deal_loop
  refine span_loop steps16 _ (fun k (s : alloc.vec.Vec U8 × alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec (Array U8 32#usize)) =>
    s.1 = seeds ∧ owned s.2.1.val = (List.range' 1 (k - 1)).map P ∧ s.2.2.val.map (bytes ·.val) = (List.range' 1 (k - 1)).map Q ∧
      ∀ p ∈ s.2.1.val, p.val.length < 2 ^ 31) _ _ _ _ ⟨rfl, rfl, rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨_, out, keys⟩ h1 h2 e' ⟨rfl, ho, hk, small⟩
    have h1 : 1 ≤ i.val := h1
    dsimp only at ho hk small
    have lo : out.val.length = i.val - 1 := by rw [← owned_length, ho]; simp
    have lk : keys.val.length = i.val - 1 := by simpa using congrArg List.length hk
    obtain ⟨l, v⟩ := he i.val (mem_parties.2 ⟨h1, by omega⟩)
    rw [owned_get _ (by omega)] at l v
    unfold dealer.deal_loop.body
    simp only [e', bind_tc_ok, lift]
    refine spec_bind (held_by_spec hX i ⟨h1, by omega⟩ _ (by rw [deref_val]; exact hh) within (holders_length hρ) _ _
      (fun _ => H_length ..) (by rw [deref_val]; exact hs) head) fun held eh => ?_
    have few := held_length (φ := φ) hρ i.val
    have most := (tame hρ).counts.1
    have lh : held.val.length = 32 * (ρ.held φ i.val).length + 64 := by
      rw [← bytes_length, eh, List.length_append, H_length, flatMap_length _ fun _ => H_length ..]; rfl
    step as ⟨j, hj⟩
    have hj : j.val = i.val - 1 := by simpa using hj
    refine spec_bind (slice_index e j (by omega)) fun u hu => ?_
    rw [hj] at hu; rw [← hu, bytes_length] at l; rw [← hu] at v
    rw [IDENTITY_val]
    refine spec_bind (vec_from u _ (by simp [l])) fun s es => ?_
    have es' : bytes s.val = (bytes u.val).drop 2592 := by rw [es, bytes_drop]; rfl
    refine spec_bind (parcel_spec hX dk i s held (by simp [es, l]) (es' ▸ v) (by omega)) ?_
    rintro ⟨p, key⟩ ⟨ep, ekey, lp⟩
    refine spec_bind (alloc.vec.Vec.push_spec out p (by omega)) fun o eo => ?_
    refine spec_bind (alloc.vec.Vec.push_spec keys key (by omega)) fun o' eo' => (spec_ok _).2 (.inl ⟨_, rfl, rfl, ?_, ?_, ?_⟩)
    · have eP' : bytes p.val = P i.val := by
        rw [ep, ← eP, es', hu, ← owned_get _ (by omega), lh, eh]
        simp only [Row.held, flatMap_length _ fun _ => H_length ..]
      dsimp only
      rw [eo, show i.val + 1 - 1 = i.val - 1 + 1 by omega, range'_succ, List.map_append, ← ho, show 1 + (i.val - 1) = i.val by omega,
        List.map_singleton, ← eP']
      simp [owned]
    · have eQ' : bytes key.val = Q i.val := by rw [ekey, ← eQ, es', hu, ← owned_get _ (by omega)]
      dsimp only
      rw [eo', show i.val + 1 - 1 = i.val - 1 + 1 by omega, range'_succ, List.map_append, List.map_append, ← hk,
        show 1 + (i.val - 1) = i.val by omega, List.map_singleton, List.map_singleton, ← eQ']
    · intro z hz
      rw [eo] at hz
      rcases List.mem_append.1 hz with k | k
      · exact small z k
      · rw [List.mem_singleton.1 k]; omega
  · rintro it it' ⟨_, out, keys⟩ e' ⟨rfl, ho, hk, small⟩
    simp only [dealer.deal_loop.body, e', bind_tc_ok]
    rw [show max (1#u16).val n.val - 1 = ρ.N by simp; omega] at ho hk
    exact (spec_ok _).2 ⟨_, rfl, ho, hk, small⟩
end Dealer
open Dealer

variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ)
include hX
theorem origin_spec (e : Values) (h : (owned e.val).flatten.length < 2 ^ 31) :
    dealer.origin e ⦃ a => bytes a.val = origin φ (owned e.val) ⦄ := Dealer.origin_spec hX e h
theorem deal_spec {x : params.Row} {ρ : Row} (hF : Fills φ ρ) (e : Values) (s : Array U8 64#usize) (h : IsRow x ρ) : dealer.deal x e s
    ⦃ (Gives (fun r z => Same r.1 z.1 ∧ owned r.2.val = z.2) · (deal φ ρ (owned e.val) (bytes s.val))) ⦄ := by
  have hρ := h.listed
  have ⟨_, _, n64, _⟩ := (tame hρ).sizes
  have g10 : ρ.grid ≤ 10 := by rcases (tame hρ).grid with c | c <;> omega
  have ⟨_, _, en, _, _, eg⟩ := h.sizes
  unfold dealer.deal deal
  refine spec_bind (parties_spec h) fun n hn => ?_
  split_ifs with c
  · rw [need_neg (by rw [owned_length]; simpa [← hn, nums] using c), error_bind]; exact (spec_ok _).2 rfl
  have hl : e.val.length = ρ.N := by simpa [← hn, nums] using c
  rw [need_pos (by rw [owned_length, hl]), ok_bind]
  refine spec_bind (invalid_spec hX e (by omega)) fun bad eb => ?_
  rw [hl] at eb
  rw [show List.range' 1 ρ.N = ρ.parties from rfl] at eb
  generalize eo : ρ.parties.find? _ = o at eb
  rw [blame_eq (fun _ => decide_eq_true_iff) eo]
  cases o with
  | some j =>
    have := (mem_parties.1 (List.mem_of_find?_eq_some eo)).1
    have eb : bad.val = j := eb
    rw [if_pos (by simp [nums]; omega), Option.elim, error_bind]
    exact (spec_ok _).2 (congrArg Why.party eb)
  | none =>
  have he : ∀ j ∈ ρ.parties, (owned e.val)[j - 1]!.length = 4160 ∧ φ.valid ((owned e.val)[j - 1]!.drop 2592) := fun j hj => by
    simpa using List.find?_eq_none.1 eo j hj
  have lens : ∀ j < e.val.length, (e.val[j]!).val.length = 4160 := fun j hj => by
    have := (he (j + 1) (mem_parties.2 ⟨by omega, by omega⟩)).1
    rwa [Nat.add_sub_cancel, owned_get _ hj, bytes_length] at this
  rw [if_neg (by simpa [nums] using eb), Option.elim, ok_bind]
  refine spec_bind (repeated_spec e lens) fun b hb => ?_
  split_ifs with c1
  · rw [need_neg (hb.1 c1), error_bind]; exact (spec_ok _).2 rfl
  rw [need_pos (not_not.1 (mt hb.2 c1)), ok_bind]
  have short : (owned e.val).flatten.length < 2 ^ 31 := by
    have : (owned e.val).flatten.length ≤ (owned e.val).length * 4160 := by
      rw [List.length_flatten]
      refine (List.sum_le_card_nsmul _ 4160 fun a ha => ?_).trans (by simp)
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      rw [owned_length] at hj
      rw [← getElem!_pos (owned e.val) j, owned_get _ hj, bytes_length, lens j hj]
    rw [owned_length] at this; omega
  refine spec_bind (origin_spec hX e short) fun og eog => spec_bind (digest_spec h hX) fun a ea => ?_
  refine spec_bind (hX.dealKey s a og) fun dk edk => spec_bind (holders_spec hX hF h) fun holders hh => ?_
  rw [ea, eog] at edk
  have edk : φ.H "deal-key" [bytes s.val, ρ.digest φ, origin φ (owned e.val)] = bytes dk.val := edk.symm
  simp only [edk, lift, bind_tc_ok, Array.to_slice_mut, ct.open_slice]
  refine spec_bind (hX.deal dk _ _ _ (by simp)) fun w hw => ?_
  have ew : bytes w.val = φ.H "deal" [bytes dk.val, le 1 4, le 8 0] 64 := hw
  have lw : w.val.length = 64 := by rw [← bytes_length, ew, H_length]
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simp [lw])) fun s2 e2 => ?_
  have es : ((Array.repeat 64#usize 0#u8).from_slice s2).val = w.val := by simp [e2, lw]
  generalize (Array.repeat 64#usize 0#u8).from_slice s2 = salt at es ⊢
  have lh : (alloc.vec.Vec.len holders).val = (ρ.holders φ).length := by
    have := congrArg List.length hh; simpa using this
  refine spec_bind (pieces_spec hX h dk salt _ (lh ▸ holders_length hρ)) ?_
  rintro ⟨seeds, total, drawn⟩ ⟨e1, e3, y, hy, sy, ey⟩
  rw [lh, es, ew] at e3 ey
  rw [lh] at e1
  unfold every
  beta_reduce
  rcases drawn with _ | _
  · rw [if_neg fun c3 => Bool.noConfusion (e3.2 fun m hm => c3 m (List.mem_range.2 hm))]
    exact (spec_ok _).2 rfl
  · have c2 : true = true := rfl
    rw [if_pos fun m hm => e3.1 c2 m (List.mem_range.1 hm), must, ok_bind]
    refine spec_bind (split_spec x.grid (by omega) total hy (small_mono sy (by norm_num))) ?_
    rintro ⟨phi, key⟩ ⟨l1, l2, hp⟩
    dsimp only at l1 l2 hp
    rw [eg] at hp
    refine spec_bind (hX.deal dk _ _ _ (by simp)) fun w1 hw1 => ?_
    have ew1 : bytes w1.val = φ.H "deal" [bytes dk.val, le 1 0, le 8 0] 32 := hw1
    have lw1 : w1.val.length = 32 := by rw [← bytes_length, ew1, H_length]
    refine spec_bind (cut_spec _ _ _ (by simp [lw1])) fun rho hr => ?_
    have er : bytes rho.val = φ.H "deal" [bytes dk.val, le 1 0, le 8 0] 32 := by
      rw [hr, deref_val, part, show (0#usize).val = 0 from rfl, List.drop_zero, List.take_of_length_le (by simp [lw1]), ew1]
    rw [show core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) rho () =
      ok rho.to_slice from rfl, bind_tc_ok]
    refine spec_bind (hX.matrix rho) ?_
    rintro ⟨m, good⟩ ⟨hm, -⟩
    have p0 : (0 : ℤ) < 2 ^ ρ.grid := by positivity
    have red : AllRed key.val 11 := AllLive.Tie.allRed_of l2.ge fun p hp' => by
      have := (hp p hp').2
      have := Int.emod_lt_of_pos (coef y p / 2 ^ ρ.grid) (show (0 : ℤ) < q by norm_num)
      omega
    refine spec_bind (image_spec hm _ (by rw [deref_val, l2]) (by rw [deref_val]; exact red)) fun t ⟨lt, rt, et⟩ => ?_
    rw [deref_val, image_of (y := onEach (· / 2 ^ ρ.grid) y) (u := 1) (fun p hp' => by
      rw [one_mul, coef_onEach _ _ hp', ← Int.cast_natCast, (hp p hp').2, ZMod.intCast_mod]), one_smul] at et
    have low : AllUnder (2 ^ ρ.grid) phi.val 11 := ⟨l1.ge, fun l hl' j hj => by
      have := (hp (256 * l + j) (by omega)).1
      have := Int.emod_lt_of_pos (coef y (256 * l + j)) p0
      rw [← AllLive.Tie.word_at _ _ _ hj]; zify; omega⟩
    have sum : y = ((List.range (ρ.holders φ).length).map fun m => if m ∈ List.range (ρ.holders φ).length then
        (RimeWider.piece φ ρ (φ.H "deal" [bytes dk.val, le 1 1, le 8 m] 32) (φ.H "deal" [bytes dk.val, le 1 4, le 8 0] 64) m).getD 0
        else 0).sum := by
      rw [ey c2]; exact congrArg List.sum (List.map_congr_left fun m hm => (if_pos hm).symm)
    rw [← sum, ← er, ← ew, ← es, ← eog, ← et]
    have made (d : Slice U8) (hd : d.val.length ≤ 2 ^ 16) : group.record x rho (alloc.vec.Vec.deref t) (alloc.vec.Vec.deref phi) salt og d
        ⦃ v => bytes v.val = record φ ρ (bytes rho.val) (fqs 6 t.val) (fun p => (coef y p % 2 ^ ρ.grid).toNat) (bytes salt.val)
          (bytes og.val) (bytes d.val) ⦄ := by
      refine spec_mono (record_spec hX h rho _ _ salt og d (by rw [deref_val]; exact ⟨lt, rt⟩) (by rw [deref_val]; exact ⟨l1, low⟩) hd)
        fun v hv => ?_
      rw [hv, deref_val, deref_val, record, record, packed_eq, AllLive.Tie.packed_congr (g := fun p => (coef y p % 2 ^ ρ.grid).toNat)
        fun p hp' => by rw [← (hp p (by omega)).1]; rfl]
    refine spec_bind (made _ (by simp)) fun v ev => spec_bind (hX.head _) fun head eh => ?_
    rw [deref_val, ev, show bytes (Array.to_slice (Std.Array.empty U8)).val = [] from rfl] at eh
    step as ⟨n1, hn1⟩
    refine spec_bind (parcels_spec hX hF hρ e hl he dk head holders hh seeds e1 n1 (by omega)) ?_
    rintro ⟨parcels, keys⟩ ⟨ep, ek, small⟩
    have lk : keys.val.length = ρ.N := by simpa [Row.parties] using congrArg List.length ek
    have lp : parcels.val.length = ρ.N := by rw [← owned_length, ep]; simp [Row.parties]
    refine spec_bind (digests_spec hX _ (by rw [deref_val]; omega)) fun d ed => ?_
    rw [deref_val, ep, List.flatMap_map] at ed
    have ld : d.val.length = 64 * ρ.N := by
      rw [← bytes_length, ed, List.length_flatMap]; simp [H_length, Row.parties, Nat.mul_comm]
    refine spec_bind (made _ (by rw [deref_val]; omega)) fun r er' => ?_
    rw [deref_val, ed] at er'
    rw [eh] at er' ep
    simp only [alloc.vec.Vec.deref_mut]
    refine spec_bind (hX.group _) fun gid eg' => ?_
    rw [deref_val, er'] at eg'
    refine spec_bind (seal_spec hX parcels.slice _ gid (by show parcels.val.length ≤ 64; omega) (by rw [deref_val, lk]; exact lp.symm)
      fun j hj => small _ (by rw [getElem!_pos _ j hj]; exact List.getElem_mem hj)) fun z ⟨lz, ez⟩ => (spec_ok _).2 ⟨er', ?_⟩
    have lz : z.val.length = ρ.N := lz.trans lp
    refine List.ext_getElem (by simp [owned, lz, Row.parties]) fun j h1 h2 => ?_
    have hj : j < ρ.N := by simpa [Row.parties] using h2
    have k1 := congrArg (·[j]?) ep
    have k2 := congrArg (·[j]?) ek
    have k3 := ez j (by show j < parcels.val.length; omega)
    simp only [owned, Row.parties, List.getElem?_map, List.getElem?_range' hj, List.getElem?_eq_getElem (show j < parcels.val.length by omega),
      List.getElem?_eq_getElem (show j < keys.val.length by omega), Option.map_some, Option.some.injEq] at k1 k2
    rw [deref_val, getElem!_pos z.val j (by omega), getElem!_pos keys.val j (by omega), k2,
      show parcels.slice.val[j]! = parcels.val[j]'(by omega) from getElem!_pos parcels.val j (by omega), k1, eg'] at k3
    simp only [owned, Row.parties, List.getElem_map, List.getElem_range']
    refine k3.trans ?_
    rw [Nat.add_comm j 1, Nat.one_mul]; rfl
end Refine.RimeWider
