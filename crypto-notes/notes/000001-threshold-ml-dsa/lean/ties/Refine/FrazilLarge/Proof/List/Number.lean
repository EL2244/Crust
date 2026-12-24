import Refine.FrazilLarge.Proof.List.Steps
import Refine.FrazilLarge.Proof.List.Put
import Refine.FrazilLarge.Proof.List.Point
/-! # The step Number -/
noncomputable section
namespace Refine.FrazilLarge.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.SeedEngine.Proof Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.list (Signer Position)
open frazil_large.stock (Attempt Kit Load)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
open Refine.Frazil (Ident Chosen challengeBytes under)

variable [G : Given] [X : frazil.Ext]
/-- The own point of the number at a position. -/
def pointFor (s : Signer) (x : Position × Taken) : Bytes :=
  pointBytes (numberPoint (seen .Wide s.share.vectors.gamma) x.2.c x.2.cc x.1.attempt x.1.kit)
theorem pick_spec (hX : Real X) (P : Picks) (s : Signer) (hs : FitSigner s) (l : list.List) (κ : Slice U8) (i : Usize) {y}
    (hi : i.val < l.positions.val.length) (hp : FitPosition s.share.group.profile l.positions.val[i.val])
    (h1 : l.points.val.length < 2 ^ 50) (h2 : l.picks.val.length < 2 ^ 50)
    (e : pickAt s.share.group (bytes l.mu.val) (bytes κ.val) (bytes l.d.val) i.val (nats l.positions.val[i.val].attempt.w.val) = some y) :
    list.List.pick l s κ i ⦃ b l' => match y with
      | none => b = false
      | some x => b = true ∧ ∃ r, IsChosen r x ∧ l' = { l with picks := l'.picks, points := l'.points } ∧ l'.picks.val = l.picks.val ++ [r] ∧
          bytes l'.points.val = bytes l.points.val ++ pointFor s (l.positions.val[i.val], takenOf x) ⦄ := by
  have := umax
  unfold list.List.pick
  rw [index_eq _ i hi, bind_tc_ok]
  refine spec_bind (((P hX).2 _ hs.share.1.group).2.2 s.table l.mu l.d κ i _ y hs.table (by simpa using hp.1.w.resolve_left hp.2.1)
    (by simpa using e)) fun o ho => ?_
  cases ho with
  | none => exact (spec_ok _).2 rfl
  | @some r x hr =>
    have et := (taken_iff r x).2 ⟨hr.1, hr.2.1⟩
    refine spec_bind (point_spec s hs r _ _ ⟨x, et, hr.2.2⟩ hp.1.u hp.2.2) fun a ha => ?_
    refine spec_bind ((G.points G.words).2.2.1 a).2.2 fun b hb => ?_
    simp only [lift, bind_tc_ok]
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun v hv => spec_bind (push_at _ _ (by omega)) fun w hw =>
      (spec_ok _).2 ⟨rfl, r, hr, rfl, hw, ?_⟩
    rw [hv, bytes_append, to_slice_val, hb, ha, et]; rfl

/-- Pick at a position, the list after all picks, and the MACs toward the first k signers. -/
def pickFor (s : Signer) (o : Opened) (κ : Bytes) (x : Position × ℕ) : Try Taken := do
  takenOf <$> must .Test (← drawn (pickAt s.share.group o.mu κ o.d x.2 (nats x.1.attempt.w.val)))
def numbered (s : Signer) (o : Opened) (κ : Bytes) (picks : List Taken) : Opened := { o with
  picks, points := (o.positions.zip picks).flatMap (pointFor s), d := numberDigest o.d κ (picks.flatMap Taken.bytes) }
def macsTo (s : Signer) (o : Opened) (k : ℕ) : Bytes := ((o.signers.take k).filter (· ≠ s.share.me.val)).flatMap (o.mac s s.share.me.val · o.points)
omit G X in
theorem number_eq (s : Signer) (o : Opened) (κ : Bytes) : o.number s κ = need (κ.length = 32 ∧ o.picks = []) .Malformed >>= fun _ =>
    o.positions.zipIdx.mapM (pickFor s o κ) >>= fun picks => let o' := numbered s o κ picks
      pure ({ o' with chain := chainStart o'.d s.share.me.val (o'.key s 1 0), wrap := o'.key s 1 0 }, o'.terms s 1 0 (o.coin + kOf κ) ++
        wrapped o'.d s.share.me.val (o'.key s 1 0) (o'.points ++
          macsTo s o' (if s.share.group.profile.absent then 0 else s.share.group.profile.terms.f.val + 1))) := by
  unfold Opened.number macsTo
  dsimp only
  cases s.share.group.profile.absent <;> rfl
omit G X in
theorem points_length (s : Signer) {l : List Position} {xs : List Taken} (h : xs.length ≤ l.length) :
    ((l.zip xs).flatMap (pointFor s)).length = 64 * xs.length := by
  rw [flat_length (n := 64) (f := pointFor s) fun _ _ => pointBytes_length _, List.length_zip, min_eq_right h]
omit G X in
theorem macsTo_length (s : Signer) (o : Opened) (k : ℕ) : (macsTo s o k).length ≤ 32 * k :=
  (flat_length (n := 32) fun _ _ => short_length ..).trans_le
    (Nat.mul_le_mul_left _ ((List.length_filter_le ..).trans (List.length_take_le ..)))

omit G X in
theorem zip_snoc {α β : Type} : ∀ (l : List α) (xs : List β) (y : β) {i : ℕ} (_ : xs.length = i) (h : i < l.length),
    l.zip (xs ++ [y]) = l.zip xs ++ [(l[i], y)]
  | _ :: _, [], _, _, rfl, _ => by simp
  | _ :: l, _ :: xs, y, _, rfl, h => by simpa using zip_snoc l xs y rfl (by simpa using h)

/-- After k positions. -/
def Picked (s : Signer) (l : list.List) (κ : Bytes) (w : Except Abort (List Taken)) (k : ℕ) (x : list.List × Bool) : Prop :=
  if x.2 then ∃ xs, (l.positions.val.zipIdx.take k).mapM (pickFor s (opened l) κ) = some (.ok (xs.map takenOf)) ∧ xs.length = k ∧
    List.Forall₂ IsChosen x.1.picks.val xs ∧ x.1 = { l with picks := x.1.picks, points := x.1.points } ∧
    bytes x.1.points.val = (l.positions.val.zip (xs.map takenOf)).flatMap (pointFor s) else w = .error .Test
theorem picks_spec (hX : Real X) (P : Picks) (s : Signer) (hs : FitSigner s) (l : list.List) (κ : Slice U8) {w}
    (n16 : l.positions.val.length ≤ 16) (fit : ∀ x ∈ l.positions.val, FitPosition s.share.group.profile x) (c : l.picks.val = [])
    (p0 : l.points.val = []) (ew : l.positions.val.zipIdx.mapM (pickFor s (opened l) (bytes κ.val)) = some w) :
    let g := s.share.group; let p := g.profile
    list.List.number_loop0 ⟨0#usize, l.positions.len⟩ l p.t p.terms.n p.terms.f p.terms.slots p.terms.base p.terms.numbers p.panels p.digits p.chain p.groups
      p.absent p.few g.setup g.kid g.pk g.t g.a g.tr s.share.me s.share.own s.share.vectors s.share.keys s.keys s.layer s.table s.readers s.loads s.without κ true
      ⦃ Picked s l (bytes κ.val) w l.positions.val.length ⦄ := by
  unfold list.List.number_loop0
  refine index_loop _ (Picked s l (bytes κ.val) w) _ _ _ _ (by simp) ⟨[], rfl, rfl, by simp [c], rfl, by simp [p0]⟩ ?_ ?_
  · rintro i it it' ⟨x, good⟩ hi e h
    have hi : i.val < l.positions.val.length := by simpa using hi
    simp only [list.List.number_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    cases good
    · exact (spec_ok _).2 ⟨_, rfl, h⟩
    obtain ⟨xs, h1, h2, h3, h4, h5⟩ : ∃ xs, _ := h
    obtain ⟨picks, points, rfl⟩ : ∃ a b, x = { l with picks := a, points := b } := ⟨_, _, h4⟩
    dsimp only at h3 h5
    have l3 := h3.length_eq
    have l5 := congrArg List.length h5
    rw [points_length s (by simp; omega), bytes_length, List.length_map] at l5
    have step := mapM_step (k := i.val) (by simpa using hi) ew h1
    rw [List.getElem_zipIdx, zero_add, pickFor] at step
    generalize ey : pickAt _ _ _ _ _ _ = y at step
    rcases y with _ | y
    · rcases step with ⟨_, ⟨⟩, -⟩ | ⟨_, ⟨⟩, -⟩
    refine spec_bind (pick_spec hX P s hs { l with picks := picks, points := points } κ i hi (fit _ (List.getElem_mem _))
      (by dsimp only; omega) (by dsimp only; omega) ey)
      fun ⟨good, x'⟩ h => (spec_ok _).2 ⟨_, rfl, ?_⟩
    cases y with
    | none =>
      obtain rfl : good = false := h
      rcases step with ⟨_, k', k⟩ | ⟨_, ⟨⟩, -⟩
      obtain rfl := Except.error.inj (try_inj.1 k')
      exact k
    | some y =>
      obtain ⟨rfl, r, g1, g2, g3, g4⟩ : good = true ∧ _ := h
      rcases step with ⟨_, ⟨⟩, -⟩ | ⟨_, k', k⟩
      obtain rfl := Except.ok.inj (try_inj.1 k')
      refine ⟨xs ++ [y], by simpa using k, by simp [h2], g3 ▸ List.rel_append h3 (.cons g1 .nil), g2, ?_⟩
      dsimp only at g4 ⊢
      rw [g4, h5, List.map_append]
      rw [List.map_singleton, zip_snoc _ _ _ (by simp [h2]) hi, List.flatMap_append, List.flatMap_singleton]
  · rintro it it' ⟨x, good⟩ e h
    simp only [list.List.number_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

omit X in
theorem macs_spec (s : Signer) (hs : FitSigner s) (l : list.List) (k : Usize) (out : alloc.vec.Vec U8)
    (hS : Signs s.share.group.profile s.share.me.val (nats l.signers.val)) (rk : l.rank.val < l.signers.val.length)
    (at_rank : l.signers.val[l.rank.val]!.val = s.share.me.val) (hk : k.val ≤ l.signers.val.length) (ho : out.val.length < 2 ^ 50) :
    let g := s.share.group; let p := g.profile
    list.List.number_loop1 s ⟨0#usize, k⟩ l.signers l.rank l.d l.points p.t p.terms.n p.terms.f p.terms.slots p.terms.base p.terms.numbers p.panels p.digits p.chain p.groups
      p.absent p.few g.setup g.kid g.pk g.t g.a g.tr s.share.me s.share.own s.share.vectors s.share.keys s.keys s.layer s.table s.readers s.loads s.without out
      ⦃ r => bytes r.val = bytes out.val ++ macsTo s (opened l) k.val ⦄ := by
  have := umax
  have := hs.sizes
  have len : l.signers.val.length = _ := (nats_length _).symm.trans hS.2.1
  have nodup : (nats l.signers.val).Nodup := hS.1.1.imp Nat.ne_of_lt
  unfold list.List.number_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = bytes out.val ++ macsTo s (opened l) k) _ _ _ _ (by simp) (by simp [macsTo]) ?_ ?_
  · rintro g it it' r hg e h
    have lg : g.val < l.signers.val.length := by omega
    have := macsTo_length s (opened l) g.val
    have := grown h
    have next : macsTo s (opened l) (g.val + 1) = macsTo s (opened l) g.val ++ if g.val = l.rank.val then [] else
        (opened l).mac s s.share.me.val l.signers.val[g.val].val (bytes l.points.val) := by
      have iff : l.signers.val[g.val].val = s.share.me.val ↔ g.val = l.rank.val := by
        rw [← at_rank, getElem!_pos l.signers.val _ rk]
        simpa [nats] using nodup.getElem_inj_iff (i := g.val) (j := l.rank.val) (hi := by simpa using lg) (hj := by simpa using rk)
      simp only [macsTo, show (opened l).signers = nats l.signers.val from rfl]
      rw [List.take_succ_eq_append_getElem (by simpa using lg), List.filter_append, List.flatMap_append]
      rw [show (nats l.signers.val)[g.val]'(by simpa using lg) = l.signers.val[g.val].val by simp [nats]]
      split <;> rename_i c
      · simp [iff.2 c]
      · simp [mt iff.1 c]; rfl
    simp only [list.List.number_loop1.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ g lg, lift]
    split <;> rename_i c
    · refine spec_bind (mac_spec s hs l s.share.me _ _ (.inl ⟨rfl, hS.1.2 _ (List.mem_map_of_mem (List.getElem_mem lg))⟩))
        fun m hm => spec_bind (extend_spec _ _ (by simp; omega)) fun v hv => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [next, if_neg (by scalar_tac), hv, bytes_append, h, to_slice_val, hm, deref_val, List.append_assoc]
    · exact (spec_ok _).2 ⟨_, rfl, by rw [next, if_pos (by scalar_tac), h, List.append_nil]⟩
  · rintro it it' r e h
    simp only [list.List.number_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem number_spec (P : Picks) : Numbers := by
  intro hX s l κ out hs hl ho z e
  have := umax
  have sz := hs.sizes
  have pt := point_val
  obtain ⟨rk, at_rank, len, -⟩ := rank_lt hl
  obtain ⟨n1, n16, fit⟩ : 1 ≤ l.positions.val.length ∧ l.positions.val.length ≤ 16 ∧ ∀ x ∈ l.positions.val, FitPosition _ x := hl.positions
  unfold list.List.number
  rw [number_eq, ExceptT.run] at e
  step as ⟨f1, ef⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (Pₘ := fun k => k.val = if s.share.group.profile.absent then 0 else s.share.group.profile.terms.f.val + 1) ?_ fun keepers hk => ?_
  · cases s.share.group.profile.absent
    · simp [times_one, ef]
    · refine spec_mono (Usize.mul_spec (by simp)) fun r hr => by simp [hr]
  have hk' : keepers.val ≤ s.share.group.profile.terms.f.val + 1 := by rw [hk]; split <;> omega
  rw [← hk] at e
  split <;> rename_i c1
  · rw [need_neg (fun h => by simp at h; scalar_tac)] at e
    obtain rfl := try_inj.1 e
    exact (spec_ok _).2 rfl
  have c1 : κ.val.length = 32 := by scalar_tac
  step as ⟨b, hb⟩
  split <;> rename_i c2
  swap
  · rw [need_neg (fun h => c2 (by simpa [hb, opened] using h.2))] at e
    obtain rfl := try_inj.1 e
    exact (spec_ok _).2 rfl
  have c2 : l.picks.val = [] := by simpa [hb] using c2
  have none : (opened l).picks = [] := by simp [opened, c2]
  have p0 : l.points.val = [] := by simpa [c2, opened] using hl.picks.2.2
  obtain ⟨told, keys⟩ := hl.told.resolve_right fun h => h.1 none
  rw [need_pos ⟨by simpa using c1, none⟩, show (opened l).positions = l.positions.val from rfl] at e
  obtain ⟨w, ew⟩ : ∃ w, l.positions.val.zipIdx.mapM (pickFor s (opened l) (bytes κ.val)) = some w := by
    rcases bind_some.1 e with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact ⟨_, h⟩
  refine spec_bind (picks_spec hX P s hs l κ n16 fit c2 p0 ew) ?_
  rintro ⟨x, good⟩ h
  cases good
  · obtain rfl : w = .error .Test := h
    rw [ew] at e
    obtain rfl := try_inj.1 e
    exact (spec_ok _).2 rfl
  obtain ⟨xs, h1, h2, h3, h4, h5⟩ : ∃ xs, _ := h
  rw [List.take_of_length_le (by simp)] at h1
  rw [h1] at e
  obtain rfl := pure_some.1 e
  clear e ew h1
  obtain ⟨picks, points, rfl⟩ : ∃ a b, x = { l with picks := a, points := b } := ⟨_, _, h4⟩
  dsimp only at h3 h5
  have l3 := h3.length_eq
  have l5 := congrArg List.length h5
  rw [points_length s (by simp; omega), bytes_length, List.length_map] at l5
  simp only [uncurry_apply_pair, if_true, rules, holds_eq, bind_tc_ok, times_one, zeroize.Zeroizing.new, full_slice,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  step as ⟨all, ea, _⟩
  rw [slice_all _ (by simp; omega)] at ea
  refine spec_bind ((G.digests G.words).2.2.2.2.1 l.d κ all xs (by rw [ea]; omega) (ea ▸ h3)) fun d hd => ?_
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  step as ⟨i10, e10⟩
  step as ⟨out1, eo⟩
  subst eo
  refine spec_bind (decodeK_spec κ (by omega)) fun k1 hk1 => spec_bind (plusK_spec _ k1) fun gap hg => ?_
  rw [List.take_of_length_le (by simp; omega)] at hk1
  let l1 : list.List := { l with picks := picks, points := points, d := d }
  have e1 : opened l1 = numbered s (opened l) (bytes κ.val) (xs.map takenOf) := by
    have : picks.val.map taken = xs.map takenOf := List.forall₂_eq_eq_eq ▸ (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      (h3.imp fun a b h => (taken_iff a b).2 ⟨h.1, h.2.1⟩)))
    simp only [l1, numbered, opened, this, h5, hd, List.flatMap_map]
    rfl
  rw [← e1, show (opened l).coin + kOf (bytes κ.val) = elK gap by rw [hg, hk1]; rfl]
  have lt := terms_length s (opened l1) 1 0 (elK gap) n1 fit
  refine spec_bind (blinded_spec s hs l1 view.NUMBER 0#usize gap out1 hl.signers.1 rk n1 fit (by omega)) ?_
  rintro ⟨key, out2⟩ ⟨k1, k2⟩
  rw [show view.NUMBER.val = 1 by unfold view.NUMBER; rfl, show (0#usize).val = 0 from rfl] at k1 k2
  have l2 := grown k2
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun out3 e3 => ?_
  have l3 : out3.val.length = out2.val.length + points.val.length := by simp [e3]
  refine spec_bind (macs_spec s hs l1 keepers out3 hl.signers.1 rk at_rank (show _ ≤ l.signers.val.length by omega) (by omega)) fun out4 e4 => ?_
  have l4 := grown e4
  have lm := macsTo_length s (opened l1) keepers.val
  rw [e3, bytes_append, deref_val, List.append_assoc] at e4
  obtain ⟨t1, t2⟩ := tail_split (a := out2.val.length) e4 (by simp)
  refine spec_bind (alloc.vec.Vec.index_mut_Range_spec out4 ⟨out2.len, out4.len⟩ (by scalar_tac) (by simp)) ?_
  rintro ⟨tail, back⟩ ⟨f1, -, f2⟩
  simp only [uncurry_apply_pair, bind_assoc, bind_tc_ok]
  rw [List.slice, List.take_of_length_le (by simp)] at f1
  refine spec_bind ((G.digests G.words).2.2.2.2.2 d d 0#usize s.share.me key.val.to_slice tail).2.2.2.1 fun y hy => ?_
  refine spec_bind ((G.digests G.words).2.2.2.2.2 d d 0#usize s.share.me key.val.to_slice tail).2.1 fun ch hc => (spec_ok _).2 ?_
  rw [to_slice_val, k1] at hy hc
  rw [f1, alloc.vec.Vec.len_val, t1] at hy
  have ly := congrArg List.length hy
  rw [wrapped, under_length, bytes_length] at ly
  refine ⟨?_, ?_, ?_, hl.signers, hl.positions, ⟨.inr (by simp [opened, l1]; omega), ?_, by simp [opened, l1]; omega⟩, .inl ⟨told, keys⟩⟩
  · show ({ opened l1 with chain := bytes ch.val, wrap := bytes key.val.val } : Opened) = _
    rw [hc, k1]; rfl
  · rw [f2, show (out4.setSlice! out2.len.val y.val).val = out4.val.setSlice! out2.val.length y.val by simp [alloc.vec.Vec.setSlice!]; rfl, t2 _ ly, k2, hy,
      List.append_assoc]
    rfl
  · simp only [List.length_append, lt, wrapped, under_length, show (opened l1).points = bytes points.val from rfl, bytes_length]
    omega
  · rw [e1]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨_, rfl, ((List.forall₂_iff_get.1 h3).2 i (by omega) hi).2.2⟩

end Refine.FrazilLarge.Lists
