import PaymentPages.LaneFacts
import PaymentPages.PoolChainRead
/-! The lane's half of LawL.page. -/
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe
open _root_.Lane (vO tOut)
variable (S : Setup) (k : Key)
/-- of the setup: the lane's ties, all checks on, the codec's widths -/
structure LaneOkP : Prop where
  builtLane : LaneTies S.c S.net.H
  on : ∀ c, S.b0.par.off c = false
  wide : ∀ y, ∀ x ∈ (TransparentLane.reads S.c).secs y, ∀ q ∈ x.1.2.2.outs, q.kind < 2 ^ 256 ∧ q.v < 2 ^ 64 ∧ q.d < 2 ^ 96 ∧ q.w < 2 ^ 256
def mintG (x : Tx) : List (Got W4) := ((x.rows S).filterMap fun y => ((k.mint S y.1 y.2).filter fun _ => isMint y.2).map ({ · with fp := lfp S y.2 })).filter (·.nt.v != 0)
def coinI (x : Tx) : List (Item W4) := ((x.rows S).filter (k.coin S ·.2)).map fun y => ⟨.ofNat y.1, toL S y.2, if x.sec.any (·.2.1) then 2 else 1⟩
def goneL (c : List Blk) (b : Blk) (y : Tx × Box (net S)) : List (Item W4) := ((y.2.map (·.1)).filter (hit S k c b y.1)).filter (·.kind != 0)
def lfC (l : List (Lane.Out Nat)) : List (Lane.Cl Nat) := l.map fun q => (tOut, [q.kind, 0, q.d, q.w])
def allC : List Blk → List (Item W4) | [] => [] | b :: c => allC c ++ (txsOf S b).flatMap (coinI S k)
variable {S k}
theorem mintG_eq {n x} : mintN S k n x = mintG S k x := by
  simp only [mintN, notes0, Tx.rows, Option.toList, flatMap_nil, filterMap_nil, append_nil, filter_append]; exact drop_left
theorem madeL_eq {c b x} (sp : notes S k c.length x = notes S k c.length { x with sec := none } ++ mintG S k x) : madeL S k c b x =
    ((mintG S k x).filter (!nfIn S k · (c.flatMap (bodies S)))).map (fun y => ⟨y.nt.cm S.o, (y.fp, y.nt.v.toNat, if y.j < 2 ^ 127 then y.text else []), 0⟩) ++ coinI S k x := by
  rw [madeL, madeP, made, made, sp]
  simp only [Tx.rows, Option.toList_none, flatMap_nil, append_nil, filter_append, filter_nil, map_nil, map_append, append_assoc]; exact drop_left
theorem lane_none {c b own strs} {y : Tx × Box (net S)} (e : y.1.sec = none) : Half S k own strs (y.2.map (·.1)) (goneL S k c b y) (madeL S k c b y.1) [] 0 0 := by
  have : goneL S k c b y = [] := by
    rw [goneL, filter_filter]; exact filter_eq_nil_iff.2 fun i _ => by simp +contextual [hit, Tx.ins, e]
  have sp : notes S k c.length y.1 = notes S k c.length { y.1 with sec := none } ++ mintG S k y.1 := by simp [notes, mintG, Tx.rows, e]
  simp [Half, this, madeL_eq sp, mintG, coinI, Tx.rows, e, HushGames.sub, HushGames.sumV]
theorem coin_kind {x} : ∀ i ∈ coinI S k x, (i.kind != 0) = true := forall_mem_map.2 fun _ _ => by dsimp only; split <;> rfl
theorem grow_coin {c b x A} {y : Box (net S)} (h : (y.map (·.1)).filter (·.kind != 0) <+ A) : ((grow (N := net S) k c b y x).map (·.1)).filter (·.kind != 0) <+ A ++ coinI S k x := by
  simp only [grow, map_append, filter_append, map_map, Function.comp_def, map_id']
  refine .append (((filter_sublist.map _).filter _).trans h) ((filter_sublist.filter _).trans ?_)
  show filter _ (_ ++ coinI S k x) <+ _
  rw [filter_append, filter_eq_nil_iff.2 (forall_mem_map.2 fun _ _ => by simp)]; exact filter_sublist
theorem fold_coin {c b} : ∀ (l : List Tx) {A} {y : Box (net S)}, (y.map (·.1)).filter (·.kind != 0) <+ A → ((l.foldl (grow (N := net S) k c b) y).map (·.1)).filter (·.kind != 0) <+ A ++ l.flatMap (coinI S k)
  | [], _, _, h => by simpa using h
  | x :: l, _, _, h => by rw [flatMap_cons, ← append_assoc]; exact fold_coin l (grow_coin h)
theorem credit_coin : ∀ c, ((credit (N := net S) k 0 c).map (·.1)).filter (·.kind != 0) <+ allC S k c
  | [] => .slnil
  | _ :: c => ((filter_sublist.map _).filter _).trans (fold_coin _ (credit_coin c))
theorem zip_scan {α β} {f : β → α → β} {y} : ∀ {l : List α} {a}, y ∈ l.zip (l.scanl f a) → ∃ p q, l = p ++ y.1 :: q ∧ y.2 = p.foldl f a
  | x :: l, a, h => by
    rw [scanl_cons, zip_cons_cons] at h
    obtain rfl | h := mem_cons.1 h
    · exact ⟨[], l, rfl, rfl⟩
    · obtain ⟨p, q, rfl, e⟩ := zip_scan h; exact ⟨x :: p, q, rfl, e⟩
theorem walk_coin {c b y} (h : y ∈ walk (N := net S) k 0 c b) : y.1 ∈ txsOf S b ∧ (y.2.map (·.1)).filter (·.kind != 0) ++ coinI S k y.1 <+ allC S k (b :: c) := by
  obtain ⟨p, q, e, f⟩ := zip_scan h
  have e : txsOf S b = p ++ y.1 :: q := e
  refine ⟨by simp [e], ?_⟩
  rw [allC, e, f, flatMap_append, flatMap_cons, ← append_assoc, ← append_assoc]
  exact ((fold_coin p (credit_coin c)).append (.refl _)).trans (sublist_append_left ..)
theorem hB_lt {H B t l w} (h : hB H B t l = some w) : w < 2 ^ 256 := Option.some.inj (Option.ite_none_right_eq_some.1 h).2 ▸ W4.toNat_lt _
theorem own_iff {v : TransparentLane.View} {q : Lane.Out Nat} : v.own S.net q = true ↔ q.kind = 0 ∧ q.w = hN S.net 1 [v.rho, v.t S.net q.d] := by
  cases q; simp [View.own, View.addr]
theorem coin_0 {q} (h : k.coin S q = true) : q.kind = 0 := let ⟨_, _, h⟩ := (Option.any_eq_true ..).1 h; (own_iff.1 h).1
theorem sp_flat {α β} {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, f a <+ g a) → l.flatMap f <+ l.flatMap g
  | [], _ => .slnil | _ :: _, h => (h _ (.head _)).append (sp_flat fun a m => h a (.tail _ m))
/-- LaneOkP.wide for the lane's codec -/
theorem wide_dec {c : Cf W4 Bytes} {H kinds} (e : c.dec = decB H kinds) (y) : ∀ x ∈ (TransparentLane.reads c).secs y, ∀ q ∈ x.1.2.2.outs, q.kind < 2 ^ 256 ∧ q.v < 2 ^ 64 ∧ q.d < 2 ^ 96 ∧ q.w < 2 ^ 256 := fun (x : Sx) m q u => by
  cases d : c.dec y.1 with
  | none => simp [Reads.secs, TransparentLane.reads, readB, d] at m; cases m
  | some b =>
    have m : (x : Sx) ∈ secsOf c b y.2.1 := secs_eq d ▸ m
    rw [e] at d
    obtain ⟨⟨_, mm⟩, d1, rfl⟩ := Option.map_eq_some_iff.1 d
    obtain ⟨t, f, -, -, cb, -⟩ := (Codec.enc_parse _ (Option.filter_eq_some_iff.1 d1).1).1.1.1
    suffices outC.ok q from ⟨Nat.lt_trans (Codec.le_ok.1 this.1.1) (by decide), Codec.le_ok.1 this.1.2.1, Codec.le_ok.1 this.1.2.2.1, Codec.le_ok.1 this.1.2.2.2⟩
    simp only [secsOf, mem_append, mem_filterMap, mem_map, mem_singleton] at m
    rcases m with ⟨⟨_, _ | z⟩, a, h⟩ | ⟨z, a, rfl⟩ | rfl
    · cases h
    · cases h; exact (Codec.list_ok.1 ((Codec.list_ok.1 ((Codec.list_ok.1 t).2 _ (of_mem_zip a).2).1.1).2 z (.head _)).1.2.2.2.2).2 q u
    · exact (Codec.list_ok.1 ((Codec.list_ok.1 f).2 z a).1.2.2.2.2).2 q u
    · exact (Codec.list_ok.1 cb).2 q u
variable {Sg D D2 BL Sh} (lo : LaneOkP S)
include lo
theorem mint_iff {i q g} : k.mint S i q = some g ↔ q.kind = 1 ∧ S.T.m.mint S.o S.b0.par k.au k.vr (q.d + 2 ^ 96 * q.kind, i, .ofNat q.w, .ofNat q.v) = g ∧ kOf (val S.o) g.nt.rcm g.nt.pk = .ofNat q.w := by
  simp only [Key.mint, Option.filter_eq_some_iff, PS.minted_iff lo.on, beq_iff_eq]; exact and_comm
section
variable {c0 : List Blk} (G : Ground S Sg D D2 BL Sh c0) (lc : TransparentLane.laneC S.o S.c (lvOf S c0) ⊆ BL)
include G lc
/-- stamps (ℓ, forms) and the κ of mints -/
theorem mints_sub {b r} (e : b :: r <:+ c0) : ((txsOf S b).flatMap (mintG S k)).map (·.nt.cm S.o) <+~ (lbOf S b r).2.2.map (mintCm S.o) := by
  refine (Sublist.subperm ?_).trans ((mints_perm G e lo.builtLane.on lc).map _).subperm
  rw [map_flatMap, map_flatMap]; refine sp_flat fun ⟨i, t, z⟩ _ => (filter_sublist.map _).trans ?_
  cases z; exact .slnil
  simp only [Option.toList, flatMap_singleton, conv]
  generalize Tx.rows S _ = l
  induction l with
  | nil => exact .slnil
  | cons y l ih =>
    rw [filterMap_cons, filter_cons]; split
    · split; exact ih.cons _; exact ih
    · next g h0 =>
      obtain ⟨g, h1, rfl⟩ := Option.map_eq_some_iff.1 h0; obtain ⟨h2, t⟩ := Option.filter_eq_some_iff.1 h1; obtain ⟨_, rfl, h⟩ := (mint_iff lo).1 h2
      rw [if_pos t, map_cons, map_cons, map_cons, mintCm, lo.builtLane.num.2, ← h]; rw [lo.builtLane.num.2] at ih; exact ih.cons₂ _
theorem mints_ok : Mints S k c0 := fun _ _ e _ h => by cases h; rw [flatMap_congr fun _ _ => mintG_eq]; exact mints_sub lo G lc e
theorem allC_sub : ∀ {c}, c <:+ c0 → (allC S k c).map (fun i => (i.id.toNat, i.to.2.1)) <+~
    (lvOf S c).flatMap (fun y => ((TransparentLane.reads (S.c.lim BL)).secs y).flatMap (TransparentLane.made (S.c.lim BL)))
  | [], _ => nil_subperm
  | b :: r, e => by
    obtain ⟨⟨s1, s2⟩, _⟩ := blk_facts G e lo.builtLane.on lc
    rw [allC, lv_cons, flatMap_cons, map_append, s1]
    refine perm_append_comm.subperm.trans (Subperm.append ?_ (allC_sub ((suffix_cons ..).trans e)))
    refine (Sublist.subperm ?_).trans ((secs_perm G e).flatMap_right (TransparentLane.made (S.c.lim BL))).subperm
    rw [filterMap_eq_flatMap_toList, flatMap_assoc, map_flatMap]; refine sp_flat fun ⟨i, t, z⟩ m => ?_
    cases z; exact .slnil
    have := (sec_lim (s2 _ (sec_facts G e lo.builtLane.on lc m rfl).1)).2.2.2
    simp only [Tx.sx, Option.map_some, Option.toList, flatMap_singleton, TransparentLane.made, coinI, map_map, Tx.rows] at this ⊢
    rw [this, map_congr_left (g := fun m => (m.1, m.2.v)) fun y m => ?_]
    · exact (monotone_filter_right _ fun y h => by simp [isMint, coin_0 h]).map _
    · obtain ⟨_, _, m⟩ := mem_flatMap.1 (mem_filter.1 m).1; obtain ⟨_, _, h⟩ := Lane.mem_ids.1 m
      exact Prod.ext (W4.toNat_ofNat (hB_lt (lo.builtLane.h ▸ h))) rfl
omit lc in
theorem dig_val {x : Sx} (kx : cSec S.c x ⊆ BL) (d : (x.1.2.2.dig S.c).isSome) : (∃ u ∈ BL, (TransparentLane.reads S.c).dig x.1 = .ofNat (hN S.net u.1 u.2)) ∧ (TransparentLane.reads S.c).dig x.1 ≠ zero S.o ∧
    x.1.2.2.dig (S.c.lim BL) = some ((TransparentLane.reads S.c).dig x.1).toNat := by
  obtain ⟨w, e⟩ := Option.isSome_iff_exists.1 d
  have e' := (sec_lim kx).1.trans e
  obtain ⟨u, _, q⟩ := Option.bind_eq_some_iff.1 e'
  obtain ⟨p, _, rfl⟩ := lim_val lo.builtLane q
  have : (TransparentLane.reads S.c).dig x.1 = S.net.H (216 + 15) ([u].map .ofNat) := by
    show S.c.dn (Option.getD _ 0) = _; rw [e, lo.builtLane.num.2]; exact W4.ofNat_toNat _
  exact this ▸ ⟨⟨_, (Option.ite_none_right_eq_some.1 q).1, (W4.ofNat_toNat _).symm⟩, G.nc.ne p, e'⟩
theorem tx_cases {b r x} (e : b :: r <:+ c0) (m : x ∈ txsOf S b) : (∃ bd, x.body = some bd ∧ x.id = bd.m S.o S.b0.par ∧ bd.lane = (x.sec.map (TransparentLane.reads S.c).dig).getD (zero S.o)) ∨
    x.body = none ∧ ∃ z, x.sec = some z ∧ x.id = (TransparentLane.reads S.c).dig z := by
  obtain ⟨_, _, _, _, A⟩ := blk_facts G e lo.builtLane.on lc
  refine (mem_append.1 ((order_perm_L ..).subset m)).imp (fun m => ?_) fun m => ?_ <;> obtain ⟨z, m1, rfl⟩ := mem_map.1 m
  · have := all_eq_true.1 (Bool.and_eq_true_iff.1 A.tie).2 (_, z.2) (by rw [(raw_perm G e).2, zip_map_left]; exact mem_map_of_mem m1)
    refine ⟨_, rfl, rfl, ?_⟩
    obtain ⟨_, _ | _⟩ := z <;> simp only [Bool.and_eq_true, beq_iff_eq] at this
    · exact this.1.1
    · exact this.1
  · exact ⟨rfl, _, rfl, rfl⟩
theorem sec_in_L {b r x z} (e : b :: r <:+ c0) (m : x ∈ txsOf S b) (s : x.sec = some z) : cSec S.c (z, x.id, x.pub) ⊆ BL ∧ (z.2.2.dig S.c).isSome :=
  have f := sec_facts G e lo.builtLane.on lc m s; ⟨(blk_facts G e lo.builtLane.on lc).1.2 _ f.1, f.2.2.2⟩
theorem free_id {b r x} (e : b :: r <:+ c0) (m : x ∈ txsOf S b) (n : x.body = none) : ∃ u ∈ BL, x.id = .ofNat (hN S.net u.1 u.2) := by
  obtain ⟨_, h, _⟩ | ⟨_, z, s, i⟩ := tx_cases lo G lc e m
  · cases n.symm.trans h
  · have f := sec_in_L lo G lc e m s; exact i ▸ (dig_val lo G f.1 f.2).1
theorem coin_id : ∀ {c}, c <:+ c0 → ∀ i ∈ allC S k c, ∃ u ∈ BL, i.id = .ofNat (hN S.net u.1 u.2)
  | [], _, _, m => nomatch m
  | b :: r, e, i, m => (mem_append.1 m).elim (coin_id ((suffix_cons ..).trans e) i) fun m => by
    obtain ⟨x, mx, m0⟩ := mem_flatMap.1 m; obtain ⟨y, m1, rfl⟩ := mem_map.1 m0; obtain ⟨z, s, m⟩ := mem_flatMap.1 (mem_filter.1 m1).1
    rw [← (sec_lim (sec_in_L lo G lc e mx (Option.mem_toList.1 s)).1).2.2.2] at m
    obtain ⟨_, _, m⟩ := mem_flatMap.1 m; obtain ⟨_, _, h⟩ := Lane.mem_ids.1 m
    exact ⟨_, (Option.ite_none_right_eq_some.1 h).1, congrArg W4.ofNat (lim_val lo.builtLane h).2.2⟩
omit lc in
theorem meant_same {w L v} {x z : Sx} (kx : cSec S.c x ⊆ BL ∧ (x.1.2.2.dig S.c).isSome) (kz : cSec S.c z ⊆ BL ∧ (z.1.2.2.dig S.c).isSome) (e : (TransparentLane.reads S.c).dig x.1 = (TransparentLane.reads S.c).dig z.1)
    (me : SingleDevice.Meant S.net w L x.1.2.2 v) : SingleDevice.Meant S.net w L z.1.2.2 v := by
  obtain ⟨a, b, c, _, d⟩ := dig_binds G.lane.clean (dig_val lo G kx.1 kx.2).2.2 (e ▸ (dig_val lo G kz.1 kz.2).2.2)
  unfold SingleDevice.Meant at *; rwa [← a, ← b, ← c, ← d]
end
variable {b c} (G : Ground S Sg D D2 BL Sh (b :: c)) (lc : TransparentLane.laneC S.o S.c (lvOf S (b :: c)) ⊆ BL) {y : Tx × Box (net S)} (my : y ∈ walk (N := net S) k 0 c b)
include G lc my
theorem split_of (la : DevicePress.Lawful S.o S.T) (kc : chainC S k G.F (b :: c) ⊆ D) : notes S k c.length y.1 = notes S k c.length { y.1 with sec := none } ++ mintG S k y.1 :=
  have h := notes_eq G la (mints_ok lo G lc) kc my; by rw [h.2.1, h.2.2, mintG_eq]
/-- z: the mined section; w, L: the device's view and what its screen said. tie: the view is k's. x1: no pool string has a lane name. x3: no 3-word pool string reads as an address. xp: pool and lane calls do not meet.
    str: if own, each named line of nonzero value has a string. -/
theorem lane_half {z w L strs} {own : Prop} (sec : y.1.sec = some z) (me : SingleDevice.Meant S.net w L z.2.2 y.1.pub) (tie : own → w.keys = [] ∨ ∃ t ∈ k.z, w = view S.net S.o t k.vr)
    (lf : lfC (L.named ++ strs.filterMap outOf) ⊆ BL) (x1 : ∀ s ∈ strs, outOf s = none → ∀ q ∈ L.named, fpOf S s ≠ lfp S q)
    (x3 : ∀ s ∈ strs, s.length = 3 → adrOf S s = none)
    (la : DevicePress.Lawful S.o S.T) (kc : chainC S k G.F (b :: c) ⊆ D) (xp : ∀ a ∈ D, ∀ u ∈ BL, S.o.H a.1 a.2 ≠ .ofNat (hN S.net u.1 u.2))
    (str : own → ∀ q ∈ L.named, q.v ≠ 0 → ∃ s ∈ strs, fpOf S s = lfp S q) :
    Half S k own strs (y.2.map (·.1)) (goneL S k c b y) (madeL S k c b y.1) (L.named.map (toL S) ++ if L.memo = [] then [] else [(.z, 0, toWords L.memo)]) (L.tip - y.1.pub) 0 ∧
    1 + c.length ≤ L.exp ∧ (∀ i ∈ madeL S k c b y.1, i.kind = 0 → i.to ∈ L.named.map (toL S)) ∧ HushGames.sumV (N := net S) (goneL S k c b y) ≤ L.vin := by
  obtain ⟨mt, sb⟩ := walk_coin my
  have e := suffix_refl (b :: c)
  have sp := split_of lo G lc my la kc
  have fn := fun g (m : g ∈ mintG S k y.1) => mint_fresh G la (mints_ok lo G lc) kc my (mintG_eq ▸ m)
  have x2 : ∀ e ∈ y.2, (e.1.kind = 0 → ∀ i ∈ coinI S k y.1, e.1.id ≠ i.id) ∧ (e.1.kind ≠ 0 → ∀ g ∈ mintG S k y.1, e.1.id ≠ g.nt.cm S.o) := fun u m =>
    ⟨fun z i j t => let ⟨a, p, q⟩ := box_id kc my m z; let ⟨v, r, s⟩ := coin_id lo G lc e i (sb.subset (mem_append_right _ j)); xp a p v r (q.symm.trans (t.trans s)),
     fun z g j t => let ⟨a, p, q⟩ := new_id kc my (mem_of_mem_drop (show g ∈ mintN S k c.length y.1 from mintG_eq ▸ j))
      let ⟨v, r, s⟩ := coin_id lo G lc e u.1 (sb.subset (mem_append_left _ (mem_filter.2 ⟨mem_map_of_mem m, bne_iff_ne.2 z⟩))); xp a p v r (q.symm.trans (t.symm.trans s))⟩
  obtain ⟨mz, ro, ex, -⟩ := sec_facts G e lo.builtLane.on lc mt sec
  obtain ⟨⟨s1, -⟩, -⟩ := blk_facts G e lo.builtLane.on lc
  obtain ⟨m1, m2, ⟨-, m3⟩, kept, named, p1, kp, p2, s, -, s0, sm⟩ := me
  replace p1 : kept ++ L.named ~ z.2.2.outs := (p2.symm.append_left _).trans p1
  have wd := lo.wide _ _ mz
  have hd := G.lane.held
  have al := (sb.map _).subperm.trans (allC_sub (k := k) lo G lc e)
  have nd : (((y.2.map (·.1)).filter (·.kind != 0) ++ coinI S k y.1).map (·.id.toNat)).Nodup := by
    obtain ⟨u, p, q⟩ := al
    have := (p.map (·.1)).nodup_iff.1 (hd.1.sublist (q.map _)); rwa [map_map] at this
  let M (q : Lane.Out Nat) := (k.mint S 0 q).isSome && q.v != 0
  have mi {i q} : (k.mint S i q).isSome = (k.mint S 0 q).isSome := Bool.eq_iff_iff.2 (by
    simp only [Option.isSome_iff_exists, mint_iff lo]; exact ⟨fun ⟨_, a, rfl, t⟩ => ⟨_, a, rfl, t⟩, fun ⟨_, a, rfl, t⟩ => ⟨_, a, rfl, t⟩⟩)
  have m1' {q} (h : M q = true) : q.kind = 1 := let ⟨_, h⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 h).1; ((mint_iff lo).1 h).1
  have tm : (mintG S k y.1).map (fun g => (g.fp, g.nt.v.toNat, if g.j < 2 ^ 127 then g.text else [])) = (z.2.2.outs.filter M).map (toL S) := by
    rw [← ro] at wd ⊢
    simp only [mintG]
    generalize Tx.rows S _ = l at wd
    induction l with
    | nil => rfl
    | cons r l ih =>
      have v : r.2.v < 2 ^ 64 := (wd _ (.head _)).2.1; replace ih := ih fun _ m => wd _ (.tail _ m)
      rw [filterMap_cons, map_cons, filter_cons (p := M)]
      cases h : k.mint S r.1 r.2 with
      | none => rw [if_neg (by simp [M, ← mi (i := r.1), h])]; exact ih
      | some g =>
        obtain ⟨a, rfl, -⟩ := (mint_iff lo).1 h
        have t : (UInt64.ofNat r.2.v).toNat = r.2.v := by rw [UInt64.toNat_ofNat']; omega
        have z0 : (UInt64.ofNat r.2.v != 0) = (r.2.v != 0) := Bool.eq_iff_iff.2 (by simp only [bne_iff_ne, ne_eq, ← UInt64.toNat_inj, t]; rfl)
        rw [Option.filter_some, if_pos (by simp [isMint, a]), Option.map_some]; dsimp only
        rw [filter_cons]; simp only [M, ← mi (i := r.1), h, Option.isSome_some, Bool.true_and, PS.mint, z0] at ih ⊢
        split
        · rw [map_cons, map_cons, ih, t, ite_self]; rfl
        · exact ih
  have tc : (coinI S k y.1).map (·.to) = (z.2.2.outs.filter (k.coin S)).map (toL S) := by rw [← ro, filter_map, coinI, map_map, map_map]; rfl
  have f1 : (mintG S k y.1).filter (!nfIn S k · (c.flatMap (bodies S))) = mintG S k y.1 := filter_eq_self.2 fun g m => by rw [(fn g m).1]; rfl
  have nw : (madeL S k c b y.1).filter (fun i => (y.2.map (·.1)).all (·.id != i.id)) = madeL S k c b y.1 := filter_eq_self.2 fun i m => all_eq_true.2 <| forall_mem_map.2 fun u mu => bne_iff_ne.2 <| by
    rw [madeL_eq sp, f1] at m
    obtain m | m := mem_append.1 m
    · obtain ⟨g, n, rfl⟩ := mem_map.1 m; exact (Decidable.em _).elim ((fn g n).2 u mu) fun h => (x2 u mu).2 h g n
    · refine (Decidable.em _).elim ((x2 u mu).1 · i m) fun h t => ?_
      rw [map_append] at nd
      exact (nodup_append.1 nd).2.2 _ (mem_map_of_mem (mem_filter.2 ⟨mem_map_of_mem mu, bne_iff_ne.2 h⟩)) _ (mem_map_of_mem m) (congrArg _ t)
  let C (q : Lane.Out Nat) := M q || k.coin S q
  have tt : (madeL S k c b y.1).map (·.to) ~ (kept.filter C).map (toL S) ++ (L.named.filter C).map (toL S) := by
    rw [madeL_eq sp, f1, map_append, map_map, tc, ← map_append, ← filter_append]; erw [tm]; rw [← map_append]
    refine .map _ (.trans (.trans (.of_eq ?_) (filter_append_perm M (z.2.2.outs.filter C))) (p1.symm.filter _))
    rw [filter_filter, filter_filter]; congr 1 <;> refine filter_congr fun q _ => ?_
    · simp only [C]; cases M q <;> rfl
    · simp only [C]; cases h : M q; rfl
      exact Bool.eq_false_iff.2 fun t => by have := coin_0 t; have := m1' h; omega
  let U (q : Lane.Out Nat) := q.v != 0 && strs.any fun s => fpOf S s == lfp S q && owns S k s
  have du : (L.named.map (toL S) ++ if L.memo = [] then [] else [(W4.z, 0, toWords L.memo)]).filter (fun t => t.2.1 != 0 && strs.any fun s => fpOf S s == t.1 && owns S k s) = (L.named.filter U).map (toL S) := by
    rw [filter_append, filter_map]; split <;> exact append_nil _
  have sa : ∀ q ∈ L.named, ∀ t ∈ strs, fpOf S t = lfp S q → (owns S k t = true ↔ (k.mint S 0 q).isSome = true ∨ k.coin S q = true) := fun q m t mt f => by
    cases g : outOf t with
    | none => exact (x1 t mt g q m f).elim
    | some q' =>
      have w := wd q (p1.subset (mem_append_right _ m))
      have := G.nc.inj _ (mem_map_of_mem (lf (mem_map_of_mem (mem_append_right _ (mem_filterMap.2 ⟨t, mt, g⟩))))) _ (mem_map_of_mem (lf (mem_map_of_mem (mem_append_left _ m))))
        (by rw [fpOf, g] at f; exact (W4.ofNat_toNat _).symm.trans (f.trans (W4.ofNat_toNat _)))
      unfold outOf at g; split at g <;> cases g
      simp only [toW, map_cons, W4.ofNat_toNat, Prod.mk.injEq, cons.injEq] at this
      obtain ⟨-, rfl, -, rfl, rfl, -⟩ := this
      rw [owns, x3 _ mt rfl, Option.any_none, Bool.or_false]
      simp only [outOf, Option.any_some, W4.toNat_ofNat w.1, W4.toNat_ofNat (show q.d < 2 ^ 256 by omega), W4.toNat_ofNat w.2.2.2, Bool.and_eq_true, Bool.or_eq_true, w.2.2.1, decide_true, true_and,
        Option.isSome_iff_exists, mint_iff lo, Key.coin, Option.any_eq_true, own_iff]
      exact or_comm.trans (or_congr_left ⟨fun ⟨_, a, rfl, t⟩ => ⟨_, a, rfl, t⟩, fun ⟨_, a, rfl, t⟩ => ⟨_, a, rfl, t⟩⟩)
  have uc : L.named.filter U <+ L.named.filter C := by
    rw [filter_congr (q := fun q => U q && C q) fun q m => ?_, ← filter_filter]; exact filter_sublist
    cases h : U q; rfl
    obtain ⟨v, h⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨t, mt, h⟩ := any_eq_true.1 h; obtain ⟨f, o⟩ := Bool.and_eq_true_iff.1 h
    exact (Bool.or_eq_true_iff.2 (((sa q m t mt (beq_iff_eq.1 f)).1 o).imp_left fun o => Bool.and_eq_true_iff.2 ⟨o, v⟩)).symm
  have sv (l : List (Lane.Out Nat)) : ((l.map (toL S)).map fun t => (t.2.1 : Int)).sum = vO l := by induction l <;> simp_all [vO, toL]
  have km : kept.filter M = [] := filter_eq_nil_iff.2 fun q m h => by have := (own_iff.1 (kp q m)).1; have := m1' h; omega
  have pm : z.2.2.outs.filter M ~ L.named.filter M := by simpa [km] using p1.symm.filter M
  have g : HushGames.sumV (N := net S) (goneL S k c b y) ≤ z.2.2.vin := by
    have sg : goneL S k c b y <+ (y.2.map (·.1)).filter (·.kind != 0) ++ coinI S k y.1 := (filter_sublist.filter _).trans (sublist_append_left ..)
    have ii : ∀ i ∈ goneL S k c b y, i.id.toNat ∈ z.2.2.ins.map (·.id) := fun i m => by
      obtain ⟨m, h⟩ := mem_filter.1 m; simpa only [hit, h, if_true, Tx.ins, sec, Option.toList, flatMap_singleton, contains_iff_mem] using (mem_filter.1 m).2
    have vv : ∀ i ∈ goneL S k c b y, i.to.2.1 = TransparentLane.val (S.c.lim BL) i.id.toNat := fun i m => congrArg Prod.snd (inj_on_of_nodup_map hd.1 (al.subset (mem_map_of_mem (sg.subset m)))
      ((hd.2 _ _ (suffix_refl _)).1 _ (mem_flatMap.2 ⟨_, s1.symm ▸ mz, ii i m⟩)) rfl)
    obtain ⟨u, p, q⟩ := subperm_of_subset (nd.sublist (sg.map _)) (forall_mem_map.2 ii)
    have t : _ = (((goneL S k c b y).map (·.id.toNat)).map (TransparentLane.val (S.c.lim BL))).sum := (p.map (TransparentLane.val (S.c.lim BL))).sum_nat
    have t2 : (u.map (TransparentLane.val (S.c.lim BL))).sum ≤ ((z.2.2.ins.map (·.id)).map (TransparentLane.val (S.c.lim BL))).sum := by
      generalize z.2.2.ins.map (·.id) = l at q; clear p t; induction q <;> simp only [map_cons, sum_cons, Nat.le_refl] <;> omega
    have t3 : HushGames.sumV (N := net S) (goneL S k c b y) = ((((goneL S k c b y).map (·.id.toNat)).map (TransparentLane.val (S.c.lim BL))).sum : Nat) := by
      rw [map_map]; erw [← map_congr_left vv]; generalize goneL S k c b y = l; induction l <;> simp_all [HushGames.sumV]
    obtain ⟨j, hj⟩ := getElem?_of_mem (s1.symm ▸ mz :)
    obtain v | v := Bool.or_eq_true_iff.1 (all_eq_true.1 (Bool.and_eq_true_iff.1 (G.lane.paid.pool _ _ (suffix_refl _)).2).1 (_, j) (mem_zipIdx_iff_getElem?.2 hj))
    · have v : z.2.2.vin = ((z.2.2.ins.map (·.id)).map (TransparentLane.val (S.c.lim BL))).sum := beq_iff_eq.1 v
      omega
    · have v : z.2.2.ins.map (·.id) = [] := isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 v).1).1
      rw [v] at t2; simp only [map_nil, sum_nil] at t2; omega
  refine ⟨⟨all_eq_true.2 fun t _ => decide_eq_true ?_, fun o => ⟨?_, ?_⟩⟩, by omega, fun i m h => ?_, m1 ▸ g⟩
  · rw [nw, du, tt.count_eq, count_append]; exact Nat.le_add_left_of_le ((uc.map _).count_le _)
  · have kc : kept.filter C = kept := filter_eq_self.2 fun q m => Bool.or_eq_true_iff.2 <| .inr <| by
      obtain t | ⟨t, a, rfl⟩ := tie o
      · have := p1.length_eq; have := length_pos_of_mem m; rw [if_pos t] at m3; rw [length_append] at *; omega
      · exact (Option.any_eq_true ..).2 ⟨t, a, kp q m⟩
    have n := DevicePress.psum (tt.map fun t => (t.2.1 : Int))
    have le : vO (L.named.filter U) ≤ vO (L.named.filter C) := by
      generalize L.named.filter U = u, L.named.filter C = l at uc; induction uc <;> simp only [vO, map_cons, sum_cons, Nat.le_refl] at * <;> omega
    rw [map_append, sum_append, sv, sv, kc, map_map] at n
    have n : HushGames.sumV (N := net S) (madeL S k c b y.1) = _ := n
    have z0 : ((if L.memo = [] then [] else [(W4.z, 0, toWords L.memo)] : List (To W4)).map fun t => (t.2.1 : Int)).sum = 0 := by split <;> rfl
    rw [nw, du, sv, map_append, sum_append, sv, n, z0]; omega
  · rw [nw, du, madeL_eq sp, f1, countP_append, (countP_eq_zero (l := coinI S k y.1)).2 fun i m => by have := coin_kind i m; simp_all]
    refine Nat.le_trans countP_le_length ?_
    have := congrArg length tm; have := pm.length_eq
    have : L.named.filter M <+ L.named.filter U := by
      rw [filter_congr (q := fun q => M q && U q) fun q m => ?_, ← filter_filter]; exact filter_sublist
      cases h : M q; rfl
      obtain ⟨h, v⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨t, mt, f⟩ := str o q m (bne_iff_ne.1 v)
      exact (Bool.and_eq_true_iff.2 ⟨v, any_eq_true.2 ⟨t, mt, Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 f, (sa q m t mt f).2 (.inl h)⟩⟩⟩).symm
    have := this.length_le
    simp only [length_map] at *; omega
  · rw [madeL_eq sp, f1] at m
    obtain m | m := mem_append.1 m
    · obtain ⟨g, n, rfl⟩ := mem_map.1 m
      exact map_subset _ filter_sublist.subset ((pm.map _).subset (tm ▸ mem_map_of_mem n))
    · exact absurd h (bne_iff_ne.1 (coin_kind i m))
/-- a press: the mined section is the one read; with digest 0 there is none -/
theorem tied {bd w L} {x : Sx} (e : y.1.body = some bd) : (bd.lane = zero S.o → y.1.sec = none) ∧ (cSec S.c x ⊆ BL → (x.1.2.2.dig S.c).isSome → bd.lane = (TransparentLane.reads S.c).dig x.1 →
    ∀ v, SingleDevice.Meant S.net w L x.1.2.2 v → ∃ z, y.1.sec = some z ∧ SingleDevice.Meant S.net w L z.2.2 v) := by
  have m := (walk_coin my).1; have f := fun z => sec_in_L (z := z) lo G lc (suffix_refl _) m
  obtain ⟨_, h, _, l⟩ | ⟨h, _⟩ := tx_cases lo G lc (suffix_refl _) m <;> cases e.symm.trans h
  cases s : y.1.sec <;> rw [s] at l
  · exact ⟨fun _ => rfl, fun kx d t => ((dig_val lo G kx d).2.1 (t.symm.trans l)).elim⟩
  · exact ⟨fun t => ((dig_val lo G (f _ s).1 (f _ s).2).2.1 (l.symm.trans t)).elim, fun kx d t v me => ⟨_, rfl, meant_same lo G ⟨kx, d⟩ (f _ s) (t.symm.trans l) me⟩⟩
/-- a lone section -/
theorem lone {w L v} {x : Sx} (e : y.1.body = none) (kx : cSec S.c x ⊆ BL) (d : (x.1.2.2.dig S.c).isSome) (i : y.1.id = (x.1.2.2.head S.c).1) (me : SingleDevice.Meant S.net w L x.1.2.2 v) :
    ∃ z, y.1.sec = some z ∧ SingleDevice.Meant S.net w L z.2.2 v := by
  have m := (walk_coin my).1
  obtain ⟨_, h, _⟩ | ⟨_, z, s, t⟩ := tx_cases lo G lc (suffix_refl _) m
  · cases e.symm.trans h
  · exact ⟨z, s, meant_same lo G ⟨kx, d⟩ (sec_in_L lo G lc (suffix_refl _) m s) (((congrFun lo.builtLane.num.2 _).trans i.symm).trans t) me⟩
end LedgerRules.HushGames.OnceLinks
#print axioms LedgerRules.HushGames.OnceLinks.lane_half
#print axioms LedgerRules.HushGames.OnceLinks.lane_none
#print axioms LedgerRules.HushGames.OnceLinks.mints_sub
#print axioms LedgerRules.HushGames.OnceLinks.tied
#print axioms LedgerRules.HushGames.OnceLinks.lone
#print axioms LedgerRules.HushGames.OnceLinks.coin_id
#print axioms LedgerRules.HushGames.OnceLinks.free_id
#print axioms LedgerRules.HushGames.OnceLinks.split_of
#print axioms LedgerRules.HushGames.OnceLinks.mints_ok
#print axioms LedgerRules.HushGames.OnceLinks.wide_dec
