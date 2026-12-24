import Refine.Freshet.Statement.Prepare.Blame
import Refine.Freshet.Witness.Honest.Shows
import Refine.Freshet.Witness.Honest.Checks
/-! # Sealed dealings, and parcels that fail -/
noncomputable section
namespace Refine.Freshet.Prepare.Blame
open Common Rust Spec Classical Honest
open Refine.RangeKeys (list_ext! range_map_get cut_length pack_length)
open Refine.RangeKeys.Bridge (flatMap_cut cut_append blend_length)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack addVals subVals)
open Refine.Nilas (label)
open Sharing Greet
variable {O : Oracles} {g : Group} {sh : Shape} {sid header pc seed : Bytes} {i l : ℕ}

theorem read_length {x : Bytes} {n : ℕ} {v : Vals} (h : readVals x n = .ok v) : v.length = n := by
  unfold readVals unpack at h
  split at h <;> cases h
  simp
/-- What a parcel that passes has shown. -/
theorem received {r : Received} (e : receive O g sh sid i l header pc seed = .ok r) : ∃ v all,
    let secret := O.decaps seed (pc.take 1568); let y := stream O sid i l secret (sh.low g + sh.high g)
    readVals (header.drop g.scoresAt) g.scores = .ok v ∧
    (if g.Streams i l then all = y else ∃ u, readVals (pc.drop 1568) (sh.low g + sh.high g) = .ok u ∧ all = addVals y u) ∧
    all.length = sh.low g + sh.high g ∧ r = ⟨all.take (sh.low g), all.drop (sh.low g), link O sid i l secret, sieve O sid i l secret⟩ ∧
    scores O g sh sid i header all = claimed (v.take (16 * (g.s.f + 1))) (g.lowBase i) 16 l ++
      claimed (v.drop (16 * (g.s.f + 1))) (g.highBase i) 10 l ∧
    root O (leaves O g sh r.sieve r.high) = cut header (g.rootsAt + 48 * (l - 1)) 48 := by
  obtain ⟨v, hv, e⟩ := Laying.bind_ok e
  dsimp only at e
  split at e
  · obtain ⟨_, ⟨⟩, e⟩ := Laying.bind_ok e
    split at e <;> cases e
    exact ⟨v, _, hv, (if_pos ‹g.Streams i l›).mpr rfl, stream_length .., rfl, ‹_ ∧ _›⟩
  · obtain ⟨all, ha, e⟩ := Laying.bind_ok e
    rcases hu : readVals (pc.drop 1568) (sh.low g + sh.high g) with _ | u <;> rw [hu] at ha <;> cases ha
    split at e <;> cases e
    exact ⟨v, _, hv, (if_neg ‹¬ g.Streams i l›).mpr ⟨u, rfl, rfl⟩,
      by rw [addVals, List.length_zipWith, stream_length, read_length hu, min_self], rfl, ‹_ ∧ _›⟩

theorem row_at {rows : List Vals} {n len j : ℕ} (h : Sized rows n len) (hj : j < n) : rows[j]!.length = len :=
  h.2 _ (by rw [getElem!_pos rows j (h.1 ▸ hj)]; exact List.getElem_mem _)
theorem points_length {d : Dealing} (h : d.Ok g sh) (i l : ℕ) :
    (d.lowAt g i l).length = sh.low g ∧ (d.highAt g i l).length = sh.high g :=
  ⟨by rw [Dealing.lowAt, blend_length, row_at h.1 (Nat.succ_pos _)], by rw [Dealing.highAt, blend_length, row_at h.2.1 (Nat.succ_pos _)]⟩
theorem close_length {d : Dealing} (h : d.Ok g sh) {top : Bytes} (ht : top.length = g.scoresAt) :
    (d.close O g sh sid i top).length = g.headerLen := by
  simp only [Dealing.close, List.length_append, ht, pack_length, (flatMap_cut _ _ fun _ => maskedScores_length ..).1, h.1.1, h.2.1.1,
    Group.headerLen, Group.scores]
/-- Points that pass have the scores of the dealt points. -/
theorem false_points (hs : g.s.Ok) {d : Dealing} (h : d.Ok g sh) {top : Bytes} (ht : top.length = g.scoresAt) {r : Received}
    (e : receive O g sh sid i l (d.close O g sh sid i top) pc seed = .ok r) :
    scores O g sh sid i (d.close O g sh sid i top) (r.low ++ r.high) =
      scores O g sh sid i (d.close O g sh sid i top) (d.lowAt g i l ++ d.highAt g i l) := by
  obtain ⟨v, all, hv, -, -, rfl, test, -⟩ := received e
  obtain ⟨l1, l2⟩ := lowBase_facts hs i
  obtain ⟨h1, h2⟩ := highBase_facts hs i
  rw [List.take_append_drop, test, scores, List.take_left' (points_length h i l).1, List.drop_left' (points_length h i l).1]
  rw [Dealing.close, List.drop_left' ht] at hv
  rw [Dealing.close, List.take_left' ht]
  generalize testWeights O g sh sid i top = w at hv ⊢
  have c1 := (flatMap_cut d.low (maskedScores · 128 16 w.1) fun _ => maskedScores_length ..).1
  have c2 := (flatMap_cut d.high (maskedScores · g.s.width 10 w.2) fun _ => maskedScores_length ..).1
  rw [h.1.1] at c1
  rw [readVals_pack (by rw [List.length_append, c1, c2, h.2.1.1, Group.scores])] at hv
  rw [← Except.ok.inj hv, List.take_left' c1, List.drop_left' c1,
    claimed_eq (len := sh.low g - 16) (h.1.1.trans l2.symm) (by omega) fun j hj => by rw [row_at h.1 (l2 ▸ hj), Shape.low]; omega,
    claimed_eq (len := sh.high g - 10) (h.2.1.1.trans h2.symm) (by omega) fun j hj => by rw [row_at h.2.1 (h2 ▸ hj), Shape.high]; omega]
  rfl

/-! ## What a seal gives -/

/-- The state after the seal. -/
def sealedState (O : Oracles) (g : Group) (y : Drawn) : Dealt :=
  let s := y.joined.session; let me := s.me; let n := g.s.n; let d := y.dealing
  let own {α : Type} (a b : α) := (List.replicate n a).set (me - 1) b
  ⟨s, y.joined.seeds, y.joined.keys, g.s.parties.map fun l => if l ∈ y.present then cut y.joined.lives (64 * (l - 1)) 64 else zeros 64,
    ⟨own [] (d.lowAt g me me), own [] (d.highAt g me me), own [] d.digests, own (zeros 64) (headerDig O s.sid me (y.header O g)),
      ⟨me, g.s.parties.map fun l => link O s.sid me l y.keys.secrets[l - 1]!, .replicate n (zeros 98), .replicate n false⟩,
      own (zeros 98) (sieve O s.sid me me y.keys.secrets[me - 1]!),
      coefficients d.low (g.lowBase me) (s.shape.locksAt g) (36 * s.shape.views)⟩, own 1 0, .replicate n []⟩
/-- What a reader finds in a sealed dealing. -/
structure Front (O : Oracles) (g : Group) (y : Drawn) (out : Deal) : Prop where
  group : y.joined.session.group = g.mark
  top : ∃ top, top.length = g.scoresAt ∧ y.header O g = y.dealing.close O g y.joined.session.shape y.joined.session.sid (me y) top
  length : out.front.length = y.joined.session.shape.frontLen g
  header : out.front.take g.headerLen = y.header O g
  digests : out.front.drop (g.headerLen + 7219) = y.dealing.digests
  back : out.back = y.dealing.back ∧ cut out.front 64 64 = backDig O out.back
  root : ∀ l ∈ g.s.parties, cut out.front (g.rootsAt + 48 * (l - 1)) 48 = y.rootFor O g l
  parcel : ∀ l ∈ g.s.parties, out.parcels[l - 1]! = y.parcel O g l ∧
    (y.parcel O g l ≠ [] → Named O out.front l y.keys.digests[l - 1]! (y.parcel O g l))
  sealed : Lawful O g → ∀ k, oneTime O y.joined.once = .ok k → Sealed O g y.joined.session.sid (me y) (keyDig O k.1) out.front
theorem front_of (hL : Refine.RangeKeys.Code.Lengths O.toRange) {y : Drawn} (h : y.dealing.Ok g y.joined.session.shape) {x out}
    (e : y.«seal» O g = .ok (x, out)) : x = sealedState O g y ∧ Front O g y out := by
  obtain ⟨_, on, e⟩ := Laying.bind_ok e
  obtain ⟨once, ho, e⟩ := Laying.bind_ok e
  split at e
  · cases e
  rename_i σ hσ
  cases e
  have mem : once ∈ O.keygen 87 (fix 32 y.joined.once) := by
    unfold oneTime at ho
    split at ho <;> cases ho
    assumption
  have o1 := hL.once _ _ mem
  have o2 := hL.full _ _ _ o1.2 _ hσ
  have names {l} (hl : l ∈ g.s.parties) := parties_cut (g := g) (m := 64) (f := fun l => if y.parcel O g l = [] then zeros 64 else
    parcelDig O y.keys.digests[l - 1]! (y.parcel O g l)) (fun l => by split; exacts [zeros_len _, g_len ..]) hl
  have roots {l} (hl : l ∈ g.s.parties) := parties_cut (g := g) (m := 48) (f := y.rootFor O g)
    (fun l => by unfold Drawn.rootFor; dsimp only; split; exacts [zeros_len _, g_len ..]) hl
  have n1 : (g.s.parties.flatMap fun l => if y.parcel O g l = [] then zeros 64 else
      parcelDig O y.keys.digests[l - 1]! (y.parcel O g l)).length = 64 * g.s.n := by
    rw [Refine.RangeKeys.Honest.length_flatMap (m := 64) fun l _ => by split; exacts [zeros_len _, g_len ..], parties_length]
  have r1 : (g.s.parties.flatMap (y.rootFor O g)).length = 48 * g.s.n := by
    rw [Refine.RangeKeys.Honest.length_flatMap (m := 48) fun l _ => by
      unfold Drawn.rootFor; dsimp only; split; exacts [zeros_len _, g_len ..], parties_length]
  have d1 : (digestsDig O y.dealing.digests).length = 64 := g_len ..
  have d2 : (backDig O y.dealing.back).length = 64 := g_len ..
  have hh := rfl (a := y.header O g)
  conv_rhs at hh => rw [Drawn.header]
  generalize g.s.parties.flatMap (fun l => if y.parcel O g l = [] then zeros 64 else
    parcelDig O y.keys.digests[l - 1]! (y.parcel O g l)) = A at names n1 hh
  generalize g.s.parties.flatMap (y.rootFor O g) = B at roots r1 hh
  have tl : (digestsDig O y.dealing.digests ++ backDig O y.dealing.back ++ A ++ B).length = g.scoresAt := by
    simp only [List.length_append, d1, d2, n1, r1, Group.scoresAt, Group.rootsAt]
  have hl : (y.header O g).length = g.headerLen := hh ▸ close_length h tl
  obtain ⟨rest, parts⟩ : ∃ rest, y.header O g ++ once.1 ++ σ ++ y.dealing.digests =
      digestsDig O y.dealing.digests ++ backDig O y.dealing.back ++ A ++ B ++ rest :=
    ⟨_, by rw [hh, Dealing.close]; simp only [List.append_assoc]; rfl⟩
  have top : (y.header O g ++ once.1 ++ σ ++ y.dealing.digests).take g.headerLen = y.header O g := by
    rw [List.append_assoc, List.append_assoc, List.take_left' hl]
  have low : (y.header O g ++ once.1 ++ σ ++ y.dealing.digests).drop (g.headerLen + 7219) = y.dealing.digests :=
    List.drop_left' (by rw [List.length_append, List.length_append, hl, o1.1, o2])
  have grp : y.joined.session.group = g.mark := by_contra fun c => by rw [Session.on, if_neg c] at on; cases on
  refine ⟨rfl, grp, ⟨_, tl, hh⟩, ?_, top, low, ⟨rfl, ?_⟩, fun l hp => ?_,
    fun l hp => ⟨parties_at _ hp, fun ne => ?_⟩, fun hs k hk => ⟨?_, ?_, ?_⟩⟩
  · simp only [List.length_append, hl, o1.1, o2, h.2.2.1, Shape.frontLen]
  · rw [parts, List.append_assoc, List.append_assoc, cut_append _ _ _ d1 d2]
  · have := mem_parties.1 hp
    rw [parts, cut_within _ _ _ (by rw [List.length_append, List.length_append, d1, d2, n1, Group.rootsAt]) (by omega), (roots hp).2]
  · have := mem_parties.1 hp
    rw [Named, parts, List.append_assoc _ B, cut_within (k := 64 * (l - 1)) (n := 64) _ _ _ (by rw [List.length_append, d1, d2]) (by omega),
      (names hp).2, if_neg ne]
  · rw [low, parts]
    simp only [List.append_assoc]
    exact List.take_left' d1
  · rw [List.append_assoc (_ ++ _), cut_append _ _ _ hl o1.1, Except.ok.inj (ho.symm.trans hk)]
  · rw [top, cut_append _ _ _ (by rw [List.length_append, hl, o1.1]) o2, List.append_assoc (_ ++ _), cut_append _ _ _ hl o1.1]
    exact hs.once _ _ mem _ _ _ hσ

/-! ## Another secret -/

theorem masked_shift {a b d : Vals} {len k : ℕ} (ha : a.length = len + k) (hb : b.length = len + k) (hc : d.length = len + k) (width : ℕ)
    (w : Vals) (e : maskedScores (addVals b (subVals a d)) width k w = maskedScores a width k w) :
    maskedScores b width k w = maskedScores d width k w := by
  refine list_ext! (by rw [maskedScores_length, maskedScores_length]) fun r hr => ?_
  rw [maskedScores_length] at hr
  have at' : ∀ j < len + k, (addVals b (subVals a d))[j]! = b[j]! + (a[j]! - d[j]!) := fun j hj => by
    simp [addVals, subVals, ha, hb, hc, hj]
  have := congrArg (·[r]!) e
  simp only [maskedScores_get (show (addVals b (subVals a d)).length = len + k by simp [addVals, subVals, ha, hb, hc]) _ _ hr,
    maskedScores_get ha _ _ hr, at' _ (Nat.add_lt_add_left hr len)] at this
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j hj => by rw [at' _ (by have := Finset.mem_range.1 hj; omega)]] at this
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at this
  rw [maskedScores_get hb _ _ hr, maskedScores_get hc _ _ hr]
  linear_combination this
theorem scores_shift {a b c : Vals} (ha : a.length = sh.low g + sh.high g) (hb : b.length = sh.low g + sh.high g)
    (hc : c.length = sh.low g + sh.high g) (e : scores O g sh sid i header (addVals b (subVals a c)) = scores O g sh sid i header a) :
    scores O g sh sid i header b = scores O g sh sid i header c := by
  have l16 : sh.low g = sh.low g - 16 + 16 := by unfold Shape.low; omega
  have h10 : sh.high g = sh.high g - 10 + 10 := by unfold Shape.high; omega
  obtain ⟨e1, e2⟩ := List.append_inj e (by rw [maskedScores_length, maskedScores_length])
  rw [addVals, subVals, List.take_zipWith, List.take_zipWith] at e1
  rw [addVals, subVals, List.drop_zipWith, List.drop_zipWith] at e2
  exact congrArg₂ (· ++ ·) (masked_shift (len := sh.low g - 16) (by simp; omega) (by simp; omega) (by simp; omega) _ _ e1)
    (masked_shift (len := sh.high g - 10) (by simp; omega) (by simp; omega) (by simp; omega) _ _ e2)

end Refine.Freshet.Prepare.Blame
