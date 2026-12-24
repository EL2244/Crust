import Refine.Freshet.Witness.Blame.Fails
/-! # What an honest draw deals -/
noncomputable section
namespace Refine.Freshet.Prepare.Blame
open Common Rust Spec Classical Honest
open Polynomial
open Refine.RangeKeys (range_map_get cut_length append_get! take_get! pack_length)
open Refine.RangeKeys.Spec (Vals cut pack seedBytes addVals subVals)
open Sharing
variable {O : Oracles} {g : Group} {y : Drawn}

/-- Lot a, from the seed that y deals for it. -/
def lotOf (O : Oracles) (g : Group) (y : Drawn) (a : ℕ) : Lot :=
  form O g y.joined.session.shape y.joined.session.sid (me y) a (seedBytes (cut y.dealing.low[0]! (17 * a) 17))
structure Lots (O : Oracles) (g : Group) (y : Drawn) (sh : Shape) : Prop where
  ok : y.dealing.Ok g sh
  vals : ∀ a < sh.keyLots, cut y.dealing.low[0]! (sh.openingsAt g + 17 * a) 17 = (lotOf O g y a).vals
  digests : ∀ a < sh.keyLots, cut y.dealing.digests (64 * a) 64 = (lotOf O g y a).digest
  bodies : ∀ a < sh.lots g, cut y.dealing.back (sh.bodyAt g a) (sh.bodyAt g (a + 1) - sh.bodyAt g a) = (lotOf O g y a).body
  high : ∀ a < sh.lots g, ∀ k < g.s.width, ∃ P : Fq[X], P.natDegree ≤ g.s.degree ∧
    (∀ l : ℕ, (y.dealing.highAt g (me y) l)[g.s.width * a + k]! = P.eval (l : Fq)) ∧
    ∀ u < g.s.slots, P.eval (slot u) = ((lotOf O g y a).atSlot g.s u)[k]!

theorem sized_of {rows : List Vals} {n len : ℕ} (h : rows.length = n) (e : ∀ j < n, rows[j]!.length = len) : Sized rows n len :=
  ⟨h, fun r hr => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    rw [← getElem!_pos rows j hj, e j (h ▸ hj)]⟩
theorem lots_of (h : Drew O g y) : Lots O g y y.joined.session.shape := by
  have d := (drew_facts h).1
  obtain ⟨hs, -, -, req, seed, lasting, e⟩ := h
  obtain ⟨P, -, e⟩ := Laying.bind_ok e
  obtain ⟨K, -, e⟩ := Laying.bind_ok e
  have e := congrArg Drawn.dealing (Except.ok.inj e)
  dsimp only at e
  generalize hv : valsG O _ _ (32 * (g.s.n + 1)) _ = fresh at e
  have hf : fresh.length = y.joined.session.shape.fresh g := hv ▸ valsG_length ..
  clear hv
  obtain ⟨sh, hsh⟩ : ∃ sh, y.joined.session.shape = sh := ⟨_, rfl⟩
  rw [hsh] at e hf ⊢
  rw [foldl_addStream _ _ _ (by exact Nat.one_pos)] at e
  let lot a := form O g sh y.joined.session.sid y.joined.session.me a (seedBytes (cut fresh (17 * a) 17))
  have room : sh.openingsAt g + 17 ≤ fresh.length := by rw [hf, Shape.fresh, Shape.openingsAt]; omega
  have low : y.dealing.low[0]! = fresh.take (sh.openingsAt g) ++ (List.range sh.keyLots).flatMap (fun a => (lot a).vals) ++
      cut fresh (sh.openingsAt g) (sh.low g - sh.masterAt g) := by rw [← e]; rfl
  have tl : (fresh.take (sh.openingsAt g)).length = sh.openingsAt g := by rw [List.length_take]; omega
  have vl : ∀ a < sh.keyLots, (lot a).vals.length = 17 := fun a _ => (lot_lengths ..).1
  have same : ∀ a < sh.lots g, lotOf O g y a = lot a := fun a ha => by
    have o : 17 * a + 17 ≤ sh.openingsAt g := by unfold Shape.openingsAt; omega
    rw [lotOf, hsh, cut_ext (y := fresh) (b := 17 * a) (by rw [low, List.append_assoc, List.length_append, tl]; omega) (by omega) fun k hk => by
      rw [low, List.append_assoc, append_get!, if_pos (by rw [tl]; omega), take_get! _ _ _ (by omega)]]
  have kl : sh.keyLots ≤ sh.lots g := by unfold Shape.lots; omega
  obtain ⟨b1, b2⟩ := cut_pieces (f := fun a => (lot a).body) (off := sh.bodyAt g) (n := sh.lots g)
    (by simp [Shape.bodyAt]) fun a _ => body_step ..
  obtain ⟨rest, back, rl⟩ : ∃ rest, y.dealing.back = (List.range (sh.lots g)).flatMap (fun a => (lot a).body) ++ rest ∧
      rest.length = 48 * (sh.lots g - sh.keyLots) := ⟨_, by rw [← e]; rfl, by
    rw [Refine.RangeKeys.Honest.length_flatMap (m := 48) fun a _ => by
      rw [listed, List.length_zipWith, bytesG_length, op_length, min_self], List.length_range']⟩
  refine ⟨⟨sized_of d.lowLen (hsh ▸ d.lowRow), sized_of d.highLen (hsh ▸ d.highRow), hsh ▸ d.digests,
    by rw [back, List.length_append, b1, rl, Shape.listedAt]⟩, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha k hk => ?_⟩
  · rw [same a (by omega), low, cut_within _ _ _ tl (by rw [flat_length vl]; omega), flat_cut vl ha]
  · rw [same a (by omega), ← e]
    exact flat_cut (f := fun a => (lot a).digest) (fun _ _ => (lot_lengths ..).2) ha
  · rw [same a ha, back, b2 a ha]
  · obtain ⟨-, -, -, -, -, s1, -, -, dg, -⟩ := hs.sizes
    obtain ⟨L, h1, h2, h3⟩ := blend_poly (highBase_facts hs (me y)).1 (highBase_facts hs (me y)).2 y.dealing.high (g.s.width * a + k)
    have := lot_room ha
    refine ⟨L, h1, fun l => h3 _ _ _ _ (by rw [d.highRow 0 (by omega), hsh]; omega) (Nat.zero_add _), fun u hu => ?_⟩
    have e := h2 u (by omega)
    rwa [Group.highBase, append_get!, slotPoints_length, if_pos hu, slotPoints, range_map_get _ hu, d.slots _ hu a (hsh ▸ ha) k hk] at e

theorem fails (hs : g.s.Ok) (hL : Refine.RangeKeys.Code.Lengths O.toRange) : Fails O g := by
  refine ⟨fun sh sid i l d top pc seed r h ht => false_points hs h ht, fun y x out l seed hd e hl => ?_⟩
  intro s header z ne c
  obtain ⟨sh, keys⟩ := drew_facts hd
  have ok := (lots_of hd).ok
  obtain ⟨hm, nl, k, r, w, hw, ct⟩ := keys l hl
  have ct : y.keys.ciphertexts[l - 1]!.length = 1568 := by rw [ct]; exact (hL.encaps k r w hw).1
  have F := (front_of hL ok e).2
  obtain ⟨top, tl, ht⟩ := F.top
  rcases hr : receive O g s.shape s.sid s.me l header out.parcels[l - 1]! seed with _ | r
  · rw [hr] at c; cases c
  have eh : header = y.dealing.close O g s.shape s.sid s.me top := F.header.trans ht
  have same := false_points hs ok tl (eh ▸ hr)
  rw [← eh] at same
  obtain ⟨-, all, -, form, -, rfl, -⟩ := received hr
  have vl : (y.dealing.lowAt g s.me l ++ y.dealing.highAt g s.me l).length = s.shape.low g + s.shape.high g := by
    rw [List.length_append, (points_length ok ..).1, (points_length ok ..).2]
  rw [List.take_append_drop] at same
  rw [(F.parcel l hm).1, Drawn.parcel, if_neg (not_or.2 ⟨List.ne_nil_of_length_pos (by omega), nl⟩)] at form
  refine ne ?_
  by_cases c : g.Streams s.me l
  · rw [if_pos c, if_pos c, List.take_of_length_le ct.le] at form
    rw [form, sh.streamed hs hd.2.1 hm c] at same
    exact same
  · rw [if_neg c, if_neg c, List.take_left' ct, List.drop_left' ct, vl,
      readVals_pack (by rw [subVals, List.length_zipWith, vl, stream_length, min_self])] at form
    obtain ⟨_, ⟨⟩, rfl⟩ := form
    exact scores_shift vl (stream_length ..) (stream_length ..) same

end Refine.Freshet.Prepare.Blame
