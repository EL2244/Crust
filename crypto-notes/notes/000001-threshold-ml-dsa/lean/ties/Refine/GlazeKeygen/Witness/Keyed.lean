import Refine.GlazeKeygen.Witness.Toy
import Refine.Glaze.Witness.Shape
import Refine.GlazeDealer.Witness.Zero
/-! # A store that loads and gives a key, at each row -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo (take done need orElse within num run_bind run_need run_take run_pure run_map run_done run_within)
open Refine.Pingo.Witness (Eats)
open List (replicate)
namespace Wit

theorem apart' (a b : ℕ) {x y : Fin 256} (ha : 0 < a) (h : x ≠ y) : replicate a x ≠ replicate b y := fun e =>
  h (List.eq_of_mem_replicate (e ▸ List.mem_replicate.2 ⟨by omega, rfl⟩))
/-- A class with the row r, on which the first parties form the one listed set. -/
theorem class_for {r} (hr : IsListed r) (lt : r.t.val < r.n.val) : ∃ rows c d, classOf rows [word (Finset.range r.signers.val)] = some c ∧ (r, d) ∈ c.rows := by
  obtain ⟨l, ⟨x, k⟩, m, e⟩ := Glaze.Play.list_for r hr
  obtain ⟨d, -, S⟩ := Cl.derived hr
  have sg := S.signers
  have m : r.number.val ∈ nats l.rows.val := List.mem_map_of_mem m
  obtain ⟨r', l', e', -, -, e3, e4⟩ := k.2.2.1 _ m
  obtain rfl := listed_inj l' hr e'
  obtain ⟨c, h⟩ := class_of (c := x) (sets := [word (Finset.range r'.signers.val)]) ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, by simp, fun s hs => by
    obtain rfl := List.mem_singleton.1 hs
    refine ⟨by rw [← e4]; omega, e4 ▸ (members_word (Finset.range_subset_range.2 (by omega))).2, r', hr, m, ?_⟩
    have : (Finset.range 32).filter (fun i => (word (Finset.range r'.signers.val)).testBit i) = Finset.range r'.signers.val := by
      ext u; simp only [Finset.mem_filter, testBit_word, Finset.mem_range]; omega
    rw [this, Finset.card_range]⟩ (by rw [← e3, ← e4]; exact lt)
  obtain ⟨y, my, ey⟩ := List.mem_map.1 ((classOf_eq h).1.symm ▸ m : r'.number.val ∈ c.numbers)
  obtain rfl := listed_inj ((facts h).rows y my).1 hr ey
  exact ⟨_, c, y.2, h, my⟩
theorem unpack_eats (n) : ∃ y, Eats (unpack n) (pack n 0) y := by
  obtain ⟨y, e, -⟩ := unpack_pack n 0 []
  refine ⟨y, fun s => ?_⟩
  rw [unpack_run n _ _ (pack_length ..)] at e ⊢
  generalize Pingo.getBits _ _ = o at e ⊢
  cases o with
  | none => cases e
  | some x =>
    simp only [Option.elim_some] at e ⊢
    split_ifs at e ⊢
    · cases e; rfl
    · cases e
/-- In the text, a string of zeros loads and gives a key. -/
theorem text_keyed {r} (hr : IsListed r) (lt : r.t.val < r.n.val) : ∃ desc kid cert stored st d y, desc.length < 2 ^ 31 ∧ kid.length = 64 ∧
    cert.length < 2 ^ 31 ∧ stored.length < 2 ^ 31 ∧ (loaded toy desc kid 0 cert stored).run = some (.ok (st, [])) ∧ (r, d) ∈ st.c.rows ∧
    (st.keys [(r.number.val, range r.signers.val)] []).run = some (.ok ([y], [])) ∧ y.row.1 = r := by
  obtain ⟨rows, c, d, hc, m⟩ := class_for hr lt
  have F := facts hc
  obtain ⟨t5, tn, n25, -, d1, d2, -⟩ := F.sizes
  obtain ⟨c15, p15, k8, -⟩ := Sto.centred_le F
  obtain ⟨-, ed, ef, -, -, -, sz⟩ := F.rows _ m
  obtain ⟨s1, s2⟩ := F.listed.2.2.2.1 _ sz
  dsimp only at ed ef sz s1 s2
  have es := (classOf_eq hc).2
  let keys := (range c.N).flatMap fun j => replicate 4160 (Fin.ofNat 256 j)
  have lk : keys.length = 4160 * c.N := Hon.range_length _ _ _ fun _ _ => List.length_replicate
  let s : Setup := ⟨c, 192, c.head 192 ++ keys, keys⟩
  have both (j) (h : j < c.N) : s.both j = replicate 4160 (Fin.ofNat 256 j) := Hon.slice_range _ _ _ _ h fun _ _ => List.length_replicate
  have v : Valid toy s := fun j hj => ⟨rfl, fun l hl => by
    have hj : j < c.N := hj
    have ne : Fin.ofNat 256 j ≠ .ofNat 256 l := fun e => by have := congrArg Fin.val e; simp only [Fin.ofNat] at this; omega
    rw [Setup.kem, Setup.kem, Setup.identity, Setup.identity, both j hj, both l (by omega), List.drop_replicate, List.drop_replicate,
      List.take_replicate, List.take_replicate]
    exact ⟨apart' _ _ (by norm_num) ne, apart' _ _ (by norm_num) ne⟩⟩
  have up := set_up hc toy keys lk v
  obtain ⟨u, hu⟩ := unpack_eats c.centred
  obtain ⟨t, ht⟩ := unpack_eats c.par.k
  let b := (s.did ++ replicate 224 0) ++ (pack c.centred 0 ++ pack c.par.k 0)
  have l288 : (s.did ++ replicate 224 0).length = 288 := by
    simp only [Setup.did, List.length_append, List.length_replicate, Pingo.Rl.hashed_length]
  have lb : b.length = 256 + s.opening := by
    rw [List.length_append, l288, List.length_append, pack_length, pack_length]; show _ = 256 + (736 * (c.centred + c.par.k) + 32); omega
  let x : Record := ⟨s, b, u, t⟩
  have read : Eats (s.read b) [] x := (Eats.need lb).bind0 ((Eats.within (v := (u, t)) (by
    rw [List.drop_left' l288]; exact hu.bind ht.last)).bind0 ((Eats.need (by
      simp only [b, List.append_assoc]; exact List.take_left' (Pingo.Rl.hashed_length ..))).bind0 (.pure _)))
  let cert : Bytes := replicate (4627 * c.N) 0
  have cf : Eats (s.certified toy x.kid b cert) [] x :=
    read.bind0 ((Eats.need rfl).bind0 ((Eats.need List.length_replicate).bind0 ((Eats.need fun _ _ => rfl).bind0 (.pure _))))
  let S := Finset.range r.signers.val
  have mine : c.mine 0 = [word S] := by
    rw [Class.mine, es]
    exact List.filter_eq_self.2 fun w hw => List.mem_singleton.1 hw ▸ (testBit_word _ _).2 (Finset.mem_range.2 (by omega))
  let body := replicate (32 * (c.N - 1)) 0 ++ (pack c.polys 0 ++ pack c.polys 0)
  have lbody : body.length = c.body 0 := by
    rw [Class.body, if_neg (by rw [es]; simp), mine]; simp only [body, List.length_append, List.length_replicate, pack_length, List.length_singleton]; ring
  let st : Store := ⟨x, 0, body⟩
  have load : (loaded toy s.desc x.kid 0 cert (two 0 ++ (b ++ (body ++ tagOf x.kid 0 body)))).run = some (.ok (st, [])) := by
    unfold loaded
    rw [run_bind, ← List.nil_append (two 0 ++ _), up]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [run_bind, Eats.num (by norm_num)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [run_bind, Eats.take lb]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [run_bind, run_need, if_pos ⟨show 0 < c.N by omega, trivial⟩]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [run_bind, ← List.append_nil (body ++ _), Eats.take (by rw [List.length_append, lbody, tagOf, Pingo.Rl.hashed_length])]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [run_bind, run_done, if_pos rfl]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [List.drop_left' lbody, List.take_left' lbody]
    refine Eats.bind0 (m := []) cf ?_ []
    refine Eats.bind0 (Eats.need (by first | rfl | trivial)) ?_
    exact .pure _
  have ad : Sto.Admitted st (r.number.val, range r.signers.val) (r, d) := ⟨⟨m, rfl⟩, List.pairwise_lt_range, List.mem_range.2 (by show 0 < _; omega),
    List.length_range, by rw [List.toFinset_range]; exact Finset.range_subset_range.2 s2, by
      rw [if_neg (by show c.sets ≠ []; rw [es]; simp), List.toFinset_range]; show _ ∈ c.sets; rw [es]; simp⟩
  have adm : Eats (st.admit (r.number.val, range r.signers.val)) [] (r, d) := fun z => by
    have ex : ∃ y, Sto.Admitted st (r.number.val, range r.signers.val) y := ⟨_, ad⟩
    rw [Sto.admit_run st F, dif_pos ex, Sto.row_one F ex.choose_spec.row.1 m (UScalar.eq_of_val_eq ex.choose_spec.row.2)]; rfl
  obtain ⟨d', e', D, -⟩ := spec_imp_exists (Glaze.Wide.rowsHold.1 r hr)
  obtain rfl : d' = d := by simpa using e'.symm.trans ed
  obtain ⟨y, ok⟩ := Glaze.Listed.met r d' (.inr hr) D c.D (by exact_mod_cast d1)
  have zero : polysOf c.polys (Sto.both st (range r.signers.val)).2 = replicate ((Glaze.Listed.rowOf d').l + (Glaze.Listed.rowOf d').k) 0 := by
    have pl : (Glaze.Listed.rowOf d').l + (Glaze.Listed.rowOf d').k = c.polys := by
      simp only [Glaze.Listed.rowOf, Glaze.KeyCheck.rowOf, D.format.1, ef]; rfl
    have tail : slice st.tail (736 * c.polys) 1 = pack c.polys 0 := by
      show slice (body.drop (32 * (c.N - 1))) _ _ = _
      rw [List.drop_left' List.length_replicate, slice, mul_one, List.drop_left' (pack_length ..), List.take_of_length_le (pack_length ..).le]
    rw [pl, Sto.both, if_neg (by show c.sets ≠ []; rw [es]; simp), List.toFinset_range]
    show polysOf c.polys (st.entry (2 * (c.mine 0).idxOf (word S) + 1)) = _
    rw [mine, List.idxOf_cons_self]
    refine List.ext_getElem (by simp [polysOf]) fun j h1 h2 => Vector.ext fun i hi => ?_
    have hj : j < c.polys := by simpa using h2
    simp only [polysOf, List.getElem_map, List.getElem_range, Vector.getElem_ofFn, List.getElem_replicate, Vector.getElem_zero, Store.entry]
    show (((number (slice st.tail (736 * c.polys) 1) / _ % _ : ℕ) : Fq)).valMinAbs = 0
    rw [tail, pack_digit (by omega)]; simp
  refine ⟨s.desc, x.kid, cert, _, st, d', ⟨(r, d'), range r.signers.val, (Sto.both st (range r.signers.val)).1, (Sto.both st (range r.signers.val)).2, y.1⟩,
    ?_, Pingo.Rl.hashed_length .., by rw [List.length_replicate]; omega, ?_, load, m, ?_, rfl⟩
  · have := F.counts
    show (c.head 192 ++ keys).length < _
    rw [List.length_append, head_length, lk]; omega
  · simp only [List.length_append, lb, body, List.length_replicate, pack_length, tagOf, Pingo.Rl.hashed_length, two, le_length]
    show 2 + (256 + (736 * (c.centred + c.par.k) + 32) + _) < _
    omega
  · have key : Eats (st.key (r, d') (range r.signers.val)) [] ⟨(r, d'), range r.signers.val, (Sto.both st (range r.signers.val)).1,
        (Sto.both st (range r.signers.val)).2, y.1⟩ := fun z => by
      rw [Sto.key_run]
      show some (match Glaze.Listed.check (Glaze.Listed.rowOf d') (polysOf c.polys _) c.D with | .ok y => _ | .error _ => _) = _
      rw [zero, ok]; rfl
    refine Eats.bind0 (m := []) (Eats.mapM0 [_] (fun _ => (r, d')) (by simpa using adm)) ?_ []
    refine Eats.bind0 (Eats.need fun e => absurd (es.symm.trans e) (by simp)) ?_
    exact Eats.mapM0 [_] (fun _ => _) (by simpa using key)
end Wit
open Wit

theorem keyed : Keyed := by
  intro hw r hr lt
  let X := Glaze.Witness.zeros
  let _ := calls X
  obtain ⟨desc, kid, cert, stored, st, d, y, l1, l2, l3, l4, load, m, keys, ey⟩ := text_keyed hr lt
  obtain ⟨a, rfl⟩ := slice_of desc l1
  obtain ⟨b, rfl⟩ := digest_of kid l2
  obtain ⟨e, rfl⟩ := slice_of cert l3
  obtain ⟨f, rfl⟩ := slice_of stored l4
  obtain ⟨s, es, hs⟩ := gives (load_does hw (obeys X) a f e b 0#usize) load
  obtain ⟨_, -, S⟩ := Cl.derived hr
  have sg := S.signers
  have big := usize_big
  let set : Slice Usize := .from ((range r.signers.val).map fun i => .ofNatCore (i % 32) (by scalar_tac)) (by simp; omega)
  have eset : nats set.val = range r.signers.val := by
    simp only [set, nats, Slice.from_val, List.map_map]
    refine List.ext_getElem (by simp) fun i h _ => ?_
    have : i < r.signers.val := by simpa using h
    simp; omega
  let asked : Slice (U8 × Slice Usize) := .from [(r.number, set)] (by simp; omega)
  have ea : asks asked.val = [(r.number.val, range r.signers.val)] := by simp [asked, asks, eset]
  have ends : Returns Alone.Insts.Glaze_keygenWorkers () := (spec_ok _).2 trivial
  obtain ⟨K, eK, hK⟩ := gives (keys_does hw hs asked (by simp [asked]) ends) (ea ▸ keys)
  obtain ⟨k, K', hk, -, e1⟩ := List.forall₂_cons_right_iff.1 hK
  obtain ⟨p, ep, pub⟩ := spec_imp_exists (public_spec hw hs.record)
  obtain ⟨A, -, given, suits⟩ := Sto.given hs.record pub m
  obtain ⟨file, tables, plain, inst⟩ := Glaze.Dealer.installed_met hw hr suits.1.1 (given.1 suits.1.1) suits.1.2
  have fit : Glaze.Dealer.Tables r p tables := by
    cases file <;> cases tables
    · exact plain.1 rfl
    · exact inst.elim
    · exact inst.elim
    · obtain ⟨-, _, _, e⟩ := inst; exact Glaze.Dealer.install_keeps e
  obtain ⟨z, eg, hz⟩ := spec_imp_exists (group_spec hw hs.record ep r.number tables)
  rw [if_pos ⟨_, m, rfl, fit⟩] at hz
  obtain ⟨g, rfl, rfl, ρ, mρ, en, ig⟩ := hz
  obtain rfl := Sto.row_one hs.record.setup.cls.facts mρ m en
  refine ⟨calls X, toy, a, (b, 0#usize), f, e, s, asked, K, k, tables, g, file, obeys X, by simp [asked], ends, es, eK, ?_,
    hk.1.tested.2.copied.2.2.1.trans (by rw [ey]), eg, ig.parts.1.symm ▸ inst⟩
  have := hK.length_eq
  rw [e1] at this ⊢
  rw [List.length_eq_zero_iff.1 (by simpa using this : K'.length = 0)]

end Refine.GlazeKeygen
