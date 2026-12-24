import Refine.GyreHelpedBatch.Proof.KeygenLists
/-! # The dealings of key generation -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)

theorem ok_of_bind {α β : Type} {m : Result α} {k : α → Result β} {d} (h : (m >>= k) = .ok d) : ∃ a, m = .ok a ∧ k a = .ok d := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | _ => simp at h
theorem inTurn_congr {l n : ℕ} {f g : ℕ → Deal.Form → Fq} (h : ∀ c < n, ∀ φ, f c φ = g c φ) : inTurn l n f = inTurn l n g :=
  List.flatMap_congr fun c hc => List.map_congr_left fun φ _ => h c (List.mem_range.1 hc) φ
theorem inTurn_index (l : ℕ) (F : ℕ → Fq) : ∀ n, inTurn l n (fun c f => F (Deal.formIndex [l] c f)) = (List.range (2 * n)).map F
  | 0 => rfl
  | n + 1 => by
    rw [Forms.inTurn_succ, inTurn_index l F n, Nat.mul_succ, List.range_succ, List.range_succ, List.map_append, List.map_append]
    simp [Deal.formIndex, Deal.forms, Nat.mul_comm]
theorem mapIdx_range (v : List Fq) (g : ℕ → Fq → Fq) : v.mapIdx g = (List.range v.length).map fun i => g i (v.getD i 0) :=
  List.ext_getElem (by simp) fun i h _ => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < v.length by simpa using h)]
theorem formPoly_congr {M : ℕ} (S : Finset (Fin M)) {v v' : ℕ → Fq} (st) {c : ℕ} (h : v c = v' c) (f : Deal.Form) :
    Deal.formPoly S v st c f = Deal.formPoly S v' st c f := by
  cases f <;> simp only [Deal.formPoly, Deal.sharePoly, Deal.levelPoly, h]
theorem count_le (c : Committee) (p : ℕ) : c.count p ≤ 3140 := by unfold Committee.count; split_ifs <;> omega
theorem helper_iff (c : Committee) (p : ℕ) (b : Fin c.M) : c.helper p = some b ↔ p = b.val := by
  have := b.2
  unfold Committee.helper
  split_ifs with h
  · simp [Fin.ext_iff]
  · simp; omega
theorem own_unseeded (w : Member) (j : Fin w.c.M) : j ∉ w.c.seeds j.val := by
  have bd := w.bounds
  have := j.2
  rw [Committee.seeds, if_pos j.2, Deal.formSeeds, Deal.mem_within]
  by_cases c : j.val + 1 = w.c.M
  · rw [c, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]; omega
  · rw [Nat.mod_eq_of_lt (show j.val + 1 < _ by omega), Nat.mod_eq_of_lt (by omega)]; omega

variable [Wide] [X : Streams] {O : Oracles} {w : Member} {y : Party w.c} {x : keygen.Party}
variable (hX : Draws X O) (hL : Levels)
include hX hL
theorem party_deal_spec (hs : Unmoved O w x) (hl : Linked w y x) (hv : Drawn O w x) : x.deal ⦃ r x' => ∃ m d, r = .Ok m ∧
    Sent m (y.deal O w) ∧ x' = { x with dealt := d } ∧ d.val.length = w.c.parties ∧
    ∀ j : Fin w.c.M, j.val = w.me → Holds d.val[w.me]!.val (takenOf O w y j w.me) ⦄ := by
  have := Wide.max
  obtain ⟨l, el, -, hl⟩ := hl
  have bd := w.bounds
  have sz := hs.sizes
  have me := hs.me
  have ll := cells_len hl
  have cl := count_le w.c w.me
  obtain ⟨P, hP⟩ : ∃ P : Fin w.c.M → List Fq, ∀ b, P b = if b ∈ w.c.seeds w.me then [] else inTurn w.c.l (w.c.count w.me) fun c f =>
    (Deal.formPoly (w.c.seeds w.me) (w.values O) (fun a => y.stream O w w.me a) c f).eval (helperPt b) := ⟨_, fun _ => rfl⟩
  have Pl (b) : (P b).length ≤ 6280 := by rw [hP]; split_ifs <;> simp [Forms.inTurn_length]; omega
  have deal (seeds : alloc.vec.Vec Usize) (keys : Slice _) (m : Usize) (hm : m.val = w.c.M)
      (h1 : nats seeds.val = (cycle w.c.M (if w.me < w.c.M then w.me + 1 else w.me - w.c.M) w.c.h).map (·.val))
      (h2 : keys.val = l.run.val.take w.c.M) : (do let f ← levels.Form.new m x.committee.level seeds
                                                   levels.deal f keys x.run x.me x.values.deref) ⦃ d => Rows d.points.val (ofFn P) ⦄ := by
    have := ((hL ‹_›).1 X O hX x.run x.me (by omega)).2.1 m x.committee.level w.c.h (if w.me < w.c.M then w.me + 1 else w.me - w.c.M) seeds keys
      (fun a => y.runKey a) x.values.deref _ (by omega) (by omega) (by omega) (by omega) (hm ▸ h1)
      (by rw [Strings, h2, List.map_take, hl, ← List.map_take, List.take_range, Nat.min_eq_left (by omega), ofFn_range, hm])
      (by rw [deref_val]; exact hv) (by simp; omega)
    refine spec_mono this fun d hd => ?_
    clear this
    revert hd
    rw [hm, sz.2.2.2.2.2.1, hs.run, me, List.length_map, List.length_range]
    refine fun hd => (congrArg (Rows _) (congrArg ofFn (funext fun b => ?_))).mp hd
    rw [hP]
    refine if_congr Iff.rfl rfl (inTurn_congr fun c hc φ => ?_)
    rw [formPoly_congr (v' := w.values O) _ _ (by simp [List.getD_eq_getElem?_getD, hc])]
    simp only [Party.stream, if_true]
    rfl
  obtain ⟨msg, hmsg⟩ : ∃ msg : ℕ → List Fq, ∀ p, msg p = ((w.c.helper p).map (y.sent O w w.me (w.values O))).getD [] := ⟨_, fun _ => rfl⟩
  have loop (n : Usize) (hn : n.val = w.c.parties) (v : alloc.vec.Vec _) (d : levels.Dealt) (u : wire.Writer) (h1 : v.val.length = w.c.parties)
      (h2 : Rows d.points.val (ofFn P)) (h3 : u.out.val.length = 5) :
      keygen.Party.deal_loop ⟨0#usize, n⟩ x.committee.helpers x.me x.run v l.run d u ⦃ v' u' => v'.val.length = w.c.parties ∧
        (∀ j : Fin w.c.M, j.val = w.me → Holds v'.val[w.me]!.val (P j)) ∧
        bytes u'.out.val = bytes u.out.val ++ (List.range w.c.parties).flatMap fun p => wire (msg p) ⦄ := by
    unfold keygen.Party.deal_loop
    refine index_loop _ (fun k (s : alloc.vec.Vec (alloc.vec.Vec U32) × levels.Dealt × wire.Writer) => s.1.val.length = w.c.parties ∧
      (∀ j : Fin w.c.M, j.val = w.me → w.me < k → Holds s.1.val[w.me]!.val (P j)) ∧ s.2.1.points.val.length = w.c.M ∧
      (∀ b : Fin w.c.M, k ≤ b.val → Holds s.2.1.points.val[b.val]!.val (P b)) ∧
      bytes s.2.2.out.val = bytes u.out.val ++ ((List.range k).flatMap fun p => wire (msg p)) ∧ s.2.2.out.val.length ≤ 5 + k * 20000)
      _ _ _ _ (by simp) ⟨h1, by simp, by simpa using h2.length, fun b _ => h2.ofFn_get b, by simp, by simp [h3]⟩ ?_ ?_
    · rintro b it it' ⟨v, d, u'⟩ hb e ⟨g1, g2, g3, g4, g5, g6⟩
      dsimp only at g1 g2 g3 g4 g5 g6
      have put (s : Slice U32) (hs : Holds s.val (msg b.val)) (hl : (msg b.val).length ≤ 6280) : u'.values s ⦃ u2 =>
          bytes u2.out.val = bytes u.out.val ++ ((List.range (b.val + 1)).flatMap fun p => wire (msg p)) ∧
            u2.out.val.length ≤ 5 + (b.val + 1) * 20000 ⦄ := by
        refine spec_mono (put_values_spec u' s (by omega) hs (by rw [GyreHelped.Small]; omega)) fun u2 h => ⟨?_, ?_⟩
        · rw [h, g5, List.range_succ, List.flatMap_append]; simp
        · have := congrArg List.length h
          rw [List.length_append, wire_length, bytes_length, bytes_length] at this; omega
      have empty : Holds (Std.Array.empty U32).to_slice.val [] := by rw [empty_val]; rfl
      simp only [keygen.Party.deal_loop.body, e, bind_tc_ok, Std.lift, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index,
        alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
      split
      · have hb' : b.val < w.c.M := by scalar_tac
        split
        · have eb : b.val = w.me := by scalar_tac
          have m0 : msg b.val = [] := by
            rw [hmsg, (helper_iff _ _ ⟨_, hb'⟩).2 rfl, Option.map_some, Option.getD_some, Party.sent, Deal.formSent,
              if_pos (.inr ((helper_iff _ _ _).2 eb.symm))]
          step with vec_get d.points b (by omega) as ⟨v2, e2⟩
          rw [vec_clone32, bind_tc_ok]
          step as ⟨_, back, _, hback⟩
          step with put _ (m0 ▸ empty) (by simp [m0]) as ⟨u2, k1, k2⟩
          refine ⟨_, rfl, by simp [hback, g1], fun j hj _ => ?_, g3, fun c hc => g4 c (by omega), k1, k2⟩
          rw [hback, alloc.vec.Vec.set_val_eq, get_set (by omega), if_pos eb.symm, e2, show j = ⟨b.val, hb'⟩ from Fin.ext (hj.trans eb.symm)]
          exact g4 ⟨b.val, hb'⟩ le_rfl
        · have ne : b.val ≠ w.me := by scalar_tac
          step with vec_get l.run b (by omega) as ⟨k, ek⟩
          step as ⟨v2, back, e2, hback⟩
          have h2' : Holds v2.slice.val (P ⟨b.val, hb'⟩) := by
            have := g4 ⟨b.val, hb'⟩ le_rfl
            rwa [getElem!_pos _ _ (by dsimp only; omega), ← e2] at this
          step with (((hL ‹_›).1 X O hX x.run x.me (by omega)).2.2 k b (by omega)).2.1 .Pad 0 v2.slice _ true h2' as ⟨s1, e1⟩
          have m1 : msg b.val = (P ⟨b.val, hb'⟩).mapIdx fun i z => z + formStream O (bytes k.val) (bytes x.run.val) x.me.val b.val
              (Deal.place .formPad i) := by
            rw [hmsg, (helper_iff _ _ ⟨_, hb'⟩).2 rfl, Option.map_some, Option.getD_some, Party.sent, Deal.formSent, hP, ek,
              cells_get hl (by omega), hs.run, me]
            simp only [helper_iff, ne.symm, or_false]
            split_ifs
            · rfl
            · simp only [Party.stream, if_true]; rfl
          have got : (back ⟨s1⟩).val[b.val]! = ⟨s1⟩ := by rw [hback, alloc.vec.Vec.set_val_eq, get_set (by omega), if_pos rfl]
          have bl : (back ⟨s1⟩).val.length = w.c.M := by simp [hback, g3]
          step with vec_get (back ⟨s1⟩) b (by omega) as ⟨v5, e5⟩
          step
          step with vec_get (back ⟨s1⟩) b (by omega) as ⟨v6, e6⟩
          step with put v6.deref (by rw [deref_val, e6, got, m1]; exact e1) (by rw [m1, List.length_mapIdx]; exact Pl _) as ⟨u2, k1, k2⟩
          refine ⟨_, rfl, g1, fun j hj h => g2 j hj (by omega), bl, fun c hc => ?_, k1, k2⟩
          rw [hback, alloc.vec.Vec.set_val_eq, get_set (by omega), if_neg (by omega)]
          exact g4 c (by omega)
      · have hb' : ¬ b.val < w.c.M := by scalar_tac
        have m0 : msg b.val = [] := by rw [hmsg, Committee.helper, dif_neg hb']; rfl
        step with put _ (m0 ▸ empty) (by simp [m0]) as ⟨u2, k1, k2⟩
        exact ⟨_, rfl, g1, fun j hj h => g2 j hj (by have := j.2; omega), g3, fun c hc => g4 c (by omega), k1, k2⟩
    · rintro it it' ⟨v, d, u'⟩ e ⟨g1, g2, g3, g4, g5, g6⟩
      simp only [keygen.Party.deal_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g1, fun j hj => g2 j hj (by omega), hn ▸ g5⟩
  unfold keygen.Party.deal
  step with parties_spec hs.shape as ⟨n, hn⟩
  step with party_seeds_spec hs.shape hX hL x.me (by omega) as ⟨seeds, h1, _⟩
  rw [me] at h1
  obtain ⟨s, es, e1, e2⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_RangeTo_spec l.run ⟨x.committee.helpers⟩ (by scalar_tac))
  obtain ⟨d, ed, hd⟩ := WP.spec_imp_exists (deal seeds s _ sz.2.2.1 (by simpa using h1) (by rw [e1]; simp [sz.2.2.1]))
  obtain ⟨f, ef, ed⟩ := ok_of_bind ed
  simp only [ef, el, core.option.Option.as_ref, show ∀ a : links.Links, core.option.Option.ok_or (some a) Abort.Step = ok (.Ok a) from fun _ => rfl,
    branch_Ok, bind_tc_ok, es, ed, Std.lift]
  step with alloc.vec.from_elem_spec (core.clone.CloneallocvecVec core.clone.CloneU32) (alloc.vec.Vec.new U32) n (vec_clone32 _) as ⟨v1, _, l1⟩
  step as ⟨u0, f0⟩
  step with put_bytes_spec u0 (Array.make 1#usize [keygen.DEAL]).to_slice (by simp [f0]) (by simp) as ⟨u1, f1⟩
  have l2 : u1.out.val.length = 1 := by simpa [f0] using congrArg List.length f1
  step with put_number_spec u1 n (by omega) as ⟨u2, f2⟩
  step with loop n hn v1 d u2 (l1.trans hn) hd (by simpa [l2] using congrArg List.length f2) as ⟨v2, u3, g1, g2, g3⟩
  step as ⟨m, hm⟩
  refine ⟨m, v2, rfl, ?_, by rw [← el], g1, fun j hj => ?_⟩
  · rw [Sent, hm, g3, f2, f1, f0, hn, to_slice_val, made, Party.deal]
    simp only [hmsg, keygen.DEAL]
    rfl
  · have := g2 j hj
    rw [hP, if_neg (hj ▸ own_unseeded w j)] at this
    refine (congrArg (Holds _) (inTurn_congr fun c _ φ => ?_)).mp this
    rw [Deal.formTaken, if_pos ((helper_iff _ _ _).2 hj.symm)]
theorem take_dealing_spec {rest} (j : Fin w.c.M) (p : Usize) (r : wire.Reader) (hs : Unmoved O w x) (hj : j.val = w.me) (hl : Linked w y x)
    (hp : p.val < w.c.parties) (hr : At r rest) (hd : x.dealt.val.length = w.c.parties) : x.take_dealing r p ⦃ z x' r' => match z with
      | .Ok _ => ∃ v rest' d, v.length = (y.sent O w p.val 0 j).length ∧ rest = wire v ++ rest' ∧ At r' rest' ∧ x' = { x with dealt := d } ∧
        d.val.length = w.c.parties ∧ (∀ q, q ≠ p.val ∨ q = w.me → d.val[q]! = x.dealt.val[q]!) ∧
        (p.val ≠ w.me → Holds d.val[p.val]!.val (takenOf O w { y with got := fun _ => v } j p.val))
      | .Err e => e = .Malformed ∧ x' = x ∧ ∀ v rest', v.length = (y.sent O w p.val 0 j).length → rest ≠ wire v ++ rest' ⦄ := by
  obtain ⟨l, el, -, hl⟩ := hl
  have bd := w.bounds
  have me := hs.me
  have ll := cells_len hl
  have cl := count_le w.c p.val
  unfold keygen.Party.take_dealing
  step with party_sent_spec hs.shape hX hL y p x.me j hp (me.trans hj.symm) as ⟨i, hi, hi'⟩
  step with values_spec r i hr (by omega) as ⟨z, r1, hz⟩
  cases z with
  | Err e =>
    simp only [branch_Err, bind_tc_ok, residual_Err]
    exact (spec_ok _).2 ⟨hz.1, rfl, fun v rest' h => hz.2 v rest' (h.trans hi.symm)⟩
  | Ok a =>
  obtain ⟨v, rest', g1, g2, g3, g4⟩ := hz
  simp only [branch_Ok, bind_tc_ok]
  split
  swap
  · exact (spec_ok _).2 ⟨v, rest', x.dealt, g2.trans hi, g3, g4, rfl, hd, fun _ _ => rfl, fun c => absurd (by scalar_tac) c⟩
  have ne : p.val ≠ w.me := by scalar_tac
  have nh : ¬ w.c.helper p.val = some j := fun c => ne (((helper_iff _ _ _).1 c).trans hj)
  have pts : x.points_from p a ⦃ z => ∃ u, z = .Ok u ∧ Holds u.val (takenOf O w { y with got := fun _ => v } j p.val) ⦄ := by
    unfold keygen.Party.points_from
    simp only [links_eq el, branch_Ok, bind_tc_ok, alloc.vec.Vec.index_slice_index, Std.lift, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
    step with vec_get l.run p (by omega) as ⟨k, ek⟩
    have st : formStream O (bytes k.val) (bytes x.run.val) p.val x.me.val = y.stream O w p.val j.val := by
      rw [ek, cells_get hl hp, hs.run, me, Party.stream, if_neg ne, hj]
    have lv := ((hL ‹_›).1 X O hX x.run p (by omega)).2.2 k x.me (by omega)
    simp only [st] at lv
    step with party_seeds_spec hs.shape hX hL p hp as ⟨seeds, _, h2⟩
    step with h2 j x.me (me.trans hj.symm) as ⟨c, hc⟩
    split
    · step with dealt_values_spec hs.shape p as ⟨n, hn⟩
      step with lv.2.2 n w.c.l (by omega) as ⟨u, hu⟩
      refine ⟨u, rfl, (congrArg (Holds _) (hn ▸ inTurn_congr fun c' _ φ => ?_)).mp hu⟩
      rw [Deal.formTaken, if_neg nh, if_pos (hc.1 ‹_›)]
      rfl
    · have ns : j ∉ w.c.seeds p.val := fun h => ‹¬ _› (hc.2 h)
      step with lv.2.1 .Pad 0 a.slice v false g1 as ⟨u, hu⟩
      refine ⟨_, rfl, (congrArg (Holds _) ?_).mp hu⟩
      have vl : v.length = 2 * w.c.count p.val := by
        rw [g2, hi, Party.sent, Deal.formSent, if_neg (by simp [ns, nh]), List.length_mapIdx]
        exact Forms.inTurn_length ..
      rw [mapIdx_range, vl, ← inTurn_index w.c.l]
      refine inTurn_congr fun c' _ φ => ?_
      rw [Deal.formTaken, if_neg nh, if_neg ns]
      rfl
  step with pts as ⟨u, z, ez, hu⟩
  simp only [ez, branch_Ok, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index]
  step as ⟨_, back, _, hback⟩
  refine ⟨v, rest', _, g2.trans hi, g3, g4, rfl, by simp [hback, hd], fun q hq => ?_, fun _ => ?_⟩
  · rw [hback, alloc.vec.Vec.set_val_eq, get_set (by omega), if_neg (by omega)]
  · rw [hback, alloc.vec.Vec.set_val_eq, get_set (by omega), if_pos rfl]; exact hu
/-- The loop over all dealings, with the test that nothing is left over. -/
theorem deals_loop_spec (j : Fin w.c.M) (b : Slice U8) (n : Usize) (r : wire.Reader) (hs : Unmoved O w x) (hj : j.val = w.me)
    (hl : Linked w y x) (hn : n.val = w.c.parties) (hr : At r (bytes b.val)) (hd : x.dealt.val.length = w.c.parties)
    (own : Holds x.dealt.val[w.me]!.val (takenOf O w y j w.me)) :
    let got := read (fun x : {x : Fin w.c.parties → List Fq // ∀ p : Fin w.c.parties, (x p).length = (y.sent O w p 0 j).length} =>
      (ofFn fun p => wire (x.1 p)).flatten) (bytes b.val)
    keygen.Party.deals_loop ⟨0#usize, n⟩ x r true .Malformed ⦃ x' s i going why => ∃ d, x' = { x with dealt := d } ∧
      if going then ∃ rest, At ⟨s, i⟩ rest ∧ (rest ≠ [] → got = none) ∧ (rest = [] → ∃ v, got = some v ∧
        Dealt O w { y with got := fun p => if h : p < w.c.parties then v.1 ⟨p, h⟩ else [] } x' j)
      else why = .Malformed ∧ got = none ⦄ := by
  intro got
  have small (p : ℕ) : (y.sent O w p 0 j).length < 2 ^ 32 := by
    have := count_le w.c p
    rw [Party.sent, Deal.formSent]
    split_ifs
    · simp
    · rw [List.length_mapIdx, show (List.flatMap _ _).length = _ from Forms.inTurn_length ..]; omega
  unfold keygen.Party.deals_loop
  refine index_loop _ (fun k (s : keygen.Party × wire.Reader × Bool × Abort) => ∃ d, s.1 = { x with dealt := d } ∧ s.2.2.2 = .Malformed ∧
    if s.2.2.1 then d.val.length = w.c.parties ∧ d.val[w.me]! = x.dealt.val[w.me]! ∧ ∃ (xs : List (List Fq)) (rest : Bytes), xs.length = k ∧
      bytes b.val = xs.flatMap wire ++ rest ∧ At s.2.1 rest ∧ ∀ p < k, (xs.getD p []).length = (y.sent O w p 0 j).length ∧
        (p ≠ w.me → Holds d.val[p]!.val (takenOf O w { y with got := fun _ => xs.getD p [] } j p))
    else got = none) _ _ _ _ (by simp) ⟨x.dealt, rfl, rfl, by simpa using ⟨hd, hr⟩⟩ ?_ ?_
  · rintro p it it' ⟨_, r1, going, _⟩ hp e ⟨d, rfl, rfl, h⟩
    simp only [keygen.Party.deals_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    cases going with
    | false => exact (spec_ok _).2 ⟨_, rfl, d, rfl, rfl, h⟩
    | true =>
    obtain ⟨h1, h2, xs, rest, h3, h4, h5, h6⟩ := h
    simp only [if_true]
    step with take_dealing_spec (y := y) (x := { x with dealt := d }) hX hL j p r1 ⟨hs.1, hs.2, hs.3, hs.4, hs.5⟩ hj hl (by omega) h5 h1
      as ⟨z, x', r2, hz⟩
    cases z with
    | Err e =>
      obtain ⟨rfl, rfl, g⟩ := hz
      refine (spec_ok _).2 ⟨_, rfl, d, rfl, rfl, read_none fun t et => ?_⟩
      rw [lists_eq, h4] at et
      obtain ⟨-, c⟩ := flat_inj wire Small wire_inj' xs (ofFn t.1) rest [] (fun z hz => by
        obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hz
        rw [GyreHelped.Small, ← List.getD_eq_getElem _ [], (h6 q (by omega)).1]; exact small q) (fun z hz => by
        obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hz
        rw [GyreHelped.Small, t.2]; exact small _) (by simp; omega) (by simpa using et.symm)
      rw [List.drop_eq_getElem_cons (by simp; omega), List.flatMap_cons, List.append_assoc, List.getElem_ofFn] at c
      exact g _ _ (by rw [t.2]; simp [h3]) c
    | Ok _ =>
      obtain ⟨v, rest', d', g1, rfl, g3, rfl, g5, g6, g7⟩ := hz
      refine (spec_ok _).2 ⟨_, rfl, d', rfl, rfl, g5, (g6 _ (.inr rfl)).trans h2, xs ++ [v], rest', by simp [h3], by simp [h4], g3, fun q hq => ?_⟩
      by_cases c : q < p.val
      · rw [List.getD_append _ _ _ _ (by omega), g6 q (.inl (by omega))]
        exact h6 q c
      · obtain rfl : q = p.val := by omega
        rw [List.getD_append_right _ _ _ _ (by omega), h3, Nat.sub_self, List.getD_cons_zero]
        exact ⟨g1, g7⟩
  · rintro it it' ⟨_, r1, going, _⟩ e ⟨d, rfl, rfl, h⟩
    simp only [keygen.Party.deals_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, d, rfl, ?_⟩
    cases going with
    | false => exact ⟨rfl, h⟩
    | true =>
    obtain ⟨h1, h2, xs, rest, h3, h4, h5, h6⟩ := h
    rw [hn] at h3 h6
    have rd := read_flat wire Small wire_inj' (fun x : {x : Fin w.c.parties → List Fq //
        ∀ p : Fin w.c.parties, (x p).length = (y.sent O w p 0 j).length} => (ofFn fun p => wire (x.1 p)).flatten) (·.1) []
      (fun t => lists_eq _) Subtype.val_injective (fun t a => lt_of_eq_of_lt (t.2 a) (small _))
      ⟨fun p => xs.getD p [], fun p => (h6 p p.2).1⟩ rest
    simp only [ofFn_getD xs [] h3, List.nil_append, ← h4] at rd
    refine ⟨rest, h5, fun c => rd.trans (if_neg c), fun c => ⟨_, rd.trans (if_pos c), rows_iff.2 ⟨by simpa using h1, fun p hp => ?_⟩⟩⟩
    have hp : p < w.c.parties := by simpa using hp
    rw [List.getElem_map, List.getElem_range]
    by_cases c : p = w.me
    · subst c
      refine (congrArg (Holds _) (inTurn_congr fun c _ φ => ?_)).mp (h2 ▸ own)
      rw [Deal.formTaken, Deal.formTaken, if_pos ((helper_iff _ _ _).2 hj.symm), if_pos ((helper_iff _ _ _).2 hj.symm)]
      rfl
    · refine (congrArg (Holds _) (inTurn_congr fun c _ φ => ?_)).mp ((h6 p hp).2 c)
      simp only [dif_pos hp]
      rfl
end Refine.GyreHelpedBatch
