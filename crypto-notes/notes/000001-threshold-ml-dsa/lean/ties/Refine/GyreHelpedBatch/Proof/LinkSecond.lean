import Refine.GyreHelpedBatch.Proof.LinkThird
/-! # Step 2 of the links -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)

variable [Wide] [X : Streams] {O : Oracles} {K : Kem} {raw : Bytes → List Bytes → ℕ → Fin 256} (hX : Outside X O K raw)
variable (O K) in
/-- The state of step 2 after the parties below k. -/
structure Second (y : Linking) (b : Bytes) (k : ℕ) (x : links.Linking) (out : alloc.vec.Vec U8) : Prop where
  state : IsLinking x { y with
    freshKey := upTo y.me k y.freshKey (y.part b 3136 0 1568)
    lasting := upTo y.me k y.lasting fun p => y.ordered O "pair" p (y.sent p) ((K.dec y.own (y.part b 3136 1568 1568 p)).getD [])
    freshSent := upTo y.me k y.freshSent fun p => ((y.enclose O K 1 (y.part b 3136 0 1568 p) p).getD ([], [])).2 }
  size : out.val.length ≤ 1600 * k
  sent : bytes out.val = (before y.me k).flatMap fun p => ((y.enclose O K 1 (y.part b 3136 0 1568 p) p).getD ([], [])).1 ++
    y.mac O (y.ordered O "pair" p (y.sent p) ((K.dec y.own (y.part b 3136 1568 1568 p)).getD [])) y.me p (y.freshKey y.me)
      (y.part b 3136 0 1568 p) ((y.enclose O K 1 (y.part b 3136 0 1568 p) p).getD ([], [])).1
include hX

theorem answer_spec {y : Linking} {x out} (b : Slice U8) (p : Usize) (h : Second O K y (bytes b.val) p.val x out) (hp : p.val < y.n)
    (ne : p.val ≠ y.me) (bl : b.val.length = (y.n - 1) * 3136) : x.answer b p out ⦃ o x' out' => x'.me = x.me ∧
      (o = true ↔ (K.dec y.own (y.part (bytes b.val) 3136 1568 1568 p.val)).isSome ∧
        (y.enclose O K 1 (y.part (bytes b.val) 3136 0 1568 p.val) p.val).isSome) ∧
      (o = true → Second O K y (bytes b.val) (p.val + 1) x' out') ⦄ := by
  have := Wide.max
  have := c_ct
  have := c_key
  obtain ⟨s, sz, so⟩ := h
  obtain ⟨r1, r2, r3⟩ := s.range
  have kl := cells_len s.keys.1
  have fl := cells_len s.freshKey.1
  have ll := cells_len s.lasting
  have sl := cells_len s.freshSent
  have tl := cells_len s.sent
  dsimp only at r1 r2 r3 kl fl ll sl tl
  unfold links.Linking.answer
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index, Std.lift, wipe_bytes, full_vec, bind_tc_ok]
  step with link_place_spec y x.me p r3 r1 hp ne as ⟨j, k1, k2⟩
  step as ⟨w, hw⟩
  have w' : w.val = 3136 := by omega
  step as ⟨a, ha⟩
  rw [w'] at ha
  step as ⟨a1, ha1⟩
  step with part_spec y b a a1 (w := 3136) (a := 0) (len := 1568) (p := p.val) (by omega) (by omega) (by omega) as ⟨c, c1, c2⟩
  step as ⟨v, hv⟩
  step as ⟨_, back, _, hb⟩
  step as ⟨a2, ha2⟩
  step as ⟨a3, ha3⟩
  step as ⟨a4, ha4⟩
  step with part_spec y b a2 a4 (w := 3136) (a := 1568) (len := 1568) (p := p.val) (by omega) (by omega) (by omega) as ⟨t, t1, _⟩
  unfold ext.decapsulate
  step with hX.dec x.own t as ⟨r, hr⟩
  rw [s.seeds.1, t1] at hr
  dsimp only at hr
  rcases r with _ | u
  · exact (spec_ok _).2 ⟨rfl, ⟨fun g => absurd g (by simp), fun g => absurd g.1 (map_none hr)⟩, fun g => absurd g (by simp)⟩
  dsimp only
  step with vec_get x.sent p (by omega) as ⟨f, hf⟩
  refine WP.spec_bind (ordered_spec hX.toPlays y _ "pair" x.name x.me p f u (named "pair" rfl (by simp)).1 (named "pair" rfl (by simp)).2 s.run r3
    (by omega) (by omega)) fun m hm => ?_
  rw [hf, cells_get s.sent hp] at hm
  dsimp only at hm
  have hm : bytes m.val = y.ordered O "pair" p.val (y.sent p.val) ((K.dec y.own (y.part (bytes b.val) 3136 1568 1568 p.val)).getD []) := by
    rw [hm, ← hr]; rfl
  step as ⟨_, back1, _, hb1⟩
  have fk : owned (back v).val = (List.range y.n).map (upTo y.me (p.val + 1) y.freshKey (y.part (bytes b.val) 3136 0 1568)) := by
    rw [hb, alloc.vec.Vec.set_val_eq]
    exact upTo_set s.freshKey.1 ne (by rw [hv, c1])
  have la : Strings (back1 m).val ((List.range y.n).map (upTo y.me (p.val + 1) y.lasting fun p =>
      y.ordered O "pair" p (y.sent p) ((K.dec y.own (y.part (bytes b.val) 3136 1568 1568 p)).getD []))) := by
    rw [hb1, alloc.vec.Vec.set_val_eq]
    exact upTo_set s.lasting ne hm
  have fl' := cells_len fk
  have ll' := cells_len la
  have gp : bytes (back v).val[p.val]!.val = y.part (bytes b.val) 3136 0 1568 p.val := (cells_get fk hp).trans (if_pos ⟨by omega, ne⟩)
  have pl : (y.part (bytes b.val) 3136 0 1568 p.val).length = 1568 := by rw [← c1, bytes_length, c2]
  step with vec_get (back v) p (by omega) as ⟨e, he⟩
  step with coin_spec hX.toPlays y { x with fresh_keys := back v, lasting := back1 m } 1#u8 p _ s.seeds.2.2 s.seeds.1 (by omega)
    (by simpa [fl'] using hp) gp pl.le as ⟨cn, hc⟩
  unfold ext.encapsulate
  step with hX.enc e.deref cn as ⟨r, hr'⟩
  rw [deref_val, he, gp, hc] at hr'
  have hr' : _ = y.enclose O K 1 (y.part (bytes b.val) 3136 0 1568 p.val) p.val := hr'
  rcases r with _ | ⟨ct, z⟩
  · exact (spec_ok _).2 ⟨rfl, ⟨fun g => absurd g (by simp), fun g => absurd g.2 (map_none hr')⟩, fun g => absurd g (by simp)⟩
  have cl : ct.val.length = 1568 := by rw [← bytes_length]; exact K.enc_length _ _ _ hr'.symm
  dsimp only
  step as ⟨_, back2, _, hb2⟩
  step with vec_get (back v) x.me (by omega) as ⟨e1, he1⟩
  step with vec_get (back v) p (by omega) as ⟨e2, he2⟩
  step with vec_get (back1 m) p (by omega) as ⟨l, hl⟩
  have f1 : bytes e1.slice.val = y.freshKey y.me := by
    rw [he1, r3]; exact (cells_get fk r1).trans (if_neg (by simp))
  have f2 : bytes e2.slice.val = y.part (bytes b.val) 3136 0 1568 p.val := he2 ▸ gp
  have f3 := (hl ▸ cells_get la hp : bytes l.val = _).trans (if_pos ⟨by omega, ne⟩)
  have fm : (y.freshKey y.me).length ≤ 1568 := by simpa [upTo] using s.freshKey.2 y.me r1
  step with link_mac_spec hX.toPlays y l x.name x.me p e1.slice e2.slice ct.deref s.run (by omega) (by omega)
    (by rw [← bytes_length, f1]; exact fm) (by rw [← bytes_length, f2]; exact pl.le) (by rw [deref_val]; omega) as ⟨mac, hmac⟩
  rw [f1, f2, f3, r3, deref_val] at hmac
  step with extend_spec out ct.deref (by rw [deref_val]; omega) as ⟨o1, ho1⟩
  rw [deref_val] at ho1
  step with extend_spec o1 mac.to_slice (by rw [ho1, List.length_append, to_slice_val]; simp; omega) as ⟨o2, ho2⟩
  rw [to_slice_val, ho1] at ho2
  refine ⟨by simp [← hr, ← hr'], fun _ => ⟨⟨s.range, s.run, s.keys, s.seeds, s.sent, ⟨fk, fun q hq => ?_⟩, ?_, la⟩,
    by rw [ho2]; simp; omega, ?_⟩⟩
  · have := s.freshKey.2 q hq
    simp only [upTo] at this ⊢
    split_ifs at this ⊢ <;> first | exact this | exact List.length_take_le _ _ | omega
  · show Strings (back2 z).val _
    rw [hb2, alloc.vec.Vec.set_val_eq]
    exact upTo_set s.freshSent ne (by rw [← hr']; rfl)
  · rw [ho2, bytes_append, bytes_append, so, before_succ, if_neg ne, List.flatMap_append, List.flatMap_singleton, hmac, ← hr',
      List.append_assoc]
    rfl

theorem link_second {x y} (h : IsLinking x y) (b : Slice U8) :
    x.second b ⦃ r x' => Gives (fun v z => Sent v z.1 ∧ IsLinking x' z.2) r (y.second O K (bytes b.val)) ⦄ := by
  have := Wide.max
  have := c_ct
  have := c_key
  obtain ⟨r1, r2, r3⟩ := h.range
  have kl := cells_len h.keys.1
  have len : x.keys.len.val = y.n := by simpa using kl
  unfold links.Linking.second Linking.second
  step as ⟨a, ha⟩
  step as ⟨w, hw⟩
  have w' : w.val = 3136 := by omega
  step as ⟨n, hn⟩
  rw [w', ha, len] at hn
  split
  · exact (spec_ok _).2 (by rw [if_neg fun g => by have := g.1; rw [bytes_length] at this; scalar_tac]; rfl)
  have bl : b.val.length = (y.n - 1) * 3136 := by scalar_tac
  step with second_bytes_spec x.keys.len (by omega) (by omega) as ⟨n', _⟩
  let good (p : ℕ) := (K.dec y.own (y.part (bytes b.val) 3136 1568 1568 p)).isSome ∧
    (y.enclose O K 1 (y.part (bytes b.val) 3136 0 1568 p) p).isSome
  have l0 (out : alloc.vec.Vec U8) (ho : out.val = []) : links.Linking.second_loop ⟨0#usize, x.keys.len⟩ x b out true ⦃ x' v o =>
      (o = true ↔ ∀ p ∈ y.peers, good p) ∧ (o = true → Second O K y (bytes b.val) y.n x' v) ⦄ := by
    unfold links.Linking.second_loop
    have zero (f g : ℕ → Bytes) : upTo y.me 0 f g = f := funext fun _ => if_neg (by simp)
    refine index_loop _ (fun n (s : links.Linking × alloc.vec.Vec U8 × Bool) => s.1.me = x.me ∧
      (s.2.2 = true ↔ ∀ p ∈ before y.me n, good p) ∧ (s.2.2 = true → Second O K y (bytes b.val) n s.1 s.2.1)) _ _ _ _ (by simp)
      ⟨rfl, by simp [before], fun _ => ⟨?_, by simp [ho], by simp [ho, before]⟩⟩ ?_ ?_
    · show IsLinking x { y with freshKey := upTo y.me 0 _ _, lasting := upTo y.me 0 _ _, freshSent := upTo y.me 0 _ _ }
      rw [zero, zero, zero]
      exact h
    · rintro i it it' ⟨z, v, o⟩ hi e ⟨h0, h1, h2⟩
      dsimp only at h0 h1 h2
      simp only [links.Linking.second_loop.body, e, bind_tc_ok]
      change (if (i != z.me) = true then _ else _) ⦃ _ ⦄
      rw [h0]
      by_cases ne : i.val = y.me
      · rw [if_neg (show ¬ (i != x.me) = true by scalar_tac)]
        refine (spec_ok _).2 ⟨_, rfl, h0, by rw [before_succ, if_pos ne]; exact h1, fun g => ?_⟩
        obtain ⟨g1, g2, g3⟩ := h2 g
        refine ⟨?_, by dsimp only; omega, by rw [before_succ, if_pos ne]; exact g3⟩
        rw [ne] at g1 ⊢
        rw [upTo_me, upTo_me, upTo_me]
        exact g1
      rw [if_pos (show (i != x.me) = true by scalar_tac)]
      by_cases g : o = true
      swap
      · rw [if_neg g]
        exact (spec_ok _).2 ⟨_, rfl, h0, ⟨fun g => absurd g (by simp), fun g' => absurd (h1.2 fun p hp => g' p
          (mem_before.2 ⟨by have := (mem_before.1 hp).1; omega, (mem_before.1 hp).2⟩)) g⟩, fun g => absurd g (by simp)⟩
      rw [if_pos g]
      step with answer_spec hX b i (h2 g) (by omega) ne bl as ⟨o', z', v', g1, g2, g3⟩
      refine ⟨_, rfl, g1.trans h0, g2.trans ?_, g3⟩
      rw [before_succ, if_neg ne]
      simp only [List.mem_append, List.mem_singleton]
      exact ⟨fun gi p hp => hp.elim (h1.1 g p) fun e => e ▸ gi, fun g' => g' _ (.inr rfl)⟩
    · rintro it it' ⟨z, v, o⟩ e ⟨_, h1, h2⟩
      simp only [links.Linking.second_loop.body, e, bind_tc_ok]
      rw [len] at h1 h2
      exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
  step with l0 _ (with_capacity_val _) as ⟨z, v, o, h1, h2⟩
  split
  · rename_i g
    obtain ⟨g1, _, g3⟩ := h2 g
    rw [upTo_all, upTo_all, upTo_all] at g1
    rw [if_pos ⟨by rw [bytes_length, bl], h1.1 g⟩]
    exact (spec_ok _).2 ⟨g3, g1⟩
  · rename_i g
    rw [if_neg fun g' => g (h1.2 g'.2)]
    exact (spec_ok _).2 rfl
end Refine.GyreHelpedBatch
