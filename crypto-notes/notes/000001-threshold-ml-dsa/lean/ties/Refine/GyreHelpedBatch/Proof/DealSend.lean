import Refine.GyreHelpedBatch.Proof.DealParts
/-! # Making a dealing -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open List (ofFn)
open Refine.GyreHelped.Hand (strings_at wipe_words forall₂_at forall₂_fin nats_at nats_len)

variable [X : Streams] {O : Oracles} {geo : pack.Geometry} {g : Geometry}
abbrev Cells (X : Streams) := alloc.vec.Vec (Option X.Stream)
abbrev Lists := alloc.vec.Vec (alloc.vec.Vec U32)

/-- The streams toward the helpers `S` stand at the places `K`. -/
def AllStand {M : ℕ} (l : Cells X) (S : Fin M → Prop) (F : Fin M → ℕ → Fq) (K : Fin M → ℕ) : Prop :=
  l.val.length = M ∧ ∀ j, S j → Stands l.val[j.val]! (F j) (K j)
theorem AllStand.set {M : ℕ} {l : Cells X} {S F K} {K' : Fin M → ℕ} (h : AllStand l S F K) {a : Fin M} (i : Usize) (hi : i.val = a) {o}
    (ho : Stands o (F a) (K' a)) (rest : ∀ j, j ≠ a → S j → K' j = K j) : AllStand (l.set i o) S F K' := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  rw [alloc.vec.Vec.set_val_eq, get_set (by rw [h.1, hi]; exact a.2), hi]
  split_ifs with c
  · rwa [show j = a from Fin.ext c]
  · rw [rest j (fun k => c (congrArg _ k)) hj]; exact h.2 j hj
theorem AllStand.congr {M : ℕ} {l : Cells X} {S F K} {K' : Fin M → ℕ} (h : AllStand l S F K) (e : ∀ j, S j → K' j = K j) :
    AllStand l S F K' := ⟨h.1, fun j hj => e j hj ▸ h.2 j hj⟩

/-- The lists `L` have gone out under the pads `F`. -/
structure Sending {M : ℕ} (me : Fin M) (F : Fin M → ℕ → Fq) (pads : Cells X) (out : Lists) (L : Fin M → List Fq) : Prop where
  pads : AllStand pads (· ≠ me) F fun j => (L j).length
  out : Rows out.val (ofFn fun j => (L j).mapIdx fun x v => v + F j x)
/-- The lists after the helpers `D` other than the dealer have got one more point. -/
def more {M : ℕ} (me : Fin M) (L : Fin M → List Fq) (P : Fin M → Fq) (D : Fin M → Prop) (j : Fin M) : List Fq :=
  if D j ∧ j ≠ me then L j ++ [P j] else L j
/-- The dealer's own points after the same step. -/
def keptTo {M : ℕ} (me : Fin M) (kept : List Fq) (P : Fin M → Fq) (D : Fin M → Prop) : List Fq := kept ++ if D me then [P me] else []

/-- One point goes to its place: the dealer keeps its own, and pads the others. -/
theorem place_spec [Wide] {M : ℕ} {me a : Fin M} {F pads out L P} {D D' : Fin M → Prop} {kept : List Fq} (own : alloc.vec.Vec U32)
    (i j : Usize) (p : U32) (hi : i.val = me) (hj : j.val = a) (hp : Is p (P a)) (new : ¬ D a) (hD : ∀ b, D' b ↔ D b ∨ b = a)
    (small : ∀ b, (L b).length < 2 ^ 32) (small' : kept.length < 2 ^ 32)
    (hs : Sending me F pads out (more me L P D)) (ho : Holds own.val (keptTo me kept P D)) (it : Span) :
    (if j = i then do
        let v ← alloc.vec.Vec.push own p
        ok (ControlFlow.cont (it, pads, out, v))
      else do
        let (v, back) ← alloc.vec.Vec.index_mut_usize out j
        let (o, back') ← alloc.vec.Vec.index_mut_usize pads j
        let (x, o') ← deal.draw o
        let y ← mldsa.ring.add p x
        let v' ← alloc.vec.Vec.push v y
        ok (ControlFlow.cont (it, back' o', back v', own)) :
      Result (ControlFlow (Span × Cells X × Lists × alloc.vec.Vec U32) (Cells X × Lists × alloc.vec.Vec U32))) ⦃ r =>
      ∃ s', r = .cont (it, s') ∧ Sending me F s'.1 s'.2.1 (more me L P D') ∧ Holds s'.2.2.val (keptTo me kept P D') ⦄ := by
  have := Wide.max
  unfold keptTo at *
  have lo := ho.length
  split
  · rename_i c
    obtain rfl : a = me := Fin.ext (by rw [← hi, ← hj, c])
    rw [if_neg new, List.append_nil] at ho lo
    step with alloc.vec.Vec.push_spec own p (by omega) as ⟨v, hv⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · convert hs using 1
      funext b
      by_cases c : b = a <;> simp [more, hD, c]
    · rw [hv, if_pos ((hD _).2 (.inr rfl))]; exact ho.push hp
  · rename_i c
    have ne : a ≠ me := fun k => c (UScalar.eq_of_val_eq (by rw [hi, hj, k]))
    obtain ⟨lout, hout⟩ := rows_at.1 hs.out
    have lp := hs.pads.1
    have ha := a.2
    have e0 : more me L P D a = L a := if_neg fun k => new k.1
    have e1 : more me L P D' a = L a ++ [P a] := if_pos ⟨(hD _).2 (.inr rfl), ne⟩
    have e2 (b) (hb : b ≠ a) : more me L P D' b = more me L P D b := by simp [more, hD, hb]
    step as ⟨v, back, hv, hback⟩
    step as ⟨o, back', ho', hback'⟩
    have row := hout a
    have st := hs.pads.2 a ne
    rw [← getElem!_pos] at hv ho'
    beta_reduce at row st
    rw [e0, ← hj, ← hv] at row
    rw [e0, ← hj, ← ho'] at st
    step with draw_spec st as ⟨x, o', hx, st'⟩
    step with add_is hp hx as ⟨y, hy⟩
    have lv : v.val.length = (L a).length := by simpa using row.length
    have := small a
    step with alloc.vec.Vec.push_spec v y (by omega) as ⟨v', hv'⟩
    refine ⟨_, rfl, ⟨?_, rows_at.2 ⟨by simp [hback, lout], fun b => ?_⟩⟩, ?_⟩
    · rw [hback']
      exact hs.pads.set j hj (by simpa [e1] using st') fun b hb _ => by rw [e2 b hb]
    · simp only [hback, alloc.vec.Vec.set_val_eq]
      rw [get_set (by omega), hj]
      split_ifs with k
      · rw [show b = a from Fin.ext k, e1, hv', List.mapIdx_concat]; exact row.push hy
      · rw [e2 b fun k' => k (congrArg _ k')]; exact hout b
    · simpa [hD, ne.symm] using ho

variable [Wide]
theorem open_spec (hX : Draws X O) (h : IsGeometry geo g) {me : Fin g.M} (i : Usize) (keys : Slice (Array U8 32#usize)) {key}
    (rid : Array U8 64#usize) (phase : U8) (dr dc : Usize) (hi : i.val = me) (hk : Strings keys.val (ofFn key))
    (sr : dr.val ≤ 2 ^ 24) (sc : dc.val ≤ 2 ^ 24) (a b c : Cells X) (d : Lists) (ha : a.val = []) (hb : b.val = []) (hc : c.val = [])
    (hd : d.val = []) : deal.deal_loop0 ⟨0#usize, geo.m⟩ geo.m geo.h geo.k geo.d geo.to_lanes geo.to_points geo.seeded geo.fill
      geo.solved geo.cover geo.extract i keys rid phase dr dc a b c d ⦃ a b c d =>
      AllStand a (· ≠ me) (fun j n => streams O me key (bytes rid.val) phase.val me j (Deal.place .random n)) 0 ∧
      AllStand b (· ≠ me) (fun j n => streams O me key (bytes rid.val) phase.val me j (Deal.place .cover n)) 0 ∧
      Sending me (fun j n => streams O me key (bytes rid.val) phase.val me j (Deal.place .pad n)) c d fun _ => [] ⦄ := by
  have := Wide.max
  have hf := h.valid.facts
  have sm := h.dims.1
  obtain ⟨lk, hk⟩ := strings_at hk
  have pair (b : Fin g.M) (k what) (j : Usize) (hj hk) := pair_spec hX h.valid (me := me) (b := b) (key := key) k rid phase what i j hi hj hk
  simp only [if_true] at pair
  generalize streams O me key (bytes rid.val) phase.val = st at pair ⊢
  let Part (k : ℕ) (u : Deal.Use) (l : Cells X) : Prop :=
    l.val.length = k ∧ ∀ j : Fin g.M, j.val < k → j ≠ me → Stands l.val[j.val]! (fun n => st me j (Deal.place u n)) 0
  have grow {k u} {l l' : Cells X} {o} (hl : Part k u l) (e : l'.val = l.val ++ [o])
      (ho : ∀ j : Fin g.M, j.val = k → j ≠ me → Stands o (fun n => st me j (Deal.place u n)) 0) : Part (k + 1) u l' := by
    refine ⟨by simp [e, hl.1], fun j hj ne => ?_⟩
    have := hl.1
    rw [e]
    by_cases c : j.val < k
    · rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos]; exact hl.2 j c ne
    · rw [getElem!_pos _ _ (by simp; omega), List.getElem_concat_length (by omega)]; exact ho j (by omega) ne
  unfold deal.deal_loop0
  refine index_loop _ (fun k (x : Cells X × Cells X × Cells X × Lists) => Part k .random x.1 ∧ Part k .cover x.2.1 ∧
    Part k .pad x.2.2.1 ∧ x.2.2.2.val.length = k ∧ ∀ v ∈ x.2.2.2.val, v.val = []) _ _ _ _ (by simp)
    ⟨⟨by simp [ha], by simp⟩, ⟨by simp [hb], by simp⟩, ⟨by simp [hc], by simp⟩, by simp [hd], by simp [hd]⟩ ?_ ?_
  · rintro j it it' ⟨a, b, c, d⟩ hj e ⟨h1, h2, h3, h4, h5⟩
    have hj : j.val < g.M := sm ▸ hj
    dsimp only at h1 h2 h3 h4 h5
    have := h1.1; have := h2.1; have := h3.1
    simp only [deal.deal_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with sent_spec h (b := ⟨j.val, hj⟩) i j dr dc hi rfl (by omega) (by omega) as ⟨n, _⟩
    step with alloc.vec.Vec.push_spec d _ (by omega) as ⟨d', hd'⟩
    have h5' : ∀ v ∈ d'.val, v.val = [] := by
      rw [hd']; intro v hv
      rcases List.mem_append.1 hv with k | k
      exacts [h5 v k, by rw [List.mem_singleton.1 k]; rfl]
    split
    · rename_i k
      have no (u) (b : Fin g.M) (e : b.val = j.val) (ne : b ≠ me) : Stands (none : Option X.Stream) (fun n => st me b (Deal.place u n)) 0 :=
        absurd (Fin.ext (by rw [e, k, hi])) ne
      step with alloc.vec.Vec.push_spec a _ (by omega) as ⟨a', ha'⟩
      step with alloc.vec.Vec.push_spec b _ (by omega) as ⟨b', hb'⟩
      step with alloc.vec.Vec.push_spec c _ (by omega) as ⟨c', hc'⟩
      exact ⟨_, rfl, grow h1 ha' (no _), grow h2 hb' (no _), grow h3 hc' (no _), by simp [hd', h4], h5'⟩
    · have yes {u s} (hs : Yields X s fun n => st me ⟨j.val, hj⟩ (Deal.place u (n + 0))) (b : Fin g.M) (e : b.val = j.val) (_ : b ≠ me) :
          Stands (some s) (fun n => st me b (Deal.place u n)) 0 := ⟨s, rfl, by rw [show b = ⟨j.val, hj⟩ from Fin.ext e]; exact hs⟩
      step with slice_get keys j (by omega) as ⟨k, hk'⟩
      step with pair ⟨j.val, hj⟩ k .Random j rfl (hk' ▸ hk ⟨j.val, hj⟩) as ⟨s1, y1⟩
      step with alloc.vec.Vec.push_spec a _ (by omega) as ⟨a', ha'⟩
      step with slice_get keys j (by omega) as ⟨k, hk'⟩
      step with pair ⟨j.val, hj⟩ k .Cover j rfl (hk' ▸ hk ⟨j.val, hj⟩) as ⟨s2, y2⟩
      step with alloc.vec.Vec.push_spec b _ (by omega) as ⟨b', hb'⟩
      step with slice_get keys j (by omega) as ⟨k, hk'⟩
      step with pair ⟨j.val, hj⟩ k .Pad j rfl (hk' ▸ hk ⟨j.val, hj⟩) as ⟨s3, y3⟩
      step with alloc.vec.Vec.push_spec c _ (by omega) as ⟨c', hc'⟩
      exact ⟨_, rfl, grow h1 ha' (yes y1), grow h2 hb' (yes y2), grow h3 hc' (yes y3), by simp [hd', h4], h5'⟩
  · rintro it it' ⟨a, b, c, d⟩ e ⟨h1, h2, h3, h4, h5⟩
    simp only [deal.deal_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [sm] at h1 h2 h3 h4
    refine ⟨_, rfl, ⟨h1.1, fun j => h1.2 j j.2⟩, ⟨h2.1, fun j => h2.2 j j.2⟩, ⟨h3.1, fun j => h3.2 j j.2⟩, rows_at.2 ⟨h4, fun j => ?_⟩⟩
    have hj : j.val < d.val.length := by have := j.2; dsimp only at h4; omega
    rw [getElem!_pos d.val j.val hj, h5 _ (List.getElem_mem hj)]; rfl

omit [Wide] in
/-- The draws of the seeded points of one random sharing. -/
theorem seeds_spec (h : IsGeometry geo g) {me : Fin g.M} (i n : Usize) (hi : i.val = me) (hn : n.val = g.D₀ + 1) {F u} (ps : Cells X)
    (hp : AllStand ps (· ∈ Deal.seeded g me) F fun _ => u) (v : alloc.vec.Vec U32) (hv : v.val.length = g.D₀ + 1) :
    deal.deal_loop1_loop0 ⟨0#usize, n⟩ geo.seeded i ps v ⦃ ps' v' => (AllStand ps' (· ∈ Deal.seeded g me) F fun _ => u + 1) ∧
      Holds v'.val ((seeds g me).map fun b => F b u) ⦄ := by
  have hf := h.valid.facts
  obtain ⟨l, row⟩ := map_at h.seeded
  have row := row me
  have lr := nats_len row
  have ls : (seeds g me).length = g.D₀ + 1 := cycle_length me.pos
  have nd : (seeds g me).Nodup := deal_cycle_nodup me.pos (by omega)
  unfold deal.deal_loop1_loop0
  refine index_loop _ (fun k (x : Cells X × alloc.vec.Vec U32) =>
    (AllStand x.1 (· ∈ Deal.seeded g me) F fun b => if b ∈ (seeds g me).take k then u + 1 else u) ∧ x.2.val.length = g.D₀ + 1 ∧
      ∀ t (ht : t < (seeds g me).length), t < k → Is x.2.val[t]! (F (seeds g me)[t] u)) _ _ _ _ (by simp) ⟨by simpa using hp, hv, by simp⟩ ?_ ?_
  · rintro t it it' ⟨ps, v⟩ ht e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have ht : t.val < (seeds g me).length := by omega
    simp only [deal.deal_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index,
      alloc.vec.Vec.index_mut_slice_index]
    step with vec_get geo.seeded i (by omega) as ⟨w, hw⟩
    rw [hi] at hw
    rw [← hw] at row lr
    step with vec_get w t (lr ▸ ht) as ⟨x, hx⟩
    have hx : x.val = (seeds g me)[t.val].val := hx ▸ nats_at row ht
    have := h1.1
    have := (seeds g me)[t.val].2
    step as ⟨o, back, ho, hback⟩
    have fresh : (seeds g me)[t.val] ∉ (seeds g me).take t.val := fun k => by
      obtain ⟨s, hs, e⟩ := List.getElem_of_mem k
      rw [List.getElem_take, nd.getElem_inj_iff] at e
      simp at hs; omega
    have st := h1.2 _ (h.valid.mem_seeds.1 (List.getElem_mem ht))
    rw [← getElem!_pos] at ho
    beta_reduce at st
    rw [if_neg fresh, ← hx, ← ho] at st
    step with draw_spec st as ⟨y, o', hy, st'⟩
    step as ⟨_, back', _, hback'⟩
    refine ⟨_, rfl, ?_, by simp [hback', h2], fun s hs lt => ?_⟩
    · rw [hback]
      exact h1.set x hx (by rwa [if_pos ((mem_take_succ ht _).2 (.inr rfl))]) fun b hb _ => by simp only [mem_take_succ ht, hb, or_false]
    · simp only [hback', alloc.vec.Vec.set_val_eq]
      rw [get_set (by omega)]
      split_ifs with c
      · subst c; exact hy
      · exact h3 s hs (by omega)
  · rintro it it' ⟨ps, v⟩ e ⟨h1, h2, h3⟩
    simp only [deal.deal_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine ⟨_, rfl, h1.congr fun b hb => ?_, holds_iff.2 ⟨by simp [h2, ls], fun t ht => ?_⟩⟩
    · rw [List.take_of_length_le (by omega), if_pos (h.valid.mem_seeds.2 hb)]
    · have ht' : t < (seeds g me).length := by simpa using ht
      simpa using h3 t ht' (by omega)

/-- The other points of one random sharing. -/
theorem fill_spec (h : IsGeometry geo g) {me : Fin g.M} (i : Usize) (hi : i.val = me) (st : Deal.Streams g.M) (u : ℕ) {F L kept}
    (pads : Cells X) (out : Lists) (own v : alloc.vec.Vec U32) (small : ∀ b, (L b).length < 2 ^ 32) (small' : kept.length < 2 ^ 32)
    (hs : Sending me F pads out L) (ho : Holds own.val kept) (hv : Holds v.val ((seeds g me).map fun b => st me b (Deal.place .random u))) :
    deal.deal_loop1_loop1 ⟨0#usize, geo.m⟩ geo.m geo.h geo.k geo.d geo.to_lanes geo.to_points geo.seeded geo.fill geo.solved geo.cover
      geo.extract i pads out own v ⦃ pads' out' own' =>
      Sending me F pads' out' (more me L (fun j => (Deal.randomPoly g st me u).eval (helperPt j)) (· ∉ Deal.seeded g me)) ∧
      Holds own'.val (kept ++ [(Deal.randomPoly g st me u).eval (helperPt me)]) ⦄ := by
  have sm := h.dims.1
  obtain ⟨lf, hf⟩ := forall₂_fin.1 h.fill
  obtain ⟨lr, row⟩ := rows_at.1 (hf me)
  unfold deal.deal_loop1_loop1
  refine index_loop _ (fun k (x : Cells X × Lists × alloc.vec.Vec U32) => Sending me F x.1 x.2.1
    (more me L (fun j => (Deal.randomPoly g st me u).eval (helperPt j)) fun j => j.val < k ∧ j ∉ Deal.seeded g me) ∧
    Holds x.2.2.val (keptTo me kept (fun j => (Deal.randomPoly g st me u).eval (helperPt j)) fun j => j.val < k ∧ j ∉ Deal.seeded g me))
    _ _ _ _ (by simp) ⟨by convert hs using 1; funext j; simp [more], by simpa [keptTo] using ho⟩ ?_ ?_
  · rintro j it it' ⟨pads, out, own⟩ hj e ⟨h1, h2⟩
    have hj : j.val < g.M := sm ▸ hj
    simp only [deal.deal_loop1_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index,
      alloc.vec.Vec.index_mut_slice_index]
    step with seeded_spec h (b := ⟨j.val, hj⟩) i j hi rfl as ⟨b, hb⟩
    split
    · rename_i c
      have same (a : Fin g.M) : (a.val < j.val + 1 ∧ a ∉ Deal.seeded g me) ↔ (a.val < j.val ∧ a ∉ Deal.seeded g me) :=
        and_congr_left fun k => ⟨fun l => lt_of_le_of_ne (by omega) fun e => k (by rw [show a = ⟨j.val, hj⟩ from Fin.ext e]; exact hb.1 c),
          fun l => by omega⟩
      exact (WP.spec_ok _).2 ⟨_, rfl, by simpa only [same] using h1, by simpa only [same] using h2⟩
    · rename_i c
      have c : (⟨j.val, hj⟩ : Fin g.M) ∉ Deal.seeded g me := mt hb.2 c
      step with vec_get geo.fill i (by omega) as ⟨w, hw⟩
      rw [hi] at hw
      rw [← hw] at lr row
      step with vec_get w j (by omega) as ⟨r, hr⟩
      have row := row ⟨j.val, hj⟩
      rw [if_neg c, ← hr] at row
      step with dot_spec _ _ row.deref hv.deref (by simp) as ⟨p, hp⟩
      rw [sum_map_map, random_eq h.valid] at hp
      have next (a : Fin g.M) : (a.val < j.val + 1 ∧ a ∉ Deal.seeded g me) ↔ (a.val < j.val ∧ a ∉ Deal.seeded g me) ∨ a = ⟨j.val, hj⟩ :=
        ⟨fun k => (Nat.lt_succ_iff_lt_or_eq.1 k.1).imp (⟨·, k.2⟩) Fin.ext,
          fun k => k.elim (fun k => ⟨by omega, k.2⟩) fun k => by rw [k]; exact ⟨by simp, c⟩⟩
      exact place_spec (a := ⟨j.val, hj⟩) (D := fun a => a.val < j.val ∧ a ∉ Deal.seeded g me) own i j p hi rfl hp (by simp) next
        small small' h1 h2 it'
  · rintro it it' ⟨pads, out, own⟩ e ⟨h1, h2⟩
    simp only [deal.deal_loop1_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    simp only [sm, Fin.is_lt, true_and] at h1 h2
    exact ⟨_, rfl, h1, by rwa [keptTo, if_pos (h.valid.not_seeded me)] at h2⟩

omit [Wide] in
/-- The draws of the free points of one cover. -/
theorem free_spec (h : IsGeometry geo g) {me : Fin g.M} (i : Usize) (hi : i.val = me) {F u} (cs : Cells X)
    (hc : AllStand cs (· ∉ Deal.solved g me) F fun _ => u) (v : alloc.vec.Vec U32) (hv : v.val.length = g.M) :
    deal.deal_loop2_loop0 ⟨0#usize, geo.m⟩ geo.m geo.h geo.k geo.d geo.to_lanes geo.to_points geo.seeded geo.fill geo.solved geo.cover
      geo.extract i cs v ⦃ cs' v' => (AllStand cs' (· ∉ Deal.solved g me) F fun _ => u + 1) ∧
      Holds v'.val (ofFn fun j => if j ∈ Deal.solved g me then 0 else F j u) ⦄ := by
  have sm := h.dims.1
  unfold deal.deal_loop2_loop0
  refine index_loop _ (fun k (x : Cells X × alloc.vec.Vec U32) =>
    (AllStand x.1 (· ∉ Deal.solved g me) F fun b => if b.val < k then u + 1 else u) ∧ x.2.val.length = g.M ∧
      ∀ j : Fin g.M, j.val < k → Is x.2.val[j.val]! (if j ∈ Deal.solved g me then 0 else F j u)) _ _ _ _ (by simp)
    ⟨by simpa using hc, hv, by simp⟩ ?_ ?_
  · rintro j it it' ⟨cs, v⟩ hj e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hj : j.val < g.M := sm ▸ hj
    have put {y : U32} (hy : Is y (if (⟨j.val, hj⟩ : Fin g.M) ∈ Deal.solved g me then 0 else F ⟨j.val, hj⟩ u)) (b : Fin g.M)
        (hb : b.val < j.val + 1) : Is (v.set j y).val[b.val]! (if b ∈ Deal.solved g me then 0 else F b u) := by
      rw [alloc.vec.Vec.set_val_eq, get_set (by omega)]
      by_cases c : b.val = j.val
      · rwa [if_pos c, show b = ⟨j.val, hj⟩ from Fin.ext c]
      · rw [if_neg c]; exact h3 b (by omega)
    simp only [deal.deal_loop2_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_mut_slice_index]
    step with solved_spec h (b := ⟨j.val, hj⟩) i j hi rfl as ⟨a, ha⟩
    split
    · rename_i c
      simp only [bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨_, back, _, hback⟩
      refine ⟨_, rfl, h1.congr fun b hb => ?_, by simp [hback, h2], hback ▸ put (by rw [if_pos (ha.1 c)]; rfl)⟩
      have : b.val ≠ j.val := fun e => hb (by rw [show b = ⟨j.val, hj⟩ from Fin.ext e]; exact ha.1 c)
      simp only [show b.val < j.val + 1 ↔ b.val < j.val by omega]
    · rename_i c
      have c := mt ha.2 c
      have := h1.1
      step as ⟨x, ho, hback⟩
      obtain ⟨o, back⟩ := x
      dsimp only at ho hback
      simp only [Std.uncurry_apply_pair, bind_assoc_eq]
      have st := h1.2 _ c
      rw [← getElem!_pos] at ho
      beta_reduce at st
      rw [if_neg (lt_irrefl _), ← ho] at st
      step with draw_spec st as ⟨z, hy, st'⟩
      obtain ⟨y, o'⟩ := z
      simp only [Std.uncurry_apply_pair, bind_tc_ok] at hy st' ⊢
      step as ⟨_, back', _, hback'⟩
      refine ⟨_, rfl, ?_, by simp [hback', h2], hback' ▸ put (by rwa [if_neg c])⟩
      rw [hback]
      refine h1.set (a := ⟨j.val, hj⟩) j rfl (by simpa using st') fun b hb _ => ?_
      have : b.val ≠ j.val := fun e => hb (Fin.ext e)
      simp only [show b.val < j.val + 1 ↔ b.val < j.val by omega]
  · rintro it it' ⟨cs, v⟩ e ⟨h1, h2, h3⟩
    simp only [deal.deal_loop2_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, h1.congr fun b _ => by rw [if_pos (by have := b.2; omega)], holds_ofFn h2 fun b => h3 b (by have := b.2; omega)⟩

/-- The solved points of one cover. -/
theorem solve_spec (h : IsGeometry geo g) {me : Fin g.M} (i : Usize) (hi : i.val = me) (st : Deal.Streams g.M) (u : ℕ) {F L kept}
    (pads : Cells X) (out : Lists) (own v : alloc.vec.Vec U32) (small : ∀ b, (L b).length < 2 ^ 32) (small' : kept.length < 2 ^ 32)
    (hs : Sending me F pads out L) (ho : Holds own.val kept)
    (hv : Holds v.val (ofFn fun j => if j ∈ Deal.solved g me then 0 else st me j (Deal.place .cover u))) :
    deal.deal_loop2_loop1 ⟨0#usize, geo.k⟩ geo.solved geo.cover i pads out own v ⦃ pads' out' own' =>
      Sending me F pads' out' (more me L (fun j => (Deal.coverPoly g st me u).eval (helperPt j)) (· ∈ Deal.solved g me)) ∧
      Holds own'.val (kept ++ [(Deal.coverPoly g st me u).eval (helperPt me)]) ⦄ := by
  have hf := h.valid.facts
  have sk := h.dims.2.2.1
  obtain ⟨lc, hc⟩ := forall₂_fin.1 h.cover
  have rows := hc me
  obtain ⟨l, row⟩ := map_at h.solved
  have row := row me
  have lr := nats_len row
  have ls : (solves g me).length = g.κ := cycle_length me.pos
  have nd : (solves g me).Nodup := deal_cycle_nodup me.pos (by omega)
  unfold deal.deal_loop2_loop1
  refine index_loop _ (fun k (x : Cells X × Lists × alloc.vec.Vec U32) => Sending me F x.1 x.2.1
    (more me L (fun j => (Deal.coverPoly g st me u).eval (helperPt j)) (· ∈ (solves g me).take k)) ∧
    Holds x.2.2.val (keptTo me kept (fun j => (Deal.coverPoly g st me u).eval (helperPt j)) (· ∈ (solves g me).take k)))
    _ _ _ _ (by simp) ⟨by convert hs using 1; funext j; simp [more], by simpa [keptTo] using ho⟩ ?_ ?_
  · rintro t it it' ⟨pads, out, own⟩ ht e ⟨h1, h2⟩
    have ht : t.val < (solves g me).length := by omega
    simp only [deal.deal_loop2_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index,
      alloc.vec.Vec.index_mut_slice_index]
    step with vec_get geo.cover i (by omega) as ⟨w, hw⟩
    rw [hi] at hw
    rw [← hw] at rows
    have lw : w.val.length = (solves g me).length := by simpa using rows.length_eq
    step with vec_get w t (by omega) as ⟨r, hr⟩
    have one := forall₂_at rows (i := t.val) (by simpa using ht)
    rw [← hr, List.getElem_map] at one
    step with dot_spec _ _ one.deref hv.deref (by simp) as ⟨p, hp⟩
    rw [sum_ofFn, deal_cover_eq] at hp
    step with vec_get geo.solved i (by omega) as ⟨z, hz⟩
    rw [hi] at hz
    rw [← hz] at row lr
    step with vec_get z t (lr ▸ ht) as ⟨j, hj⟩
    have hj : j.val = (solves g me)[t.val].val := hj ▸ nats_at row ht
    have fresh : (solves g me)[t.val] ∉ (solves g me).take t.val := fun k => by
      obtain ⟨s, hs, e⟩ := List.getElem_of_mem k
      rw [List.getElem_take, nd.getElem_inj_iff] at e
      simp at hs; omega
    exact place_spec (D := (· ∈ (solves g me).take t.val)) own i j p hi hj hp fresh (mem_take_succ ht) small small' h1 h2 it'
  · rintro it it' ⟨pads, out, own⟩ e ⟨h1, h2⟩
    simp only [deal.deal_loop2_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    simp only [List.take_of_length_le (show (solves g me).length ≤ geo.k.val by omega), h.valid.mem_solves] at h1 h2
    exact ⟨_, rfl, h1, by rwa [keptTo, if_pos (h.valid.solved me)] at h2⟩

theorem deal_spec (hX : Draws X O) (h : IsGeometry geo g) {me : Fin g.M} (i : Usize) (keys : Slice (Array U8 32#usize)) {key}
    (rid : Array U8 64#usize) (phase : U8) {c : Deal.Count} (dr dc : Usize) (hi : i.val = me) (hk : Strings keys.val (ofFn key))
    (hr : dr.val = Deal.dealings g c.random) (hc : dc.val = Deal.dealings g c.cover) (sr : dr.val ≤ 2 ^ 24) (sc : dc.val ≤ 2 ^ 24) :
    deal.deal geo i keys rid phase dr dc ⦃ out own =>
      Rows out.val (ofFn (Deal.sent g c (streams O me key (bytes rid.val) phase.val) me)) ∧
      IsOwn own c (streams O me key (bytes rid.val) phase.val) me ⦄ := by
  have := Wide.max
  have hf := h.valid.facts
  obtain ⟨sm, -, -, sd⟩ := h.dims
  unfold deal.deal deal.deal_loop1 deal.deal_loop2
  step with open_spec hX h i keys rid phase dr dc hi hk sr sc _ _ _ _ (with_capacity_val _) (with_capacity_val _) (with_capacity_val _) (with_capacity_val _) as ⟨ps, cs, pads, out, h1, h2, h3⟩
  generalize streams O me key (bytes rid.val) phase.val = st at h1 h2 h3 ⊢
  step as ⟨n, hn⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 n rfl as ⟨v, _, lv⟩
  let R (u : ℕ) (j : Fin g.M) := (Deal.randomPoly g st me u).eval (helperPt j)
  let C (u : ℕ) (j : Fin g.M) := (Deal.coverPoly g st me u).eval (helperPt j)
  let A (k : ℕ) (j : Fin g.M) : List Fq := if j ∉ Deal.seeded g me ∧ j ≠ me then (List.range k).map (R · j) else []
  let B (k : ℕ) (j : Fin g.M) : List Fq := A dr.val j ++ if j ∈ Deal.solved g me ∧ j ≠ me then (List.range k).map (C · j) else []
  have lA (k j) : (A k j).length ≤ k := by unfold A; split_ifs <;> simp
  have lB (k j) : (B k j).length ≤ dr.val + k := by have := lA dr.val j; unfold B; split_ifs <;> simp <;> omega
  let Pad (j : Fin g.M) (n : ℕ) := st me j (Deal.place .pad n)
  refine WP.spec_bind (index_loop _ (fun k (x : Cells X × Cells X × Lists × alloc.vec.Vec U32 × alloc.vec.Vec U32) =>
    (AllStand x.1 (· ∈ Deal.seeded g me) (fun j n => st me j (Deal.place .random n)) fun _ => k) ∧ Sending me Pad x.2.1 x.2.2.1 (A k) ∧
      Holds x.2.2.2.1.val ((List.range k).map (R · me)) ∧ x.2.2.2.2.val.length = g.D₀ + 1)
    (fun x : Cells X × Cells X × Lists × alloc.vec.Vec U32 × alloc.vec.Vec U32 =>
      Sending me Pad x.2.1 x.2.2.1 (A dr.val) ∧ Holds x.2.2.2.1.val ((List.range dr.val).map (R · me))) _ _ _ (by simp)
    ⟨⟨h1.1, fun j hj => h1.2 j fun e => h.valid.not_seeded me (e ▸ hj)⟩, by convert h3 using 1; funext j; simp [A], rfl,
      by simp at lv; simp; omega⟩ ?_ ?_) ?_
  · rintro u it it' ⟨ps, pads, out, own, v⟩ hu e ⟨g1, g2, g3, g4⟩
    simp only [deal.deal_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨n, hn⟩
    step with seeds_spec h i n hi (by omega) ps g1 v g4 as ⟨ps', v', f1, f2⟩
    step with fill_spec h i hi st u.val pads out own v' (fun b => by have := lA u.val b; omega) (by simp; omega) g2 g3 f2
      as ⟨pads', out', own', f3, f4⟩
    refine ⟨_, rfl, f1, ?_, by rwa [List.range_succ, List.map_append], by simpa [cycle_length me.pos] using f2.length⟩
    convert f3 using 1
    funext j
    simp only [more, A]
    split_ifs <;> simp [List.range_succ, R]
  · rintro it it' ⟨ps, pads, out, own, v⟩ e ⟨_, g2, g3, _⟩
    simp only [deal.deal_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, g2, g3⟩
  rintro ⟨ps, pads, out, own, v⟩ ⟨g2, g3⟩
  dsimp only at g2 g3
  simp only [Std.uncurry_apply_pair]
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 geo.m rfl as ⟨w, _, lw⟩
  refine WP.spec_bind (index_loop _ (fun k (x : Cells X × Cells X × Lists × alloc.vec.Vec U32 × alloc.vec.Vec U32) =>
    (AllStand x.1 (· ∉ Deal.solved g me) (fun j n => st me j (Deal.place .cover n)) fun _ => k) ∧ Sending me Pad x.2.1 x.2.2.1 (B k) ∧
      Holds x.2.2.2.1.val ((List.range k).map (C · me)) ∧ x.2.2.2.2.val.length = g.M)
    (fun x : Cells X × Cells X × Lists × alloc.vec.Vec U32 × alloc.vec.Vec U32 =>
      Sending me Pad x.2.1 x.2.2.1 (B dc.val) ∧ Holds x.2.2.2.1.val ((List.range dc.val).map (C · me))) _ _ _ (by simp)
    ⟨⟨h2.1, fun j hj => h2.2 j fun e => hj (e ▸ h.valid.solved me)⟩, by simpa [B] using g2, rfl,
      by simpa [sm] using lw⟩ ?_ ?_) ?_
  · rintro u it it' ⟨cs, pads, out, own, v⟩ hu e ⟨g1, g2, g3, g4⟩
    simp only [deal.deal_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with free_spec h i hi cs g1 v g4 as ⟨cs', v', f1, f2⟩
    step with solve_spec h i hi st u.val pads out own v' (fun b => by have := lB u.val b; omega) (by simp; omega) g2 g3 f2
      as ⟨pads', out', own', f3, f4⟩
    refine ⟨_, rfl, f1, ?_, by rwa [List.range_succ, List.map_append], by simpa using f2.length⟩
    convert f3 using 1
    funext j
    simp only [more, B, A]
    split_ifs <;> simp [List.range_succ, C, R]
  · rintro it it' ⟨cs, pads, out, own, v⟩ e ⟨_, g2, g3, _⟩
    simp only [deal.deal_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, g2, g3⟩
  rintro ⟨cs, pads, out, own', w⟩ ⟨f2, f3⟩
  dsimp only at f2 f3
  simp only [Std.uncurry_apply_pair, wipe_words, shows.wipe_whole, bind_tc_ok, WP.spec_ok]
  refine ⟨?_, hr ▸ g3, hc ▸ f3⟩
  convert f2.out using 2
  funext j
  simp only [Deal.sent, B, A, ← hr, ← hc]
  by_cases k : me = j
  · simp [k]
  · simp only [if_neg k, ne_eq, Ne.symm k, not_false_eq_true, and_true, ite_not]
    rfl
end Refine.GyreHelpedBatch
