import Refine.Rime.Proof.Gated.Forms
import Refine.Rime.Proof.Keygen
/-! # gate.rs and transcript.rs: the locks of round 4 -/
noncomputable section
namespace Rime.Tie.Gated
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Keygen
open Rime.Encoding hiding bytes_length bytes_inj
open Common hiding fixed
open BoundSessions (unlock dealers fourLength openingOf)
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {p : Description (G φ κ)}
attribute [-simp] above_length

/-! ## Dealers and locks -/
section
omit X
theorem deals_iff {G : Setting} (h1 : 1 ≤ G.t) (h : G.t ≤ G.n) (j : Party G) : dealtBy j = [] ↔ G.t ≤ j.val := by
  rw [List.eq_nil_iff_forall_not_mem]
  refine ⟨fun a => not_lt.1 fun c => ?_, fun a C hC => ?_⟩
  · obtain ⟨C, c1, c2, c3⟩ := Finset.exists_subsuperset_card_eq (s := Finset.Iio j) (t := Finset.univ.erase j) (n := G.t - 1)
      (fun k hk => Finset.mem_erase.2 ⟨(Finset.mem_Iio.1 hk).ne, Finset.mem_univ _⟩) (by simp; omega) (by simp; omega)
    exact a ⟨C, c3⟩ ((mem_dealtBy ..).2 ((dealer_iff ..).2 ⟨fun m => (Finset.mem_erase.1 (c2 m)).1 rfl, fun k hk => c1 (Finset.mem_Iio.2 hk)⟩))
  · have := Finset.card_le_card (s := Finset.Iio j) fun k hk => ((dealer_iff C j).1 ((mem_dealtBy ..).1 hC)).2 k (Finset.mem_Iio.1 hk)
    rw [C.2, Fin.card_Iio] at this; omega
theorem dealers_eq {G : Setting} (h1 : 1 ≤ G.t) (h : G.t ≤ G.n) (i : Party G) : dealers i = (below i).take G.t := by
  conv_lhs => rw [dealers, ← List.take_append_drop G.t (below i), List.filter_append]
  rw [List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.append_nil] <;> intro j hj <;>
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj <;> simp only [List.length_take, List.length_drop] at hk <;>
    simp only [List.getElem_take, List.getElem_drop, ne_eq, deals_iff h1 h, decide_eq_true_eq, rising_below i _ _] <;> omega
theorem xor_past {n : ℕ} (a b c : B n) : xor (xor a b) c = xor (xor a c) b :=
  funext fun _ => Fin.ext (by simp only [xor, Nat.xor_assoc, Nat.xor_comm (b _).val])
theorem unlock_concat (x k : Seed) (l : List Seed) : unlock x (l ++ [k]) = xor (unlock x l) k := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (congrArg (xor · a) ih).trans (xor_past ..)
/-- An opening, which may be empty, under the locks in l. -/
def under (o : Option Seed) (l : List Seed) : Bytes := o.elim [] fun x => (unlock x l).bytes
theorem under_le (o l) : (under o l).length ≤ 48 := by cases o <;> simp [under]
theorem under_succ (o) (l : List Seed) {k : ℕ} (hk : k < l.length) : under o (l.take (k + 1)) = xorBytes (under o (l.take k)) l[k].bytes := by
  cases o
  · rfl
  · simp only [under, Option.elim_some, List.take_succ_eq_append_getElem hk, unlock_concat, bytes_xor]
theorem strings_length (l : List Seed) : (strings l).length = 48 * l.length := by
  simp [strings, List.length_flatMap, Function.comp_def, mul_comm]
theorem strings_get (l : List Seed) {k : ℕ} (hk : k < l.length) : ((strings l).drop (48 * k)).take 48 = l[k].bytes := by
  rw [strings, drop_flatMap, List.drop_eq_getElem_cons hk, List.flatMap_cons, List.take_left' (by simp)]
theorem strings_inj {l l' : List Seed} (h : strings l = strings l') : l = l' := by
  have := congrArg (chunks 48) h
  rwa [strings, strings, chunks_flatMap (by decide), chunks_flatMap (by decide)] at this
variable {row : params.Row} (hr : IsRow row ρ)
include hr
theorem deals (j : Party (G φ κ)) : dealtBy j = [] ↔ ρ.t ≤ j.val := have := hr.sizes; deals_iff (by show 1 ≤ ρ.t; omega) this.2.1 j
theorem dealers_take (i : Party (G φ κ)) : dealers i = (below i).take ρ.t := have := hr.sizes; dealers_eq (by show 1 ≤ ρ.t; omega) this.2.1 i
theorem wire_four [Gates] (j : Party (G φ κ)) : wireLen 4 j = 48 * fourLength j := by
  rw [wireLen, listedLen, entryLen, sigLen, gateLen, fourLength, dealers_take hr, if_neg (show ¬ Bare 4 by simp [Bare, Gates.on]), min_one]
  simp [mul_add, min_comm]
theorem four_le (j : Party (G φ κ)) : fourLength j ≤ 5 := by
  have := hr.sizes; have : j.val < ρ.n := j.2
  rw [fourLength, dealers_take hr, List.length_take, below_length]; split <;> omega
end

variable (hX : Computes φ O)
section
variable (links : Slice U8) (view : Array U8 64#usize) {l : List Dig} (h : bytes links.val = digs l) (hl : l.length ≤ 5)
include hX h hl
theorem pair_gate_spec (m : Usize) (hm : m.val < l.length) :
    gate.pair_gate links m view ⦃ r => bytes r.val = (lockAt O l[m.val] (dig view)).bytes ⦄ := by
  unfold gate.pair_gate
  have := usize_big; have : links.length = 64 * l.length := (length_of h).trans (digs_length _)
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_short "open" "rime/keygen/open" _ (by decide) (by decide) (by decide)) fun f hf => ?_
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨s, hs, _⟩
  have e : bytes s.val = l[m.val].bytes := by
    rw [hs, List.slice, bytes_take, bytes_drop, h, hc, hb, ha, Nat.add_sub_cancel_left, digs_get _ hm]
  refine spec_bind (part_short hf _ e (by simp) (by simp)) fun f hf => ?_
  refine spec_bind (part_short hf _ (dig_slice _) (by simp) (by simp)) fun f hf => ?_
  exact secret_frame hX hf.1 _
theorem add_locks_spec (x : Slice U8) {o} (hx : bytes x.val = under o []) :
    gate.add_gates links view x ⦃ r => bytes r.val = under o (l.map (lockAt O · (dig view))) ⦄ := by
  unfold gate.add_gates gate.add_gates_loop
  have : links.val.length = 64 * l.length := (length_of h).trans (digs_length _)
  step as ⟨n, hn⟩
  refine list_loop stepsSize l.length _ (fun k (y : Slice U8) => bytes y.val = under o ((l.map (lockAt O · (dig view))).take k)) _ _ _ _
    (by simp at hn ⊢; omega) hx ?_ ?_
  · intro c it it' y k hk e1 e' hy
    obtain rfl : k = c.val := by simpa using e1.symm
    unfold gate.add_gates_loop.body
    simp only [e', bind_tc_ok, Keygen.whole]
    refine spec_bind (pair_gate_spec hX links view h hl c hk) fun w hw => ?_
    refine spec_bind (xor_spec _ _ (by have := under_le o ((l.map (lockAt O · (dig view))).take c.val); simp [length_of hy]; omega)) fun z hz => ?_
    exact (spec_ok _).2 ⟨_, rfl, by rw [under_succ _ _ (by simpa using hk), hz, hy, to_slice_val, hw, List.getElem_map]⟩
  · intro it it' y e' hy
    unfold gate.add_gates_loop.body
    simp only [e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hy⟩
theorem list_gates_spec (c : Usize) (hc : c.val ≤ l.length) :
    gate.list_gates links c view ⦃ r => bytes r.val = strings ((l.take c.val).map (lockAt O · (dig view))) ⦄ := by
  unfold gate.list_gates gate.list_gates_loop
  refine spec_mono (grow_loop stepsSize (fun x : alloc.vec.Vec U8 => bytes x.val) (l.take c.val) (fun d => (lockAt O d (dig view)).bytes)
    _ _ _ _ (by simp; omega) ?_ ?_) fun r h => by rw [strings, List.flatMap_map]; simpa using h
  · intro m it it' x k hk e1 e' hx
    obtain rfl : k = m.val := by simpa using e1.symm
    unfold gate.list_gates_loop.body
    simp only [e', bind_tc_ok, Keygen.whole]
    refine spec_bind (pair_gate_spec hX links view h hl m (by simp at hk; omega)) fun w hw => ?_
    rw [← List.flatMap_map, flatMap_bytes_length] at hx
    simp at hx
    exact spec_bind (extend_bytes rfl ((congrArg bytes (to_slice_val w)).trans hw) (by simp; omega)) fun u hu =>
      (spec_ok _).2 ⟨_, rfl, by rw [hu, List.getElem_take]⟩
  · intro it it' x e'
    unfold gate.list_gates_loop.body
    simp [e']
end
include hX in
theorem fourth_spec [Gates] {i s a draw rs} (h : Core O p i s a draw rs) {vw₂ vw₃ : Dig} (hv : ∃ x y, a.run.views.val.map dig = [x, y, vw₂, vw₃])
    {ps : Party (G φ κ) → Dig} (hu : bytes a.upper_links.val = digs ((above i).map ps)) (hl : bytes a.lower_links.val = digs ((below i).map ps)) :
    keygen.KeyGen.fourth a ⦃ m a' => bytes m.val = strings (lockedAt O i rs vw₂ vw₃ ps) ∧ a' = { a with mine := m } ⦄ := by
  obtain ⟨x, y, hv⟩ := hv
  have := small h.desc.row i i
  have ge : keygen.KeyGen.gated_entry a ⦃ r => bytes r.val = strings (lockedAt O i rs vw₂ vw₃ ps) ⦄ := by
    unfold keygen.KeyGen.gated_entry
    refine spec_bind (opening_spec hX h (by rw [hv]; rfl)) fun w hw => spec_bind (views_spec 3#usize (by rw [hv]; rfl)) fun v hv' => ?_
    simp only [row_eq, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (add_locks_spec hX _ v (deref_bytes hu) (by simp; omega) _ (o := openingAt O i rs vw₂)
      (hw.trans (by cases openingAt O i rs vw₂ <;> rfl))) fun z hz => spec_bind (dealers_below_spec h.desc.row h.party) fun c hc => ?_
    rw [Gates.on, if_pos rfl] at hc
    refine spec_bind (list_gates_spec hX _ v (deref_bytes hl) (by simp; omega) c (by simp; omega)) fun u hu' => ?_
    refine spec_mono (join_bytes (x := under _ _) (by rw [deref_val, vec_mk_val]; exact hz) (deref_bytes hu') (by
      have := under_le (openingAt O i rs vw₂) (((above i).map ps).map (lockAt O · (dig v)))
      rw [strings_length, List.length_map, List.length_take]; omega)) fun r hr => ?_
    rw [hr, hv', lockedAt, dealers_take h.desc.row, strings, strings, List.flatMap_append, List.map_map, ← List.map_take, List.map_map, hc,
      show (below i).take (min i.val ρ.t) = (below i).take ρ.t by
        rw [min_comm, ← List.take_take, List.take_of_length_le (l := below i) (by simp)]]
    cases openingAt O i rs vw₂ <;> simp [under, Function.comp_def]
  unfold keygen.KeyGen.fourth
  simp only [row_eq, bind_tc_ok, h.desc.row.bound, Gates.on, if_true]
  refine spec_bind ge fun r hr => ?_
  simp only [vec_clone, bind_tc_ok, spec_ok]
  exact ⟨hr, rfl⟩

/-! ## The openings under the listed locks -/
section
variable {row : params.Row} (hr : IsRow row ρ) (l : Slice transcript.Listed) {e : Party (G φ κ) → List Seed}
  (hl : l.val.map (bytes ·.entry.val) = (parties _).map fun j => strings (e j)) (he : ∀ j, (e j).length = fourLength j)
include hr hl he
omit he in
theorem entry_at' (j : Party (G φ κ)) : ∃ h : j.val < l.val.length, bytes l.val[j.val].entry.val = strings (e j) := by
  have h0 : l.val.length = (parties (G φ κ)).length := by simpa using congrArg List.length hl
  have hj : j.val < (parties (G φ κ)).length := by rw [parties_len]; exact j.2
  exact ⟨h0 ▸ hj, (map_get hl (h0 ▸ hj) hj).trans (by rw [party_get])⟩
theorem listed_gate_spec {a b : U16} {m j : Party (G φ κ)} (ha : IsParty a m) (hb : IsParty b j) (lt : j < m) (hj : j.val < ρ.t) :
    transcript.listed_gate row l a b ⦃ r => bytes r.val = ((e m).getD ((if dealtBy m = [] then 0 else 1) + (dealers m).idxOf j) 0).bytes ⦄ := by
  unfold transcript.listed_gate gate.GATE
  have := usize_big; have := small hr m m; have ha' : a.val = m.val + 1 := ha; have hb' : b.val = j.val + 1 := hb
  have lt' : j.val < m.val := lt
  obtain ⟨hm, em⟩ := entry_at' hr l hl m
  have hd : j.val < (dealers m).length := by rw [dealers_take hr]; simp; omega
  have ix : (dealers m).idxOf j = j.val := by
    have : (dealers m)[j.val] = j := Fin.ext (by simp only [dealers_take hr, List.getElem_take, rising_below m _ _])
    conv_lhs => rw [← this]
    exact ((below_nodup m).filter _).idxOf_getElem _ hd
  have e0 : (core.convert.num.FromUsizeBool.from (decide (a ≤ row.t))).val = if dealtBy m = [] then 0 else 1 := by
    have := hr.t
    by_cases c : a ≤ row.t
    · rw [decide_eq_true c, if_neg ((deals hr m).not.2 (by scalar_tac))]; rfl
    · rw [decide_eq_false c, if_pos ((deals hr m).2 (by scalar_tac))]; rfl
  have hk : (if dealtBy m = [] then 0 else 1) + j.val < (e m).length := by rw [he, fourLength]; omega
  have len := (length_of em).trans (strings_length _)
  have := four_le hr m; have := he m
  simp only [lift, bind_tc_ok]
  generalize core.convert.num.FromUsizeBool.from _ = z at e0
  rw [ix, ← e0]
  rw [← e0] at hk
  have : z.val ≤ 1 := by rw [e0]; split <;> omega
  have : (core.convert.num.FromUsizeU16.from a).val = m.val + 1 := by simpa using ha'
  have : (core.convert.num.FromUsizeU16.from b).val = j.val + 1 := by simpa using hb'
  step as ⟨x1, h1⟩
  step as ⟨x2, h2⟩
  step as ⟨x3, h3⟩
  step as ⟨x4, h4⟩
  step as ⟨y, hy⟩
  step as ⟨x5, h5⟩
  have ey : y = l.val[m.val] := by rw [hy]; congr 1; simp at h4; omega
  have e3 : x3.val = 48 * (z.val + j.val) := by simp at h1 h2 h3; omega
  have ly : y.entry.val.length = 48 * (e m).length := by rw [ey]; exact len
  have e5 : x5.val = 48 * (z.val + j.val) + 48 := by rw [h5, e3]
  step as ⟨r, hr', _⟩
  rw [hr', List.slice, bytes_take, bytes_drop, ey, em, h5, e3, List.getD_eq_getElem _ _ hk, ← strings_get _ hk]; simp
theorem opening_of_spec {b : U16} {j : Party (G φ κ)} (hb : IsParty b j) :
    transcript.opening_of row l b ⦃ r => bytes r.entry.val = eb (φ := φ) (κ := κ) (.four (openingOf e j)) ⦄ := by
  unfold transcript.opening_of gate.GATE transcript.remove_gates transcript.remove_gates_loop
  have := usize_big; have := small hr j j; have hb' : b.val = j.val + 1 := hb; have := hr.n
  obtain ⟨hm, em⟩ := entry_at' hr l hl j
  have e0 : (core.convert.num.FromU16Bool.from (decide (b ≤ row.t))).val = if dealtBy j = [] then 0 else 1 := by
    have := hr.t
    by_cases c : b ≤ row.t
    · rw [decide_eq_true c, if_neg ((deals hr j).not.2 (by scalar_tac))]; rfl
    · rw [decide_eq_false c, if_pos ((deals hr j).2 (by scalar_tac))]; rfl
  have len := (length_of em).trans (strings_length _)
  have f4 : (if dealtBy j = [] then 0 else 1) ≤ (e j).length := by rw [he, fourLength]; omega
  have z1 : (if dealtBy j = [] then 0 else 1) ≤ 1 := by split <;> omega
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  generalize core.convert.num.FromU16Bool.from _ = z at e0
  step as ⟨x1, h1⟩
  step as ⟨y, hy⟩
  step as ⟨x2, h2⟩
  have ey : y = l.val[j.val] := by rw [hy]; congr 1; simp at h1; omega
  have e2 : x2.val = 48 * z.val := by simpa using h2
  step as ⟨s, hs, _⟩
  step as ⟨v, hv⟩
  step as ⟨n, hn⟩
  have : z.val * n.val ≤ 6 := by rw [hn]; nlinarith
  step as ⟨w, hw⟩
  step as ⟨c, hc⟩
  set o : Option Seed := if dealtBy j = [] then none else some ((e j).headD 0) with ho
  set ks := (above j).map fun m => (e m).getD ((if dealtBy m = [] then 0 else 1) + (dealers m).idxOf j) 0 with hks
  have start : bytes v.slice.val = under o [] := by
    show bytes v.val = _
    rw [hv, hs, List.slice, List.drop_zero, Nat.sub_zero, bytes_take, ey, em, e2, e0, ho]
    split
    · simp [under]
    · rename_i d
      rw [if_neg d] at f4
      have := strings_get (e j) f4
      rw [under, Option.elim_some, show (e j).headD 0 = (e j)[0] by simp [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_eq_getElem f4]]
      exact this
  refine spec_bind (span_loop steps16 _ (fun k (x : Slice U8) => bytes x.val = under o (ks.take (k - c.val)))
    (fun x => bytes x.val = under o ks) _ _ _ (by simpa using start) ?_ ?_) fun r h => (spec_ok _).2 ?_
  · intro a it it' x a1 a2 e' hx
    have d : ¬ dealtBy j = [] := fun d => by rw [if_pos d] at e0; rw [hw, e0] at a2; omega
    rw [if_neg d] at e0
    have hk : a.val - c.val < (above j).length := by rw [hw, e0] at a2; omega
    unfold transcript.remove_gates_loop.body
    simp only [e', bind_tc_ok]
    refine spec_bind (listed_gate_spec hr l hl he (m := (above j)[a.val - c.val]) (by rw [IsParty, above_val]; omega) hb
      ((mem_above ..).1 (List.getElem_mem hk)) (not_le.1 ((deals hr j).not.1 d))) fun g hg => ?_
    refine spec_bind (xor_spec _ _ (by have := under_le o (ks.take (a.val - c.val)); rw [length_of hx, length_of hg, length_B]; omega)) fun u hu => ?_
    exact (spec_ok _).2 (.inl ⟨_, rfl, by
      rw [show a.val + 1 - c.val = a.val - c.val + 1 by omega, under_succ _ _ (by simpa [hks] using hk), hu, hx, hg]; simp [hks]⟩)
  · intro it it' x e' hx
    unfold transcript.remove_gates_loop.body
    simp only [e', bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    by_cases d : dealtBy j = []
    · rw [hx, ho, if_pos d]; rfl
    · rw [if_neg d] at e0
      rwa [List.take_of_length_le (by rw [hks, List.length_map, hw, e0]; omega)] at hx
  · rw [vec_mk_val, h, ho, openingOf]; split <;> rfl
theorem openings_spec : transcript.openings row l ⦃ r => AreListed r.val fun j => .four (openingOf e j) ⦄ := by
  unfold transcript.openings transcript.openings_loop
  have := hr.sizes; have := usize_big
  have h0 : l.val.length = (parties (G φ κ)).length := by simpa using congrArg List.length hl
  refine spec_mono (push_loop stepsSize (fun x : alloc.vec.Vec transcript.Listed => x.val.map (bytes ·.entry.val)) (parties (G φ κ))
    (fun j => eb (φ := φ) (κ := κ) (.four (openingOf e j))) _ _ _ _ (by simp [h0]) ?_ ?_) fun r h => ⟨by simpa using h, fun j => ?_⟩
  · intro a it it' x k hk e1 e' hx
    obtain rfl : k = a.val := by simpa using e1.symm
    unfold transcript.openings_loop.body
    simp only [e', bind_tc_ok, lift]
    have hk' : a.val < ρ.n := hk.trans_eq parties_len
    have := cast16 a (by omega)
    step as ⟨b, hb⟩
    refine spec_bind (opening_of_spec hr l hl he (party_at a b hk (by omega))) fun z hz => ?_
    simp at hx
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by simp [ho, hz]⟩
  · intro it it' x e'
    unfold transcript.openings_loop.body
    simp [e']
  · simp only [openingOf, Shaped]; split <;> simp [*]
end
end Rime.Tie.Gated
