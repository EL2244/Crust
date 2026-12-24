import Refine.NunatakCores.Proof.Batch.Safe.Turns
import Refine.NunatakCores.Proof.Batch.Deal.Dithers
/-! # The work after Join finds what it reads -/
noncomputable section
namespace Refine.NunatakCores.Prep.Sound
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan Wire Public Family)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Layout Slot Fresh Piece Origin)
open Common (Bytes)
open Refine.NunatakCores.Proof Refine.SeedEngine.Batch.Proof.Safe
variable {sh : key.Share} {y : State} {x a : Party} {p : Profile} {r : Roles}

/-! ## Duties that gifts leave open -/
theorem until_still (s : Still x a) {n : ℕ} (h : x.Until n) : a.Until n := by
  unfold Party.Until at *; rwa [s.2.2.2.1, s.2.2.2.2]
theorem enter_moved (s : Still x a) {w ring c} (h : x.MayEnter w ring c) : a.MayEnter w ring c := by
  unfold Party.MayEnter Party.Until at *; rwa [s.1, s.2.1, s.2.2.2.1, s.2.2.2.2]
theorem give_moved (s : Still x a) {w ring c} (h : x.MayGive w ring c) : a.MayGive w ring c := by
  unfold Party.MayGive Party.Until at *; rwa [s.1, s.2.2.2.1, s.2.2.2.2]
theorem hand_moved (s : Still x a) {w ring c} (h : x.MayHand w ring c) : a.MayHand w ring c := by
  unfold Party.MayHand Party.Until at *; rwa [s.1, s.2.2.2.1, s.2.2.2.2]
theorem enters_fine (h : Ok x) {n : ℕ} {w b : ℕ → ℕ} {l : List ℕ} (m : ∀ e < n, x.MayEnter (w e) .Bit l.length) :
    Fine (each n x fun a e => enter a (w e) (b e) l) (Next x) :=
  each_fine (fun _ a => Next x a) (.refl h) fun e he _ n => (enter_fine n.1 (enter_moved n.2.1 (m e he))).mono fun _ t => n.trans t.1
theorem may_input (h : Ok x) (d : x.done = 0) {w : Wire} {c : ℕ} (i : Input x.plan w x.me c) : x.MayEnter w.val .Bit c :=
  ⟨i.1.1, by rw [Knows, i.1.2.2]; simp, by rw [i.2, i.1.2.1]; exact ⟨le_rfl, h.until (by omega)⟩⟩
theorem may_given (h : Ok x) (d : x.done = 0) {w : Wire} {c : ℕ} (i : Given x.plan w .Bit c 0 (2 ^ x.me)) : x.MayEnter w.val .Bit c :=
  ⟨i.1.1, by rw [Knows, i.1.2.2]; simp, by rw [i.2, i.1.2.1]; exact h.until (by omega)⟩
theorem nats_bang {v : List Usize} {i : ℕ} (h : i < v.length) : ∃ w ∈ v, (nats v)[i]! = w.val := ⟨_, List.getElem_mem h, nats_at v i h⟩

/-! ## New items -/
theorem dealer_lt (hp : Row p) (hr : IsRoles p r) (s i : ℕ) : dealer p r s i < 32 := by
  refine getD_prop (P := (· < 32)) (by decide) (fun j m => ?_) _
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 m
  have := hr.lt u hu
  have := hp.n_le
  omega
theorem one_line (hp : Row p) : lines p = 1 → (chain p).D = p.f.val + 1 :=
  hp.onChain (P := fun _ f c => c.lines.length = 1 → c.D = f + 1) (by decide)
theorem deal_sure (h : Ok x) (d : x.done = 0) (hp : Row p) (hr : IsRoles p r) {side s n : ℕ} {F : Fresh} (M : Makes x.plan p r side s n F) :
    Fine (deal F x) (Next x) := by
  refine each_fine (fun _ a => Next x a) (.refl h) fun i hi a nx => ?_
  rw [← nx.2.1.1] at M
  have d' : a.done = 0 := nx.2.1.2.2.2.1.trans d
  have S := M.xi.2 i hi
  dsimp only
  rw [nats_at _ i hi]
  split
  · exact .pure nx
  rename_i ne
  obtain ⟨t, len⟩ := nx.1.sized.values _ _ S.1.1 fun e => ne (by rw [e]; rfl)
  have kn := nx.1.at.2.2.1 _ S.1.1.1 t
  rw [Knows, S.1.2.2, family] at kn
  have top := M.sizes.2.2.2
  refine Fine.mono ?_ fun _ t => nx.trans t
  split
  · rename_i lt
    obtain ⟨l1, l2⟩ := M.inputs.2 i lt
    rw [if_pos (M.inputs.1 ▸ lt), knowers, word_small (dealer_lt hp hr s i), Nat.testBit_two_pow, decide_eq_true_eq] at kn
    refine enters_fine nx.1 fun e he => ?_
    rw [show (lists F.inputs.val)[i]! = F.inputs.val[i].val by simp [lists, lt], List.length_map, len]
    obtain ⟨w, m, e'⟩ := nats_bang (v := F.inputs.val[i].val) (i := e) (by omega)
    exact e' ▸ may_input nx.1 d' (kn ▸ l2 w m)
  · rename_i ge
    have l1 := M.inputs.1
    have l2 := M.xi.1
    have one : lines p = 1 := by
      by_contra c
      rw [dealers, if_neg c] at l1; omega
    have ei : i = dealers p := by
      have := one_line hp one
      rw [dealers, if_pos one] at l1 ⊢; omega
    rw [if_neg (by omega), ei] at kn
    refine enters_fine nx.1 fun e he => ?_
    obtain ⟨w, m, e'⟩ := nats_bang (v := F.set.val) (i := e) (by rw [M.set.1, if_pos one, ← M.sizes.2.2.1]; omega)
    obtain ⟨w1, w2⟩ := M.set.2 w m
    rw [List.length_map, len, e']
    exact ⟨w1.1, by rw [Knows, w1.2.2]; exact kn, by rw [w2, w1.2.1]; exact nx.1.until (by omega)⟩
theorem fresh_makes {P o s L side F} (h : Lower P p o r s L) (hd : side < 2) (e : fresh L side = some F) : Makes P p r side s (tally o side false) F := by
  unfold fresh at e
  obtain rfl | rfl : side = 0 ∨ side = 1 := by omega
  · exact h.nonces.2 F e
  · exact h.blocks.2 F e
theorem given_may (h : Ok x) (d : x.done = 0) {o s L side} (l : Lower x.plan p o r s L) (hd : side < 2) {i : ℕ} (hi : i < (givenIn L side).length) :
    x.MayGive (givenIn L side)[i]! .Bit (tally o side true * placesIn p side s) := by
  obtain ⟨u, v, e, -, a2, -, b2⟩ := l.carried
  have key {w : Wire} {c k} (g : Given x.plan w .Bit c 0 k) : x.MayGive w.val .Bit c := ⟨g.1.1, g.2, by rw [g.1.2.1]; exact h.until (by omega)⟩
  rw [givenIn, e] at hi ⊢
  obtain rfl | rfl : side = 0 ∨ side = 1 := by omega
  · have hi' : i < u.length := by simpa [nats] using hi
    exact (nats_at u i hi').symm ▸ key (a2 i hi')
  · have hi' : i < v.length := by simpa [nats] using hi
    exact (nats_at v i hi').symm ▸ key (b2 _ (List.getElem_mem hi'))
/-- newItems changes the engine's state, and the carried bits of its side. -/
theorem items_sure (h : Mid sh y) (d : y.x.done = 0) {side : ℕ} (hd : side < 2)
    (c : ∀ s < sh.group.profile.slots.val, (y.carried (s, side)).length = (givenIn (slot y.layout s) side).length ∧
      ∀ v ∈ y.carried (s, side), v.length = tally y.order side true * placesIn sh.group.profile side s) :
    Fine (newItems sh.group.profile y side) fun a => ∃ x c, a.1 = { y with x := x, carried := c } ∧ Next y.x x ∧
      ∀ s side', side' ≠ side → c (s, side') = y.carried (s, side') := by
  have L := h.1.lays
  refine (each_fine (fun i (a : State × List Fq) => ∃ x c, a.1 = { y with x := x, carried := c } ∧ Next y.x x ∧
    ∀ s side', side' ≠ side ∨ i ≤ s → c (s, side') = y.carried (s, side')) ⟨_, _, rfl, .refl h.2, fun _ _ _ => rfl⟩ ?_).mono
    fun a ⟨x, c, e1, e2, e3⟩ => ⟨x, c, e1, e2, fun s t n => e3 s t (.inl n)⟩
  rintro s hs ⟨_, v⟩ ⟨x, c', rfl, nx, e⟩
  have lo := L.lower hs
  have key : ∀ a : Party × List Fq, Next y.x a.1 → Fine (each (givenIn (slot y.layout s) side).length a.1 fun x i =>
      give x (givenIn (slot y.layout s) side)[i]! .Bit (c' (s, side))[i]!.length (.k (c' (s, side))[i]!)) (Next y.x) := fun a na => by
    rw [e s side (.inr le_rfl)]
    refine each_fine (fun _ b => Next y.x b) na fun i hi b nb => ?_
    rw [(c s hs).2 _ (bang_mem ((c s hs).1 ▸ hi))]
    exact (give_fine nb.1 (give_moved nb.2.1 (given_may h.2 d lo hd hi)) ⟨_, rfl⟩).mono fun _ t => nb.trans t
  have up (z) (s' t) (n : t ≠ side ∨ s + 1 ≤ s') : Function.update c' (s, side) z (s', t) = y.carried (s', t) := by
    rw [Function.update_of_ne (by rintro ⟨⟩; omega)]
    exact e s' t (n.imp_right fun _ => by omega)
  dsimp only
  split
  · exact (Fine.pure (Q := fun a : Party × List Fq => Next y.x a.1) nx).bind fun a na => (key a na).bind fun b nb => .pure ⟨b, _, rfl, nb, up _⟩
  rename_i F eF
  have M := fresh_makes lo hd eF
  refine (deal_sure nx.1 (nx.2.1.2.2.2.1.trans d) L.row L.roles.1 (nx.2.1.1 ▸ M)).bind fun x' n' => ?_
  refine (mapM_fine (fun _ => True) fun w m => ?_).bind fun _ _ => (Fine.pure (Q := fun a : Party × List Fq => Next y.x a.1) (nx.trans n')).bind
    fun a na => (key a na).bind fun b nb => .pure ⟨b, _, rfl, nb, up _⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 m
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  exact points_fine n'.1 ((nx.trans n').2.1.1 ▸ M.xi.2 i hi)

/-! ## A signer's values -/
theorem dithers_sure (h : Mid sh y) (d : y.x.done = 0) {j : ℕ} (hj : y.rank = some j) :
    Fine (dithers sh.group.profile y j) fun y' => ∃ x u, y' = { y with x := x, own := u } ∧ Next y.x x ∧ u.length = y.own.length := by
  have L := h.1.lays
  obtain ⟨jt, js⟩ := h.1.rank j hj
  have me : signer y.layout.roles j = y.x.me := js.trans h.1.me.symm
  obtain ⟨-, s1, s2, s3, -⟩ := L.side (side := 0) (by omega)
  have old : ((y.own.zipIdx.filter fun a => !IsNew (sideOf y.order 0)[a.2 / 1280]!).map (·.1)).length = tally y.order 0 true * 1280 := by
    have e := h.1.lengths.2.2.2
    have := oldOf_length 1280 (sideOf y.order 0) y.own (attempts y.order) (by simp [s1]) e.ge
    rw [oldOf, ← e, List.take_length, List.take_of_length_le (by simp [s1]), s2, e] at this
    simp only [if_true, Nat.mul_one] at s1
    rw [← s1, ← s3, Nat.add_mul] at this
    omega
  unfold dithers
  refine (each_fine (fun _ a => Next y.x a) (.refl h.2) fun s hs a na => ?_).bind fun x nx => .need nx.1.ready ?_
  · refine Fine.mono (enters_fine (b := fun e => e) na.1 fun e he => enter_moved na.2.1 ?_) fun _ t => na.trans t
    obtain ⟨u, v, eu, a1, a2, -⟩ := (L.lower hs).carried
    have eg : givenIn (slot y.layout s) 0 = nats u := by rw [givenIn, eu]; rfl
    rw [eg] at he ⊢
    have lt : 3 * j + e < u.length := by
      split at he
      · omega
      · rename_i n
        split at a1
        · omega
        · exact absurd (by rw [List.length_eq_zero_iff.1 a1]; rfl) n
    have e3 : e < 3 := by split at he <;> omega
    have g := a2 _ lt
    rw [show (3 * j + e) / 3 = j by omega, me] at g
    rw [nats_at u _ lt, toSlot_length, old, Nat.mul_div_cancel _ (by omega)]
    exact may_given h.2 d g
  have nf := nx.trans (form_next nx.1)
  refine (each_fine (fun _ _ => True) trivial fun s hs all _ => ?_).bind fun new _ => .pure ⟨_, _, rfl, nf, by simp [placed]⟩
  split
  · exact .pure trivial
  rename_i F eF
  have M := (L.lower hs).nonces.2 F eF
  rw [← nx.2.1.1] at M
  refine (mapM_fine (fun _ => True) fun e he => ?_).bind fun _ _ => .pure trivial
  replace he := List.mem_range.1 he
  have lt : 3 * j + e < F.kept.val.length := by rw [M.kept.1, if_pos rfl]; omega
  obtain ⟨w, l, op, src⟩ := M.dithers rfl _ lt
  rw [show (3 * j + e) / 3 = j by omega, me, ← nx.2.1.2.1] at w src
  have d' : x.done = 0 := nx.2.1.2.2.2.1.trans d
  rw [nats_at _ _ lt]
  refine .need ⟨w.1, (form_formable nx.1 w.1.1 (by rw [op]; trivial) (w.2.1.trans d'.symm) ?_).2 (by rw [Knows, w.2.2]; simp)⟩ (.pure trivial)
  simp only [Formable, op, operands, coefficients, List.mem_map, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨(own_source nx.1 (src z hz)).2 d', fun _ => (own_source nx.1 (src z hz)).1⟩
theorem flatten_mapM {α β : Type} {f : α → Option (List β)} {c : ℕ} (hf : ∀ a v, f a = some v → v.length = c) {l : List α} {v : List (List β)}
    (h : l.mapM f = some v) : v.flatten.length = l.length * c := by
  induction l generalizing v with
  | nil => cases h; simp
  | cons x l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨u, eu, t, e, rfl⟩ := h
    rw [List.flatten_cons, List.length_append, ih e, hf x u eu, List.length_cons]; ring
theorem piece_sure (h : Mid sh y) (d : y.x.done = 0) {j side : ℕ} (hj : y.rank = some j) (hd : side < 2) (nx : Next y.x x) :
    Fine (piece sh sh.group.profile y j side x) fun a => Next y.x a.1 ∧ a.2.length = attempts y.order * if side = 0 then 1280 else 1536 := by
  have L := h.1.lays
  obtain ⟨jt, js⟩ := h.1.rank j hj
  have me : signer y.layout.roles j = y.x.me := js.trans h.1.me.symm
  unfold piece
  refine (Fine.draws (Q := fun v => v.length = attempts y.order * if side = 0 then 1280 else 1536) fun v e => ?_).bind fun v hv => ?_
  · obtain ⟨u, eu, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [flatten_mapM (fun _ _ t => (smalls_lt t).1) eu, List.length_range]
  refine each_fine (fun _ (a : Party × List ℕ) => Next y.x a.1 ∧ a.2.length = attempts y.order * if side = 0 then 1280 else 1536) ⟨nx, hv⟩
    fun s hs a ⟨na, la⟩ => ?_
  split
  · exact .pure ⟨na, la⟩
  rename_i M eM
  obtain ⟨m1, m2, -⟩ := (L.lower hs).masks.2 M eM
  have lt : j < M.pieces.val.length := m1 ▸ jt
  have pc : Pieced y.x.plan y.x.me (width sh.group.profile (2 * side)) (lanes sh.group.profile y.order side s)
      (if side = 0 then M.pieces.val[j]!.1 else M.pieces.val[j]!.2) := by
    rw [bang lt, ← me]
    obtain rfl | rfl : side = 0 ∨ side = 1 := by omega
    exacts [(m2 j lt).1, (m2 j lt).2]
  generalize (if side = 0 then M.pieces.val[j]!.1 else M.pieces.val[j]!.2) = z at pc
  refine (enters_fine (b := fun e => e) na.1 fun e he => enter_moved na.2.1 ?_).bind fun b nb => ?_
  · obtain ⟨w, m, e'⟩ := nats_bang he
    have len : (toSlot sh.group.profile (size sh.group.profile side) s (v.map (entered (width sh.group.profile (2 * side) /
        2 ^ twos (width sh.group.profile (2 * side)))))).length = lanes sh.group.profile y.order side s := by
      obtain ⟨b1, -, b2, -⟩ := L.row.block_eq
      rw [toSlot_length, List.length_map, hv, lanes, placesIn]
      congr 1
      unfold size
      split
      · omega
      · rw [← b1, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by omega)]
    rw [e', len]
    exact may_input h.2 d (pc.inputs.2 w m)
  have n' := na.trans nb
  refine (mapM_fine (fun _ => True) fun w m => ?_).bind fun _ _ => .pure ⟨n', by rw [fromSlot_length, la]⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 m
  exact known_fine n'.1 (by rw [n'.2.1.1, n'.2.1.2.1]; exact pc.random.2 u hu)
theorem residues_sure (h : Mid sh y) (d : y.x.done = 0) :
    Fine (residueTags sh sh.group.profile y) fun y' => ∃ x, y' = { y with x := x } ∧ Next y.x x := by
  refine (each_fine (fun _ a => Next y.x a) (.refl h.2) fun v hv a na => ?_).bind fun x nx => .pure ⟨x, rfl, nx⟩
  split
  swap
  · exact .pure na
  have lt : v < y.layout.tags.val.length := h.1.lays.tags.1 ▸ hv
  obtain ⟨⟨a1, a2, a3, a4, -⟩, -⟩ := (h.1.lays.tags.2 v lt).1
  refine (hand_fine na.1 (hand_moved na.2.1 ?_)).mono fun _ t => na.trans t
  rw [bang lt]
  exact ⟨a1, a3, a4, h.2.until (by omega), by rw [a2]; trivial⟩

end Refine.NunatakCores.Prep.Sound
