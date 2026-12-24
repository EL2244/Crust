import Gyre.Party.Proof.HonestFrames
import Gyre.Party.Proof.Formats
/-! # An honest batch: a round of sums -/
noncomputable section
namespace Gyre.Party
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {O : Oracles} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop}
  {dec : ℕ → ℕ → List (ℕ × List Fq) → Option (List (ℕ × List Fq))} {assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes}
  {K : Cast}

theorem request_all (hK : K.Fine O) (a : Bytes) : request (a ++ K.all.bytes) a.length K.L K.B.f = some K.all := by
  have few := hK.few
  have h1 : parties (a ++ K.all.bytes) a.length K.L = some K.L := by
    rw [Request.bytes, ← List.append_assoc]
    exact parties_putParties _ _ (l := K.L) (by omega) hK.rise fun x hx => ⟨(hK.range x hx).1, by have := (hK.range x hx).2.1; omega, hx⟩
  have h2 : parties (a ++ K.all.bytes) (a.length + 1 + K.L.length) (upTo K.L.length) = some (upTo K.L.length) := by
    have := parties_putParties (a ++ putParties K.L) [] (within := upTo K.L.length) (l := upTo K.L.length) (by simp [upTo]; omega)
      (List.pairwise_lt_range' ..) fun x hx => ⟨(mem_upTo.1 hx).1, by have := (mem_upTo.1 hx).2; omega, hx⟩
    rwa [List.append_nil, List.append_assoc, List.length_append, length_putParties, ← add_assoc] at this
  have := hK.many
  simp only [request, h1, h2, Option.bind_eq_bind, Option.bind_some]
  rw [if_pos]; rfl
  simp [Request.bytes, Cast.all, length_putParties, upTo]; omega
theorem length_all : K.all.bytes.length = 2 + 2 * K.L.length := by simp [Request.bytes, Cast.all, length_putParties, upTo]; omega
theorem handle_run {y : Member} {r : Run} (h : y.phase = .running r) (hv : r.vote = .none) (me kind b) :
    y.handle O H E Ends me kind b = y.run O E Ends me r kind b := by
  unfold Member.handle; rw [h]; split <;> simp_all
/-- One new message to a member that stands at a node. -/
theorem arrive_run {i V P locked shown k ap} {y : Member} (a : K.At O i V P locked shown k ap y) (hk : k < 2 ^ 32 - 2) (kind : Fin 256)
    {body : Bytes} (hb : body.length < 2 ^ 32 - 1) {Q : Bytes → Member → Prop} (h : ∀ z n, K.At O i V P locked shown k ap z → z.last = true →
      ∃ rep w, z.run O E Ends (some (K.id O i n)) (K.run O i V P locked shown) kind.val body = .ok (rep, w) ∧
        Q rep { w with seen := w.seen + 1 }) :
    ∃ rep w, y.step O H E Ends (some (K.me i)) (framed k (kind :: body)) = (.ok rep, w) ∧ Q rep w := by
  obtain rfl := a.seen
  refine step_one hk hb fun calls => ?_
  rw [handle_run (y := { y with calls, last := true }) a.phase rfl]
  have := h { y with calls, last := true } calls ⟨{ a.toIs with }, rfl, a.approved, a.stored, a.phase⟩ rfl
  rwa [Cast.id, ← a.hedge] at this
theorem xor_comm' (a b : Bytes) : xor a b = xor b a := by
  unfold xor; rw [List.zipWith_comm]; congr 1; funext x y; exact Fin.ext (congrArg (· % 256) (Nat.xor_comm ..))
theorem Cast.Fine.points (hK : K.Fine O) {G : List ℕ} (h : G.Sublist K.L) : Points G :=
  points_of_le (hK.nodup.sublist h) fun a ha => by have := (hK.range a (h.subset ha)).2.1; omega
theorem weights_eval {G : List ℕ} (hG : Points G) {P : Fq[X]} (deg : P.natDegree < G.length) (x : ℕ) :
    (G.map fun i : ℕ => weight G x i * P.eval (i : Fq)).sum = P.eval (x : Fq) := by
  have d : P.degree < (G.toFinset.card : ℕ) := by
    rw [List.toFinset_card_of_nodup hG.1]; exact degree_le_natDegree.trans_lt (by exact_mod_cast deg)
  conv_rhs => rw [Lagrange.eq_interpolate hG.injOn d, Lagrange.interpolate_apply, eval_finsetSum]
  rw [← List.sum_toFinset _ hG.1]
  exact Finset.sum_congr rfl fun i _ => by rw [weight_basis hG.1, eval_mul, eval_C, mul_comm]
theorem pads_cancel {G : List ℕ} (nd : G.Nodup) (pad : ℕ → ℕ → Fq) (h : ∀ i ∈ G, ∀ l ∈ G, i ≠ l → pad i l = pad l i) :
    (G.map fun i => ((G.erase i).map fun l => if i < l then pad i l else -pad i l).sum).sum = 0 := by
  let g (i l : ℕ) : Fq := if l = i then 0 else if i < l then pad i l else -pad i l
  have e : (G.map fun i => ((G.erase i).map fun l => if i < l then pad i l else -pad i l).sum).sum =
      ∑ i ∈ G.toFinset, ∑ l ∈ G.toFinset, g i l := by
    rw [← List.sum_toFinset _ nd]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← List.sum_toFinset _ (nd.erase i), ← Finset.sum_erase (f := g i) (a := i) G.toFinset (by simp [g])]
    refine Finset.sum_congr (by ext l; simp [nd.mem_erase_iff]) fun l hl => ?_
    simp [g, Finset.ne_of_mem_erase hl]
  have n : ∑ i ∈ G.toFinset, ∑ l ∈ G.toFinset, g i l = -∑ i ∈ G.toFinset, ∑ l ∈ G.toFinset, g i l := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun l hl => ?_
    rcases lt_trichotomy i l with c | rfl | c
    · simp [g, c, c.ne, c.ne', c.not_gt, h i (by simpa using hi) l (by simpa using hl) c.ne]
    · simp [g]
    · simp [g, c, c.ne, c.ne', c.not_gt, h i (by simpa using hi) l (by simpa using hl) c.ne']
  rw [e]
  have two : (2 : Fq) ≠ 0 := by decide
  have : (2 : Fq) * ∑ i ∈ G.toFinset, ∑ l ∈ G.toFinset, g i l = 0 := by linear_combination n
  exact (mul_eq_zero.1 this).resolve_left two
/-- A place in the pieces of a rising list. -/
theorem getD_pieces (keep : ℕ → Prop) [DecidablePred keep] (size : ℕ → ℕ) (F : ℕ → ℕ → Fq) {l : List ℕ} (rise : l.Pairwise (· < ·))
    {b c : ℕ} (hb : b ∈ l) (hk : keep b) (hc : c < size b) :
    (l.flatMap fun a => if keep a then (List.range (size a)).map (F a) else []).getD
      (((l.filter fun a => a < b ∧ keep a).map size).sum + c) 0 = F b c := by
  induction l with
  | nil => simp at hb
  | cons a l ih =>
    rw [List.pairwise_cons] at rise
    rcases List.mem_cons.1 hb with rfl | hb
    · have : (l.filter fun a => a < b ∧ keep a) = [] := List.filter_eq_nil_iff.2 fun x hx => by simp [(rise.1 x hx).not_gt]
      rw [List.filter_cons_of_neg (by simp), this]
      simp [hk, hc, List.getD_eq_getElem?_getD, List.getElem?_append_left]
    · have := ih rise.2 hb
      by_cases ka : keep a
      · rw [List.flatMap_cons, List.filter_cons_of_pos (by simp [ka, rise.1 b hb]), if_pos ka, List.map_cons, List.sum_cons,
          List.getD_append_right _ _ _ _ (by simp; omega)]
        simpa [add_assoc] using this
      · rw [List.flatMap_cons, List.filter_cons_of_neg (by simp [ka]), if_neg ka, List.nil_append, this]
theorem length_pieces (keep : ℕ → Prop) [DecidablePred keep] (size : ℕ → ℕ) (F : ℕ → ℕ → Fq) {l : List ℕ} (h : ∀ a ∈ l, a < 256) :
    (l.flatMap fun a => if keep a then (List.range (size a)).map (F a) else []).length =
      ((l.filter fun a => a < 256 ∧ keep a).map size).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have := ih fun x hx => h x (by simp [hx])
    by_cases ka : keep a <;> simp [ka, h a, this, -List.length_flatMap]
/-- The pad between two members, and the part of member `i` at place `c` of block `b`. -/
def Cast.pad (O : Oracles) (K : Cast) (V : Bytes) (b c i l : ℕ) : Fq :=
  O.pads (xor (O.padHalf (K.key O i l) K.B.sid i l) (O.padHalf (K.key O l i) K.B.sid l i)) K.B.sid (min i l) (max i l)
    (O.digest 18 (V ++ putParties (K.all.group K.B.f b))) b c
def Cast.part (O : Oracles) (K : Cast) (V : Bytes) (v : List Two) (i b c : ℕ) : Fq :=
  let G := K.all.group K.B.f b
  weight G 0 i * (v.map (pt i)).getD ((b - 1) * v.length / K.L.length + c) 0 +
    ((G.erase i).map fun l => if i < l then K.pad O V b c i l else -K.pad O V b c i l).sum
def Cast.vals (O : Oracles) (K : Cast) (V : Bytes) (v : List Two) (i : ℕ) : List Fq := (upTo K.L.length).flatMap fun b =>
  if i ∈ K.all.group K.B.f b then (List.range (b * v.length / K.L.length - (b - 1) * v.length / K.L.length)).map (K.part O V v i b) else []
theorem group_all (hK : K.Fine O) (b : ℕ) : (K.all.group K.B.f b).Sublist K.L ∧ (K.all.group K.B.f b).length = 2 * K.B.f + 1 :=
  ⟨group_sublist .., group_length (by have := hK.many; simp [Cast.all]; omega) b⟩
theorem got_at {i l : ℕ} (hl : l ∈ K.L) (ne : l ≠ i) : (K.got O i).getD (K.L.idxOf l) [] = K.key O l i := by
  have := List.idxOf_lt_length_of_mem hl
  simp [Cast.got, List.getD_eq_getElem?_getD, this, ne]
theorem parts_eq (hK : K.Fine O) {i : ℕ} {y : Member} (hy : K.Is O i y) (V P locked shown) (v : List Two) :
    y.parts O (K.run O i V P locked shown) (v.map (pt i)) K.all = 2 :: pack (K.vals O V v i) := by
  simp only [Member.parts, Cast.vals, Cast.run, hy.me, hy.batch, Member.made, hy.seed, List.length_map]
  congr 2
  refine List.flatMap_congr fun b _ => ?_
  split_ifs
  · refine List.map_congr_left fun c _ => congrArg _ (congrArg _ (List.map_congr_left fun l hl => ?_))
    have := ((hK.nodup.sublist (group_all hK b).1).mem_erase_iff).1 hl
    rw [got_at ((group_all hK b).1.subset this.2) this.1]; rfl
  · rfl
theorem part_sum (hK : K.Fine O) (V : Bytes) {v : List Two} (low : ∀ a ∈ v, a.1.natDegree ≤ 2 * K.B.f) (b c : ℕ) :
    ((K.all.group K.B.f b).map fun i => K.part O V v i b c).sum = (v.map (pt 0)).getD ((b - 1) * v.length / K.L.length + c) 0 := by
  obtain ⟨h1, h2⟩ := group_all hK b
  simp only [Cast.part, List.sum_map_add]
  rw [pads_cancel (hK.nodup.sublist h1) _ fun i _ l _ _ => by rw [Cast.pad, Cast.pad, xor_comm', min_comm, max_comm], add_zero]
  generalize (b - 1) * v.length / K.L.length + c = n
  rcases lt_or_ge n v.length with h | h
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some, Option.getD_some]
    exact weights_eval (hK.points h1) (by have := low _ (List.getElem_mem h); omega) 0
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
theorem length_vals (hK : K.Fine O) (V : Bytes) (v : List Two) (i : ℕ) : (K.vals O V v i).length ≤ 128 * v.length := by
  have := List.sum_le_card_nsmul ((upTo K.L.length).map fun b => (if i ∈ K.all.group K.B.f b then
      (List.range (b * v.length / K.L.length - (b - 1) * v.length / K.L.length)).map (K.part O V v i b) else []).length) v.length fun x hx => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    have : b * v.length / K.L.length ≤ v.length := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (mem_upTo.1 hb).2)
    split_ifs
    · rw [List.length_map, List.length_range]; exact (Nat.sub_le ..).trans this
    · simp
  rw [Cast.vals, List.length_flatMap]
  refine this.trans ?_
  simp only [List.length_map, upTo, List.length_range', smul_eq_mul]
  exact Nat.mul_le_mul_right _ hK.few
theorem present_all {d : Lead} (hc : K.Calm d) (h : K.Caught d) : d.present = K.L ∧ d.steady = K.L := by
  have : d.present = K.L := by
    rw [Lead.present, hc.members]
    exact List.filter_eq_self.2 fun i hi => by simp [-List.getD_eq_getElem?_getD, hc.lied, hc.away, h i hi]
  exact ⟨this, by simp [Lead.steady, this, -List.getD_eq_getElem?_getD, hc.silent]⟩
theorem object_none (d : Lead) {a : Answers} (h : ∀ x ∈ a, x.2.head? ≠ some 11) : d.object O a = d := by
  unfold Lead.object
  rw [List.filter_eq_nil_iff.2 fun x hx => by simpa using h x hx]
  split_ifs <;> rfl
/-- The coordinator adds all parts and announces the clear values. -/
theorem parts_all (hK : K.Fine O) {d : Lead} (hc : K.Calm d) (h : K.Caught d) (V : Bytes) {v : List Two}
    (low : ∀ a ∈ v, a.1.natDegree ≤ 2 * K.B.f) (hs : d.sums = v.map fun _ => 0) (hr : d.request = K.all) (k : List Fq → Plan Fq) :
    d.parts O k (K.L.map fun i => (i, 2 :: pack (K.vals O V v i))) = { d with sums := v.map (pt 0) }.announce O k := by
  have few := hK.few; have many := hK.many
  have n : d.sums.length = v.length := by simp [hs]
  have blocks : K.all.blocks = upTo K.L.length := rfl
  have len (i) := length_pieces (i ∈ K.all.group K.B.f ·) (fun b => b * v.length / K.L.length - (b - 1) * v.length / K.L.length)
    (K.part O V v i) (l := upTo K.L.length) fun a ha => by have := (mem_upTo.1 ha).2; omega
  have un (i) : unpack (2 :: pack (K.vals O V v i)) 1 (K.vals O V v i).length = some (K.vals O V v i) := by
    simpa using unpack_pack [2] [] (K.vals O V v i)
  unfold Lead.parts
  simp only [n, hc.members, hc.batch, hr, blocks, List.filterMap_map, List.filter_map, Function.comp_def, ← len]
  simp only [← Cast.vals.eq_def, List.head?_cons, List.length_cons, pack_length, add_comm 1, and_self, if_true, un, reduceCtorEq,
    false_and, decide_false, List.filter_false, List.map_nil, Option.map_some, List.filterMap_eq_map', List.map_map, Function.comp_def]
  have obj : Lead.object O (d.name []) (K.L.map fun i => (i, 2 :: pack (K.vals O V v i))) = d := object_none _ (by simp)
  have nob : ∀ s, ¬ ({ d with sums := s } : Lead).Objected := fun s e => e.2 hc.objections
  have pres : ∀ s, ({ d with sums := s } : Lead).present = K.L ∧ ({ d with sums := s } : Lead).steady = K.L := fun _ => present_all { hc with } h
  have whole : ∀ b, ∀ i ∈ K.all.group K.B.f b, i ∈ K.L := fun b i hi => (group_all hK b).1.subset hi
  simp only [obj, List.map_id']
  rw [if_neg (by simp), if_neg (by rw [(pres _).1, (pres _).2, hc.task, hc.batch]; omega), if_neg (nob _),
    if_pos (List.filter_eq_nil_iff.2 fun b _ => by simpa using whole b)]
  congr 2
  · exact hc.batch
  · exact hc.members
  rw [hr, blocks]
  refine List.ext_getElem (by simp [n]) fun j h1 h2 => ?_
  have hj : j < v.length := by simpa using h2
  have hm : 0 < K.L.length := by omega
  have one : ((upTo K.L.length).filter fun b => (∀ i ∈ K.all.group K.B.f b, i ∈ K.L) ∧ (b - 1) * v.length / K.L.length ≤ j ∧
      j < b * v.length / K.L.length) = [blockOf v.length K.L.length j] := by
    refine eq_of_rises ((List.pairwise_lt_range' ..).filter _) (List.pairwise_singleton ..) fun b => ?_
    rw [List.mem_filter, List.mem_singleton, decide_eq_true_iff, ← mem_places]
    exact ⟨fun ⟨hb, _, e⟩ => ((mem_places_iff hb).1 e).2.symm,
      fun e => e ▸ ⟨blockOf_mem hm hj, whole _, (mem_places_iff (blockOf_mem hm hj)).2 ⟨hj, rfl⟩⟩⟩
  obtain ⟨lo, hi⟩ := mem_places.1 ((mem_places_iff (blockOf_mem hm hj)).2 ⟨hj, rfl⟩)
  simp only [List.getElem_mapIdx, hs, List.getElem_map, zero_add, one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hb := blockOf_mem hm hj
  generalize blockOf v.length K.L.length j = b at *
  have fil : (K.L.filter fun i => decide (i ∈ K.all.group K.B.f b)) = K.all.group K.B.f b :=
    eq_of_rises (hK.rise.filter _) (hK.rise.sublist (group_all hK b).1) fun x => by simpa using whole b x
  rw [List.filter_map, List.map_map]
  simp only [Function.comp_def]
  rw [fil]
  refine (congrArg List.sum (List.map_congr_left fun i hi' => getD_pieces (i ∈ K.all.group K.B.f ·)
    (fun b => b * v.length / K.L.length - (b - 1) * v.length / K.L.length) (K.part O V v i) (List.pairwise_lt_range' ..) hb hi'
    (by omega))).trans ?_
  rw [part_sum hK V low, Nat.add_sub_cancel' lo]
  simp [List.getD_eq_getElem?_getD, hj]
/-- The parts of all groups add up to the clear values, and all move on. -/
theorem sum_step (hK : K.Fine O) {c : Lead} {xs : ℕ → Member} {V V' : Bytes} {v : List Two} {k : List Fq → Plan Two} {N : Plan Two} {ap}
    (h : K.Ready O H E Ends c xs V (.sum v k) false 0 ap) (low : ∀ a ∈ v, a.1.natDegree ≤ 2 * K.B.f) (hv : v.length ≤ 2 ^ 24)
    (hl : c.log.length < 2 ^ 20) (hN : Then O (O.view V 3 (pack (v.map (pt 0)))) (k (v.map (pt 0))) V' N)
    (kind : (∃ u g, N = .sum u g) ∨ ∃ g, N = .echo g) :
    ∃ c' xs', round O H E Ends dec assemble K.me c xs = (.next, c', xs') ∧ K.Ready O H E Ends c' xs' V' N false 0 ap ∧
      c'.log.length = c.log.length + 1 ∧ c'.set = c.set ∧ c'.tried = c.tried := by
  have few := hK.few
  choose! rep y hs he using h.arrive
  have hrep : ∀ i ∈ K.L, (y i).stored.elim (rep i) (·.2) = 2 :: pack (K.vals O V v i) := fun i hi => by
    obtain ⟨e, a⟩ := he i hi
    rw [a.stored, Option.elim_none, e]; exact parts_eq hK a.toIs ..
  obtain ⟨d, ys, hd, hy, e⟩ := round_calm (dec := dec) (assemble := assemble) hK h.calm (by have := h.long; omega) h.thin h.clean
    (by simp [h.mode]) (by simp [h.lock]) rep y hs fun i hi => ⟨2, _, hrep i hi, plain (by decide), by
      have := length_vals hK V v i; rw [pack_length, packedLen]; omega⟩
  rw [List.map_congr_left fun i hi => congrArg (i, ·) (hrep i hi)] at e
  obtain ⟨s1, s2⟩ := h.sums v k rfl
  have m : d.mode = .running := by rw [hd.eq]; exact h.mode
  have p : d.plan = .sum (v.map Prod.snd) fun o => (k o).map Prod.snd := by rw [hd.eq]; exact h.plan
  have w : d.view = V := by rw [hd.eq]; exact h.view
  generalize ho : v.map (pt 0) = o at *
  let c' := ({ d with sums := o, view := V' }.round (N.map Prod.snd))
  have pres := present_all hd.calm hd.caught
  have req : c'.request = K.all := by simp only [c', Lead.round, Cast.all]; congr 1; exact pres.2; exact congrArg (upTo ·.length) hd.calm.members
  have ann : dispatch H E O Ends dec assemble d (K.L.map fun i => (i, 2 :: pack (K.vals O V v i))) =
      c'.send (3 :: pack o ++ K.all.bytes) [] .running := by
    unfold dispatch
    simp only [m, p]
    rw [parts_all hK hd.calm hd.caught V low (by rw [hd.eq]; exact s1) (by rw [hd.eq]; exact s2), ho, ← req]
    unfold Lead.announce
    rcases hN with ⟨e1, rfl⟩ | ⟨f, e1, rfl, rfl⟩
    · rcases kind with ⟨u, g, rfl⟩ | ⟨g, rfl⟩ <;> simp only [e1, w, Plan.map] <;> rfl
    · simp only [e1, w, Plan.map]
      rcases kind with ⟨u, g, e2⟩ | ⟨g, e2⟩ <;> simp only [c', e2, Plan.map] <;> rfl
  have calm : K.Calm c' := { hd.calm with }
  rw [ann] at e
  refine ⟨_, ys, e, ⟨{ calm with }, rfl, rfl, rfl, by rw [← h.lock]; show d.locked = _; rw [hd.eq], by rw [← h.count]; show d.shown = _; rw [hd.eq],
    by have := h.long; simp [Lead.send, c', Lead.round, hd.len]; omega,
    Thin.send (c := c') (hd.thin h.thin) _ (by rw [List.length_append, List.length_cons, pack_length, length_all, packedLen, ← ho, List.length_map]; omega)
      (by simp) (by simp), fun i hi => hy i hi ▸ (he i hi).2.stored, fun u g e' => ⟨by simp [Lead.send, c', Lead.round, e', Plan.map, Function.comp_def], req⟩,
    fun i hi => ?_⟩, by simp [Lead.send, c', Lead.round, hd.len], by show d.set = _; rw [hd.eq], by show d.tried = _; rw [hd.eq]⟩
  obtain ⟨-, a⟩ := he i hi
  have lo : o.length = v.length := by simp [← ho]
  have len : c'.log.length = c.log.length := hd.len
  rw [delivery_send calm hd.caught _ _ _ hi, hy i hi, len, show (c'.send (3 :: pack o ++ K.all.bytes) [] .running).2.log.length =
    c.log.length + 1 by simp [Lead.send, len], List.getD_nil, List.append_nil]
  refine arrive_run a (by omega) 3 (body := pack o ++ K.all.bytes)
    (by rw [List.length_append, pack_length, length_all, packedLen]; omega) fun z n a hz => ?_
  have u : unpack (pack o ++ K.all.bytes) 0 v.length = some o := by simpa [lo] using unpack_pack [] K.all.bytes o
  have r : request (pack o ++ K.all.bytes) (packedLen v.length) K.L z.batch.f = some K.all := by
    have := request_all hK (pack o); rwa [pack_length, lo, ← a.batch] at this
  have en := entered (E := E) (Ends := Ends) (id := K.id O i n) hK a.toIs a.approved a.stored hz
    V' ((Plan.sum v k).map (pt i)) (N.map (pt i)) false 0 (by rcases kind with ⟨u, g, rfl⟩ | ⟨g, rfl⟩ <;> simp [shownOn, Plan.map]) K.all (fun _ _ _ => rfl)
    (by rcases kind with ⟨u, g, rfl⟩ | ⟨g, rfl⟩ <;> simp [Plan.map]) (by rcases kind with ⟨u, g, rfl⟩ | ⟨g, rfl⟩ <;> simp [Plan.map])
  rw [show shownOn (N.map (pt i)) false 0 = 0 by rcases kind with ⟨u, g, rfl⟩ | ⟨g, rfl⟩ <;> rfl, a.seen] at en
  refine ⟨_, _, ?_, en⟩
  simp only [Member.run, Cast.run, Plan.map]
  rcases hN with ⟨e1, rfl⟩ | ⟨f, e1, rfl, rfl⟩ <;> simp [e1, Plan.map, Member.enter, u, r] <;> rfl
end Gyre.Party
