import Aggregate.Circuit.Proof.Fidelity.PathClimb
import Aggregate.Circuit.Proof.Fidelity.PathIndex
import Aggregate.Circuit.Proof.Fidelity.Transcript
import Aggregate.Circuit.Proof.Fidelity.VerifierAux

open Finset hiding val
open Classical

namespace Aggregate.Iop.Fidelity.Top

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.InnerGame

section Any
variable {K R : Type} [Field K] [Field R] [Algebra K R] {X : Model K R} {lb : R → ℕ → R} {σ : ℕ → K}

theorem wd_up (L : Laws X lb) {a l s : ℕ} (ha : a < 2 ^ l) (h : s + l ≤ 64) :
    X.wd (2 ^ s * a) = ∑ i ∈ range l, (if a.testBit i then 1 else 0) * X.wd (2 ^ (s + i)) := by
  have hl : 2 ^ s * a < 2 ^ (s + l) := by rw [pow_add]; gcongr
  rw [wd_bits L hl h, sum_range_add, sum_eq_zero fun i hi => ?_, zero_add]
  · exact sum_congr rfl fun i _ => by simp [Nat.testBit_two_pow_mul]
  · have := mem_range.1 hi
    simp [Nat.testBit_two_pow_mul, Nat.not_le.2 this]

theorem mask_parts {m a b e rc sc : ℕ} (ha : a < 2 ^ rc) (he : e < 2 ^ sc) (h13 : rc + sc ≤ 13)
    (h : m &&& (2 ^ (rc + sc) - 1 + (2 ^ 9 - 1) * 2 ^ 16) = (a ^^^ 2 ^ 16 * b) ^^^ 2 ^ rc * e) :
    m % 2 ^ (rc + sc) = a + 2 ^ rc * e ∧ m / 2 ^ 16 % 512 = b := by
  have h1 : a + 2 ^ rc * e < 2 ^ (rc + sc) := join_lt ha he
  have h2 : 2 ^ (rc + sc) ≤ 2 ^ 13 := Nat.pow_le_pow_right (by norm_num) h13
  have h3 : 0 < 2 ^ (rc + sc) := by positivity
  have hm := congrArg (· % 2 ^ 16) h
  have hd := congrArg (· / 2 ^ 16) h
  simp only [Nat.and_mod_two_pow, Nat.xor_mod_two_pow, Nat.and_div_two_pow, Nat.xor_div_two_pow] at hm hd
  rw [show (2 ^ (rc + sc) - 1 + (2 ^ 9 - 1) * 2 ^ 16) % 2 ^ 16 = 2 ^ (rc + sc) - 1 by omega,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega)), Nat.mul_mod_right,
    Nat.xor_zero, Nat.mod_eq_of_lt (by omega : a < 2 ^ 16),
    Nat.mod_eq_of_lt (by omega : 2 ^ rc * e < 2 ^ 16), xor_eq_add ha (Nat.mul_mod_right _ _)] at hm
  rw [show (2 ^ (rc + sc) - 1 + (2 ^ 9 - 1) * 2 ^ 16) / 2 ^ 16 = 2 ^ 9 - 1 by omega,
    Nat.and_two_pow_sub_one_eq_mod, Nat.div_eq_of_lt (by omega : a < 2 ^ 16),
    Nat.div_eq_of_lt (by omega : 2 ^ rc * e < 2 ^ 16), Nat.mul_div_cancel_left _ (by positivity),
    Nat.zero_xor, Nat.xor_zero] at hd
  exact ⟨hm, hd⟩

theorem index_parts {c f j m x e : ℕ} (hf : f ≤ c) (hc : c ≤ 13) (hx : x < 2 ^ (13 - c + 9))
    (h1 : m % 2 ^ (13 - c + (c - f)) = x % 2 ^ (13 - c) + 2 ^ (13 - c) * e)
    (h2 : m / 2 ^ 16 % 512 = x / 2 ^ (13 - c)) :
    index c (queryAt f j m) = x + 2 ^ (13 - c + 9) * (e + 2 ^ (c - f) * j) := by
  have e13 : 13 - f = 13 - c + (c - f) := by omega
  have hr : x % 2 ^ (13 - c) < 2 ^ (13 - c) := Nat.mod_lt _ (by positivity)
  have hy : j <<< (13 - f) ||| m % 2 ^ (13 - f) =
      x % 2 ^ (13 - c) + 2 ^ (13 - c) * (e + 2 ^ (c - f) * j) := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by positivity)), e13, h1, Nat.shiftLeft_eq, pow_add]
    ring
  have hk : (x / 2 ^ (13 - c)) <<< (13 - c) ||| x % 2 ^ (13 - c) = x := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt hr, Nat.shiftLeft_eq, Nat.div_add_mod']
  simp only [index, queryAt, hy, Nat.shiftRight_eq_div_pow, h2, (join_index hr).1, (join_index hr).2]
  rw [Nat.or_assoc, hk, ← Nat.shiftLeft_add_eq_or_of_lt (by rwa [add_comm]), Nat.shiftLeft_eq,
    add_comm 9]
  ring

theorem spells_bitForms (h1 : σ (stmt 0) = 1) (j f : ℕ) : Spells σ (bitForms X.O j f) f j := by
  refine ⟨by simp [bitForms], fun i hi => ?_⟩
  rw [evs_getElem (by simpa [bitForms] using hi)]
  simp only [bitForms, List.getElem_map, List.getElem_range]
  split_ifs
  · rw [ev_const h1, X.one, map_one]
  · rfl

theorem comb_parts (L : Laws X lb) {b : List (Lc R)} {rc sc x e : ℕ} (h13 : rc + sc ≤ 13)
    (hx : x < 2 ^ (rc + 9)) (he : e < 2 ^ sc) (h : Spells σ b (rc + 9 + sc) (x + 2 ^ (rc + 9) * e)) :
    comb X σ b ((List.range rc).map (2 ^ ·) ++ (List.range 9).map (fun i => 2 ^ (16 + i)) ++
      (List.range sc).map fun t => 2 ^ (rc + t)) =
      algebraMap K R (X.wd ((x % 2 ^ rc ^^^ 2 ^ 16 * (x / 2 ^ rc)) ^^^ 2 ^ rc * e)) := by
  have ha : x % 2 ^ rc < 2 ^ rc := Nat.mod_lt _ (by positivity)
  have hb : x / 2 ^ rc < 2 ^ 9 := by rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm]; exact hx
  have h1 : x % 2 ^ rc + 2 ^ rc * e < 2 ^ (rc + sc) := join_lt ha he
  have h2 : 2 ^ (rc + sc) ≤ 2 ^ 13 := Nat.pow_le_pow_right (by norm_num) h13
  have u : x % 2 ^ rc < 2 ^ 64 := by omega
  have v : 2 ^ 16 * (x / 2 ^ rc) < 2 ^ 64 := by omega
  rw [L.wdXor _ (Nat.xor_lt_two_pow u v) _ (by omega), L.wdXor _ u _ v, wd_bits L ha (by omega),
    wd_up L hb (by omega), wd_up L he (by omega), comb_eq L, h.1, sum_range_add, sum_range_add]
  simp only [map_add, map_sum, map_mul]
  have t : ∀ i, (x + 2 ^ (rc + 9) * e).testBit i = if i < rc + 9 then x.testBit i else e.testBit (i - (rc + 9)) :=
    fun i => by rw [add_comm x, Nat.testBit_two_pow_mul_add _ hx]
  congr 1
  congr 1
  all_goals refine sum_congr rfl fun i hi => ?_
  all_goals have := mem_range.1 hi
  all_goals rw [h.2 _ (by omega)]
  all_goals beta_reduce
  all_goals rw [t]
  · rw [if_pos (show i < rc + 9 by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, this, Nat.testBit_mod_two_pow, apply_ite (algebraMap K R)]
  · rw [if_pos (show rc + i < rc + 9 by omega), List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by simp)]
    simp [this, Nat.testBit_div_two_pow, add_comm i, apply_ite (algebraMap K R)]
  · rw [if_neg (show ¬ rc + 9 + i < rc + 9 by omega), List.getD_append_right _ _ _ _ (by simp)]
    simp [this, apply_ite (algebraMap K R)]

variable (X σ) in
def QueryAt (salt : ℕ → Lc R) (p : Top.Pins) (cap : List (List (Lc R))) (f j : ℕ) (w : Lc R)
    (o : Opn R) : Prop :=
  (o.tree = 0 ∧ o.row.length = p.lw0 + p.lw1 ∧ ∀ a ∈ o.row, IsWord σ a) ∧
    ∀ m, Holds X σ w m → f ≤ p.capLog → p.capLog ≤ 13 → p.lnc = 9 → p.steps.sum = 13 - p.capLog + 9 →
      j < 2 ^ f → cap.length = 2 ^ p.capLog →
      (o.read σ).x = index p.capLog (queryAt f j m) ∧
      Opens X (fun l => vk σ (salt l)) (X.wd p.innerTag) p.dl p.dn p.steps (cap.map (List.map (vk σ)))
        (o.read σ).x (o.read σ).row (o.read σ).kids

theorem spec_query (L : Laws X lb) (salt : ℕ → Lc R) (p : Top.Pins) (cap : List (List (Lc R)))
    (f j : ℕ) (w : Lc R) : Spec X σ (query X.O salt p cap f j w) (QueryAt X σ salt p cap f j w) := by
  refine (spec_climbPath hashes L _ _ _ _ _ _).bind fun path => ?_
  refine (spec_selectCap L _ _).bind fun cb => ?_
  refine (spec_and L _ _).bind fun cut => ?_
  refine (spec_combK _ _).bind fun cmb => ?_
  refine (spec_eqK _ _).bind fun _ => Spec.pure ?_
  rintro h1 heq ⟨-, hc⟩ ⟨m', k, hm', hk, hcut⟩ ⟨s, hs, e, he, hcb, hcur⟩ ⟨hl, hw, x, hx, hb, hp⟩
  refine ⟨⟨rfl, hl, hw⟩, fun m hm hf h13 h9 hsum hj hcap => ?_⟩
  obtain rfl : m' = m := hm'.eq L hm.1 hm.2
  have hj' : j * 2 ^ (p.capLog - f) + 2 ^ (p.capLog - f) ≤ 2 ^ p.capLog := by
    calc _ = (j + 1) * 2 ^ (p.capLog - f) := by ring
      _ ≤ 2 ^ f * 2 ^ (p.capLog - f) := by gcongr; omega
      _ = _ := by rw [← pow_add]; congr 1; omega
  obtain rfl : p.capLog - f = s := by
    rw [List.length_take, List.length_drop, hcap, min_eq_left (by omega)] at hs
    exact Nat.pow_right_injective le_rfl hs
  have e13 : 13 - f = 13 - p.capLog + (p.capLog - f) := by omega
  have hp13 : 2 ^ (13 - f) ≤ 2 ^ 13 := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [h9] at hk hc
  obtain rfl := hk.eq L (by omega) (ev_const h1 _)
  have hall := Spells.append hb hx hcb
  rw [hsum] at hall hx
  rw [comb_parts L (by omega) hx he hall] at hc
  have ha : x % 2 ^ (13 - p.capLog) < 2 ^ (13 - p.capLog) := Nat.mod_lt _ (by positivity)
  have hN := hcut.eq L ?_ (heq.trans hc)
  · rw [e13] at hN
    obtain ⟨q1, q2⟩ := mask_parts ha he (by omega) hN
    have hall' := Spells.append hall (join_lt hx he) (spells_bitForms (X := X) h1 j f)
    have hX : spelled σ (path.bits ++ cb ++ bitForms X.O j f) =
        x + 2 ^ (13 - p.capLog + 9) * (e + 2 ^ (p.capLog - f) * j) := by
      rw [spelled_eq _ _ _ (join_lt (join_lt hx he) hj) hall', pow_add _ _ (p.capLog - f)]; ring
    refine ⟨hX.trans (index_parts hf h13 hx q1 q2).symm, ?_⟩
    have := (path_claims hashes L).opens _ salt _ p.dl p.dn p.steps path cap x
      (e + 2 ^ (p.capLog - f) * j) hp (by rwa [hsum]) (by rw [hcap, mul_comm]; omega) fun i hi => by
        rw [hcur i hi]; congr 1
        simp [List.getD_eq_getElem?_getD, he, add_comm, mul_comm]
    rw [vk_eq (ev_const h1 _), hsum, ← hX] at this
    exact this
  · have hb : x / 2 ^ (13 - p.capLog) < 2 ^ 9 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm]; exact hx
    have := join_lt ha he
    rw [← e13] at this
    exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (by omega) (by omega)) (by omega)

end Any

open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {lb : R → ℕ → R}
  {σ : ℕ → K} {p : Top.Pins} {c : Ran.Class} {Z : Statement}

def drawAt {t c : ℕ} (wd : Query t c → Fin (2 ^ 64)) (f j : ℕ) : ℕ :=
  if h : f < c + 1 ∧ j < (if t.testBit f then 2 ^ f else 0) then wd ⟨⟨f, h.1⟩, ⟨j, h.2⟩⟩ else 0

theorem flatMap_filter {α β : Type} (P : α → Bool) (A : α → ℕ → β) (n : α → ℕ) (l : List α) :
    (l.flatMap fun f => (List.range (if P f then n f else 0)).map (A f)) =
      ((l.filter P).map fun f => (List.range (n f)).map (A f)).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : P a <;> simp [h, ih]

theorem queryList_eq (wd : Query p.queries p.capLog → Fin (2 ^ 64)) :
    queryList p.queries p.capLog wd = ((families p).map fun f =>
      (List.range (2 ^ f)).map fun j => queryAt f j (drawAt wd f j)).flatten := by
  rw [families, ← flatMap_filter, ← List.map_coe_finRange_eq_range, ← List.map_reverse,
    List.flatMap_map, queryList]
  congr 1; funext f
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  exact List.map_congr_left fun y _ => by simp only [Function.comp, drawAt, dif_pos (And.intro f.2 y.2)]

theorem fits_queries (F : Z.Fits) (A : Agree p c Z) : p.capLog ≤ 13 ∧
    ((families p).map (2 ^ ·)).sum = p.queries ∧ p.lw0 + p.lw1 = 202 + np Z.pins.n := by
  obtain ⟨h1, h2, h3, -, h4, h5, -⟩ := A.front
  have := F.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rw [families, h4, h5, h1, h2, h3]
  rcases this with h | h | h <;> rw [h] <;> decide

theorem sizes_zero (Z : Statement) : (Ran.sizes Z)[0]? = some (Z.pins.capLog,
    List.replicate ((22 - Z.pins.capLog) % 2) 1 ++ List.replicate ((22 - Z.pins.capLog) / 2) 2,
    202 + np Z.pins.n) := by
  simp only [Ran.sizes, trees, List.cons_append, List.map_cons, List.getElem?_cons_zero]

theorem all_queries {salt : ℕ → Lc R} {cap ws : List (List (Lc R))} {rs : List (List (Opn R))}
    {wd : Query p.queries p.capLog → Fin (2 ^ 64)} (h13 : p.capLog ≤ 13) (h9 : p.lnc = 9)
    (hst : p.steps.sum = 13 - p.capLog + 9) (hcap : cap.length = 2 ^ p.capLog) (d : Drawn X σ p ws wd)
    (h : List.Forall₂ (fun x => List.Forall₂ (fun q => QueryAt X σ salt p cap x.1 q.2 q.1) x.2.zipIdx)
      ((families p).zip ws) rs) :
    List.Forall₂ (fun pos (o : Opn R) => (o.read σ).x = index p.capLog pos ∧
      Opens X (fun l => vk σ (salt l)) (X.wd p.innerTag) p.dl p.dn p.steps (cap.map (List.map (vk σ)))
        (o.read σ).x (o.read σ).row (o.read σ).kids) (queryList p.queries p.capLog wd) rs.flatten := by
  obtain ⟨d1, d2⟩ := d
  have hl : (families p).length = ws.length := by simpa using (congrArg List.length d1).symm
  rw [queryList_eq, ← List.map_fst_zip (l₂ := ws) hl.le, List.map_map]
  refine List.rel_flatten (List.forall₂_map_left_iff.2 ?_)
  refine ((List.forall₂_and_left (p := (· ∈ (families p).zip ws)) _ _).2 ⟨fun x hx => hx, h⟩).imp ?_
  rintro x r ⟨hx, h⟩
  have hf := List.mem_filter.1 (List.of_mem_zip hx).1
  have hf1 : x.1 < p.capLog + 1 := by simpa using hf.1
  have hx2 : x.2.length = 2 ^ x.1 := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < ws.length := by simp at hi; omega
    have := congrArg (·[i]?) d1
    simpa [hi', hl ▸ hi'] using this
  rw [Function.comp, ← hx2, List.range_eq_range', ← List.zipIdx_map_snd, List.map_map]
  refine List.forall₂_map_left_iff.2 ?_
  refine ((List.forall₂_and_left (p := (· ∈ x.2.zipIdx)) _ _).2 ⟨fun x hx => hx, h⟩).imp ?_
  rintro q o ⟨hq, h⟩
  have hq' := List.mem_zipIdx_iff_getElem?.1 hq
  have hj : q.2 < 2 ^ x.1 := hx2 ▸ (List.getElem?_eq_some_iff.1 hq').1
  have hb : x.1 < p.capLog + 1 ∧ q.2 < if p.queries.testBit x.1 then 2 ^ x.1 else 0 :=
    ⟨hf1, by rwa [if_pos hf.2]⟩
  have := d2 x hx q.2 hj ⟨⟨x.1, hb.1⟩, ⟨q.2, hb.2⟩⟩ rfl rfl
  rw [List.getD_eq_getElem?_getD, hq', Option.getD_some] at this
  exact h.2 _ (by rwa [drawAt, dif_pos hb]) (Nat.le_of_lt_succ hf1) h13 h9 hst hj hcap

theorem entries_com {com : List (Lc R)} {n : ℕ} (h : com.length = 1 + 7 * n) :
    Ran.entries 0 ((com.map (vk σ)).drop 1) = (digestsOf n (com.drop 1)).map (List.map (vk σ)) := by
  simp [Ran.entries, digestsOf, h, List.map_take, List.map_drop]

theorem spec_openings (L : Laws X lb) (salt : ℕ → Lc R) (cap ws : List (List (Lc R))) :
    Spec X σ (openings X.O salt p cap ws) fun r => ∃ rs : List (List (Opn R)), r = rs.flatten ∧
      List.Forall₂ (fun x => List.Forall₂ (fun q => QueryAt X σ salt p cap x.1 q.2 q.1) x.2.zipIdx)
        ((families p).zip ws) rs := by
  have h (x : ℕ × List (Lc R)) := spec_each (X := X) (σ := σ)
    (fun q : Lc R × ℕ => query X.O salt p cap x.1 q.2 q.1) (fun q => QueryAt X σ salt p cap x.1 q.2 q.1)
    x.2.zipIdx fun q _ => spec_query L salt p cap x.1 q.2 q.1
  unfold openings
  exact (spec_seq _ _ _ fun x _ => h x).bind fun rs => Spec.pure fun _ h => ⟨rs, rfl, h⟩

theorem steps_sum {n : ℕ} (h : n ≤ 13) :
    (List.replicate ((22 - n) / 2) 2 ++ List.replicate ((22 - n) % 2) 1).sum = 13 - n + 9 := by
  simp; omega

theorem openingsOk (T : Tied X φ lb) (F : Z.Fits) (A : Agree p c Z) : OpeningsOk X σ p c Z := by
  intro salt com ws
  obtain ⟨h13, hsum, hlw⟩ := fits_queries F A
  obtain ⟨-, -, hc, h9, -, -, hst⟩ := A.front
  obtain ⟨t1, t2, t3, t4, -⟩ := A.trees
  refine (spec_openings T.laws salt _ ws).mono ?_
  rintro _ - ⟨rs, rfl, h⟩ hcom
  have first : ∀ o ∈ rs.flatten, o.tree = 0 ∧ o.row.length = p.lw0 + p.lw1 ∧ ∀ a ∈ o.row, IsWord σ a :=
    fun o ho => by
      obtain ⟨r, hr, ho⟩ := List.mem_flatten.1 ho
      exact forall_right (P := fun r : List (Opn R) => ∀ o ∈ r,
        o.tree = 0 ∧ o.row.length = p.lw0 + p.lw1 ∧ ∀ a ∈ o.row, IsWord σ a)
        (h.imp fun _ _ h => forall_right (h.imp fun _ _ h => h.1)) r hr o ho
  refine ⟨first, fun wd d => ?_⟩
  have all := all_queries h13 h9 (hst ▸ steps_sum h13) (by simp [digestsOf]) d h
  have len : rs.flatten.length = p.queries := by
    rw [← all.length_eq, queryList_eq]
    simpa [List.length_flatten, Function.comp_def] using hsum
  refine ⟨len, fun o ho => ?_, fun q hq o ho => ?_⟩
  · have op := forall_right (all.imp fun _ _ h => h.2) o ho
    obtain ⟨o1, o2, -⟩ := first o ho
    refine ⟨_, Option.mem_def.2 (sizes_zero Z), ?_⟩
    have tr : (opened σ o).tree = 0 := o1
    have l1 : ((com.map (vk σ)).drop 1).length = 7 * 2 ^ Z.pins.capLog := by
      rw [List.length_drop, List.length_map, hcom, hc, Nat.add_sub_cancel_left]
    have l2 : (opened σ o).row.length = 202 + np Z.pins.n := (List.length_map _).trans (o2.trans hlw)
    unfold Ran.Opens
    refine ⟨l1, l2, ?_⟩
    dsimp only
    rw [tr, entries_com hcom, ← t1, ← T.word _ t4, Ran.Class.doms, if_pos rfl, ← t2, ← t3,
      List.reverse_append, List.reverse_replicate, List.reverse_replicate, ← hc, ← hst]
    exact op
  · have := forall₂_getD all (i := q) (by rw [all.length_eq]; omega) 0 o
    rw [List.getD_eq_getElem?_getD (l := rs.flatten), Option.mem_def.1 ho, Option.getD_some] at this
    exact this.1

end Aggregate.Iop.Fidelity.Top
