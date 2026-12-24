import Aggregate.Circuit.Proof.Fidelity.ShownChain
import Aggregate.Circuit.Proof.Fidelity.ShownRead
import Aggregate.Inner.Proof.WalkGame.Top
open Aggregate.Iop.Fidelity.Paths

open Classical Finset

namespace Aggregate.Iop.Fidelity.Shown

open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Ran Aggregate.Iop.WalkGame Aggregate.Iop.Events
open Aggregate.Iop.Fields (K E4)

def reached (node : List K → ℕ → K) (cur : ℕ → K) (kids : List (List K)) : ℕ → ℕ → K
  | 0 => cur
  | l + 1 => node (kids.getD l [])

theorem climbs_split {node : List K → ℕ → K} {top : ℕ → K} {hi : List ℕ} :
    ∀ {lo : List ℕ} {x : ℕ} {cur : ℕ → K} {kids : List (List K)},
      ClimbsBy node top (lo ++ hi) x cur kids → lo.length ≤ kids.length ∧
      ClimbsBy node top hi (x / 2 ^ lo.sum) (reached node cur kids lo.length) (kids.drop lo.length)
  | [], x, cur, kids, h => by simpa [reached] using h
  | a :: lo, x, cur, [], h => by simp [ClimbsBy] at h
  | a :: lo, x, cur, ws :: ks, h => by
    obtain ⟨h1, h2⟩ := climbs_split (lo := lo) h.2.2
    refine ⟨by simpa using h1, ?_⟩
    have e : reached node cur (ws :: ks) (lo.length + 1) = reached node (node ws) ks lo.length := by
      cases lo.length <;> simp [reached]
    rw [List.length_cons, e, List.sum_cons, pow_add, ← Nat.div_div_eq_div_mul]
    exact h2

def inp (o : Opening K) (l : ℕ) : List K := (o.row :: o.kids).getD l []

variable (G : Game sorts) (D : Compressed.DB (Cell sorts) sorts.Val) (salt : sorts.Salt)

def Path (t : Shape sorts) (top : ℕ → sorts.Dig) (o : Opening K) : Prop :=
  o.row.length = t.rowLen ∧ o.x / 2 ^ t.steps.sum < 2 ^ t.capLog ∧
  ∀ pre rest, t.steps = pre ++ rest → (inp o rest.length).length < 2 ^ 24 ∧
    (∀ a r, rest = a :: r → (inp o rest.length).length = 7 * 2 ^ a) ∧
    ∃ v, D (.hash salt (if rest = [] then t.leafLab else t.nodeLab) (input (inp o rest.length))) =
        some v ∧ (pre = [] → G.dig v = top (o.x / 2 ^ rest.sum)) ∧
      ∀ pre' a, pre = pre' ++ [a] →
        G.dig v = digest (inp o (rest.length + 1)) (o.x / 2 ^ rest.sum % 2 ^ a)

variable {G D salt}

theorem div_cons (x a : ℕ) (r : List ℕ) : x / 2 ^ (a :: r).sum = x / 2 ^ r.sum / 2 ^ a := by
  rw [List.sum_cons, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm]

theorem Path.same (hst : ¬ G.system.ST D) {t : Shape sorts} {top : ℕ → sorts.Dig}
    {o o' : Opening K} (h : Path G D salt t top o) (h' : Path G D salt t top o') (pre : List ℕ) :
    ∀ rest, t.steps = pre ++ rest → o.x / 2 ^ rest.sum = o'.x / 2 ^ rest.sum →
      inp o rest.length = inp o' rest.length := by
  have fin : ∀ pre rest, t.steps = pre ++ rest → (∀ v v', (pre = [] → G.dig v = top (o.x / 2 ^ rest.sum)) →
      (∀ pre' a, pre = pre' ++ [a] →
        G.dig v = digest (inp o (rest.length + 1)) (o.x / 2 ^ rest.sum % 2 ^ a)) →
      (pre = [] → G.dig v' = top (o'.x / 2 ^ rest.sum)) →
      (∀ pre' a, pre = pre' ++ [a] →
        G.dig v' = digest (inp o' (rest.length + 1)) (o'.x / 2 ^ rest.sum % 2 ^ a)) →
      G.dig v = G.dig v') → inp o rest.length = inp o' rest.length := by
    intro pre rest hs hd
    obtain ⟨hl, -, v, hv, h1, h2⟩ := h.2.2 pre rest hs
    obtain ⟨hl', -, v', hv', h1', h2'⟩ := h'.2.2 pre rest hs
    by_contra hne
    refine hst ⟨_, _, v, v', fun e => hne ?_, hv, hv', rfl, congrArg Sum.inl (hd v v' h1 h2 h1' h2')⟩
    have e' : input (inp o rest.length) = input (inp o' rest.length) := by injection e
    rw [← input_val hl, e', input_val hl']
  induction pre using List.reverseRecOn with
  | nil =>
    intro rest hs hx
    exact fin [] rest hs fun v v' h1 _ h1' _ => by rw [h1 rfl, h1' rfl, hx]
  | append_singleton pre a ih =>
    intro rest hs hx
    have up := ih (a :: rest) (by simpa using hs) (by rw [div_cons, div_cons, hx])
    exact fin _ rest hs fun v v' _ h2 _ h2' => by
      rw [h2 pre a rfl, h2' pre a rfl, hx]
      exact congrArg (digest · _) up

variable {ts : List (Shape sorts)} {all : ℕ}

theorem Spread.unique (h : Spread ts all) {j j' E : ℕ} {t t' : Shape sorts} (ht : ts[j]? = some t)
    (ht' : ts[j']? = some t') (hr : t.round = t'.round) (h1 : t.first ≤ E)
    (h2 : E < t.first + 2 ^ t.capLog) (h1' : t'.first ≤ E) (h2' : E < t'.first + 2 ^ t'.capLog) :
    j = j' := by
  obtain ⟨⟨t₀, t₁, rest, rfl, a0, b0, a1, b1, hrest, hnd⟩, -⟩ := h
  rcases j with _ | _ | j <;> rcases j' with _ | _ | j' <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at ht ht'
  · rfl
  · subst ht ht'; omega
  · have := hrest _ (List.mem_of_getElem? ht'); subst ht; omega
  · subst ht ht'; omega
  · rfl
  · have := hrest _ (List.mem_of_getElem? ht'); subst ht; omega
  · have := hrest _ (List.mem_of_getElem? ht); subst ht'; omega
  · have := hrest _ (List.mem_of_getElem? ht); subst ht'; omega
  · obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 ht
    obtain ⟨l', e'⟩ := List.getElem?_eq_some_iff.1 ht'
    have : j = j' := (List.Nodup.getElem_inj_iff hnd (i := j) (j := j') (hi := by simpa using l)
      (hj := by simpa using l')).1 (by simp [e, e', hr])
    rw [this]

theorem Spread.cap (h : Spread ts all) {j e : ℕ} {t : Shape sorts} (ht : ts[j]? = some t)
    (he : e < 2 ^ t.capLog) : locate ts (.cap t.round (t.first + e)) = some (j, t.steps, e) := by
  cases hl : locate ts (.cap t.round (t.first + e)) with
  | none =>
    rw [locate, Option.map_eq_none_iff, List.find?_eq_none] at hl
    exact absurd (by simp; omega) (hl (t, j) (List.mem_zipIdx_iff_getElem?.2 ht))
  | some x =>
    obtain ⟨j', rest, i⟩ := x
    obtain ⟨t', ht', hr, h1, h2, rfl, rfl⟩ := locate_cap hl
    obtain rfl : j = j' := h.unique ht ht' hr.symm (Nat.le_add_right _ e) (by omega) h1 h2
    obtain rfl := Option.some.inj (ht.symm.trans ht')
    simp

theorem Spread.descend (h : Spread ts all) {j x : ℕ} {t : Shape sorts} (ht : ts[j]? = some t)
    (hx : x / 2 ^ t.steps.sum < 2 ^ t.capLog) (pre : List ℕ) :
    ∀ rest, t.steps = pre ++ rest → ∃ p, locate ts p = some (j, rest, x / 2 ^ rest.sum) := by
  induction pre using List.reverseRecOn with
  | nil =>
    intro rest hs
    obtain rfl : t.steps = rest := hs
    exact ⟨_, h.cap ht hx⟩
  | append_singleton pre a ih =>
    intro rest hs
    obtain ⟨p, hp⟩ := ih (a :: rest) (by simpa using hs)
    refine ⟨.kid p (x / 2 ^ rest.sum % 2 ^ a), ?_⟩
    simp only [locate, hp, Option.bind_some, Nat.mod_lt _ (Nat.two_pow_pos a), if_true, div_cons,
      Nat.div_add_mod]

variable (ts) (os : List (Opening K))

def At (p : Pos) (ws : sorts.Ws) : Prop :=
  ∃ o ∈ os, ∃ rest, locate ts p = some (o.tree, rest, o.x / 2 ^ rest.sum) ∧
    ws = input (inp o rest.length)

noncomputable def table (p : Pos) : Option sorts.Ws :=
  if h : ∃ ws, At ts os p ws then some h.choose else none

variable {ts os} {top : ℕ → ℕ → sorts.Dig}

theorem table_iff (hst : ¬ G.system.ST D)
    (hp : ∀ o ∈ os, ∃ t ∈ ts[o.tree]?, Path G D salt t (top o.tree) o) {p : Pos} {ws : sorts.Ws} :
    table ts os p = some ws ↔ At ts os p ws := by
  have one : ∀ {w w'}, At ts os p w → At ts os p w' → w = w' := by
    rintro _ _ ⟨o, ho, rest, hl, rfl⟩ ⟨o', ho', rest', hl', rfl⟩
    have e := Option.some.inj (hl.symm.trans hl')
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, rfl, e3⟩ := e
    obtain ⟨t, ht, h⟩ := hp o ho
    obtain ⟨t', ht', h'⟩ := hp o' ho'
    rw [← e1] at ht' h'
    obtain rfl := Option.some.inj (ht.symm.trans ht')
    obtain ⟨t'', ht'', -, pre, hs, -⟩ := locate_tree hl
    obtain rfl := Option.some.inj (ht.symm.trans ht'')
    rw [h.same hst h' pre rest hs e3]
  unfold table
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun a => congrArg some (one h.choose_spec a)⟩
  · exact ⟨fun e => (nomatch e), fun a => absurd ⟨_, a⟩ h⟩

theorem table_hashed (hst : ¬ G.system.ST D) (hs : Spread ts all) {ch : Chain sorts}
    (hp : ∀ o ∈ os, ∃ t ∈ ts[o.tree]?, Path G D ch.start.salt t (top o.tree) o)
    (hshape : ∀ p, G.shape ch.start p = shapeAt 7 ts p) (hlen : ∀ w, G.len w = w.1.length)
    (hkids : ∀ w, G.kids w = (digests w.1).take 4)
    (hcap : ∀ o ∈ os, ∀ t ∈ ts[o.tree]?, ∀ e < 2 ^ t.capLog, ∃ pre ∈ ch.prefixes,
      pre.round = t.round ∧ (G.caps pre)[t.first + e]? = some (top o.tree e)) :
    Hashed G D ch (table ts os) := by
  intro p ws hw
  obtain ⟨o, ho, rest, hl, rfl⟩ := (table_iff hst hp).1 hw
  obtain ⟨t, ht, h⟩ := hp o ho
  obtain ⟨t', ht', -, pre, hpre, hdep, -⟩ := locate_tree hl
  obtain rfl := Option.some.inj (ht.symm.trans ht')
  obtain ⟨hlt, hnode, v, hv, h1, h2⟩ := h.2.2 pre rest hpre
  refine ⟨G.dig v, ⟨_, v, ?_, hv, rfl⟩, ?_⟩
  · rw [hshape, hlen, input_val hlt, shapeAt, hl, Option.bind_some, ht', Option.map_some]
    cases rest with
    | nil => simp [inp, h.1]
    | cons a r => simp [hnode a r rfl, -List.length_cons]
  cases p with
  | cap r e =>
    obtain ⟨t', ht'', hr, a1, a2, a3, a4⟩ := locate_cap hl
    obtain rfl := Option.some.inj (ht.symm.trans ht'')
    obtain ⟨pre', m, b1, b2⟩ := hcap o ho t ht (e - t.first) (by omega)
    refine ⟨pre', m, b1.trans hr, ?_⟩
    rw [show t.first + (e - t.first) = e by omega] at b2
    rw [b2, h1 (List.length_eq_zero_iff.1 hdep), a4]
  | kid p' k =>
    obtain ⟨a, i₀, hp', hk, hi⟩ := locate_kid hl
    obtain ⟨t', ht'', -, pre', hpre', -⟩ := locate_tree hp'
    obtain rfl := Option.some.inj (ht.symm.trans ht'')
    have e : pre = pre' ++ [a] := List.append_cancel_right (bs := rest) (by simpa using hpre.symm.trans hpre')
    have e1 : i₀ = o.x / 2 ^ (a :: rest).sum := by
      rw [div_cons, hi, Nat.mul_add_div (Nat.two_pow_pos a), Nat.div_eq_of_lt hk, Nat.add_zero]
    have e2 : o.x / 2 ^ rest.sum % 2 ^ a = k := by rw [hi, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    obtain ⟨hlt', hnode', -⟩ := h.2.2 pre' (a :: rest) hpre'
    have ha : a ≤ 2 := hs.2 t (List.mem_of_getElem? ht) a (by simp [hpre'])
    have hk4 : k < 4 := hk.trans_le (Nat.pow_le_pow_right (by norm_num) ha)
    refine ⟨_, (table_iff hst hp).2 ⟨o, ho, a :: rest, e1 ▸ hp', rfl⟩, ?_⟩
    rw [hkids, input_val hlt', h2 pre' a e, e2, List.getElem?_take_of_lt hk4, digests,
      hnode' a rest rfl, List.getElem?_map, List.getElem?_range (by omega)]
    rfl

theorem table_row (hst : ¬ G.system.ST D) (hs : Spread ts all)
    (hp : ∀ o ∈ os, ∃ t ∈ ts[o.tree]?, Path G D salt t (top o.tree) o) {o : Opening K}
    (ho : o ∈ os) : o.row.length < 2 ^ 24 ∧
      ∃ p, locate ts p = some (o.tree, [], o.x) ∧ table ts os p = some (input o.row) := by
  obtain ⟨t, ht, h⟩ := hp o ho
  obtain ⟨p, hl⟩ := hs.descend ht h.2.1 t.steps [] (by simp)
  exact ⟨(h.2.2 t.steps [] (by simp)).1, p, by simpa using hl,
    (table_iff hst hp).2 ⟨o, ho, [], hl, rfl⟩⟩

end Aggregate.Iop.Fidelity.Shown
