import Pingo.Powers.Proof.Offsets
import Pingo.Powers.Proof.Truths
import Pingo.Powers.Proof.Algebra
/-! The law of the next honest message, or of the value that a holder tests, given the messages so far. -/
noncomputable section
namespace Pingo.Powers.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
open Engine.Proof (unif_add')
variable {G : Setting} {P : G.Label → G.Group → Prop}
variable {s : Mid G} {hid : G.Table} {i : G.Party} {ν : G.Nonce} {h : Entry G} {x : G.Name} {L : G.Lay} {v : G.View} {j : Fin G.T}

/-- The streams that honest holders read, with the hidden blinds and pads of `u`. -/
abbrev tb (P : G.Label → G.Group → Prop) (hid : G.Table) (s : Mid G) (u : G.Table) : G.Table := mix (links P hid u) s.table

/-- The hidden blinds and pads, given the messages so far. -/
def post (P : G.Label → G.Group → Prop) (hid : G.Table) (s : Mid G) : PMF G.Table :=
  given (unif G.Table) fun u => Matches s (tb P hid s u)

theorem shift_law {M D : Type} [Fintype D] [Nonempty D] (hm : ∃ u, Matches s (tb P hid s u)) (φ : G.Table → M) (d : D → G.Table)
    (hd : ∀ δ, Hid P (d δ)) (keeps : ∀ δ u, Matches s (tb P hid s u) → Matches s (tb P hid s u + d δ)) (μ : PMF M)
    (law : ∀ u, Matches s (tb P hid s u) → (unif D).map (fun δ => φ (tb P hid s u + d δ)) = μ) :
    (post P hid s).map (fun u => φ (tb P hid s u)) = μ :=
  on_shift hm _ d (fun δ u k => by rw [tb, mix_plus (hd δ)]; exact keeps δ u k) μ fun u k => by
    simp only [tb, mix_plus (hd _)]; exact law u k

theorem not_others {β : Type} {m : Fin G.T → Option β} (h : ¬ Others L j m) : ∃ l, Honest L l ∧ l ≠ j ∧ m l = none := by
  by_contra n
  exact h fun l hl ne => Option.isSome_iff_ne_none.2 fun e => n ⟨l, hl, ne, e⟩

theorem values_tb (u : G.Table) (pid : G.Dg) : values L (tb P hid s u) pid = values L (mix hid s.table) pid := inputs_links ..
theorem points_tb (u : G.Table) (pid : G.Dg) : points L j (tb P hid s u) pid = points L j (mix hid s.table) pid := inputs_links ..

theorem fine_pad (nf : ¬ Flawed P L j v) (lt : v.len < 31) {p} (hp : Uses L (v.len + 1) p) {l} (ne : l ≠ j) :
    P (.pad (round (v.len + 1)) v.now p) (pair L j l) :=
  by_contra fun n => nf (by rw [Flawed, if_pos lt]; exact ⟨p, hp, .inr ⟨l, ne, n⟩⟩)
theorem fine_mask (nf : ¬ Flawed P L j v) (lt : v.len < 31) {p} (hp : Uses L (v.len + 1) p) :
    P (.mask v.pid (round (v.len + 1)) p) (starGroup L) :=
  by_contra fun n => nf (by rw [Flawed, if_pos lt]; exact ⟨p, hp, .inl n⟩)
theorem fine_verdict (nf : ¬ Flawed P L j v) (lt : ¬ v.len < 31) (w l) (ne : l ≠ j) : P (.verdict v.now w) (pair L j l) :=
  by_contra fun n => nf (by rw [Flawed, if_neg lt]; exact ⟨w, .inr ⟨l, ne, n⟩⟩)
theorem fine_blind (nf : ¬ Flawed P L j v) (lt : ¬ v.len < 31) (w) : P (.blind v.now w) (starGroup L) :=
  by_contra fun n => nf (by rw [Flawed, if_neg lt]; exact ⟨w, .inl n⟩)

theorem round_fresh (hs : Inv s) (hr : Ready s i ν h) (hm : ∃ u, Matches s (tb P hid s u)) (lt : h.v.len < 31)
    (nf : ¬ Flawed P h.L h.j h.v) (ho : ¬ Others h.L h.j (s.log.sent (h.v.len + 1) h.v.now)) :
    (post P hid s).map (fun u => message h.L h.v (tb P hid s u) h.j) = (unif G.Msg).map (keep h.L (h.v.len + 1)) := by
  obtain ⟨l, hl, ne, e⟩ := not_others ho
  have hd : ∀ δ : G.Msg, Hid P (onePad (h.v.len + 1) h.v.now (pair h.L h.j l) (keep h.L (h.v.len + 1) fun p => sign h.j l * δ p)) :=
    fun δ => hid_onePad ((secret_pair ..).2 ⟨hr.honest', hl⟩) fun p k => fine_pad nf lt (by_contra fun n => k (if_neg n)) ne
  refine shift_law hm (message h.L h.v · h.j) _ hd (fun δ u k => k.plus (hd δ) ?_ ?_) _ fun u _ => ?_
  · refine fun i' ν' h' hh r le lt' => sum_eq_zero fun l' _ => ?_
    rw [padOf_onePad, if_neg]
    rintro ⟨k1, k2, k3⟩
    rw [cut_len le] at k1
    rw [cut_now le] at k2
    have k1 := round_inj (by omega) (by omega) k1
    have := (k i' ν' h' hh).1 r le lt'
    rw [k1, k2] at this
    rw [(hs.same_label hh hr.chain le k2).2.1] at k3
    rcases pair_eq k3 with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a] at this
    · rw [(hr.fresh hs).1] at this; cases this
    · rw [e] at this; cases this
  · intro i' ν' h' hh _ w _
    rw [onePad, toward_pads]; simp
  · rw [← unif_add' (message h.L h.v (tb P hid s u) h.j) (keep h.L (h.v.len + 1))]
    congr 1; funext δ
    simp only [message_plus (hd δ), padOf_onePad, true_and, keep_add, keep_message]
    rw [sum_pair h.L ne]
    congr 1
    exact keep_congr fun p hp => by rw [keep, if_pos hp, ← mul_assoc, sign_sq, one_mul]

theorem sum_honest {β : Type} [AddCommMonoid β] (hj : Honest L j) (m : Fin G.T → β) :
    ∑ l with Honest L l, m l = m j + ∑ l with Honest L l ∧ l ≠ j, m l := by
  rw [← add_sum_erase _ _ (show j ∈ univ.filter (Honest L) by simpa using hj)]
  congr 2; ext l; simp [and_comm]

theorem round_done (ok : G.Ok) (hs : Inv s) (hr : Ready s i ν h) (lt : h.v.len < 31)
    (ho : Others h.L h.j (s.log.sent (h.v.len + 1) h.v.now)) {u : G.Table} (k : Matches s (tb P hid s u)) :
    message h.L h.v (tb P hid s u) h.j = truth h.L (h.v.len + 1) h.v.seen (values h.L (mix hid s.table) h.v.pid) +
      kappa h.L h.v s.table - others h.L h.j (s.log.sent (h.v.len + 1) h.v.now) := by
  have a := (sums G ok h.L h.v (tb P hid s u)).2.1
  rw [((sums G ok h.L h.v s.table).2.2.2.2 _).1, sum_honest hr.honest', values_tb] at a
  have b : others h.L h.j (s.log.sent (h.v.len + 1) h.v.now) = ∑ l with Honest h.L l ∧ l ≠ h.j, message h.L h.v (tb P hid s u) l :=
    sum_congr rfl fun l hl => by
      obtain ⟨i', ν', h', hh, e, -, eL, le, c⟩ := hr.rest hs (by rw [Mid.Rest, if_pos lt]; exact ho) (mem_filter.1 hl).2.1
        (mem_filter.1 hl).2.2
      have := (k i' ν' h' hh).1 _ le lt
      rw [← cut_now le, c, e, eL] at this
      rw [this]; rfl
  rw [b, ← a, add_sub_cancel_right]

/-- An entry of Verdict under the digest of a view of a chain holds that view. -/
theorem told_eq (hs : Inv s) (c : Chain s.tab x L v) {t : G.Table} (k : Matches s t) {l : Fin G.T}
    (hl : (s.log.told v.now l).isSome) : s.log.told v.now l = some fun w => if w = l then 0 else toward L v t w l := by
  obtain ⟨i', ν', h', hh, rfl, e, e'⟩ := (hs.told _ _).1 hl
  obtain ⟨-, rfl, a⟩ := hs.same_label hh c le_rfl e'.symm
  rw [cut_self] at a
  subst a
  exact (k i' ν' h' hh).2 e

theorem own_value (ok : G.Ok) (hs : Inv s) (c : Chain s.tab x L v) (hj : Honest L j) (ho : Others L j (s.log.told v.now))
    {u : G.Table} (k : Matches s (tb P hid s u)) {w : Fin G.T} (hw : ¬ Honest L w ∨ w = j)
    (z : delta v.seen (values L (mix hid s.table) v.pid) = 0) :
    toward L v (tb P hid s u) w j = kappaTo L v s.table w - others L j (s.log.told v.now) w := by
  have a := (sums G ok L v (tb P hid s u)).2.2.2.1 w
  rw [((sums G ok L v s.table).2.2.2.2 _).2, sum_honest hj, values_tb, z, mul_zero, zero_add] at a
  have b : others L j (s.log.told v.now) w = ∑ l with Honest L l ∧ l ≠ j, toward L v (tb P hid s u) w l := by
    rw [others, Finset.sum_apply]
    refine sum_congr rfl fun l hl => ?_
    obtain ⟨h1, h2⟩ := (mem_filter.1 hl).2
    rw [told_eq hs c k (ho l h1 h2), Option.getD_some, if_neg]
    rintro rfl
    exact hw.elim (· h1) h2
  rw [b, ← a, add_sub_cancel_right]

theorem keeps_verdict (hs : Inv s) (c : Chain s.tab x L v) {t : G.Table} (k : Matches s t) {b q} (hd : Hid P (offset b 0 q))
    (h1 : ∀ L' v' j' w, v'.now ≠ v.now → toward L' v' (only t (offset b 0 q)) w j' = 0)
    (h2 : ∀ j', Honest L j' → (s.log.told v.now j').isSome → ∀ w, w ≠ j' → toward L v (only t (offset b 0 q)) w j' = 0) :
    Matches s (t + offset b 0 q) := by
  refine k.plus hd (fun _ _ _ _ _ _ _ => sum_eq_zero fun _ _ => padOf_zero ..) fun i' ν' h' hh e w ne => ?_
  by_cases a : h'.v.now = v.now
  · obtain ⟨-, rfl, a'⟩ := hs.same_label hh c le_rfl a
    rw [cut_self] at a'
    subst a'
    exact h2 _ (hs.honest hh) ((hs.told _ _).2 ⟨i', ν', h', hh, rfl, e, rfl⟩) w ne
  · exact h1 _ _ _ _ a

theorem hid_fan (hj : Honest L j) (nf : ¬ Flawed P L j v) (lt : ¬ v.len < 31) (c) : Hid P (offset 0 0 (fan L v.now j c)) :=
  hid_verdict hj (fine_verdict nf lt) (fun _ _ _ h => absurd rfl h) c

theorem keeps_fan (hs : Inv s) (c : Chain s.tab x L v) {t : G.Table} (k : Matches s t) {a : Fin G.T → Fin G.T → G.F}
    (hd : Hid P (offset 0 0 (fan L v.now j a))) (h1 : (s.log.told v.now j).isSome → ∀ l w, w ≠ j → a l w = 0)
    (h2 : ∀ l, (s.log.told v.now l).isSome → ∀ w, w ≠ l → a l w = 0) : Matches s (t + offset 0 0 (fan L v.now j a)) := by
  refine keeps_verdict hs c k hd (fun L' v' j' w ne => ?_) fun j' hj hs' w ne => ?_ <;> rw [toward_pads]
  · exact sum_fan_ne _ _ ne ..
  · by_cases e : j' = j
    · subst e; rw [sum_fan_self]; exact sum_eq_zero fun l _ => h1 hs' l w ne
    · rw [sum_fan_other _ _ hj e, h2 _ hs' w ne, neg_zero]

theorem sum_one {l : Fin G.T} (hl : Honest L l) (ne : l ≠ j) (y : G.F) :
    ∑ l' with Honest L l' ∧ l' ≠ j, (if l' = l then y else 0) = y := by simp [hl, ne]

/-- At a complete Verdict, `D` is zero if the view agrees with the drawn sums, and not zero otherwise, off a root. -/
theorem delta_cases (hs : Inv s) (ht : Truths s hid) (c : Chain s.tab x L v) (e : v.len = 31)
    (hd : ∀ r < v.len, (s.log.drawn (r + 1) (v.digest r)).isSome) :
    (s.log.Agrees v → delta v.seen (values L (mix hid s.table) v.pid) = 0) ∧
    (Caught L v.seen (values L (mix hid s.table) v.pid) → ¬ Root (mix hid.secrets s.table.secrets) s.log L v →
      ¬ s.log.Agrees v → delta v.seen (values L (mix hid s.table) v.pid) ≠ 0) := by
  have e' : v.seen.length = 31 := (seen_length v).trans e
  rw [ht.agrees hs c hd]
  refine ⟨true_delta e', fun a b f z => b ?_⟩
  have : check L (drawnErrors s.log v) (weight v.seen) =
      check L (errors L v.seen (values L (mix hid s.table) v.pid)) (weight v.seen) := check_congr fun r p hp => by
    obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by have := Uses.le hp; omega⟩
    have lt : r < v.len := by have := Uses.le hp; omega
    obtain ⟨τ, k⟩ := Option.isSome_iff_exists.1 (hd r lt)
    simp only [drawnErrors, errors, Nat.add_sub_cancel, k, Option.getD_some, ← ht.drawn hs c lt k]
  have sec : (fun p => value fun U : Sets G.T G.f => mix hid.secrets s.table.secrets (v.pid, p) (group L U)) =
      (values L (mix hid s.table) v.pid).secret := rfl
  rw [Root, this, sec, ← delta_eq]
  exact ⟨check_ne a e' c.kept f, z⟩

theorem blind_self (ok : G.Ok) {β} (hd : Hid P (blindShift L v (mix hid s.table) (ustar ok L) j β)) (hj : Honest L j) (u w) :
    toward L v (only (tb P hid s u) (blindShift L v (mix hid s.table) (ustar ok L) j β)) w j =
      β w * delta v.seen (values L (mix hid s.table) v.pid) :=
  (toward_only (fun _ => points_tb ..) ..).trans (blindShift_self ok hd hj w)
theorem blind_other (ok : G.Ok) {β j'} (hj : Honest L j') (ne : j' ≠ j) (u w) :
    toward L v (only (tb P hid s u) (blindShift L v (mix hid s.table) (ustar ok L) j β)) w j' = 0 :=
  (toward_only (fun _ => points_tb ..) ..).trans (blindShift_other _ hj ne β w)

theorem verdict_law (ok : G.Ok) (hs : Inv s) (ht : Truths s hid) (hr : Ready s i ν h)
    (hm : ∃ u, Matches s (tb P hid s u)) (lt : ¬ h.v.len < 31) (nf : ¬ Flawed P h.L h.j h.v)
    (hc : s.Rest h → Caught h.L h.v.seen (values h.L (mix hid s.table) h.v.pid) ∧
      ¬ Root (mix hid.secrets s.table.secrets) s.log h.L h.v) :
    (post P hid s).map (fun u => Out.verdict fun w => if w = h.j then 0 else toward h.L h.v (tb P hid s u) w h.j) =
      (unif (Fin G.T → G.F)).map fun y => (s.log.verdict s.table h.L h.j h.v y).1 := by
  have e : h.v.len = 31 := le_antisymm hr.chain.len_le (not_lt.1 lt)
  have fr : ¬ (s.log.told h.v.now h.j).isSome := by simp [(hr.fresh hs).2.1]
  have rest : s.Rest h ↔ Others h.L h.j (s.log.told h.v.now) := by rw [Mid.Rest, if_neg lt]
  have hf := hid_fan hr.honest' nf lt
  by_cases ho : Others h.L h.j (s.log.told h.v.now)
  · have dc := delta_cases hs ht hr.chain e (hr.earlier hs (rest.2 ho))
    by_cases ag : s.log.Agrees h.v
    · refine shift_law hm (fun t => Out.verdict fun w => if w = h.j then 0 else toward h.L h.v t w h.j)
        (fun δ : Fin G.T → G.F => offset 0 0 (fan h.L h.v.now h.j fun l w => if l = w then δ w else 0))
        (fun δ => hf _)
        (fun δ u k => keeps_fan hs hr.chain k (hf _) (fun a => absurd a fr) fun l _ w ne => if_neg ne.symm) _ fun u k => ?_
      rw [← unif_add' (fun w => toward h.L h.v (tb P hid s u) w h.j) fun y => (s.log.verdict s.table h.L h.j h.v y).1]
      congr 1; funext δ
      simp only [Log.verdict, ho, ag, and_true, toward_plus (hf _), toward_pads, sum_fan_self]
      congr 1; funext w
      split_ifs with a b
      · rfl
      · rw [sum_one b a]; rfl
      · rw [sum_eq_zero fun l hl => if_neg fun k : l = w => b (k ▸ (mem_filter.1 hl).2.1), add_zero]
        exact own_value ok hs hr.chain hr.honest' ho k (.inl b) (dc.1 ag)
    · have nz := dc.2 (hc (rest.2 ho)).1 (hc (rest.2 ho)).2 ag
      have hb := fun β => hid_blindShift (t := mix hid s.table) (U := ustar ok h.L) (secret_star h.L) hr.honest'
        (fine_verdict nf lt) (fine_blind nf lt) β
      refine shift_law hm (fun t => Out.verdict fun w => if w = h.j then 0 else toward h.L h.v t w h.j)
        (fun δ : Fin G.T → G.F => blindShift h.L h.v (mix hid s.table) (ustar ok h.L) h.j fun w =>
          δ w / delta h.v.seen (values h.L (mix hid s.table) h.v.pid))
        (fun δ => hb _)
        (fun δ u k => keeps_verdict hs hr.chain k (hb _) (fun L' v' j' w ne => blindShift_ne ne ..)
          fun j' hj a w _ => blind_other ok hj (fun k : j' = h.j => fr (k ▸ a)) ..) _ fun u k => ?_
      rw [← unif_add' (fun w => toward h.L h.v (tb P hid s u) w h.j) fun y => (s.log.verdict s.table h.L h.j h.v y).1]
      congr 1; funext δ
      simp only [Log.verdict, ag, and_false, if_false, toward_plus (hb _)]
      congr 1; funext w
      split_ifs with a
      · rfl
      · exact congrArg _ ((blind_self ok (hb _) hr.honest' u w).trans (div_mul_cancel₀ _ nz))
  · obtain ⟨l, hl, ne, z⟩ := not_others ho
    refine shift_law hm (fun t => Out.verdict fun w => if w = h.j then 0 else toward h.L h.v t w h.j)
      (fun δ : Fin G.T → G.F => offset 0 0 (fan h.L h.v.now h.j fun l' w => if l' = l then δ w else 0))
      (fun δ => hf _)
      (fun δ u k => keeps_fan hs hr.chain k (hf _) (fun a => absurd a fr) fun l' a w _ => if_neg fun k => by simp [k, z] at a) _
      fun u k => ?_
    rw [← unif_add' (fun w => toward h.L h.v (tb P hid s u) w h.j) fun y => (s.log.verdict s.table h.L h.j h.v y).1]
    congr 1; funext δ
    simp only [Log.verdict, ho, false_and, and_false, if_false, toward_plus (hf _), toward_pads, sum_fan_self, sum_one hl ne]
    rfl

theorem test_law (ok : G.Ok) (hs : Inv s) (ht : Truths s hid) (ha : Alert s hid) (so : Sound P hid.secrets s)
    (hh : s.hist i ν = some h) (hm : ∃ u, Matches s (tb P hid s u)) (e : h.v.len = 31)
    (no : ¬ (Others h.L h.j (s.log.told h.v.now) ∧ s.log.Agrees h.v)) :
    (post P hid s).map (fun u => toward h.L h.v (tb P hid s u) h.j h.j) = unif G.F := by
  have c := (hs.entry _ _ _ hh).2.2.2.1
  have hj := hs.honest hh
  have lt : ¬ h.v.len < 31 := by omega
  have nf : ¬ Flawed P h.L h.j h.v := by have := (so _ _ _ hh).1 _ le_rfl; rwa [cut_self] at this
  have hf := hid_fan hj nf lt
  by_cases ho : Others h.L h.j (s.log.told h.v.now)
  · obtain ⟨all, st, dr, -⟩ := hs.complete hh e ho
    obtain ⟨list, hp⟩ := c.parse
    have nz := (delta_cases hs ht c e dr).2 (ha.1 _ _ _ c fun a => ha.2 _ _ _ hp a st) ((so _ _ _ hh).2 e all)
      fun a => no ⟨ho, a⟩
    have hb := fun β => hid_blindShift (t := mix hid s.table) (U := ustar ok h.L) (secret_star h.L) hj
      (fine_verdict nf lt) (fine_blind nf lt) β
    refine shift_law hm (toward h.L h.v · h.j h.j)
      (fun δ : G.F => blindShift h.L h.v (mix hid s.table) (ustar ok h.L) h.j fun w =>
        if w = h.j then δ / delta h.v.seen (values h.L (mix hid s.table) h.v.pid) else 0)
      (fun δ => hb _)
      (fun δ u k => keeps_verdict hs c k (hb _) (fun L' v' j' w ne => blindShift_ne ne ..)
        fun j' hj' a w ne => ?_) _ fun u k => ?_
    · by_cases k : j' = h.j
      · subst k
        exact (blind_self ok (hb _) hj u w).trans (by rw [if_neg ne, zero_mul])
      · exact blind_other ok hj' k ..
    · refine Eq.trans ?_ (unif_map_add (toward h.L h.v (tb P hid s u) h.j h.j))
      congr 1; funext δ
      simp only [toward_plus (hb _)]
      exact congrArg _ ((blind_self ok (hb _) hj u _).trans (by rw [if_pos rfl, div_mul_cancel₀ _ nz]))
  · obtain ⟨l, hl, ne, z⟩ := not_others ho
    refine shift_law hm (toward h.L h.v · h.j h.j)
      (fun δ : G.F => offset 0 0 (fan h.L h.v.now h.j fun l' w => if l' = l then (if w = h.j then δ else 0) else 0))
      (fun δ => hf _)
      (fun δ u k => keeps_fan hs c k (hf _) (fun _ l' w a => by simp [a]) fun l' a w _ => if_neg fun k => by simp [k, z] at a) _
      fun u k => ?_
    refine Eq.trans ?_ (unif_map_add (toward h.L h.v (tb P hid s u) h.j h.j))
    congr 1; funext δ
    simp only [toward_plus (hf _), toward_pads, sum_fan_self, sum_one hl ne, if_true]

end Pingo.Powers.Proof
