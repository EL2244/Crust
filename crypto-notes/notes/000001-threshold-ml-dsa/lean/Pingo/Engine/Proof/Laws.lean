import Pingo.Engine.Proof.Offsets
/-! The law of the next honest message, or of the value that a signer tests, given the messages so far (Lemmas C2 and C5). -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}
variable {s : Mid G} {hid : G.Table} {i : G.Party} {ν : G.Nonce} {h : Entry G} {x : G.Name} {L : G.Lay} {v : G.View} {j : Fin G.T}

/-- The streams that honest signers read, with the hidden blinds and pads of `u`. -/
abbrev tb (hid : G.Table) (s : Mid G) (u : G.Table) : G.Table := (hid.links u).mix s.table

/-- The hidden blinds and pads, given the messages so far. -/
def post (hid : G.Table) (s : Mid G) : PMF G.Table := given (unif G.Table) fun u => Matches s (tb hid s u)

theorem shift_law {M D : Type} [Fintype D] [Nonempty D] (hm : ∃ u, Matches s (tb hid s u)) (φ : G.Table → M) (d : D → G.Table)
    (hd : ∀ δ, Hid (d δ)) (keeps : ∀ δ u, Matches s (tb hid s u) → Matches s (plus (tb hid s u) (d δ))) (μ : PMF M)
    (law : ∀ u, Matches s (tb hid s u) → (unif D).map (fun δ => φ (plus (tb hid s u) (d δ))) = μ) :
    (post hid s).map (fun u => φ (tb hid s u)) = μ :=
  on_shift hm _ (fun δ u => plus u (d δ)) (fun δ u => plus_plus u (d δ))
    (fun δ u k => by rw [tb, mix_plus (hd δ)]; exact keeps δ u k) μ fun u k => by
      simp only [tb, mix_plus (hd _)]; exact law u k

theorem unif_add {β γ : Type} [Fintype β] [AddGroup β] (a : β) (f : β → γ) :
    (unif β).map (fun δ => f (a + δ)) = (unif β).map f := by
  conv_rhs => rw [← unif_map_add a, PMF.map_comp]
  rfl

theorem not_others {β : Type} {m : Fin G.T → Option β} (h : ¬ Others L j m) : ∃ l, Honest L l ∧ l ≠ j ∧ m l = none := by
  by_contra n
  exact h fun l hl ne => Option.isSome_iff_ne_none.2 fun e => n ⟨l, hl, ne, e⟩

theorem round_fresh (hs : Inv s) (hr : Ready s i ν h) (hm : ∃ u, Matches s (tb hid s u)) (lt : h.v.len < last h.L)
    (ho : ¬ Others h.L h.j (s.log.sent (h.v.len + 1) h.v.now)) :
    (post hid s).map (fun u => message h.L h.v (tb hid s u) h.j) = (unif G.Msg).map (keep h.L (h.v.len + 1)) := by
  obtain ⟨l, hl, ne, e⟩ := not_others ho
  refine shift_law hm (message h.L h.v · h.j) (onePad (h.v.len + 1) h.v.now (pair h.L h.j l))
    (fun δ => hid_onePad ((secret_pair ..).2 ⟨hr.honest', hl⟩)) (fun δ u k => k.plus ?_ ?_) _ fun u _ => ?_
  · refine fun i' ν' h' hh r le lt' => sum_eq_zero fun l' _ => ?_
    rw [padOf_onePad _ _ (by rwa [cut_len le]), if_neg]
    rintro ⟨k1, k2, k3⟩
    rw [cut_len le] at k1
    rw [cut_now le] at k2
    have := (k i' ν' h' hh).1 r le lt'
    rw [k1, k2] at this
    rw [(hs.same_label hh hr.chain le k2).2.1] at k3
    rcases pair_eq k3 with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a] at this
    · rw [(hr.fresh hs).1] at this; cases this
    · rw [e] at this; cases this
  · intro i' ν' h' hh _ w _
    rw [onePad, toward_pads]; simp
  · rw [← unif_add (message h.L h.v (tb hid s u) h.j) (keep h.L (h.v.len + 1))]
    congr 1; funext δ
    simp only [message_plus, padOf_onePad _ _ lt, true_and, sum_pair h.L ne, keep_add, keep_message]

theorem sum_honest {β : Type} [AddCommMonoid β] (hj : Honest L j) (m : Fin G.T → β) :
    ∑ l with Honest L l, m l = m j + ∑ l with Honest L l ∧ l ≠ j, m l := by
  rw [← add_sum_erase _ _ (show j ∈ univ.filter (Honest L) by simpa using hj)]
  congr 2; ext l; simp [and_comm]

theorem round_done (ok : G.Ok) (hs : Inv s) (hr : Ready s i ν h) (lt : h.v.len < last h.L)
    (ho : Others h.L h.j (s.log.sent (h.v.len + 1) h.v.now)) {u : G.Table} (k : Matches s (tb hid s u)) :
    message h.L h.v (tb hid s u) h.j = truth h.L (h.v.len + 1) h.v.seen (values h.L (hid.mix s.table) h.v.pid) +
      kappa h.L h.v s.table + others h.L h.j (s.log.sent (h.v.len + 1) h.v.now) := by
  have a := (sums G ok h.L h.v (tb hid s u)).2.1
  rw [((sums G ok h.L h.v s.table).2.2.2.2 _).1, sum_honest hr.honest'] at a
  have b : others h.L h.j (s.log.sent (h.v.len + 1) h.v.now) = ∑ l with Honest h.L l ∧ l ≠ h.j, message h.L h.v (tb hid s u) l :=
    sum_congr rfl fun l hl => by
      obtain ⟨i', ν', h', hh, e, -, eL, le, c⟩ := hr.rest hs (by rw [Mid.Rest, if_pos lt]; exact ho) (mem_filter.1 hl).2.1
        (mem_filter.1 hl).2.2
      have := (k i' ν' h' hh).1 _ le (eL ▸ lt)
      rw [← cut_now le, c, e, eL] at this
      rw [this]; rfl
  rw [b]
  exact (add_eq_of_eq_add_self a)
where add_eq_of_eq_add_self {a b c : G.Msg} (e : a + b = c) : a = c + b := by rw [← e, add_assoc, msg_add_self, add_zero]

/-- An entry of Verdict under the digest of a view of a chain holds that view. -/
theorem told_eq (hs : Inv s) (c : Chain s.tab x L v) {t : G.Table} (k : Matches s t) {l : Fin G.T}
    (hl : (s.log.told v.now l).isSome) : s.log.told v.now l = some fun w => if w = l then 0 else toward L v t w l := by
  obtain ⟨i', ν', h', hh, rfl, e, e'⟩ := (hs.told _ _).1 hl
  obtain ⟨-, rfl, a⟩ := hs.same_label hh c le_rfl e'.symm
  rw [cut_self] at a
  subst a
  exact (k i' ν' h' hh).2 e

theorem own_value (ok : G.Ok) (hs : Inv s) (c : Chain s.tab x L v) (hj : Honest L j) (ho : Others L j (s.log.told v.now))
    {u : G.Table} (k : Matches s (tb hid s u)) {w : Fin G.T} (hw : ¬ Honest L w ∨ w = j)
    (z : delta L v.seen (values L (hid.mix s.table) v.pid) = 0) :
    toward L v (tb hid s u) w j = kappaTo L v s.table w + others L j (s.log.told v.now) w := by
  have a := (sums G ok L v (tb hid s u)).2.2.2.1 w
  rw [((sums G ok L v s.table).2.2.2.2 _).2, sum_honest hj,
    show delta L v.seen (values L (tb hid s u) v.pid) = 0 from z, mul_zero, zero_add] at a
  have b : others L j (s.log.told v.now) w = ∑ l with Honest L l ∧ l ≠ j, toward L v (tb hid s u) w l := by
    rw [others, Finset.sum_apply]
    refine sum_congr rfl fun l hl => ?_
    obtain ⟨h1, h2⟩ := (mem_filter.1 hl).2
    rw [told_eq hs c k (ho l h1 h2), Option.getD_some, if_neg]
    rintro rfl
    exact hw.elim (· h1) h2
  rw [b, ← a, add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem keeps_verdict (hs : Inv s) (c : Chain s.tab x L v) {t : G.Table} (k : Matches s t) {b q}
    (h1 : ∀ L' v' j' w, v'.now ≠ v.now → toward L' v' (t.links (offset b 0 q)) w j' = 0)
    (h2 : ∀ j', Honest L j' → (s.log.told v.now j').isSome → ∀ w, w ≠ j' → toward L v (t.links (offset b 0 q)) w j' = 0) :
    Matches s (plus t (offset b 0 q)) := by
  refine k.plus (fun _ _ _ _ _ _ _ => sum_eq_zero fun _ _ => padOf_zero ..) fun i' ν' h' hh e w ne => ?_
  by_cases a : h'.v.now = v.now
  · obtain ⟨-, rfl, a'⟩ := hs.same_label hh c le_rfl a
    rw [cut_self] at a'
    subst a'
    exact h2 _ (hs.honest hh) ((hs.told _ _).2 ⟨i', ν', h', hh, rfl, e, rfl⟩) w ne
  · exact h1 _ _ _ _ a

theorem hid_fan (hj : Honest L j) (g : G.Dg) (c) : Hid (offset 0 0 (fan L g j c) : G.Table) := fun _ h =>
  ⟨fun _ => rfl, fun _ _ => rfl, fan_secret hj _ h⟩

theorem keeps_fan (hs : Inv s) (c : Chain s.tab x L v) {t : G.Table} (k : Matches s t) {a : Fin G.T → Fin G.T → G.F}
    (h1 : (s.log.told v.now j).isSome → ∀ l w, w ≠ j → a l w = 0)
    (h2 : ∀ l, (s.log.told v.now l).isSome → ∀ w, w ≠ l → a l w = 0) : Matches s (plus t (offset 0 0 (fan L v.now j a))) := by
  refine keeps_verdict hs c k (fun L' v' j' w ne => ?_) fun j' hj hs' w ne => ?_ <;> rw [toward_pads]
  · exact sum_fan_ne _ _ ne ..
  · by_cases e : j' = j
    · subst e; rw [sum_fan_self]; exact sum_eq_zero fun l _ => h1 hs' l w ne
    · rw [sum_fan_other _ _ hj e]; exact h2 _ hs' w ne

theorem sum_one {l : Fin G.T} (hl : Honest L l) (ne : l ≠ j) (y : G.F) :
    ∑ l' with Honest L l' ∧ l' ≠ j, (if l' = l then y else 0) = y := by simp [hl, ne]

/-- At a complete Verdict, `Δ` is zero if the view agrees with the drawn sums, and not zero otherwise. -/
theorem delta_cases (ok : G.Ok) (hR : G.circ.Reads) (hs : Inv s) (ht : Truths s hid) (c : Chain s.tab x L v) (e : v.len = last L)
    (hd : ∀ r < v.len, (s.log.drawn (r + 1) (v.digest r)).isSome) :
    (s.log.Agrees v → delta L v.seen (values L (hid.mix s.table) v.pid) = 0) ∧
    (Caught L v.seen (values L (hid.mix s.table) v.pid) → ¬ s.log.Agrees v →
      delta L v.seen (values L (hid.mix s.table) v.pid) ≠ 0) := by
  have d : G.circ.depth ≤ v.seen.length := by rw [seen_length, e, last]; omega
  have er : ∀ I, error L v.seen I = delta L v.seen I := fun I => if_neg (by rw [seen_length, e]; exact lt_irrefl _)
  rw [ht.agrees hR hs c hd, ← er]
  exact ⟨complete G ok hR L _ _ _ d (by rw [seen_length, e]), fun a b => a d b⟩

theorem verdict_law (ok : G.Ok) (hR : G.circ.Reads) (hs : Inv s) (ht : Truths s hid) (hr : Ready s i ν h)
    (hm : ∃ u, Matches s (tb hid s u)) (lt : ¬ h.v.len < last h.L)
    (hc : s.Rest h → Caught h.L h.v.seen (values h.L (hid.mix s.table) h.v.pid)) :
    (post hid s).map (fun u => Out.verdict fun w => if w = h.j then 0 else toward h.L h.v (tb hid s u) w h.j) =
      (unif (Fin G.T → G.F)).map fun y => (s.log.verdict s.table h.L h.j h.v y).1 := by
  have e : h.v.len = last h.L := le_antisymm hr.chain.len_le (not_lt.1 lt)
  have fr : ¬ (s.log.told h.v.now h.j).isSome := by simp [(hr.fresh hs).2.1]
  have rest : s.Rest h ↔ Others h.L h.j (s.log.told h.v.now) := by rw [Mid.Rest, if_neg lt]
  by_cases ho : Others h.L h.j (s.log.told h.v.now)
  · have dc := delta_cases ok hR hs ht hr.chain e (hr.earlier hs (rest.2 ho))
    by_cases ag : s.log.Agrees h.v
    · refine shift_law hm (fun t => Out.verdict fun w => if w = h.j then 0 else toward h.L h.v t w h.j)
        (fun δ : Fin G.T → G.F => offset 0 0 (fan h.L h.v.now h.j fun l w => if l = w then δ w else 0))
        (fun δ => hid_fan hr.honest' _ _)
        (fun δ u k => keeps_fan hs hr.chain k (fun a => absurd a fr) fun l _ w ne => if_neg ne.symm) _ fun u k => ?_
      rw [← unif_add (fun w => toward h.L h.v (tb hid s u) w h.j) fun y => (s.log.verdict s.table h.L h.j h.v y).1]
      congr 1; funext δ
      simp only [Log.verdict, ho, ag, and_true, toward_plus, toward_pads, sum_fan_self]
      congr 1; funext w
      split_ifs with a b
      · rfl
      · rw [sum_one b a]; rfl
      · rw [sum_eq_zero fun l hl => if_neg fun k : l = w => b (k ▸ (mem_filter.1 hl).2.1), add_zero]
        exact own_value ok hs hr.chain hr.honest' ho k (.inl b) (dc.1 ag)
    · have nz := dc.2 (hc (rest.2 ho)) ag
      obtain ⟨U, hU, -⟩ := exists_secret_without ok h.L hr.honest'
      refine shift_law hm (fun t => Out.verdict fun w => if w = h.j then 0 else toward h.L h.v t w h.j)
        (fun δ : Fin G.T → G.F => blindShift h.L h.v (hid.mix s.table) U h.j fun w =>
          δ w / delta h.L h.v.seen (values h.L (hid.mix s.table) h.v.pid))
        (fun δ => hid_blindShift hU hr.honest' _)
        (fun δ u k => keeps_verdict hs hr.chain k (fun L' v' j' w ne => blindShift_ne (t := hid.mix s.table) ne ..)
          fun j' hj a w _ => blindShift_other (t := hid.mix s.table) U hj (fun k : j' = h.j => fr (k ▸ a)) ..) _ fun u k => ?_
      rw [← unif_add (fun w => toward h.L h.v (tb hid s u) w h.j) fun y => (s.log.verdict s.table h.L h.j h.v y).1]
      congr 1; funext δ
      simp only [Log.verdict, ag, and_false, if_false, toward_plus]
      congr 1; funext w
      split_ifs with a
      · rfl
      · exact congrArg _ ((blindShift_self (t := hid.mix s.table) ok hU hr.honest' _ w).trans (div_mul_cancel₀ _ nz))
  · obtain ⟨l, hl, ne, z⟩ := not_others ho
    refine shift_law hm (fun t => Out.verdict fun w => if w = h.j then 0 else toward h.L h.v t w h.j)
      (fun δ : Fin G.T → G.F => offset 0 0 (fan h.L h.v.now h.j fun l' w => if l' = l then δ w else 0))
      (fun δ => hid_fan hr.honest' _ _)
      (fun δ u k => keeps_fan hs hr.chain k (fun a => absurd a fr) fun l' a w _ => if_neg fun k => by simp [k, z] at a) _
      fun u k => ?_
    rw [← unif_add (fun w => toward h.L h.v (tb hid s u) w h.j) fun y => (s.log.verdict s.table h.L h.j h.v y).1]
    congr 1; funext δ
    simp only [Log.verdict, ho, false_and, and_false, if_false, toward_plus, toward_pads, sum_fan_self, sum_one hl ne]
    rfl

theorem test_law (ok : G.Ok) (hR : G.circ.Reads) (hs : Inv s) (ht : Truths s hid) (ha : Alert s hid) (hh : s.hist i ν = some h)
    (hm : ∃ u, Matches s (tb hid s u)) (e : h.v.len = last h.L)
    (no : ¬ (Others h.L h.j (s.log.told h.v.now) ∧ s.log.Agrees h.v)) :
    (post hid s).map (fun u => toward h.L h.v (tb hid s u) h.j h.j) = unif G.F := by
  have c := (hs.entry _ _ _ hh).2.2.2.1
  have hj := hs.honest hh
  by_cases ho : Others h.L h.j (s.log.told h.v.now)
  · obtain ⟨-, st, dr, -⟩ := hs.complete hh e ho
    obtain ⟨list, hp⟩ := c.parse
    have nz := (delta_cases ok hR hs ht c e dr).2 (ha.1 _ _ _ c fun a => ha.2 _ _ _ hp a st) fun a => no ⟨ho, a⟩
    obtain ⟨U, hU, -⟩ := exists_secret_without ok h.L hj
    refine shift_law hm (toward h.L h.v · h.j h.j)
      (fun δ : G.F => blindShift h.L h.v (hid.mix s.table) U h.j fun w =>
        if w = h.j then δ / delta h.L h.v.seen (values h.L (hid.mix s.table) h.v.pid) else 0)
      (fun δ => hid_blindShift hU hj _)
      (fun δ u k => keeps_verdict hs c k (fun L' v' j' w ne => blindShift_ne (t := hid.mix s.table) ne ..)
        fun j' hj' a w ne => ?_) _ fun u k => ?_
    · by_cases k : j' = h.j
      · subst k
        exact (blindShift_self (t := hid.mix s.table) ok hU hj _ w).trans (by rw [if_neg ne, zero_mul])
      · exact blindShift_other (t := hid.mix s.table) U hj' k ..
    · refine Eq.trans ?_ (unif_map_add (toward h.L h.v (tb hid s u) h.j h.j))
      congr 1; funext δ
      simp only [toward_plus]
      exact congrArg _ ((blindShift_self (t := hid.mix s.table) ok hU hj _ _).trans (by rw [if_pos rfl, div_mul_cancel₀ _ nz]))
  · obtain ⟨l, hl, ne, z⟩ := not_others ho
    refine shift_law hm (toward h.L h.v · h.j h.j)
      (fun δ : G.F => offset 0 0 (fan h.L h.v.now h.j fun l' w => if l' = l then (if w = h.j then δ else 0) else 0))
      (fun δ => hid_fan hj _ _)
      (fun δ u k => keeps_fan hs c k (fun _ l' w a => by simp [a]) fun l' a w _ => if_neg fun k => by simp [k, z] at a) _
      fun u k => ?_
    refine Eq.trans ?_ (unif_map_add (toward h.L h.v (tb hid s u) h.j h.j))
    congr 1; funext δ
    simp only [toward_plus, toward_pads, sum_fan_self, sum_one hl ne, if_true]

end Pingo.Engine.Proof
