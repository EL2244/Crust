import MoulinHelped.Sealed.Keys.Witness.HandsKey
import MoulinHelped.Sealed.Keys.Witness.HandsMove
/-! # A key moves to a new committee under the layer -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.Seen
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval)
open MoulinMajority
open MoulinHelped.Sessions (types Memory)
open MoulinHelped.Sealed.Seen (needsAt tagsAt On sent put_at Stand)
open MoulinHelped.Witness hiding honest Keys Ready Signs Hands Stored Named
open Shared.Games Moulin.Proof
variable {W : Wire six} {o : Tables six} {dec : Bytes → Inner six} {M : Task six → Dig → Prop} {key : KeyInfo} {cy : ℕ → Vals}
  {c : Config (layered W)}

/-- What new parties send in round 6, where the sum of round 4 is d. -/
def keyed6 (d : Vals) : Vals := entryKey (heldH d) moreH 0 0
/-- The steps of a new party from its message of round 6 on, where the replies hold the entries of the new parties. -/
def Ahead (key : KeyInfo) (d : Vals) (q : Party six → PostCommit six (Option ReadyBatch)) (j : Party six) : Prop := let t := short key
  EveryL Calm1H Witness.Served (q j) ∧ ∃ s k, q j = .send s k ∧ s.spread = false ∧ s.echo = t.receivers ∧ s.body 0 = { entry := fun _ => keyed6 d } ∧
    ∀ y l, (∀ i ∈ t.receivers, l i = keyed6 d) → ∃ s₁ k₁, k y l = .send s₁ k₁ ∧ s₁.spread = false ∧ s₁.echo = t.receivers ∧ s₁.body 0 = {} ∧
      ∃ s₂ k₂, k₁ {} 0 = .send s₂ k₂ ∧ s₂.spread = false ∧ s₂.echo = t.receivers ∧ s₂.body 0 = {} ∧
        ∃ k₃, k₂ {} 0 = .ask (.store { key with runNo := code 1, committee := 1 } (heldH d)) fun _ => .send { echo := t.receivers } k₃
/-- Rounds 1 to 6. -/
theorem six_rounds (f : Flat o) (hW : W.Undoes dec) (hw : ∀ x, wideOf (o (.inr (.wide x))) = 0) (h : Tidy M c) (home : key.committee = 0)
    (c0 : cut (5912, 2608) (cy 0) = cy 0) (hM : M (short key) 1) (name : ∀ u, o (.inl (.inr (.hash (.rid (short key) u)))) = (1 : Dig))
    (hT : ∀ q a b, o (.inl (.inr (.streams (o (.inl (.inr (.keyed 0 (.run 1 q))))) a b))) = (0 : Table six) a b) {R}
    (recs : ∀ i, (c.state i).2.records.map (fun z => (z.1, z.2.1)) = R i) (free : ∀ i q, 1 ≤ q → (c.state i).2.procs q = none)
    (line : ∀ i r, (ages c.log i r).Nodup ∧ ∀ k ∈ ages c.log i r, (r = 0 ∨ r = 1) ∧ (r = 1 → k < 0))
    (old : ∀ j ∈ six.members 0, ∃ κ, (c.state j).2.records.lookup key = some (curve 1 cy (six.point j), κ)) : let S := (short key).receivers
    ∃ x c' q v, ran o (meetOn W 1 (short key) >>= roundsOn W dec 1 (short key) 4) c = (x, c') ∧
      Now o dec 1 (short key) 1 5 M (fun j m => j ∈ S → Holding 0 q j m) v (within S {} fun _ => { entry := fun _ => keyed6 (cy 0) }) (within S ∅ fun _ => S) R (fun _ => none) c' x ∧
      ∀ j ∈ S, Ahead key (cy 0) q j := by
  intro S
  let t := short key
  have ins (j) (m : j ∈ S) : j ∈ everyone t := mem_union_right _ m
  have hne : t.receivers ≠ ∅ := by show six.members 1 ≠ ∅; decide
  have apart (j) (m : j ∈ olds) : j ∉ S ∧ j ∈ six.members 0 := by show j ∉ six.members 1 ∧ _; revert j; decide
  have ts : t.testers = S := if_neg hne
  let v (j) : Vals := if j ∈ olds then curve 1 cy (six.point j) else 0
  let u (j) : OutputShares := fun x => if j ∈ olds ∧ x = .key then v j else 0
  have u1 (j) (m : j ∉ olds) : u j = 0 := funext fun x => if_neg fun w => m w.1
  have u0 (j) (m : j ∈ S) : u j = 0 := u1 j fun w => (apart j w).1 m
  choose K₀ k₁ k₂ e₀ e₁ e₂ e₃ using hand_opens hne
  obtain ⟨x₁, c₁, r₁, b₁⟩ := meet_on (W := W) (dec := dec) (p := 1) (t := t) f h (short_ok home) nofun hM name hT recs free line (v := v) (fun i _ => by
    unfold Desk.holds; split_ifs with m
    · obtain ⟨κ, e⟩ := old i (apart i m).2; exact ⟨κ, e.trans (by rw [show v i = _ from if_pos m])⟩
    · exact ⟨_, by rw [show v i = 0 from if_neg m]⟩) fun j => ⟨_, e₀ j, e₁ j⟩
  have deal (j) : ({ deal := fun b => t.plan.entry t j ⟨fun _ => (0, 0), 0, 0⟩ b } : Message six) = {} :=
    congrArg (fun z => ({ deal := z } : Message six)) (funext₂ fun b i => entry_zeroK t t.plan j i _ rfl b)
  obtain ⟨x₂, c₂, r₂, b₂⟩ := round_all f hW hw rfl hM (by decide) (b₁.mono (P' := fun j => Bare _ (k₁ j) 1 j) (b' := fun _ => {})
      (fun j _ m e => ⟨_, e, rfl, rfl, rfl, rfl, rfl⟩) (funext fun j => (congrArg (ite _ · _) (deal j)).trans (ite_self _)) rfl rfl rfl)
    (P' := fun j => Bare { echo := everyone t, step := .commit } (k₂ j) 2 j) (b' := fun _ => {}) (E' := within (everyone t) ∅ fun _ => everyone t) (fun i mi m h => by
      obtain ⟨wt, a, hi, len, ow, z⟩ := bare_step (o := o) (t := t) (rid := 1) (th := x₁.1) (v := v i) (E := fun _ => ∅) rfl h rfl (deal i) fun _ => id
      exact ⟨wt, { batch := some { a with wait := some (k₂ i), log := ({ echo := everyone t, step := .commit }, {}) :: a.log } }, fun th' => ((z th').1 _ _ (e₂ i)).trans (by rw [sent keyed_bare false hi (E := within (everyone t) ∅ fun _ => everyone t) (b := fun _ => {}) (s := { echo := everyone t, step := .commit }) (if_pos mi) rfl]),
        rfl, slim_blank, _, rfl, hi, len, ow, rfl, rfl⟩) fun j m => ⟨rfl, if_neg m⟩
  let b₃ (j) := (sent0 t 1 j).body (u j)
  let y := joint t (everyone t) false b₃
  have none₃ (j) (m : j ∉ olds) : b₃ j = {} := by
    have m' : j ∉ t.parties := m
    simp only [b₃, sent0, if_neg m', u1 j m, triples, Pi.zero_apply, element_zero, mul_zero, sub_zero, narrow_zero]
    exact congrArg (fun z => ({ sum := z } : Message six)) (by funext k; simp [cat, cut])
  have sum : y.sum = cy 0 := by
    have h0 : ∑ j ∈ olds, MoulinMajority.weight six.point olds j 0 • curve 1 cy (six.point j) = cy 0 :=
      (through_curve ((trio2_inj 0).mono fun j m => (apart j m).2) (fun j m => trio2_le 0 j (apart j m).2) (by decide) cy 0).trans (by simp [curve, sum_range_succ'])
    have e (j) (m : j ∈ olds) : (b₃ j).sum = cut (5912, 2608) (MoulinMajority.weight six.point olds j 0 • curve 1 cy (six.point j)) := by
      have m' : j ∈ t.parties := m
      have k : u j .key = curve 1 cy (six.point j) := (if_pos ⟨m, rfl⟩).trans (if_pos m)
      have z : u j .pad = 0 := if_neg fun w => nomatch w.2
      simp only [b₃, sent0, weightIn, if_pos m']
      rw [k, z, add_zero]; rfl
    rw [← c0, ← h0]
    exact ((sum_subset (f := fun j => (b₃ j).sum) (show olds ⊆ everyone t from subset_union_left) fun j _ m => by rw [none₃ j m]).symm.trans
      (sum_congr rfl e)).trans (map_sum (cutL (5912, 2608)) _ _).symm
  have rest : restH (cy 0) = 0 := by rw [← c0]; funext k; simp [restH, skip, cut]
  have cfit {l : Party six → Vals} {x} (hl : ∀ j ∈ S, l j = x) : ∃ c, fit six.point t.testers (t.degree true) l = some c ∧ c 0 = x := by
    rw [ts]; exact fit_const_at _ _ (trio2_inj 1) (trio2_le 1) _ (by show 1 + 1 ≤ #(six.members 1); decide) hl
  obtain ⟨cz, hz, z0⟩ := cfit (l := 0) (x := 0) fun _ _ => rfl
  have g₀ (j) : ∃ k, handQ olds key 1 j (code 1) = .send (sent0 t 1 j) k := ⟨_, rfl⟩
  choose p₀ g₀ using g₀
  have : Nonempty (Broadcast six → (Party six → Vals) → PostCommit six (Option ReadyBatch)) := ⟨fun _ _ => .fail⟩
  choose! p₁ g₁ next using fun j (m : j ∈ S) => hand_steps (t := t) key 1 (code 1) j m (g₀ j) y y.list
  choose! p₂ g₂ next using fun j (m : j ∈ S) => next j m {} 0 cz hz
  rw [sum] at g₁ g₂ next
  rw [z0, MoulinMajority.wide_zero] at g₂ next
  let s₁ (j) := listH t j 2 key.keyNo (heldH (cy 0)) (restH (cy 0)) (entryCoin 7)
  let s₂ (j) := listH t j 3 key.keyNo (heldH (cy 0)) (restH (cy 0)) (entryKey (heldH (cy 0)) moreH 0)
  have v₀ (j) : EveryL Calm1H Witness.Served (.send (sent0 t 1 j) (p₀ j)) := g₀ j ▸ everyH_handQ _ key 1 j (code 1)
  have v₁ (j) (m : j ∈ S) : EveryL Calm1H Witness.Served (.send (s₁ j) (p₁ j)) := g₁ j m ▸ (v₀ j).2 _ _
  have v₂ (j) (m : j ∈ S) : EveryL Calm1H Witness.Served (.send (s₂ j) (p₂ j)) := g₂ j m ▸ (v₁ j m).2 _ _
  have body (j) (m : j ∈ S) (k of x s z) : (listH t j k of x s z).body 0 = { entry := fun _ => z 0 } := by simp only [listH, ts, if_pos m]
  have blank {z : Vals} (e : z = 0) : ({ entry := fun _ => z } : Message six) = {} := by rw [e]; rfl
  have coin (j) (m : j ∈ S) : (s₁ j).body 0 = {} := (body j m ..).trans (blank (by simp [entryCoin, element_zero, narrow_zero]))
  have gone (j) (m : j ∉ S) : Departs j t := ⟨rfl, m⟩
  obtain ⟨x₃, c₃, r₃, b₃'⟩ := round_all f hW hw rfl hM (by decide) b₂
      (P' := fun j m => (j ∈ S → Holding 0 (fun j => .send (sent0 t 1 j) (p₀ j)) j m) ∧ (j ∉ S → Idle 3 (b₃ j) j m)) (b' := b₃) (E' := fun _ => ∅) (fun i _ m h => by
    obtain ⟨wt, a, hi, len, ow, z⟩ := bare_step (o := o) (t := t) (rid := 1) (th := x₂.1) (v := v i) (E := within (everyone t) ∅ fun _ => everyone t) rfl h rfl rfl
      fun j m => by rw [within, if_pos m]; exact m
    refine ⟨wt, ⟨some a, update m.phases 0 (some ⟨i, a.transcript, u i, [(sent0 t 1 i, b₃ i)], some (p₀ i), none⟩)⟩, fun th' => ((z th').2 _ (e₃ i)).trans ?_, rfl,
      (on_resharing (B := fun _ => True) t i key 1 0).1 _ trivial, fun w => ⟨_, _, _, rfl, put_at .., rfl, u0 i w, rfl, rfl, rfl⟩,
      fun _ => ⟨_, _, _, rfl, put_at .., rfl, len, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩⟩
    rw [entered_zero ow, g₀ i]
    exact eval_onward (s := sent0 t 1 i) (k := p₀ i) _ (v₀ i) rfl rfl (E := fun _ => ∅) (b := b₃) rfl rfl) fun j m => ⟨none₃ j fun w => m (mem_union_left _ w), rfl⟩
  obtain ⟨x₄, c₄, r₄, b₄⟩ := round_all f hW hw rfl hM (by decide) b₃'
      (P' := fun j m => (j ∈ S → Holding 0 (fun j => .send (s₁ j) (p₁ j)) j m) ∧ (j ∉ S → Idle 4 {} j m)) (b' := fun _ => {}) (E' := within S ∅ fun _ => S) (fun i mi m h => by
    have own : y.list i = (b₃ i).entry i := if_pos ⟨mi, nofun⟩
    by_cases w : i ∈ S
    · refine (late_inner (q' := fun j => .send (s₁ j) (p₁ j)) (fun d => d.2 w) (h.1 w) (v₀ i) (l := y.list) (z := none) (b' := fun _ => {}) (E' := within S ∅ fun _ => S)
        (fun s k e => ?_) ⟨_, _, rfl, (if_pos w).trans ts.symm, (coin i w).symm⟩ slim_blank).imp_right fun ⟨m', a, b, c, d⟩ => ⟨m', a, b, c, fun _ => d, fun n => (n w).elim⟩
      cases e; exact ⟨rfl, by simp only [b₃, u0 i w]; rfl, own, nofun, by rw [g₁ i w]; rfl, by rw [g₁ i w]; rfl⟩
    · exact (idle_inner (b' := fun _ => {}) (E' := within S ∅ fun _ => S) (gone i w) (h.2 w) (by decide) own (if_neg w) rfl).imp_right
        fun ⟨m', a, b, c, d⟩ => ⟨m', a, b, c, fun n => (w n).elim, fun _ => d⟩) fun j m => ⟨rfl, if_neg (mt (ins j) m)⟩
  obtain ⟨x₅, c₅, r₅, b₅⟩ := round_all f hW hw rfl hM (by decide) b₄ (P' := fun j m => j ∈ S → Holding 0 (fun j => .send (s₂ j) (p₂ j)) j m)
      (b' := within S {} fun _ => { entry := fun _ => keyed6 (cy 0) }) (E' := within S ∅ fun _ => S) (fun i _ m h => by
    rw [joint_blank]
    by_cases w : i ∈ S
    · have nar : Narrow ({ entry := fun _ => keyed6 (cy 0) } : Message six) := narrow_of (ends_zero _) (ends_zero _) fun _ =>
        (ends_cat _ _ (ends_cat _ _ (ends_narrow _))).mono (by norm_num) (by norm_num)
      refine (late_inner (q' := fun j => .send (s₂ j) (p₂ j)) (fun d => d.2 w) (h.1 w) (v₁ i w) (l := 0) (z := none) (b := fun _ => {})
        (b' := within S {} fun _ => { entry := fun _ => keyed6 (cy 0) }) (E' := within S ∅ fun _ => S)
        (fun s k e => ?_) ⟨_, _, rfl, (if_pos w).trans ts.symm, (if_pos w).trans (body i w ..).symm⟩ (by rw [within, if_pos w]; exact nar)).imp_right
        fun ⟨m', a, b, c, d⟩ => ⟨m', a, b, c, fun _ => d⟩
      cases e
      exact ⟨rfl, (coin i w).symm, rfl, fun j m => ⟨by rw [within, if_pos (ts ▸ m)]; exact ts ▸ m, rfl⟩, by rw [g₂ i w]; rfl, by rw [g₂ i w]; rfl⟩
    · exact (idle_inner (b := fun _ => {}) (b' := within S {} fun _ => { entry := fun _ => keyed6 (cy 0) }) (E' := within S ∅ fun _ => S) (gone i w) (h.2 w) le_rfl rfl
        (if_neg w) (if_neg w)).imp_right fun ⟨m', a, b, c, _⟩ => ⟨m', a, b, c, fun n => (w n).elim⟩) fun j m => ⟨if_neg (mt (ins j) m), if_neg (mt (ins j) m)⟩
  refine ⟨x₅, c₅, _, v, (ran_then o r₁).trans ((ran_then o ((ran_then o ((ran_then o ((ran_then o (ran_pure o _ _)).trans r₂)).trans r₃)).trans r₄)).trans r₅), b₅,
    fun j m => ⟨v₂ j m, _, _, rfl, rfl, ts, body j m .., fun y₂ l hl => ?_⟩⟩
  obtain ⟨c₂, h₂, e₂⟩ := cfit hl
  obtain ⟨p₃, g₃, next⟩ := next j m y₂ l c₂ h₂
  obtain ⟨p₄, g₄, next⟩ := next {} 0 cz hz
  obtain ⟨p₅, g₅⟩ := next {} 0 cz hz (by rw [z0, MoulinMajority.wide_zero])
  have one : element (keyed6 (cy 0)) 1 = 0 := by
    rw [keyed6, entryKey, show (1 : ℕ) = 0 + 1 from rfl, element_cat_succ, element_cat_zero, weighedBy_zero]; simp [element_zero]
  refine ⟨_, _, g₃, rfl, ts, (body j m ..).trans (blank ?_), _, _, g₄, rfl, ts, (body j m ..).trans (blank ?_), p₅, g₅⟩
  · simp [entryGap, e₂, one, rest, weighedBy_zero, element_zero, narrow_zero]
  · simp [entryTest, z0, rest, MoulinMajority.wide_zero, element_zero, narrow_zero]
theorem find_one {α β : Type} {l : List α} {f : α → Option β} {b} (h : ∀ a, ∀ y ∈ f a, y = b) (h' : ∃ a ∈ l, f a = some b) : l.findSome? f = some b := by
  cases e : l.findSome? f with
  | none => obtain ⟨a, m, u⟩ := h'; cases (List.findSome?_eq_none_iff.1 e a m).symm.trans u
  | some y => obtain ⟨a, -, u⟩ := List.exists_of_findSome?_eq_some e; rw [h a y u]
/-- Rounds 7 to 9 on process p. -/
theorem last_rounds (f : Flat o) (hW : W.Undoes dec) (hw : ∀ x, wideOf (o (.inr (.wide x))) = 0) (h : Tidy M c) (c0 : cut (5912, 2608) (cy 0) = cy 0) (hM : M (short key) 1)
    (p : ℕ) {x : Dig × (Party six → Said six)} {q} {a₅ : Party six → Seat six} : let t := short key; let S := t.receivers
    Carry o dec (everyone t) x.1 5 x.2 (within S {} fun _ => { entry := fun _ => keyed6 (cy 0) })
      (tagsAt (inner o) 0 x.1 (within S ∅ fun _ => S) (within S {} fun _ => { entry := fun _ => keyed6 (cy 0) })) →
    (∀ i ∈ S, (c.state i).2.procs p = some (a₅ i) ∧ Stand t 1 x.1 5 (a₅ i).proc ∧ Holding 0 q i (a₅ i).proc.memory ∧ (a₅ i).proc.age = 5) →
    (∀ j ∈ S, Ahead key (cy 0) q j) → let key' : KeyInfo := { key with runNo := code 1, committee := 1 }
    ∃ y c', ran o (closing W dec t x p) c = (y, c') ∧ Tidy M c' ∧ (∀ i ∈ S, (y i).stored = some key') ∧
      (∀ i, (c'.state i).2.records.map (fun z => (z.1, z.2.1)) = (c.state i).2.records.map (fun z => (z.1, z.2.1)) ++ (if i ∈ S then [(key', cy 0)] else []) ∧
        (i ∉ S → (c'.state i).2.records = (c.state i).2.records) ∧ ∀ p' ≠ p, (c'.state i).2.procs p' = (c.state i).2.procs p') ∧
      ∀ i r, ages c'.log i r = (if i ∈ S ∧ 1 = r then [7, 6, 5] else []) ++ ages c.log i r := by
  intro t S car ha last key'
  have inn (j) (m : j ∈ t.receivers) : j ∈ everyone t := mem_union_right _ m
  have nb (S k K) : t ≠ .batch S k K := fun e => nomatch e
  have : Nonempty (Memory six) := ⟨{}⟩
  have : Nonempty (Seat six) := ⟨⟨{ t := t, source := (0, 0), nonce := 0 }, fun _ => none, 0, 0⟩⟩
  have : Nonempty (Outgoing six OutputShares) := ⟨{}⟩
  have : Nonempty (Broadcast six → (Party six → Vals) → PostCommit six (Option ReadyBatch)) := ⟨fun _ _ => .fail⟩
  let b₆ : Party six → Message six := within S {} fun _ => { entry := fun _ => keyed6 (cy 0) }
  let E' : Party six → Finset (Party six) := within S ∅ fun _ => S
  let y₆ := marked [p] (joint t (everyone t) false b₆)
  have lst (i) (m : i ∈ S) : y₆.list i = keyed6 (cy 0) := (if_pos ⟨inn i m, nofun⟩).trans (by simp only [b₆, within, if_pos m])
  have inE (j) (m : j ∈ S) : j ∈ E' j := by simp only [E', within, if_pos m]; exact m
  have off (j) (m : j ∉ S) : (fun _ => {} : Party six → Message six) j = {} ∧ E' j = ∅ := ⟨rfl, if_neg m⟩
  choose! s₀ k₀ e₀ sp₀ ec₀ bd₀ next using fun j m => (last j m).2
  choose! s₁ k₁ e₁ sp₁ ec₁ bd₁ s₂ k₂ e₂ sp₂ ec₂ bd₂ k₃ e₃ using fun j m => next j m y₆ y₆.list lst
  have v₀ (j) (m : j ∈ S) : EveryL Calm1H Witness.Served (.send (s₀ j) (k₀ j)) := e₀ j m ▸ (last j m).1
  have v₁ (j) (m : j ∈ S) : EveryL Calm1H Witness.Served (.send (s₁ j) (k₁ j)) := e₁ j m ▸ (v₀ j m).2 _ _
  have v₂ (j) (m : j ∈ S) : EveryL Calm1H Witness.Served (.send (s₂ j) (k₂ j)) := e₂ j m ▸ (v₁ j m).2 _ _
  obtain ⟨z₆, w₆, c₆, a₆, r₆, r₆', t₆, car₆, s₆, f₆, g₆⟩ := pass_new [p] (p := p) (d := 5) (t := t) (w := x.2) (b := b₆) (b' := fun _ => {}) (E := E') (E' := E') f hW hw h nb hM rfl
    inn car (P := Holding 0 q) (P' := Holding 0 fun j => .send (s₁ j) (k₁ j))
    ha (fun i m _ _ h => late_inner (o := o) (q' := fun j => .send (s₁ j) (k₁ j)) (b := b₆) (b' := fun _ => {}) (E := E') (E' := E') (z := none)
      (fun d => d.2 m) h (last i m).1 (y := y₆) (l := y₆.list) (fun s k e => by
      cases (e₀ i m).symm.trans e
      have bi (j) (w : j ∈ S) : (b₆ j).entry i = keyed6 (cy 0) := by simp only [b₆, within, if_pos w]
      exact ⟨by rw [sp₀ i m]; rfl, (if_pos m).trans (bd₀ i m).symm, (lst i m).trans (bi i m).symm, fun j w => ⟨inE j ((ec₀ i m).subset w), (lst j ((ec₀ i m).subset w)).trans (bi j ((ec₀ i m).subset w)).symm⟩,
        by rw [e₁ i m]; rfl, by rw [e₁ i m]; rfl⟩) ⟨_, _, rfl, (if_pos m).trans (ec₁ i m).symm, (bd₁ i m).symm⟩ slim_blank) off
  obtain ⟨z₇, w₇, c₇, a, r₇, r₇', t₇, car₇, s₇, f₇, g₇⟩ := pass_new [] (p := p) (d := 6) (t := t) (b' := fun _ => {}) (E' := E') f hW hw t₆ nb hM rfl
    (fun _ m => m) car₆ (P' := Holding 0 fun j => .send (s₂ j) (k₂ j)) s₆ (fun i m _ _ h => by
      rw [joint_blank, marked_blank]
      exact late_inner (o := o) (q' := fun j => .send (s₂ j) (k₂ j)) (b := fun _ => {}) (b' := fun _ => {}) (E := E') (E' := E') (z := none) (fun d => d.2 m) h (v₁ i m) (l := 0) (fun s k e => by
        cases e
        exact ⟨by rw [sp₁ i m]; rfl, (bd₁ i m).symm, rfl, fun j w => ⟨inE j ((ec₁ i m).subset w), rfl⟩, by rw [e₂ i m]; rfl, by rw [e₂ i m]; rfl⟩)
        ⟨_, _, rfl, (if_pos m).trans (ec₂ i m).symm, (bd₂ i m).symm⟩ slim_blank) off
  obtain ⟨sum, list, hl, hsum, r₈⟩ := reply_ran (W := W) car₇ t false c₇
  have share : heldH (cy 0) 0 = cy 0 := by rw [heldH, Pi.zero_apply, zero_add, c0]
  have inner' (i) (m : i ∈ S) : ({ t := t, source := (0, 0), nonce := 0, memory := (a i).proc.memory } : Proc six).waits ∧ ∃ m', (∀ th',
      eval (needsAt (inner o) i (bare _ i) 1 z₇.1 th') (replied i t (a i).proc.memory (a i).share 1 0 (joint t (tagging t 7) false fun _ => {}) (handedTo t false (fun _ => {}) i)
        fun j => tagsAt (inner o) 0 z₇.1 E' (fun _ => {}) j i) = ((.sent {}, tagsAt (inner o) 0 th' E' (fun _ => {}) i), m', some (key', cy 0))) ∧
      m'.batch.isSome := by
    rw [joint_blank]
    exact (late_inner (q' := fun j => .send { echo := t.receivers } (k₃ j)) (b' := fun _ => {}) (fun d => d.2 m) (s₇ i m).2.2.1 (v₂ i m) (l := 0) (fun s k e => by
      cases e
      exact ⟨by rw [sp₂ i m]; rfl, (bd₂ i m).symm, rfl, fun j w => ⟨inE j ((ec₂ i m).subset w), rfl⟩, by rw [e₃ i m]; rfl, by rw [e₃ i m]; exact congrArg (fun x => some (key', x)) share.symm⟩)
      ⟨_, _, rfl, if_pos m, rfl⟩ slim_blank).imp_right fun ⟨m', a, b, _⟩ => ⟨m', a, b⟩
  choose! wt m' ev hb using inner'
  obtain ⟨y₁, d₁, a₁, z₁, q₁, u₁, -, w₁, -, p₁⟩ := answers (p := p) (d := 7) (s' := S) (b' := fun _ => {}) (y' := fun i => if i ∈ S then tagsAt (inner o) 0 _ E' (fun _ => {}) i else 0)
    (z := fun _ => some (key', cy 0)) f hW hw t₇ nb hM (fun i m => ⟨(s₇ i m).1, (s₇ i m).2.1, wt i m⟩) hl hsum rfl
    (fun i m => ⟨by rw [if_pos m]; exact ev i m _, hb i m, slim_blank⟩) fun j m => ⟨rfl, if_neg m⟩
  have one' {z : Option (Record six)} {y} (e : z.map (fun x => (x.1, x.2.1)) = some y) : z.toList.map (fun x => (x.1, x.2.1)) = [y] := by
    cases z <;> cases e; rfl
  refine ⟨y₁, d₁, (ran_then o r₆).trans ((ran_then o r₆').trans ((ran_then o r₇).trans ((ran_then o r₇').trans ((ran_then o r₈).trans q₁)))), u₁,
    fun i m => (p₁ i m).2.1, fun i => ⟨?_, fun m => ?_, fun p' n => ?_⟩, fun i r => ?_⟩
  · rw [w₁.desk]; split_ifs with m
    · dsimp only; rw [List.map_append, one' (p₁ i m).2.2.1, (f₇ i).1, (f₆ i).1]
    · rw [(f₇ i).1, (f₆ i).1, List.append_nil]
  · rw [w₁.desk, if_neg m, (f₇ i).1, (f₆ i).1]
  · rw [w₁.desk, ← (f₆ i).2 p' n, ← (f₇ i).2 p' n]; split_ifs
    exacts [update_of_ne n .., rfl]
  · rw [w₁.ages, g₇, g₆]
    by_cases m : i ∈ S
    · rw [if_pos m, adds, (p₁ i m).1, (s₇ i m).2.2.2]
      have m' : i ∈ t.receivers := m
      by_cases v : (1 : Dig) = r <;> simp [m, m', v, Option.filter]
    · have m' : i ∉ t.receivers := m
      simp [m, m']
/-- The body of the claim. -/
def Moved (G : Setup) (W : Wire G) (dec : Bytes → Inner G) (o : Tables G) (N : ℕ) (S : Finset (Party G)) (key key' : KeyInfo) (rid : Dig) (c c' : ℕ → Vals) : Prop :=
  G.Ok ∧ G.corrupt = ∅ ∧ W.Undoes dec ∧ (S ⊆ G.members 0 ∧ #S = G.threshold 0 ∧ #S ≤ 2 * G.f 0) ∧ (G.members 1).Nonempty ∧ key.committee = 0 ∧ key'.committee = 1 ∧
  (key'.keyNo, key'.rho, key'.t) = (key.keyNo, key.rho, key.t) ∧ c 0 = c' 0 ∧ ∀ o', Akin o o' →
  ∃ y ∈ (fixed o' ((model W).play G.corrupt fun _ => moving W dec N S)).support, Budget y.2.log ∧ Capped y.2.log ∧ Keys.Stored y.2.log key ∧ Keys.Stored y.2.log key' ∧
    (∀ i ∈ S, (y.1.1 i).word matches .sealed _ ∧ (y.1.1 i).mark = some (.reshare S key 1, rid, 4)) ∧
    (∀ i ∈ G.members 0, ((y.2.state i).2.records.lookup key).isSome ∧ ∀ z ∈ (y.2.state i).2.records, z.2.1 = curve (G.f 0) c (G.point i)) ∧
    (∀ i ∈ G.members 1, (y.1.2.1 i).stored = some key' ∧ (y.2.state i).2.records ≠ [] ∧
      ∀ z ∈ (y.2.state i).2.records, (z.1, z.2.1) = (key', curve (G.f 1) c' (G.point i))) ∧
    ∀ i ∈ G.members 1, (y.1.2.2 i).stored = some key' ∧ ¬ Good y.2.log i rid
theorem moved : ∃ W dec T N key key' c c', N ≤ 23 ∧ Moved six W dec (table Chain.table T 0) N olds key key' 1 c c' := by
  obtain ⟨key, cy, W, dec, T, N, R, ⟨home, -, len⟩, c0, hW, held, bare', made⟩ := made_on
  let t := short key
  let key' : KeyInfo := { key with runNo := code 1, committee := 1 }
  let M (t' : Task six) (rid : Dig) := t' = .keygen 0 ∧ rid = 0 ∨ t' = t ∧ rid = 1
  let i₀ : Party six := ⟨0, by decide⟩; let i₁ : Party six := ⟨3, by decide⟩
  have h₀ : i₀ ∈ six.members 0 := by decide
  have h₁ : i₁ ∈ six.members 1 := by decide
  have o₀ : i₀ ∈ olds := by decide
  refine ⟨W, dec, T, N, key, key', cy, fun k => if k = 0 then cy 0 else 0, len, six_ok, rfl, hW, ⟨by decide, by decide, by decide⟩, ⟨i₁, h₁⟩,
    home, rfl, rfl, (if_pos rfl).symm, fun o like => ?_⟩
  obtain ⟨x₀, c₀, d, P, b, E, r₀, n₀⟩ := made o like M (.inl ⟨rfl, rfl⟩)
  have f := akin_flat like
  have hw := akin_wide like
  have hM : M t 1 := .inr ⟨rfl, rfl⟩
  have look {c : Config (layered W)} (e : ∀ i, (c.state i).2.records.map (fun z => (z.1, z.2.1)) = R i) (j) (m : j ∈ six.members 0) :=
    look_up (l := (c.state j).2.records) (e j ▸ (held j m).1) (e j ▸ (held j m).2)
  obtain ⟨x, c₅, q, v, r₅, n₅, last⟩ := six_rounds f hW hw n₀.tidy home c0 hM (akin_name like _)
    (fun _ _ _ => (akin_streams like ..).trans (if_neg one_ne)) n₀.recs n₀.free
    (fun i r => ⟨(n₀.line i r).1, fun k m => have z : r = 0 := ((n₀.line i r).2 k m).1.elim id id; ⟨.inl z, fun e => (one_ne (e.symm.trans z)).elim⟩⟩) (look n₀.recs)
  have apart (j) (m : j ∈ six.members 0) : j ∉ t.receivers := by show j ∉ six.members 1; revert j; decide
  have apart' (j) (m : j ∈ six.members 1) : j ∉ six.members 0 := fun w => apart j w m
  let S := t.receivers
  have : Nonempty (Seat six) := ⟨⟨{ t := t, source := (0, 0), nonce := 0 }, fun _ => none, 0, 0⟩⟩
  choose! a ha st pm sh ag using fun i (m : i ∈ S) => n₅.seat i (mem_union_right _ m) fun e => e.2.1 m
  obtain ⟨c₆, r₆, w₆⟩ := ran_toEach (s := S) (x := fun _ => .copy 1 2) (y := fun _ => {})
    (d := fun i => { (c₅.state i).2 with procs := update (c₅.state i).2.procs 2 (some (a i)) }) f n₅.tidy.clear fun i m => by
      simp only [stepAt, Desk.step, Hop.eval_pure, n₅.free i 2 (by decide), if_true, ha i m]
  have t₆ := n₅.tidy.went w₆ (fun _ _ => nofun) fun i _ => ⟨n₅.tidy.armed i, fun _ => .inl⟩
  obtain ⟨y₁, d₁, q₁, u₁, p₁, f₁, g₁⟩ := last_rounds (a₅ := a) f hW hw t₆ c0 hM 1 n₅.carry (fun i m => ⟨by
    rw [w₆.desk, if_pos m]; dsimp only; rw [update_of_ne (by decide), ha i m], st i m, pm i m m, ag i m⟩) last
  obtain ⟨y₂, d₂, q₂, u₂, p₂, f₂, g₂⟩ := last_rounds (a₅ := a) f hW hw u₁ c0 hM 2 n₅.carry (fun i m => ⟨by
    rw [(f₁ i).2.2 2 (by decide), w₆.desk, if_pos m]; dsimp only; rw [update_self], st i m, pm i m m, ag i m⟩) last
  have run : ran o (moving W dec N olds) ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩ = ((x.2, y₁, y₂), d₂) := by
    refine (ran_then o r₀).trans ?_
    rw [find_one (b := key) (fun i y m => by rw [(n₀.said i).1] at m; split_ifs at m <;> cases m; rfl)
      ⟨i₀, List.mem_finRange _, (n₀.said i₀).1.trans (if_pos h₀)⟩]
    exact (ran_then o r₅).trans ((ran_then o r₆).trans ((ran_then o q₁).trans ((ran_then o q₂).trans rfl)))
  have recs₆ (j) : (c₆.state j).2.records = (c₅.state j).2.records := by rw [w₆.desk]; split_ifs <;> rfl
  have ages₆ (j r) : ages c₆.log j r = ages c₅.log j r := by rw [w₆.ages]; split_ifs <;> rfl
  have kept (j) (m : j ∈ six.members 0) : (d₂.state j).2.records = (c₅.state j).2.records ∧ ∀ r, ages d₂.log j r = ages c₅.log j r := by
    have n : j ∉ S := apart j m
    exact ⟨by rw [(f₂ j).2.1 n, (f₁ j).2.1 n, recs₆], fun r => by rw [g₂, g₁, if_neg fun w => n w.1, ages₆]; rfl⟩
  have fresh (j) (m : j ∈ S) : ∃ l, (d₂.state j).2.records.map (fun z => (z.1, z.2.1)) = (key', cy 0) :: l ∧ ∀ y ∈ l, y = (key', cy 0) :=
    ⟨[(key', cy 0)], by rw [(f₂ j).1, (f₁ j).1, if_pos m, recs₆, n₅.recs, bare' j (apart' j m)]; rfl, fun _ => List.mem_singleton.1⟩
  have one (P : Dig → Prop) (x) (h : ∀ y, P y → y = x) : {y | P y}.ncard ≤ 1 := (Set.ncard_le_ncard (t := {x}) h).trans (Set.ncard_singleton x).le
  refine ⟨_, play_mem rfl _, ?_⟩
  rw [run]
  refine ⟨fun t' rid w => ?_, ⟨one _ 0 fun y ⟨_, w⟩ => ?_, one _ 1 fun y ⟨_, _, _, w⟩ => ?_⟩, ?_, ?_, fun i m => ⟨?_, (n₅.said i).2 (show i ∈ everyone t from mem_union_left _ m)⟩,
    fun i m => ⟨?_, fun z w => ?_⟩,
    fun i m => ⟨p₁ i m, fun e => ?_, fun z w => ?_⟩, fun i m => ⟨p₂ i m, fun g => ?_⟩⟩
  · rcases u₂.marks t' rid w with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨i₀, h₀, u₂.clear.clean _, (kept i₀ h₀).2 0 ▸ (n₅.line i₀ 0).1⟩
    · exact ⟨i₀, show i₀ ∈ everyone t from mem_union_left _ o₀, u₂.clear.clean _, (kept i₀ h₀).2 1 ▸ (n₅.line i₀ 1).1⟩
  · exact (u₂.marks _ y w).elim (·.2) (nomatch ·.1)
  · exact (u₂.marks _ y w).elim (nomatch ·.1) (·.2)
  · obtain ⟨κ, e⟩ := look n₅.recs i₀ h₀
    exact u₂.stored i₀ _ ((kept i₀ h₀).1 ▸ lookup_mem e)
  · obtain ⟨l, e, -⟩ := fresh i₁ h₁
    obtain ⟨z, m, e⟩ := List.mem_map.1 (e.symm ▸ List.mem_cons_self : (key', cy 0) ∈ (d₂.state i₁).2.records.map fun z => (z.1, z.2.1))
    exact (show z.1 = key' from congrArg Prod.fst e) ▸ u₂.stored i₁ z m
  · obtain ⟨_, _, _, e, -⟩ := (if_neg (by decide)).mp ((if_pos (show i ∈ everyone t from mem_union_left _ m)).mp (n₅.carry i))
    dsimp only; rw [e]
  · obtain ⟨κ, e⟩ := look n₅.recs i m
    dsimp only; rw [(kept i m).1, e]; rfl
  · exact (held i m).1 (z.1, z.2.1) (n₅.recs i ▸ List.mem_map.2 ⟨z, (kept i m).1 ▸ w, rfl⟩)
  · obtain ⟨l, e', -⟩ := fresh i m
    rw [show (d₂.state i).2.records = [] from e] at e'; cases e'
  · obtain ⟨l, e, al⟩ := fresh i m
    have : (z.1, z.2.1) ∈ (key', cy 0) :: l := e ▸ List.mem_map.2 ⟨z, w, rfl⟩
    rw [show curve (six.f 1) (fun k => if k = 0 then cy 0 else 0) (six.point i) = cy 0 by simp [curve]]
    exact (List.mem_cons.1 this).elim id (al _)
  · have := g.2
    rw [g₂, g₁, if_pos ⟨m, rfl⟩] at this
    simp at this
theorem _root_.MoulinHelped.Sealed.Keys.hands : Hands := let ⟨W, dec, _, _, key, key', c, c', _, h⟩ := moved; ⟨six, W, dec, _, _, _, key, key', _, c, c', h⟩
end MoulinHelped.Sealed.Keys.Seen
