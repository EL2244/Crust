import MoulinMajority.Sealed.Keys.Witness.HandsKey
import MoulinMajority.Sealed.Keys.Witness.HandsMove
/-! # A key moves to a new committee under the layer -/
noncomputable section
namespace MoulinMajority.Sealed.Keys.Seen
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval)
open MoulinMajority.Sessions (types Memory)
open MoulinMajority.Sealed.Seen (needsAt tagsAt On sent put_at Stand)
open MoulinMajority.Witness hiding honest Keys Ready Signs Hands Stored Named
open Shared.Games Moulin.Proof
variable {W : Wire (trio 2)} {o : Tables (trio 2)} {dec : Bytes → Inner (trio 2)} {M : Task (trio 2) → Dig → Prop} {key : KeyInfo} {cy : ℕ → Vals}
  {c : Config (layered W)}

/-- Rounds 1 to 6. After them each new party is about to store the share 0 on an empty reply. -/
theorem six_rounds (f : Flat o) (hW : Undoes W dec) (hw : ∀ x, wideOf (o (.inr (.wide x))) = 0) (h : Tidy M c) (home : key.committee = 0) (c0 : cy 0 = 0)
    (hM : M (th key) 1) (name : ∀ u, o (.inl (.inr (.hash (.rid (th key) u)))) = (1 : Dig))
    (hT : ∀ q a b, o (.inl (.inr (.streams (o (.inl (.inr (.keyed 0 (.run 1 q))))) a b))) = (0 : Table (trio 2)) a b) {R}
    (recs : ∀ i, (c.state i).2.records.map (fun z => (z.1, z.2.1)) = R i) (free : ∀ i q, 1 ≤ q → (c.state i).2.procs q = none)
    (line : ∀ i r, (ages c.log i r).Nodup ∧ ∀ k ∈ ages c.log i r, (r = 0 ∨ r = 1) ∧ (r = 1 → k < 0))
    (old : ∀ j ∈ (trio 2).members 0, ∃ κ, (c.state j).2.records.lookup key = some (curve 1 cy ((trio 2).point j), κ)) :
    ∃ x c' u q v, ran o (meetOn W 1 (th key) >>= roundsOn W dec 1 (th key) 4) c = (x, c') ∧
      Now o dec 1 (th key) 1 5 M (Holding u q) v (fun _ => {}) (fun _ => everyone (th key)) R (fun _ => none) c' x ∧
      ∀ j ∈ (trio 2).members 1, EveryL Calm1H Served (q j) ∧ ∃ s k sh k', q j = .send s k ∧ s.spread = false ∧ s.body (u j) = {} ∧ s.echo = everyone (th key) ∧
        k {} 0 = .ask (.store { key with runNo := code 1, committee := 1 } sh) (fun _ => .send { echo := (th key).receivers } k') ∧ sh (u j) = 0 := by
  let t := th key
  have all : everyone t = univ := trio2_union
  have hne : t.receivers ≠ ∅ := by show (trio 2).members 1 ≠ ∅; decide
  let v (j) : Vals := if j ∈ (trio 2).members 0 then curve 1 cy ((trio 2).point j) else 0
  let u (j) : OutputShares := fun x => if j ∈ (trio 2).members 0 ∧ x = .key then v j else 0
  choose K₀ k₁ k₂ e₀ e₁ e₂ e₃ using hand_opens hne
  obtain ⟨x₁, c₁, r₁, b₁⟩ := meet_on (W := W) (dec := dec) (p := 1) (t := t) f h (More.th_ok home) nofun hM name hT recs free line (v := v) (fun i _ => by
    unfold Desk.holds; split_ifs with m
    · obtain ⟨κ, e⟩ := old i m; exact ⟨κ, e.trans (by rw [show v i = _ from if_pos m])⟩
    · exact ⟨_, by rw [show v i = 0 from if_neg m]⟩) fun j => ⟨_, e₀ j, e₁ j⟩
  have deal (j) : ({ deal := fun b => t.plan.entry t j ⟨fun _ => (0, 0), 0, 0⟩ b } : Message (trio 2)) = {} :=
    congrArg (fun z => ({ deal := z } : Message (trio 2))) (funext₂ fun b i => entry_zeroK t t.plan j i _ rfl b)
  obtain ⟨x₂, c₂, r₂, b₂⟩ := round_all f hW hw rfl all hM (by decide) (b₁.mono (P' := fun j => Bare _ (k₁ j) j) (b' := fun _ => {})
      (fun j _ m e => ⟨_, e, rfl, rfl, rfl, rfl⟩) (funext fun j => (if_pos (all ▸ mem_univ j)).trans (deal j)) rfl rfl rfl)
    (P' := fun j => Bare { echo := everyone t, step := .commit } (k₂ j) j) (b' := fun _ => {}) (E' := fun _ => everyone t) fun i m h => by
      obtain ⟨wt, a, hi, ow, z⟩ := bare_step (o := o) (t := t) (rid := 1) (th := x₁.1) (v := v i) (E := fun _ => ∅) rfl h rfl (deal i) fun _ => id
      exact ⟨wt, { batch := some { a with wait := some (k₂ i), log := ({ echo := everyone t, step := .commit }, {}) :: a.log } }, fun th' => ((z th').1 _ _ (e₂ i)).trans (by rw [sent keyed_bare false hi (E := fun _ => everyone t) (b := fun _ => {}) rfl rfl]),
        rfl, slim_blank, _, rfl, hi, ow, rfl, rfl⟩
  let b₃ (j) := (sent0 t j).body (u j)
  let y := joint t (everyone t) false b₃
  obtain ⟨cx, hx⟩ := fit_zero_some (trio 2).point t.parties t.f
  have x0 : cx 0 = 0 := fit_zero_at _ _ (trio2_inj 0) (trio2_le 0) _ (by show (3 - 1) / 2 + 1 ≤ #((trio 2).members 0); decide) (fun _ _ => rfl) hx
  obtain ⟨cz, hz⟩ := fit_zero_some (trio 2).point t.receivers ((trio 2).f 1)
  have z0 : cz 0 = 0 := fit_zero_at _ _ (trio2_inj 1) (trio2_le 1) _ (by show (3 - 1) / 2 + 1 ≤ #((trio 2).members 1); decide) (fun _ _ => rfl) hz
  have tail : skip (2944, 1280) y.sum = 0 := by
    have one (j) (k) : skip (2944, 1280) (b₃ j).sum k = 0 := by
      simp only [b₃, sent0]; split_ifs with m
      · simp [skip, cut, heldH, m, cat, u]
      · simp [skip]
    funext k
    refine Eq.trans (b := ∑ j ∈ t.parties, skip (2944, 1280) (b₃ j).sum k) ?_ (sum_eq_zero fun j _ => one j k)
    simp only [y, joint, skip, Finset.sum_apply]; ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  have head : cut (2944, 1280) y.sum = 0 := by
    have := More.sum_four (key := key) c0 (own := u) fun j m => ⟨by simp [u, v, m], by simp [u], by simp [u]⟩
    rwa [show (th key).dealers.toFinset = t.parties from sort_toFinset _ _] at this
  choose p₀ g₀ p₁ g₁ p₂ g₂ g₃ using fun j => hand_steps (t := t) key 1 (code 1) j y y.list hx hz (by
    rw [x0, z0, ResharingField.wide_zero, sub_zero, fitSum_zero_w _ _ tail])
  have v₀ (j) : EveryL Calm1H Served (.send (sent0 t j) (p₀ j)) := g₀ j ▸ everyH_handQ _ key 1 j (code 1)
  have v₁ (j) : EveryL Calm1H Served (.send (sent1 t j) (p₁ j)) := g₁ j ▸ (v₀ j).2 _ _
  have v₂ (j) : EveryL Calm1H Served (.send (sent2 t j (ResharingField.wide (cx 0))) (p₂ j)) := g₂ j ▸ (v₁ j).2 _ _
  have coin (j) : (sent1 t j).body (u j) = {} := congrArg (fun z => ({ entry := z } : Message (trio 2))) (funext fun _ => by simp [u])
  have sums (j) : (sent2 t j (ResharingField.wide (cx 0))).body (u j) = {} := congrArg (fun z => ({ entry := z } : Message (trio 2))) (funext fun _ => by
    rw [x0, ResharingField.wide_zero]
    split_ifs
    · refine fitSum_zero_w _ _ ?_
      unfold heldH; split_ifs <;> funext k <;> simp [u, skip, cat]
    · rfl)
  obtain ⟨x₃, c₃, r₃, b₃'⟩ := round_all f hW hw rfl all hM (by decide) b₂ (P' := Holding u fun j => .send (sent0 t j) (p₀ j)) (b' := b₃) (E' := fun _ => ∅) fun i m h => by
    obtain ⟨wt, a, hi, ow, z⟩ := bare_step (o := o) (t := t) (rid := 1) (th := x₂.1) (v := v i) (E := fun _ => everyone t) rfl h rfl rfl fun _ => id
    refine ⟨wt, ⟨some a, update m.phases 0 (some ⟨i, a.transcript, u i, [(sent0 t i, b₃ i)], some (p₀ i), none⟩)⟩, fun th' => ((z th').2 _ (e₃ i)).trans ?_, rfl,
      (on_resharing t i key 1 0).1 _ ⟨by simp [u, cut_zero'], by simp [u, cut_zero']⟩, _, _, _, rfl, put_at .., rfl, rfl, rfl, rfl, rfl⟩
    rw [entered_zero ow, show handQ _ key 1 i (code 1) = _ from g₀ i]
    exact eval_onward (s := sent0 t i) (k := p₀ i) _ (v₀ i) rfl rfl (E := fun _ => ∅) (b := b₃) rfl rfl
  obtain ⟨x₄, c₄, r₄, b₄⟩ := round_all f hW hw rfl all hM (by decide) b₃' (P' := Holding u fun j => .send (sent1 t j) (p₁ j)) (b' := fun _ => {})
    (E' := fun _ => t.parties) fun i m h => late_inner (q' := fun j => .send (sent1 t j) (p₁ j)) h (v₀ i) (l := y.list) (z := none) (b' := fun _ => {}) (E' := fun _ => t.parties) (fun s k e => by
      cases e; exact ⟨rfl, rfl, if_pos ⟨all ▸ mem_univ i, nofun⟩, nofun, by rw [g₁]; rfl, by rw [g₁]; rfl⟩) ⟨_, _, rfl, rfl, (coin i).symm⟩ slim_blank
  obtain ⟨x₅, c₅, r₅, b₅⟩ := round_all f hW hw rfl all hM (by decide) b₄ (P' := Holding u fun j => .send (sent2 t j (ResharingField.wide (cx 0))) (p₂ j))
    (b' := fun _ => {}) (E' := fun _ => everyone t) fun i m h => by
      rw [joint_blank]
      exact late_inner (q' := fun j => .send (sent2 t j (ResharingField.wide (cx 0))) (p₂ j)) h (v₁ i) (l := 0) (z := none)
        (b := fun _ => {}) (b' := fun _ => {}) (E' := fun _ => everyone t) (fun s k e => by
        cases e; exact ⟨rfl, (coin i).symm, rfl, fun _ m => ⟨m, rfl⟩, by rw [g₂]; rfl, by rw [g₂]; rfl⟩) ⟨_, _, rfl, rfl, (sums i).symm⟩ slim_blank
  refine ⟨x₅, c₅, u, _, v, (ran_then o r₁).trans ((ran_then o ((ran_then o ((ran_then o ((ran_then o (ran_pure o _ _)).trans r₂)).trans r₃)).trans r₄)).trans r₅), b₅,
    fun j m => ⟨v₂ j, ?_⟩⟩
  obtain ⟨k', e⟩ := g₃ j m
  exact ⟨_, _, _, k', rfl, rfl, sums j, rfl, e, by rw [show u j .keyMask = 0 by simp [u], zero_add, head]⟩
theorem find_one {α β : Type} {l : List α} {f : α → Option β} {b} (h : ∀ a, ∀ y ∈ f a, y = b) (h' : ∃ a ∈ l, f a = some b) : l.findSome? f = some b := by
  cases e : l.findSome? f with
  | none => obtain ⟨a, m, u⟩ := h'; cases (List.findSome?_eq_none_iff.1 e a m).symm.trans u
  | some y => obtain ⟨a, -, u⟩ := List.exists_of_findSome?_eq_some e; rw [h a y u]
theorem _root_.MoulinMajority.Sealed.Keys.hands : Hands := by
  obtain ⟨key, cy, W, dec, T, N, R, home, c0, hW, held, bare', made⟩ := made_on
  let t := th key
  let key' : KeyInfo := { key with runNo := code 1, committee := 1 }
  let M (t' : Task (trio 2)) (rid : Dig) := t' = .keygen 0 ∧ rid = 0 ∨ t' = t ∧ rid = 1
  let i₀ : Party (trio 2) := ⟨0, by decide⟩; let i₁ : Party (trio 2) := ⟨3, by decide⟩
  have h₀ : i₀ ∈ (trio 2).members 0 := by decide
  have h₁ : i₁ ∈ (trio 2).members 1 := by decide
  refine ⟨trio 2, W, dec, table Chain.table T 0, N, key, key', 1, cy, fun _ => 0, trio_ok 2, rfl, hW, ⟨i₀, h₀⟩, ⟨i₁, h₁⟩, home, rfl, rfl, c0, fun o like => ?_⟩
  obtain ⟨x₀, c₀, d, P, b, E, r₀, n₀⟩ := made o like M (.inl ⟨rfl, rfl⟩)
  have f := akin_flat like
  have hw := akin_wide like
  have hM : M t 1 := .inr ⟨rfl, rfl⟩
  have look {c : Config (layered W)} (e : ∀ i, (c.state i).2.records.map (fun z => (z.1, z.2.1)) = R i) (j) (m : j ∈ (trio 2).members 0) :=
    look_up (l := (c.state j).2.records) (e j ▸ (held j m).1) (e j ▸ (held j m).2)
  obtain ⟨x, c₅, u, q, v, r₅, n₅, last⟩ := six_rounds f hW hw n₀.tidy home c0 hM (akin_name like _)
    (fun _ _ _ => (akin_streams like ..).trans (if_neg one_ne)) n₀.recs n₀.free
    (fun i r => ⟨(n₀.line i r).1, fun k m => have z : r = 0 := ((n₀.line i r).2 k m).1.elim id id; ⟨.inl z, fun e => (one_ne (e.symm.trans z)).elim⟩⟩) (look n₀.recs)
  have all : everyone t = univ := trio2_union
  have apart (j) (m : j ∈ (trio 2).members 0) : j ∉ t.receivers := by show j ∉ (trio 2).members 1; revert j; decide
  have apart' (j) (m : j ∈ (trio 2).members 1) : j ∉ (trio 2).members 0 := fun w => apart j w m
  obtain ⟨sum, list, hl, hsum, r₆⟩ := reply_ran (W := W) n₅.carry t false c₅
  have : Nonempty (Memory (trio 2)) := ⟨{}⟩
  have : Nonempty (Seat (trio 2)) := ⟨⟨{ t := t, source := (0, 0), nonce := 0 }, fun _ => none, 0, 0⟩⟩
  choose! a ha st pm sh ag using fun i (m : i ∈ t.receivers) => n₅.seat i (all ▸ mem_univ i) fun e => e.2.1 m
  obtain ⟨c₆, r₇, w₆⟩ := ran_toEach (s := t.receivers) (x := fun _ => .copy 1 2) (y := fun _ => {})
    (d := fun i => { (c₅.state i).2 with procs := update (c₅.state i).2.procs 2 (some (a i)) }) f n₅.tidy.clear fun i m => by
      simp only [stepAt, Desk.step, Hop.eval_pure, n₅.free i 2 (by decide), if_true, ha i m]
  have t₆ := n₅.tidy.went w₆ (fun _ _ => nofun) fun i _ => ⟨n₅.tidy.armed i, fun _ => .inl⟩
  let E' : Party (trio 2) → Finset (Party (trio 2)) := within t.receivers ∅ fun _ => t.receivers
  have inner' (i) (m : i ∈ t.receivers) : ({ t := t, source := (0, 0), nonce := 0, memory := (a i).proc.memory } : Proc (trio 2)).waits ∧ ∃ m', (∀ th',
      eval (needsAt (inner o) i (bare _ i) 1 x.1 th') (replied i t (a i).proc.memory (a i).share 1 0 (joint t (everyone t) false fun _ => {}) (handedTo t false (fun _ => {}) i)
        fun j => tagsAt (inner o) 0 x.1 (fun _ => everyone t) (fun _ => {}) j i) = ((.sent {}, tagsAt (inner o) 0 th' E' (fun _ => {}) i), m', some (key', 0))) ∧
      m'.batch.isSome := by
    obtain ⟨ev, s, k, z, k', e, sp, bd, ec, nx, z0⟩ := last i m
    rw [joint_blank]
    exact (late_inner (q' := fun _ => .send { echo := t.receivers } k') (b' := fun _ => {}) (pm i m) ev (l := 0) (fun s' k'' e' => by
      cases e.symm.trans e'
      exact ⟨by rw [sp]; rfl, bd.symm, rfl, fun _ w => ⟨ec ▸ w, rfl⟩, by rw [nx]; rfl, by rw [nx, ← z0]; rfl⟩) ⟨_, _, rfl, if_pos m, rfl⟩ slim_blank).imp_right
      fun ⟨m', a, b, _⟩ => ⟨m', a, b⟩
  choose! wt m' ev hb using inner'
  have give (p) (c : Config (layered W)) (h : Tidy M c) (ha : ∀ i ∈ t.receivers, (c.state i).2.procs p = some (a i)) :=
    answers (p := p) (d := 5) (b' := fun _ => {}) (y' := tagsAt (inner o) 0 _ E' fun _ => {}) (z := fun _ => some (key', 0)) f hW hw h (show t.receivers = _ from rfl) (fun _ _ _ (e : th key = _) => nomatch e) hM
      (fun i m => ⟨ha i m, st i m, wt i m⟩) hl (fun i _ => hsum i (all ▸ mem_univ i)) rfl (fun i m => ⟨ev i m _, hb i m, slim_blank⟩)
      fun j m => ⟨rfl, if_neg (by rw [show E' j = ∅ from if_neg m]; exact notMem_empty _)⟩
  obtain ⟨y₇, c₇, a₇, z₇, r₈, t₇, -, w₇, -, s₇⟩ := give 1 c₆ t₆ fun i m => by rw [w₆.desk, if_pos m]; dsimp only; rw [update_of_ne (by decide), ha i m]
  obtain ⟨y₈, c₈, a₈, z₈, r₉, t₈, -, w₈, -, s₈⟩ := give 2 c₇ t₇ fun i m => by
    rw [w₇.desk, if_pos m]; dsimp only; rw [update_of_ne (by decide), w₆.desk, if_pos m]; dsimp only; rw [update_self]
  have run : ran o (moving W dec N) ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩ = ((x.2, y₇, y₈), c₈) := by
    refine (ran_then o r₀).trans ?_
    rw [find_one (b := key) (fun i y m => by rw [(n₀.said i).1] at m; split_ifs at m <;> cases m; rfl)
      ⟨i₀, List.mem_finRange _, (n₀.said i₀).1.trans (if_pos h₀)⟩]
    exact (ran_then o r₅).trans ((ran_then o r₆).trans ((ran_then o r₇).trans ((ran_then o r₈).trans ((ran_then o r₉).trans rfl))))
  have kept (j) (m : j ∈ (trio 2).members 0) : (c₈.state j).2 = (c₅.state j).2 ∧ ∀ r, ages c₈.log j r = ages c₅.log j r :=
    ⟨by rw [w₈.desk, if_neg (apart j m), w₇.desk, if_neg (apart j m), w₆.desk, if_neg (apart j m)],
      fun r => by rw [w₈.ages, if_neg (apart j m), w₇.ages, if_neg (apart j m), w₆.ages, if_neg (apart j m)]; rfl⟩
  have fresh (j) (m : j ∈ (trio 2).members 1) : (c₈.state j).2.records.map (fun z => (z.1, z.2.1)) = [(key', 0), (key', 0)] := by
    have one {z : Option (Record (trio 2))} {y} (e : z.map (fun x => (x.1, x.2.1)) = some y) : z.toList.map (fun x => (x.1, x.2.1)) = [y] := by
      cases z <;> cases e; rfl
    have m' : j ∈ t.receivers := m
    rw [w₈.desk, if_pos m']; dsimp only
    rw [w₇.desk, if_pos m']; dsimp only
    rw [w₆.desk, if_pos m', List.map_append, List.map_append, one (s₇ j m).2.2.1, one (s₈ j m).2.2.1]; dsimp only
    rw [n₅.recs, bare' j (apart' j m)]; rfl
  have one (P : Dig → Prop) (x) (h : ∀ y, P y → y = x) : {y | P y}.ncard ≤ 1 := (Set.ncard_le_ncard (t := {x}) h).trans (Set.ncard_singleton x).le
  refine ⟨_, play_mem rfl _, ?_⟩
  rw [run]
  refine ⟨fun t' rid w => ?_, ⟨one _ 0 fun y ⟨_, w⟩ => ?_, one _ 1 fun y ⟨_, _, _, w⟩ => ?_⟩, ?_, ?_, fun i m => ⟨?_, (n₅.said i).2 (all ▸ mem_univ i), ?_⟩,
    fun i m => ⟨(s₇ i m).2.1, (s₈ i m).2.1, fun g => ?_, fun e => (by have := fresh i m; rw [show (c₈.state i).2.records = [] from e] at this; cases this), fun z w => ?_⟩⟩
  · have g (r) : Good c₈.log i₀ r := ⟨t₈.clear.clean _, (kept i₀ h₀).2 r ▸ (n₅.line i₀ r).1⟩
    rcases t₈.marks t' rid w with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [⟨i₀, mem_union_left _ h₀, g _⟩, ⟨i₀, mem_union_left _ h₀, g _⟩]
  · exact (t₈.marks _ y w).elim (·.2) (nomatch ·.1)
  · exact (t₈.marks _ y w).elim (nomatch ·.1) (·.2)
  · obtain ⟨κ, e⟩ := look n₅.recs i₀ h₀
    exact t₈.stored i₀ _ ((kept i₀ h₀).1 ▸ lookup_mem e)
  · obtain ⟨z, m, e⟩ := List.mem_map.1 ((fresh i₁ h₁).symm ▸ List.mem_cons_self : (key', (0 : Vals)) ∈ (c₈.state i₁).2.records.map fun z => (z.1, z.2.1))
    exact (show z.1 = key' from congrArg Prod.fst e) ▸ t₈.stored i₁ z m
  · obtain ⟨_, _, _, e, -⟩ := (if_neg (by decide)).mp ((if_pos (all ▸ mem_univ i)).mp (n₅.carry i))
    dsimp only; rw [e]
  · exact (kept i m).1 ▸ look n₅.recs i m
  · have m' : i ∈ t.receivers := m
    have := g.2
    rw [w₈.ages, if_pos m', w₇.ages, if_pos m', adds, adds, (s₇ i m).1, (s₈ i m).1] at this
    simp [Option.filter] at this
  · have : (z.1, z.2.1) ∈ [(key', (0 : Vals)), (key', 0)] := fresh i m ▸ List.mem_map.2 ⟨z, w, rfl⟩
    rw [show curve ((trio 2).f 1) (fun _ => (0 : Vals)) ((trio 2).point i) = 0 by simp [curve]]
    simpa using this
end MoulinMajority.Sealed.Keys.Seen
