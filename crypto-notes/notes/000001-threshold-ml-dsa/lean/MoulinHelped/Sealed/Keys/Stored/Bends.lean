import MoulinHelped.Sealed.Keys.Stored.Control
import MoulinHelped.Sealed.Keys.Stored.Made
import MoulinHelped.Sealed.Keys.Stored.Proof
import MoulinHelped.Sealed.Keys.Witness.Hands
import MoulinHelped.Sealed.Keys.Witness.Further
/-! # A resharing whose masked key is moved -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.Seen
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval fixed_bind fixed_map)
open MoulinMajority
open MoulinHelped.Sessions (types Memory)
open MoulinHelped.Sealed.Seen (needsAt tagsAt On sent put_at Stand)
open MoulinHelped.Witness hiding honest Keys Ready Signs Hands Stored Named
open Shared.Games Moulin.Proof

theorem round_bent {G : Setup} {W : Wire G} {o : Tables G} {dec p t rid d M c δ i₀} {b b' : Party G → Message G} (f : Flat o) (hW : W.Undoes dec)
    (hw : ∀ x, wideOf (o (.inr (.wide x))) = 0) (nb : ∀ S key K, t ≠ .batch S key K) (hM : M t rid)
    (h₀ : tagging t d = everyone t) (h₁ : tagging t (d + 1) = everyone t) (going : ∀ i, ¬ Ends t i d) {P P' : Party G → Memory G → Prop} {v : Party G → Vals}
    {E E' : Party G → Finset (Party G)} {R Z x} (h : Now o dec p t rid d M P v b E R Z c x)
    (step : ∀ i ∈ everyone t, ∀ m, P i m → ({ t := t, source := (0, 0), nonce := 0, memory := m } : Proc G).waits ∧ ∃ m', (∀ th',
      eval (needsAt (inner o) i (bare G i) rid x.1 th') (replied i t m (v i) rid 0 { joint t (everyone t) false b with sum := (joint t (everyone t) false b).sum + δ }
        (handedTo t false b i) fun j => tagsAt (inner o) 0 x.1 E b j i) =
        ((.sent (b' i), tagsAt (inner o) 0 th' E' b' i), m', none)) ∧ m'.batch.isSome ∧ Narrow (b' i) ∧ P' i m') (out : ∀ j ∉ everyone t, b' j = {} ∧ E' j = ∅) :
    ∃ x' c', ran o (bentOn W dec δ i₀ p t x) c = (x', c') ∧ Now o dec p t rid (d + 1) M P' v b' E' R (fun _ => none) c' x' := by
  obtain ⟨sum, list, hl, hsum, r₁⟩ := reply_ran h.carry t false c
  have : Nonempty (Memory G) := ⟨{}⟩
  have : Nonempty (Seat G) := ⟨⟨{ t := t, source := (0, 0), nonce := 0 }, fun _ => none, 0, 0⟩⟩
  choose! a ha st pm sh ag using fun i u => h.seat i u (going i)
  choose! wt m e hb slim pm' using fun i u => step i u _ (pm i u)
  obtain ⟨w', c', a', zz, r₂, tidy, car, went, off, fin⟩ := answers (b' := b') (z := fun _ => none) (m := m) (y' := tagsAt (inner o) 0 _ E' b') f hW hw h.tidy nb hM
    (fun i u => ⟨ha i u, st i u, wt i u⟩) hl (by rw [h₀]; exact hsum) (by rw [h₀]) (fun i u => ⟨by rw [sh i u]; exact e i u _, hb i u, slim i u⟩)
    fun j u => ⟨(out j u).1, if_neg (by rw [(out j u).2]; exact notMem_empty _)⟩
  refine ⟨(_, w'), c', (ran_then o r₁).trans ((ran_then o (c' := c) rfl).trans ((ran_then o r₂).trans rfl)), tidy,
    fun i u v => ⟨a' i, by rw [went.desk, if_pos u]; exact update_self .., (fin i u).2.2.2.2.2.2 v,
    (fin i u).2.2.2.2.1 ▸ pm' i u, (fin i u).2.2.2.1.trans (sh i u), by rw [(fin i u).2.2.2.2.2.1, ag i u]⟩, car h₁.symm, fun i => ?_, fun i q u => ?_,
    went_line went (fun i u => by rw [(fin i u).1, ag i u]) h.line, fun i => ⟨?_, fun u => by rw [(fin i u).1, ag i u]; rfl⟩⟩
  · rw [went.desk]; split_ifs with u
    · rw [List.map_append, h.recs, Option.map_eq_none_iff.1 (fin i u).2.2.1]; exact List.append_nil _
    · exact h.recs i
  · rw [went.desk]; split_ifs; exacts [(update_of_ne u.ne' ..).trans (h.free i q u), h.free i q u]
  · by_cases u : i ∈ everyone t; exacts [(fin i u).2.1, by dsimp only; rw [off i u]]
variable {W : Wire six} {o : Tables six} {dec : Bytes → Inner six} {M : Task six → Dig → Prop} {key : KeyInfo} {cy : ℕ → Vals}
  {c : Config (layered W)}
/-- Rounds 1 to 6. -/
theorem six_bent (f : Flat o) (hW : W.Undoes dec) (hw : ∀ x, wideOf (o (.inr (.wide x))) = 0) (h : Tidy M c) (home : key.committee = 0)
    (c0 : cut (5912, 2608) (cy 0) = cy 0) (hM : M (short key) 1) (name : ∀ u, o (.inl (.inr (.hash (.rid (short key) u)))) = (1 : Dig))
    (hT : ∀ q a b, o (.inl (.inr (.streams (o (.inl (.inr (.keyed 0 (.run 1 q))))) a b))) = (0 : Table six) a b) {R}
    (recs : ∀ i, (c.state i).2.records.map (fun z => (z.1, z.2.1)) = R i) (free : ∀ i q, 1 ≤ q → (c.state i).2.procs q = none)
    (line : ∀ i r, (ages c.log i r).Nodup ∧ ∀ k ∈ ages c.log i r, (r = 0 ∨ r = 1) ∧ (r = 1 → k < 0))
    (old : ∀ j ∈ six.members 0, ∃ κ, (c.state j).2.records.lookup key = some (curve 1 cy (six.point j), κ)) {δ} (hδ : cut (5912, 2608) δ = δ) (i₀) :
    let S := (short key).receivers
    ∃ x c' q v, ran o (meetOn W 1 (short key) >>= roundsOn W dec 1 (short key) 2 >>= bentOn W dec δ i₀ 1 (short key) >>= roundOn W dec 1 (short key) false) c = (x, c') ∧
      Now o dec 1 (short key) 1 5 M (fun j m => j ∈ S → Holding 0 q j m) v (within S {} fun _ => { entry := fun _ => keyed6 (cy 0 + δ) }) (within S ∅ fun _ => S) R (fun _ => none) c' x ∧
      ∀ j ∈ S, Ahead key (cy 0 + δ) q j := by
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
  let y₀ := joint t (everyone t) false b₃
  let y : Broadcast six := { y₀ with sum := y₀.sum + δ }
  have none₃ (j) (m : j ∉ olds) : b₃ j = {} := by
    have m' : j ∉ t.parties := m
    simp only [b₃, sent0, if_neg m', u1 j m, triples, Pi.zero_apply, element_zero, mul_zero, sub_zero, narrow_zero]
    exact congrArg (fun z => ({ sum := z } : Message six)) (by funext k; simp [cat, cut])
  have sum₀ : y₀.sum = cy 0 := by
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
  have sum : y.sum = cy 0 + δ := congrArg (· + δ) sum₀
  have rest : restH (cy 0 + δ) = 0 := by rw [← c0, ← hδ]; funext k; simp [restH, skip, cut]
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
  let s₁ (j) := listH t j 2 key.keyNo (heldH (cy 0 + δ)) (restH (cy 0 + δ)) (entryCoin 7)
  let s₂ (j) := listH t j 3 key.keyNo (heldH (cy 0 + δ)) (restH (cy 0 + δ)) (entryKey (heldH (cy 0 + δ)) moreH 0)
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
  obtain ⟨x₄, c₄, r₄, b₄⟩ := round_bent (δ := δ) (i₀ := i₀) f hW hw (fun _ _ _ (e : short key = _) => nomatch e) hM rfl rfl (fun _ e => absurd e.2.2 (by decide)) b₃'
      (P' := fun j m => (j ∈ S → Holding 0 (fun j => .send (s₁ j) (p₁ j)) j m) ∧ (j ∉ S → Idle 4 {} j m)) (b' := fun _ => {}) (E' := within S ∅ fun _ => S) (fun i mi m h => by
    have own : y.list i = (b₃ i).entry i := if_pos ⟨mi, nofun⟩
    by_cases w : i ∈ S
    · refine (late_inner (q' := fun j => .send (s₁ j) (p₁ j)) (fun d => d.2 w) (h.1 w) (v₀ i) (l := y.list) (z := none) (b' := fun _ => {}) (E' := within S ∅ fun _ => S)
        (fun s k e => ?_) ⟨_, _, rfl, (if_pos w).trans ts.symm, (coin i w).symm⟩ slim_blank).imp_right fun ⟨m', a, b, c, d⟩ => ⟨m', a, b, c, fun _ => d, fun n => (n w).elim⟩
      cases e; exact ⟨rfl, by simp only [b₃, u0 i w]; rfl, own, nofun, by rw [g₁ i w]; rfl, by rw [g₁ i w]; rfl⟩
    · exact (idle_inner (b' := fun _ => {}) (E' := within S ∅ fun _ => S) (gone i w) (h.2 w) (by decide) own (if_neg w) rfl).imp_right
        fun ⟨m', a, b, c, d⟩ => ⟨m', a, b, c, fun n => (w n).elim, fun _ => d⟩) fun j m => ⟨rfl, if_neg (mt (ins j) m)⟩
  obtain ⟨x₅, c₅, r₅, b₅⟩ := round_all f hW hw rfl hM (by decide) b₄ (P' := fun j m => j ∈ S → Holding 0 (fun j => .send (s₂ j) (p₂ j)) j m)
      (b' := within S {} fun _ => { entry := fun _ => keyed6 (cy 0 + δ) }) (E' := within S ∅ fun _ => S) (fun i _ m h => by
    rw [joint_blank]
    by_cases w : i ∈ S
    · have nar : Narrow ({ entry := fun _ => keyed6 (cy 0 + δ) } : Message six) := narrow_of (ends_zero _) (ends_zero _) fun _ =>
        (ends_cat _ _ (ends_cat _ _ (ends_narrow _))).mono (by norm_num) (by norm_num)
      refine (late_inner (q' := fun j => .send (s₂ j) (p₂ j)) (fun d => d.2 w) (h.1 w) (v₁ i w) (l := 0) (z := none) (b := fun _ => {})
        (b' := within S {} fun _ => { entry := fun _ => keyed6 (cy 0 + δ) }) (E' := within S ∅ fun _ => S)
        (fun s k e => ?_) ⟨_, _, rfl, (if_pos w).trans ts.symm, (if_pos w).trans (body i w ..).symm⟩ (by rw [within, if_pos w]; exact nar)).imp_right
        fun ⟨m', a, b, c, d⟩ => ⟨m', a, b, c, fun _ => d⟩
      cases e
      exact ⟨rfl, (coin i w).symm, rfl, fun j m => ⟨by rw [within, if_pos (ts ▸ m)]; exact ts ▸ m, rfl⟩, by rw [g₂ i w]; rfl, by rw [g₂ i w]; rfl⟩
    · exact (idle_inner (b := fun _ => {}) (b' := within S {} fun _ => { entry := fun _ => keyed6 (cy 0 + δ) }) (E' := within S ∅ fun _ => S) (gone i w) (h.2 w) le_rfl rfl
        (if_neg w) (if_neg w)).imp_right fun ⟨m', a, b, c, _⟩ => ⟨m', a, b, c, fun n => (w n).elim⟩) fun j m => ⟨if_neg (mt (ins j) m), if_neg (mt (ins j) m)⟩
  refine ⟨x₅, c₅, _, v, (ran_then o ((ran_then o ((ran_then o r₁).trans ((ran_then o ((ran_then o (ran_pure o _ _)).trans r₂)).trans r₃))).trans r₄)).trans r₅, b₅,
    fun j m => ⟨v₂ j m, _, _, rfl, rfl, ts, body j m .., fun y₂ l hl => ?_⟩⟩
  obtain ⟨c₂, h₂, e₂⟩ := cfit hl
  obtain ⟨p₃, g₃, next⟩ := next j m y₂ l c₂ h₂
  obtain ⟨p₄, g₄, next⟩ := next {} 0 cz hz
  obtain ⟨p₅, g₅⟩ := next {} 0 cz hz (by rw [z0, MoulinMajority.wide_zero])
  have one : element (keyed6 (cy 0 + δ)) 1 = 0 := by
    rw [keyed6, entryKey, show (1 : ℕ) = 0 + 1 from rfl, element_cat_succ, element_cat_zero, weighedBy_zero]; simp [element_zero]
  refine ⟨_, _, g₃, rfl, ts, (body j m ..).trans (blank ?_), _, _, g₄, rfl, ts, (body j m ..).trans (blank ?_), p₅, g₅⟩
  · simp [entryGap, e₂, one, rest, weighedBy_zero, element_zero, narrow_zero]
  · simp [entryTest, z0, rest, MoulinMajority.wide_zero, element_zero, narrow_zero]
theorem fixed_parted {G : Setup} {W : Wire G} (o : Tables G) (g : Config (layered W)) :
    fixed o (parted () g) = .pure (((kept g).Torn fun ρ => o (.inl (.inl (.a ρ)))) ∧ Budget g.log ∧ Capped g.log) := by
  have via {α : Type} (p : Box.X α) : fixed o (p.via fun z => .ask (.inl (.inl z)) .ret) = fixed (fun z => o (.inl (.inl z))) p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg q.bind (funext ih)
    | ask x k ih => exact ih _
  rw [parted, fixed_bind, via, LateNames.fixed_torn, PMF.pure_bind]
  exact congrArg PMF.pure (by rw [decide_eq_true_eq])
/-- A goal that holds after a path has a chance above 0. -/
theorem reached {G : Setup} {W : Wire G} {o} {p : Net W Unit} {win : Goal (layered W) Unit} {y} (my : y ∈ (fixed o ((model W).play G.corrupt fun _ => p)).support)
    (f : fixed o (win () y.2) = .pure True) : 0 < risk W win fun _ => p := by
  rw [risk, Model.adv, MoulinHelped.Threshold.pr_lazy]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Moulin.Base.Four.Wit.Walk.Walk.lazy (full o) (MoulinHelped.Witness.walk_of_mem_fixed o _ ?_) _ nofun))
    (PMF.apply_ne_top _ _)
  rw [fixed_map, Model.game, fixed_bind]
  refine (PMF.mem_support_map_iff ..).2 ⟨True, (PMF.mem_support_bind_iff ..).2 ⟨y, my, ?_⟩, by simp⟩
  show True ∈ (fixed o (win () y.2)).support
  rw [f]; exact (PMF.mem_support_pure_iff ..).2 rfl
theorem passes_nought (r : Row) : Moulin.Proof.Passes r 0 := by
  have p (n : ℕ) (j : Fin n) : Common.part (0 : Vec n ℤ) j = 0 := rfl
  have g : Moulin.Proof.gram r 0 = 0 := by funext k; simp [Moulin.Proof.gram, Moulin.Proof.paired, p, Shared.Gauss.times]
  simp [Moulin.Proof.Passes, gram', g, sides]
/-- Shares of a value in committee 0 and shares of the value plus δ in committee 1 are torn exactly if δ is not 0. -/
theorem torn_iff {l : Kept six} {A δ} {key' : KeyInfo} (home : key.committee = 0) (t0 : key.t = 0) (c0 : cut (2944, 1280) (cy 0) = 0) (tg : TrueTags (cy 0))
    (e' : key' = { key with runNo := code 1, committee := 1 })
    (h : ∀ x, x ∈ l ↔ x.1 ∈ six.members 0 ∧ x.2 = (key, curve 1 cy (six.point x.1)) ∨ x.1 ∈ six.members 1 ∧ x.2 = (key', cy 0 + δ)) : l.Torn A ↔ δ ≠ 0 := by
  have ne : key' ≠ key := fun e => by have := congrArg KeyInfo.committee e; rw [e', home] at this; cases this
  refine ⟨fun ⟨x, mx, n⟩ e => n ⟨0, cy 0, fun y my _ => ?_⟩, fun n => by_contra fun w => n ?_⟩
  · have one (z) (mz : z ∈ l) : z.2.1.rho = key.rho ∧ z.2.1.t = 0 := by
      rcases (h z).1 mz with ⟨-, u⟩ | ⟨-, u⟩ <;> rw [u]; exacts [⟨rfl, t0⟩, ⟨by rw [e'], by rw [e']; exact t0⟩]
    refine ⟨(one y my).1.trans (one x mx).1.symm, by simp [InRange, size], passes_nought _, ?_, c0.trans (More.plain_zero' _).symm, tg, ?_⟩
    · rw [(one y my).2]; funext k; simp [Common.image, Mat.app, modq, ringMul]
    rcases (h y).1 my with ⟨-, u⟩ | ⟨-, u⟩ <;> rw [u]
    · refine ⟨cy, rfl, fun j _ v mv => ?_⟩
      rcases (h _).1 mv with ⟨-, w⟩ | ⟨-, w⟩
      · rw [home]; exact congrArg Prod.snd w
      · exact (ne (congrArg Prod.fst w).symm).elim
    · refine ⟨fun k => if k = 0 then cy 0 else 0, if_pos rfl, fun j _ v mv => ?_⟩
      rcases (h _).1 mv with ⟨-, w⟩ | ⟨-, w⟩
      · exact (ne (congrArg Prod.fst w)).elim
      · rw [show v = cy 0 + δ from congrArg Prod.snd w, e]; simp [curve]
  let i₀ : Party six := ⟨0, by decide⟩
  obtain ⟨k, u, -, -, -, b⟩ := LateNames.binds _ l A (six_ok) w (i₀, key, curve 1 cy (six.point i₀)) ((h _).2 (.inl ⟨show i₀ ∈ six.members 0 by decide, rfl⟩))
  have b₀ := (b key (six.members 0) (fun j => curve 1 cy (six.point j)) rfl (home ▸ Subset.refl _) (by rw [home]; decide) fun j m => (h (j, key, _)).2 (.inl ⟨m, rfl⟩)).2.2.1
  have b₁ := (b key' (six.members 1) (fun _ => cy 0 + δ) (by rw [e']) (by rw [e']) (by rw [e']; show six.f 1 < _; decide) fun j m => (h (j, key', _)).2 (.inr ⟨m, rfl⟩)).2.2.1
  rw [through_curve (x := six.point) (s := six.members 0) (trio2_inj 0) (trio2_le 0) (by decide), show curve 1 cy 0 = cy 0 by simp [curve, sum_range_succ']] at b₀
  have c₁ := through_curve (x := six.point) (s := six.members 1) (trio2_inj 1) (trio2_le 1) (f := 0) (by decide) (fun _ => cy 0 + δ) 0
  simp only [curve, zero_add, range_one, sum_singleton, pow_zero, one_smul] at c₁
  rw [c₁, ← b₀] at b₁
  exact add_eq_left.1 b₁
section
variable {G : Setup} {W : Wire G} {u : Threshold.Move (layered W) → ℕ} (h : ∀ x, u x ≤ 1) (dec : Bytes → Inner G)
include h
theorem pay_bent (δ i p t x) : Pay u (bentOn W dec δ i p t x) (3 * G.n + 2) fun _ => True := by
  refine ((Further.pay_reply h dec t _ false x []).bind (m := 1 + (G.n * 1 + 0)) fun z _ => ?_).up (by omega)
  dsimp only
  split
  · exact (Further.pay_hashed h _).bind fun _ _ => (Further.pay_all h _ _).bind fun _ _ => .ret trivial
  · exact ((Pay.ret (P := fun _ => True) trivial).bind (n := 0) fun _ _ => (Further.pay_all h _ _).bind (m := 0) fun _ _ => .ret trivial).up (by omega)
theorem pay_bending (N S δ i) : Pay u (bending W dec N S δ i) ((N + 21) * (3 * G.n + 2)) fun _ => True := by
  refine (Pay.bind (m := 13 * (3 * G.n + 2)) ((((Further.pay_meet h 0 _).bind fun x _ => Further.pay_rounds h dec 0 _ (N + 1) x).bind fun x _ => Further.pay_round h dec 0 _ true x).bind
    fun x _ => Further.pay_rounds h dec 0 _ 5 x) fun made _ => ?_).up (by nlinarith)
  split
  · exact (((((Further.pay_meet h 1 _).bind fun x _ => Further.pay_rounds h dec 1 _ 2 x).bind fun x _ => pay_bent h dec δ i 1 _ x).bind fun x _ => Further.pay_round h dec 1 _ false x).bind fun _ _ =>
      (Further.pay_closing h dec _ _ 1).bind (m := 0) fun _ _ => .ret trivial).up (by omega)
  · exact .ret trivial
theorem pay_swapping (N f) : Pay u (swapping W dec N f) ((N + 21) * (3 * G.n + 2)) fun _ => True := by
  have meet : Pay u (meetWith W f 0 (.keygen 0)) (G.n * 1 + (G.n * 1 + (1 + (1 + (G.n * 1 + 0))))) fun _ => True :=
    (Further.pay_all h ..).bind fun _ _ => (Pay.each fun i => by exact ⟨h _, fun _ => trivial⟩).bind fun _ _ => (Further.pay_hashed h _).bind fun _ _ =>
      (Further.pay_hashed h _).bind fun _ _ => (Further.pay_all h _ _).bind fun _ _ => .ret trivial
  exact (Pay.bind (m := 0) (((meet.bind fun x _ => Further.pay_rounds h dec 0 _ (N + 1) x).bind fun x _ => Further.pay_round h dec 0 _ true x).bind
    fun x _ => Further.pay_rounds h dec 0 _ 5 x) fun _ _ => .ret trivial).up (by nlinarith)
end
theorem six_room : Room six (2 ^ 12) := ⟨six_ok, by decide, by decide, by decide⟩
theorem _root_.MoulinHelped.Sealed.Keys.bends : Bends := by
  obtain ⟨key, cy, W, dec, T, N, len, home, t0, c0, k0, tg, hW, made⟩ := made_with
  let t := short key
  let key' : KeyInfo := { key with runNo := code 1, committee := 1 }
  let M (t' : Task six) (rid : Dig) := t' = .keygen 0 ∧ rid = 0 ∨ t' = t ∧ rid = 1
  let i₀ : Party six := ⟨0, by decide⟩
  have h₀ : i₀ ∈ six.members 0 := by decide
  refine ⟨six, W, dec, table Chain.table T 0, N, olds, i₀, key, key', fun j => curve 1 cy (six.point j), cy 0, six_ok, rfl, hW, ⟨by decide, by decide, by decide⟩,
    ⟨2 ^ 12, by norm_num, six_room, fun δ c => ((pay_bending (fun x => Bool.toNat_le _) dec N olds δ i₀).up (show (N + 21) * 20 ≤ _ by omega)).calls⟩, by decide, by decide, home, rfl, rfl, fun δ hδ => ?_⟩
  refine (fun (P Q : Prop) (a : Q → P) (b : Q) => And.intro (a b) b) _ _ (fun h n => ?_) fun o like => ?_
  · obtain ⟨y, my, -, -, -, f⟩ := h _ fun _ _ => rfl
    exact reached my (f.trans (congrArg _ (eq_true n)))
  obtain ⟨x₀, c₀, d, P, b, E, r₀, -, n₀⟩ := made o like M (.inl ⟨rfl, rfl⟩) fun _ c => c
  have f := akin_flat like
  have hw := akin_wide like
  have hM : M t 1 := .inr ⟨rfl, rfl⟩
  obtain ⟨x, c₅, q, v, r₅, n₅, last⟩ := six_bent f hW hw n₀.tidy home c0 hM (akin_name like _)
    (fun _ _ _ => (akin_streams like ..).trans (if_neg one_ne)) n₀.recs n₀.free
    (fun i r => ⟨(n₀.line i r).1, fun k m => have z : r = 0 := ((n₀.line i r).2 k m).1.elim id id; ⟨.inl z, fun e => (one_ne (e.symm.trans z)).elim⟩⟩)
    (fun j m => look_up (l := (c₀.state j).2.records) (by rw [n₀.recs, if_pos m]; simp) (by rw [n₀.recs, if_pos m]; simp)) hδ i₀
  have either (j : Party six) : j ∈ six.members 0 ∨ j ∈ six.members 1 := by revert j; decide
  have apart (j) (m : j ∈ six.members 0) : j ∉ t.receivers := by show j ∉ six.members 1; revert j; decide
  let S := t.receivers
  have : Nonempty (Seat six) := ⟨⟨{ t := t, source := (0, 0), nonce := 0 }, fun _ => none, 0, 0⟩⟩
  choose! a ha st pm sh ag using fun i (m : i ∈ S) => n₅.seat i (mem_union_right _ m) fun e => e.2.1 m
  have short' : cut (5912, 2608) (cy 0 + δ) = cy 0 + δ := (map_add (cutL (5912, 2608)) (cy 0) δ).trans (congrArg₂ (· + ·) c0 hδ)
  obtain ⟨y₁, d₁, q₁, u₁, -, f₁, g₁⟩ := last_rounds (cy := fun _ => cy 0 + δ) (a₅ := a) f hW hw n₅.tidy short' hM 1 n₅.carry (fun i m => ⟨ha i m, st i m, pm i m m, ag i m⟩) last
  have run : ran o (bending W dec N olds δ i₀) ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩ = ((), d₁) := by
    refine (ran_then o r₀).trans ?_
    rw [find_one (b := key) (fun i y m => by rw [(n₀.said i).1] at m; split_ifs at m <;> cases m; rfl)
      ⟨i₀, List.mem_finRange _, (n₀.said i₀).1.trans (if_pos h₀)⟩]
    exact (ran_then o r₅).trans ((ran_then o q₁).trans rfl)
  have recs (j) : (d₁.state j).2.records.map (fun z => (z.1, z.2.1)) = [if j ∈ six.members 0 then (key, curve 1 cy (six.point j)) else (key', cy 0 + δ)] := by
    rw [(f₁ j).1, n₅.recs]
    by_cases m : j ∈ six.members 0
    · rw [if_pos m, if_neg (apart j m), if_pos m]; rfl
    · rw [if_neg m, if_pos (show j ∈ (short key).receivers from (either j).resolve_left m), if_neg m]; rfl
  have held (x) : x ∈ kept d₁ ↔ x.1 ∈ six.members 0 ∧ x.2 = (key, curve 1 cy (six.point x.1)) ∨ x.1 ∈ six.members 1 ∧ x.2 = (key', cy 0 + δ) := by
    rw [mem_kept, and_iff_right (u₁.clear.clean _), ← List.mem_map (f := fun z : Record six => (z.1, z.2.1)), recs, List.mem_singleton]
    by_cases m : x.1 ∈ six.members 0
    · rw [if_pos m]; exact ⟨fun e => .inl ⟨m, e⟩, fun e => e.elim (·.2) fun e => (apart _ m e.1).elim⟩
    · rw [if_neg m]; exact ⟨fun e => .inr ⟨(either _).resolve_left m, e⟩, fun e => e.elim (fun e => (m e.1).elim) (·.2)⟩
  have one (P : Dig → Prop) (x) (h : ∀ y, P y → y = x) : {y | P y}.ncard ≤ 1 := (Set.ncard_le_ncard (t := {x}) h).trans (Set.ncard_singleton x).le
  have bud : Budget d₁.log := fun t' rid w => by
    have n : i₀ ∉ S := apart i₀ h₀
    have g (r) : Good d₁.log i₀ r := ⟨u₁.clear.clean _, by rw [g₁, if_neg fun w => n w.1]; exact (n₅.line i₀ r).1⟩
    rcases u₁.marks t' rid w with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [⟨i₀, mem_union_left _ h₀, g _⟩, ⟨i₀, mem_union_left _ (show i₀ ∈ olds by decide), g _⟩]
  have cap : Capped d₁.log := ⟨one _ 0 fun y ⟨_, w⟩ => (u₁.marks _ y w).elim (·.2) (nomatch ·.1), one _ 1 fun y ⟨_, _, _, w⟩ => (u₁.marks _ y w).elim (nomatch ·.1) (·.2)⟩
  refine ⟨_, play_mem rfl _, ?_⟩
  rw [run]
  exact ⟨bud, cap, held, (fixed_parted o d₁).trans (congrArg _ (propext (((and_iff_left ⟨bud, cap⟩)).trans (torn_iff home t0 k0 tg rfl held))))⟩
theorem _root_.MoulinHelped.Sealed.Keys.tears : Tears := fun G l A ok x mx h => by
  by_contra w
  obtain ⟨k, z, u⟩ := not_not.1 fun n => w ⟨x, mx, n⟩
  obtain ⟨-, a, p, t, -, -, c, -, q⟩ := u x mx rfl
  rcases h with ⟨y, my, e, n⟩ | n | ⟨v, s, sub, held, n⟩ | ⟨m, v, n, held⟩ | ⟨v, s, sub, big, held, n⟩
  · exact n (Prod.ext (u y my e).1 ((u y my e).2.2.2.1.symm.trans t))
  · exact n ⟨k, a, p, t⟩
  · rw [fit, dif_pos ⟨c, fun j m => q j (sub m) _ (held j m)⟩] at n; cases n
  · exact n ((q _ m _ held).trans (q _ m _ mx).symm)
  · obtain ⟨_, z', -, -, tg, b⟩ := LateNames.binds G l A ok w x mx
    exact n ((b _ s v rfl sub big held).2.2.1 ▸ tg)
end MoulinHelped.Sealed.Keys.Seen
