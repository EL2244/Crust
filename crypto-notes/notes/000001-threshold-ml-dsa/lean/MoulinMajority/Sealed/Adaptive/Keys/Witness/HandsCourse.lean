import MoulinMajority.Sealed.Adaptive.Keys.Witness.Course
import MoulinMajority.Sealed.Keys.Witness.HandsMove
import MoulinMajority.Proof.Simulation.FirstHand
/-! # The course of a resharing on any streams, on the static types -/
noncomputable section
namespace MoulinMajority.Sealed.Keys.Seen
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval)
open MoulinMajority.Sessions (Memory Batch send)
open MoulinMajority.Sealed.Seen (needsAt tagsAt On sent put_at)
open MoulinMajority.Witness (sent0 sent1 sent2 heldH handKept handQ keyLate_pure ownOf EveryL Calm1H Served everyH_handQ)
open Shared.Games Moulin.Proof
variable {G : Setup} {t : Task G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ}

/-! ## The dealt values -/
/-- The points of a deal lie on polynomials of its degree, whose values at 0 come from those of the dealers. -/
theorem points_any (hG : G.Ok) (ht : t.Ok) (T : Table G) (b : Bool) : ∃ c : ℕ → Vals, (∀ j ∈ t.holders b, t.plan.points t j (ownOf t T 0 j) b = curve (t.degree b) c (G.point j)) ∧
    c 0 = t.plan.outputs t b t.dealers fun i => (ownOf t T 0 i).curve t i b 0 := by
  obtain ⟨σ, home, -⟩ := seats_roster hG ht b
  have hw : 0 < t.width := by have := (width_eq hG ht).2.1; omega
  choose c hc using fun i => Find.through_is_curve (t.seeded b i).toFinset (fun x => Moulin.Engine.nth (((ownOf t T 0 i).streams x).1 (.point b)))
    (d := t.degree b) ((List.toFinset_card_le _).trans (List.length_take_le _ _))
  refine ⟨fun k => Find.outputsL t b t.dealers (fun i => c i k), fun j hj => ?_, congrArg _ (funext fun i => ?_)⟩
  swap; · rw [PartyState.curve, hc]; simp [curve, sum_range_succ']
  have step : t.plan.points t j (ownOf t T 0 j) b = Find.outputsL t b t.dealers (fun i => (ownOf t T 0 i).curve t i b (G.point j)) := by
    rw [Plan.points, if_pos hj]
    refine Find.outputs_congr t b t.dealers hw fun i hi k => ?_
    by_cases hij : i = j
    · subst hij; simp
    by_cases hu : t.Unseeded b i j
    · simp only [hij, if_false, hu, if_true, ownOf, Plan.entry, PartyState.curve]
      constructor <;> intro hk <;> simp [cut, hk]
    · have hs : j ∈ t.seeded b i := by_contra fun hs => hu ⟨hi, hj, Ne.symm hij, hs⟩
      have sub := (seeded_subset hG ht b hi).trans home
      have node := Find.through_node (s := (t.seeded b i).toFinset) ⟨(point_injOn hG σ).mono (by exact_mod_cast sub), fun a _ => hG.1 a⟩
        (fun x => Moulin.Engine.nth (((ownOf t T 0 i).streams x).1 (.point b))) (List.mem_toFinset.2 hs)
      simp only [hij, if_false, hu, PartyState.curve, node]
      simp [ownOf]
  rw [step]
  have e : (fun i => (ownOf t T 0 i).curve t i b (G.point j)) = curve (t.degree b) (fun k i => c i k) (G.point j) := by
    funext i; rw [PartyState.curve, hc]; simp [curve, Finset.sum_apply]
  rw [e]
  simp [curve, map_sum, map_smul]
theorem outputs_sum (b : Bool) (l : List (Party G)) (f : Party G → Vals) : ∑ i ∈ l.toFinset, t.plan.outputs t b [i] (fun _ => f i) = t.plan.outputs t b l f := by
  funext n
  simp only [Plan.outputs, cut, Finset.sum_apply, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, sum_singleton]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_sum, Prod.snd_sum] <;> split_ifs <;> simp
/-- What party j holds after the commit point, for the share v and the values o. -/
def handHeld (t : Task G) (j : Party G) (v : Vals) (o : PartyState G) : OutputShares
  | .key => if j ∈ t.parties then v else 0
  | .pad => if j ∈ t.parties then padOver j t.parties o.streams .online - t.plan.outputs t true [j] fun _ => o.curve t j true 0 else 0
  | .checkCoin => if j ∈ t.parties then cut (16, 32) (t.plan.points t j o false) else 0
  | .blind => if j ∈ t.parties then skip (16, 32) (t.plan.points t j o false) else 0
  | .keyMask => if j ∈ t.parties then 0 else t.plan.points t j o true
  | _ => 0
theorem entered_hand {i m v rid} {a : Batch G} : entered i (.reshare S key ρ) m v rid 0 a (handKept (.reshare S key ρ)) =
    onward (.reshare S key ρ) { m with batch := some a } ⟨i, a.transcript, handHeld (.reshare S key ρ) i v a.own, [], none, none⟩ (handQ S key ρ i (code rid)) := by
  unfold entered; dsimp only
  refine congrArg (fun o => onward _ _ ⟨i, _, o, [], none, none⟩ _) (funext fun x => ?_)
  by_cases hj : i ∈ S <;> cases x <;> simp [hj, handHeld, handKept, Task.parties]

/-! ## The steps -/
theorem opens_any (hne : t.receivers ≠ ∅) (j) : ∃ K₀ k₁ k₂, t.plan.party t j = .send {} K₀ ∧ K₀ {} 0 = .send { body := fun o => { deal := fun b => t.plan.entry t j o b } } k₁ ∧
    (∀ y l, k₁ y l = .send { echo := everyone t, step := .commit } k₂) ∧ ∀ y l, k₂ y l = .done (handKept t) := by
  simp only [Plan.party, if_neg hne, if_neg (not_not.2 (Task.plain_of_new hne))]
  exact ⟨_, _, _, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem steps_any (no j) (y y₁ y₂ : Broadcast G) (l l₁ l₂) {c₁ cx cy : ℕ → Vals} (h₁ : fit G.point t.parties t.f l₁ = some c₁) (hx : fit G.point t.parties t.f l₂ = some cx)
    (hy : fit G.point t.receivers (G.f ρ) l₂ = some cy)
    (chk : ResharingField.wide (cx 0 - cy 0) = ResharingField.wide (ResharingField.fitSum (2944, 1280) (ResharingField.wide (c₁ 0)) y.sum)) :
    ∃ k₀, ((fun _ => none) <$> resharing t j key ρ no : PostCommit G (Option ReadyBatch)) = .send (sent0 t j) k₀ ∧ ∃ k₁, k₀ y l = .send (sent1 t j) k₁ ∧
      ∃ k₂, k₁ y₁ l₁ = .send (sent2 t j (ResharingField.wide (c₁ 0))) k₂ ∧ (j ∈ t.receivers → ∃ k₃, k₂ y₂ l₂ =
        .ask (.store { key with runNo := no, committee := ρ } fun o => cut (2944, 1280) (o .keyMask + y.sum)) fun _ => .send { echo := t.receivers } k₃) := by
  simp only [resharing, listing, storing, exchange, fitted, require, MoulinMajority.ask, PartySteps.bind_eq, PartySteps.bind, Functor.map, Function.comp]
  refine ⟨_, rfl, _, rfl, ?_⟩
  simp only [h₁, Option.elim, PartySteps.bind, keyLate_pure]
  refine ⟨_, rfl, fun hj => ?_⟩
  simp only [hx, hy, hj, chk, if_true, Option.elim, PartySteps.bind, keyLate_pure]
  exact ⟨_, rfl⟩
/-- Before the commit point party j has taken n replies, holds o and has sent s. -/
def Prior (n : ℕ) (o : PartyState G) (s : Outgoing G (PartyState G)) (k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (j : Party G) (m : Memory G) : Prop :=
  ∃ a : Batch G, m = { batch := some a } ∧ a.party = j ∧ a.transcript.past.length = n ∧ a.own = o ∧ On a s k
attribute [local irreducible] Plan.party Task.plan in
/-- The committee that holds the key on the polynomials c moves it to committee ρ, on any streams and under any identifier. -/
theorem hand_course (hG : G.Ok) (ht : t = .reshare S key ρ) (ok : t.Ok) (g : Oracles) (T : Table G) (rid : Dig) {c : ℕ → Vals} (short : cut (2944, 1280) (c 0) = c 0) :
    let v j := if j ∈ S then curve t.f c (G.point j) else 0
    ∃ (c' : ℕ → Vals) (P : _) (b : _) (E : _), c' 0 = c 0 ∧ Course t rid g T 5 (fun _ => false) v P b E (fun _ _ => none) ∧
      ∀ (o : Tables G) th, ∀ i ∈ t.receivers, ∀ m, P 5 i m → ∃ m', (∀ th', eval (needsAt (inner o) i (bare G i) rid th th') (replied i t m (v i) rid 0 (joint t (everyone t) false (b 5))
        (handedTo t false (b 5) i) fun j => tagsAt (inner o) 0 th (E 5) (b 5) j i) = ((.sent {}, tagsAt (inner o) 0 th' (fun _ => t.receivers) (fun _ => {}) i), m',
          some ({ key with runNo := code rid, committee := ρ }, curve (G.f ρ) c' (G.point i)))) ∧ m'.batch.isSome := by
  intro v
  have hp : t.parties = S := by rw [ht]; rfl
  have hr : t.receivers = G.members ρ := by rw [ht]; rfl
  have hne : t.receivers ≠ ∅ := by subst ht; exact ok.2.2.2.2.2.ne_empty
  have hs : t.slots = 0 := by rw [ht]; rfl
  have hd : t.dealers.toFinset = t.parties := by subst ht; exact sort_toFinset _ _
  have apart {j} (m : j ∈ t.receivers) : j ∉ t.parties := disjoint_right.1 (disjoint_old_new ok) m
  have inj := (point_injOn hG t.committee).mono (show (t.parties : Set (Party G)) ⊆ _ from by exact_mod_cast ok.1)
  have many : t.f + 1 ≤ #t.parties := by have := f_bounds hG ok; omega
  have many' : G.f ρ + 1 ≤ #t.receivers := by have := roster_bounds hG (hr ▸ nonempty_iff_ne_empty.2 hne); rw [hr]; omega
  let all := everyone t
  let own := ownOf t T 0
  let u (j) := handHeld t j (v j) (own j)
  let n : ℕ × ℕ := (2944, 1280)
  obtain ⟨cF, hF, -⟩ := points_any hG ok T false
  obtain ⟨cT, hT, zT⟩ := points_any hG ok T true
  have pF (j) (m : j ∈ t.parties) : t.plan.points t j (own j) false = curve t.f cF (G.point j) := hF j (List.mem_toFinset.1 (hd ▸ m)) |>.trans (by subst ht; rfl)
  have pT (j) (m : j ∈ t.receivers) : t.plan.points t j (own j) true = curve (G.f ρ) cT (G.point j) :=
    hT j (by rw [Task.holders, if_pos rfl, if_neg hne]; exact (mem_sort _).2 m) |>.trans (by subst ht; rfl)
  let cH (k) := cat n (c k) (skip (16, 32) (cF k))
  have old (j) (m : j ∈ t.parties) : heldH t j (u j) = curve t.f cH (G.point j) := by
    simp only [heldH, u, handHeld, if_pos m, v, if_pos (hp ▸ m), pF j m]
    rw [← skipL_apply, map_curve, cat_curve]; rfl
  have new (j) (m : j ∈ t.receivers) : heldH t j (u j) = curve (G.f ρ) cT (G.point j) := by simp only [heldH, u, handHeld, if_neg (apart m), pT j m]
  let b₁ := within all {} fun j => ({ deal := fun b => t.plan.entry t j ⟨fun i => (T j i, T i j), 0, 0⟩ b } : Message G)
  let b₃ := within all {} fun j => (sent0 t j).body (u j)
  let b₄ := within all {} fun j => (sent1 t j).body (u j)
  let y₃ := joint t all false b₃
  let y₄ := joint t all false b₄
  have sum₃ : y₃.sum = cut (2960, 1312) (cH 0 - cT 0) := by
    have w : ∑ j ∈ t.parties, weightIn t.parties j • heldH t j (u j) = cH 0 :=
      (sum_congr rfl fun j m => by rw [weightIn, if_pos m, old j m]).trans ((through_curve inj (fun a _ => (hG.1 a).2) many cH 0).trans (by simp [curve, sum_range_succ']))
    have p : ∑ j ∈ t.parties, u j .pad = -cT 0 := by
      rw [sum_congr rfl fun j m => (show u j .pad = _ from if_pos m), sum_sub_distrib, Find.pads_cancel_of (o := own) (fun _ _ _ _ _ => rfl), zT, ← outputs_sum, hd, zero_sub]
    rw [sub_eq_add_neg, ← w, ← p, ← sum_add_distrib, ← cutL_apply, map_sum]
    exact sum_congr rfl fun j m => (congrArg Message.sum (show b₃ j = _ from if_pos (mem_union_left _ m))).trans (if_pos m)
  obtain ⟨c₁, h₁⟩ := fit_of_curve (x := G.point) (s := t.parties) (f := t.f) (l := y₄.list) (c := fun k => cut (16, 32) (cF k)) fun j m => by
    have m' : j ∈ all := mem_union_left _ m
    simp only [y₄, joint, m', b₄, within, sent1, m, u, handHeld, pF j m, if_true, Bool.false_eq_true, not_false_eq_true, and_self]
    rw [← cutL_apply, map_curve]; rfl
  let r := ResharingField.wide (c₁ 0)
  let b₅ := within all {} fun j => (sent2 t j r).body (u j)
  let y₅ := joint t all false b₅
  have l₅ (j) (m : j ∈ all) : y₅.list j = ResharingField.fitSumL n r (heldH t j (u j)) := by
    simp only [y₅, joint, m, b₅, within, sent2, if_true, Bool.false_eq_true, not_false_eq_true, and_self]
    rw [ResharingField.fitSumL_apply]; exact if_pos m
  have ox (j) (m : j ∈ t.parties) : y₅.list j = curve t.f (fun k => ResharingField.fitSumL n r (cH k)) (G.point j) := by rw [l₅ j (mem_union_left _ m), old j m, map_curve]
  have oy (j) (m : j ∈ t.receivers) : y₅.list j = curve (G.f ρ) (fun k => ResharingField.fitSumL n r (cT k)) (G.point j) := by rw [l₅ j (mem_union_right _ m), new j m, map_curve]
  obtain ⟨cx, hx⟩ := fit_of_curve ox
  obtain ⟨cy, hy⟩ := fit_of_curve oy
  choose p₀ g₀ p₁ g₁ p₂ g₂ g₃ using fun j => steps_any (t := t) (key := key) (ρ := ρ) (code rid) j y₃ y₄ y₅ y₃.list y₄.list y₅.list h₁ hx hy (by
    rw [fit_unique inj (fun a _ => (hG.1 a).2) many hx ox 0 (Nat.zero_le _), fit_unique (hr ▸ point_injOn hG ρ) (fun a _ => (hG.1 a).2) many' hy oy 0 (Nat.zero_le _), sum₃,
      Up.fitSum_cut, ← map_sub, ResharingField.fitSumL_apply])
  choose K₀ k₁ k₂ e₀ e₁ e₂ e₃ using opens_any hne
  have v₀ (j) : EveryL Calm1H Served (.send (sent0 t j) (p₀ j)) := g₀ j ▸ ht ▸ everyH_handQ _ key ρ j (code rid)
  have v₁ (j) : EveryL Calm1H Served (.send (sent1 t j) (p₁ j)) := g₁ j ▸ (v₀ j).2 _ _
  have v₂ (j) : EveryL Calm1H Served (.send (sent2 t j r) (p₂ j)) := g₂ j ▸ (v₁ j).2 _ _
  have brief (j) : Brief (u j) := ⟨Witness.cut_zero' _, by simp only [u, handHeld]; split_ifs; exacts [by rw [cut_cut, min_self, min_self], Witness.cut_zero' _]⟩
  have s₀ (j) : EachOn Brief Slim (.send (sent0 t j) (p₀ j) : PostCommit G _) := g₀ j ▸ (on_resharing t j key ρ _).bind fun _ => trivial
  have s₁ (j) : EachOn Brief Slim (.send (sent1 t j) (p₁ j) : PostCommit G _) := g₁ j ▸ (s₀ j).2 _ _
  have s₂ (j) : EachOn Brief Slim (.send (sent2 t j r) (p₂ j) : PostCommit G _) := g₂ j ▸ (s₁ j).2 _ _
  have lst {b : Party G → Message G} {j} (m : j ∈ all) : (joint t all false b).list j = (b j).entry j := if_pos ⟨m, nofun⟩
  refine ⟨fun k => cut n (cT k + if k = 0 then y₃.sum else 0), fun
      | 1, j => Prior 1 ⟨fun i => (T j i, T i j), 0, 0⟩ { body := fun o => { deal := fun b => t.plan.entry t j o b } } (k₁ j) j
      | 2, j => Prior 2 (own j) { echo := all, step := .commit } (k₂ j) j
      | 3, j => Holding u (fun j => .send (sent0 t j) (p₀ j)) j | 4, j => Holding u (fun j => .send (sent1 t j) (p₁ j)) j
      | _, j => Holding u (fun j => .send (sent2 t j r) (p₂ j)) j,
    fun | 1 => b₁ | 3 => b₃ | 4 => b₄ | 5 => b₅ | _ => fun _ => {},
    fun | 2 | 5 => within all ∅ fun _ => all | 4 => within all ∅ fun _ => t.parties | _ => fun _ => ∅, ?_,
    ⟨fun j m => ⟨_, _, _, e₀ j, e₁ j, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩, if_pos m⟩, fun _ => rfl, fun d j m => ?_, fun d i m h => ?_, fun o _ d pos lt th i mi m h => ?_⟩,
    fun o th i mi m h => ?_⟩
  · dsimp only
    rw [if_pos rfl, sum₃, ← short]
    funext k; simp only [cut, cH, cat, n, Pi.add_apply, Pi.sub_apply]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs <;> first | rfl | omega | simp_all
  · constructor <;> split <;> first | rfl | exact if_neg m
  · have late {q} (h : Holding u q i m) : ({ t := t, source := (0, 0), nonce := 0, memory := m } : Proc G).waits := by
      obtain ⟨a, s, k, -, hp, -, -, -, hon⟩ := h; simp [Proc.waits, hp, hon.1]
    have early {n o s k} (h : Prior n o s k i m) : ({ t := t, source := (0, 0), nonce := 0, memory := m } : Proc G).waits := by
      obtain ⟨a, e, -, -, -, hon⟩ := h; simp [Proc.waits, e, hon.1]
    split at h
    exacts [early h, early h, late h, late h, late h]
  · interval_cases d
    · obtain ⟨a, e, hi, len, ow, hon⟩ := h
      have st := fun th' => (early_step (o := o) (t := t) (v := v i) (w := 0) (rid := rid) (th := th) (th' := th') (y := joint t all false b₁) (handed := handedTo t false b₁ i)
        (E := fun _ => ∅) (b := b₁) e hi hon rfl (by rw [ow]; exact if_pos mi) (lst mi) nofun (u := own i) (by
          rw [len, ow, Task.hands_plain hs, if_pos rfl]
          refine congrArg (PartyState.mk _ · _) (funext₂ fun z j => ?_)
          show _ = (b₁ j).deal z i
          by_cases mj : j ∈ all
          · rw [show b₁ j = _ from if_pos mj]
          · rw [show b₁ j = {} from if_neg mj]; exact if_neg fun w => mj (mem_union_left _ (dealers_subset _ (List.mem_toFinset.2 w.1))))).1 _ _ (e₂ i _ _)
      exact ⟨{ batch := some ⟨a.party, ⟨t, joint t all false b₁ :: a.transcript.past⟩, own i, ({ echo := all, step := .commit }, {}) :: a.log, some (k₂ i), a.result⟩ },
        fun th' => (st th').trans (by rw [sent (i := i) keyed_bare false (by exact hi) (E := within all ∅ fun _ => all) (b := fun _ => {}) (by exact if_pos mi) (by rfl)]; rfl), rfl, slim_blank,
        _, rfl, hi, congrArg (· + 1) len, rfl, rfl, rfl⟩
    · obtain ⟨a, e, hi, len, ow, hon⟩ := h
      have st := fun th' => (early_step (o := o) (t := t) (v := v i) (w := 0) (rid := rid) (th := th) (th' := th') (y := joint t all false fun _ => {}) (handed := handedTo t false (fun _ => {}) i)
        (E := within all ∅ fun _ => all) (b := fun _ => {}) e hi hon rfl rfl (lst mi) (fun j mj => ⟨by rw [within, if_pos mj]; exact mj, lst mj⟩) (u := own i) (by
          rw [len, ow, Task.hands_plain hs, if_neg (by decide)])).2 _ (e₃ i _ _)
      let y : Transcript G := ⟨t, joint t all false (fun _ => {}) :: a.transcript.past⟩
      refine ⟨⟨some ⟨a.party, y, own i, a.log, none, a.result⟩, update m.phases 0 (some ⟨i, y, u i, [(sent0 t i, (sent0 t i).body (u i))], some (p₀ i), none⟩)⟩, fun th' => (st th').trans ?_, rfl,
        Eq.mpr (congrArg Slim (show b₃ i = _ from if_pos mi)) ((s₀ i).1 _ (brief i)), _, _, _, rfl, put_at .., rfl, rfl, rfl, rfl, rfl⟩
      subst ht
      rw [entered_hand, show handQ _ key ρ i (code rid) = _ from g₀ i]
      exact eval_onward (s := sent0 _ i) (k := p₀ i) _ (v₀ i) rfl rfl (E := fun _ => ∅) (b := b₃) rfl (if_pos mi)
    · exact (late_inner (q' := fun j => .send (sent1 t j) (p₁ j)) (y := y₃) (b := b₃) (handed := handedTo t false b₃ i) (E := fun _ => ∅) h (v₀ i) (l := y₃.list) (z := none) (b' := b₄) (E' := within all ∅ fun _ => t.parties) (fun s k e => by
        cases e; exact ⟨rfl, if_pos mi, lst mi, nofun, by rw [g₁]; rfl, by rw [g₁]; rfl⟩) ⟨_, _, rfl, if_pos mi, if_pos mi⟩ (Eq.mpr (congrArg Slim (show b₄ i = _ from if_pos mi)) ((s₁ i).1 _ (brief i)))).2
    · exact (late_inner (q' := fun j => .send (sent2 t j r) (p₂ j)) (y := y₄) (b := b₄) (handed := handedTo t false b₄ i) (E := within all ∅ fun _ => t.parties) h (v₁ i) (l := y₄.list) (z := none) (b' := b₅) (E' := within all ∅ fun _ => all) (fun s k e => by
        cases e
        refine ⟨rfl, if_pos mi, lst mi, fun j mj => ?_, by rw [g₂]; rfl, by rw [g₂]; rfl⟩
        have mj' : j ∈ all := mem_union_left _ mj
        exact ⟨by rw [within, if_pos mj']; exact mj, (lst mj').trans (by rw [show b₄ j = _ from if_pos mj']; rfl)⟩) ⟨_, _, rfl, if_pos mi, if_pos mi⟩
        (Eq.mpr (congrArg Slim (show b₅ i = _ from if_pos mi)) ((s₂ i).1 _ (brief i)))).2
  · obtain ⟨k', e'⟩ := g₃ i mi
    have mi' : i ∈ all := mem_union_right _ mi
    have share : cut n (u i .keyMask + y₃.sum) = curve (G.f ρ) (fun k => cut n (cT k + if k = 0 then y₃.sum else 0)) (G.point i) := by
      rw [show u i .keyMask = _ from (if_neg (apart mi)).trans (pT i mi), ← cutL_apply]
      refine Eq.trans (congrArg _ ?_) (map_curve (cutL n) ..)
      simp [curve, smul_add, sum_add_distrib, sum_range_succ']
    obtain ⟨m', a, b, -⟩ := (late_inner (o := o) (t := t) (rid := rid) (th := th) (v := v i) (q' := fun _ => .send { echo := t.receivers } k') h (v₂ i) (l := y₅.list) (b := b₅)
      (E := within all ∅ fun _ => all) (y := y₅) (handed := handedTo t false b₅ i) (z := some ({ key with runNo := code rid, committee := ρ }, curve (G.f ρ) _ (G.point i)))
      (b' := fun _ => {}) (E' := fun _ => t.receivers) (fun s k e => by
        cases e
        exact ⟨rfl, if_pos mi', lst mi', fun j (mj : j ∈ all) => ⟨by rw [within, if_pos mj]; exact mj, (lst mj).trans (by rw [show b₅ j = _ from if_pos mj]; rfl)⟩,
          by rw [e']; rfl, by rw [e', ← share]; rfl⟩) ⟨_, _, rfl, rfl, rfl⟩ slim_blank).2
    exact ⟨m', a, b⟩
end MoulinMajority.Sealed.Keys.Seen
