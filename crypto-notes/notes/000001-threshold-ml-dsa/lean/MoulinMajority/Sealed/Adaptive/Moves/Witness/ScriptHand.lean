import MoulinMajority.Sealed.Adaptive.Moves.Witness.Script
import MoulinMajority.Sealed.Adaptive.Keys.Witness.HandsCourse
/-! # The script of a resharing on any streams -/
noncomputable section
namespace MoulinMajority.Witness.KeyRuns
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Sealed.Keys.Seen (points_any outputs_sum)
open MoulinMajority.Linking.Core (van_cut van_big handing_shape)
open MoulinMajority.Linking (Follows Picks)
variable {G : Setup} {t : Task G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ}

/-! ## The steps after the commit point, in three parts -/
section
variable (t key ρ) (no : ℕ) (j : Party G) (σ : Vals)
/-- The steps after the last list l, for the opened sum σ and the coin r. -/
def handTail (r : ResharingField.KP × ResharingField.Kq) (l : Party G → Vals) : PostCommit G Unit := do
  require (j ∈ t.receivers)
  let x ← fitted t.parties t.f l; let y ← fitted t.receivers (G.f ρ) l
  require (ResharingField.wide (x 0 - y 0) = ResharingField.wide (ResharingField.fitSum (2944, 1280) r σ))
  storing t.receivers { key with runNo := no, committee := ρ } fun o => cut (2944, 1280) (o .keyMask + σ)
/-- The steps after the list l of the coin. -/
def handMiddle (l : Party G → Vals) : PostCommit G (Option ReadyBatch) := (fit G.point t.parties t.f l).elim .fail fun c =>
  .send (sent2 t j (ResharingField.wide (c 0))) fun _ l => (fun _ => none) <$> handTail t key ρ no j σ (ResharingField.wide (c 0)) l
theorem hand_opens : ((fun _ => none) <$> resharing t j key ρ no : PostCommit G (Option ReadyBatch)) =
    .send (sent0 t j) fun y _ => .send (sent1 t j) fun _ l => handMiddle t key ρ no j y.sum l := by
  refine congrArg (PartySteps.send _) (funext₂ fun y _ => congrArg (PartySteps.send _) (funext₂ fun _ l => ?_))
  simp only [handMiddle, fitted, PartySteps.bind, comp]
  cases fit G.point t.parties t.f l <;> rfl
end
theorem hand_tail {no j σ r l cx cy} (m : j ∈ t.receivers) (hx : fit G.point t.parties t.f l = some cx) (hy : fit G.point t.receivers (G.f ρ) l = some cy)
    (chk : ResharingField.wide (cx 0 - cy 0) = ResharingField.wide (ResharingField.fitSum (2944, 1280) r σ)) :
    ((fun _ => none) <$> handTail t key ρ no j σ r l : PostCommit G (Option ReadyBatch)) = .ask (.store { key with runNo := no, committee := ρ } fun o => cut (2944, 1280) (o .keyMask + σ)) fun _ =>
      .send { echo := t.receivers } fun _ _ => .ask (.report { key with runNo := no, committee := ρ }) fun _ => .done none := by
  simp only [handTail, require, fitted, if_pos m, hx, hy, Option.elim, PartySteps.bind_eq, PartySteps.bind, if_pos chk]
  rfl
theorem follows_map {α β : Type} {ok call} {p : PostCommit G α} {past live} (f : α → β) (h : Follows ok call Picks (fun _ _ => True) p past live) :
    Follows ok (fun _ => True) Picks (fun _ _ => True) (f <$> p) past live := by
  induction p generalizing past live with
  | ask x k ih => exact ⟨trivial, fun y u => ih y (h.2 y u)⟩
  | send s k ih => exact ⟨h.1, fun r l => ih r l (h.2 r l)⟩
  | done => trivial
  | fail => trivial

/-! ## What the replies carry -/
theorem hand_deal (ht : t = .reshare S key ρ) (T : Table G) {B : ℕ → Party G → Message G}
    (hB : ∀ i, B 1 i = { deal := fun b => t.plan.entry t i ⟨fun l => (T i l, T l i), 0, 0⟩ b }) (j) : ownOf t T B j = Witness.ownOf t T 0 j := by
  refine congrArg (PartyState.mk _ · _) (funext₂ fun d i => ?_)
  unfold handOf
  split_ifs with c
  · subst c; rw [hB]; exact (if_neg fun h => h.2.2.1 rfl).symm
  have src (b : Bool) : i ∈ (Field.deal b).sources t j ↔ t.Unseeded b i j := by
    simp only [Field.sources, Field.senders, Field.targets, List.mem_filter, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h => h.2.2, fun h => ⟨h.1, h.2.1, h⟩⟩
  rw [show List.find? _ (at' t 1) = if t.Unseeded d i j then some (.deal d) else none from ?_]
  swap; · rw [show at' t 1 = [.deal false, .deal true] by rw [ht]; rfl]; cases d <;> split_ifs with w <;> simp [src, w]
  split_ifs with w
  · simp only [Option.elim, if_true, hB, Plan.entry, if_pos w]
    exact ((van_cut _ _).mono (by simp [Field.piece, dealForm, Form.span, span]) (by simp [Field.piece, dealForm, Form.span, span])).cut.symm
  · exact (if_neg w).symm
theorem list_echo {name by' to'} {b : Party G → Message G} {j} (m : j ∈ by') (v : cut (16, 32) ((b j).entry j) = (b j).entry j) :
    listOf t [.echo name by' to' [(false, 16), (true, 32)] []] b j = (b j).entry j := by
  rw [listOf, listed, List.find?_cons_of_pos (by simpa [Field.senders] using m), Option.elim_some, Field.entry, ite_self]
  exact v

attribute [local irreducible] Plan.party Task.plan in
theorem hand_any (hG : G.Ok) (ht : t = .reshare S key ρ) (ok : t.Ok) (g : Oracles) (T : Table G) (rid : Dig) {c : ℕ → Vals} (short : cut (2944, 1280) (c 0) = c 0) :
    ∃ (c' : ℕ → Vals), c' 0 = c 0 ∧ ∃ B κ p own A q, Script t T B rid g (fun j => if j ∈ S then curve t.f c (G.point j) else 0)
      { key with runNo := MoulinMajority.Sealed.OnBytes.Moves.code rid, committee := ρ } (fun j => curve (G.f ρ) c' (G.point j)) κ p own A q (fun j => if j ∈ S then 2 else 3) 3 := by
  let v j := if j ∈ S then curve t.f c (G.point j) else 0
  let no := MoulinMajority.Sealed.OnBytes.Moves.code rid
  let key' : KeyInfo := { key with runNo := no, committee := ρ }
  have hp : t.parties = S := by rw [ht]; rfl
  have hr : t.receivers = G.members ρ := by rw [ht]; rfl
  have hne : t.receivers ≠ ∅ := by subst ht; exact ok.2.2.2.2.2.ne_empty
  have hd : t.dealers.toFinset = t.parties := by subst ht; exact sort_toFinset _ _
  have pa : Linking.passAt t = 3 := by rw [ht]; rfl
  have apart {j} (m : j ∈ t.receivers) : j ∉ t.parties := disjoint_right.1 (disjoint_old_new ok) m
  have inj := (point_injOn hG t.committee).mono (show (t.parties : Set (Party G)) ⊆ _ from by exact_mod_cast ok.1)
  have many : t.f + 1 ≤ #t.parties := by have := f_bounds hG ok; omega
  have many' : G.f ρ + 1 ≤ #t.receivers := by have := roster_bounds hG (hr ▸ nonempty_iff_ne_empty.2 hne); rw [hr]; omega
  let own := Witness.ownOf t T 0
  let u (j) := MoulinMajority.Sealed.Keys.Seen.handHeld t j (v j) (own j)
  let n : ℕ × ℕ := (2944, 1280)
  obtain ⟨cF, hF, -⟩ := points_any hG ok T false
  obtain ⟨cT, hT, zT⟩ := points_any hG ok T true
  have pF (j) (m : j ∈ t.parties) : t.plan.points t j (own j) false = curve t.f cF (G.point j) := hF j (List.mem_toFinset.1 (hd ▸ m)) |>.trans (by subst ht; rfl)
  have pT (j) (m : j ∈ t.receivers) : t.plan.points t j (own j) true = curve (G.f ρ) cT (G.point j) :=
    hT j (by rw [Task.holders, if_pos rfl, if_neg hne]; exact (mem_sort _).2 m) |>.trans (by subst ht; rfl)
  let cH (k) := cat n (c k) (skip (16, 32) (cF k))
  have old (j) (m : j ∈ t.parties) : heldH t j (u j) = curve t.f cH (G.point j) := by
    simp only [heldH, u, MoulinMajority.Sealed.Keys.Seen.handHeld, if_pos m, v, if_pos (hp ▸ m), pF j m]
    rw [← skipL_apply, map_curve, cat_curve]; rfl
  have new (j) (m : j ∈ t.receivers) : heldH t j (u j) = curve (G.f ρ) cT (G.point j) := by simp only [heldH, u, MoulinMajority.Sealed.Keys.Seen.handHeld, if_neg (apart m), pT j m]
  let b₃ (j) := (sent0 t j).body (u j)
  let b₄ (j) := (sent1 t j).body (u j)
  let σ := cut (2960, 1312) (cH 0 - cT 0)
  have sum₃ : sumOf (at' t 3) b₃ = σ := by
    have w : ∑ j ∈ t.parties, weightIn t.parties j • heldH t j (u j) = cH 0 :=
      (sum_congr rfl fun j m => by rw [weightIn, if_pos m, old j m]).trans ((through_curve inj (fun a _ => (hG.1 a).2) many cH 0).trans (by simp [curve, sum_range_succ']))
    have p : ∑ j ∈ t.parties, u j .pad = -cT 0 := by
      rw [sum_congr rfl fun j m => (show u j .pad = _ from if_pos m), sum_sub_distrib, Find.pads_cancel_of (o := own) (fun _ _ _ _ _ => rfl), zT, ← outputs_sum, hd, zero_sub]
    have s : ∑ j ∈ t.parties, (b₃ j).sum = σ := by
      rw [show σ = cut _ (cH 0 - cT 0) from rfl, sub_eq_add_neg, ← w, ← p, ← sum_add_distrib, ← cutL_apply, map_sum]
      exact sum_congr rfl fun j m => if_pos m
    rw [show at' t 3 = [.sum t.partyList [(false, 2960), (true, 1312)]] by rw [ht]; rfl]
    show cut (2960, 1312) (∑ j ∈ t.partyList.toFinset, (b₃ j).sum) = _
    rw [Task.partyList, sort_toFinset, s, cut_cut, min_self, min_self]
  have l₄ (j) (m : j ∈ t.parties) : listOf t (at' t 4) b₄ j = (b₄ j).entry j := by
    rw [show at' t 4 = [.echo "coin" t.partyList (t.partyList ++ t.receiverList) [(false, 16), (true, 32)] []] by rw [ht]; rfl]
    refine list_echo ((mem_sort _).2 m) ?_
    simp only [b₄, sent1, u, MoulinMajority.Sealed.Keys.Seen.handHeld, if_pos m, cut_cut, min_self]
  obtain ⟨c₁, h₁⟩ := fit_of_curve (x := G.point) (s := t.parties) (f := t.f) (l := listOf t (at' t 4) b₄) (c := fun k => cut (16, 32) (cF k)) fun j m => by
    rw [l₄ j m]
    simp only [b₄, sent1, m, u, MoulinMajority.Sealed.Keys.Seen.handHeld, pF j m, if_true]
    rw [← cutL_apply, map_curve]; rfl
  let r := ResharingField.wide (c₁ 0)
  let b₅ (j) := (sent2 t j r).body (u j)
  have l₅ (j) (m : j ∈ act t) : listOf t (at' t 5) b₅ j = (b₅ j).entry j ∧ (b₅ j).entry j = ResharingField.fitSumL n r (heldH t j (u j)) := by
    have e : (b₅ j).entry j = ResharingField.fitSum n r (heldH t j (u j)) := if_pos m
    rw [show at' t 5 = [.echo "rows" (t.partyList ++ t.receiverList) t.receiverList [(false, 16), (true, 32)] []] by rw [ht]; rfl]
    exact ⟨list_echo (by simpa [Task.partyList, Task.receiverList, act] using m) (by rw [e]; exact ResharingField.cut_fitSum le_rfl le_rfl ..), e⟩
  have ox (j) (m : j ∈ t.parties) : listOf t (at' t 5) b₅ j = curve t.f (fun k => ResharingField.fitSumL n r (cH k)) (G.point j) := by
    rw [(l₅ j (mem_union_left _ m)).1, (l₅ j (mem_union_left _ m)).2, old j m, map_curve]
  have oy (j) (m : j ∈ t.receivers) : listOf t (at' t 5) b₅ j = curve (G.f ρ) (fun k => ResharingField.fitSumL n r (cT k)) (G.point j) := by
    rw [(l₅ j (mem_union_right _ m)).1, (l₅ j (mem_union_right _ m)).2, new j m, map_curve]
  obtain ⟨cx, hx⟩ := fit_of_curve ox
  obtain ⟨cy, hy⟩ := fit_of_curve oy
  have chk : ResharingField.wide (cx 0 - cy 0) = ResharingField.wide (ResharingField.fitSum n r σ) := by
    rw [fit_unique inj (fun a _ => (hG.1 a).2) many hx ox 0 (Nat.zero_le _), fit_unique (hr ▸ point_injOn hG ρ) (fun a _ => (hG.1 a).2) many' hy oy 0 (Nat.zero_le _),
      Up.fitSum_cut, ← map_sub, ResharingField.fitSumL_apply]
  let B : ℕ → Party G → Message G := fun
    | 1 => fun j => { deal := fun b => t.plan.entry t j ⟨fun i => (T j i, T i j), 0, 0⟩ b } | 3 => b₃ | 4 => b₄ | 5 => b₅ | _ => fun _ => {}
  have oe (j) : ownOf t T B j = own j := hand_deal ht T (fun _ => rfl) j
  let p₂ : PreCommit G (PrepResult G) := .send { echo := act t, step := .commit } fun _ _ => .done (handKept t)
  let p₁ (j) : PreCommit G (PrepResult G) := .send { body := fun o => { deal := fun b => t.plan.entry t j o b } } fun _ _ => p₂
  have e₀ (j) : t.plan.party t j = .send {} fun _ _ => p₁ j := by
    simp only [Plan.party, if_neg hne, if_neg (not_not.2 (Task.plain_of_new hne))]; rfl
  have cases {j} (m : j ∈ act t) {k} (le : k ≤ if j ∈ S then 2 else 3) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∧ j ∉ S := by
    split_ifs at le with e <;> simp [e] <;> omega
  have joins {j} (m : j ∈ act t) (e : j ∉ S) : j ∈ t.receivers := (mem_union.1 m).resolve_left (hp ▸ e)
  refine ⟨fun k => cut n (cT k + if k = 0 then σ else 0), ?_, B, fun _ => handKept t,
    fun | 0, j => t.plan.party t j | 1, j => p₁ j | 2, _ => p₂ | _, _ => .done (handKept t), u,
    fun k _ => if k = 3 then [.store key' fun o => cut n (o .keyMask + σ)] else [],
    fun | 0, j => (fun _ => none) <$> resharing t j key ρ no | 1, j => .send (sent1 t j) fun _ l => handMiddle t key ρ no j σ l
        | 2, j => .send (sent2 t j r) fun _ l => (fun _ => none) <$> handTail t key ρ no j σ r l
        | _, _ => .send { echo := t.receivers } fun _ _ => .ask (.report key') fun _ => .done none,
    fun _ => rfl, fun _ _ => by rw [pa]; rfl, fun k lt j _ => ?_, fun j _ m a e => ?_, fun j _ => ?_, fun j mj k le => ?_, fun j mj k le => ?_, fun _ _ _ => ⟨_, _, rfl⟩, fun k name x m => ?_⟩
  · dsimp only
    rw [if_pos rfl, ← short]
    funext k; simp only [cut, σ, cH, cat, n, Pi.add_apply, Pi.sub_apply]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs <;> first | rfl | omega | simp_all
  · rw [pa] at lt
    interval_cases k
    · exact ⟨_, _, e₀ j, rfl, fun _ _ => rfl, nofun, fun _ _ => rfl⟩
    · refine ⟨_, _, rfl, rfl, fun o ho => ?_, nofun, fun _ _ => rfl⟩
      obtain ⟨s, x, y⟩ := o
      obtain rfl : s = _ := ho.1 le_rfl
      rfl
    · exact ⟨_, _, rfl, rfl, fun _ _ => rfl, nofun, fun _ _ => rfl⟩
  · refine ⟨(fun _ => none) <$> resharing t j key ρ no, ?_, rfl, fun past h => ?_⟩
    · rw [oe] at e
      subst ht
      unfold MoulinMajority.Sealed.OnBytes.Moves.entered; dsimp only
      refine congrArg (fun o => MoulinMajority.Sealed.OnBytes.Moves.onward _ _ ⟨j, _, o, [], none, none⟩ _) (funext fun x => ?_)
      rw [e]
      by_cases hj : j ∈ S <;> cases x <;> simp [hj, u, v, MoulinMajority.Sealed.Keys.Seen.handHeld, handKept, Task.parties]
    · subst ht; exact follows_map _ (handing_shape h no)
  · exact ⟨cut_zero' _, by simp only [u, MoulinMajority.Sealed.Keys.Seen.handHeld]; split_ifs; exacts [by rw [cut_cut, min_self, min_self], cut_zero' _]⟩
  · rw [pa]
    rcases cases mj le with rfl | rfl | rfl | ⟨rfl, e⟩
    · exact ⟨_, _, hand_opens .., rfl, fun _ => ⟨nofun, fun y f => by rw [show y.sum = σ from f.1.trans sum₃]; rfl⟩⟩
    · refine ⟨_, _, rfl, rfl, fun _ => ⟨fun w => l₄ j (of_decide_eq_true w), fun y f => ?_⟩⟩
      show servedLog g (handMiddle t key ρ no j σ (listOf t (at' t 4) b₄)) = _
      rw [handMiddle, h₁]; rfl
    · refine ⟨_, _, rfl, rfl, fun lt => ⟨fun _ => (l₅ j mj).1, fun y f => ?_⟩⟩
      show servedLog g ((fun _ => none) <$> handTail t key ρ no j σ r (listOf t (at' t 5) b₅)) = _
      rw [hand_tail (joins mj fun w => by rw [if_pos w] at lt; omega) hx hy chk]; rfl
    · exact ⟨_, _, rfl, rfl, fun lt => by rw [if_neg e] at lt; omega⟩
  · split_ifs with e
    · subst e
      have m := joins mj fun w => by rw [if_pos w] at le; omega
      refine ⟨_, rfl, ?_⟩
      show cut n (u j .keyMask + σ) = _
      rw [show u j .keyMask = _ from (if_neg (apart m)).trans (pT j m), ← cutL_apply]
      refine Eq.trans (congrArg _ ?_) (map_curve (cutL n) ..)
      simp [curve, smul_add, sum_add_distrib, sum_range_succ']
    · rfl
  · subst ht
    rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp [at', Task.rounds] at m
theorem hand_script (hG : G.Ok) {key : KeyInfo} (home : key.committee = 0) (ok : (Task.reshare (G.members 0) key 1).Ok) (g : Oracles) (T : Table G) (rid : Dig) {c : ℕ → Vals}
    (short : cut (2944, 1280) (c 0) = c 0) : ∃ (c' : ℕ → Vals), c' 0 = c 0 ∧ ∃ B κ p own A q, Script (.reshare (G.members 0) key 1) T B rid g
      (fun j => if j ∈ G.members 0 then curve (G.f 0) c (G.point j) else 0) { key with runNo := MoulinMajority.Sealed.OnBytes.Moves.code rid, committee := 1 } (fun j => curve (G.f 1) c' (G.point j))
      κ p own A q (fun j => if j ∈ G.members 0 then 2 else 3) 3 := by
  have := hand_any hG rfl ok g T rid short
  rwa [show (Task.reshare (G.members 0) key 1).f = G.f 0 from congrArg G.f home] at this
end MoulinMajority.Witness.KeyRuns
