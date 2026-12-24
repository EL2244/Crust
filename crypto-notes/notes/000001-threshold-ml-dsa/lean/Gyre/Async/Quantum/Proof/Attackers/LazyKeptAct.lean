import Gyre.Async.Proof.Model.BasicInv
import Gyre.Async.Proof.Model.DealingInv
set_option linter.unusedSectionVars false
namespace Gyre.Async.Quantum.Lazy.Keep
open Gyre.Async Gyre.Async.Basic
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
def Fits (r : Committee P) : Prop := r.n ≤ 128 ∧ 2 * r.f + 1 ≤ r.t ∧ r.t ≤ r.n
def Sound (s : Sid P A) : Prop := Fits s.committee ∧ (s.hd.kind ≠ .sign → Fits s.hd.target) ∧ s.t ≤ s.m ∧ s.m ≤ s.t + s.a
def Need : Fact P A → Prop
  | .ok (.committee r) => Fits r
  | .joined s j _ => j ∈ s.members ∧ Sound s
  | .decoded _ v => v.length ≤ 3
  | .dealt s _ H => Sound s ∧ H.N.length ≤ 63
  | .made s _ (.deal ..) => Sound s
  | _ => True
def seen (y : Fact P A) : Bool := y matches .dealt .. | .made _ _ (.deal ..)
def sees : Fact P A → Option (Sid P A) | .dealt s .. | .made s _ (.deal ..) => some s | _ => none
def isDealt (y : Fact P A) : Bool := y matches .dealt ..
def isJoin (b : Local P A) : Bool := b matches .join _
def isDeal (b : Local P A) : Bool := b matches .deal _
def Joined (x : Proc P A) (s : Sid P A) : Prop := ∃ j sh, .joined s j sh ∈ x.mem
structure Inv (x : Proc P A) : Prop where
  logs : ∀ w s, Entry.opn s ∈ x.logs w → Ctx.openOk .none s = true
  need : ∀ y ∈ x.mem, Need y
  home : ∀ y ∈ x.mem, ∀ s, sees y = some s → Joined x s
structure Good (d : Bool) (x : Proc P A) (fs : List (Fact P A)) : Prop where
  need : ∀ y ∈ fs, Need y
  few : fs.countP seen ≤ if d then 128 else 0
  one : fs.countP isDealt ≤ 1
  home : ∀ y ∈ fs, ∀ s, sees y = some s → Joined x s
  fresh : ∀ s j sh, .joined s j sh ∈ fs → ∀ j' sh', .joined s j' sh' ∉ x.mem
variable {c : Ctx K A P} {F : Faults} {au : P → Signed P A → Bool} {x : Proc P A} {r : Res P A} {d : Bool}
theorem seen_kind {y : Fact P A} (e : seen y) : factKind y = 6 ∨ factKind y = 101 := by
  cases y
  case dealt => exact .inl rfl
  case made s l pay => cases pay <;> first | exact .inr rfl | cases e
  all_goals cases e
theorem seen_of {y : Fact P A} {s} (e : sees y = some s) : seen y := by
  cases y
  case dealt => rfl
  case made s l pay => cases pay <;> first | rfl | cases e
  all_goals cases e
theorem seen_dealt {y : Fact P A} (e : isDealt y) : seen y := by cases y <;> first | rfl | cases e
theorem unseen {fs : List (Fact P A)} (n : ∀ y ∈ fs, Need y) (h : ∀ y ∈ fs, ¬ seen y)
    (fresh : ∀ s j sh, .joined s j sh ∈ fs → ∀ j' sh', .joined s j' sh' ∉ x.mem) : Good d x fs :=
  ⟨n, by rw [List.countP_eq_zero.2 h]; omega, by rw [List.countP_eq_zero.2 fun y hy e => h y hy (seen_dealt e)]; omega,
    fun y hy _ e => (h y hy (seen_of e)).elim, fresh⟩
theorem quiet {fs : List (Fact P A)} (h : ∀ y ∈ fs, factKind y ∉ [0, 2, 6, 20, 101]) : Good d x fs := by
  refine unseen (fun y hy => ?_) ?_ fun s j sh e => absurd (h _ e) (by simp [factKind])
  · have := h y hy
    cases y <;> try trivial
    case ok => simp [factKind] at this
    case joined => simp [factKind] at this
    case decoded => simp [factKind] at this
    case dealt => simp [factKind] at this
    case made s l pay => cases pay <;> first | trivial | simp [factKind, payKind] at this
  · exact fun y hy e => h y hy (by rcases seen_kind e with e | e <;> simp [e])
theorem members_le (s : Sid P A) : s.m ≤ s.n := (List.length_filter_le _ _).trans (by simp [Sid.positions])
theorem good_deal (k : Inv x) {s y} (hy : c.live x s = some y) {keys H N} (hN : nOk s y.1 N = true) (eN : H.N = N)
    {fs : List (Fact P A)} (hf : ∀ z ∈ fs, factKind z ∈ [7, 8, 9]) {g : ℕ → List A × List A} :
    Good true x (.dealt s keys H :: fs ++ (s.members.filter fun l => decide (l ≠ y.1)).map fun l =>
      .made s l (.deal H (g l).1 (g l).2)) := by
  obtain ⟨mem, snd⟩ : y.1 ∈ s.members ∧ Sound s := k.need _ (live_some hy).2
  have q : Good false x fs := quiet fun z hz e => by have := hf z hz; simp at this e; omega
  have hm := members_le s
  have h1 := snd.1
  have J : Joined x s := ⟨_, _, (live_some hy).2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.cons_append, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
    refine ⟨⟨snd, ?_⟩, q.need, fun _ _ => snd⟩
    simp only [nOk, Bool.and_eq_true, decide_eq_true_eq] at hN
    have := h1.2.1; have := snd.2.2.1; have := h1.1
    change s.committee.n ≤ 128 at this
    rw [eN, hN.2.1]
    change s.committee.f ≤ 63
    change s.committee.t ≤ s.m at *
    change s.m ≤ s.committee.n at hm
    omega
  · have z : fs.countP seen = 0 := List.countP_eq_zero.2 fun z hz e => by
      have := hf z hz
      rcases seen_kind e with e | e <;> simp [e] at this
    have lt : (s.members.filter fun l => decide (l ≠ y.1)).length < s.members.length :=
      List.length_filter_lt_length_iff_exists.2 ⟨_, mem, by simp⟩
    have le := List.countP_le_length (p := seen) (l := (s.members.filter fun l => decide (l ≠ y.1)).map fun l =>
      Fact.made s l (.deal H (g l).1 (g l).2))
    have := h1.1
    change s.committee.n ≤ 128 at this
    change s.members.length ≤ s.committee.n at hm
    rw [List.cons_append, List.countP_cons, List.countP_append, z]
    rw [List.length_map] at le
    simp only [if_true]
    split <;> omega
  · have z : fs.countP isDealt = 0 := List.countP_eq_zero.2 fun z hz e => by
      have := hf z hz
      rcases seen_kind (seen_dealt e) with e | e <;> simp [e] at this
    rw [List.cons_append, List.countP_cons, List.countP_append, z, List.countP_eq_zero.2 (List.forall_mem_map.2 fun _ _ => by simp [isDealt])]
    split <;> omega
  · simp only [List.cons_append, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
    exact ⟨fun _ e => Option.some.inj e ▸ J, q.home, fun _ _ _ e => Option.some.inj e ▸ J⟩
  · intro s' j sh e
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, reduceCtorEq, false_or, and_false,
      exists_false, or_false] at e
    have := hf _ e
    simp [factKind] at this
theorem good_join (k : Inv x) {s} (hF : F = .none ∨ F = .only .joinAnyShare) (h : c.actJoin F x s = some r) :
    Good d x r.facts := by
  obtain ⟨j, sh, -, -, h1, h2, h3, h5, rfl⟩ := actJoin_some h
  have off (g : Flag) (e : g ≠ .joinAnyShare) : F g = false := by
    rcases hF with rfl | rfl
    · rfl
    · exact decide_eq_false e
  rw [off _ (by decide)] at h1 h2 h3 h5
  rw [off _ (by decide)] at h3
  simp only [Bool.false_eq_true, if_false, Bool.false_or, decide_eq_true_eq, Proc.approvesTask, Proc.has,
    Bool.and_eq_true, Bool.or_eq_true, Ctx.current, Log.isOpen] at h1 h2 h3 h5
  have op := openOk_spec (k.logs _ s h1.1.1)
  refine unseen (List.forall_mem_singleton.2 ⟨?_, k.need _ h3.1.1, fun n => k.need _ (h3.1.2.resolve_left n), op.2.2⟩)
    (by simp [seen]) fun _ _ _ e j' sh' => ?_
  · have := op.2.1
    refine List.mem_filter.2 ⟨?_, by simp [h2]⟩
    unfold Sid.life at h2
    split at h2
    · cases h2
    · obtain ⟨_, h4, -⟩ := Option.bind_eq_some_iff.1 h2
      have := (List.getElem?_eq_some_iff.1 h4).1
      simp only [Sid.positions, List.mem_range'_1]
      omega
  · cases List.mem_singleton.1 e
    exact Dealing.aboveMark_fresh h5 _ _
theorem good_kinds {b} (h : c.act F au x b = some r) (hb : ∀ n ∈ actKinds b, n ∉ [0, 2, 6, 20, 101]) : Good d x r.facts :=
  quiet fun y hy => hb _ (act_kinds h y hy)
theorem good_act (k : Inv x) {b} (hF : F = .none ∨ isJoin b ∧ F = .only .joinAnyShare)
    (h : c.act F au x b = some r) : Good (isDeal b) x r.facts := by
  cases b with
  | join s => exact good_join k (hF.imp id And.right) h
  | deal a =>
    obtain rfl : F = .none := hF.resolve_right (by simp [isJoin])
    cases a
    rotate_left
    iterate 10 exact good_kinds h (by simp [actKinds, dealKinds])
    simp only [Ctx.act, Ctx.actDealing, Ctx.actDeal, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, prev, -, h⟩ := h
    obtain ⟨t, rfl⟩ := ite_some h
    simp only [none_apply, Bool.false_or, Bool.and_eq_true] at t
    exact good_deal k hy t.1.2 rfl (fs := [_, _, _]) (by simp [factKind]) (g := fun l => (_, _))
  | out a =>
    rcases a with _ | _ | _ | _ | _
    rotate_left 2
    iterate 4 exact good_kinds h (by simp [actKinds, outKinds])
    simp only [Ctx.act, Ctx.actOut, Ctx.actDecode] at h
    obtain ⟨-, rfl⟩ := ite_some h
    refine unseen (List.forall_mem_singleton.2 ?_) (by simp [seen]) (by simp)
    simp only [Need, pairsAt, List.length_map, List.length_range, Sid.chunks']
    split <;> omega
  | _ => exact good_kinds h (by simp [actKinds, calcKinds])
end Gyre.Async.Quantum.Lazy.Keep
