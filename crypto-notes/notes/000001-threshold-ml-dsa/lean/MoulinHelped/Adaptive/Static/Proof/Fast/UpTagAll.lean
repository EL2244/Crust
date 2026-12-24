-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.UpTagAll`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TagBump
import MoulinHelped.Adaptive.Static.Proof.Fast.UpTagGood
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.UpTag
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p q : Passed' G} {γ : Gap G} {l : List Box.KeyState}
  {C : Crowd G} {j : Party G} {d : Transcript G} {a : OnlineRun G} {k n of : ℕ} {v σ K : Vals} {E : Party G → OutputShares}

def WellBump : Prop := ∀ (G : Setup) g (w : World G) s ds C (a : OnlineRun G) k β u, G.Ok → Well w g s ds → (w.crowds ds)[C.no]? = some C →
  ¬ C.t matches .batch .. → a.own.1 = C.no → s.Reached C a.party a.transcript → k ∈ Icc 3 5 → C.at a.transcript = C.lag k →
  (∀ j d, s.Tagged j d → C.Under d → C.at d ≠ C.lag k) →
  let v := vecAt s a k C.keyNo (C.record a.transcript) (C.sums a.transcript) u; let s' := bumped s a k C.keyNo β v
  ∃ p₀ E, Lifts C v E ∧ Well { w with committed := p₀ } g s' ds ∧ p₀.map (·.1) = w.committed.map (·.1) ∧
    World.crowds { w with committed := p₀ } ds = (w.crowds ds).set C.no (raised C E) ∧
    ∀ j d, s.Reached C j d → C.at d ≤ C.lag k → s'.Reached (raised C E) j d

theorem element_only {p : ℕ → Prop × Prop} (h : ¬ (p n).1 ∧ ¬ (p n).2) (u : Vals) : element (only p u) n = 0 := by
  rw [element, ← wide_cut (n := (8, 16)) le_rfl le_rfl, ← wide_zero]
  refine congrArg _ (funext fun i => Prod.ext ?_ ?_) <;> simp only [cut, skip, only] <;> split_ifs with a b c
  · exact absurd ((show (8 * n + i) / 8 = n by omega) ▸ c) h.1
  all_goals first | rfl | exact absurd ((show (16 * n + i) / 16 = n by omega) ▸ c) h.2
theorem element_vec {hand : Prop} {r d u} (h : ¬ if k = 3 then n < 2 ∨ n = 6 ∧ hand else n = k) (h6 : hand → n ≠ 6) :
    element (kept hand k r (picks hand k d u)) n = 0 :=
  (element_kept hand k _ h6).trans (by unfold picks; exact element_only (p := fun _ => (_, _)) ⟨fun c => h c.1, fun c => h c.1⟩ u)
theorem kept_congr {hand : Prop} {r r'} (h : hand → r = r') : kept hand k r = kept hand k r' := by
  funext u; unfold kept; split_ifs with c
  · rw [h c.1]
  · rfl
theorem coin_of (ok : C.t.Ok) : C.coinAt = if C.t.receivers ≠ ∅ then 7 else 6 := by
  unfold Crowd.coinAt
  rcases e : C.t with _ | _ | _
  exacts [(if_neg fun h => h rfl).symm, (if_neg fun h => h rfl).symm, (if_pos (e ▸ new_of_hand ok e)).symm]

section
variable (hG : G.Ok) (ok : C.t.Ok) (hb : ¬ C.t matches .batch ..)
include hG ok hb
theorem total_test {γ : Party G → OutputShares} (h : ∀ j ∈ C.t.testers, γ j .tagTest = vanishing (G.committee j) j • σ) :
    secretOf C.t.testers (G.f (land C.t)) γ .tagTest = σ := by
  rw [total_congr (v' := fun j => vanishing (land C.t) j • (Pi.single .tagTest σ : OutputShares)) (x' := .tagTest) fun j hj => by
    rw [h j (mem_sdiff.1 hj).1, home_of ok hb (mem_sdiff.1 hj).1, Pi.smul_apply, Pi.single_eq_same],
    total_Z hG (testers_eq ok hb).1.le (testers_count hG ok hb), Pi.single_eq_same]
theorem total_lin {γ : Party G → OutputShares} {L : OutputShares → Vals} (hL : Lin L) (h : ∀ j ∈ C.t.testers, L (γ j) = vanishing (G.committee j) j • K) :
    L (secretOf C.t.testers (G.f (land C.t)) γ) = K := by
  have e := total_test hG ok hb (γ := fun j => Pi.single .tagTest (L (γ j))) fun j hj => (Pi.single_eq_same ..).trans (h j hj)
  rw [← e]
  simp only [secretOf, through, Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same]
  exact (map_sum (IsLinearMap.mk' L hL) _ _).trans (sum_congr rfl fun a _ => hL.2 _ _)
theorem raised_totT (L : Lifts C v E) : (raised C E).totT = C.totT + Pi.single .tagTest v := by
  have z := total_Z hG (testers_eq ok hb).1.le (testers_count hG ok hb) (Pi.single .tagTest v)
  rw [← (testers_eq ok hb).2] at z
  refine Eq.trans ?_ ((total_add ..).trans (congrArg (C.totT + ·) z))
  refine funext fun x => total_congr fun j hj => ?_
  replace hj : j ∈ C.t.testers := (mem_sdiff.1 hj).1
  show E j x = _
  rw [L j (tester_seat hj), if_pos hj, home_of ok hb hj, Pi.single_smul]; rfl
theorem raised_r (L : Lifts C v E) (h : element v C.coinAt = 0) : (raised C E).r = C.r := by
  show wide (entryCoin C.coinAt (raised C E).totT) = _
  rw [raised_totT hG ok hb L, entryCoin, Pi.add_apply, Pi.single_eq_same, element_add, h, add_zero]; rfl
theorem raised_l (L : Lifts C v E) (h : element v 0 = 0) (d : Transcript G) : element ((raised C E).l d) 0 = element (C.l d) 0 := by
  have z : recLin C d (Pi.single .tagTest v) = 0 := by
    have k (r) : keyTaggedLin r (Pi.single .tagTest v) = 0 := (keyLin_gap _ (Pi.single_eq_of_ne (show Output.macKeys ≠ .tagTest from nofun) _)).trans (by
      rw [Pi.single_eq_of_ne (show Output.key ≠ .tagTest from nofun), Pi.single_eq_of_ne (show Output.tieMask ≠ .tagTest from nofun)]
      exact map_zero (cutL _))
    unfold recLin; cases C.t
    exacts [k _, k _, (congrArg (cut _) (Pi.single_eq_of_ne (show Output.keyMask ≠ .tagTest from nofun) _)).trans (map_zero (cutL _))]
  rw [Crowd.l, Crowd.l, entryKey_zero, entryKey_zero, raised_totT hG ok hb L, show (raised C E).record d = C.record d from rfl,
    (aff_record C d).add, z, add_zero, Pi.add_apply, Pi.single_eq_same, element_add, h, add_zero]
end
theorem held_less (h : ∃ b ∈ s.runs, b.party = j ∧ b.own.1 = n) : (s.less γ l).sharesOf n j = s.sharesOf n j - γ n j := by
  have e : (s.less γ l).sharesOf n j = ((s.runs.find? fun b => b.party = j ∧ b.own.1 = n).map (·.less γ)).elim 0 (·.own.2) :=
    congrArg (Option.elim · _ _) (List.find?_map ..)
  rw [e, State.sharesOf]
  cases hx : s.runs.find? fun b => b.party = j ∧ b.own.1 = n with
  | none => obtain ⟨b, hb, c⟩ := h; exact absurd (decide_eq_true c) (List.find?_eq_none.1 hx b hb)
  | some b =>
    have := List.find?_some hx
    simp only [decide_eq_true_eq] at this
    obtain ⟨rfl, rfl⟩ := this; rfl
theorem lookup_keys {α β : Type} [BEq α] [LawfulBEq α] {x y : List (α × β)} (h : x.map (·.1) = y.map (·.1)) (a : α) :
    (x.lookup a).isSome ↔ (y.lookup a).isSome := by
  have e (x : List (α × β)) : (x.lookup a).isSome ↔ a ∈ x.map (·.1) := by
    simp only [List.lookup_isSome_iff, List.mem_map, beq_iff_eq, eq_comm (a := a)]
  rw [e, e, h]

theorem shift_of (ok : C.t.Ok) (hk : k ∈ Icc 3 5) {hand : Prop} (hh : hand ↔ C.t.receivers ≠ ∅) (r : _) (fl : Prop × Prop) (y : _)
    (e1 : k ≠ 3 → element σ 1 = combineBy C.r (shareBlock K)) : ∃ δ, let σ' := σ + kept hand k r (picks hand k fl δ)
    (∀ e ∈ [0, 2, 3, 5, C.coinAt], element σ' e = element σ e) ∧ element σ' 1 = combineBy C.r (shareBlock K) ∧
    (k = 3 → C.more C.r (Pi.single .keyMask K + Pi.single .tagTest σ') = 0) ∧ (k = 4 → element σ' 4 = y * element σ' 1) ∧
    (k = 5 → σ' = σ) := by
  have coin := coin_of ok
  have ne {e} (h : e ∈ [0, 2, 3, 5, C.coinAt]) : e ≠ 1 ∧ e ≠ 4 ∧ (hand → e ≠ 6) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    by_cases c : C.t.receivers ≠ ∅
    · rw [if_pos c] at coin; omega
    · rw [if_neg c] at coin; exact ⟨by omega, by omega, fun x => absurd (hh.1 x) c⟩
  obtain rfl | rfl | rfl : k = 3 ∨ k = 4 ∨ k = 5 := by have := mem_Icc.1 hk; omega
  · let x := spot 1 (combineBy C.r (shareBlock K) - element σ 1)
    let β := if hand then -wide (fitSum (5960, 2704) C.r (cat (5912, 2608) K (σ + x))) else 0
    have e : kept hand 3 r (picks hand 3 fl (x + spot 6 β)) = x + spot 6 β := by
      rw [kept, if_neg fun c => c.2 rfl, picks, only_add, only_spot (by decide) (by simp)]
      by_cases c : hand
      · rw [only_spot (by decide) (by simp [c])]
      · have z : spot 6 β = 0 := by rw [show β = 0 from if_neg c, spot, narrow_zero, cat_zero]
        rw [z]
        exact congrArg _ (funext fun i => by simp [only, cut])
    refine ⟨x + spot 6 β, ?_⟩
    simp only [e, element_add, x, element_spot]
    refine ⟨fun n hn => ?_, by simp, fun _ => ?_, nofun, nofun⟩
    · rw [if_neg (ne hn).1, zero_add]
      by_cases c : hand
      · rw [if_neg ((ne hn).2.2 c), add_zero]
      · rw [show β = 0 from if_neg c, ite_self, add_zero]
    · unfold Crowd.more
      rcases ht : C.t with _ | _ | _
      · rfl
      · rfl
      · have c : hand := hh.2 (new_of_hand ok ht)
        show fitSum _ _ (cat _ (_ + _) (_ + _)) = 0
        rw [Pi.single_eq_same, Pi.single_eq_of_ne (show Output.keyMask ≠ .tagTest from nofun), Pi.single_eq_same,
          Pi.single_eq_of_ne (show Output.tagTest ≠ .keyMask from nofun), add_zero, zero_add, ← add_assoc,
          fit_add, fit_spot, show β = _ from if_pos c, ← narrowAdd_apply, map_neg, narrowAdd_apply, narrow_wide, cut_fitSum le_rfl le_rfl,
          add_neg_cancel]
  · have e (n) (h : hand → n ≠ 6) : element (kept hand 4 r (picks hand 4 fl (spot 4 (y * element σ 1 - element σ 4)))) n =
        if n = 4 then y * element σ 1 - element σ 4 else 0 := by
      rw [element_kept _ _ _ h, picks, only_spot (by decide) (by simp), element_spot]
    refine ⟨spot 4 (y * element σ 1 - element σ 4), fun n hn => ?_, ?_, nofun, fun _ => ?_, nofun⟩
    · rw [element_add, e n (ne hn).2.2, if_neg (ne hn).2.1, add_zero]
    · rw [element_add, e 1 fun _ => by decide, if_neg (by decide), add_zero, e1 (by decide)]
    · rw [element_add, element_add, e 1 fun _ => by decide, e 4 fun _ => by decide, if_pos rfl, if_neg (by decide), add_zero,
        add_sub_cancel]
  · have z : kept hand 5 r (picks hand 5 fl 0) = 0 := by
      have := kept_add (r := r) hand 5 (picks hand 5 fl 0) (picks hand 5 fl 0)
      rw [picks, ← only_add, add_zero] at this
      exact left_eq_add.1 this
    exact ⟨0, by simp only [z, add_zero]; exact ⟨fun _ _ => trivial, e1 (by decide), nofun, nofun, fun _ => trivial⟩⟩

theorem test_bumped (hG : G.Ok) (ok : C.t.Ok) (hb : ¬ C.t matches .batch ..) {γ γ' : Party G → OutputShares} (H : HidesTest s C γ K σ)
    (L : Lifts C v E) (hk : n ∈ Icc 3 5) (re : s.Reached C j d) (ha : C.at d = C.lag n) (nd : ¬ s.Drawn C.no n)
    (drawn : ∀ {j d m}, s.Reached C j d → m ∈ Icc 3 5 → C.lag m < C.at d → s.Drawn C.no m) {s' : State G}
    (dr : ∀ m ≠ 0, s'.Drawn C.no m ↔ m = n ∨ s.Drawn C.no m) (tags : s'.tags = s.tags)
    (rch : ∀ j d, s.Reached C j d → C.at d ≤ C.lag n → s'.Reached (raised C E) j d) (vz : element v C.coinAt = 0)
    (v0 : n ≠ 3 → element v 0 = 0) {σ' : Vals} (ht : ∀ j ∈ C.t.testers, γ' j .tagTest = vanishing (G.committee j) j • σ')
    (c1 : ∀ e ∈ [0, 2, 3, 5, C.coinAt], element σ' e = element σ e) (c2 : element σ' 1 = combineBy C.r (shareBlock K))
    (c3 : n = 3 → C.more C.r (Pi.single .keyMask K + Pi.single .tagTest σ') = 0) (c4 : n = 4 → element σ' 4 = element (C.l d) 0 * element σ' 1)
    (c5 : n = 5 → σ' = σ) : HidesTest s' (raised C E) γ' K σ' := by
  have hn := mem_Icc.1 hk
  have past {m} (h : m < n) (h2 : 2 ≤ m) : C.lag m < C.at d := ha ▸ (lag_lt h2).2 h
  have r := raised_r hG ok hb L vz
  have t3 : s'.Drawn C.no 3 := (dr 3 (by decide)).2 ((Classical.em _).imp_right fun c => drawn re (by decide) (past (by omega) (by decide)))
  refine ⟨ht, fun e he => (c1 e he).trans (H.calm e he), fun c => absurd t3 c, fun _ => ⟨?_, r.symm ▸ c2, fun c => ?_⟩, fun c => ?_,
    fun j d t u m hm e => (dr m (by have := mem_Icc.1 hm; omega)).2 (.inr (H.sent j d (by unfold State.Tagged at t ⊢; rwa [tags] at t) u m hm e))⟩
  · by_cases c : n = 3
    · exact ⟨_, _, rch _ _ re ha.le, c ▸ ha⟩
    · obtain ⟨j, d, h1, h2⟩ := (H.key (drawn re (by decide) (past (by omega) (by decide)))).1
      exact ⟨j, d, rch j d h1 (h2 ▸ ((lag_lt (by decide)).2 (by omega)).le), h2⟩
  · rw [r]
    obtain rfl | rfl | rfl : n = 3 ∨ n = 4 ∨ n = 5 := by omega
    · exact c3 rfl
    · exact absurd ((dr 4 (by decide)).2 (.inl rfl)) c
    · exact absurd ((dr 4 (by decide)).2 (.inr (drawn re (by decide) (past (by decide) (by decide))))) c
  · obtain rfl | rfl | rfl : n = 3 ∨ n = 4 ∨ n = 5 := by omega
    · obtain ⟨j, d, h1, h2, -⟩ := H.gap (((dr 4 (by decide)).1 c).resolve_left (by decide))
      exact absurd (drawn h1 (by decide) (h2 ▸ (lag_lt (by decide)).2 (by decide))) nd
    · exact ⟨_, _, rch _ _ re ha.le, ha, (c4 rfl).trans (congrArg (· * _) (raised_l hG ok hb L (v0 (by decide)) _).symm)⟩
    · obtain ⟨j, d, h1, h2, h3⟩ := H.gap (((dr 4 (by decide)).1 c).resolve_left (by decide))
      refine ⟨j, d, rch j d h1 (h2 ▸ ((lag_lt (by decide)).2 (by decide)).le), h2, ?_⟩
      rw [raised_l hG ok hb L (v0 (by decide)), c5 rfl, h3]
theorem bumps (enters : Enters) (wb : WellBump) : Bumps := by
  intro G g w s ds q p γ l C a b r f κ n hG P hC hbm nb ea re hf st n2 nd F F' h
  have W := P.well
  have ok := W.tidy.ok hC
  obtain ⟨hb, hn, ha⟩ : ¬ C.t matches .batch .. ∧ n ∈ Icc 2 5 ∧ C.at a.transcript = C.lag n := by
    have D : C.Does g a.party a.transcript (.send f κ) ((C.flow g a.party a.transcript).asks g) := hf ▸ C.does g a.party a.transcript
    generalize (C.flow g a.party a.transcript).asks g = x at D
    cases D with
    | tag h1 h2 h3 => obtain ⟨rfl, -⟩ := Step.tag.inj st; exact ⟨h1, h2, h3⟩
    | _ => cases st
  have hk : n ∈ Icc 3 5 := by have := mem_Icc.1 hn; exact mem_Icc.2 ⟨by omega, this.2⟩
  have na : a.own.1 = C.no := ea ▸ nb
  have ta : a.transcript.task = C.t := re.under.t
  have past {m} (h : m < n) (h2 : 2 ≤ m) : C.lag m < C.at a.transcript := ha ▸ (lag_lt h2).2 h
  have p2 := past (m := 2) (by have := mem_Icc.1 hk; omega) le_rfl
  have hi := (re.rows 2 (by decide) hb p2).1
  have all (j) (hj : j ∈ C.t.testers \ G.corrupt) : ∃ b ∈ s.runs, b.party = j ∧ b.own.1 = C.no :=
    let ⟨b, h1, h2, h3, _⟩ := W.tidy.has_run hC (tagged_past hb (by decide) re p2 hj) (re.under.upto _); ⟨b, h1, h2, h3⟩
  obtain ⟨σ, H⟩ := hides_test P.joined hC hb
  obtain ⟨j₀, hj₀⟩ := card_pos.1 (Nat.zero_lt_of_lt (testers_count hG ok hb))
  have drawn {j d m} (re : s.Reached C j d) (hm : m ∈ Icc 3 5) (h : C.lag m < C.at d) : s.Drawn C.no m :=
    H.sent j₀ _ (tagged_past hb (by have := mem_Icc.1 hm; exact mem_Icc.2 ⟨by omega, this.2⟩) re h hj₀) (re.under.upto _) m hm
      (Crowd.at_upto h.le)
  have three (h : n ≠ 3) : s.Drawn C.no 3 := drawn re (by decide) (past (by have := mem_Icc.1 hk; omega) (by decide))
  have lt : C.keyNo < l.length := by
    unfold Crowd.keyNo
    rcases ht : C.t with _ | _ | _
    · exact (P.joined.make hC ht).lt
    · exact absurd (by rw [ht]) hb
    · obtain ⟨_, hk, _⟩ := P.joined.has_key hG W hC (.inr ⟨_, ht⟩); exact (List.getElem?_eq_some_iff.1 hk).1
  set x := C.record a.transcript
  set K := boxKey l C.keyNo
  have tot : totAt (s.less γ l) (a.less γ) = totAt s a - secretOf C.t.testers (G.f (land C.t)) (γ C.no) := by
    rw [eq_sub_iff_add_eq, totAt, totAt, show (a.less γ).transcript = a.transcript from rfl, show (a.less γ).party = a.party from rfl,
      show (a.less γ).own.1 = C.no from na, na, ta, home_of ok hb hi, ← total_add]
    exact funext fun y => total_congr fun j hj => by rw [Pi.add_apply, held_less (all j hj), sub_add_cancel]
  have tt (e) (h : element σ e = 0) : element (totAt (s.less γ l) (a.less γ) .tagTest) e = element (totAt s a .tagTest) e := by
    rw [tot, Pi.sub_apply, total_test hG ok hb H.test, element_sub, h, sub_zero]
  have xt : x (totAt (s.less γ l) (a.less γ)) = x (totAt s a) - K := by
    rw [tot]
    exact ((aff_record C a.transcript).sub ..).trans
      (congrArg _ (total_lin hG ok hb (aff_record C a.transcript).1 fun j hj => rec_gap enters hG W P.joined hC hb re p2 hj _))
  have base : baseAt (s.less γ l) (a.less γ) C.keyNo x = baseAt s a C.keyNo x - K := by
    unfold baseAt
    cases e : s.fast.drawn.lookup (C.keyNo, 0) with
    | some y => exact congrArg (Option.getD · _) (P.sided.base _ y e).2
    | none =>
      have : γ.drawn.lookup (C.keyNo, 0) = none := Option.not_isSome_iff_eq_none.1 (mt (lookup_keys P.sided.drawn.1 _).1 (by simp [e]))
      refine (congrArg (Option.getD · _) this).trans ?_
      rw [Option.getD_none, Option.getD_none, xt, ← cutL_apply, map_sub, cutL_apply, cutL_apply, cut_boxKey]
  have vec (u) : vecAt (s.less γ l) (a.less γ) n C.keyNo x (C.sums a.transcript) u = vecAt s a n C.keyNo x (C.sums a.transcript) u := by
    have e : errAt (s.less γ l) (a.less γ) C.keyNo x (C.sums a.transcript) = errAt s a C.keyNo x (C.sums a.transcript) := by
      rw [errAt, xt, base, tt 2 (H.calm 2 (by simp)), sub_sub_sub_cancel_right]; rfl
    simp only [vecAt, e, show (a.less γ).transcript = a.transcript from rfl]
    rw [kept_congr fun c => tt 7 (H.calm 7 (by rw [coin_of ok, if_pos (ta ▸ c)]; simp))]
  have d : Draws s a.own.1 n := fun c => c.elim n2 (na ▸ nd)
  have d' : Draws (s.less γ l) (a.less γ).own.1 n := fun c => c.elim n2 fun c => d (.inr ((lookup_keys P.sided.drawn.1 _).1 c))
  rw [st, retagging, retagging, fixed_retag d, fixed_retag d', Up.mean_map, Up.mean_map]
  simp only [vec, base]
  obtain ⟨δ, c1, c2, c3, c4, c5⟩ := shift_of (σ := σ) (K := K) ok hk (hand := a.transcript.task.receivers ≠ ∅) (by rw [ta]) (element (totAt s a .tagTest) 7)
    (∃ g, (errAt s a C.keyNo x (C.sums a.transcript) g).1 ≠ 0, ∃ g, (errAt s a C.keyNo x (C.sums a.transcript) g).2 ≠ 0)
    (element (C.l a.transcript) 0) fun c => (H.key (three c)).2.1
  refine (mean_shift _ n _ δ fun v => F (bumped s a n C.keyNo (baseAt s a C.keyNo x) v)).trans_le (Up.mean_mono _ fun u _ => ?_)
  have sum : vecAt s a n C.keyNo x (C.sums a.transcript) (nth u) + vecAt s a n C.keyNo x (C.sums a.transcript) δ =
      vecAt s a n C.keyNo x (C.sums a.transcript) (nth u + δ) := by simp only [vecAt, picks, only_add, kept_add]
  change _ → σ + vecAt s a n C.keyNo x (C.sums a.transcript) δ = σ at c5
  change ∀ e ∈ _, element (σ + vecAt s a n C.keyNo x (C.sums a.transcript) δ) e = _ at c1
  change element (σ + vecAt s a n C.keyNo x (C.sums a.transcript) δ) 1 = _ at c2
  change _ → C.more C.r (_ + Pi.single .tagTest (σ + vecAt s a n C.keyNo x (C.sums a.transcript) δ)) = 0 at c3
  change _ → element (σ + vecAt s a n C.keyNo x (C.sums a.transcript) δ) 4 = _ * element (σ + vecAt s a n C.keyNo x (C.sums a.transcript) δ) 1 at c4
  obtain ⟨p₀, E, L, W', rids, cs, rch⟩ := wb G g w s ds C a n (baseAt s a C.keyNo x) (nth u + δ) hG W hC hb na re hk ha
    fun j d t u e => nd (H.sent j d t u n hk e)
  rw [← sum] at L W' rch
  change F (bumped s a n _ _ (vecAt s a n C.keyNo x (C.sums a.transcript) (nth u) + vecAt s a n C.keyNo x (C.sums a.transcript) δ)) ≤ _
  have z (u) {e} (h : ¬ if n = 3 then e < 2 ∨ e = 6 ∧ a.transcript.task.receivers ≠ ∅ else e = n) (h6 : a.transcript.task.receivers ≠ ∅ → e ≠ 6) :
      element (vecAt s a n C.keyNo x (C.sums a.transcript) u) e = 0 := element_vec h h6
  have zc (u) : element (vecAt s a n C.keyNo x (C.sums a.transcript) u) C.coinAt = 0 := by
    have := mem_Icc.1 hk
    rw [coin_of ok, ← ta]
    refine z u ?_ ?_ <;> split_ifs <;> simp_all <;> omega
  have sup : bumped s a n C.keyNo (baseAt s a C.keyNo x) (vecAt s a n C.keyNo x (C.sums a.transcript) (nth u) +
      vecAt s a n C.keyNo x (C.sums a.transcript) δ) ∈ (fixed g (retagging a f.step s)).support := by
    rw [st, retagging, fixed_retag d]
    exact (PMF.mem_support_map_iff ..).2 ⟨u + fun k : Fin 128 => δ k, Up.mem_support_unif _,
      congrArg _ (by simp only [vecAt, picks, only_nth, kept_add])⟩
  have vz := sum ▸ zc (nth u + δ)
  have v0 (c : n ≠ 3) := sum ▸ z (nth u + δ) (e := 0) (by rw [if_neg c]; have := mem_Icc.1 hk; omega) fun _ => by decide
  clear z zc sum
  generalize vecAt s a n C.keyNo x (C.sums a.transcript) δ = δ' at *
  generalize hv : vecAt s a n C.keyNo x (C.sums a.transcript) (nth u) = v' at *
  have dr {m} (hm : m ≠ 0) := drawn_bumped (s := s) (a := a) (k := n) (of := C.keyNo) (β := baseAt s a C.keyNo x) (v := v' + δ')
    (no := C.no) hm
  have t3 : (bumped s a n C.keyNo (baseAt s a C.keyNo x) (v' + δ')).Drawn C.no 3 := (dr (by decide)).2 (by
    by_cases c : n = 3
    exacts [.inl (by rw [na, c]), .inr (three c)])
  rw [less_bumped (v := v' + δ') (β := baseAt s a C.keyNo x) ok hb na ta hi, add_sub_cancel_left]
  refine h _ p₀ _ sup (paired_bumped P hC hb na hk all lt L W' rids cs t3 ⟨σ + δ', test_bumped hG ok hb H L hk re ha nd drawn
    (fun m hm => (dr hm).trans (by rw [na, Prod.mk.injEq, and_iff_right rfl])) rfl rch vz v0 (fun j hj => ?_) c1 c2 c3 c4 c5⟩)
  show update γ.pts C.no _ C.no j .tagTest = _
  rw [update_self, if_pos hj, Pi.add_apply, Pi.single_eq_same, H.test j hj, smul_add]
theorem wellBump : WellBump := by
  intro G g w s ds C a k β u hG W hC hb na re hk ha un v s'
  have ok := W.tidy.ok hC
  have ta : a.transcript.task = C.t := re.under.t
  have p2 : C.lag 2 < C.at a.transcript := ha ▸ (lag_lt le_rfl).2 (mem_Icc.1 hk).1
  have hi := (re.rows 2 (by decide) hb p2).1
  have tot : totAt s a .tagTest = C.totT .tagTest := by
    rw [totAt, ta, home_of ok hb hi, na, Crowd.totT, (testers_eq ok hb).2]
    refine total_congr fun j hj => ?_
    obtain ⟨b, h1, h2, h3, -⟩ := W.tidy.has_run hC (tagged_past hb (by decide) re p2 hj) (re.under.upto _)
    unfold State.sharesOf
    cases hx : s.runs.find? fun b => b.party = j ∧ b.own.1 = C.no with
    | none => exact absurd (decide_eq_true ⟨h2, h3⟩) (List.find?_eq_none.1 hx b h1)
    | some b =>
      have c := List.find?_some hx
      simp only [decide_eq_true_eq] at c
      have F := W.tidy.fine hC (List.mem_of_find?_eq_some hx) c.2
      obtain ⟨x, hx⟩ := F.own
      rw [Option.elim, hx, Crowd.owns, if_neg, Pi.add_apply, Pi.single_eq_of_ne (show Output.tagTest ≠ .wideMask from nofun), add_zero, c.1]
      rintro (h | ⟨p, h⟩)
      · exact hb h.1
      · obtain ⟨-, -, -, S, key, K, e, -⟩ := F.kept p h; exact hb (by rw [e])
  have hv : v = Tags.noted (C.t.receivers ≠ ∅) k C.r (errAt s a C.keyNo (C.record a.transcript) (C.sums a.transcript)) u := by
    simp only [v, vecAt, ta]
    rw [kept_congr (r' := C.r) fun c => by rw [tot, Crowd.r, entryCoin, wide_narrow, coin_of ok, if_pos c]]
    rfl
  obtain ⟨h1, h2, h3⟩ := Tags.well_bump hG W hC hb re ⟨re.under, ha⟩ hk (fun τ hτ c => un τ.1 τ.2.1 ⟨τ, hτ, rfl, rfl⟩ c.1 c.2)
    (errAt s a C.keyNo (C.record a.transcript) (C.sums a.transcript)) u s'.fast.drawn
  rw [← hv] at h1 h2 h3
  have e : { (Tags.shift w (Pi.single C.no v)).state s with fast.drawn := s'.fast.drawn } = s' := by
    rw [Tags.shift_state]
    refine congrArg (fun x => { s' with runs := x }) (List.map_congr_left fun b _ => ?_)
    unfold lifted
    rw [na, ta, home_of ok hb hi]
    split_ifs with c
    · show ({ b with own := (b.own.1, b.own.2 + Tags.lump (Tags.taskAt w b.own.1) (Pi.single (M := fun _ => Vals) C.no v b.own.1) b.party) } : OnlineRun G) = _
      rw [c.1, Tags.lump_crowd W.owes hC, Pi.single_eq_same, Tags.lump_test hb c.2]; rfl
    · refine Tags.run_zero ?_
      by_cases n : b.own.1 = C.no
      · rw [n, Tags.lump_crowd W.owes hC]; exact Tags.lump_out (.inl fun h => c ⟨n, h⟩) _
      · rw [Pi.single_eq_of_ne n, Tags.lump_zero]; rfl
  rw [e] at h1 h3
  refine ⟨_, (Tags.turned v C).E, fun j hj => ?_, h1, Tags.world_rids _ w, h2, fun j d r h => (h3 j d h).2 r⟩
  show _ + fill C.t j 0 (Tags.bump C.t v j) = _
  rw [Tags.fill_bump ok hj]
  split_ifs with c
  · rw [Tags.lump_test hb c, home_of ok hb c]; rfl
  · rw [Tags.lump_out (.inl c), add_zero]
theorem bumps_of (enters : Enters) : Bumps := bumps enters wellBump
end MoulinHelped.Adaptive.UpTag
