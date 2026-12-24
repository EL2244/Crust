import MoulinHelped.Adaptive.Proof.MoreBoxedSum
import MoulinHelped.Adaptive.Proof.MoreBoxedGain
/-! # Two sides with the same closed rounds -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}
variable {σ e o : OutputShares}

theorem Chain.round_at (ch : Chain Sx Sp w Cl) (ro : Roster w) (hC : C ∈ crowds w) (cl : Cl d) (under : C.Under d) : Round C d := by
  obtain ⟨C', hC', r⟩ := ch.round d cl
  exact ro.apart C hC C' hC' d under r.under ▸ r
theorem Chain.drop (ch : Chain Sx Sp w Cl) (hC : C ∈ crowds w) (cl : Cl d) (under : C.Under d) (k : ℕ) (hk : k + 3 ≤ C.at d) :
    Cl ⟨d.task, d.past.drop k⟩ ∧ C.Under ⟨d.task, d.past.drop k⟩ := by
  let _ : Bad := ⟨fun _ => False⟩
  have len := under.length
  refine ⟨?_, under.pre_of (drop_pre d (by omega)) (by simp only [List.length_drop]; omega)⟩
  induction k with
  | zero => exact cl
  | succ k ih =>
    have := ch.pred _ (ih (by omega)) C hC (under.pre_of (drop_pre d (by omega)) (by simp only [List.length_drop]; omega))
      (by simp only [Crowd.at, List.length_drop] at hk ⊢; omega)
    simpa only [More.pred, List.tail_drop] using this
theorem Chain.top_with (ch : Chain Sx Sp w Cl) (ro : Roster w) (hC : C ∈ crowds w) {k : ℕ} (cl : Cl d) (under : C.Under d) (hk : k ∈ C.ts d) :
    ∃ d', Top Cl d' ∧ C.Under d' ∧ k ∈ C.ts d' := by
  let _ : Bad := ⟨fun _ => False⟩
  generalize hm : 6 - C.at d = m
  induction m generalizing d with
  | zero =>
    refine ⟨d, ⟨cl, fun r c => ?_⟩, under, hk⟩
    have := (ch.round_at ro hC c (under.cons r)).most
    rw [under.at_cons] at this
    omega
  | succ m ih =>
    by_cases top : Top Cl d
    · exact ⟨d, top, under, hk⟩
    obtain ⟨r, c⟩ : ∃ r, Cl ⟨d.task, r :: d.past⟩ := by_contra fun no => top ⟨cl, fun r c => no ⟨r, c⟩⟩
    refine ih c (under.cons r) ?_ (by rw [under.at_cons]; omega)
    exact Crowd.ts_pre (d.pre_cons r) (ch.round_at ro hC cl under).short.1.2 ▸ hk
theorem Roster.record (ro : Roster w) (len : n.moved.length = w.committed.length) (hC : C ∈ crowds w) : ∃ y, n.moved[C.no]? = some y := by
  obtain ⟨no, hno⟩ := List.getElem?_of_mem hC
  obtain ⟨e, -, -, ⟨I, hI, -⟩, -⟩ := ro.one no C hno
  exact ⟨_, List.getElem?_eq_getElem (by rw [e, len]; exact (List.getElem?_eq_some_iff.1 hI).1)⟩
theorem base_bare (hb : bare l' = bare l) (C : Crowd G) : base C l' = base C l := by
  funext k; unfold base; rw [hb]
theorem sums_eq (h : Boxed g Sx Sp Cl w n l) (h' : Boxed g Sx Sp Cl' w n' l') (ro : Roster w) (ch : Chain Sx Sp w Cl) (ch' : Chain Sx Sp w Cl')
    (len : n.moved.length = w.committed.length) (e : n'.moved = n.moved ∧ n'.masks = n.masks) (hb : bare l' = bare l) (hC : C ∈ crowds w)
    (cl : Cl d) (cl' : Cl' d) (under : C.Under d) : n'.sums d = n.sums d := by
  let _ : Bad := ⟨fun _ => False⟩
  generalize hm : d.past.length = m
  induction m using Nat.strong_induction_on generalizing d with
  | _ m ih =>
    obtain ⟨y, hy⟩ := ro.record len hC
    have same : gains g C d l' y.secret = gains g C d l y.secret := by unfold gains gain; rw [base_bare hb]
    have := under.length
    rw [h.sums.2 C hC y hy d cl under, h'.sums.2 C hC y (e.1 ▸ hy) d cl' under, same,
      mask_sums (ch.round_at ro hC cl under) (congrFun e.2 d) fun k h1 h2 =>
        ih _ (by simp only [List.length_drop]; omega) (ch.drop hC cl under k h2).1 (ch'.drop hC cl' under k h2).1 (ch.drop hC cl under k h2).2 rfl]
/-- Two sides with the same records and masks give a round the same mask, once the rounds before it have closed on both. -/
theorem mask_eq (h : Boxed g Sx Sp Cl w n l) (h' : Boxed g Sx Sp Cl' w n' l') (ro : Roster w) (ch : Chain Sx Sp w Cl) (ch' : Chain Sx Sp w Cl')
    (len : n.moved.length = w.committed.length) (e : n'.moved = n.moved ∧ n'.masks = n.masks) (hb : bare l' = bare l) (hC : C ∈ crowds w) (r : Round C d)
    (before : 3 < C.at d → Cl (pred d) ∧ Cl' (pred d)) : n'.mask d σ (stepOf g C d) = n.mask d σ (stepOf g C d) := by
  let _ : Bad := ⟨fun _ => False⟩
  refine mask_sums r (congrFun e.2 d) fun k h1 h2 => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
  obtain ⟨cl, cl'⟩ := before (by omega)
  have len' := r.under.length
  have under : C.Under (pred d) := by
    have := r.under.pre_of (drop_pre d (k := 1) (by omega)) (by simp only [List.length_drop]; omega)
    rwa [List.drop_one] at this
  have le : k + 3 ≤ C.at (pred d) := by simp only [Crowd.at, pred, List.length_tail] at h2 ⊢; omega
  have := sums_eq h h' ro ch ch' len e hb hC (ch.drop hC cl under k le).1 (ch'.drop hC cl' under k le).1 (ch.drop hC cl under k le).2
  simpa only [pred, List.drop_tail] using this
theorem Boxed.same (h : Boxed g Sx Sp Cl w n l) (h' : Boxed g Sx Sp Cl w n' l') (ro : Roster w) (ch : Chain Sx Sp w Cl)
    (len : n.moved.length = w.committed.length) (e : n'.moved = n.moved ∧ n'.masks = n.masks) (lag : Lag (onBlocks Sx) l l') :
    n'.extra = n.extra ∧ n'.sums = n.sums ∧ Alike l l' := by
  refine ⟨funext fun no => ?_, funext fun d => ?_, Lag.alike ⟨lag.bare, fun key b i _ => ?_, lag.mus⟩ h.tame h'.tame⟩
  · rw [h.extra, h'.extra, e.1]
    simp only [owed, gain, base_bare lag.bare]
  · by_cases cl : Cl d
    · obtain ⟨C, hC, r⟩ := ch.round d cl
      exact sums_eq h h' ro ch ch len e lag.bare hC cl cl r.under
    · rw [h.sums.1 d cl, h'.sums.1 d cl]
  by_cases six : onBlocks Sx b i
  · exact lag.same key b i six
  by_cases brief : ∃ C ∈ crowds w, C.no = b / 8 ∧ key = (keyOf C.t).keyNo ∧ ∃ d, Cl d ∧ C.Under d ∧ 4 * (b % 8) + i ∈ C.ts d
  · obtain ⟨C, hC, no, rfl, d, cl, under, hk⟩ := brief
    obtain ⟨d', top, under', hk'⟩ := ch.top_with ro hC cl under hk
    obtain ⟨y, hy⟩ := ro.record len hC
    have a := h.stage C hC y hy d' top under' _ hk'
    have a' := h'.stage C hC y (e.1 ▸ hy) d' top under' _ hk'
    have eb : 8 * C.no + (4 * (b % 8) + i) / 4 = b := by have := i.2; omega
    have ei : Fin.ofNat 4 (4 * (b % 8) + i) = i := Fin.ext (by have := i.2; simp only [Fin.ofNat]; omega)
    rw [eb, ei] at a a'
    rw [a, a', base_bare lag.bare]
  have plain := tryAt_bare l key b i
  rw [← lag.bare, tryAt_bare] at plain
  have made {m : List KeyState} {nn : Notes G} (hm : Boxed g Sx Sp Cl w nn m) :
      ((tryAt m key b i).map fun y => (y.1, y.2.1, y.2.2.1, { y.2.2.2 with stage := .made })) = tryAt m key b i := by
    rcases q : tryAt m key b i with _ | x
    · rfl
    · have := ((hm.fresh key b i x q).resolve_right fun c => c.elim six brief)
      rw [Option.map_some, ← this]
  rwa [made h, made h'] at plain
end MoulinHelped.Adaptive.More
