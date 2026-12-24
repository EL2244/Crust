import Refine.LargeEngine.Statement.Reached
import Refine.LargeEngine.Witness.Step
import Refine.LargeEngine.Proof.CanCheck
/-! # Steps up to the first level, at Echo and at Blind -/
noncomputable section
namespace Refine.LargeEngine.Reached
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.keys (Keys)
open large_engine.program (Plan Step)
open seed_engine (Abort)
open Common (Bytes)
open Proof

theorem stage_echo {P : Plan} {r : ℕ} : stage P r = .Echo ↔ r + 3 = rounds P := by
  have := stage_cases P r
  have : P.last.val + 5 ≤ rounds P := by unfold rounds; omega
  grind
theorem stage_form {P : Plan} {r : ℕ} : stage P r = .Form ↔ r + 2 = rounds P := by
  have := stage_cases P r
  have : P.last.val + 5 ≤ rounds P := by unfold rounds; omega
  grind

/-! ## Roles on bits -/
theorem tests_bit {P : Plan} (hP : Formed P) (bits : OnBits P) : ∀ T ∈ P.tests.val, T.ring = .Bit := fun T hT => by
  have := List.mem_map_of_mem (f := (·.ring)) hT
  rw [hP.rings] at this
  obtain ⟨n, hn, e⟩ := of_decide_eq_true (List.mem_filter.1 this).2
  exact e ▸ bits.1 n hn
theorem testAt_bit {P : Plan} (hP : Formed P) (bits : OnBits P) (i : ℕ) : (testAt P i).ring = .Bit := by
  unfold testAt
  by_cases h : i < P.tests.val.length
  · rw [List.getD_eq_getElem _ _ h]; exact tests_bit hP bits _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]
theorem mapM_all {α β : Type} {f : α → Option β} {p : β → Prop} (h : ∀ a b, f a = some b → p b) :
    ∀ {l : List α} {c}, l.mapM f = some c → ∀ b ∈ c, p b
  | [], _, e => by cases e; simp
  | a :: l, _, e => by
    rw [List.mapM_cons] at e
    obtain ⟨b, eb, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨c, ec, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    exact List.forall_mem_cons.2 ⟨h a b eb, mapM_all h ec⟩
/-- All roles of the party are on bits. -/
def Roles (s : Party) : Prop := ∀ r ∈ s.prover.getD [], r.ring = .Bit
theorem roles_bit {r : run.Run} {s : Party} (h : IsParty r s) (hP : Formed s.plan) (bits : OnBits s.plan) : Roles s := by
  have := h.prover
  unfold Roles
  cases e : s.prover with
  | none => simp
  | some c =>
    cases e' : r.prover with
    | none => simp [e, e'] at this
    | some p =>
      simp only [e, e'] at this
      exact fun x hx => (this.tests.2 x hx).trans (testAt_bit hP bits _)
/-- x has the plan, the keys, the rank and the round of s. -/
def Same (s x : Party) : Prop := x.plan = s.plan ∧ x.keys = s.keys ∧ x.me = s.me ∧ x.round = s.round

/-! ## Messages -/
theorem sums_some (s : Party) (k : Keys) {v : List Vector} (h : ∀ y ∈ v, ∃ g, y = some (.Bit, g)) : ∃ b, s.sums k v = some b := by
  unfold Party.sums
  generalize e : List.foldlM (m := Option) _ _ _ = a
  obtain ⟨_, rfl, -⟩ := e ▸ fold_some (fun _ => True) _ (fun z y hy _ => by
    obtain ⟨g, rfl⟩ := h y hy
    obtain ⟨x, e⟩ := padded_some s (bitsOf .Bit) g z.2
    exact ⟨_, by dsimp only; rw [e]; rfl, trivial⟩) _ trivial
  exact ⟨_, rfl⟩
theorem places_some {x : Party} (hP : Formed x.plan) (bits : OnBits x.plan) (k : Keys) : ∃ l, x.places k = some l := by
  unfold Party.places
  generalize e : List.foldlM (m := Option) _ _ _ = a
  obtain ⟨_, rfl, -⟩ := e ▸ fold_some (fun _ => True) _ (fun z i hi _ => by
    obtain ⟨c, hc, hi⟩ := List.mem_flatMap.1 hi
    obtain ⟨y, e⟩ := place_some (s := x) hP bits ((class_ok hc).steps i hi).1 z.2
    exact ⟨_, by rw [e]; rfl, trivial⟩) _ trivial
  exact ⟨_, rfl⟩
variable [W : Fact Words64]
theorem send_some {x : Party} (hP : Formed x.plan) (bits : OnBits x.plan) (hc : Roles x) (hp : ¬ x.Passed) (k : Keys) (fresh : Bytes) :
    ∃ m y, x.send k fresh = some (some m, y) ∧ Same x y := by
  unfold Party.send
  dsimp only
  cases e : stage x.plan x.round <;> dsimp only
  case Over => exact (hp e).elim
  case Places =>
    obtain ⟨l, el⟩ := places_some hP bits k
    rw [el]; exact ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩
  case Level l =>
    obtain ⟨b, eb⟩ := sums_some x k (v := ((x.prover.getD []).level x.plan x.points x.me l.val).1) fun y hy => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
      exact ⟨_, by rw [← hc r (List.mem_filter.1 hr).1]⟩
    rw [eb]; exact ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩
  case Form =>
    obtain ⟨l, el⟩ := Option.isSome_iff_exists.1 (((Sides.canCheck_holds W.out _ hP).2 x.points x.me x.view).1
      fun T hT => by simp [tests_bit hP bits T hT]).2
    rw [el]; exact ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩
  case Blind =>
    obtain ⟨b, eb⟩ := sums_some x k (v := (x.prover.getD []).blind x.plan x.points x.me x.last) fun y hy => by
      obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hy
      exact ⟨_, by rw [← hc _ (List.getElem_mem hi)]⟩
    rw [eb]; exact ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩
  all_goals exact ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Replies -/
omit W in
theorem need_true {c : Prop} {e : Abort} (h : c) : need c e = pure () := by rw [need, if_pos h]; rfl
omit W in
theorem spent (n : ℕ) : Spent (List.replicate (8 * ((n + 7) / 8) - n) false) := ⟨by simp; omega, fun _ c => (List.mem_replicate.1 c).2⟩
omit W in
theorem map_fst {α : Type} (f : α → ℕ) (l : List α) : (l.zipIdx.map fun c => f c.1) = l.map f := by
  conv_rhs => rw [← List.zipIdx_map_fst 0 l, List.map_map]
  rfl
omit W in
theorem eats_places {s : Party} (h : s.Ready) (hp : ¬ s.Passed) : Eats s.takePoints (2 ^ 14 * mass s.plan) := by
  by_cases hr : s.round = 1
  · exact (eats_points h hp hr).mono (by omega)
  have a := Eats.fold (g := s.takeClass) (fun c => 1024 * newLanes s.plan c.1) (classes s.plan s.round).zipIdx (fun z c _ => by
    simp only [Party.takeClass, Party.sliced]
    refine ((eats_slices ..).map fun y => cutInto _ _ y _ z).mono (le_of_eq (congrArg _ ?_))
    exact List.foldlRecOn (motive := fun y : Grid × ℕ => y.1.count = newLanes s.plan c.1) _ _ rfl fun y hy st _ => by
      dsimp only
      split <;> exact hy) s.points
  refine cast (congrArg (Eats · _) (funext fun l => by rw [Party.takePoints, if_neg hr])) (a.mono ?_)
  have := newLanes_sum h.plan.1 s.round
  rw [List.sum_map_mul_left, map_fst]
  omega
theorem shown_small {P : Plan} (hP : Formed P) (σ : places.Stage) :
    ∀ y ∈ shown P σ, y.2.1 ≤ 2 ^ 11 ∧ y.2.2 ≤ 2 ^ 12 ∧ (σ ≠ .Form → y.2.1 = 1) := fun y hy => by
  simp only [shown, List.mem_flatMap, Option.mem_toList] at hy
  obtain ⟨T, hT, R, hR, hy⟩ := hy
  have small := hP.terms.small
  have d : degreeOf T.ring ≤ 256 := by cases T.ring <;> simp [degreeOf]
  split at hy
  · split at hy
    swap
    · cases hy
    rename_i l c
    obtain rfl := List.mem_singleton.1 hy
    have b := (hP.tests T hT).2
    rw [hR] at b
    have : (nats R.blocks.val)[l.val]! ≤ 8 :=
      ((Build.layouts_holds W.out P T.ring hP.toShaped hP.mass).2.2.1 _ (by
        rw [← b.2.2.1, getElem!_pos (nats R.blocks.val) l.val (by simpa [nats] using c)]; exact List.getElem_mem _)).2
    exact ⟨by simp, (Nat.mul_le_mul d (show _ ≤ 14 by omega)).trans (by norm_num), fun _ => rfl⟩
  · obtain rfl := List.mem_singleton.1 hy
    exact ⟨by cases T.ring <;> simp only [coords] <;> omega, by dsimp only; omega, fun c => (c rfl).elim⟩
  · obtain rfl := List.mem_singleton.1 hy
    exact ⟨by simp, by dsimp only; omega, fun _ => rfl⟩
  · cases hy
theorem shown_zeros {P : Plan} (hP : Formed P) (σ : places.Stage) : ∃ n < 2 ^ 40, ∃ v, shownIn P σ (zeros n) = .ok v := by
  obtain ⟨n, hn, a, e⟩ := Eats.fold (g := fun (x : List Vector × Bits) (y : Ring × ℕ × ℕ) =>
    (fun z => (x.1 ++ [some (y.1, z.1)], z.2)) <$> takeGrid y.1 (bitsOf y.1) y.2.1 y.2.2 x.2) (fun _ => 2 ^ 11 * (2 ^ 12 * 2 ^ 7)) (shown P σ)
    (fun z y hy => ((eats_grid ..).map fun g => z ++ [some (y.1, g)]).mono (Nat.mul_le_mul (shown_small hP σ y hy).1
      (Nat.mul_le_mul (shown_small hP σ y hy).2.1 (by cases y.1 <;> simp [bitsOf])))) []
  have := (Reply.shown_ok hP σ).1
  refine ⟨(n + 7) / 8, by simp at hn; omega, a, ?_⟩
  dsimp only at e
  rw [shownIn, zero_text, e]
  exact if_pos (spent n)
/-- Some reply passes in the rounds up to Notes, at Echo and at Blind. -/
theorem take_some {s : Party} (k : Keys) (hs : s.Ready) (bits : OnBits s.plan) (hc : Roles s)
    (h : s.round ≤ s.plan.last.val + 1 ∨ s.round + 3 = rounds s.plan ∨ s.round + 1 = rounds s.plan) :
    ∃ b : Bytes, b.length < 2 ^ 56 ∧ ∃ x, s.take k b = pure x ∧ Same s x ∧ Roles x := by
  obtain ⟨hP, me, r1, -⟩ := hs.plan
  have := hP.mass
  have := hP.last
  have := hP.terms.small
  have := levels_ok hP
  have n : rounds s.plan = s.plan.last.val + 1 + levels s.plan + 4 := rfl
  have len := macsFrom_length k (min (s.round - 1) 2) s.view
  by_cases c : s.round ≤ s.plan.last.val
  · obtain ⟨n, hn, a, ea⟩ := eats_places hs fun p => by have := stage_over.1 p; omega
    have σ : stage s.plan s.round = .Deal ∨ stage s.plan s.round = .Places := by unfold stage; split <;> simp [*]
    refine ⟨(if s.round ≤ 2 then macsFrom k (min (s.round - 1) 2) s.view else []) ++ zeros ((n + 7) / 8), by
      split <;> simp [len, zeros] <;> omega, { s with points := derive s.plan a s.round }.moved [], ?_, ⟨rfl, rfl, rfl, rfl⟩, hc⟩
    unfold Party.take
    dsimp only
    by_cases c : s.round ≤ 2
    · rcases σ with e | e <;> rw [e, if_pos (.inl c), if_pos c, if_pos c, need_true ⟨by simp [len], by omega⟩, need_true (List.take_left' len),
        List.drop_left' len, zero_text, ea] <;> show need _ _ >>= _ = _ <;> rw [need_true (spent n)] <;> rfl
    · rcases σ with e | e <;> rw [e, if_neg (by simp [c]), if_neg c, if_neg c, List.nil_append, List.drop_zero, zero_text, ea] <;>
        show need _ _ >>= _ = _ <;> rw [need_true (spent n)] <;> rfl
  rcases h with h | h | h
  · have e : stage s.plan s.round = .Notes := by unfold stage; rw [if_neg (by omega), if_neg c, if_pos (by omega)]
    let b := zeros (32 * s.me) ++ (s.note ++ zeros (32 * (s.plan.terms.n.val - s.me - 1)))
    have l : b.length = 32 * s.plan.terms.n.val := by simp [b, zeros, hs.bytes.2]; omega
    obtain ⟨p, ep⟩ := Option.isSome_iff_exists.1 (((Sides.canCheck_holds W.out _ hP).2 s.points s.me (s.moved b).view).1
      fun T hT => by simp [tests_bit hP bits T hT]).1
    refine ⟨b, by omega, { s.moved b with prover := some p }, ?_, ⟨rfl, rfl, rfl, rfl⟩, mapM_all (fun i r e => ?_) ep⟩
    · unfold Party.take
      dsimp only
      rw [e, if_neg (by simp; omega), need_true l, need_true (by rw [List.drop_left' (by simp [zeros]), List.take_left' hs.bytes.2]), ep]
      rfl
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
      exact testAt_bit hP bits i
  · refine ⟨macsFrom k (min (s.round - 1) 2) s.view, by omega, s.moved [], ?_, ⟨rfl, rfl, rfl, rfl⟩, hc⟩
    unfold Party.take
    dsimp only
    rw [stage_echo.2 h, if_pos (.inr rfl), need_true ⟨len.ge, fun _ => len⟩, need_true (List.take_of_length_le len.le)]
    rfl
  · obtain ⟨n, hn, v, ev⟩ := shown_zeros hP .Blind
    refine ⟨zeros n, by simp [zeros]; omega, { s.moved (zeros n) with last := v, note := s.view.take 32 }, ?_, ⟨rfl, rfl, rfl, rfl⟩, hc⟩
    unfold Party.take
    dsimp only
    rw [stage_blind.2 h, if_neg (by simp; omega), ev]
    rfl

/-! ## Steps -/
omit W in
theorem owns_same {s x : Party} {k : Keys} (h : s.Owns k) (e : x.plan = s.plan ∧ x.keys = s.keys ∧ x.me = s.me) : x.Owns k := by
  simpa only [Party.Owns, e.1, e.2.1, e.2.2] using h
theorem slice_of {b : Bytes} (h : b.length < 2 ^ 56) : ∃ a : Slice U8, bytes a.val = b ∧ a.val.length < 2 ^ 56 := by
  have : (unbytes b).length < 2 ^ 56 := by simpa using h
  have v := Build.vec_val (this.trans (by norm_num))
  exact ⟨(LargeEngine.vec _).deref, by rw [deref_val, v, bytes_unbytes], by rwa [deref_val, v]⟩
/-- If a reply passes before the last round, the step gives a party that the code holds. -/
theorem goes_of {s : Party} {k : Keys} (h : s.Held k) (bits : OnBits s.plan) (fresh : Array U8 32#usize) [F : Fact (¬ Unfilled (bytes fresh.val))]
    (lt : s.round < rounds s.plan)
    (take : Roles s → ∃ b : Bytes, b.length < 2 ^ 56 ∧ ∃ x, s.take k b = pure x ∧ Same s x ∧ Roles x) :
    ∃ x, s.Goes k (bytes fresh.val) x ∧ x.Held k ∧ x.plan = s.plan ∧ x.round = s.round + 1 := by
  obtain ⟨⟨r, hr'⟩, hs, hp, own, keys⟩ := id h
  have hP := hs.plan.1
  obtain ⟨b, lb, x, ex, ⟨x1, x2, x3, x4⟩, hx⟩ := take (roles_bit hr' hP bits)
  obtain ⟨a, rfl, la⟩ := slice_of lb
  obtain ⟨m, y, ey, y1, y2, y3, y4⟩ := send_some (x := { x with round := x.round + 1 }) (x1 ▸ hP) (x1 ▸ bits) hx
    (fun p => by have := stage_over.1 p; dsimp only at this; rw [x1] at this; omega) k (bytes fresh.val)
  have e : (s.step k (bytes a.val) (bytes fresh.val)).run = some (.ok (some m, y)) := by
    rw [Party.step, Start.need_run, if_pos ⟨keys, F.out⟩, ex, pure_bind, ey]; rfl
  obtain ⟨⟨o, r'⟩, -, -, h1, h2⟩ := spec_imp_exists (Start.step_running hr' hs hp k own a la fresh e)
  dsimp only at y1 y2 y3 y4
  exact ⟨y, ⟨h, a, m, la, e⟩, ⟨⟨r', h1⟩, h2, fun p => by have := stage_over.1 p; rw [y1, x1] at this; omega,
    owns_same own ⟨y1.trans x1, y2.trans x2, y3.trans x3⟩, keys.trans (y2.trans x2).symm⟩, y1.trans x1, by omega⟩
theorem goes {s : Party} {k : Keys} (h : s.Held k) (bits : OnBits s.plan) (fresh : Array U8 32#usize) [F : Fact (¬ Unfilled (bytes fresh.val))]
    (hr : s.round ≤ s.plan.last.val + 1 ∨ s.round + 3 = rounds s.plan ∨ s.round + 1 = rounds s.plan) :
    ∃ x, s.Goes k (bytes fresh.val) x ∧ x.Held k ∧ x.plan = s.plan ∧ x.round = s.round + 1 :=
  goes_of h bits fresh (by unfold rounds at *; omega) fun c => take_some k h.2.1 bits c hr
/-- Steps in turn, up to the first level. -/
theorem goes_on {s : Party} {k : Keys} (h : s.Held k) (bits : OnBits s.plan) (fresh : Array U8 32#usize) [F : Fact (¬ Unfilled (bytes fresh.val))] :
    ∀ n, s.round + n ≤ s.plan.last.val + 2 →
    ∃ x, Relation.ReflTransGen (Party.Goes k (bytes fresh.val)) s x ∧ x.Held k ∧ x.plan = s.plan ∧ x.round = s.round + n
  | 0, _ => ⟨s, .refl, h, rfl, rfl⟩
  | n + 1, hn => by
    obtain ⟨x, a, b, c, d⟩ := goes_on h bits fresh n (by omega)
    obtain ⟨y, e, f, g, i⟩ := goes b (c ▸ bits) fresh (.inl (by rw [c]; omega))
    exact ⟨y, a.tail e, f, g.trans c, by omega⟩

end Refine.LargeEngine.Reached
