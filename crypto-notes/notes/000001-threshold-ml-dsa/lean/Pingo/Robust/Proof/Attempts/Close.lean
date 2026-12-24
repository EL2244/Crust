import Pingo.Robust.Proof.Attempts.Mid
import Pingo.Robust.Proof.Attempts.Loop
import JointTest.Proof.Close
/-! # The game is close to its simulator -/
noncomputable section
namespace Pingo.Robust.Proof
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical JointTest JointTest.Test JointTest.Proof Units
open Finset hiding image
open scoped ENNReal
variable {T : Test} {a : Turn T} {good : T.Known → Key → Prop} {n : Figures} (N : Counts)

section Route
variable {σ τ Q : Type} {R : Q → Type} {F : Type → Type} {seen : σ → T.Seen} {new : T.Team → σ} {no : (x : Act T) → F (Reply T x)}
  {run : (x : Act T) → σ → Prog Q R (F (Reply T x) × σ)} {h : (y : Q) → τ → PMF (R y × τ)} {b : ℕ} {x : Act T}
  {s : Slots T σ} {t : τ}
variable {N}
theorem route_some {z} (e : s.1 b = some z) : route a N seen new no run b x s =
    if Allows a (seen z.1) z.2 x ∧ (isRelease x → s.2 < N.s) then
      (fun r => (r.1, update s.1 b (some (r.2, mark z.2 x)), s.2 + (isRelease x).toNat)) <$> run x z.1 else pure (no _, s) := by
  unfold route; rw [e]
theorem route_none (e : s.1 b = none) : route a N seen new no run b x s =
    pure (no _, if b < N.a then update s.1 b ((starts x).map fun A => (new A, ∅)) else s.1, s.2) := by
  have u : update s.1 b none = s.1 := by rw [← e, update_eq_self]
  unfold route; rw [e]
  rcases x with x | x
  · cases x <;> simp only [starts, Option.map_none, Option.map_some, u, ite_self]
  · simp only [starts, Option.map_none, u, ite_self]
/-- What one call does to the slots. -/
theorem mem_route {r} (hr : r ∈ (lawWith h (route a N seen new no run b x s) t).support) :
    (r.1.2.1 = s.1 ∧ r.2 = t) ∨ (b < N.a ∧ s.1 b = none ∧ r.2 = t ∧ ∃ A, r.1.2.1 = update s.1 b (some (new A, ∅))) ∨
    ∃ z, s.1 b = some z ∧ Allows a (seen z.1) z.2 x ∧ ∃ r' ∈ (lawWith h (run x z.1) t).support,
      r.1.2.1 = update s.1 b (some (r'.1.2, mark z.2 x)) ∧ r.2 = r'.2 := by
  cases e : s.1 b with
  | none =>
    have u : update s.1 b none = s.1 := by rw [← e, update_eq_self]
    rw [route_none e, mem_lawWith_pure] at hr
    subst hr
    by_cases l : b < N.a
    · cases st : starts x with
      | some A => exact .inr (.inl ⟨l, rfl, rfl, A, if_pos l⟩)
      | none => exact .inl ⟨(if_pos l).trans u, rfl⟩
    · exact .inl ⟨if_neg l, rfl⟩
  | some z =>
    rw [route_some e] at hr
    split_ifs at hr with c
    · obtain ⟨r', hr', rfl⟩ := mem_lawWith_map.1 hr
      exact .inr (.inr ⟨z, rfl, c.1, r', hr', rfl, rfl⟩)
    · rw [mem_lawWith_pure.1 hr]; exact .inl ⟨rfl, rfl⟩
theorem released_is (x : Act T) (r) (h : Released x r) : isRelease x := by
  rcases x with x | x
  · cases x <;> simp_all [Released, Act.Released, isRelease, Act.isRelease]
  · exact h.elim
theorem route_eq (p : Public) (out : F (Reply T x) → τ → Shows x) {H : (x : Act T) → σ → PMF (Shows x × σ)}
    (low : N.a ≤ b → s.1 b = none) (refuse : out (no x) t = noShow x)
    (step : ∀ z, s.1 b = some z → Allows a (seen z.1) z.2 x → (lawWith h (run x z.1) t).map (fun r => (out r.1.1 r.2, r.1.2)) = H x z.1)
    (rel : ∀ z, ∀ r ∈ (H x z).support, isRelease x → Released x r.1) :
    (lawWith h (route a N seen new no run b x s) t).map (fun r => (out r.1.1 r.2, units N r.1.2)) =
      routed (σ := fun _ => Option (σ × Set T.Member)) (V := fun _ => Shows) (router T N p) (fun _ => unit a seen new noShow H)
        (.inr (b, x)) (units N s) := by
  rw [routed, router]
  split_ifs with c
  · rw [Common.lawWith_map, Common.lawWith_call, PMF.map_comp, Ladder.joint, PMF.monad_map_eq_map, PMF.map_comp]
    cases e : s.1 b with
    | none =>
      rw [route_none e, if_pos c.1, Common.lawWith_pure, PMF.pure_map]
      simp only [JointTest.Proof.units, e, unit, update_units c.1]
      refine Eq.trans ?_ (PMF.pure_map ..).symm
      simp only [comp, refuse, if_neg (not_released x)]
    | some z =>
      rw [route_some e]
      simp only [JointTest.Proof.units, e, unit]
      by_cases ok : Allows a (seen z.1) z.2 x
      · rw [if_pos ⟨ok, c.2⟩, if_pos ok, Common.lawWith_map, PMF.map_comp, PMF.map_comp, ← step z e ok, PMF.map_comp]
        refine bind_congr_support _ fun r hr => ?_
        have := rel z.1 _ (step z e ok ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
        simp only [comp, update_units c.1]
        by_cases i : isRelease x
        · simp only [i, this i, if_true, Bool.toNat_true]
        · simp only [i, if_neg (mt (released_is x _) i), Bool.toNat_false, add_zero]
      · rw [if_neg fun c => ok c.1, if_neg ok, Common.lawWith_pure, PMF.pure_map]
        refine Eq.trans ?_ (PMF.pure_map ..).symm
        simp only [comp, refuse, if_neg (not_released x), ← e]
        exact congrArg (fun f => PMF.pure (noShow x, s.2, f))
          (@update_eq_self _ _ (fun _ _ => propDecidable _) (⟨b, c.1⟩ : Fin N.a) fun i => s.1 i).symm
  · rw [Common.lawWith_pure, PMF.pure_map]
    cases e : s.1 b with
    | none =>
      rw [route_none e, Common.lawWith_pure, PMF.pure_map, refuse]
      split_ifs with l
      · have : isRelease x := by by_contra i; exact c ⟨l, fun j => absurd j i⟩
        have st : starts x = none := by
          rcases x with x | x
          · cases x <;> first | rfl | exact absurd this (by simp [isRelease, Act.isRelease])
          · rfl
        rw [st, Option.map_none, ← e, update_eq_self]
      · rfl
    | some z =>
      have l : b < N.a := by by_contra l; rw [low (not_lt.1 l)] at e; cases e
      rw [route_some e, if_neg fun d => c ⟨l, d.2⟩, Common.lawWith_pure, PMF.pure_map, refuse]
theorem calls_route {w : ℕ} (h : ∀ z, (run x z).Calls (fun _ => true) w) : (route a N seen new no run b x s).Calls (fun _ => true) w := by
  cases e : s.1 b with
  | none => rw [route_none e]; trivial
  | some z => rw [route_some e]; exact (h z.1).map.ite trivial
end Route
theorem unit_map {σ : Type} {F F' : Act T → Type} (seen : σ → T.Seen) (new : T.Team → σ) (no : (x : Act T) → F x)
    (run : (x : Act T) → σ → PMF (F x × σ)) (f : (x : Act T) → F x → F' x) (x : Act T) (s) :
    (unit a seen new no run x s).map (fun r => (f x r.1, r.2)) =
      unit a seen new (fun x => f x (no x)) (fun x z => (run x z).map fun r => (f x r.1, r.2)) x s := by
  cases s with
  | none => exact PMF.pure_map ..
  | some z =>
    simp only [unit]
    split_ifs
    · rw [PMF.map_comp, PMF.map_comp]; rfl
    · exact PMF.pure_map ..
/-- The router forwards at most `N.s` releases. -/
theorem router_charges {α : Type} (p : Public) (D : Prog (Call T) (fun x => Answer T x × Writes) α) (m : ℕ) :
    Charges (fun (y : Σ _ : Fin N.a, Act T) (r : Full y.2) => Released y.2 r.1)
      (D.serve (fun x r => (router T N p x r).via fun y => Prod.fst <$> call (R := fun y : Σ _ : Fin N.a, Act T => Full y.2) y) m)
      (N.s - m) := by
  induction D generalizing m with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b m
  | ask x k ih =>
    rcases x with x | ⟨a, x⟩
    · exact ih _ m
    · rw [Prog.serve, router]
      split_ifs with c
      · intro r
        have h := ih r.1 (if Released x r.1 then m + 1 else m)
        by_cases e : Released x r.1
        · have := c.2 (released_is x _ e)
          rw [if_pos e]
          exact ⟨by omega, cast (congrArg _ (by rw [if_pos e, Nat.sub_sub])) h⟩
        · rw [if_neg e]
          exact cast (congrArg _ (by rw [if_neg e])) h
      · exact ih _ m

/-- A steered attempt fits the caps. -/
theorem last_fits (meets : T.Meets good n) {κ k} (hk : good κ k) {A i} (hi : i ∈ T.crew A) (tw shift) {m : ℕ} (hm : m < N.a) :
    (caps n N).Allow m ((T.draw κ k A i tw).map fun d => (List.ofFn (T.rules.high k.pub (opened a A i shift (image k.1.2 d.2))), d)) := by
  refine ⟨hm, fun z hz => ?_, fun w => ?_⟩
  · obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
    exact ⟨List.nodup_ofFn.2 (high_injective _ _ _), List.length_ofFn.le⟩
  · have c := (meets.flat κ k hk A i hi tw).mean_le fun u => ind (∃ j, T.rules.high k.pub (opened a A i shift u) j = w)
    have b := high_rare T.rules k.pub w
    rw [← inside_turned (a A i) shift, mean_map] at b
    rw [mean_map] at c
    rw [← mean_ind_true, mean_map, mean_map]
    simp only [List.mem_ofFn]
    refine c.trans ((mul_le_mul_right b _).trans (le_of_eq ?_))
    show _ = ENNReal.ofReal (n.k / 2 ^ 6000)
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, mul_one_div]
theorem fresh (meets : T.Meets good n) (κ o key) : Fresh (signer a κ o N key) (caps n N) (good κ) := by
  rintro k (x | ⟨b, x⟩) s hk
  · trivial
  show Only _ (route ..)
  cases e : s.1 b with
  | none => rw [route_none e]; trivial
  | some z =>
    rw [route_some e]
    split_ifs with c
    swap; · trivial
    refine only_bind ?_ fun _ => trivial
    rcases x with x | x
    swap; · exact fun _ _ => trivial
    cases x with
    | last i tw msg shift =>
      refine ⟨fun m hm => last_fits N meets hk c.1.1.1 tw shift hm, fun r => ?_⟩
      rcases r with _ | ⟨o, d⟩
      · trivial
      · show Only _ (each 64 _ >>= _)
        exact only_bind (only_each fun _ => ⟨trivial, fun _ => trivial⟩) fun _ => trivial
    | score i c' =>
      show Only _ (T.act κ k (.score i c') z.1)
      rw [Test.act]
      split
      · trivial
      · intro _ _
        show Only _ (ite ..)
        split_ifs
        · exact fun _ _ => trivial
        · trivial
    | start _ => trivial
    | release _ => trivial
    | toss _ => exact fun _ _ => trivial
    | draw _ _ => exact fun _ _ => trivial
theorem calls_roundT (o k z i shift p) : (round a o k z i shift p).Calls (fun _ => true) 64 := by
  unfold Robust.round
  exact .sample_bind fun _ => .sample_bind fun _ => .sample_bind fun _ =>
    (calls_challenges (fun _ => .call_one _) _).bind (b := 0) fun _ => trivial
theorem light (κ o key) : Light (signer a κ o N key) (64 * (N.L + 1) + 1) := by
  constructor
  · rintro k (x | ⟨b, x⟩) s
    · trivial
    refine calls_route fun z => ?_
    rcases x with x | x
    swap; · exact fun _ => trivial
    cases x with
    | last i tw msg shift =>
      refine ⟨by simp, fun r => ?_⟩
      rcases r with _ | ⟨o, d⟩
      · trivial
      · exact (calls_challenges (fun _ => .call_one _) _).bind_le (b := 0) (fun _ => trivial) (by simp)
    | score i c =>
      show (T.act κ k (.score i c) z).Calls _ _
      rw [Test.act]
      split
      · trivial
      · exact fun _ => Prog.Calls.ite (fun _ => trivial) trivial
    | start _ => trivial
    | release _ => trivial
    | toss _ => exact fun _ => trivial
    | draw _ _ => exact fun _ => trivial
  · rintro k (x | ⟨b, x⟩) s
    · exact ⟨trivial, Nat.zero_le _⟩
    rw [show (signer a κ o N key).sim = simulator a o N from rfl, simulator]
    constructor
    · refine calls_route (F := (· × Writes)) fun z => ?_
      rcases x with x | x
      swap; · exact fun _ => trivial
      cases x with
      | last i tw msg shift =>
        refine Prog.Calls.bind_le (a := N.L * 64) (b := 0) ?_ (fun kept => ?_) (by omega)
        · cases z.ahead.bind (·.pick) with
          | none => trivial
          | some p => exact (calls_roundT o k z.toSeen i shift p).firstSome _
        · cases kept with
          | none => exact fun _ => trivial
          | some _ => trivial
      | toss e =>
        refine Prog.Calls.ite (fun _ => trivial) (Prog.Calls.bind_le (a := 64) (b := 0) ?_ (fun _ _ => trivial) (by omega))
        exact fun _ _ => (calls_challenges (fun _ => .call_one _) _).bind (b := 0) fun _ => trivial
      | score i c =>
        refine Prog.Calls.ite ?_ trivial
        cases z.ahead with
        | none => exact fun _ => trivial
        | some _ => trivial
      | start _ => trivial
      | release _ => trivial
      | draw _ _ => exact fun _ => trivial
    · cases e : s.1 b with
      | none => rw [route_none e]; exact Nat.zero_le _
      | some z =>
        rw [route_some e]
        split_ifs
        swap; · exact Nat.zero_le _
        refine leaves_map ?_
        rcases x with x | x
        swap; · exact fun _ => Nat.zero_le _
        cases x with
        | last i tw msg shift => exact leaves_bind _ fun _ => leaves_bind _ fun _ => Nat.le_add_left 1 _
        | toss e =>
          show Leaves _ (T.fake o N.L k (.toss e) z.1)
          rw [Test.fake]; split_ifs
          · exact fun _ => Nat.zero_le _
          · generalize T.picking k = u
            exact leaves_bind u fun _ _ => Nat.zero_le _
        | score i c =>
          show Leaves _ (T.fake o N.L k (.score i c) z.1)
          rw [Test.fake]; dsimp only; split_ifs
          · exact leaves_bind _ fun _ => Nat.zero_le _
          · exact Nat.zero_le _
        | start _ => exact Nat.zero_le _
        | release _ => exact Nat.zero_le _
        | draw _ _ => exact fun _ => Nat.zero_le _
/-- The call closes an attempt. -/
def closesT : Act T → ℕ | .inl x => closes x | .inr _ => 0
/-- One allowed call on fresh values. -/
theorem act_eqT (meets : T.Meets good n) {κ k} (hk : good κ k) (ball) {x : Act T} {z : T.Slot} {out} (ok : Allows a z.toSeen out x) {m : ℕ}
    (hm : z.closed = none → m < N.a) :
    (lawWith (detach (caps n N) ball) (act a κ k x z) (m, [])).map (fun r => ((r.1.1, r.2.2), r.1.2, r.2.1)) =
      (realStep a κ k ball x z).map fun r => (r.1.1, r.2, m + closesT x) := by
  rcases x with x | ⟨i, tw⟩
  swap
  · rw [act, Common.lawWith_map, realStep, PMF.map_comp, PMF.map_comp]
    exact (PMF.map_bind ..).trans (congrArg _ (funext fun d => PMF.pure_map ..))
  cases x with
  | start _ => exact ok.elim
  | toss e => exact act_eq N meets hk ball (x := .toss e) ok hm
  | draw i tw => exact act_eq N meets hk ball (x := .draw i tw) ok.1 hm
  | score i c => exact act_eq N meets hk ball (x := .score i c) ok hm
  | release π => exact pure_maps rfl
  | last i tw msg shift =>
    rw [act, realStep, stepR, lawWith_call_seq]
    erw [detach_attempt _ _ _ _ (last_fits N meets hk ok.1.1 tw shift (hm ok.1.2.2.2))]
    simp only [PMF.bind_map, PMF.map_bind, PMF.bind_bind, PMF.map_comp]
    refine congrArg _ (funext fun d => congrArg (PMF.bind _) (funext fun y => ?_))
    have e : (fun j : Fin 64 => (((List.ofFn fun j => (T.rules.high k.pub (opened a z.team i shift (image k.1.2 d.2)) j, y j))[j.val]?).map
        (·.2)).getD 0) = y := funext fun j => by simp only [List.getElem?_ofFn, j.2, dite_true, Option.map_some, Option.getD_some]
    simp only [comp, e]
    rw [lawWith_seq, challenges, lawWith_each (v := chals ball y) fun _ => ?_, PMF.pure_bind]
    swap; · exact PMF.pure_bind ..
    refine (PMF.pure_map ..).trans ?_
    simp only [picked, Option.map_map, comp_def, closesT, closes, Test.writes, opened]
theorem real_closedT {κ k ball} {x : Act T} {z : T.Slot} {w} (hw : w ∈ (realStep a κ k ball x z).support)
    (c : z.closed ≠ none ∨ closesT x = 1) : w.2.closed ≠ none := by
  rcases x with x | x
  swap; · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw; exact c.resolve_right zero_ne_one
  cases x
  case last i tw msg shift =>
    obtain ⟨_, -, hw⟩ := (PMF.mem_support_bind_iff ..).1 hw
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
    exact Option.some_ne_none _
  case release => rw [(PMF.mem_support_pure_iff ..).1 hw]; exact c.resolve_right zero_ne_one
  all_goals exact real_closed (κ := κ) (k := k) (ball := ball) hw c
/-- On fresh values the game is a router over real units. -/
theorem detached_eq (meets : T.Meets good n) {κ k} (hk : good κ k) (o key ball) {α : Type}
    (D : Prog (Call T) (Shown (signer a κ o N key)) α) :
    (lawWith (detached (signer a κ o N key) (caps n N) ball k) D ((fun _ => none, 0), 0)).map (fun r => (r.1, units N r.2.1)) =
      lawWith (routed (σ := fun _ => Option (T.Slot × Set T.Member)) (V := fun _ => Shows) (router T N k.pub)
        fun _ x s => (realUnit a κ k ball x s).map fun r => (r.1.1, r.2)) D (0, fun _ => none) := by
  let shut (s : ℕ → Option (T.Slot × Set T.Member)) : Finset (Fin N.a) := {i | ∃ z, s i = some z ∧ z.1.closed ≠ none}
  have room {s : ℕ → Option (T.Slot × Set T.Member)} {b z m} (l : b < N.a) (e : s b = some z) (hm : m ≤ #(shut s))
      (c : z.1.closed = none) : m < N.a := by
    refine hm.trans_lt ((card_lt_card (ssubset_univ_iff.2 fun u => ?_)).trans_eq (by simp))
    obtain ⟨z', e', c'⟩ := (mem_filter.1 (u ▸ mem_univ (⟨b, l⟩ : Fin N.a))).2
    exact c' (Option.some.inj (e.symm.trans e') ▸ c)
  refine lawWith_abs_inv (fun s : Slots T T.Slot × ℕ => units N s.1)
    (fun s => (∀ b, N.a ≤ b → s.1.1 b = none) ∧ s.2 ≤ #(shut s.1.1)) ?_ ?_ D ⟨fun _ _ => rfl, Nat.zero_le _⟩
  · rintro (x | ⟨b, x⟩) s ⟨low, hm⟩
    · rw [detached, PMF.map_comp]; exact pure_maps rfl
    · rw [detached, PMF.map_comp]
      simp only [realUnit, unit_map (F := Full) (F' := Shows) (f := fun _ => Prod.fst)]
      refine route_eq (F := id) k.pub (fun r (t : ℕ × Writes) => (r, t.2)) (low b) rfl (fun z e ok => ?_) fun z r hr i => ?_
      · have l : b < N.a := by by_contra l; rw [low b (not_lt.1 l)] at e; cases e
        have := congrArg (PMF.map fun r => (r.1, r.2.1)) (act_eqT N meets hk ball ok (room l e hm))
        rwa [PMF.map_comp, PMF.map_comp] at this
      · rcases x with x | x
        swap; · cases i
        cases x <;> simp only [isRelease, Act.isRelease, Bool.false_eq_true] at i
        obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        rw [(PMF.mem_support_pure_iff ..).1 hu]; exact Option.some_ne_none _
  · rintro (x | ⟨b, x⟩) s ⟨low, hm⟩ r hr
    · obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      rw [mem_lawWith_pure.1 hu]; exact ⟨low, hm⟩
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rcases mem_route (F := id) hu with e | ⟨l, e, e', A, e''⟩ | ⟨z, e, ok, r', hr', e', e''⟩
    · simp only [e.1, e.2]; exact ⟨low, hm⟩
    · simp only [e', e'']
      refine ⟨fun b hb => by rw [update_of_ne (by omega), low b hb], hm.trans (card_le_card fun i hi => ?_)⟩
      obtain ⟨z, hz, c⟩ := (mem_filter.1 hi).2
      exact mem_filter.2 ⟨mem_univ _, z, by rwa [update_of_ne fun d : i.val = b => Option.some_ne_none _ (hz.symm.trans (d ▸ e))], c⟩
    · have l : b < N.a := by by_contra l; rw [low b (not_lt.1 l)] at e; cases e
      simp only [e', e'']
      refine ⟨fun b hb => by rw [update_of_ne (by omega), low b hb], ?_⟩
      obtain ⟨w, hw, ew⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg PMF.support (act_eqT N meets hk ball ok (room l e hm))).subset
        ((PMF.mem_support_map_iff ..).2 ⟨r', hr', rfl⟩))
      obtain ⟨-, e1, e2⟩ : _ ∧ w.2 = r'.1.2 ∧ s.2 + closesT x = r'.2.1 := by simpa only [Prod.mk.injEq] using ew
      rw [← e1, ← e2]
      have keep := real_closedT hw
      have sub : shut s.1.1 ⊆ shut (update s.1.1 b (some (w.2, mark z.2 x))) := fun i hi => by
        obtain ⟨z', hz, c⟩ := (mem_filter.1 hi).2
        by_cases d : i.val = b
        · exact mem_filter.2 ⟨mem_univ _, _, by rw [d, update_self], keep (.inl (Option.some.inj (hz.symm.trans (d ▸ e)) ▸ c))⟩
        · exact mem_filter.2 ⟨mem_univ _, z', by rwa [update_of_ne d], c⟩
      rcases x with x | x
      swap; · exact hm.trans (card_le_card sub)
      cases x
      case last i tw msg shift =>
        refine Nat.succ_le_of_lt (hm.trans_lt (card_lt_card ⟨sub, fun u => ?_⟩))
        obtain ⟨z', hz, c⟩ := (mem_filter.1 (u (mem_filter.2 ⟨mem_univ (⟨b, l⟩ : Fin N.a), _, update_self .., keep (.inr rfl)⟩))).2
        exact c (Option.some.inj (e.symm.trans hz) ▸ ok.1.2.2.2)
      all_goals exact hm.trans (card_le_card sub)
/-- The simulator is the same router over simulated units. -/
theorem simulator_eq (κ k ball) {α : Type} (D : Prog (Call T) (fun x => Answer T x × Writes) α) :
    (lawWith (fun x s => fixed ball (simulator a (T.seen κ) N (Key.pub k) x s)) D (fun _ => none, 0)).map (fun r => (r.1, units N r.2)) =
      lawWith (routed (σ := fun _ => Option (T.Plan × Set T.Member)) (V := fun _ => Shows) (router T N k.pub)
        fun _ => fakeUnit a κ k ball N.L) D (0, fun _ => none) := by
  refine lawWith_abs_inv (units N) (fun s => ∀ b, N.a ≤ b → s.1 b = none) ?_ ?_ D fun _ _ => rfl
  · rintro (x | ⟨b, x⟩) s hs
    · exact pure_maps rfl
    · rw [simulator, fixed_eq_lawWith, PMF.map_comp]
      refine route_eq (F := (· × Writes)) k.pub (fun r _ => r) (hs b) rfl (fun z _ _ => (fixed_eq_lawWith ..).symm) fun z r hr i => ?_
      rcases x with x | x
      swap; · cases i
      cases x <;> simp only [isRelease, Act.isRelease, Bool.false_eq_true] at i
      rw [(PMF.mem_support_pure_iff ..).1 hr]; exact Option.some_ne_none _
  · rintro (x | ⟨b, x⟩) s hs r hr
    · rwa [(PMF.mem_support_pure_iff ..).1 hr]
    · rw [simulator, fixed_eq_lawWith] at hr
      obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      intro c hc
      rcases mem_route (F := (· × Writes)) hu with e | ⟨l, -, -, A, e⟩ | ⟨z, e, -, r', -, e', -⟩
      · rw [e.1, hs c hc]
      · rw [e, update_of_ne (by omega), hs c hc]
      · rw [e', update_of_ne fun d : c = b => Option.some_ne_none _ (e.symm.trans (hs b (d ▸ hc))), hs c hc]
theorem close (meets : Meets T good n) (hL : 0 < N.L) (κ key) :
    Close (signer a κ (T.seen κ) N key) (caps n N) (good κ) (chain (stages n N)) := by
  intro ball k D hk
  obtain ⟨h1, hZ, hα, hM, ht, -⟩ := meets.ranges
  let E (r : Prop × ℕ) : Prop := r.1
  have c₁ := charged_stage (ι := Fin N.a) (fun x r => (router T N k.pub x r).via fun y =>
      Prod.fst <$> call (R := fun y : Σ _ : Fin N.a, Act T => Full y.2) y) (realUnit a κ k ball) (midUnit a κ k ball) 0 none none E
    (fun _ r => ¬ r.2.2) (fun x r => Released x r.1) hα (one_le_mul_of_one_le_of_one_le hZ (one_le_pow₀ h1)) hM (by positivity)
    (fun u _ => real_mid meets hk u) (real_tail meets hk) (fun D => router_charges N k.pub D 0)
  have c₂ := ratio_stage (ι := Fin N.a) (router T N k.pub) (midShows a κ k ball) (fakeUnit a κ k ball N.L) 0 none none E
    (one_le_loopFactor meets.toMeets hL) (mid_fake a ball meets.toMeets hk hL)
  rw [Fintype.card_fin] at c₁ c₂
  unfold run at c₁ c₂
  rw [routed_map (V := Shows) (router T N k.pub) (fun _ => Prod.fst), routed_map (V := Shows) (router T N k.pub) fun _ => Prod.fst] at c₁
  have c := stacked.2.2 _ _ _ _ _ _ _ _
    (fun s hs => stages_ok N meets.toMeets hL s (by rw [List.mem_singleton.1 hs]; exact List.mem_cons_self)) c₁ c₂ D
  simp only [Run.odds] at c
  rw [← detached_eq N meets.toMeets hk (T.seen κ) key ball D, ← simulator_eq N κ k ball D, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_map_apply] at c
  simp only [and_true]
  exact c

end Pingo.Robust.Proof
