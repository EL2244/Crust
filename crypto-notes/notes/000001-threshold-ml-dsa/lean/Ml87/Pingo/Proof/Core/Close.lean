import Ml87.Pingo.Proof.Core.RealUnit
import Ml87.Pingo.Proof.Core.PickLoop
import Ml87.Pingo.Proof.Core.Routing
import Ml87.Glaze.Common.KeyOnly.Proof.UnguardedSpec
-- A copy of `Ml87.Glaze.JointTest.Proof.Close` with the bits of a cell free.
/-! # The game is close to its simulator -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Ml87.Pingo.Proof
open _root_.JointTest hiding Test Rules cells summed Forges ForgerCalls CellsUniform
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical Ml87.Pingo.Test _root_.JointTest.Units
open _root_.JointTest.Proof hiding high_injective high_rare pick_fit pick_none pick_first inside_cells inside_low fixed_picking picked_some picked_none cellsUniform card_cell cells_uniform cell_high
open Finset hiding image
open scoped ENNReal
variable {T : Test} [T.Sized] {good : T.Known → Key → Prop} {n : Figures} (N : Counts)
/-- The caps on steered attempts. -/
def caps (n : Figures) (N : Counts) : Caps := ⟨N.a, 64, n.k / 2 ^ 8000⟩
/-- The two stages. -/
def stages (n : Figures) (N : Counts) : List Stage :=
  [⟨(n.Z * n.k ^ n.h) ^ N.a * n.M ^ (N.s / n.α), 1 - 1 / n.α, N.a * (n.k ^ n.h * n.tail)⟩, ⟨loopFactor n N.L ^ N.a, 1, 0⟩]

section Shapes
variable {Q α β : Type} {R : Q → Type}
theorem only_bind {P : Q → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Only P p) (h' : ∀ a, Only P (f a)) :
    Only P (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem only_each {P : Q → Prop} {m : ℕ} {f : Fin m → Prog Q R α} (h : ∀ i, Only P (f i)) : Only P (each m f) := by
  induction m with
  | zero => trivial
  | succ m ih => exact only_bind (h 0) fun _ => only_bind (ih fun i => h i.succ) fun _ => trivial
theorem leaves_bind {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_map {P : β → Prop} {p : Prog Q R α} {f : α → β} (h : Leaves (fun a => P (f a)) p) : Leaves P (f <$> p) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem lawWith_each {σ : Type} {h : (x : Q) → σ → PMF (R x × σ)} {m : ℕ} {f : Fin m → Prog Q R α} {v : Fin m → α} {s : σ}
    (e : ∀ i, lawWith h (f i) s = .pure (v i, s)) : lawWith h (each m f) s = .pure (v, s) := by
  induction m with
  | zero => exact congrArg (fun u => PMF.pure (u, s)) (Subsingleton.elim ..)
  | succ m ih =>
    rw [each_succ, lawWith_seq, e, PMF.pure_bind, lawWith_seq, ih fun i => e i.succ, PMF.pure_bind]
    exact congrArg (fun u => PMF.pure (u, s)) (Fin.cons_self_tail v)
theorem calls_challenges {ball : Dig → Prog Q R Out} (h : ∀ c, (ball c).Calls (fun _ => true) 1) (y : Fin 64 → Out) :
    (challenges ball y).Calls (fun _ => true) 64 := Prog.Calls.each (a := 1) fun _ => (h _).map
theorem pure_maps {γ : Type} {f : α → γ} {g : β → γ} {a b} (e : f a = g b) : (PMF.pure a).map f = (PMF.pure b).map g := by
  rw [PMF.pure_map, PMF.pure_map, e]
end Shapes

/-- A steered attempt fits the caps. -/
theorem last_fits (meets : T.Meets good n) {κ k} (hk : good κ k) {A i} (hi : i ∈ T.crew A) (tw shift) {m : ℕ} (hm : m < N.a) :
    (caps n N).Allow m ((T.draw κ k A i tw).map fun d => (List.ofFn ((T.rules A).high k.pub (cells T.bits (image k.1.2 d.2) + shift)), d)) := by
  refine ⟨hm, fun z hz => ?_, fun w => ?_⟩
  · obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
    exact ⟨List.nodup_ofFn.2 (high_injective _ _ _), List.length_ofFn.le⟩
  · have a := (meets.flat κ k hk A i hi tw).mean_le fun u => ind (∃ j, (T.rules A).high k.pub (cells T.bits u + shift) j = w)
    have b := high_rare (T.rules A) k.pub w
    rw [← inside_cells shift, mean_map] at b
    rw [mean_map] at a
    rw [← mean_ind_true, mean_map, mean_map]
    simp only [List.mem_ofFn]
    refine a.trans ((mul_le_mul_right b _).trans (le_of_eq ?_))
    show _ = ENNReal.ofReal (n.k / 2 ^ 8000)
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, mul_one_div]
theorem fresh (meets : T.Meets good n) (κ o key) : Fresh (T.signer κ o N key) (caps n N) (good κ) := by
  rintro k (x | ⟨a, x⟩) s hk
  · trivial
  show Only _ (T.route ..)
  cases e : s.1 a with
  | none => rw [route_none e]; trivial
  | some z =>
    rw [route_some e]
    split_ifs with c
    swap; · trivial
    refine only_bind ?_ fun _ => trivial
    cases x with
    | last i tw msg shift =>
      refine ⟨fun m hm => last_fits N meets hk c.1.1 tw shift hm, fun r => ?_⟩
      rcases r with _ | ⟨o, d⟩
      · trivial
      · show Only _ (each 64 _ >>= _)
        exact only_bind (only_each fun _ => ⟨trivial, fun _ => trivial⟩) fun _ => trivial
    | score i c =>
      rw [act]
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
theorem calls_route {σ Q : Type} {R : Q → Type} {F : Type → Type} {seen : σ → T.Seen} {new : T.Team → σ} {no : (x : T.Act) → F x.Reply}
    {run : (x : T.Act) → σ → Prog Q R (F x.Reply × σ)} {a x s} {w : ℕ} (h : ∀ z, (run x z).Calls (fun _ => true) w) :
    (T.route N seen new no run a x s).Calls (fun _ => true) w := by
  cases e : s.1 a with
  | none => rw [route_none e]; trivial
  | some z => rw [route_some e]; exact (h z).map.ite trivial
theorem calls_round (o k z shift p) : (T.round o k z shift p).Calls (fun _ => true) 64 := by
  unfold Test.round
  exact .sample_bind fun _ => .sample_bind fun _ => .sample_bind fun _ =>
    (calls_challenges (fun _ => .call_one _) _).bind (b := 0) fun _ => trivial
theorem light (κ o key) : Light (T.signer κ o N key) (64 * (N.L + 1) + 1) := by
  constructor
  · rintro k (x | ⟨a, x⟩) s
    · trivial
    refine calls_route N fun z => ?_
    cases x with
    | last i tw msg shift =>
      refine ⟨by simp, fun r => ?_⟩
      rcases r with _ | ⟨o, d⟩
      · trivial
      · exact (calls_challenges (fun _ => .call_one _) _).bind_le (b := 0) (fun _ => trivial) (by simp)
    | score i c =>
      rw [act]
      split
      · trivial
      · exact fun _ => Prog.Calls.ite (fun _ => trivial) trivial
    | start _ => trivial
    | release _ => trivial
    | toss _ => exact fun _ => trivial
    | draw _ _ => exact fun _ => trivial
  · rintro k (x | ⟨a, x⟩) s
    · exact ⟨trivial, Nat.zero_le _⟩
    rw [show (T.signer κ o N key).sim = T.simulator o N from rfl, simulator]
    constructor
    · refine calls_route (F := (· × Writes)) N fun z => ?_
      cases x with
      | last i tw msg shift =>
        refine Prog.Calls.bind_le (a := N.L * 64) (b := 0) ?_ (fun kept => ?_) (by omega)
        · cases z.ahead.bind (·.pick) with
          | none => trivial
          | some p =>
            exact (calls_round o k z.toSeen shift p).firstSome _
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
    · cases e : s.1 a with
      | none => rw [route_none e]; exact Nat.zero_le _
      | some z =>
        rw [route_some e]
        split_ifs
        swap; · exact Nat.zero_le _
        refine leaves_map ?_
        cases x with
        | last i tw msg shift => exact leaves_bind _ fun _ => leaves_bind _ fun _ => Nat.le_add_left 1 _
        | toss e =>
          rw [fake]; split_ifs
          · exact fun _ => Nat.zero_le _
          · generalize T.picking z.team k = u
            exact leaves_bind u fun _ _ => Nat.zero_le _
        | score i c =>
          rw [fake]; dsimp only; split_ifs
          · exact leaves_bind _ fun _ => Nat.zero_le _
          · exact Nat.zero_le _
        | start _ => exact Nat.zero_le _
        | release _ => exact Nat.zero_le _
        | draw _ _ => exact fun _ => Nat.zero_le _
/-- Values for the candidates of a list of known length. -/
theorem unif_length {β : Type} {l : List High} {m : ℕ} (h : l.length = m) (φ : Opened → PMF β) :
    (Common.unif (Fin l.length → Out)).bind (fun y => φ (List.ofFn fun i => (l[i], y i))) =
      (Common.unif (Fin m → Out)).bind fun y => φ (List.ofFn fun j : Fin m => (l[j.val]'(h ▸ j.2), y j)) := by
  subst h; rfl
theorem detach_attempt {S : Type} {C : Caps} (ball msg) (p : PMF S) {j : ℕ} (f : S → Fin j → High) {m : ℕ}
    (ok : C.Allow m (p.map fun d => (List.ofFn (f d), d))) :
    detach C ball (.attempt msg (p.map fun d => (List.ofFn (f d), d))) (m, []) = p.bind fun d => (Common.unif (Fin j → Out)).map fun y =>
      (some (List.ofFn fun i => (f d i, y i), d), m + 1, [(msg, List.ofFn fun i => (f d i, y i))]) := by
  rw [detach, if_pos ok]
  refine (PMF.bind_map ..).trans (congrArg _ (funext fun d => ?_))
  refine (unif_length (List.length_ofFn (f := f d)) fun o => .pure (some (o, d), m + 1, [(msg, o)])).trans ?_
  simp only [List.getElem_ofFn]; rfl
/-- The call closes an attempt. -/
def closes : T.Act → ℕ | .last .. => 1 | _ => 0
/-- One allowed call on fresh values. -/
theorem act_eq (meets : T.Meets good n) {κ k} (hk : good κ k) (ball) {x : T.Act} {z : T.Slot} (ok : z.toSeen.Allows x) {m : ℕ}
    (hm : z.closed = none → m < N.a) :
    (lawWith (detach (caps n N) ball) (T.act κ k x z) (m, [])).map (fun r => ((r.1.1, r.2.2), r.1.2, r.2.1)) =
      (T.realStep κ k ball x z).map fun r => (r.1.1, r.2, m + closes x) := by
  cases x with
  | start _ => exact ok.elim
  | toss e => simp only [act, realStep, lawWith_sample_seq, PMF.map_bind, Common.lawWith_pure, PMF.pure_map, PMF.map_comp]; rfl
  | draw i tw => simp only [act, realStep, lawWith_sample_seq, PMF.map_bind, Common.lawWith_pure, PMF.pure_map, PMF.map_comp]; rfl
  | release π => exact pure_maps rfl
  | score i c =>
    rw [act, realStep]
    cases z.drawn i with
    | none => exact pure_maps rfl
    | some d =>
      simp only [lawWith_sample_seq, PMF.map_bind]
      refine congrArg _ (funext fun s => ?_)
      split_ifs
      · simp only [lawWith_sample_seq, PMF.map_bind, Common.lawWith_pure, PMF.pure_map, PMF.map_comp]; rfl
      · exact pure_maps rfl
  | last i tw msg shift =>
    rw [act, realStep, lawWith_call_seq, detach_attempt _ _ _ _ (last_fits N meets hk ok.1 tw shift (hm ok.2.2.2))]
    simp only [PMF.bind_map, PMF.map_bind, PMF.bind_bind, PMF.map_comp]
    refine congrArg _ (funext fun d => congrArg (PMF.bind _) (funext fun y => ?_))
    have e : (fun j : Fin 64 => (((List.ofFn fun i => ((T.rules z.team).high k.pub (cells T.bits (image k.1.2 d.2) + shift) i, y i))[j.val]?).map
        (·.2)).getD 0) = y := funext fun j => by simp only [List.getElem?_ofFn, j.2, dite_true, Option.map_some, Option.getD_some]
    simp only [comp, e]
    rw [lawWith_seq, challenges, lawWith_each (v := chals ball y) fun _ => ?_, PMF.pure_bind]
    swap; · exact PMF.pure_bind ..
    refine (PMF.pure_map ..).trans ?_
    simp only [picked, Option.map_map, comp_def, closes, Test.writes]
theorem real_closed {κ k ball} {x : T.Act} {z : T.Slot} {w} (hw : w ∈ (T.realStep κ k ball x z).support)
    (c : z.closed ≠ none ∨ closes x = 1) : w.2.closed ≠ none := by
  cases x
  case last i tw msg shift =>
    simp only [realStep, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hw
    obtain ⟨_, -, _, -, rfl⟩ := hw
    exact Option.some_ne_none _
  case score i c' =>
    have c := c.resolve_right zero_ne_one
    rw [realStep] at hw
    split at hw
    · rwa [(PMF.mem_support_pure_iff ..).1 hw]
    · obtain ⟨_, -, hw⟩ := (PMF.mem_support_bind_iff ..).1 hw
      dsimp only at hw
      split_ifs at hw
      · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw; exact c
      · rwa [(PMF.mem_support_pure_iff ..).1 hw]
  case toss => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw; exact c.resolve_right zero_ne_one
  case draw => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw; exact c.resolve_right zero_ne_one
  all_goals rw [(PMF.mem_support_pure_iff ..).1 hw]; exact c.resolve_right zero_ne_one
/-- On fresh values the game is a router over real units. -/
theorem detached_eq (meets : T.Meets good n) {κ k} (hk : good κ k) (o key ball) {α : Type}
    (D : Prog T.Call (Shown (T.signer κ o N key)) α) :
    (lawWith (detached (T.signer κ o N key) (caps n N) ball k) D ((fun _ => none, 0), 0)).map (fun r => (r.1, units N r.2.1)) =
      lawWith (routed (σ := fun _ => Option T.Slot) (V := fun _ => Act.Shows) (T.router N k.pub)
        fun _ x s => (T.realUnit κ k ball x s).map fun r => (r.1.1, r.2)) D (0, fun _ => none) := by
  let shut (s : ℕ → Option T.Slot) : Finset (Fin N.a) := {i | ∃ z, s i = some z ∧ z.closed ≠ none}
  have room {s : ℕ → Option T.Slot} {a z m} (l : a < N.a) (e : s a = some z) (hm : m ≤ #(shut s)) (c : z.closed = none) : m < N.a := by
    refine hm.trans_lt ((card_lt_card (ssubset_univ_iff.2 fun u => ?_)).trans_eq (by simp))
    obtain ⟨z', e', c'⟩ := (mem_filter.1 (u ▸ mem_univ (⟨a, l⟩ : Fin N.a))).2
    exact c' (Option.some.inj (e.symm.trans e') ▸ c)
  refine lawWith_abs_inv (fun s : ((ℕ → Option T.Slot) × ℕ) × ℕ => units N s.1)
    (fun s => (∀ a, N.a ≤ a → s.1.1 a = none) ∧ s.2 ≤ #(shut s.1.1)) ?_ ?_ D ⟨fun _ _ => rfl, Nat.zero_le _⟩
  · rintro (x | ⟨a, x⟩) s ⟨low, hm⟩
    · rw [detached, PMF.map_comp]; exact pure_maps rfl
    · rw [detached, PMF.map_comp]
      simp only [realUnit, unit_map (F := Act.Full) (F' := Act.Shows) (f := fun _ => Prod.fst)]
      refine route_eq (F := id) k.pub (fun r (t : ℕ × Writes) => (r, t.2)) (low a) rfl (fun z e ok => ?_) fun z r hr i => ?_
      · have l : a < N.a := by by_contra l; rw [low a (not_lt.1 l)] at e; cases e
        have := congrArg (PMF.map fun r => (r.1, r.2.1)) (act_eq N meets hk ball ok (room l e hm))
        rwa [PMF.map_comp, PMF.map_comp] at this
      · cases x <;> simp only [Act.isRelease, Bool.false_eq_true] at i
        obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        rw [(PMF.mem_support_pure_iff ..).1 hu]; exact Option.some_ne_none _
  · rintro (x | ⟨a, x⟩) s ⟨low, hm⟩ r hr
    · obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      rw [mem_lawWith_pure.1 hu]; exact ⟨low, hm⟩
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rcases mem_route (F := id) hu with e | ⟨l, e, e', A, e''⟩ | ⟨z, e, ok, r', hr', e', e''⟩
    · simp only [e.1, e.2]; exact ⟨low, hm⟩
    · simp only [e', e'']
      refine ⟨fun b hb => by rw [update_of_ne (by omega), low b hb], hm.trans (card_le_card fun i hi => ?_)⟩
      obtain ⟨z, hz, c⟩ := (mem_filter.1 hi).2
      exact mem_filter.2 ⟨mem_univ _, z, by rwa [update_of_ne fun d : i.val = a => Option.some_ne_none _ (hz.symm.trans (d ▸ e))], c⟩
    · have l : a < N.a := by by_contra l; rw [low a (not_lt.1 l)] at e; cases e
      simp only [e', e'']
      refine ⟨fun b hb => by rw [update_of_ne (by omega), low b hb], ?_⟩
      obtain ⟨w, hw, ew⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg PMF.support (act_eq N meets hk ball ok (room l e hm))).subset
        ((PMF.mem_support_map_iff ..).2 ⟨r', hr', rfl⟩))
      obtain ⟨-, e1, e2⟩ : _ ∧ w.2 = r'.1.2 ∧ s.2 + closes x = r'.2.1 := by simpa only [Prod.mk.injEq] using ew
      rw [← e1, ← e2]
      have keep := real_closed hw
      have sub : shut s.1.1 ⊆ shut (update s.1.1 a (some w.2)) := fun i hi => by
        obtain ⟨z', hz, c⟩ := (mem_filter.1 hi).2
        by_cases d : i.val = a
        · exact mem_filter.2 ⟨mem_univ _, w.2, by rw [d, update_self], keep (.inl (Option.some.inj (hz.symm.trans (d ▸ e)) ▸ c))⟩
        · exact mem_filter.2 ⟨mem_univ _, z', by rwa [update_of_ne d], c⟩
      cases x
      case last i tw msg shift =>
        refine Nat.succ_le_of_lt (hm.trans_lt (card_lt_card ⟨sub, fun u => ?_⟩))
        obtain ⟨z', hz, c⟩ := (mem_filter.1 (u (mem_filter.2 ⟨mem_univ (⟨a, l⟩ : Fin N.a), w.2, update_self .., keep (.inr rfl)⟩))).2
        exact c (Option.some.inj (e.symm.trans hz) ▸ ok.2.2.2)
      all_goals exact hm.trans (card_le_card sub)
/-- The simulator is the same router over simulated units. -/
theorem simulator_eq (κ k ball) {α : Type} (D : Prog T.Call (fun x => T.Reply x × Writes) α) :
    (lawWith (fun x s => fixed ball (T.simulator (T.seen κ) N (Key.pub k) x s)) D (fun _ => none, 0)).map (fun r => (r.1, units N r.2)) =
      lawWith (routed (σ := fun _ => Option T.Plan) (V := fun _ => Act.Shows) (T.router N k.pub) fun _ => T.fakeUnit κ k ball N.L) D
        (0, fun _ => none) := by
  refine lawWith_abs_inv (units N) (fun s => ∀ a, N.a ≤ a → s.1 a = none) ?_ ?_ D fun _ _ => rfl
  · rintro (x | ⟨a, x⟩) s hs
    · exact pure_maps rfl
    · rw [simulator, fixed_eq_lawWith, PMF.map_comp]
      refine route_eq (F := (· × Writes)) k.pub (fun r _ => r) (hs a) rfl (fun z _ _ => (fixed_eq_lawWith ..).symm) fun z r hr i => ?_
      cases x <;> simp only [Act.isRelease, Bool.false_eq_true] at i
      rw [(PMF.mem_support_pure_iff ..).1 hr]; exact Option.some_ne_none _
  · rintro (x | ⟨a, x⟩) s hs r hr
    · rwa [(PMF.mem_support_pure_iff ..).1 hr]
    · rw [simulator, fixed_eq_lawWith] at hr
      obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      intro b hb
      rcases mem_route (F := (· × Writes)) hu with e | ⟨l, -, -, A, e⟩ | ⟨z, e, -, r', -, e', -⟩
      · rw [e.1, hs b hb]
      · rw [e, update_of_ne (by omega), hs b hb]
      · rw [e', update_of_ne fun c : b = a => Option.some_ne_none _ (e.symm.trans (hs a (c ▸ hb))), hs b hb]
theorem stages_ok (meets : T.Meets good n) (hL : 0 < N.L) : ∀ s ∈ stages n N, s.Ok := by
  obtain ⟨hk, hZ, hα, hM, ht, -⟩ := meets.ranges
  have := one_le_loopFactor meets hL
  have lt : 1 / n.α < 1 := by rw [div_lt_one (by linarith)]; exact hα
  simp only [stages, List.forall_mem_cons]
  exact ⟨⟨by positivity, sub_pos.2 lt, sub_le_self _ (by positivity), by positivity⟩, ⟨by positivity, one_pos, le_rfl, le_rfl⟩, by simp⟩
theorem close (meets : T.Meets good n) (hL : 0 < N.L) (κ key) :
    Close (T.signer κ (T.seen κ) N key) (caps n N) (good κ) (chain (stages n N)) := by
  intro ball k D hk
  obtain ⟨h1, hZ, hα, hM, ht, -⟩ := meets.ranges
  let E (r : Prop × ℕ) : Prop := r.1
  have a := charged_stage (ι := Fin N.a) (fun x r => (T.router N k.pub x r).via fun y =>
      Prod.fst <$> call (R := fun y : Σ _ : Fin N.a, T.Act => y.2.Full) y) (T.realUnit κ k ball) (T.midUnit κ k ball) 0 none none E
    (fun _ r => ¬ r.2.2) (fun x r => x.Released r.1) hα (one_le_mul_of_one_le_of_one_le hZ (one_le_pow₀ h1)) hM (by positivity)
    (real_mid meets hk ball) (real_tail meets hk ball) (fun D => router_charges N k.pub D 0)
  have b := ratio_stage (ι := Fin N.a) (T.router N k.pub) (T.midShows κ k ball) (T.fakeUnit κ k ball N.L) 0 none none E
    (one_le_loopFactor meets hL) (mid_fake meets hk ball hL)
  rw [Fintype.card_fin] at a b
  unfold run at a b
  rw [routed_map (V := Act.Shows) (T.router N k.pub) (fun _ => Prod.fst), routed_map (V := Act.Shows) (T.router N k.pub) fun _ => Prod.fst] at a
  have c := stacked _ _ _ _ _ _ _ _ (fun s hs => stages_ok N meets hL s (by rw [List.mem_singleton.1 hs]; exact List.mem_cons_self)) a b D
  simp only [Run.odds] at c
  rw [← detached_eq N meets hk (T.seen κ) key ball D, ← simulator_eq N κ k ball D, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_map_apply] at c
  simp only [and_true]
  exact c
end Ml87.Pingo.Proof
