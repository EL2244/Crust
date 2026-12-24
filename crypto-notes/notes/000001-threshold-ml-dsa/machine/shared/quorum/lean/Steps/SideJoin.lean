import Steps.SideStmt
import Steps.Join
import MoulinBinary.JoinLocked
/-! The proofs of MoulinBinary/JoinAligned, JoinTry, JoinLocked, JoinParted and AdaptiveBinary/JoinSide, for calls that follow the relation. -/
namespace Threshold.Moulin.Free
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor Processor.Free On

variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {tr : ι → Entry → Processor.Place → List Nat → Tr} {X : Callee ι Entry}
  {W : Num → Com} {room : E2E.Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → E2E.Setup → Spec.Ops → Option Spec.SP → Store → Prop}
/-- As holds_call. -/
theorem holds_by (hX : Plays B code X) {y : ι × Caller Entry} {bare F} (h : InPlace (B y.1) code bare F) (hH : y.2.Ok (B y.1) code) (O : Oracle) (e : Entry)
    {s : Store} {c d a b : Bytes} (hs : ∀ v ∈ [s.1, s.2, c, d, a, b], v.length ≤ 2 ^ 32 ∧ ∀ z ∈ v, z < 256) (hb : bare e → s.1 = [] ∧ s.2 = [])
    (hn : Ev.fault ∉ trace O (opened (code e)) [s.1, s.2, c, d, a, b]) : ∃ l, Gives O (X y e [s.1, s.2, c, d, a, b]) l ∧ True ∧
      noLeak (settle s l) = noLeak (trace O (opened (code e)) [s.1, s.2, c, d, a, b]) := by
  obtain ⟨u, g, -, k⟩ := holds_call h hH O e hs hb hn
  obtain rfl := g.unique (call_events_gives _ _ _ O _ _)
  exact ⟨_, hX y e _ O _ (Call.ends_result fun m => hn (fault_marks.1 (k ▸ fault_marks.2 (fault_settle s _ m)))), trivial, k⟩
variable (hX : Plays B code X) (hB : ∀ i, InPlace (B i) code (· = .make) (tr i))
include hX hB
theorem on_gives (O : Oracle) {w : World Store} (hw : Short w) : ∀ o : List (LastOn ι),
    (∀ x ∈ o, off B code (.call x.1.1 .phase x.1.2.1 x.1.2.2, x.2) = 0) → ∀ l, Gives O (answers (prog code) w (o.map (·.1))) l →
    (∃ y ∈ l, y.2.2 = []) ∨ Gives O (answersBy (machineBy code X) w o) l
  | [], _, _, g => .inr g
  | x :: o, z, l, g => by
    have ih := on_gives O hw o fun y m => z y (List.mem_cons_of_mem _ m)
    obtain ⟨hH, hl⟩ := fit_of (i := x.2.1) (H := x.2.2) (z x List.mem_cons_self)
    rw [List.map_cons, answers] at g
    rw [answersBy, answers]
    cases e : w.procs[x.1.1]? with
    | none => rw [e] at g; exact (ih l g).imp_right fun k => Gives.bind (x := []) rfl (k.map _)
    | some P =>
      rw [e] at g
      obtain ⟨t, g1, g⟩ := Gives.bind_iff.1 g
      obtain ⟨l', g2, g⟩ := Gives.bind_iff.1 g
      cases g
      have hP := hw.procs P (List.mem_of_getElem? e)
      have hc := holds_by hX (y := x.2) (hB x.2.1) hH O .phase (s := P.store) (c := x.1.2.1.nat) (d := x.1.2.2.nat) (a := []) (b := []) (fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hP.1.mono (by omega)
        · exact hP.2.mono (by omega)
        · exact (hl _ (by simp)).mono (by omega)
        · exact (hl _ (by simp)).mono (by omega)
        · exact Upto.nil
        · exact Upto.nil) nofun
      rw [← g1.unique (events_gives ..)] at hc
      by_cases bad : t.any (·.isFault) = true
      · exact .inl ⟨_, List.mem_cons_self, if_pos bad⟩
      have hn : Ev.fault ∉ t := fun m => bad (List.any_eq_true.2 ⟨_, m, rfl⟩)
      obtain ⟨u, g3, -, k⟩ := hc hn
      have g4 : Gives O ((machineBy code X x.2).exec .phase P.store ⟨x.1.2.1.nat, x.1.2.2.nat, [], []⟩) (settle P.store u) := g3.map _
      refine (ih l' g2).imp (fun ⟨y, m, c⟩ => ⟨y, List.mem_cons_of_mem _ m, c⟩) fun c => ?_
      rw [← (same_marks k hn).2.1, ← (same_marks k hn).2.2.1]
      exact Gives.bind (x := [_]) (g4.bind rfl) (c.map _)
theorem aligned_via (hT : Tidy code) (hW : ∀ d, (W d).Fit) (O : Oracle) (A : Prog (CmdOn ι) Ans (List (LastOn ι))) :
    ∀ w, A.Budget (off B code) 0 → Short w →
    (under O ((A.via (fun w c => step (machineBy code X c.2) W w c.1) w).bind fun r => (answersBy (machineBy code X) r.2 (r.1.take 128)).map fun l =>
      decide ((∀ x ∈ r.1.take 128, off B code (.call x.1.1 .phase x.1.2.1 x.1.2.2, x.2) = 0) ∧ astray W r.2 ((r.1.take 128).map (·.1)) l))).E ind ≤
      (under O (((wrap tr (A.bind fun o => .ret (o.map (·.1)))).via (step (prog code) W) w).bind (lastA (fun e => opened (code e)) W))).E ind := by
  induction A with
  | ret o =>
    intro w _ hw
    simp only [wrap, Prog.via, Prog.bind, lastA, under_map, ← List.map_take]
    generalize o.take 128 = o
    have g := answers_gives (w := w) O (fun e => opened (code e)) (o.map (·.1))
    rw [gives_under g]
    by_cases z : ∀ x ∈ o, off B code (.call x.1.1 .phase x.1.2.1 x.1.2.2, x.2) = 0
    case neg => exact E_le_const _ (ind_nonneg _) fun _ _ => ind_le_of (ind_nonneg _) fun c => absurd c.1 z
    rcases on_gives hX hB O hw o z _ g with k | k
    · rw [decide_eq_true (p := astray ..) (.inr (.inl k)), ind_true]
      exact E_le_const _ zero_le_one' fun _ _ => ind_le_one _
    · rw [gives_under k]
      exact ind_le_of (ind_nonneg _) fun c => by rw [decide_eq_true c.2, ind_true]
  | coin d k ih =>
    intro w hA hw
    simp only [wrap, Prog.via, Prog.bind, under_coin]
    exact E_mono_supp fun b hb => ih b w (hA b hb) hw
  | ask c k ih =>
    intro w hA hw
    simp only [wrap, Prog.via, Prog.bind]
    rw [bind_assoc', bind_assoc', under_bind, under_bind]
    refine step_le' hX hB hT hW (Nat.le_zero.1 hA.1) hw
      ⟨fun r => E_le_const _ zero_le_one' fun b _ => ind_le_one b, fun a a' w' s _ e => ?_, fun a w' e f => ?_⟩
    · simp only [e, Option.elim]
      exact ih a' w' ((hA.2 a').mono (Nat.sub_le ..)) s
    · simp only [e, Option.elim, Prog.via, Prog.bind, lastA, under_map]
      rw [gives_under (answers_gives ..), decide_eq_true (p := astray ..) (.inl f), ind_true]

theorem aligned_on (hR : Refines code room Rep) (hT : Tidy code) : Aligned B code (machineBy code X) (On.reduceA tr code room) := by
  intro W A q n k r g γ hW hγ hq hn h0 h1 h2 h3 h4 h5
  have s := aligned_of (refines_opened hR) W (wrap tr (A.map (List.map (·.1)))) q n k r g γ hW hγ hq hn (budget_wrap (budget_map h1 _))
    (budget_wrap (budget_map h2 _)) (budget_wrap (budget_map h3 _)) (budget_wrap (budget_map h4 _)) (budget_wrap (budget_map h5 _))
  refine ⟨Rat.le_trans ?_ s.1, s.2⟩
  exact lazy_le_of_under E2E.PF.univ_ne _ _ [] ind ind fun O _ => aligned_via hX hB hT hW O A _ h0 ⟨nofun, fun _ => .nil, nofun, nofun⟩
section
variable {e : Entry} {pts : Nat → List Fields.FP → List Bytes} (he : e ≠ .make)
include he
theorem try_gives (O : Oracle) {w : World Store} (hw : Short w) : ∀ o : List (TryOn ι),
    (∀ x ∈ o, off B code (.call x.1.1 e x.1.2.1 x.1.2.2.1, x.2) = 0) → ∀ l, Gives O (tries (prog code) w e pts (o.map (·.1))) l →
    (∃ y ∈ l, y.2.2.1 = []) ∨ Gives O (triesBy (machineBy code X) w e pts o) l
  | [], _, _, g => .inr g
  | x :: o, z, l, g => by
    have ih := try_gives O hw o fun y m => z y (List.mem_cons_of_mem _ m)
    obtain ⟨hH, hl⟩ := fit_of (i := x.2.1) (H := x.2.2) (z x List.mem_cons_self)
    rw [List.map_cons, tries] at g
    rw [triesBy, tries]
    cases f : w.procs[x.1.1]? with
    | none => rw [f] at g; exact (ih l g).imp_right fun k => Gives.bind (x := []) rfl (k.map _)
    | some P =>
      rw [f] at g
      obtain ⟨t, g1, g⟩ := Gives.bind_iff.1 g
      obtain ⟨ys, g5, g⟩ := Gives.bind_iff.1 g
      obtain ⟨l', g2, g⟩ := Gives.bind_iff.1 g
      cases g
      have hP := hw.procs P (List.mem_of_getElem? f)
      have hc := holds_by hX (y := x.2) (hB x.2.1) hH O e (s := P.store) (c := x.1.2.1.nat) (d := x.1.2.2.1.nat) (a := []) (b := []) (fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hP.1.mono (by omega)
        · exact hP.2.mono (by omega)
        · exact (hl _ (by simp)).mono (by omega)
        · exact (hl _ (by simp)).mono (by omega)
        · exact Upto.nil
        · exact Upto.nil) fun c => absurd c he
      rw [← g1.unique (events_gives ..)] at hc
      by_cases bad : t.any (·.isFault) = true
      · exact .inl ⟨_, List.mem_cons_self, if_pos bad⟩
      have hn : Ev.fault ∉ t := fun m => bad (List.any_eq_true.2 ⟨_, m, rfl⟩)
      obtain ⟨u, g3, -, k⟩ := hc hn
      have g4 : Gives O ((machineBy code X x.2).exec e P.store ⟨x.1.2.1.nat, x.1.2.2.1.nat, [], []⟩) (settle P.store u) := g3.map _
      refine (ih l' g2).imp (fun ⟨y, m, c⟩ => ⟨y, List.mem_cons_of_mem _ m, c⟩) fun c => ?_
      rw [← (same_marks k hn).2.1, ← (same_marks k hn).2.2.1]
      exact Gives.bind (x := [_]) (g4.bind (g5.bind rfl)) (c.map _)
/-- v and v' are the verdicts on the machine and on the program. -/
theorem try_via (hT : Tidy code) (hW : ∀ d, (W d).Fit) (O : Oracle) (v : List (TryOn ι) → World Store → _ → Bool)
    (v' : List Try → World Store → _ → Bool)
    (h1 : ∀ o w l, v o w l = true → (∀ x ∈ o, off B code (.call x.1.1 e x.1.2.1 x.1.2.2.1, x.2) = 0) ∧ v' (o.map (·.1)) w l = true)
    (h2 : ∀ o w l, w.flag = true ∨ (∃ y ∈ l, y.2.2.1 = []) → v' o w l = true) (A : Prog (CmdOn ι) Ans (List (TryOn ι))) :
    ∀ w, A.Budget (off B code) 0 → Short w →
    (under O ((A.via (fun w c => step (machineBy code X c.2) W w c.1) w).bind fun r =>
      (triesBy (machineBy code X) r.2 e pts (r.1.take 128)).map (v (r.1.take 128) r.2))).E ind ≤
      (under O (((wrap tr (A.bind fun o => .ret (o.map (·.1)))).via (step (prog code) W) w).bind fun r =>
        (tries (prog code) r.2 e pts (r.1.take 128)).map (v' (r.1.take 128) r.2))).E ind := by
  have le : ∀ {a : Bool} {x : Rat}, 0 ≤ x → (a = true → 1 ≤ x) → ind a ≤ x := fun {a _} h0 h => by
    cases a
    · exact h0
    · exact h rfl
  induction A with
  | ret o =>
    intro w _ hw
    simp only [wrap, Prog.via, Prog.bind, under_map, ← List.map_take]
    generalize o.take 128 = o
    have g := tries_gives (w := w) O (fun e => opened (code e)) e pts (o.map (·.1))
    rw [gives_under g]
    by_cases z : ∀ x ∈ o, off B code (.call x.1.1 e x.1.2.1 x.1.2.2.1, x.2) = 0
    case neg => exact E_le_const _ (ind_nonneg _) fun _ _ => le (ind_nonneg _) fun c => absurd (h1 _ _ _ c).1 z
    rcases try_gives hX hB he O hw o z _ g with k | k
    · rw [h2 _ _ _ (.inr k), ind_true]
      exact E_le_const _ zero_le_one' fun _ _ => ind_le_one _
    · rw [gives_under k]
      exact le (ind_nonneg _) fun c => by rw [(h1 _ _ _ c).2, ind_true]
  | coin d k ih =>
    intro w hA hw
    simp only [wrap, Prog.via, Prog.bind, under_coin]
    exact E_mono_supp fun b hb => ih b w (hA b hb) hw
  | ask c k ih =>
    intro w hA hw
    simp only [wrap, Prog.via, Prog.bind]
    rw [bind_assoc', bind_assoc', under_bind, under_bind]
    refine step_le' hX hB hT hW (Nat.le_zero.1 hA.1) hw
      ⟨fun r => E_le_const _ zero_le_one' fun b _ => ind_le_one b, fun a a' w' s _ f => ?_, fun a w' f g => ?_⟩
    · simp only [f, Option.elim]
      exact ih a' w' ((hA.2 a').mono (Nat.sub_le ..)) s
    · simp only [f, Option.elim, Prog.via, Prog.bind, under_map]
      rw [gives_under (tries_gives ..), h2 _ _ _ (.inl g), ind_true]
end
theorem locked_on (hR : Refines code room Rep) (hT : Tidy code) :
    Locked B code (machineBy code X) (On.reduceL tr code room) := by
  intro W A q n k r g γ hW hγ hq hn h0 h1 h2 h3 h4 h5
  have s := locked_of (refines_opened hR) W (wrap tr (A.map (List.map (·.1)))) q n k r g γ hW hγ hq hn (budget_wrap (budget_map h1 _))
    (budget_wrap (budget_map h2 _)) (budget_wrap (budget_map h3 _)) (budget_wrap (budget_map h4 _)) (budget_wrap (budget_map h5 _))
  refine ⟨Rat.le_trans ?_ s.1, s.2⟩
  exact lazy_le_of_under E2E.PF.univ_ne _ _ [] ind ind fun O _ => try_via hX hB (e := .free) nofun hT hW O
    (fun o w l => decide ((∀ x ∈ o, off B code (.call x.1.1 .free x.1.2.1 x.1.2.2.1, x.2) = 0) ∧
      (w.flag = true ∨ (∃ y ∈ l, y.2.2.1 = []) ∨ ¬ w.NoGood W ∧ ∃ r ns p g, ¬ EncResps W l r ns p g)))
    (fun _ w l => decide (w.flag = true ∨ (∃ y ∈ l, y.2.2.1 = []) ∨ ¬ w.NoGood W ∧ ∃ r ns p g, ¬ EncResps W l r ns p g))
    (fun _ _ _ c => (of_decide_eq_true c).imp_right decide_eq_true) (fun _ _ _ c => decide_eq_true (c.imp_right .inl)) A _ h0
    ⟨nofun, fun _ => .nil, nofun, nofun⟩
theorem parted_on (hR : Refines code room Rep) (hT : Tidy code) :
    Parted B code (machineBy code X) (On.reduceP tr code room) := by
  intro W A q n k r g γ hW hγ hq hn h0 h1 h2 h3 h4 h5
  have s := parted_of (refines_opened hR) W (wrap tr (A.map (List.map (·.1)))) q n k r g γ hW hγ hq hn (budget_wrap (budget_map h1 _))
    (budget_wrap (budget_map h2 _)) (budget_wrap (budget_map h3 _)) (budget_wrap (budget_map h4 _)) (budget_wrap (budget_map h5 _))
  dsimp only at s
  generalize q + 2 ^ 33 * (n + 129) = a at s ⊢
  refine ⟨Rat.le_trans ?_ s.1, s.2⟩
  refine lazy_le_of_under E2E.PF.univ_ne _ _ [] ind ind fun O _ => ?_
  have z := try_via hX hB (e := .phase) (pts := fun j x => [E2E.partPt j x 0, E2E.partPt j x 1]) nofun hT hW O
    (fun o w l => decide ((∀ x ∈ o, off B code (.call x.1.1 .phase x.1.2.1 x.1.2.2.1, x.2) = 0) ∧ (w.flag = true ∨ (∃ y ∈ l, y.2.2.1 = []) ∨
      ¬ w.NoGood W ∧ (o.map (·.1.1)).Nodup ∧ ∃ r ns p, ¬ Parts W l r ns p 1 ∨ ¬ Parts W l r ns p 2)))
    (fun o w l => decide (w.flag = true ∨ (∃ y ∈ l, y.2.2.1 = []) ∨
      ¬ w.NoGood W ∧ (o.map (·.1)).Nodup ∧ ∃ r ns p, ¬ Parts W l r ns p 1 ∨ ¬ Parts W l r ns p 2))
    (fun o _ _ c => have c := of_decide_eq_true c; ⟨c.1, decide_eq_true (map_fst o ▸ c.2)⟩)
    (fun _ _ _ c => decide_eq_true (c.imp_right .inl)) A (start _) h0 ⟨nofun, fun _ => .nil, nofun, nofun⟩
  exact z
variable (hT : Tidy code)
include hT
theorem alignedA_on {red} (h : Moulin.AlignedA (fun e => opened (code e)) red) : AlignedA B code (machineBy code X) (liftA (answer tr) (List.map (·.1)) red) :=
  fun W A z ν γ a => below_le (wins_leR (fun O => (steps0' hX hB hT O).rel) some (fun O => ⟨fun o W w t _ hW hw e => by
    subst e
    simp only [stand_map, under_map]
    generalize State.stand (W, w, t) _ o = o
    have g := answers_gives (w := w) O (fun e => opened (code e)) (o.map (·.1))
    rw [gives_under g]
    by_cases z : ∀ x ∈ o, off B code (.call x.1.1 .phase x.1.2.1 x.1.2.2, x.2) = 0
    case neg => exact E_le_const _ (ind_nonneg _) fun _ _ => ind_le_of (ind_nonneg _) fun c => absurd c.1 z
    rcases on_gives hX hB O hw o z _ g with k | k
    · exact E_le_const _ (ind_nonneg _) fun _ _ => Rat.le_trans (ind_le_one _) (one_le_ind (.inr (.inl k)))
    · rw [gives_under k]
      exact ind_le_of (ind_nonneg _) fun c => one_le_ind c.2, fun o s f => by
    rw [under_map, gives_under (answers_gives ..)]; exact one_le_ind (.inl f)⟩)
    A a.2 (fun d => (a.1.1 d).1) rfl) (h W _ z ν γ (within_wrap _ a.1))
theorem ends_try {e : Entry} (he : e ≠ .make) {pts} (O : Oracle) (v : State Store Unit → List (TryOn ι) → _ → Bool)
    (v' : State Store Unit → List Try → _ → Bool)
    (h1 : ∀ s o l, v s o l = true → (∀ x ∈ o, off B code (.call x.1.1 e x.1.2.1 x.1.2.2.1, x.2) = 0) ∧ v' s (o.map (·.1)) l = true)
    (h2 : ∀ s o l, s.2.1.flag = true ∨ (∃ y ∈ l, y.2.2.1 = []) → v' s o l = true) : Ends O Eq (List.map (·.1))
    (fun o s => (triesBy (machineBy code X) s.2.1 e pts (s.stand (·.1.1) o)).map (v s (s.stand (·.1.1) o)))
    fun o s => (tries (prog code) s.2.1 e pts (s.stand (·.1) o)).map (v' s (s.stand (·.1) o)) where
  le o W w t _ hW hw r := by
    subst r
    have k := try_via hX hB he (pts := pts) hT hW O (fun o w => v (W, w, t) o) (fun o w => v' (W, w, t) o) (fun _ _ _ => h1 _ _ _)
      (fun _ w _ => h2 (W, w, t) _ _) (.ret (State.stand (W, w, t) (·.1.1) o)) w trivial hw
    simp only [wrap, Prog.via, Prog.bind, ← List.map_take, stand_take] at k
    simp only [stand_map]
    exact k
  flag o s f := by rw [under_map, gives_under (tries_gives ..), h2 _ _ _ (.inl f), ind_true]
theorem lockedA_on {red} (h : Moulin.LockedA (fun e => opened (code e)) red) : LockedA B code (machineBy code X) (liftA (answer tr) (List.map (·.1)) red) :=
  fun W A z ν γ a => below_le (wins_leR (fun O => (steps0' hX hB hT O).rel) some (fun O => ends_try hX hB hT (e := .free) nofun O
    (fun s o l => both (∀ x ∈ o, off B code (.call x.1.1 .free x.1.2.1 x.1.2.2.1, x.2) = 0) (unlocked s l)) (fun s _ l => decide (unlocked s l))
    (fun _ _ _ c => (of_both c).imp_right decide_eq_true) fun _ _ _ c => decide_eq_true (c.imp_right .inl))
    A a.2 (fun d => (a.1.1 d).1) rfl) (h W _ z ν γ (within_wrap _ a.1))
theorem partedA_on {red} (h : Moulin.PartedA (fun e => opened (code e)) red) : PartedA B code (machineBy code X) (liftA (answer tr) (List.map (·.1)) red) :=
  fun W A z ν γ a => below_le (wins_leR (fun O => (steps0' hX hB hT O).rel) some (fun O => ends_try hX hB hT (e := .phase) nofun O
    (fun s o l => both (∀ x ∈ o, off B code (.call x.1.1 .phase x.1.2.1 x.1.2.2.1, x.2) = 0) (unparted s (o.map (·.1.1)) l))
    (fun s o l => decide (unparted s (o.map (·.1)) l)) (fun _ o _ c => have c := of_both c; ⟨c.1, decide_eq_true (map_fst o ▸ c.2)⟩)
    fun _ _ _ c => decide_eq_true (c.imp_right .inl)) A a.2 (fun d => (a.1.1 d).1) rfl) (h W _ z ν γ (within_wrap _ a.1))
end Threshold.Moulin.Free
