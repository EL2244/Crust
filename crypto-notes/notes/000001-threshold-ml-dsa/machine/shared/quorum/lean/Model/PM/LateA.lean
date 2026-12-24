import Model.PM.Stmt
import Model.PW.Once
import Model.Lighter.GaMass
/-! The values of rejecting records: drawn again at Sample, and read from cells in a phase. -/
namespace E2E.PM.La
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2
open Lighter (CallS AnsS Vq Got Ph PS Pos Played ysLaw plant takeAll Rec)
attribute [local irreducible] unifT ysLaw prodF unifP Lighter.Level.flat Lighter.Row.carry Lighter.Layer.pointsAt Lighter.Layer.select

def put (y : List Y) (g : Got) : Got := ⟨g.w, if g.o.isSome then g.ys else y, g.v, g.o⟩
def putR (r : Rec) (y : List Y) : Rec := .fresh (put y (rawOf r)).ys (rawOf r).w (rawOf r).v (rawOf r).o
theorem one_rec (sb M t R f xa) (o : Lighter.Row.Out) : Eqv (ysLaw.bind fun y => KL.post sb M t R f xa y o)
    ((ysLaw.bind fun y => KL.post sb M t R f xa y o).bind fun r => ysLaw.map (putR r)) := fun G => by
  obtain ⟨v, _ | ⟨j, Z⟩⟩ := o
  · simp only [Lighter.Layer.post, E_bind, E_map, putR, put, rawOf, Option.isSome_none, Bool.false_eq_true, if_false]
    rw [PF.E_one Lighter.ysLaw_mass, E_comm]
  · simp only [Lighter.Layer.post, E_bind, E_map, putR, put, rawOf, Option.isSome_some, if_true, PF.E_one Lighter.ysLaw_mass]
theorem recs_eq (sb M t D R f xa) (G : (Nat → Rec) → Rat) : (KL.records sb M t (fun _ => D) R f xa fun _ => false).E G =
    D.E fun o => (prodF (fun a => ysLaw.bind fun y => KL.post sb M t R f (xa a) y (o a)) (fun _ => .done) (List.range 32)).E G := by
  simp only [Lighter.Layer.records, draws, E_bind, Bool.false_eq_true, if_false]
  rw [E_comm]
  refine E_congr _ fun o => ?_
  rw [prodF_bind (fun _ => ysLaw) (fun a y => KL.post sb M t R f (xa a) y (o a)) (fun _ => []) _ List.nodup_range G, E_bind]
theorem recs_put (sb M t D R f xa) (G : List Got → Rat) :
    (KL.records sb M t (fun _ => D) R f xa fun _ => false).E (fun b => G (tab 32 fun a => rawOf (b a))) =
    (KL.records sb M t (fun _ => D) R f xa fun _ => false).E fun b =>
      (prodF (fun _ => ysLaw) (fun _ => []) (List.range 32)).E fun c => G (tab 32 fun a => put (c a) (rawOf (b a))) := by
  rw [recs_eq, recs_eq]
  refine E_congr _ fun o => ?_
  rw [prodF_congr _ (fun a _ => one_rec sb M t R f (xa a) (o a)), prodF_bind _ (fun _ r => ysLaw.map (putR r)) (fun _ => .done) _ List.nodup_range, E_bind]
  refine E_congr _ fun b => ?_
  rw [prodF_base _ _ (fun a => putR (b a) []), prodF_map (fun _ => ysLaw) (fun a => putR (b a)) (fun _ => [])]
  refine E_congr _ fun c => congrArg G (LF.tab_ext fun a ha => ?_)
  dsimp only
  rw [if_pos (List.mem_range.2 ha)]; rfl

abbrev Val := Nat × Nat → List Y
def putE (val : Val) (e : (Nat × Nat) × Got) : (Nat × Nat) × Got := (e.1, put (val e.1) e.2)
def putP (val : Val) (x : Pos × Got) : Pos × Got := (x.1, put (val (x.1.1, x.1.2.1)) x.2)
theorem look_put (val : Val) (j : Nat × Nat) : ∀ p : Lighter.Pool Got, (p.map (putE val)).lookup j = (p.lookup j).map (put (val j))
  | [] => rfl
  | (a, g) :: p => by
    simp only [List.map_cons, putE, List.lookup_cons]
    cases h : j == a
    · exact look_put val j p
    · rw [eq_of_beq h]; rfl
theorem look_mem {j : Nat × Nat} {g : Got} : ∀ {p : Lighter.Pool Got}, p.lookup j = some g → (j, g) ∈ p
  | [], h => nomatch h
  | (a, b) :: p, h => by
    rw [List.lookup_cons] at h
    cases e : j == a <;> rw [e] at h
    · exact List.mem_cons_of_mem _ (look_mem h)
    · cases h; rw [eq_of_beq e]; exact List.mem_cons_self
def keys (l : List Pos) : List (Nat × Nat) := l.map fun p => (p.1, p.2.1)
theorem take_put (val : Val) : ∀ (l : List Pos) (p : Lighter.Pool Got), match takeAll (keys l) p with
    | none => takeAll (keys l) (p.map (putE val)) = none
    | some r => (∃ gs, takeAll (keys l) (p.map (putE val)) = some (gs, r.2.map (putE val)) ∧ l.zip gs = (l.zip r.1).map (putP val)) ∧
        keys ((l.zip r.1).map (·.1)) = keys l ∧ (keys l).Nodup ∧ (∀ j ∈ keys l, ∃ g, (j, g) ∈ p) ∧ ∀ e ∈ r.2, e ∈ p ∧ e.1 ∉ keys l
  | [], p => ⟨⟨[], rfl, rfl⟩, rfl, .nil, nofun, fun _ h => ⟨h, nofun⟩⟩
  | x :: l, p => by
    have ih := take_put val l (p.filter (·.1 ≠ (x.1, x.2.1)))
    have e : (p.map (putE val)).filter (·.1 ≠ (x.1, x.2.1)) = (p.filter (·.1 ≠ (x.1, x.2.1))).map (putE val) := by
      rw [List.filter_map]; rfl
    have k : keys (x :: l) = (x.1, x.2.1) :: keys l := rfl
    simp only [k, takeAll, look_put, e]
    cases h : p.lookup (x.1, x.2.1) with
    | none => rfl
    | some g =>
      cases h' : takeAll (keys l) (p.filter (·.1 ≠ (x.1, x.2.1))) with
      | none => rw [h'] at ih; simp only [Option.map_some, Option.bind_some, ih, Option.map_none]
      | some r =>
        rw [h'] at ih
        obtain ⟨⟨gs, a1, a2⟩, a3, a4, a5, a6⟩ := ih
        simp only [Option.map_some, Option.bind_some, a1]
        refine ⟨⟨_, rfl, by rw [List.zip_cons_cons, List.zip_cons_cons, a2]; rfl⟩, congrArg (_ :: ·) a3, List.nodup_cons.2 ⟨fun m => ?_, a4⟩,
          fun j m => ?_, fun z m => ?_⟩
        · obtain ⟨_, m⟩ := a5 _ m
          exact of_decide_eq_true (List.mem_filter.1 m).2 rfl
        · rcases List.mem_cons.1 m with rfl | m
          · exact ⟨g, look_mem h⟩
          · exact let ⟨u, m⟩ := a5 j m; ⟨u, (List.mem_filter.1 m).1⟩
        · obtain ⟨b1, b2⟩ := a6 z m
          obtain ⟨b3, b4⟩ := List.mem_filter.1 b1
          exact ⟨b3, fun m => (List.mem_cons.1 m).elim (by simpa using b4) b2⟩

abbrev Cells := Nat → Nat → Option (List Y)
noncomputable abbrev stF : Step Unit (CQ Nat) (List Y) := U.fresh ysLaw []
noncomputable abbrev stO : Step Cells (CQ Nat) (List Y) := U.once ysLaw [] (List.range 32)
def putB (val : Val) (r : Played × List Plant) : Played × List Plant := ({ r.1 with back := r.1.back.map (putE val) }, r.2)
theorem play_le (sb M μ) (val : Val) : ∀ (l : List (Pos × Got)) (live : Bool) (j : Nat) (τ : Table Bytes Y) (κ : Cells)
    (f : (Played × List Plant) × Unit → Rat) (f' : (Played × List Plant) × Cells → Rat),
    (keys (l.map (·.1))).Nodup → (∀ k ∈ keys (l.map (·.1)), κ k.1 k.2 = some (val k)) →
    (∀ r κ', (∀ k, k ∉ keys (l.map (·.1)) → κ' k.1 k.2 = κ k.1 k.2) →
      (∀ e ∈ r.1.back, e.1 ∈ keys (l.map (·.1)) ∧ κ' e.1.1 e.1.2 = some (val e.1)) → f (putB val r, ()) ≤ f' (r, κ')) →
    ((playM srcK sb M μ live j (l.map (putP val)) τ).run stF ()).E f ≤ ((playM srcC sb M μ live j l τ).run stO κ).E f'
  | [], live, j, τ, κ, f, f', _, _, h => by
    simp only [List.map_nil, playM, run, E_pure]; exact h _ κ (fun _ _ => rfl) nofun
  | (p, g) :: l, live, j, τ, κ, f, f', nd, hv, h => by
    have k : keys (((p, g) :: l).map (·.1)) = (p.1, p.2.1) :: keys (l.map (·.1)) := rfl
    rw [k] at nd hv h
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    have h0 := hv _ List.mem_cons_self
    have h1 := fun k m => hv k (List.mem_cons_of_mem _ m)
    obtain ⟨w, ys, v, o⟩ := g
    rw [List.map_cons, show putP val (p, ⟨w, ys, v, o⟩) = (p, ⟨w, if o.isSome then ys else val (p.1, p.2.1), v, o⟩) from rfl]
    simp only [playM, run, E_bind]
    refine E_mono _ fun d => ?_
    by_cases hit : ((KL.pointsAt M μ (fun i => w i + p.2.2 i) d).any fun x => (look τ x).isSome) = true
    · rw [if_pos hit, if_pos hit]; simp only [E_run_fail]; exact Rat.le_refl
    rw [if_neg hit, if_neg hit]
    have s1 : ∀ x, srcK.other x = .coin ysLaw .ret := fun _ => rfl
    have s2 : ∀ x, srcC.other x = .coin ysLaw .ret := fun _ => rfl
    have s3 : ∀ j y x, srcK.live j y x = .ret y := fun _ _ _ => rfl
    have s4 : ∀ j y x, srcC.live j y x = .ask (.read j.1 j.2) .ret := fun _ _ _ => rfl
    cases live with
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, if_false, s1, s2, Prog.bind, run, E_bind, E_map, E_run_map]
      refine E_mono _ fun ys => E_mono _ fun v => E_mono _ fun v' => ?_
      refine play_le sb M μ val l false (j + 1) _ κ _ _ n2 h1 fun r κ' a b => ?_
      refine h (⟨_, _, _, _, _, _⟩, _) κ' (fun k m => a k fun z => m (List.mem_cons_of_mem _ z)) fun e m => ?_
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨List.mem_cons_self, (a _ n1).trans h0⟩
      · exact ⟨List.mem_cons_of_mem _ (b e m).1, (b e m).2⟩
    | true =>
      cases o with
      | some o =>
        simp only [Bool.true_and, Option.isSome_some, if_true, Prog.bind, run, E_bind, E_pure, E_run_map]
        refine play_le sb M μ val l _ (j + 1) _ κ _ _ n2 h1 fun r κ' a b => ?_
        exact h (⟨_, _, _, _, _, _⟩, _) κ' (fun k m => a k fun z => m (List.mem_cons_of_mem _ z))
          fun e m => ⟨List.mem_cons_of_mem _ (b e m).1, (b e m).2⟩
      | none =>
        have ne : ∀ k : Nat × Nat, k ≠ (p.1, p.2.1) → setAt κ p.1 (setAt (κ p.1) p.2.1 none) k.1 k.2 = κ k.1 k.2 := fun k z => by
          by_cases w : k.1 = p.1
          · rw [w, setAt_self, setAt_ne _ _ fun y => z (Prod.ext w y)]
          · rw [setAt_ne _ _ w]
        simp only [Bool.true_and, Option.isSome_none, Bool.false_eq_true, if_true, if_false, s3, s4, Prog.bind, run, E_bind, E_pure,
          E_run_map, U.once, h0]
        refine play_le sb M μ val l _ (j + 1) _ _ _ _ n2 (fun k m => (ne k fun z => n1 (z ▸ m)).trans (h1 k m)) fun r κ' a b => ?_
        exact h (⟨_, _, _, _, _, _⟩, _) κ' (fun k m => (a k fun z => m (List.mem_cons_of_mem _ z)).trans (ne k fun z => m (z ▸ List.mem_cons_self)))
          fun e m => ⟨List.mem_cons_of_mem _ (b e m).1, (b e m).2⟩

end E2E.PM.La
