import Seed.Proof.SessionDigestsFollow
import Seed.Proof.SessionTree
/-! # The game on digests follows the simulator's game under a swap of tables -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Session.Frame
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} {Dg : Type} [Fintype Pr]
  [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G]
  [Nonempty G] [Fintype Y] [Nonempty Y]
  {c : Code w Dg} {L L' : Finset (In w Dg)} {rule : w.Rule} {real : Bool} {N B : ℕ} {ε η : ℝ}
  {ω ω' : w.Draws Y × Spare w Dg Y} {xs ys : List (Call w Dg)} {x : Call w Dg}

/-- The draws of the game on digests. -/
def proj (ω : w.Draws Y × Spare w Dg Y) : Draws w Dg Y :=
  ⟨ω.2.hash, ω.1.part, ω.1.blind, ω.2.key, ω.2.pad, ω.2.stream, ω.2.weigh, ω.2.seed, ω.1.freshSeed, ω.1.freshTail⟩
/-- The tables at the runs of L change places with those at their digests. -/
def swap (c : Code w Dg) (L : Finset (In w Dg)) (ω : w.Draws Y × Spare w Dg Y) : w.Draws Y × Spare w Dg Y :=
  let h := ω.2.hash
  ({ ω.1 with
      key := fun r => if .run r ∈ L then ω.2.key (h (.run r)) else ω.1.key r
      pad := fun r => if .run r ∈ L then ω.2.pad (h (.run r)) else ω.1.pad r
      stream := fun r => if .run r ∈ L then ω.2.stream (h (.run r)) else ω.1.stream r
      seed := fun r => if .run r ∈ L then ω.2.seed (h (.run r)) else ω.1.seed r
      weigh := fun r i hd => if .run r ∈ L ∧ upHdr c h L r.1 (dgHdr c h r.1 hd) = hd then
        ω.2.weigh (h (.run r)) i (cut (p := p) r.1 (dgHdr c h r.1 hd)) else ω.1.weigh r i hd },
    { ω.2 with
      key := fun δ => ((upRun h L δ).map ω.1.key).getD (ω.2.key δ)
      pad := fun δ => ((upRun h L δ).map ω.1.pad).getD (ω.2.pad δ)
      stream := fun δ => ((upRun h L δ).map ω.1.stream).getD (ω.2.stream δ)
      seed := fun δ => ((upRun h L δ).map ω.1.seed).getD (ω.2.seed δ)
      weigh := fun δ i hd => (((upRun h L δ).filter fun r => Cut (p := p) r.1 hd).map fun r =>
        ω.1.weigh r i (upHdr c h L r.1 (uncut δ hd))).getD (ω.2.weigh δ i hd) })

theorem agrees_swap (hc : Set.InjOn ω.2.hash L) : Agrees c L ω.1 ω.2 (proj (swap c L ω)) := by
  refine ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun r hr => ?_, fun δ e => ?_⟩
  · have e : upRun ω.2.hash L (ω.2.hash (.run r)) = some r := pick_eq hc (fun _ _ => In.run.inj) hr
    refine ⟨⟨?_, ?_, ?_, rfl, rfl⟩, ?_, fun i hd => ?_⟩ <;> simp only [proj, swap, e, Option.map_some,
          Option.getD_some]
    by_cases a : Cut (p := p) r.1 hd <;> simp [Option.filter_some, a]
  · have e : upRun ω.2.hash L δ = none := e
    simp [proj, swap, e]
theorem back_one {β : Type} (hc : Set.InjOn ω.2.hash L) (f : w.τ.Run → β) (g : Dg → β) :
    (fun r => if In.run r ∈ L then ((upRun ω.2.hash L (ω.2.hash (.run r))).map f).getD (g (ω.2.hash (.run r)))
      else if In.run r ∈ L then g (ω.2.hash (.run r)) else f r) = f ∧
    (fun δ => ((upRun ω.2.hash L δ).map fun r => if In.run r ∈ L then g (ω.2.hash (.run r)) else f r).getD
      (((upRun ω.2.hash L δ).map f).getD (g δ))) = g := by
  refine ⟨funext fun r => ?_, funext fun δ => ?_⟩
  · split_ifs with a
    · rw [upRun, pick_eq hc (fun _ _ => In.run.inj) a]; rfl
    · rfl
  · rcases e : upRun ω.2.hash L δ with _ | r
    · rfl
    · simp [(pick_some e).1, (pick_some e).2]
theorem swap_swap (hc : Set.InjOn ω.2.hash L) : swap c L (swap c L ω) = ω := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, ⟨h, b1, b2, b3, b4, b5⟩⟩ := ω
  simp only [swap, Prod.mk.injEq, Frame.Draws.mk.injEq, Spare.mk.injEq, true_and, and_true]
  refine ⟨⟨(back_one hc a3 b1).1, (back_one hc a4 b2).1, (back_one hc a5 b3).1, ?_, (back_one hc a7 b5).1⟩,
    (back_one hc a3 b1).2, (back_one hc a4 b2).2, (back_one hc a5 b3).2, ?_, (back_one hc a7 b5).2⟩
  · funext r i hd
    split_ifs with a
    · rw [upRun, pick_eq hc (fun _ _ => In.run.inj) a.1]
      simp only [Option.filter_some, cut_cut, decide_true, if_true, Option.map_some, Option.getD_some]
      rw [upHdr_congr (h' := h) (L' := L) (hd' := dgHdr c h r.1 hd) fun j hj => ⟨by simp [uncut, cut, hj], rfl⟩, a.2]
    · rfl
  · funext δ i hd
    rcases e : upRun h L δ with _ | r
    · rfl
    by_cases a : Cut (p := p) r.1 hd
    swap
    · simp [Option.filter_some, a]
    simp only [Option.filter_some, a, decide_true, if_true, Option.map_some, Option.getD_some]
    rw [if_pos ⟨(pick_some e).1, upHdr_congr fun j hj => ⟨dg_upHdr hj, rfl⟩⟩, (pick_some e).2]
    congr 1
    funext j
    unfold cut
    split_ifs with hj
    · rw [dg_upHdr hj, uncut]
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ((a j).2 hj)
      rw [ht]; rfl
    · exact (Option.not_isSome_iff_eq_none.1 (mt (a j).1 hj)).symm
theorem swap_congr (a : ∀ t, Low t → (t ∈ L ↔ t ∈ L')) : swap c L ω = swap c L' ω := by
  have e1 : upRun ω.2.hash L = upRun ω.2.hash L' := upRun_same fun r => a _ trivial
  have e2 : upHdr c ω.2.hash L = upHdr c ω.2.hash L' := funext₂ fun s hd =>
    upHdr_congr fun j _ => ⟨rfl, pick_congr fun y => and_congr_left fun _ => a _ trivial⟩
  have e3 : ∀ r, In.run r ∈ L ↔ In.run r ∈ L' := fun r => a _ trivial
  simp only [swap, e1, e2, e3]

/-! ## Paths -/
def rafter (rule : w.Rule) (z : Draws w Dg Y) (xs : List (Call w Dg)) : State w Dg :=
  xs.foldr (fun x σ => step z σ rule x) {}
def rrep (rule : w.Rule) (real : Bool) : Tree.Rep (Draws w Dg Y) (Call w Dg) (Call.Reply Y) :=
  fun z xs x => reply z (rafter rule z xs) real (rafter rule z (x :: xs)) x
/-- The event Collide has not happened. -/
def Fine (c : Code w Dg) (rule : w.Rule) (ω : w.Draws Y × Spare w Dg Y) (xs : List (Call w Dg)) : Prop :=
  Clear ω.2.hash (hafter c rule ω xs).2.L (hafter c rule ω xs).2.J
/-- The draws on which the game on digests runs as the simulator's game does on ω. -/
def twin (c : Code w Dg) (rule : w.Rule) (xs : List (Call w Dg)) (ω : w.Draws Y × Spare w Dg Y) :=
  swap c (hafter c rule ω xs).2.L ω

theorem scene_at (hw : w.Ok N B ε η) (hf : Fine c rule ω xs) (hy : ys <:+ xs) : Scene c ω.2.hash ω.1
    (hafter c rule ω xs).2.L (hafter c rule ω xs).2.J (hafter c rule ω ys).1 :=
  ⟨⟨hw.zero, hw.point, inv_hafter hw, fun π => ((tame_after hw).mem π).mono (dict_mono hy).1 (dict_mono hy).2⟩, hf⟩
theorem layer_eq {st st' : Dict w Dg} {z z' : w.Draws Y} {e e' : Spare w Dg Y} {σ σ' : w.State}
    (hR : (note c e.hash st x (postOf c e.hash st z σ x)).R = (note c e'.hash st' x (postOf c e'.hash st' z' σ' x)).R)
    (ho : hreply c st rule real z e σ x = hreply c st' rule real z' e' σ' x) :
    layer c e.hash st x (postOf c e.hash st z σ x) 0 = layer c e'.hash st' x (postOf c e'.hash st' z' σ' x) 0 := by
  cases x with
  | round π u =>
    have e1 := congrFun hR π
    simp only [note, Function.update_self] at e1
    have e2 := congrArg (Option.map (·.2.2)) ho
    simp only [hreply, Option.map_map] at e2
    exact congrArg₂ (fun a b => low a b (.round π u)) e1 e2
  | _ => rfl
theorem run_eq {a a' : w.State × Dict w Dg} {z z' : w.Draws Y} {h h' : In w Dg → Dg} (t : Tame c h z a)
    (t' : Tame c h' z' a') (e : ∀ π, dgM c h (w.attempt π) (a.1.mem π) = dgM c h' (w.attempt π) (a'.1.mem π)) :
    a.2.R = a'.2.R := by
  funext π
  rw [t.run, t'.run, State.run, State.run, Member.rank, Member.rank,
    show (a.1.mem π).last = _ from (congrArg Member.last (e π) :),
    show (a.1.mem π).joins = _ from (congrArg Member.joins (e π) :)]
  rfl
theorem hafter_nil : hafter c rule ω [] = ({}, {}) := rfl
attribute [local irreducible] hafter
variable {z' : Draws w Dg Y}
theorem ready_at (hw : w.Ok N B ε η) (hf : Fine c (bared rule) ω xs) (hy : x :: ys <:+ xs)
    (ag : Agrees c (hafter c (bared rule) ω xs).2.L ω.1 ω.2 z') :
    Ready c ω.1 z' ω.2 (hafter c (bared rule) ω xs).2.L (hafter c (bared rule) ω xs).2.J
      rule (hafter c (bared rule) ω ys).1 (hafter c (bared rule) ω ys).2 x := by
  have hy' := (List.suffix_cons x ys).trans hy
  have m1 := dict_mono (c := c) (rule := bared rule) (ω := ω) hy
  have s1 := scene_at hw hf hy
  rw [hafter_cons, hstep, ag.hash] at m1 s1
  refine ⟨ag.hash ▸ scene_at hw hf hy', ag, ag.hash ▸ tame_after hw, m1.1, m1.2,
    ag.hash ▸ ids_after hw hf (dict_mono hy').1 (dict_mono hy').2, fun π u m y e ho => ?_, ?_, hw.lt⟩
  · subst e
    simpa only [lift, Option.map_some, Option.getD_some, Frame.step, ho, Function.update_self] using s1.mem π
  · obtain ⟨zs, e⟩ := hafter_reach (c := c) (rule := bared rule) (ω := ω) (xs := ys)
    rw [e]
    exact keeps_after
theorem match_at (hw : w.Ok N B ε η) (hf : Fine c (bared rule) ω xs) (hy : ys <:+ xs)
    (ag : Agrees c (hafter c (bared rule) ω xs).2.L ω.1 ω.2 z') :
    Match c z'.hash (hafter c (bared rule) ω xs).2.L (rafter rule z' ys)
      (hafter c (bared rule) ω ys).1 (hafter c (bared rule) ω ys).2 := by
  induction ys with
  | nil =>
    rw [hafter_nil]
    exact ⟨rfl, fun _ => rfl, rfl, fun _ => rfl, funext fun δ => (pick_none.2 fun r hr => by simp at hr).symm,
      fun _ _ _ a => absurd a (notMem_empty _), fun _ a => absurd a List.not_mem_nil⟩
  | cons x ys ih =>
    rw [hafter_cons]
    exact step_match (ready_at hw hf hy ag) (ih ((List.suffix_cons x ys).trans hy))
theorem rep_agrees (hw : w.Ok N B ε η) (hf : Fine c (bared rule) ω xs) (hy : x :: ys <:+ xs)
    (ag : Agrees c (hafter c (bared rule) ω xs).2.L ω.1 ω.2 z') :
    rrep rule real z' ys x = hrep c (bared rule) real ω ys x :=
  reply_eq (ready_at hw hf hy ag) (match_at hw hf ((List.suffix_cons x ys).trans hy) ag)
theorem agrees_twin (hf : Fine c rule ω xs) :
    Agrees c (hafter c rule ω xs).2.L ω.1 ω.2 (proj (twin c rule xs ω)) := agrees_swap hf.1
theorem twin_injOn (hw : w.Ok N B ε η) :
    Set.InjOn (twin (Y := Y) c (bared rule) xs) {ω | Fine c (bared rule) ω xs} := fun ω hf ω' hf' e => by
  have ag := agrees_twin hf
  have ag' := agrees_twin hf'
  rw [← e] at ag'
  generalize proj (twin c (bared rule) xs ω) = z' at ag ag'
  have hR : ∀ ys, ys <:+ xs → (hafter c (bared rule) ω ys).2.R = (hafter c (bared rule) ω' ys).2.R := fun ys hy =>
    run_eq (h := z'.hash) (h' := z'.hash) (ag.hash ▸ tame_after hw) (ag'.hash ▸ tame_after hw) fun π =>
      ((match_at hw hf hy ag).mem π).symm.trans ((match_at hw hf' hy ag').mem π)
  have hL : ∀ ys, ys <:+ xs → ∀ t, Low t →
      (t ∈ (hafter c (bared rule) ω ys).2.L ↔ t ∈ (hafter c (bared rule) ω' ys).2.L) := fun ys hy t ht => by
    induction ys with
    | nil => rw [hafter_nil, hafter_nil]
    | cons x ys ih =>
      have e1 := hR _ hy
      rw [hafter_cons, hafter_cons, hstep, hstep] at e1 ⊢
      refine (low_note ht).trans ((or_congr (ih ((List.suffix_cons x ys).trans hy)) ?_).trans (low_note ht).symm)
      rw [layer_eq e1 ((rep_agrees (real := true) hw hf hy ag).symm.trans (rep_agrees (real := true) hw hf' hy ag'))]
  exact (swap_swap (c := c) hf.1).symm.trans ((congrArg (swap c _) e).trans
    ((swap_congr (hL xs List.suffix_rfl)).trans (swap_swap hf'.1)))
end Seed.Session.Real
