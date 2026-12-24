import MoulinCores.Proof.Engine.KeyedFirst.PoolBlind
import SeedEngine.Keyed.Proof.Base
import MoulinCores.Proof.Engine.Keyed.Plan

/-! # The functionality on other hidden pools -/
noncomputable section
namespace MoulinCores.Run.Unseen
open Common Finset Function Classical SeedEngine SeedEngine.Setting Run.Frame Common.Prog
open Run.Keyed (Below passed)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {X : F.Rules C C'} (π : F.Dg → F.Pool)
/-- The state with the pools `π` in the hidden streams. -/
abbrev setPool (f : (F.setting C C').Func) : (F.setting C C').Func := { f with hid := fun g => withPool (f.hid g) (π g) }
variable (X) in
/-- Records hold the programs of requests. -/
def Good (f : (F.setting C C').Func) : Prop := ∀ rid B, f.records rid = some B → ∃ o : F.Order, B.req = o.request (X.layout o)
theorem Good.ignores {f} (h : Good X f) {rid B} (e : f.records rid = some B) : Ignores (Pooled F C C') B.req.prog := by
  obtain ⟨o, q⟩ := h rid B e
  rw [q]; exact Unseen.ignores
theorem streams_pooled (f : (F.setting C C').Func) (P rid U) : Pooled F C C' (f.streams P rid U) ((setPool π f).streams P rid U) := by
  unfold Func.streams pick
  split_ifs
  · exact ⟨_, rfl⟩
  · cases f.known
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
/-- A late or early read. -/
def isPeek : (F.setting C C').Both → Bool | .inl (.peek ..) => true | _ => false
variable (X) in
/-- The functionality as code on its hash. -/
def code : (x : (F.setting C C').Both) → (F.setting C C').Func → Prog (F.setting C C').Hash (Hash.Ans _) (Both.Ans _ x × (F.setting C C').Func)
  | .inl c => user X.profile c | .inr c => adversary X.matching c
theorem commute {u} (h : Good X u) (x) (hx : isPeek x = false) : code X x (setPool π u) = (fun z => (z.1, setPool π z.2)) <$> code X x u := by
  have hp (P rid) := streams_pooled π u P rid
  rcases x with (⟨k, l, v, y⟩ | i | ⟨i, x, v⟩ | ⟨i, n, y⟩ | ⟨i, n⟩ | ⟨i, n, l⟩) |
    (z | k | _ | ⟨i, n⟩ | ⟨rid, e⟩ | ⟨rid, s⟩ | ⟨i, n, e, o⟩ | rid | ⟨i, n, o⟩) <;> simp only [code, user, adversary]
  · rfl
  · split_ifs
    exacts [by rw [Functor.map_map], rfl]
  · split
    · rfl
    split_ifs
    · rw [_root_.map_bind]
      refine congrArg _ (funext fun rid => ?_)
      split_ifs <;> rfl
    · rfl
  · rfl
  · rfl
  · cases hx
  · rw [Functor.map_map]
  · rfl
  · rfl
  · rw [map_pure]
    repeat' split
    all_goals rfl
  · rw [map_pure]
    repeat' split
    all_goals rfl
  · rw [map_pure]
    refine congrArg (fun a => pure (a, setPool π u)) (funext fun y => ?_)
    dsimp only
    split
    · next r e =>
      split_ifs with c
      · exact (record_truth (hp _ _) (h.ignores e) _ _ _).symm
      · rfl
    · rfl
  · repeat' split
    any_goals rfl
    next r e _ _ _ _ =>
      rw [Functor.map_map]
      simp only [← record_enter (hp _ _) (h.ignores e)]
      rfl
  · rw [map_pure]
    split
    · next r e => rw [if_neg fun c => c.1 (h.ignores e).sealed, if_neg fun c => c.1 (h.ignores e).sealed]
    · rfl
  · rw [map_pure]
    split
    · split
      · next r e =>
        split
        · simp only [← record_allows (hp _ _) (h.ignores e), ← record_outputs (hp _ _) (h.ignores e), ← record_result (hp _ _) (h.ignores e)]
          split_ifs <;> rfl
        · rfl
      · rfl
    all_goals rfl
theorem Good.note {u : (F.setting C C').Func} (h : Good X u) {rid B B'} (e : u.records rid = some B) {u' : (F.setting C C').Func}
    (r : u'.records = update u.records rid (some B')) (q : B'.req = B.req) : Good X u' := fun g y z => by
  rw [r] at z
  by_cases a : g = rid
  · subst a; rw [update_self] at z; cases z; exact q ▸ h _ _ e
  · exact h g y ((update_of_ne a ..).symm.trans z)
theorem keeps {u} (h : Good X u) (x) : Leaves (fun z => Good X z.2) (code X x u) := by
  have all {α : Type} (y : Prog (F.setting C C').Hash (Hash.Ans _) α) (g : α → Both.Ans _ x × (F.setting C C').Func) (e : ∀ a, Good X (g a).2) :
      Leaves (fun z => Good X z.2) (g <$> y) := SeedEngine.Keyed.Proof.Ends.map y e
  rcases x with (⟨k, l, v, y⟩ | i | ⟨i, x, w⟩ | ⟨i, n, y⟩ | ⟨i, n⟩ | ⟨i, n, l⟩) |
    (z | k | _ | ⟨i, n⟩ | ⟨rid, e⟩ | ⟨rid, s⟩ | ⟨i, n, e, o⟩ | rid | ⟨i, n, o⟩) <;> simp only [code, user, adversary]
  any_goals exact h
  · split_ifs
    exacts [all _ _ fun _ => h, h]
  · split
    · exact h
    next y hy =>
    split_ifs
    swap
    · exact h
    refine fun rid => ?_
    show Good X _
    split_ifs
    swap
    · exact h
    intro g B z
    simp only [Func.note] at z
    by_cases a : g = rid
    · subst a
      rw [update_self] at z
      cases z
      rcases e : u.records g with _ | r
      · rcases x with o | x
        · change ite _ _ _ = _ at hy
          split_ifs at hy
          exact ⟨o, (Option.some.inj hy).symm⟩
        · cases hy
      · exact h g r e
    · exact h g B ((update_of_ne a ..).symm.trans z)
  · exact all _ _ fun _ => h
  · show Good X _
    repeat' split
    all_goals exact h
  · show Good X _
    split
    · next r e => split_ifs; exacts [h.note e rfl rfl, h]
    · exact h
  · repeat' split
    any_goals exact h
    next r e _ _ _ _ => exact all _ _ fun _ => h.note e rfl rfl
  · show Good X _
    split
    · next r e => split_ifs; exacts [h.note e rfl rfl, h]
    · exact h
  · show Good X _
    split
    · split
      · next r e =>
        repeat' split
        any_goals exact h
        all_goals exact h.note e rfl rfl
      · exact h
    all_goals exact h

/-- The same, with the oracle. -/
abbrev setBelow (u : Below X) : Below X := (setPool π u.1, u.2)
theorem answer_eq : (func X.profile X.matching).answer = under (F.setting C C').oracle.answer (code X) := by
  unfold func; dsimp only; congr 1; funext x; rcases x with x | x <;> rfl
theorem answer_pool {u : Below X} (h : Good X u.1) (x) (hx : isPeek x = false) :
    (func X.profile X.matching).answer x (setBelow π u) = ((func X.profile X.matching).answer x u).map fun r => (r.1, setBelow π r.2) := by
  rw [answer_eq]
  simp only [under]
  rw [commute π h x hx, lawWith_map, PMF.map_comp]
  refine Eq.symm ((PMF.map_comp _ _ _).trans ?_)
  rfl
theorem answer_good {u : Below X} (h : Good X u.1) (x) : ∀ r ∈ ((func X.profile X.matching).answer x u).support, Good X r.2.1 := fun r hr => by
  rw [answer_eq] at hr
  obtain ⟨y, a, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact lawWith_leaves (keeps h x) _ _ a
/-- **A call that is no read runs alike on other pools.** -/
theorem passed_pool {u : Below X} (h : Good X u.1) (x) (hx : isPeek x = false) :
    passed X x (setBelow π u) = (passed X x u).map (fun r => (r.1, setBelow π r.2)) ∧ ∀ r ∈ (passed X x u).support, Good X r.2.1 := by
  by_cases e : ∃ j n e o, x = .inr (.enter j n e o)
  · obtain ⟨j, n, e, o, rfl⟩ := e
    simp only [passed, Enters.passing, lawWith_call_seq, lawWith_call]
    refine ⟨?_, fun r hr => ?_⟩
    · rw [answer_pool π h _ rfl, PMF.bind_map, PMF.map_bind]
      exact bind_congr_support _ fun r hr => answer_pool π (answer_good h _ r hr) _ rfl
    · obtain ⟨y, a, b⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      exact answer_good (answer_good h _ y a) _ r b
  · have : Enters.passing (fun _ => ()) x = call x := by
      rcases x with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> first | rfl | exact absurd ⟨_, _, _, _, rfl⟩ e
    simp only [passed, this, lawWith_call]
    exact ⟨answer_pool π h x hx, answer_good h x⟩
/-- **The late read after a pass.** -/
theorem passed_peek {u : Below X} {j m k rid b} {o : F.Order} (hk : u.1.known = some k) (hw : u.1.went j m = some (o.program' (X.layout o), rid))
    (hb : u.1.records rid = some b) (hf : b.first.isSome) : passed X (.inl (.peek j m true)) (setBelow π u) = .pure (some fun U =>
      if j ∈ U.1 then none else some (if U = C' then π rid else (k (o.program' (X.layout o)) rid U).1.pool), setBelow π u) := by
  rw [passed, show Enters.passing (fun _ => ()) (.inl (.peek j m true) : (F.setting C C').Both) = call _ from rfl, lawWith_call, answer_eq, under]
  simp only [code, user, hw, Option.bind_some, if_true, if_pos (show ∃ B, u.1.records rid = some B ∧ B.first.isSome from ⟨b, hb, hf⟩), lawWith_pure,
    PMF.pure_map]
  congr 3
  funext U
  show Option.map _ (Program.held j _ U) = _
  simp only [Program.held, Func.streams, pick, plus_eq, hk, Option.getD_some]
  split_ifs <;> rfl
/-- **The hidden pools are uniform, and apart from the rest.** -/
theorem mean_start (φ : Below X → ℝ≥0∞) : mean (func X.profile X.matching).start φ =
    mean (unif (F.Dg → F.Pool)) fun π => mean (func X.profile X.matching).start fun u => φ (setBelow π u) := by
  let e (z : (F.Dg → F.Pool) × (F.Dg → F.Sources × F.Values)) : (F.Dg → F.Pool) × (F.Dg → F.Sources × F.Values) :=
    (fun g => (z.2 g).1.pool, fun g => withPool (z.2 g) (z.1 g))
  have he : Involutive e := fun _ => rfl
  have := fun ψ : (F.Dg → F.Sources × F.Values) → ℝ≥0∞ => mean_unif_equiv he.toPerm fun x => ψ x.2
  simp only [mean_unif_prod, mean_const] at this
  refine ((mean_bind _ _ _).trans (this _).symm).trans (congrArg _ (funext fun π => ?_))
  refine .trans (congrArg _ (funext fun t => ?_)) (mean_bind _ _ _).symm
  refine (mean_map _ _ _).trans (Eq.symm ((mean_map _ _ _).trans ?_))
  rfl
theorem good_start {u : Below X} (hu : u ∈ (func X.profile X.matching).start.support) : Good X u.1 := by
  obtain ⟨g, -, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
  obtain ⟨T, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
  exact nofun

end MoulinCores.Run.Unseen
