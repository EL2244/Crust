import Refine.Nilas.Proof.Game.Late
import Refine.Nilas.Proof.Game.Plain
/-! # From the eager relay to the host that reads a table -/
noncomputable section
namespace Refine.Nilas.Code
open Common Rust nilas Classical Function
open scoped ENNReal
variable {Y : Setting}

def NoteE.late (e : NoteE) (sh : Option Shown) : Note :=
  ⟨e.p, e.stage, e.made, e.held, e.share.1, fun n => (e.nonces n).map (·.1), e.spent, sh⟩
def NotesE.late (t : NotesE) (sh : ℕ → Option Shown) : Notes :=
  ⟨t.corrupt, fun ℓ => (t.runs ℓ).map (·.late (sh ℓ)), t.next, t.coins⟩
def NotesE.tab (t : NotesE) : Tab := fun z => (t.runs z.1).bind fun e => z.2.elim (some e.share.2) fun n => (e.nonces n).map (·.2)
def Tidy (t : NotesE) : Prop := (∀ ℓ, t.next ≤ ℓ → t.runs ℓ = none) ∧ ∀ ℓ e n, t.runs ℓ = some e → e.made ≤ n → e.nonces n = none
def Plainly : Move Y → Prop | .offer .. => False | .commit _ => False | .corrupt _ => False | _ => True
variable (sh : ℕ → Option Shown) (t : NotesE)
theorem late_update (ℓ : ℕ) (e : NoteE) : NotesE.late { t with runs := update t.runs ℓ (some e) } sh =
    { t.late sh with runs := update (t.late sh).runs ℓ (some (e.late (sh ℓ))) } := by
  simp only [NotesE.late]
  congr 1; funext j
  by_cases c : j = ℓ
  · subst c; simp only [update_self, Option.map_some]
  · simp only [update_of_ne c]
abbrev lift {α : Type} (p : Below Y (α × NotesE)) : Below Y (α × Notes) := (fun r => (r.1, r.2.late sh)) <$> p
theorem lift_note (ℓ : ℕ) {fits fits'} {f : Note → Below Y _} {f' : NoteE → Below Y _} (h : ∀ e, fits (e.late (sh ℓ)) ↔ fits' e)
    (k : ∀ e, f (e.late (sh ℓ)) = lift sh (f' e)) : onNote ℓ (t.late sh) fits f = lift sh (onNoteE ℓ t fits' f') := by
  simp only [onNote, onNoteE, NotesE.late]
  cases t.runs ℓ with
  | none => rfl
  | some e =>
    simp only [Option.map_some, h]
    by_cases c : e.p ∉ t.corrupt ∧ fits' e
    · rw [if_pos c, if_pos (show (e.late (sh ℓ)).p ∉ t.corrupt ∧ _ from c)]; exact k e
    · rw [if_neg c, if_neg (show ¬ ((e.late (sh ℓ)).p ∉ t.corrupt ∧ _) from c)]; rfl
theorem lift_refuse (ℓ k) (no : NoteE) : refuse (Y := Y) ℓ (t.late sh) k (no.late (sh ℓ)) = lift sh (refuseE ℓ t k no) :=
  congrArg (fun u => Prog.ret (_, u)) (late_update sh t ℓ no).symm
theorem lift_pass (ℓ) {α : Type} (x : Nilas.Move Y.P Y.I) (k : x.Reply → Below Y (Except Nilas.Abort α)) (hk : ∀ r, ∃ v, k r = pure v)
    (enc) (yes : NoteE) (no : Nilas.Abort → NoteE) : pass ℓ (t.late sh) (.ask x k) enc (yes.late (sh ℓ)) (fun e => (no e).late (sh ℓ)) =
      lift sh (passE ℓ t (.ask x k) enc yes no) := by
  refine congrArg (Prog.ask x) (funext fun r => ?_)
  obtain ⟨v, e⟩ := hk r
  dsimp only
  rw [e]
  cases v with
  | error k => exact lift_refuse sh t ℓ _ (no k)
  | ok v => exact congrArg (fun u => Prog.ret (some (Aeneas.Std.core.result.Result.Ok (enc v)), u)) (late_update sh t ℓ yes).symm
theorem relay_plain {x : Move Y} (hx : Plainly x) : relay x (t.late sh) = lift sh (early x t) := by
  cases x with
  | point x => rfl
  | offer => exact hx.elim
  | commit => exact hx.elim
  | corrupt => exact hx.elim
  | «open» ℓ r τ =>
    refine lift_note sh t ℓ (fun _ => Iff.rfl) fun e => ?_
    dsimp only
    rcases termsOf (bytes r.val) with _ | ⟨τ', n⟩
    · exact lift_refuse sh t ℓ _ { e with stage := 3 }
    dsimp only
    split_ifs
    · exact lift_refuse sh t ℓ _ { e with stage := 3 }
    rcases openOf Y.T ((bytes r.val).drop n) with _ | ⟨S, ds, salt, sum⟩
    · exact lift_refuse sh t ℓ _ { e with stage := 3 }
    exact lift_pass sh t ℓ _ _ (fun _ => ⟨_, rfl⟩) _ { e with stage := 1 } fun _ => { e with stage := 3 }
  | finish ℓ r =>
    refine lift_note sh t ℓ (fun _ => Iff.rfl) fun e => ?_
    rcases openingsOf Y.T (bytes r.val) with _ | ops
    · exact lift_refuse sh t ℓ _ { e with stage := 3 }
    refine congrArg (Prog.ask _) (funext fun v => ?_)
    rcases v with k | v
    · exact lift_refuse sh t ℓ _ { e with stage := if k = .identity then 2 else 3 }
    · exact congrArg (fun u => Prog.ret (_, u)) (late_update sh (t.signed e.p v).2 ℓ { e with stage := 2 }).symm
  | reveal ℓ n r c M =>
    refine lift_note sh t ℓ (fun _ => Iff.rfl) fun e => ?_
    dsimp only
    rcases revealOf Y.T Y.row.b (bytes r.val) with _ | ⟨salt, ds, sum, c', M'⟩
    · exact lift_refuse sh t ℓ _ { e with held := update e.held n none }
    dsimp only
    split_ifs
    · exact lift_refuse sh t ℓ _ { e with held := update e.held n none }
    exact lift_pass sh t ℓ _ _ (fun _ => ⟨_, rfl⟩) _ { e with held := update e.held n (some true) }
      fun _ => { e with held := update e.held n none }
  | answer ℓ n r =>
    refine lift_note sh t ℓ (fun _ => Iff.rfl) fun e => ?_
    dsimp only
    rcases openingsOf Y.T (bytes r.val) with _ | ops
    · exact lift_refuse sh t ℓ _ { e with held := update e.held n none }
    refine Eq.trans ?_ (lift_pass sh t ℓ (.answer ℓ n ops) _ (fun _ => ⟨_, rfl⟩) _
      { e with held := update e.held n none, spent := n :: e.spent } fun k => if k = .opening ∨ k = .budget then
        { e with held := update e.held n none, spent := n :: e.spent } else { e with held := update e.held n none })
    exact congrArg (pass ℓ _ _ _ _) (funext fun k => by split_ifs <;> rfl)
  | other p c M => exact congrArg (Prog.ask _) (funext fun v => by cases v <;> rfl)

variable {t}
theorem tidy_update (d : Tidy t) {ℓ y} (y' : NoteE) (e : t.runs ℓ = some y) (k : ∀ n, y'.made ≤ n → y'.nonces n = none) (c) :
    Tidy { t with runs := update t.runs ℓ (some y'), coins := c } := by
  refine ⟨fun j hj => ?_, fun j z n hz => ?_⟩
  · have : j ≠ ℓ := by rintro rfl; cases (d.1 j hj).symm.trans e
    exact (update_of_ne this ..).trans (d.1 j hj)
  · by_cases a : j = ℓ
    · subst a; cases (update_self ..).symm.trans hz; exact k n
    · exact d.2 j z n ((update_of_ne a ..).symm.trans hz)
theorem tab_update {ℓ y} (y' : NoteE) (e : t.runs ℓ = some y) (k : y'.share = y.share ∧ y'.nonces = y.nonces) (c) :
    NotesE.tab { t with runs := update t.runs ℓ (some y'), coins := c } = t.tab := by
  funext ⟨j, i⟩
  by_cases a : j = ℓ
  · subst a; simp only [NotesE.tab, update_self, e, Option.bind_some, k.1, k.2]
  · simp only [NotesE.tab, update_of_ne a]
theorem leaves_noteE {ℓ fits} {f : NoteE → Below Y (Said × NotesE)} {P : Said × NotesE → Prop} (a : P (none, t))
    (b : ∀ y, t.runs ℓ = some y → Leaves P (f y)) : Leaves P (onNoteE ℓ t fits f) := by
  unfold onNoteE; split
  · next y e => split; exacts [b y e, a]
  · exact a
theorem early_tidy (d : Tidy t) (x : Move Y) : Leaves (fun r => Tidy r.2 ∧ (Plainly x → r.2.tab = t.tab)) (early x t) := by
  have up : ∀ {ℓ y} (y' : NoteE) (c) {p : Prop}, t.runs ℓ = some y → y'.share = y.share ∧ y'.nonces = y.nonces ∧ y'.made = y.made →
      Tidy { t with runs := update t.runs ℓ (some y'), coins := c } ∧
        (p → NotesE.tab { t with runs := update t.runs ℓ (some y'), coins := c } = t.tab) := fun {ℓ y} y' c _ e k =>
    ⟨tidy_update d y' e (fun n hn => by rw [k.2.1]; exact d.2 ℓ y n e (k.2.2 ▸ hn)) c, fun _ => tab_update y' e ⟨k.1, k.2.1⟩ c⟩
  cases x with
  | point x => exact fun _ => ⟨d, fun _ => rfl⟩
  | offer p l i =>
    simp only [early]; split
    swap; · exact ⟨d, fun _ => rfl⟩
    refine fun _ _ r => ?_
    cases r; · exact ⟨d, fun _ => rfl⟩
    refine ⟨⟨fun j hj => (update_of_ne (Nat.ne_of_gt hj) ..).trans (d.1 j (Nat.le_of_succ_le hj)), fun j z n hz => ?_⟩, False.elim⟩
    by_cases a : j = t.next
    · subst a; cases (update_self ..).symm.trans hz; exact fun _ => rfl
    · exact d.2 j z n ((update_of_ne a ..).symm.trans hz)
  | «open» ℓ r τ =>
    refine leaves_noteE ⟨d, fun _ => rfl⟩ fun y e => ?_
    dsimp only; split; · exact up _ _ e (by exact ⟨rfl, rfl, rfl⟩)
    split; · exact up _ _ e (by exact ⟨rfl, rfl, rfl⟩)
    split; · exact up _ _ e (by exact ⟨rfl, rfl, rfl⟩)
    exact fun r => by cases r <;> exact up _ _ e (by exact ⟨rfl, rfl, rfl⟩)
  | commit ℓ =>
    refine leaves_noteE ⟨d, fun _ => rfl⟩ fun y e _ _ r => ?_
    cases r; · exact up _ _ e (by exact ⟨rfl, rfl, rfl⟩)
    exact ⟨tidy_update d _ e (fun n hn => (update_of_ne (Nat.ne_of_gt hn) ..).trans (d.2 ℓ y n e (Nat.le_of_succ_le hn))) _, False.elim⟩
  | finish ℓ r =>
    refine leaves_noteE ⟨d, fun _ => rfl⟩ fun y e => ?_
    split; · exact up _ _ e (by exact ⟨rfl, rfl, rfl⟩)
    exact fun r => by cases r <;> exact up _ _ e (by exact ⟨rfl, rfl, rfl⟩)
  | reveal ℓ n r c M =>
    refine leaves_noteE ⟨d, fun _ => rfl⟩ fun y e => ?_
    dsimp only; split; · exact up _ _ e (by exact ⟨rfl, rfl, rfl⟩)
    split; · exact up _ _ e (by exact ⟨rfl, rfl, rfl⟩)
    exact fun r => by cases r <;> exact up _ _ e (by exact ⟨rfl, rfl, rfl⟩)
  | answer ℓ n r =>
    refine leaves_noteE ⟨d, fun _ => rfl⟩ fun y e => ?_
    dsimp only; split; · exact up _ _ e (by exact ⟨rfl, rfl, rfl⟩)
    exact fun r => by cases r; exacts [up _ _ e (by dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩), up _ _ e (by exact ⟨rfl, rfl, rfl⟩)]
  | other p c M => exact fun r => by cases r <;> exact ⟨d, fun _ => rfl⟩
  | corrupt p => exact fun r => by cases r <;> exact ⟨d, fun _ => rfl⟩

variable {σ : Type} (h : (x : Nilas.Move Y.P Y.I) → σ → PMF (x.Reply × σ))
theorem lawWith_map' {Q σ α β : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (f : α → β) (p : Prog Q R α) (s : σ) :
    lawWith h (f <$> p) s = (lawWith h p s).map fun r => (f r.1, r.2) := lawWith_bind h p _ s
/-- **The eager relay is the host that reads each lot when it is made.** -/
theorem early_twin {x : Move Y} (hx : ∀ p, x ≠ .corrupt p) (d : Tidy t) (hs : sh t.next = none) (s : σ) :
    earlyStep h x (t.late sh, t.tab, s) = (lawWith h (early x t) s).map fun r => (r.1.1, r.1.2.late sh, r.1.2.tab, r.2) := by
  rw [earlyStep, readStep_other h hx, lateStep]
  by_cases c : Plainly x
  · have e : ∀ r, newSpot x (t.late sh) r = none := by cases x <;> first | exact fun _ => rfl | exact c.elim
    simp only [e, Option.elim_none, PMF.bind_pure, relay_plain sh t c, lawWith_map', PMF.map_comp]
    refine Common.bind_congr_support _ fun r hr => congrArg PMF.pure ?_
    dsimp only [comp]
    rw [(lawWith_leaves h (early_tidy d x) s r hr).2 c]
  refine ext_mean fun φ => ?_
  have seq : ∀ {Q α β : Type} {R : Q → Type} (p : Prog Q R α) (f : α → Prog Q R β), p >>= f = p.bind f := fun _ _ => rfl
  have ret : ∀ {Q α : Type} {R : Q → Type} (a : α), (pure a : Prog Q R α) = .ret a := fun _ => rfl
  cases x with
  | offer p l i =>
    simp only [relay, early]
    split_ifs
    swap; · simp only [ret, lawWith, mean_bind, mean_map, mean_pure, newSpot, Option.elim_none]
    simp only [seq, sample, ask, call, Prog.bind, lawWith, mean_bind, mean_map]
    refine mean_congr _ fun seed _ => ?_
    rw [mean_comm]
    refine mean_congr _ fun ⟨r, s'⟩ _ => ?_
    rcases r with k | v
    · simp only [ret, lawWith, mean_pure, newSpot, Option.elim_none, mean_const]
    have n : t.tab (t.next, none) = none := by simp only [NotesE.tab, d.1 _ le_rfl, Option.bind_none]
    simp only [ret, lawWith, mean_pure, newSpot, Option.elim_some, read, show (t.late sh).next = t.next from rfl, n,
      Option.elim_none, mean_map, lotLaw]
    refine mean_congr _ fun π _ => congrArg φ (Prod.ext rfl (Prod.ext ?_ (Prod.ext (funext fun ⟨j, i⟩ => ?_) rfl)))
    · simp only [NotesE.late]
      congr 1; funext j
      by_cases a : j = t.next
      · subst a; simp only [update_self, Option.map_some, NoteE.late, hs]; rfl
      · simp only [update_of_ne a]
    · by_cases a : j = t.next
      · subst a; cases i <;> simp [NotesE.tab, d.1 _ le_rfl]
      · simp [NotesE.tab, a]
  | commit ℓ =>
    simp only [relay, early, onNote, onNoteE, show (t.late sh).runs ℓ = (t.runs ℓ).map (·.late (sh ℓ)) from rfl]
    rcases e : t.runs ℓ with _ | y
    · simp only [Option.map_none, ret, lawWith, mean_bind, mean_map, mean_pure, newSpot, Option.elim_none]
    rw [Option.map_some]
    dsimp only
    by_cases a : y.p ∉ t.corrupt ∧ (y.stage = 1 ∨ y.stage = 2)
    swap
    · rw [if_neg a, if_neg (show ¬ ((y.late (sh ℓ)).p ∉ (t.late sh).corrupt ∧ ((y.late (sh ℓ)).stage = 1 ∨ (y.late (sh ℓ)).stage = 2)) from a)]
      simp only [ret, lawWith, mean_bind, mean_map, mean_pure, newSpot, Option.elim_none]
    rw [if_pos a, if_pos (show (y.late (sh ℓ)).p ∉ (t.late sh).corrupt ∧ ((y.late (sh ℓ)).stage = 1 ∨ (y.late (sh ℓ)).stage = 2) from a)]
    simp only [pass, passE, seq, sample, ask, call, Prog.bind, lawWith, mean_bind, mean_map]
    refine mean_congr _ fun seed _ => ?_
    rw [mean_comm]
    refine mean_congr _ fun ⟨r, s'⟩ _ => ?_
    rcases r with k | v
    · simp only [ret, lawWith, mean_pure, newSpot, Option.elim_none, mean_const]
      exact congrArg φ (Prod.ext rfl (Prod.ext (late_update sh t ℓ y).symm (Prod.ext (tab_update y e ⟨rfl, rfl⟩ _).symm rfl)))
    have n : t.tab (ℓ, some y.made) = none := by
      simp only [NotesE.tab, e, Option.bind_some, Option.elim_some, d.2 ℓ y _ e le_rfl, Option.map_none]
    simp only [ret, lawWith, mean_pure, newSpot, show (t.late sh).runs ℓ = (t.runs ℓ).map (·.late (sh ℓ)) from rfl, e,
      Option.map_some, Option.elim_some, read, show (y.late (sh ℓ)).made = y.made from rfl, n, Option.elim_none, mean_map, lotLaw]
    refine mean_congr _ fun π _ => congrArg φ (Prod.ext rfl (Prod.ext ?_ (Prod.ext (funext fun ⟨j, i⟩ => ?_) rfl)))
    · refine Eq.trans ?_ (late_update sh t ℓ _).symm
      simp only [NoteE.late]
      congr 4; funext j
      by_cases b : j = y.made
      · subst b; simp only [update_self, Option.map_some]
      · simp only [update_of_ne b]
    · by_cases b : j = ℓ
      · subst b
        rcases i with _ | i
        · simp [NotesE.tab, e]
        · by_cases b : i = y.made
          · subst b; simp [NotesE.tab]
          · simp [NotesE.tab, e, b]
      · simp [NotesE.tab, b]
  | corrupt p => exact absurd rfl (hx p)
  | _ => exact absurd trivial c
end Refine.Nilas.Code
