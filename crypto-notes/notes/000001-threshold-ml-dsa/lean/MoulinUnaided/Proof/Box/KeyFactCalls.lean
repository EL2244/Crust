import MoulinUnaided.Proof.Box.EndLeaves
import MoulinUnaided.Proof.Box.KeyFact
open Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (O : Table)

def View.Fools (V : View G) (d1 : Vec 5 Fp) (a : Mv Fp) : Prop := let γ := V.ghost O; let dq := shifted a.1 d1
  ∃ s1 : Vec 5 ℤ, size s1 ≤ 15 ∧ (fun i => (s1 i : Fp)) = γ.1 + d1 ∧
    ¬ OnCurve V.u.home (modq s1 - modq V.s.1) (fun j => (V.held j).2.1 + modq dq) ∧
    OnCurve V.u.home (fun l => (((weighed (V.g O) (γ.1 + d1) l + γ.2.1 l - a.2 l).valMinAbs - weigh (V.g O) dq l : ℤ) : Fq))
      fun j => listed (V.g O) (V.held j).2
def Book.Fooling (B : Book G) : Call G → Prop
  | .net r j (.sums d _ a) => ∃ u ∈ B.s.runs[r]?, lead u.parties = some j ∧ match (B.s.place r j).stage with
    | .made .. => (B.view r u).Fools O 0 a
    | .resharing .. => (B.view r u).Fools O d.v.s.1 a
    | _ => False
  | _ => False
def Book.ghost (B : Book G) (r : ℕ) : Option Ghost := B.s.runs[r]?.map fun u => (B.view r u).ghost O
def Log.next (l : Log) (B : Book G) (x : Call G) (B' : Book G) : Log :=
  ⟨if (B.s.named x).isSome then update l.ghost B.s.runs.length (B'.ghost O B.s.runs.length) else l.ghost,
    l.fooled ∨ B.Fooling O x⟩

variable {O} {B : Book G} {l : Log} {r : ℕ} {j : Party G} {u : Run G}
theorem View.safe {V : View G} {a} (h : InRange V.s) (n : ¬ V.Fools O V.t.d.v.s.1 a) : V.Safe O a := fun c =>
  by_contra fun s => n ⟨V.s.1, h.1.trans (by norm_num), (sub_add_cancel _ _).symm, by rwa [sub_self], c.congr (funext fun l => by
    simp only [View.ghost, View.aim, View.dq, sub_add_cancel, Pi.sub_apply, add_sub_cancel]) fun _ _ => rfl⟩

section
variable {s : State G} {P : State G → Prop}
theorem Yields.onRun {f : Run G → X (Option (Msg × State G))} (h : P s)
    (hf : ∀ u, s.runs[r]? = some u → Yields (fun o => ∀ z ∈ o, P z.2) (f u)) : Yields (fun o => P o.2) (s.inRun r f) := by
  refine .map (Yields.mono (P := fun o => ∀ z ∈ o, P z.2) ?_ fun o y => ?_)
  · cases e : s.runs[r]? with
    | none => exact .pure nofun
    | some u => exact hf u e
  · cases o with
    | none => exact h
    | some z => exact y z rfl
theorem Yields.onWave {c : ℕ} {f : Run G → Request G → X (Option (Msg × State G))} (h : P s)
    (hf : ∀ u, ∀ a ∈ s.requests, Yields (fun o => ∀ z ∈ o, P z.2) (f u a)) : Yields (fun o => P o.2) (s.inRequest c f) := by
  unfold State.inRequest
  cases e : s.requests[c]? with
  | none => exact .pure h
  | some a => exact .onRun h fun u _ => hf u a (List.mem_of_getElem? e)
end
variable (M : B.Mine O l)
include M
theorem Book.Mine.wave (c b) : (B.set (B.s.request c b)).Mine O l := M.quiet rfl rfl rfl rfl (fun _ => id) rfl rfl rfl fun _ => .inl
theorem Book.Mine.unpad (c) : Yields (fun o => (B.set o.2).Mine O l) (answer (.unpad c) B.s) := by
  refine .onWave (P := fun s => (B.set s).Mine O l) M fun u a _ => .pure ?_
  unfold State.unpad
  split
  any_goals split_ifs
  any_goals exact on_some (M.wave ..)
  all_goals nofun
theorem Book.Mine.turn (started : ∀ a ∈ B.s.requests, ∃ P key, B.s.runs[a.run]? = some (.batch P key)) (c x) :
    Yields (fun o => (B.set o.2).Mine O l) (answer (.turn c x) B.s) := by
  refine .onWave (P := fun s => (B.set s).Mine O l) M fun u a ha => ?_
  have padded (b : Request G) (e : b.run = a.run) : ∀ z ∈ B.s.padded c b, (B.set z.2).Mine O l :=
    on_some (M.quiet rfl rfl rfl rfl (fun _ => id) rfl rfl rfl fun _ h =>
      (List.mem_cons.1 h).elim (fun h => .inr (by subst h; exact e ▸ started a ha)) .inl)
  unfold State.turn
  dsimp only
  split
  · refine .any fun _ => .pure ?_
    split_ifs
    · exact on_some (M.wave ..)
    · exact padded _ rfl
  · exact .pure (padded _ rfl)
  · exact .pure (on_some (M.wave ..))
  · exact .pure nofun

theorem Book.Mine.start {s : State G} {first st} (runs : s.runs = B.s.runs) (member : s.place = B.s.place)
    (tags : s.tags = B.s.tags) (recs : s.stored = B.s.stored) (reports : s.reports = B.s.reports) (coins : s.tosses = B.s.tosses)
    (held : ∀ r ≠ B.s.runs.length, s.held r = B.s.held r) (made : ∀ of < s.made, of < B.s.made ∨ ∃ ρ x, u = .keygen of ρ x)
    (fair : ∀ r ∈ s.fair, r ∈ B.s.fair ∨ r = B.s.runs.length ∧ (B.s.Hides ∨ ((B.set s).view r u).Curved))
    (ghost : u.Keying → l.ghost B.s.runs.length = some (((B.set s).view B.s.runs.length u).ghost O))
    (fine : ∀ j, ((st j).Old → j ∈ u.parties) ∧ ∀ (V : View G) x y, V.Staged O x y j [] (st j)) :
    (B.set (s.start u first st).2).Mine O l := by
  have lt {r u'} (e : B.s.runs[r]? = some u') : r < B.s.runs.length := (List.getElem?_eq_some_iff.1 e).1
  have new : (B.set (s.start u first st).2).s.runs[B.s.runs.length]? = some u := by simp [State.start, runs]
  have split {r u'} (e : (B.set (s.start u first st).2).s.runs[r]? = some u') :
      B.s.runs[r]? = some u' ∨ r = B.s.runs.length ∧ u' = u := by
    simp only [State.start, runs] at e
    rcases lt_trichotomy r B.s.runs.length with h | rfl | h
    · exact .inl ((List.getElem?_append_left h).symm.trans e)
    · exact .inr ⟨rfl, by simpa using e.symm⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at e; cases e
  refine M.next (fun r u' e => ⟨?_, ?_, rfl⟩) (coins ▸ fun _ => id) (recs ▸ fun _ => id) id
    (fun of h => (made of h).imp_right fun ⟨ρ, x, e⟩ => ⟨ρ, x, e ▸ List.mem_of_getElem? new⟩)
    (fun r u' e => (split e).imp_right fun ⟨a, b⟩ => by subst a b; exact ghost)
    (fun r h => (fair r h).imp_right fun ⟨a, b⟩ => ⟨u, a ▸ new, b.imp_left (·.mono (coins ▸ fun _ => id))⟩)
    (fun r u' e j => (split e).imp (fun e => ⟨e, ?_⟩) fun ⟨a, b⟩ => ?_) (fun _ h => .inl (tags ▸ h))
    (fun _ h => .inl (reports ▸ h)) fun _ h => .inl (recs ▸ h)
  · simp only [State.start, runs, List.getElem?_append_left (lt e)]; exact e
  · exact congrArg (View.mk r u' _ _) (held r (lt e).ne)
  · simp only [State.start, runs, member, update_of_ne (lt e).ne]
  · subst a b
    simp only [State.start, runs, update_self]
    split_ifs
    · exact ⟨fun _ _ => nofun, False.elim, trivial⟩
    · exact ⟨fun _ _ => nofun, (fine j).1, (fine j).2 ..⟩
omit M
theorem fair_curved {s : State G} {N : Named G} {α P c} {deal : α → Dealt G (Sh G)} {o : α}
    (out : N.x.out c = some o) (fits : N.Fits P c deal N.x) (one : N.OneCurve (deal o).Y)
    (y : N.x.True P c → (deal o).Y = said N.g ((deal o).holds P N.off none)) (f : s.Fair N ((deal o).holds P N.off)) :
    s.Hides ∨ OnCurve N.ρ (fun p => (deal o).holds P N.off none (.inl p)) fun j p => (deal o).holds P N.off (some j) (.inl p) := by
  obtain ⟨t, _, e, say⟩ := fits
  cases out.symm.trans e
  exact f.curve say (y t ▸ one)
theorem mem_kept {p : Prop} [Decidable p] {n : ℕ} {L : List ℕ} (h : r ∈ if p then n :: L else L) : r ∈ L ∨ r = n ∧ p := by
  split_ifs at h with t
  · exact (List.mem_cons.1 h).symm.imp_right (⟨·, t⟩)
  · exact .inl h
theorem Log.next_old {B' : Book G} {x} (e : B.s.runs[r]? = some u) : (l.next O B x B').ghost r = l.ghost r := by
  unfold Log.next
  split_ifs
  · exact update_of_ne (List.getElem?_eq_some_iff.1 e).1.ne _ _
  · rfl
theorem Log.next_new {B' : Book G} {x} (h : (B.s.named x).isSome) (e : B'.s.runs[B.s.runs.length]? = some u) :
    (l.next O B x B').ghost B.s.runs.length = some ((B'.view B.s.runs.length u).ghost O) := by
  simp only [Log.next, h, if_true, update_self, Book.ghost, e, Option.map_some]
end MoulinUnaided.Box
