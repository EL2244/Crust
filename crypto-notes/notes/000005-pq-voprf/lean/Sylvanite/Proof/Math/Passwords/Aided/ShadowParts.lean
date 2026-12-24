import Sylvanite.Proof.Math.Passwords.Aided.ShadowCore
/-!
Bisimulations between the steps of `behind` and the functionality's steps: asking, loading, starting and shutting a
session.
-/
namespace Sylvanite.Pw.Behind
open Final.Model
open Final (Bytes Load Model Scheme Triple)
open Final.Uc hiding Call
open Sylvanite.Comp hiding pure

variable {Leak O : Type} {M : Model Bytes H} {W : World Bytes H O} [IsEmpty W.M.E]
  (S : Scheme Bytes H Leak) {X : Simulator M W Leak} (ver : Bool)

theorem ask_bis (q) (b : Back X) {f f' : Fn} {D} (e : b.f = bare f) (c : f'.corrupt = f.corrupt)
    (g : Gap f.corrupt D f.tickets f'.tickets) :
    Bis (fun o o' => ∃ τ τ', o.2.2 = tix f τ ∧ o' = ((o.1, { b with t := o.2.1, f := bare (tix f τ) }), tix f' τ') ∧
      Gap f.corrupt D τ τ') (Final.Uc.sim X q (b.t, f)) ((b.ask q).sim access f') := by
  rw [Final.Uc.sim, Back.ask, sim_map, sim_sim, e, Functor.map_map]
  refine (Bis.sim (fun (x : Fn) (y : Fn × Fn) => ∃ τ τ', x = tix f τ ∧ y = (bare (tix f τ), tix f' τ') ∧
    Gap f.corrupt D τ τ') ?_ _ ⟨_, _, rfl, rfl, g⟩).map ?_
  swap
  · rintro ⟨⟨a, t⟩, _⟩ ⟨_, _⟩ ⟨⟨⟩, τ, τ', ⟨⟩, ⟨⟩, y⟩
    exact ⟨τ, τ', rfl, rfl, y⟩
  rintro ((e | q | p) | ⟨i, t, x⟩) _ _ ⟨τ, τ', rfl, rfl, y⟩
  · exact isEmptyElim e
  · simp only [access, Back.allow, Back.outer, sim_map, sim_ask, Functor.map_map]
    exact Bis.both _ fun _ => ⟨rfl, _, _, rfl, rfl, y⟩
  · have l : (bare (tix f τ)).locked p ↔ (tix f τ).locked p := by rcases p with ⟨_ | _, _⟩ <;> rfl
    have l' : (tix f' τ').locked p ↔ (tix f τ).locked p := by rcases p with ⟨_ | _, _⟩ <;> simp only [Fn.locked, c]
    by_cases k : (tix f τ).locked p
    · simp only [access, Back.allow, l, k, if_true]
      exact .pure ⟨rfl, _, _, rfl, rfl, y⟩
    · simp only [access, Back.allow, Back.outer, l, l', k, if_false, sim_map, sim_ask, Functor.map_map]
      exact Bis.both _ fun _ => ⟨rfl, _, _, rfl, rfl, y⟩
  · simp only [access, Back.allow, bare_spend]
    cases k : (tix f τ).spend i t 1 with
    | none => exact .pure ⟨rfl, _, _, rfl, rfl, y⟩
    | some u =>
      obtain ⟨υ, υ', rfl, z, w⟩ := Gap.spend (f := tix f τ) (f' := tix f' τ') c y k
      simp only [Option.map_some, Back.outer, sim_map, sim_ask, access, z, Functor.map_map]
      exact Bis.both _ fun _ => ⟨rfl, _, _, rfl, rfl, w⟩

variable {T : Tab ℕ Tagged ℕ} {b : Back X} {f f' : Fn} {xs ks js} (e : b.f = bare f) (c : Core S.reqId T xs ks js f f')
include e c

theorem ask_core (q) : Bis (fun o o' => ∃ τ τ', o.2.2 = tix f τ ∧
      o' = ((o.1, { b with t := o.2.1, f := bare (tix f τ) }), tix f' τ') ∧ Core S.reqId T xs ks js (tix f τ) (tix f' τ'))
    (Final.Uc.sim X q (b.t, f)) ((b.ask q).sim access f') :=
  (ask_bis q b e c.corrupt c.gap).mono fun _ _ ⟨τ, τ', x, y, z⟩ => ⟨τ, τ', x, y, c.tickets z⟩

theorem load_bis (ld) : Bis (fun o o' => ∃ τ τ',
      let g := { tix f τ with held := f.held ++ [o.1.2], named := naming ld o.1.2 ++ f.named }
      (∀ x ∈ o.1.2, (f.wanted ld).all (· = x)) ∧ o.2.2 = g ∧
      o' = ((o.1, { b with t := o.2.1, log := o.1.1 ++ b.log, f := bare g }), tix f' τ') ∧
      Core S.reqId T xs ks js (tix f τ) (tix f' τ'))
    (functionality (free := free) S X ver ⊤ (.cli (.load ld)) (b.t, f)) ((b.load ld).sim access f') := by
  rw [functionality, Back.load, sim_map, map_def]
  refine (ask_core S e c _).bind ?_
  rintro ⟨⟨l, r⟩, t, _⟩ _ ⟨τ, τ', ⟨⟩, rfl, y⟩
  exact .pure ⟨τ, τ', fun x h => (Option.filter_eq_some_iff.1 h).2, rfl, by cases ld <;> rfl, y⟩

theorem start_bis (k tag ys) : Bis (fun o o' => ∃ τ τ',
      let s : Option Session := o.1.2.map (⟨f.held[k]?.join.getD [], tag, ·, ys, true⟩)
      let g := { tix f τ with sessions := f.sessions ++ [s] }
      (∀ x ∈ s, f.fresh S.reqId x.ref tag x.req ∧ ys.length = S.nOut ∧ some x.ref ∈ f.held) ∧ o.2.2 = g ∧
      o' = ((o.1, { b with t := o.2.1, log := o.1.1 ++ b.log, f := bare g }), tix f' τ') ∧
      Core S.reqId T xs ks js (tix f τ) (tix f' τ'))
    (functionality (free := free) S X ver ⊤ (.cli (.start k tag ys)) (b.t, f))
    ((b.start S k tag (ys.map List.length)).sim access f') := by
  have h : b.f.held = f.held := e ▸ rfl
  have n : b.f.sessions.length = f.sessions.length := by simp [e, bare]
  rw [functionality, Back.start, h, n]
  cases k' : f.held[k]?.join with
  | none => exact .pure ⟨_, _, nofun, rfl, by simp [e, bare], c⟩
  | some ref =>
    rw [sim_map, map_def]
    refine (ask_core S e c _).bind ?_
    rintro ⟨⟨l, r⟩, t, _⟩ _ ⟨τ, τ', ⟨⟩, rfl, y⟩
    refine .pure ⟨τ, τ', fun x hx => ?_, rfl, ?_, y⟩
    · obtain ⟨r, a, rfl⟩ := Option.map_eq_some_iff.1 hx
      have := of_decide_eq_true (Option.filter_eq_some_iff.1 a).2
      exact ⟨this.1, this.2, List.mem_of_getElem? (Option.join_eq_some_iff.1 k')⟩
    · simp only [bare_fresh, List.length_map]
      simp [bare, bareS, Function.comp_def]

omit c e [IsEmpty W.M.E] in
theorem bare_close {j s} : { bare f with sessions := (bare f).sessions.set j (some { bareS s with isOpen := false }) } =
    bare { f with sessions := f.sessions.set j (some { s with isOpen := false }) } := by
  simp [bare, List.map_set, bareS]

theorem shut_bis {j s} (hs : f.sessions[j]?.join = some s) (resp) : Bis (fun o o' => ∃ τ τ',
      let g := { tix f τ with sessions := f.sessions.set j (some { s with isOpen := false }) }
      let u := { b with t := o.2.1, log := o.1.1 ++ b.log }
      o.2.2 = tix f τ ∧ Core S.reqId T xs ks js (tix f τ) (tix f' τ') ∧
      o' = (match if s.isOpen then g.settle S.reqId ver s resp o.1.2 else none with
        | none => ((o.1.1, none), { u with f := bare { g with rejected := g.rejected + 1 } })
        | some (is, g) => ((o.1.1, some (o.1.2, s.tag, is)), { u with f := bare g }), tix f' τ'))
    (Final.Uc.sim X (.inr (.finish j resp)) (b.t, f)) ((b.shut S ver j resp).sim access f') := by
  rw [Back.shut, e, bare_at, hs, Option.map_some]
  dsimp only
  rw [sim_map, ← id_map (Final.Uc.sim ..)]
  refine (ask_core S e c _).map ?_
  rintro ⟨⟨l, v⟩, t, _⟩ _ ⟨τ, τ', ⟨⟩, rfl, y⟩
  refine ⟨τ, τ', rfl, y, ?_⟩
  dsimp only [Prod.map, id]
  rw [bare_close, bare_settle, show (bareS s).isOpen = s.isOpen from rfl]
  cases s.isOpen
  · simp [bare, bareS, List.map_set]
  · simp only [if_true]
    rcases Fn.settle .. with _ | ⟨_, _⟩
    exacts [by simp [bare, bareS, List.map_set], rfl]

end Sylvanite.Pw.Behind
