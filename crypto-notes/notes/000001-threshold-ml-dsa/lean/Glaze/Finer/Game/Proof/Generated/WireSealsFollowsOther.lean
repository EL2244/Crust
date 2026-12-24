import Glaze.Finer.Game.Proof.Generated.WireSealsFollowsDefs
-- A copy of `Glaze.Game.Proof.Generated.WireSealsFollowsOther` for cells of 11 bits and more signers.
/-! # Steps under a key, other commands and the last delivery -/
noncomputable section
namespace Glaze.Game.Generated.Seal.Follow
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Plant.Order WireService
open scoped ENNReal
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ} (C : Finset (Party Γ.ρ)) {test : Pair → Prop} (n : Numbers) (Qr : ℕ) (z : Stock π R₀)
  (i : Party Γ.ρ) (run : ℕ) {α : Type}

namespace Other
variable {C z i run} {st : Party Γ.ρ → Inner₆ π test} {g : Register π} {b : List (Party Γ.ρ × Bytes)} {d : Desk π test} {T : Tab (Hashes₆ Γ)}
theorem only_mono {Q : Type} {R : Q → Type} {P P' : Q → Prop} (h : ∀ x, P x → P' x) {p : Prog Q R α} (o : Only P p) : Only P' p := by
  induction p with
  | ret => trivial
  | draw l k ih => exact fun b => ih b (o b)
  | ask x k ih => exact ⟨h x o.1, fun r => ih r (o.2 r)⟩
/-- Oracles, and the coins of keys that are loaded. -/
def Plain (g : Register π) (d : Desk π test) : Hash₅ Γ ⊕ Ask₅ Γ → Prop
  | .inl _ => True | .inr (.coins x _) => x ∈ g.live ∧ d.board.Certified x | _ => False
abbrev Goal (C : Finset (Party Γ.ρ)) (z : Stock π R₀) (st : Party Γ.ρ → Inner₆ π test) (i : Party Γ.ρ) (a : Outcome π test) (r : Reply₆ π × Desk π test) : Prop :=
  a.1.1 = r.1 ∧ (r.2.clash ∨ Tied C z (update st i a.1.2) a.2.1 a.2.2 r.2)
theorem fix (h : Tied C z st g b d) : Tied C z st { g with fixed := True } b { d with register.fixed := True } :=
  ⟨h.state, h.count, h.keys, rfl, h.live, h.coins, h.signed, fun i hi run r hr y hy => let w := h.wires i hi run r hr y hy; ⟨w.mixed, w.sent, w.sealed, w.got, w.kept⟩⟩
/-- A step that leaves all runs as they are and signs nothing. -/
theorem still (h : Tied C z st g b d) (hi : i ∉ C) (keys es sigs) {x : Command (types₅ Γ) ⊕ In₅ Γ}
    (hx : ∀ m s d', finishing z i run x [] d (((.quiet, m), s), d') = pure (((.quiet, none), m), after i run x d (((.quiet, m), s), d')))
    (o : Only (Plain g d) (step₅ test i run x (st i).1))
    (l : Leaves (fun r => r.2.1 = (st i).1.1 ∧ (r.1.1 = .quiet ∨ ∃ o, r.1.1 = .inner o)) (step₅ test i run x (st i).1)) :
    Sim laws₆ T (Goal C z st i) (out run (st i) (st i).2.2 <$> inner C z i run keys es sigs x (st i).1 ((st i).2.1 run, g, b))
      ((acting C n Qr 0 z i run x [] d).via (tr C z)) := by
  rw [acting_via, ← h.state i hi, map_eq_pure_bind, inner]
  refine Sim.bind ((Sim.serve (P := Plain g d) (I := fun (u : Under π) d' => ∃ cs, u = ({ (st i).2.1 run with sig := none }, { g with coins := cs }, b) ∧
    d' = d.setBoard { d.board with coins := cs }) (fun y u d' T p ⟨cs, e, e'⟩ => ?_) o ⟨g.coins, rfl, by rw [h.coins]; rfl⟩).left (lv_serve l _ _)) ?_
  · subst e e'
    rcases y with y | y
    · rw [hosted_hash]; exact Sim.both_map _ fun _ => ⟨rfl, cs, rfl, rfl⟩
    · cases y <;> first | exact p.elim | skip
      rename_i x y
      rw [hosted_coins C z i x y (d.setBoard { d.board with coins := cs }) p.2]
      simp only [below, register, if_pos p.1, Functor.map_map]
      exact Sim.both_map _ fun r => ⟨rfl, _, rfl, rfl⟩
  · rintro ⟨⟨⟨y, m⟩, s⟩, u⟩ ⟨r, d'⟩ T ⟨⟨rfl, cs, rfl, rfl⟩, e, q⟩
    have t : Tied C z (update st i (s, update (st i).2.1 run { (st i).2.1 run with sig := none }, (st i).2.2)) { g with coins := cs } b
        (after i run x d (((y, m), s), d.setBoard { d.board with coins := cs })) := by
      refine h.step rfl (fun run' ne => ⟨congrArg (fun f => (f run').1) e, update_of_ne ne ..⟩) hi ?_ h.keys h.fixed h.live rfl h.signed (fun _ _ => rfl)
        (fun _ _ _ _ _ _ _ _ _ => rfl) fun r hr y hy => ?_
      · show d.count = _
        rw [h.count i hi, update_eq_self]
      · have w := h.wires i hi run r (by rw [Desk.runOf, ← h.state i hi, ← show s.1 = _ from e]; exact hr) y hy
        dsimp only; rw [update_self]; exact ⟨w.mixed, w.sent, w.sealed, w.got, w.kept⟩
    rcases q with q | ⟨o, q⟩ <;> cases q
    · rw [hx]; exact Sim.pure ⟨rfl, .inr t⟩
    · exact Sim.pure ⟨rfl, .inr t⟩
theorem session (h : Tied C z st g b d) (s : Sane C z d) (hi : i ∉ C) (a y) : Only (Plain g d) (inSession test i run a y (st i).1) := by
  refine only_mono (fun y p => ?_) (inSession_only test i run a y (st i).1)
  rcases y with y | y
  · trivial
  · cases y <;> first | exact p.elim | skip
    obtain ⟨rfl, p⟩ := p
    have := s.loaded i hi _ (h.state i hi ▸ p)
    exact ⟨h.live ▸ this, s.live _ this⟩
theorem session_leaves (a y s) : Leaves (fun r => r.2.1 = s.1 ∧ (r.1.1 = .quiet ∨ ∃ o, r.1.1 = .inner o)) (inSession test i run a y s) :=
  lv_mono (inSession_leaves test i run a y s) fun _ h => ⟨h.1, h.2.2.2⟩
/-- The relation after a step that ends the run. -/
theorem gone (h : Tied C z st g b d) (hi : i ∉ C) {c w g' d'} (state : d'.game.state = update d.game.state i (update (st i).1.1 run (none, c.1), c.2))
    (count : d'.count = d.count) (keys : g'.keys = d'.register.keys) (fixed : g'.fixed = d'.register.fixed) (live : g'.live = d'.register.live)
    (coins : g'.coins = d'.board.coins) (signed : ∀ l ∉ C, d'.board.signed l = d.board.signed l) (first : d'.first = d.first) (mail : d'.board.mail = d.board.mail) :
    Tied C z (update st i ((update (st i).1.1 run (none, (c : Secrets Γ.ρ × Loaded Γ).1), c.2), update (st i).2.1 run w, (st i).2.2)) g' b d' := by
  refine h.step state (fun run' ne => ⟨by simp only [update_of_ne ne], update_of_ne ne ..⟩) hi ?_ keys fixed live coins
    (fun l hl x => signed l hl ▸ h.signed l hl x) (fun _ _ => first ▸ rfl) (fun _ _ _ _ _ _ _ _ _ => mail ▸ rfl) fun r hr => ?_
  · rw [count, h.count i hi, update_eq_self]
  · simp at hr
theorem last (h : Tied C z st g b d) (s : Sane C z d) (hi : i ∉ C) (sigs) : Sim laws₆ T (Goal C z st i)
    (wiredOn C z i run (.inr (.last sigs)) (st i) { g with fixed := True } b) ((working C n Qr 0 z i run (.inr (.last sigs)) d).via (tr C z)) := by
  have v : (d.view (i, run)).bind (·.2) = ((st i).1.1 run).1.bind (·.ident) := by
    rw [s.view i hi, Desk.runOf, ← h.state i hi]; cases ((st i).1.1 run).1 <;> rfl
  have e := h.state i hi
  simp only [wiredOn, working, inner, v, step_last]
  rcases q : ((st i).1.1 run).1.bind (·.ident) with _ | a
  · simp only [Option.elim_none, acting_via, ← e, step_last, q]
    exact Sim.pure ⟨rfl, .inr (gone h hi (by rw [e]; rfl) rfl h.keys rfl h.live h.coins (fun _ _ => rfl) rfl rfl)⟩
  · have ok := verdict_iff h s sigs fun _ => .inr a
    simp only [Option.elim_some, serve_map, below_checks, map_pure]
    split_ifs with c₁ c₂ c₂
    · have c := (ok.1 c₁).2
      rw [acting_via]
      erw [← e]
      simp only [step_last, q, Option.elim_some, serve_map, hosted_checks, map_pure, pure_bind]
      rw [if_pos (by exact c)]
      exact Sim.pure ⟨rfl, .inr (gone h hi (by rw [e]; rfl) rfl h.keys rfl (congrArg (insert a) h.live) h.coins (fun l hl => if_neg hl) rfl rfl)⟩
    · exact absurd (ok.1 c₁).1 c₂
    · have c : ¬ _ := fun c => c₁ (ok.2 ⟨c₂, c⟩)
      rw [acting_via]
      erw [← e]
      simp only [step_last, q, Option.elim_some, serve_map, hosted_checks, map_pure, pure_bind]
      rw [if_neg (by exact c)]
      exact Sim.pure ⟨rfl, .inr (gone h hi (by rw [e]; rfl) rfl h.keys rfl h.live h.coins (fun l hl => if_neg hl) rfl rfl)⟩
    · have f : ((st i).1.1 run).1.filter (·.dealt) = none := by
        rw [Option.filter_eq_none_iff]; intro r hr; simp [s.idle i hi run r (by rw [Desk.runOf, ← e]; exact hr)]
      simp only [acting_via, ← e, step_seal, f]
      exact Sim.pure ⟨rfl, .inr (gone h hi (by rw [e]; rfl) rfl h.keys rfl h.live h.coins (fun _ _ => rfl) rfl rfl)⟩
end Other

theorem stepOther : StepOther := by
  intro Γ π R₀ C test n Qr z st g b d i run x T p s _ a h
  have hi := a.1
  rcases p with ⟨t, rfl, p⟩ | ⟨k, y, rfl⟩ | ⟨sigs, rfl⟩
  · have other (t) (e : ¬ t matches .keygen .. | .sign _) (hx) := Other.still (T := T) (run := run) (x := .inl t) n Qr (Other.fix h) hi
      g.keys (fun _ => {}) (fun _ => none) hx (by rw [step_other _ _ _ _ _ e]; trivial) (by rw [step_other _ _ _ _ _ e]; exact ⟨update_eq_self .., .inl rfl⟩)
    cases t with
    | keygen c y => exact absurd rfl (p c y)
    | sign q =>
      exact Other.still (x := .inl (.sign q)) n Qr (Other.fix h) hi _ _ _ (fun _ _ _ => rfl)
        (by rw [step_sign]; exact Other.session h s hi _ _) (by rw [step_sign]; exact Other.session_leaves ..)
    | _ => exact other _ (by simp) fun _ _ _ => rfl
  · exact Other.still (x := .inr (.session k y)) n Qr (Other.fix h) hi _ _ _ (fun _ _ _ => rfl) (by rw [step_session]; exact Other.session h s hi _ _)
      (by rw [step_session]; exact Other.session_leaves ..)
  · exact Other.last n Qr h s hi sigs

end Glaze.Game.Generated.Seal.Follow
