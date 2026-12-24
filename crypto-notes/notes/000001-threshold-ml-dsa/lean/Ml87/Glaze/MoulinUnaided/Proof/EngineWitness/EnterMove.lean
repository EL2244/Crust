import Ml87.Glaze.Moulin.Proof.Engine.Inner
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.EnterHop
import Ml87.Glaze.MoulinUnaided.Witness.EngineGame
-- A copy of `MoulinUnaided.Proof.EngineWitness.EnterMove`, cut to what is used here, with no constant changed.
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Enter
open Classical Finset
variable {G : Setup} {F : Face G} {α β : Type} (H : Bytes → Out) (U : Upper F) (base : U.σ → Tossed G)
  (coins : U.σ → Tossed G → U.σ) (ρ : Rules G) (s : Crs G)

def Can (p : Relay F α) (st : World G × Tossed G) (a : α) (st' : World G × Tossed G) : Prop :=
  ∀ z, (base z).length < G.R → ((a, st'.1), coins z (st'.2 ++ base z)) ∈
    (mid H U (p.serve (answer ρ s (real ρ s)) st.1) (coins z (st.2 ++ base z))).support
variable {H U base coins ρ s} {w w' : World G}
theorem can_pure (a : α) (st) : Can H U base coins ρ s (pure a) st a st := fun _ _ => mid_pure _
theorem Can.bind {p : Relay F α} {f : α → Relay F β} {st a st' b st''} (h : Can H U base coins ρ s p st a st')
    (h' : Can H U base coins ρ s (f a) st' b st'') : Can H U base coins ρ s (p >>= f) st b st'' := fun z hz => by
  rw [serve_bind]
  exact mid_bind (h z hz) (h' z hz)
theorem can_call {x : Move F} {y l l'}
    (h : ∀ z, (base z).length < G.R → ((y, w'), coins z (l' ++ base z)) ∈
      (mid H U (answer ρ s (real ρ s) x w) (coins z (l ++ base z))).support) :
    Can H U base coins ρ s (Coin.call x) (w, l) y (w', l') := fun z hz => mid_bind (h z hz) (mid_pure _)

def landed (a : Run G) : Stop G (Option (Kept G)) → Run G
  | .inl o => { a with wait := none, kept := o }
  | .inr (m, k) => { a with wait := some (m.echo, k), first := if a.dg.2 = [] then m.body.ring else a.first }
def tagged (a : Run G) : Stop G (Option (Kept G)) → List (Tag G)
  | .inl _ => [⟨a.party, .final, a.dg, 0, none⟩]
  | .inr (m, _) => (m.echo.filter (a.party ∈ ·.senders a.dg.1)).toList.map (⟨a.party, ·, a.dg, m.dealing, m.coin⟩)
def sentOf (r : Stop G α) : Sent G := r.elim (fun _ => {}) (·.1)
theorem mid_settle {c a} {p : Steps G (Kept G)} {r} (h : Hops p.run r) (hr : r ≠ .inl none) : ∃ y : Seen G,
    y.elim {} (·.1) = (sentOf r).body ∧ ∀ z, ((y, { w with runs := w.runs.set c (landed a r), tags := tagged a r ++ w.tags }), z) ∈
      (mid H U (w.settle (real ρ s) c a p) z).support := by
  have ha (z) : (r, z) ∈ (mid H U (advance (decide a.Leads && (real (F := F) ρ s).exact c) p.run) z).support := by
    rw [show (real (F := F) ρ s).exact c = false from rfl, Bool.and_false]; exact h.advance
  rcases r with (_ | kept) | ⟨m, k⟩
  · exact (hr rfl).elim
  · refine ⟨some ({}, 0), rfl, fun z => mid_bind (ha z) ?_⟩
    dsimp only
    rw [if_neg (show ¬ (real (F := F) ρ s).stops a kept from id)]
    exact mid_pure _
  · exact ⟨_, rfl, fun z => mid_bind (ha z) (mid_pure _)⟩
def Tag.holds (τ : Tag G) : Points G × Option (Coins G) := (τ.dealing, τ.coin)
def sealsAt (w : World G) (e : Echo) (d : Digest G) (j : Party G) : Option (Points G × Option (Coins G)) :=
  ((w.tag e d j).map Tag.holds).filter fun x => (w.nearTag e d j).map Tag.holds = some x
theorem sealsAt_some {e d j x} (h : sealsAt w e d j = some x) : (w.tag e d j).map Tag.holds = some x :=
  (Option.filter_eq_some_iff.1 h).1
theorem sealsAt_tag {e d j} (h : (sealsAt w e d j).isSome) : (w.tag e d j).isSome := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  rw [← Option.isSome_map (f := Tag.holds), sealsAt_some hx]; rfl
theorem sealsAt_near {e d j} (h : (sealsAt w e d j).isSome) : (w.nearTag e d j).map Tag.holds = sealsAt w e d j := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  rw [hx]; exact of_decide_eq_true (Option.filter_eq_some_iff.1 hx).2
theorem sealsAt_congr {e d j} (h1 : w'.tag e d j = w.tag e d j) (h2 : w'.nearTag e d j = w.nearTag e d j) :
    sealsAt w' e d j = sealsAt w e d j := by rw [sealsAt, sealsAt, h1, h2]
theorem mem_tagged {a : Run G} {r τ} (h : τ ∈ tagged a r) : τ.party = a.party ∧ τ.dg = a.dg := by
  rcases r with o | ⟨m, k⟩
  · rw [List.mem_singleton.1 h]; exact ⟨rfl, rfl⟩
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h; exact ⟨rfl, rfl⟩
theorem sealsAt_other {a : Run G} {r e} {d : Digest G} {j} (h : j ≠ a.party ∨ d.near ≠ a.dg.near) (runs f) :
    sealsAt { w with runs := runs, tags := tagged a r ++ w.tags, fours := f } e d j = sealsAt w e d j := by
  have h1 : (tagged a r).find? (fun τ => τ.party = j ∧ τ.echo = e ∧ τ.dg.near = d.near) = none :=
    List.find?_eq_none.2 fun τ hτ => by
      rw [decide_eq_true_eq, (mem_tagged hτ).1, (mem_tagged hτ).2]
      exact fun ⟨e1, _, e2⟩ => h.elim (· e1.symm) (· e2.symm)
  have h2 : (tagged a r).find? (fun τ => τ.party = j ∧ τ.echo = e ∧ τ.dg.held j = d.held j) = none :=
    List.find?_eq_none.2 fun τ hτ => by
      rw [decide_eq_true_eq, (mem_tagged hτ).1, (mem_tagged hτ).2]
      exact fun ⟨e1, _, e2⟩ => h.elim (· e1.symm) (· (Digest.near_of_held e2).symm)
  refine sealsAt_congr ?_ ?_
  · simp only [World.tag, List.find?_append, h2, Option.none_or]
  · simp only [World.nearTag, List.find?_append, h1, Option.none_or]
theorem sealsAt_head {τ : Tag G} {l} (h : w.tags = τ :: l) : sealsAt w τ.echo τ.dg τ.party = some (Tag.holds τ) := by
  have h1 : w.tag τ.echo τ.dg τ.party = some τ := by
    rw [World.tag, h]; exact List.find?_cons_of_pos (decide_eq_true ⟨rfl, rfl, rfl⟩)
  have h2 : w.nearTag τ.echo τ.dg τ.party = some τ := by
    rw [World.nearTag, h]; exact List.find?_cons_of_pos (decide_eq_true ⟨rfl, rfl, rfl⟩)
  rw [sealsAt, h1, h2]; exact Option.filter_eq_some_iff.2 ⟨rfl, decide_eq_true rfl⟩
def Marks (w : World G) (d : Digest G) (j : Party G) : Stop G (Option (Kept G)) → Prop
  | .inl _ => (sealsAt w .final d j).isSome
  | .inr (m, _) => ∀ e ∈ m.echo, j ∈ e.senders d.1 → sealsAt w e d j = some (m.dealing, m.coin)
theorem marks_tagged (a : Run G) (r runs f) :
    Marks { w with runs := runs, tags := tagged a r ++ w.tags, fours := f } a.dg a.party r := by
  rcases r with o | ⟨m, k⟩
  · exact Option.isSome_of_eq_some (sealsAt_head (τ := ⟨a.party, .final, a.dg, 0, none⟩) rfl)
  · intro e he hs
    exact sealsAt_head (τ := ⟨a.party, e, a.dg, m.dealing, m.coin⟩) (l := w.tags)
      (by simp [tagged, Option.mem_def.1 he, Option.filter, hs])

end MoulinUnaided.Engine.Witness.Enter
