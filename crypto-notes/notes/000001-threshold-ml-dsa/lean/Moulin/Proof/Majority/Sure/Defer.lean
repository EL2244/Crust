import Moulin.Proof.Majority.Sure.Hop
import Moulin.Proof.Majority.Sure.Plan
import Moulin.Proof.Majority.Sure.Send
open Moulin.Proof.Real.Firm.Scribe Moulin.Proof.Taken MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.StrongWin
open Classical Finset Function Shared.Games Common MoulinUnaided.Box
open MoulinUnaided.Join hiding serve_call
open Moulin.Engine (M)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Trap)
open Moulin.Proof.FirmUp (Book Plea Entry noting)
open MoulinUnaided.Whole.CheckLayer (up Reading)
open Moulin.Proof.Real.Firm.Scribe (Sure Only serve_call serve_map low mid bare Left on_le play_layer draws_only)
open Moulin.Proof.Taken.Firm.Scribe (viewAt view_at top late play_ideal)
open MoulinUnaided.Box.KeepWave (led_iff)
open Moulin.Proof.Box (X)
variable {G : Setup} {ι Y α β : Type} {D : Owed} {sets : List (Finset (Party G))} {c : ℕ}
  {ring : Y → ι → ComKeys (eng G) × Trap (eng G)} {k : M Y} {t t' : (late ring k).σ × PadLayer.Kept G × Box.State G × Book}

theorem serve_pass (x n) (t : (late ring k).σ × PadLayer.Kept G × Box.State G × Book) :
    (pass x n).serve (bare (top ring k)) t = top ring k (x, n) t := Moulin.Proof.Real.Firm.Scribe.serve_call ..
theorem top_at (y n) (w : (late ring k).σ) (z) :
    top ring k (turn c y, n) (w, z) = (fun r => ((r.1, []), w, r.2)) <$> mid (turn c y) z := top_turn ..
def Ends (r : β × (late ring k).σ × PadLayer.Kept G × Box.State G × Book)
    (r' : (β × List (Finset (Party G)) × Owed) × (late ring k).σ × PadLayer.Kept G × Box.State G × Book) : Prop :=
  r.1 = r'.1.1 ∧ Tops r'.1.2.1 r'.1.2.2 r.2 r'.2
theorem Lone.waits {s : Box.State G} (I : Lone s) {a x L} (ha : s.requests[c]? = some a) (e : a.seen = .three x :: L) :
    ∃ u ts, Waits s c u a ts := by
  have m := List.mem_of_getElem? ha
  obtain ⟨_, _, _, _, _, _, eb, -⟩ := I.start a m
  cases I.form a m with
  | four h => exact ⟨_, _, ha, List.getElem?_eq_getElem (I.run a m), h⟩
  | two _ h => rw [h, eb] at e; cases e
  | ended _ h | three _ h | done _ h => rw [h] at e; cases e
theorem five_sim (h : Tops sets D t t') (hc : D c = none) (y n) :
    Sim Ends (top ring k (turn c (.four y), n) t) ((five c y (sets, D)).serve (bare (top ring k)) t') := by
  obtain ⟨w, z⟩ := t
  obtain ⟨_, kp, s, l'⟩ := t'
  obtain ⟨rfl, h⟩ := h
  dsimp only at h ⊢
  have h₀ := h
  obtain ⟨_, _, l⟩ := z
  obtain ⟨κ, rfl, rfl, hs, rfl, hw, B⟩ := h
  dsimp only at hs hw B
  rw [five, Box.serve_bind, serve_pass, top_look, pure_bind]
  dsimp only
  generalize w.2.1.values ring w.1 = γ
  by_cases W : ∃ u a ts, Waits s c u a ts
  swap
  · have idle (a) (ha : a ∈ s.requests[c]?) (ts) : a.attempts ≠ .four ts := fun e =>
      W ⟨_, a, ts, ha, List.getElem?_eq_getElem (B.lone.run a (List.mem_of_getElem? ha)), e⟩
    split
    · next j r x L e =>
      rw [view_at] at e
      obtain ⟨a, ha, e⟩ := Option.map_eq_some_iff.1 e
      simp only [Prod.mk.injEq] at e
      obtain ⟨x', L', e', e'', -⟩ := List.map_eq_cons_iff.1 e.2.2
      cases x' <;> cases e''
      obtain ⟨u, ts, V⟩ := B.lone.waits ha e'
      exact (W ⟨u, a, ts, V⟩).elim
    · rw [Moulin.Proof.Real.Firm.Scribe.serve_map, serve_pass, top_at, top_at, mid_idle (z := (kp, s, l')) _ fun a ha u => turn_early (idle a ha) u,
        mid_idle _ fun a ha u => turn_early (fun ts => idle a ?_ ts) u]
      · exact .pure ⟨rfl, rfl, h₀⟩
      · simpa only [Option.mem_def, patch_at, hc, Option.elim_none, Option.map_id'] using ha
  obtain ⟨u, a, ts, W⟩ := W
  obtain ⟨⟨y₁, y₂, ea⟩, -⟩ := W.form B.lone
  have hP : kp.1.getD a.run ∅ = u.parties := hs ▸ W.seats
  have e3 : Item.three y₂ :: (Item.two y₁ :: a.start).map (up (-γ a.run)) = a.seen.map (up (-γ a.run)) := by rw [ea]; rfl
  have e : (viewAt γ s).2.1[c]? = some (a.party, a.run, .three y₂ :: (Item.two y₁ :: a.start).map (up (-γ a.run))) := by
    rw [view_at, W.wave, e3]; rfl
  have eS : (univ.filter fun i => (i, a.run, .four y :: a.seen.map (up (-γ a.run))) ∈ ahead D (viewAt γ s).2.1) =
      (κ (spot u a y)).1 := by
    rw [B.upper (d := spot u a y) trivial, ← view_patch]
    exact view_senders γ (s := patch D s) W.run (.four y :: a.seen)
  have eκ : (merge κ kp).2 (spot u a y) = κ (spot u a y) := if_pos trivial
  rw [e]
  dsimp only
  rw [← e3] at eS
  simp only [hP, eS]
  rw [top_at, mid_four (k := merge κ kp) (W.up hc) hP, eκ, Functor.map_map]
  by_cases c1 : lead u.parties = some a.party ∧ ¬ u.parties \ G.C ⊆ insert a.party (κ (spot u a y)).1
  · rw [if_pos c1, if_neg c1.2, Moulin.Proof.Real.Firm.Scribe.serve_map]
    exact .map (.bind (p := sample _) (q := sample _) (.refl (S := Eq) (.all fun _ => rfl)) fun _ _ r => by
      subst r; exact .pure ⟨rfl, rfl, mid_hold B W hc hs hw c1.1 _⟩)
  rw [if_neg c1, Box.serve_bind, serve_pass, top_at, mid_four W hP, Functor.map_map, bind_map_left]
  by_cases c2 : u.parties \ G.C ⊆ insert a.party (κ (spot u a y)).1 ∧ ∃ w : ℕ × Long, D w.1 = some (y, w.2) ∧
    ∃ i, (viewAt γ s).2.1[w.1]? = some (i, a.run, .three y₂ :: (Item.two y₁ :: a.start).map (up (-γ a.run)))
  · simp only [dif_pos c2]
    obtain ⟨hd, i, hi⟩ := c2.2.choose_spec
    rw [view_at] at hi
    replace hi := hi.trans (congrArg (fun L => some (i, a.run, L)) e3)
    obtain ⟨b, hb, hi⟩ := Option.map_eq_some_iff.1 hi
    simp only [Prod.mk.injEq] at hi
    obtain ⟨no, more⟩ := mid_release B W hc hs hw hd hb hi.2.1 (view_inj γ a.run (hi.2.1 ▸ hi.2.2)) c2.1
    rw [if_pos c2.1, if_neg no, map_pure]
    refine .skip (.all fun _ => trivial) fun p' (_ : True) => ?_
    obtain ⟨ts', V, all, ep, hm⟩ := more p'
    rw [Moulin.Proof.Real.Firm.Scribe.serve_map, serve_pass, top_at]
    have q := mid_four (k := (sent kp s l' c u a ts y p').1) (l := (sent kp s l' c u a ts y p').2.2) (y := y) V
      ((congrArg (List.getD · _ _) hs.symm).trans V.seats)
    rw [if_pos all] at q
    erw [q]
    exact .pure ⟨by rw [ep]; rfl, rfl, hm⟩
  · simp only [dif_neg c2]
    have sub : (kp.2 (spot u a y)).1 ⊆ (κ (spot u a y)).1 := by
      rw [B.upper (d := spot u a y) trivial, B.sent (spot u a y) trivial]
      intro j hj
      obtain ⟨-, h, b, hb, e₁, e₂, e₃⟩ := mem_filter.1 hj
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hb
      obtain ⟨b', hb', e⟩ := B.keeps.old n b hn (.inr (by rw [e₃]; trivial))
      exact mem_filter.2 ⟨mem_univ _, h, b', List.mem_of_getElem? hb', (core_eq e).1.trans e₁, (core_eq e).2.1.trans e₂,
        (core_eq e).2.2.2.1.trans e₃⟩
    by_cases last : u.parties \ G.C ⊆ insert a.party (κ (spot u a y)).1
    · have same : κ (spot u a y) = kp.2 (spot u a y) := B.free _ trivial fun c' y' p u' b hd hl q => c2 ⟨last, (c', p), by
        simp only [Prod.mk.injEq, List.cons.injEq, Item.four.injEq] at q
        exact ⟨q.2.2.1 ▸ hd, b.party, by rw [e3, view_at, (led_iff.1 hl).1, q.2.1, q.2.2.2]; rfl⟩⟩
      rw [if_pos last, if_pos (same ▸ last), same]
      exact .pure ⟨rfl, rfl, mid_send B W hc hs hw (fun _ => same ▸ last) _⟩
    · rw [if_neg last, if_neg fun q => last (q.trans (insert_subset_insert _ sub))]
      exact .bind (p := sample _) (q := sample _) (.refl (S := Eq) (.all fun _ => rfl)) fun _ _ r => by
        subst r; exact .pure ⟨rfl, rfl, mid_send B W hc hs hw (fun q => (c1 ⟨q, last⟩).elim) _⟩
theorem host_sim (x) (h : Tops sets D t t') : Sim Ends (top ring k x t) ((host x (sets, D)).serve (bare (top ring k)) t') := by
  have go (x n) (hx : Plain D x) : Sim Ends (top ring k (x, n) t) (((·, sets, D) <$> pass x n).serve (bare (top ring k)) t') := by
    rw [Moulin.Proof.Real.Firm.Scribe.serve_map, serve_pass]
    exact .right (top_sim hx n h)
  rcases x with ⟨⟨x, o⟩ | _ | ⟨rid, a, u, out⟩, n⟩
  · cases x with
    | look =>
      rw [host, Moulin.Proof.Real.Firm.Scribe.serve_map, serve_pass, top_look, top_look, map_pure]
      refine .pure ⟨?_, h⟩
      dsimp only
      rw [h.1, ← view_patch, h.2.state]; rfl
    | turn c y =>
      rw [host]
      split_ifs with hc
      · rw [top_turn, h.2.held hc]; exact .pure ⟨rfl, h⟩
      have hc : D c = none := Option.not_isSome_iff_eq_none.1 hc
      cases y
      case four y => exact five_sim h hc y n
      all_goals exact go (turn c _) n ⟨hc, nofun⟩
    | ora z => exact go (.up ⟨.ora z, o⟩) n ⟨trivial, nofun⟩
    | net r j y => exact go (.up ⟨.net r j y, o⟩) n ⟨trivial, nofun⟩
    | relay r j L => exact go (.up ⟨.relay r j L, o⟩) n ⟨trivial, nofun⟩
    | unpad c => exact go (.up ⟨.unpad c, o⟩) n ⟨trivial, nofun⟩
    | _ => exact o.elim
  · exact go (.coin ..) n trivial
  · rw [host, Moulin.Proof.Real.Firm.Scribe.serve_map, serve_pass]
    exact .right (top_gate rid a u out n h)
theorem first_sim : Sim (Both (Tops [] fun _ => none)) (Firm.Scribe.first (G := G) ring k) (Firm.Scribe.first ring k) := by
  have h : Mid (G := G) [] (fun _ => none) (([], fun _ => (∅, 0)), .init, []) (([], fun _ => (∅, 0)), .init, []) :=
    ⟨fun _ => (∅, 0), Prod.ext rfl (funext fun _ => (ite_self _).symm), rfl, rfl, rfl, rfl, books_init⟩
  exact .map ((Sim.serve mid_sim (draws_only _).map _ _ h).mono fun a b e => ⟨congrArg (·.1) e.1, congrArg (·.2) e.1, e.2⟩)
theorem deferred : Deferred := fun G ι Y ring k b B => by
  unfold listed Moulin.Proof.FirmUp.game
  refine on_le _ fun g => ?_
  rw [play_ideal, play_ideal, defer, play_layer]
  refine Sim.play_le (S := fun t t' => Tops t'.1.1 t'.1.2 t t'.2) ?_ (fun x s t h => .right (host_sim x h)) g (fun a s t h => ?_) B
  · exact (congrArg (Sim _ · _) (bind_pure _)).mp (Sim.bind (f := pure) first_sim fun a b e => .pure e)
  · obtain ⟨-, κ, -, -, -, h⟩ := h
    exact h.last g b a
end MoulinUnaided.Whole.StrongWin
