import Graupel.Adaptive.Proof.Points
import Graupel.Adaptive.Whole.Proof.MirrorSignBase
/-! # Step W3 on both sides -/
noncomputable section
namespace Graupel.Falls.Mirror.World
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Wide (Memory At Live Content Fixed Seeds)
variable {E : Evaluator} {G : World E} {m : Memory E} {i : Party} {γ : Gate.Record}

/-- The signers' shares of a phase add up to the phase. -/
theorem sum_shares (f : G.Fits) {S : Finset Party} (n : G.T ≤ #S) (ct : Ciphertext) :
    ∑ j ∈ S, phaseShare (G.sec j) S ct = phase G.κ.1.x' ct := by
  obtain ⟨a, e⟩ := f.shares
  have ne : S.Nonempty := card_pos.1 (by have := f.one; omega)
  have k : ∑ j ∈ S, lagrange S j • G.κ.2 j = ringElement G.κ.1.x' := by rw [e]; exact lagrange_shares f.one _ a n
  show ∑ j ∈ S, (ct.2 * (lagrange S j • G.κ.2 j) + if IsLeast (S : Set Party) j then ct.1 else 0) = _
  rw [sum_add_distrib, ← mul_sum, k, sum_eq_single (S.min' ne) (fun j _ q => if_neg fun l => q (l.unique (isLeast_min' ..)))
    (fun q => absurd (min'_mem ..) q), if_pos (isLeast_min' ..)]
  exact add_comm ..
theorem close_later (good : Wide.Good G.P m) {B a v' y l'} (h : m.live i B a = some y) (hl : v' a = some l')
    (g : m.Free i ∧ (m.tries i B a).told ∧ (m.tries i B a).closed = none) : let r := G.ask m γ (.close i B a v')
    r.1 = some (G.D.closed G.κ G.P y v' l') ∧ Later i B (· = a) m r.2.1 ∧ (r.2.1.tries i B a).closed = some (v', l') := by
  have w := good.grows (G.ask_step m γ (.close i B a v'))
  revert w; rw [ask, ans_close _ _ _ _ _ _ _ _ _ h hl g]; dsimp only
  split_ifs
  · rw [note]
    obtain ⟨f, -, q⟩ := Wide.note_eq (Wide.plain G.P G.κ tools) { m.put i B a { m.tries i B a with closed := some (v', l') } with
      book := (m.book.send (Wide.Input.name G.P) Wide.Input.set (y.onResponse G.P v') i).send (Wide.Input.name G.P) Wide.Input.set
        (y.onLock G.P v' l') i } B a _ y.W.μ l'
    rw [q]
    exact fun w => ⟨rfl, later_put w rfl rfl rfl rfl rfl rfl ((Book.send_marked ..).trans (Book.send_marked ..)) rfl rfl,
      by simp [Memory.put_tries]⟩
  · exact fun w => ⟨rfl, later_put w rfl rfl rfl rfl rfl rfl ((Book.send_marked ..).trans (Book.send_marked ..)) rfl rfl,
      by simp [Memory.put_tries]⟩
variable {s : Real G.F G.T G.N} {h : Holding G.F G.T G.N} {run x₀ z}
theorem Starts.closes {v' t rid view live} (S : G.Starts s h m γ i run x₀ (.values v') z) (e : (h.state i).run run = .told t rid view live) :
    G.Ends s h m γ i run x₀ (.values v') z := by
  obtain ⟨W, msg, o, fx, bd, rfl, rfl, rfl, ho, began, ev, all⟩ := S.link.told _ _ _ _ _ e
  obtain rfl := input_inr S.input ⟨nofun, nofun⟩
  have fx' : (noting h.notes i run (.values v') z).fixed i (W.rid G.P) = some W.toFixed := fx
  have e' : (G.fill i (h.state i)).run run = .told W.t (W.rid G.P) (W.told G.P o) fun a => (live a).map fun k =>
      (G.kept i k.1.string (W.rid G.P) W.t.signers a k.1.block, k.2) := by simp only [fill, e, fillRun]
  by_cases alive : (h.state i).Alive (W.rid G.P)
  swap
  · refine S.refuses ?_ ?_
    · simp only [thin, e, S.id, fx', Option.elim, if_pos alive, go_pure]
    · simp only [stepWith, step, e', fill_alive, if_pos alive, eval_pure]
  by_cases form : On (fun a => (live a).isSome) v'
  swap
  · refine S.later (B := W.toFixed) (K := fun _ => False) (ρ := .idle) (s' := ((h.state i).put run .idle).store (W.rid G.P) .dropped)
      (out := .dropped) ?_ ?_ rfl S.low .refl nofun rfl (fun d => ?_) nofun (.inl rfl) fun _ _ _ => .inl
    · simp only [thin, e, S.id, fx', Option.elim, if_neg (not_not.2 alive), if_pos form, go_pure]
    · simp only [stepWith, step, e', fill_alive, if_neg (not_not.2 alive), Option.isSome_map, if_pos form, eval_pure, fill_storing, fill_putting]
      rfl
    · by_cases c : d = W.rid G.P
      exacts [.inl (c ▸ update_self ..), .inr (update_of_ne c ..)]
  have code : stepWith (G.fill i (h.state i)) run (.values v') z = hash (.values (W.told G.P o) v') >>= fun view' =>
      (fun y => (.responseShares y, (G.fill i (h.state i)).put run .idle)) <$> forEach (fun a => do
        pure (← (live a).map fun k => (G.kept i k.1.string (W.rid G.P) W.t.signers a k.1.block, k.2), ← v' a))
        (shareResponse (G.sec i) W.t.signers (W.rid G.P) view') := by
    simp only [stepWith, step, e', fill_alive, if_neg (not_not.2 alive), Option.isSome_map, if_neg (not_not.2 form)]
    rfl
  have good := S.rel.low.good
  have each (a k) (q : live a = some k) : ∃ b c p l', let y : Live E := ⟨⟨i, c, W.toFixed, a, b⟩, W, o, p⟩
      m.live i W.toFixed a = some y ∧ k = (⟨c, b, 0, 0⟩, p) ∧ v' a = some l' := by
    obtain ⟨y, y1, y2, y3, y4, -⟩ := all a k q
    obtain ⟨c, b, y5⟩ := live_shape y1
    obtain ⟨l', u⟩ := Option.isSome_iff_exists.1 ((form _).2 (Option.isSome_of_mem q))
    rw [y2, y3] at y5
    exact ⟨b, c, y.pick, l', y5 ▸ y1, by rw [y4, y5], u⟩
  have listed {y} (u : y ∈ hashes (G.code i) (stepWith (G.fill i (h.state i)) run (.values v') z)) :
      y ∈ hashed' s i run (.inr (.values v')) (.values v') z := List.mem_append_left _ (by rw [S.rel.state i]; exact u)
  let val (a : Attempt) := (live a).bind fun _ => (m.live i W.toFixed a).bind fun y => (v' a).map (G.D.closed G.κ G.P y v')
  have loop := go_each G.below (f := fun a => (live a).elim (pure none) fun _ => wide (.close i W.toFixed a v')) (v := val)
    (fun k u => G.Low (hashed' s i run (.inr (.values v')) (.values v') z) (attempts' h i run (.inr (.values v'))) u.1 u.2 ∧
      Later i W.toFixed (fun a => (live a).isSome ∧ a.val < k) m u.1 ∧
      ∀ a, ∀ v ∈ (u.1.tries i W.toFixed a).closed, v ∈ (m.tries i W.toFixed a).closed ∨ (live a).isSome ∧ v.1 = v')
    (s := (m, γ)) ⟨S.low, .refl, fun _ _ => .inl⟩ fun a ⟨m₁, γ₁⟩ ⟨h1, h2, h3⟩ => by
      cases q : live a with
      | none => exact ⟨by simp only [val, q]; rfl, h1, h2.mono fun _ c => ⟨c.1, Nat.lt_succ_of_lt c.2⟩, h3⟩
      | some k =>
        obtain ⟨b, c, p, l', y1, rfl, y2⟩ := each a k q
        obtain ⟨y, y3, -, -, -, y4, y5, y6⟩ := all a _ q
        have same := h2.out W.toFixed a fun c => lt_irrefl _ c.2.2
        have y7 := h2.only.grows.live y1
        obtain ⟨r1, r2, r3⟩ := close_later (γ := γ₁) h1.good y7 y2 ⟨⟨h2.only.falling.trans S.free.1, h2.only.marked ▸ S.free.2⟩,
          same ▸ y5, same ▸ y6⟩
        rw [Option.elim_some]; erw [go_wide]
        refine ⟨by simp only [r1, val, q, y1, y2]; rfl, S.keeps _ G _ _ m₁ γ₁ _ S.apart h1 fun y' u l u' => ?_,
          (h2.mono fun _ c => ⟨c.1, Nat.lt_succ_of_lt c.2⟩).trans (r2.mono fun _ c => by subst c; exact ⟨Option.isSome_of_mem q, Nat.lt_succ_self _⟩),
          fun a' v u => ?_⟩
        · cases y7.symm.trans u; cases y2.symm.trans u'
          have view := (S.low.asked _ _ _ _ y4).1
          have vals := listed (code ▸ hashed_first _ (hashed_hash _))
          have inner {x} (u) : x ∈ hashed' s i run (.inr (.values v')) (.values v') z := listed (code ▸ hashed_later _ (hashed_map _
            (hashed_forEach (i := a) (v := (G.held ⟨⟨i, c, W.toFixed, a, b⟩, W, o, p⟩, l')) (by simp only [q, y2]; rfl) u)))
          obtain ⟨c1, c2, c3, c4⟩ := G.hashed_response ⟨⟨i, c, W.toFixed, a, b⟩, W, o, p⟩ (W.rid G.P) (W.last G.P o v') l'
          exact ⟨⟨view, hashed_sub ho, vals, inner c1, fun k => inner (c2 k), inner c3⟩, view, hashed_sub ho, vals, inner c4⟩
        · by_cases d : a' = a
          · subst d; cases r3.symm.trans u; exact .inr ⟨Option.isSome_of_mem q, rfl⟩
          · exact h3 a' v (r2.out _ _ (fun c => d c.2) ▸ u)
  obtain ⟨l1, l2, l3, l4⟩ := loop
  refine S.later (ρ := .idle) (s' := (h.state i).put run .idle) (out := .responseShares val) ?_ ?_ rfl l2 l3
    (fun a c => e ▸ ⟨rfl, c.1⟩) rfl (fun _ => .inr rfl) nofun (.inl rfl) fun B a v u => ?_
  · simp only [thin, e]; rw [S.id]
    simp only [fx', Option.elim_some, if_neg (not_not.2 alive), if_neg (not_not.2 form), go_map, along]
    erw [l1]
  · rw [code, eval_bind, eval_map, eval_forEach, fill_putting]
    refine congrArg (fun y => (Output.responseShares y, _)) (funext fun a => ?_)
    cases q : live a with
    | none => simp only [val, q]; rfl
    | some k =>
      obtain ⟨b, c, p, l', y1, rfl, y2⟩ := each a k q
      simp only [val, q, y1, y2]
      exact congrArg some (G.eval_shareResponse ⟨⟨i, c, W.toFixed, a, b⟩, W, o, p⟩ rfl v' l')
  · by_cases d : B = W.toFixed
    swap; · exact .inl (l3.out _ _ (fun c => d c.1) ▸ u)
    subst d
    refine (l4 a v u).imp_right fun ⟨q, d⟩ y' u' => ?_
    obtain ⟨k, q⟩ := Option.isSome_iff_exists.1 q
    obtain ⟨b, c, p, l', y1, rfl, y2⟩ := each a k q
    obtain ⟨y, -, -, -, -, y4, -⟩ := all a _ q
    cases (l3.only.grows.live y1).symm.trans u'
    obtain ⟨v₁, v₂⟩ := v
    obtain rfl : v₁ = v' := d
    obtain rfl : l' = v₂ := Option.some.inj (y2.symm.trans (l2.good.chain.closed u).2)
    refine ⟨msg, (l3.asked ..).trans y4, began, ev, rfl, ⟨_, rfl⟩, fun f => ?_⟩
    obtain ⟨c', bd⟩ := Option.isSome_iff_exists.1 bd
    have sum (ct) : ∑ j ∈ W.t.signers, phaseShare (s.g.state j).1.secrets W.t.signers ct = phase G.κ.1.x' ct := by
      rw [← sum_shares S.fits (good.slots.signer bd).2]; exact sum_congr rfl fun j _ => by rw [S.rel.state j]; rfl
    simp only [Adaptive.entries, S.rel.state i, e', List.mem_filterMap]
    refine ⟨a, List.mem_finRange a, ?_⟩
    simp only [q, y2, Option.map_some, Option.bind_some]
    rw [if_pos (by unfold Release.Opens Release.plaintext; rw [sum, sum]; exact f)]
    rfl
end Graupel.Falls.Mirror.World
