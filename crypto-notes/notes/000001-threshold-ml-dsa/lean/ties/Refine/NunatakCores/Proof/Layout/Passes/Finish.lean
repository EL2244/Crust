import Refine.NunatakCores.Proof.Layout.Passes.Deep
import Refine.NunatakCores.Proof.Fields
/-! # A program that is not refused passes finish if it has few rounds -/
noncomputable section
namespace Refine.NunatakCores.Proof.Pass
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Build
open seed_engine.program hiding Ring Unit
variable {c : Program} {n : ℕ}

theorem link_clear (h : Inv c n) (hn : n ≤ 2 ^ 31) (hs : c.slot.val = 0) (g : Clear c) (hj : ∀ j, load c.plan j ≤ 2 ^ 20) : Clear (link c).2 := by
  have a2 : afterOf c.plan ≤ n + 1 := by
    refine max_le (max_le (by omega) (h.1.factors.1.trans (Nat.le_succ _))) (most_le fun x hx => ?_)
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    refine (h.1.wire ?_).2.2.1.trans (Nat.le_succ _)
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨t, ht, hw⟩ := List.mem_flatMap.1 hw
      obtain ⟨v, e, hv⟩ := h.1.ties t ht
      rw [e, List.mem_singleton] at hw
      exact hw ▸ hv
    · obtain ⟨y, hy, hw⟩ := List.mem_flatMap.1 hw
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hw
      exact (h.1.numbers y hy).2.2 b hb
  have o1 : (ownersOf c.plan).length ≤ 32 := (List.length_filter_le ..).trans (by simp)
  have o2 : ∀ j ∈ ownersOf c.plan, ∀ {d}, Grown c d → j < 32 ∧ d.plan.parties.preparers.val.testBit j := fun j hj d e => by
    obtain ⟨a, x, hx, ex⟩ : j < 32 ∧ ∃ x ∈ c.plan.numbers.val, x.owner.val % 32 = j := by simpa [ownersOf] using hj
    obtain ⟨u, v, -⟩ := (h.2 g.1).2.numbers x hx
    rw [Nat.mod_eq_of_lt u] at ex
    exact ⟨a, by rw [e.ext.fixed.2, ← ex]; exact v⟩
  have slot : ∀ {d}, Grown c d → d.slot.val = 0 := fun e => by rw [e.same.2.2.2.2.2.2]; exact hs
  rw [link_eq]
  dsimp only
  generalize afterOf c.plan = after at *
  obtain ⟨A, gA⟩ := loop_clear nuOf 240 (n + 64 + 7680) c (n + 64) (ownersOf c.plan)
    (fun j hj d m _ _ hd e g => nu_clear hd g (by omega) (o2 j hj e).1 (o2 j hj e).2) c (n + 64) le_rfl (by omega)
    (h.mono (by omega) (by omega)) (.refl c) g
  have fA := firsts nuOf id (·.1) (fun _ _ => rfl) (ownersOf c.plan) c
  generalize (ownersOf c.plan).mapM nuOf c = a at *
  rw [List.map_id] at fA
  replace A := A.mono (m := n + 7744) (by omega) (by omega)
  obtain ⟨B, gB⟩ := coin_clear A.inv gA (k := n + 7760) (after := after) (by omega) (slot A.grown) (by omega) (by omega)
  generalize coin after a.2 = b at *
  have eB := A.grown.trans B.grown
  have l1 : a.1.length ≤ 32 := by rw [← fA] at o1; simpa using o1
  have j1 : ∀ x ∈ a.1, x.1 ∈ ownersOf c.plan := fun x hx => fA ▸ List.mem_map_of_mem hx
  obtain ⟨S, gS⟩ := loop_clear (sumsOf after) 410 (n + 7760 + 13120) b.2 (n + 7760) a.1
    (fun x hx d m _ _ hd e g => sums_clear hd g (by omega) (by omega) (o2 _ (j1 x hx) (eB.trans e)).1 (o2 _ (j1 x hx) (eB.trans e)).2)
    b.2 (n + 7760) le_rfl (by omega) B.inv (.refl _) gB
  have fS := firsts (sumsOf after) (·.1) (·.1) (fun _ _ => rfl) a.1 b.2
  generalize a.1.mapM (sumsOf after) b.2 = s at *
  replace S := S.mono (m := n + 20880) (by omega) (by omega)
  have eS := eB.trans S.grown
  obtain ⟨E, gE⟩ := coin_clear S.inv gS (k := n + 20896) (after := after + 2) (by omega) (slot eS) (by omega) (by omega)
  generalize coin (after + 2) s.2 = e at *
  have eE := eS.trans E.grown
  have l2 : s.1.length ≤ 32 := by have := congrArg List.length fS; simp at this; omega
  have j2 : ∀ y ∈ s.1, y.1 ∈ ownersOf c.plan := fun y hy => fA ▸ fS ▸ List.mem_map_of_mem hy
  exact (loop_clear (fun x : ℕ × Sums => dealer after x.1 x.2) 20000 (n + 20896 + 640000) e.2 (n + 20896) s.1
    (fun y hy d m _ _ hd e' g => by
      have ec := eE.trans e'
      exact dealer_clear hd g (slot ec) (by omega) (by omega) (by omega) (o2 _ (j2 y hy) ec).1 (o2 _ (j2 y hy) ec).2
        (by rw [ec.same.2.1]; exact h.1.sums.2.2.2.trans hn) (by rw [load, ec.same.2.1]; exact hj _))
    e.2 (n + 20896) le_rfl (by omega) E.inv (.refl _) gE).2

theorem finish_all (h : Built c n) (ok : c.refused = false)
    (fo : c.plan.terms.slots.val = 1 ∧ Deep 65000 c ∨ c.plan.parties.folds = false ∧ Deep 240 c)
    (ht : c.plan.ties.val = [] ↔ c.plan.numbers.val = []) (hl : c.plan.lines.val ≠ []) (hj : ∀ j, load c.plan j ≤ 2 ^ 20)
    (hp : ∀ y ∈ c.plan.nodes.val, PlainRing y.ring) (hu : Unmixed c.plan) : (finish c).isSome := by
  have lt := h.lt
  obtain ⟨i1, -⟩ := linked_spec h
  have g0 : Clear (opening c) := ⟨ok, fun L hL => (h.reshaped ok L hL).1⟩
  have i0 := opening_inv h.inv
  obtain ⟨g1, e1⟩ : Clear (linked (opening c)) ∧ Extends (opening c) (linked (opening c)) := by
    unfold linked
    split
    · exact ⟨link_clear i0 lt.le rfl g0 hj, (link_spec i0 lt.le h.unclosed.2.2 rfl).2.1.ext⟩
    · exact ⟨g0, .refl _⟩
  have pl : AllPlain (linked (opening c)) := by
    have a := h.allPlain hp
    have o : AllPlain (opening c) := ⟨a.1, a.2, a.3, a.4, a.5⟩
    unfold linked; split
    exacts [(o.link h.unclosed.2.1).1, o]
  unfold finish closed
  have p0 : 0 < (linked (opening c)).plan.lines.val.length := (List.length_pos_iff.2 hl).trans_le e1.lists.2.2.1.length_le
  have dl {k} (a : Deep k c) (k1 : 1 ≤ k) : Deep (k + 4) (linked (opening c)) := by
    have d0 : Deep k (opening c) := a.of rfl rfl rfl rfl
    unfold linked
    split
    exacts [d0.link k1, d0.mono (by omega)]
  have fo1 : (linked (opening c)).plan.terms.slots.val = 1 ∧ Deep 65004 (linked (opening c)) ∨
      (linked (opening c)).plan.parties.folds = false ∧ Deep 244 (linked (opening c)) := by
    rw [e1.fixed.1, e1.fixed.2]
    exact fo.imp (fun a => ⟨a.1, dl a.2 (by omega)⟩) fun a => ⟨a.1, dl a.2 (by omega)⟩
  generalize linked (opening c) = d at *
  have w1 := weighedOf_le i1.1
  have wv : (weigh d).plan.weighed.val = weighedOf d := word_val (by omega)
  have ok2 : (weigh d).refused = false := (need_refused ..).2 ⟨g1.1, fun L hL => ⟨⟨g1.2 L hL, not_inner (pl.node _), fun a ha => by
    have fit := ((i1.2 g1.1).2.lines L hL).2
    split at fit
    · obtain ⟨_, -, ⟨⟨k, e⟩, -⟩ | ⟨e | e, -⟩⟩ := fit.2.1.1 a ha <;> simpa [e, PlainRing] using pl.lines L hL
    · rw [fit.2.2.2.2.2.1] at ha; cases ha⟩, fun k e => absurd ⟨k, e⟩ (not_binary (pl.lines L hL))⟩⟩
  have x := checked_spec (c := weigh d) ((weigh_inv i1).mono (Nat.le_succ _) (by omega)) (by omega) (by omega)
  have few {k} (a : Deep k d) (k1 : 1 ≤ k) : roundsOf (checked (weigh d)) ≤ k + levelsOf (weigh d) + 1 := by
    have w := a.weighedOf k1
    refine max_le (by rw [x.grown.same.2.2.2.2.2.1]; omega) (most_le fun y hy => ?_)
    obtain ⟨s, b, rfl⟩ := List.mem_map.1 hy
    rcases x.steps s b with b | ⟨-, b, -⟩
    · exact (a.steps s b).trans (by omega)
    · omega
  refine (congrArg Option.isSome (if_pos ⟨ok, ht, (need_refused ..).2 ⟨x.passes ok2, fo1.imp (fun a => ⟨?_, ?_⟩) fun a => ?_, covered x p0 pl.lines⟩,
    serves_once h ok hp, hu⟩)).trans rfl
  · rw [x.grown.ext.fixed.1]; exact a.1
  · have := few a.2 (by omega)
    have := levelsOf_le (weigh d)
    omega
  · have l0 : levelsOf (weigh d) = 0 := by
      have : (weigh d).plan.parties.folds = false := a.1
      simp [levelsOf, blocksIn, this]
    have := few a.2 (by omega)
    omega

/-- On slots each form that packing can put in a bundle lies in one. -/
def Bundled (P : Plan) : Prop := 1 < P.terms.slots.val → ∀ s ∈ P.steps.val, s.form.isSome → s.senders = P.parties.preparers →
  s.ring = .Bit ∨ (∃ n, s.ring = .Z n) ∨ s.ring = .Residue ∧ s.kind = .Open → s.packed ≠ none
theorem Bundled.next (h : Bundled c.plan) (p : c.packs = true) {x : Call} (m : May c x) (q : OnPlain x) : Bundled (x.next c).plan := by
  intro one s hs
  rw [m.extends.fixed.1] at one
  rw [m.extends.fixed.2]
  have old := h one s
  have new (kind f U r) (e : U = c.plan.parties.preparers)
      (a : (head c f).ring = .Bit ∨ (∃ n, (head c f).ring = .Z n) ∨ (head c f).ring = .Residue ∧ kind = .Open) : (sends c kind f U r).packed ≠ none := by
    simp only [sends]
    rw [if_pos ⟨one, p, a.imp_right Or.symm, e⟩]
    nofun
  cases x
  case sourceInAll | sourceUp | sourceDown | sourceSmall | keepUnder => exact q.elim
  case keep f U r | «open» f U r =>
    rcases in_snoc hs with a | rfl
    exacts [old a, fun _ => new _ f U r]
  case input | loose | sum | cut | note =>
    rcases in_snoc hs with a | rfl
    exacts [old a, nofun]
  case paired =>
    simp only [Call.next, paired] at hs
    split at hs <;> exact old hs
  all_goals exact old hs
theorem Bundled.unmixed (h : Bundled c.plan) (s : Sound c n) (e : Code.Early c.plan) : Unmixed c.plan := by
  refine .inr ⟨e.1, e.2, ?_⟩
  by_cases one : c.plan.terms.slots.val = 1
  · exact .inl one
  have := s.slot
  exact .inr (.inr fun u => u.elim (fun ⟨y, a, b⟩ => s.picks y a b) fun ⟨y, a, b, d, f, g⟩ => h (by omega) y a b f g d)

theorem finish_one (h : Built c n) (ok : c.refused = false) (one : c.plan.terms.slots.val = 1) (deep : Deep 65000 c)
    (ht : c.plan.ties.val = [] ↔ c.plan.numbers.val = []) (hl : c.plan.lines.val ≠ []) (hj : ∀ j, load c.plan j ≤ 2 ^ 20)
    (hp : ∀ y ∈ c.plan.nodes.val, PlainRing y.ring) : (finish c).isSome := finish_all h ok (.inl ⟨one, deep⟩) ht hl hj hp (.inl ⟨hp, .inl one⟩)

end Refine.NunatakCores.Proof.Pass
