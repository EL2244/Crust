import Refine.Glaze.Witness.Reach.Prove
import Refine.Glaze.Witness.Reach
import Glaze.Game.Argument.Main
import Glaze.Game.Proof.Streams.Keyed
/-! # An honest proof passes -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
namespace Relay
open _root_.Glaze.Game.Argument
variable {Y : Setup}
theorem prove_now {Γ : Glaze.Game.Setting} {g : (z : Ora₃ Γ) → z.Ans} (hg : ∀ t q v n, g (.finish t q v n) = (0, Reach.places))
    (x : Sealed) (f b s leaf w) (v₀ : Fin (2 ^ 63)) : ∃ π, fixed g (feed (fun _ => v₀) (x.prove f b s leaf w) 0) = .pure π ∧
      π ∈ (fixed g (x.prove f b s leaf w)).support ∧ π.nonce = v₀ ∧ (∃ p, π.shown p ≠ none) ∧ ∀ p, ∀ y ∈ π.shown p, y.2.2 = f.tree.path 13 p := by
  have wk {α : Type} (t q v n) (k : _ → Code₃ Γ α) : fixed g (work t q v (2 ^ 20) n >>= k) = fixed g (k (n, Reach.places)) ∧
      ∀ j, fixed g (feed (fun _ => v₀) (work t q v (2 ^ 20) n >>= k) j) = fixed g (feed (fun _ => v₀) (k (n, Reach.places)) j) := by
    rw [show 2 ^ 20 = 2 ^ 20 - 1 + 1 by norm_num]
    generalize 2 ^ 20 - 1 = m
    rw [work]
    refine ⟨?_, fun j => ?_⟩
    · show fixed g ((if (g (.finish t q v n)).1 = 0 then pure (n, (g (.finish t q v n)).2) else _) >>= k) = _
      rw [hg, if_pos rfl]; rfl
    · show fixed g (feed _ ((if (g (.finish t q v n)).1 = 0 then pure (n, (g (.finish t q v n)).2) else _) >>= k) j) = _
      rw [hg, if_pos rfl]; rfl
  unfold Sealed.prove
  refine ⟨?π, ?a, ?b, ?c, ⟨0, ?d⟩, ?e⟩
  case a =>
    show fixed g (feed _ (.draw _ fun n : Fin (2 ^ 63) => work _ _ _ (2 ^ 20) n >>= _) 0) = _
    rw [feed, dif_pos rfl, (wk ..).2]
    rfl
  case b =>
    show _ ∈ (fixed g (.draw _ fun n : Fin (2 ^ 63) => work _ _ _ (2 ^ 20) n >>= _)).support
    refine (PMF.mem_support_bind_iff _ _ _).2 ⟨v₀, Reach.mem_unif _, ?_⟩
    rw [(wk ..).1]
    exact (PMF.mem_support_pure_iff _ _).2 rfl
  case c => rfl
  case d => dsimp only; rw [if_pos (show (0 : Fin 8192) ∈ Reach.places from Finset.mem_map.2 ⟨(0 : Fin 27), Finset.mem_univ _, rfl⟩)]; nofun
  case e =>
    intro p y hy
    dsimp only at hy
    split at hy <;> cases hy
    rfl
open Common.Hop (fixed_eval) in
open _root_.Glaze.Game.Argument.Honest in
attribute [local irreducible] HashTree.grow HashTree.climb Common.each pointAt work in
/-- The crate's bytes of an honest proof give it back. -/
theorem rebuilt_honest {Γ : Glaze.Game.Setting} (g : (z : Ora₃ Γ) → z.Ans) (drawn : ∀ o, g o ∈ o.law.support) {κ} {z : Sealed} (fair : Glaze.Game.Fair κ z.col)
    {b : Name Γ} {s leaf w f} {π : Proof} (hf : f = Common.Hop.eval g (z.commit b)) (hπ : π ∈ (fixed g (z.prove f b s leaf w)).support) (shown : ∃ p, π.shown p ≠ none) :
    fixed g (Argument.rebuilt b s f.digest leaf (Argument.crateBytes π)) = .pure (some π) := by
  subst hf
  have nonce := Argument.nonce_lt g hπ
  obtain ⟨tree, test, -⟩ := eval_commit g z b
  generalize Common.Hop.eval g (z.commit b) = f at *
  obtain ⟨tr, te, dg⟩ := f
  dsimp only at tree test
  obtain ⟨t, ht⟩ : ∃ t, Honest.startOf z ⟨tr, te, dg⟩ b s leaf w = t := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, quotientsOf g z t = q := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, g (.points t q) = e := ⟨_, rfl⟩
  obtain ⟨n, u, hu, hn⟩ := mem_prove g hπ ht hq he
  have done := work_done g t q (valuesOf z e) (2 ^ 20) n
  rw [hu] at done
  obtain ⟨p₀, hp₀⟩ := shown
  obtain ⟨inj, ne⟩ := points_ok (he ▸ drawn (.points t q))
  replace done := done (Finset.ne_empty_of_mem (a := p₀) (by_contra fun c => hp₀ (by rw [hn]; exact if_neg c)))
  dsimp only at hn
  subst hn
  have g₁ : (b, s, dg, leaf, tr.top, te, t.2.2.2.2.2.2) = t := by subst ht; rfl
  refine Argument.recovers.2 Γ g b s dg _ _ _ tr (by rw [fixed_eval g (noDraw_grow noDraw_node _ _), ← tree]) rfl nonce ?_ (fun p => ?_) fun p v hv => ?_
  · exact Argument.card_places (drawn _)
  · dsimp only
    rw [g₁, done]
    split <;> simp [*]
  · dsimp only at hv ⊢
    split at hv
    swap; · cases hv
    cases hv
    have vals := Honest.leafValues_true z fair.2.2 (g (.degree b tr.top)) inj ne p
    rw [← test] at vals
    rw [g₁, he, show Fin.ofNat 8192 p = p from Fin.ext (Nat.mod_eq_of_lt p.2)]
    exact ⟨rfl, congrArg (fun l => g (.leaf b p l (z.salt p))) vals⟩
theorem keyed_fair {x : Sealed} (h : x ∈ (sealing 0).support) (κ) : Glaze.Game.Fair κ (x.keyed κ).col :=
  (Streams.fair_keyed _ _).2 (Honest.fair_of_mem (columns.1 0) h)
theorem pure_inj {α : Type} {a b : α} (h : PMF.pure a = PMF.pure b) : a = b := (PMF.mem_support_pure_iff _ _).1 (h ▸ (PMF.mem_support_pure_iff a a).2 rfl)
attribute [local irreducible] Common.NoDraw Sealed.commit Sealed.prove Proof.check HashTree.grow Common.Hop.eval Sealed.keyed in
theorem prove_good {g : Y.Tables} (hg : Y.Drawn g) (fin : ∀ t q v n, g (.inl (.inr (.inr (.finish t q v n)))) = (0, Reach.places)) {X φ} (R : ReadsAll X g φ 0) {V} (hV : Vets g (V X.H)) {d}
    {i : Party Y.ρ} {S t st id h r M} {p : Pool}
    (L : Live g i S t st id h r M p) (key : st.1.1.1.2.2.key = d.2.2.key) (hB : M.B = h.blocks) {drawn bd pick c T} (seed : B32) (b0 : 0 < p.blocks)
    (K0 : 0 < Y.ρ.K) (hs : p.state[0]! = .bound drawn bd) (hc : pick = chal c) (hter : ∀ k, |c k| ≤ 1) (ht : p.toss = some T)
    (P : ∀ (e : Entry) (dir : Fin 257 → ℤ) ct x, e.κ = Y.Δ.shape (Y.Δ.rest d.2.2.key S i) → p.fixed[0]! = ⟨.ofFn dir, .ofFn e.a, e.j.val, e.j'.val⟩ →
      field x = bd.scores[0]! → field (r.coins 0).1 = p.coins[0]!.e → Leaf.Proves (e, (r.coins 0).1, (r.coins 0).2.1)
        (⟨0, ct, c, g (.inl (.inr (.inl (.inr (.tossOut r.seed i 0))))), r.lam, x, (r.coins 0).link r.lam⟩ : FullClaim Y.G)
        ((drawn[0]!.1.rho + 2 ^ 53) / 2 ^ 54)) {values s}
    (hl : X.leaf (context p.id i 0) p.seeds[0]! ((keyFor X d i S).before p.fixed[0]! p.coins[0]!) = some (some values))
    (hst : p.statement (programsFor X d i S fun _ => 0) (Y.numbers X d.1) T i 0 0 pick bd.content bd.scores[0]! (p.coins[0]!.link T.lambda)
      p.digests[0]! values = some s) :
    ∃ π, (X.recode φ V).prove s ((keyFor X d i S).before p.fixed[0]! p.coins[0]!) ((drawn[0]!.1.rho + 2 ^ 53) / 2 ^ 54 % 2 ^ 32).toNat p.seeds[0]! (str seed) =
      some (some π) ∧ π.length < 2 ^ 30 ∧ V X.H s π = some true := by
  have at' := L.stages 0 b0
  rw [hs] at at'
  obtain ⟨ct, stored, sampled, hct⟩ : ∃ ct : Dig, Stored g i (Y.Δ.shape (Y.Δ.rest st.1.1.1.2.2.key S i)) p id r st.2 M 0 ∧ Sampled id st.2 0 drawn ∧
      str ct = bd.content := by
    revert at'
    cases h.stage 0 <;> first | exact fun a => ⟨_, a.1, a.2.1, a.2.2.2.1⟩ | exact fun a => a.elim
  have lk := L.link
  rw [L.tag.2.1.1 (by rw [ht]; rfl)] at lk
  obtain ⟨⟨seedE, lamE⟩, -⟩ := lk.2 T ht
  obtain ⟨⟨sd, f, s1, s2, s3, s4, s5⟩, s6⟩ := stored
  obtain ⟨co, sa, e, dir, -, eκ, fit, val, fx, -⟩ := s6 0 K0
  obtain ⟨-, -, r0, r1⟩ := sampled 0 K0
  have s5 := s5 0 K0
  simp only [zero_mul, Nat.add_zero] at co sa val fx s5
  rw [key] at eκ s2 s3 s5
  let cl : FullClaim Y.G := ⟨0, ct, c, g (.inl (.inr (.inl (.inr (.tossOut r.seed i 0))))), r.lam, field.symm bd.scores[0]!, (r.coins 0).link r.lam⟩
  obtain ⟨rad, hr, hr'⟩ : ∃ rad : ℕ, (drawn[0]!.1.rho + 2 ^ 53) / 2 ^ 54 = rad ∧
      ((drawn[0]!.1.rho + 2 ^ 53) / 2 ^ 54 % 2 ^ 32).toNat = rad := ⟨((drawn[0]!.1.rho + 2 ^ 53) / 2 ^ 54).toNat, by omega, by omega⟩
  have be : (keyFor X d i S).before p.fixed[0]! p.coins[0]! = before (M.values 0) := by
    rw [fx, ← co, val, Key.before, show (keyFor X d i S).kappa.toList.take 128 = _ from kappa_take _, ← eκ]
    simp only [before, coin]
  have xκ : (M.values 0).1.κ = Y.Δ.shape (Y.Δ.rest d.2.2.key S i) := by rw [val]; exact eκ
  have lt : 0 < M.B * Y.ρ.K := Nat.mul_pos (by rw [hB, ← L.named.2.2.2]; exact b0) K0
  have pr : (M.values 0).Proves cl rad := by rw [val, ← hr]; exact P e dir ct _ eκ fx (RingEquiv.apply_symm_apply ..) (congrArg (·.e) co)
  have leaf : X.leaf (context p.id i 0) p.seeds[0]! (before (M.values 0)) = some (some (leafList (M.leaf 0).1)) := by
    rw [L.named.1, s1, s5, ← xκ]
    exact (R.opens (id, i, 0) sd _ (by norm_num)).trans (by rw [if_pos (val ▸ fit)])
  rw [be, leaf] at hl
  cases hl
  obtain rfl : s = statement (Y.numbers X d.1) (id, i, r.own.1) cl (str (widen f.digest)) (leafList (M.leaf 0).1) := by
    rw [← hct, hc, ← co, ← lamE, ← Late.link_eq, s4, ← RingEquiv.apply_symm_apply field bd.scores[0]!,
      Reach.statement_at (root := r.own.1) R L.named.1 seedE.symm lamE.symm] at hst
    exact (Option.some.inj hst).symm
  have able := And.intro lt (And.intro pr (complete cl _ rad pr))
  generalize hz : sealedAt g (id, i, 0) sd (Y.Δ.shape (Y.Δ.rest d.2.2.key S i)) = z at s2 s3 s5
  obtain ⟨π, p1, p2, p3, p4, p5⟩ := prove_now (g := argued g) fin z f (id, i, 0) cl.shown (M.leaf 0).1 ((M.values 0).witness able.2.2.choose)
    (g (.inr (.start seed (id, i, 0) ⟨0, K0⟩)))
  have ho : fixed (argued g) (feed (fun _ => g (.inr (.start seed (id, i, 0) ⟨0, K0⟩))) (M.prove id i cl rad) 0) = .pure (some ⟨(M.leaf 0).1, (M.leaf 0).2,
      M.tree.path (Glaze.Game.depth Y.G M.B) (M.B + 0), widen f.digest, M.tree.path (Glaze.Game.depth Y.G M.B) 0, π⟩) := by
    unfold Made.prove
    dsimp only [cl]
    rw [dif_pos able, Nat.zero_div, s2, Option.elim_some]
    erw [feed_map, fix_map, p1, PMF.pure_map]
  have := R.proves d.1 (id, i, r.own.1) cl sd seed M ⟨0, K0⟩ f rad
  dsimp only [cl] at this
  rw [Nat.zero_div, xκ, hz] at this
  have ef : f = Common.Hop.eval (argued g) (z.commit (id, i, 0)) := by
    exact pure_inj (s3.symm.trans (Common.Hop.fixed_eval _ (Honest.noDraw_commit (Γ := Y.G) z (id, i, 0))))
  have fair : Glaze.Game.Fair (M.values 0).1.κ z.col := by
    rw [← hz, xκ]
    exact keyed_fair (hg (.inr (.block sd (id, i, 0)))) _
  refine ⟨Argument.crateBytes π, ?_, (Argument.crate_short π).trans (by norm_num), ?_⟩
  · show (X.prove _ _ _ _ _).map _ = _
    rw [be, hr', s1, this _ (by norm_num) (Nat.zero_mod _).symm lt s2 s3 s5 ho]
    exact congrArg (fun w => some (some w)) (φ.toCrate_enc π)
  refine (hV X d.1 (id, i, r.own.1) cl _ _ _ (by show 0 / _ < _; norm_num) (by show 0 < _; norm_num) (twist_small hg r.seed i 0)).trans
    (congrArg some (decide_eq_true ⟨π, ?_, ?_⟩))
  · rw [Honest.narrow_widen]
    dsimp only [cl]
    rw [Nat.zero_div]
    rw [s5] at p2 ⊢
    exact rebuilt_honest _ (fun y => hg (.inl (.inr (.inr y)))) fair ef p2 p4
  rw [Honest.narrow_widen, Common.Hop.fixed_eval _ (Honest.noDraw_check ..)]
  refine congrArg _ (eq_true ?_)
  dsimp only [cl]
  rw [Nat.zero_div, ef]
  rw [ef, s5] at p2
  rw [s5]
  exact Honest.block_complete _ honestGaps points (fun y => hg (.inl (.inr (.inr y)))) z fair _ _ _ _ hter
    ((Honest.witness_eq fair _).symm ▸ able.2.2.choose_spec.1) p2 p4
end Relay

end Refine.Glaze.Play
