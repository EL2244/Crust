import Refine.GlazeNamed.Witness.Reach.Score
/-! # Prove -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
namespace Reach
variable {o : Out} {w : Twist .spec} {z : Sealed} {K : Calls Y₀} {pub : Public × Pair} {dealt : Party row → Public × Ledger Y₀.G × Vault Y₀.G}
  (all : ∀ y, Coupled K (table o w z) pub dealt y) (hg : Y₀.Drawn (table o w z))
theorem feed_some {Y : Setup} {g : Y.Tables} {M : Glaze.Game.Made} {id i} {s : FullClaim Y.G} {r v op zf} (lt : s.n < M.B.size)
    (P : (M.values s.n).Proves s r) (hb : M.block (s.n / M.B.K) = some zf)
    (h : fixed (argued g) (feed (β := Fin (2 ^ 63)) v (M.prove id i s r) 0) = .pure op) : op ≠ none := by
  rintro rfl
  unfold Made.prove at h
  dsimp only at h
  rw [dif_pos ⟨lt, P, Glaze.Game.Argument.complete s _ r P⟩, hb, Option.elim_some] at h
  have : ∀ {α} (q : Code₃ Y.G α) (k : α → Opening), fixed (argued g) (feed (β := Fin (2 ^ 63)) v (q >>= fun a => pure (some (k a))) 0) ≠ .pure none :=
    fun q k e => by
      rw [show (q >>= fun a => pure (some (k a))) = (fun a => some (k a)) <$> q from rfl, feed_map, fix_map] at e
      obtain ⟨_, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 (e ▸ (PMF.mem_support_pure_iff none none).2 rfl)
      cases e
  exact this _ _ h
theorem leaf_opens {Y : Setup} {g : Y.Tables} {X φ B n H} (R : ReadsAll X g φ B) {d} {i : Party Y.ρ} {S t st id h r M} {p : Pool}
    (L : Live g H i S { B with blocks := n } t st id h r M p) (key : st.1.1.1.1.2.2.key = d.2.2.key) (hB : M.B = ⟨n, B.K⟩)
    {drawn bd pick c T sent seed a} (b0 : 0 < p.blocks)
    (K0 : 0 < B.K) (hs : p.state[0]! = .bound drawn bd) (h0 : bd.picks[0]! = some pick) (hc : pick.c = chal c) (ht : p.toss = some T)
    (ok : sent[p.place]! = bd.scores[0]! ∧ InWindow (Y.numbers X d.1 B) sent)
    (P : ∀ (e : Entry) (dir : Fin 257 → ℤ) ct x, e.κ = Y.Δ.shape B.row (Y.Δ.rest d.2.2.key S i) → p.fixed[0]! = ⟨.ofFn dir, .ofFn e.a, e.j.val, e.j'.val⟩ →
      field x = bd.scores[0]! → field (r.coins 0).1 = p.coins[0]!.e → Leaf.Proves (e, (r.coins 0).1, (r.coins 0).2.1)
        (⟨0, ct, c, g (.inl (.inl (.inr (.inl (.inr (.tossOut r.seed i 0)))))), r.lam, x, (r.coins 0).link r.lam, B.row⟩ : FullClaim Y.G)
        ((drawn[0]!.1.rho + 2 ^ 53) / 2 ^ 54)) :
    ¬ Honest.Refuses (p.openLeaf (programsFor X d i S B fun _ => 0) (Y.numbers X d.1 B) (keyFor X d i S B) 0 0 drawn[0]!.1.rho bd sent (str (n := 32) seed)) a := by
  have at' := L.stages 0 b0
  rw [hs] at at'
  obtain ⟨ct, stored, sampled, hct⟩ : ∃ ct : Dig, Stored g i { B with blocks := n } (Y.Δ.shape B.row (Y.Δ.rest st.1.1.1.1.2.2.key S i)) p id r st.1.2 M 0 ∧
      Sampled { B with blocks := n } id st.1.2 0 drawn ∧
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
  let cl : FullClaim Y.G := ⟨0, ct, c, g (.inl (.inl (.inr (.inl (.inr (.tossOut r.seed i 0)))))), r.lam, field.symm bd.scores[0]!, (r.coins 0).link r.lam, B.row⟩
  obtain ⟨rad, hr, hr'⟩ : ∃ rad : ℕ, (drawn[0]!.1.rho + 2 ^ 53) / 2 ^ 54 = rad ∧
      ((drawn[0]!.1.rho + 2 ^ 53) / 2 ^ 54 % 2 ^ 32).toNat = rad := ⟨((drawn[0]!.1.rho + 2 ^ 53) / 2 ^ 54).toNat, by omega, by omega⟩
  obtain ⟨op, ho⟩ := fixed_still (argued g) _ (still_fed (fun _ => g (.inl (.inr (.start seed (id, i, 0) 0)))) _ (only_prove M id i cl rad) 0)
  have be : (keyFor X d i S B).before p.fixed[0]! p.coins[0]! = before (M.values 0) := by
    rw [fx, ← co, val, Key.before, show (keyFor X d i S B).kappa.toList.take 128 = _ from kappa_take _, ← eκ]
    simp only [before, coin]
  have xκ : (M.values 0).1.κ = Y.Δ.shape B.row (Y.Δ.rest d.2.2.key S i) := by rw [val]; exact eκ
  have lt : 0 < M.B.size := by rw [hB]; exact Nat.mul_pos (b0.trans_eq L.named.2.2.2) K0
  have some' : op ≠ none := feed_some (s := cl) lt (by
    rw [val, ← hr]; exact P e dir ct _ eκ fx (RingEquiv.apply_symm_apply ..) (congrArg (·.e) co)) (by rw [Nat.zero_div]; exact s2) ho
  have leaf : X.leaf (context p.id i 0) p.seeds[0]! (before (M.values 0)) = some (some (leafList (M.leaf 0).1)) := by
    rw [L.named.1, s1, s5, ← xκ]
    exact (R.opens (id, i, 0) sd _ (by norm_num)).trans (by rw [if_pos (val ▸ fit)])
  intro k
  obtain ⟨-, s, hst, k⟩ := Honest.openLeaf_err (values := leafList (M.leaf 0).1) h0 ok ht (by simp only [zero_mul, Nat.add_zero, be]; exact leaf) k
  simp only [zero_mul, Nat.add_zero, be, hr'] at hst k
  have stm : s = statement (Y.numbers X d.1 B) (id, i, r.own.1) cl (str (widen f.digest)) (leafList (M.leaf 0).1) := by
    obtain ⟨w1, rot, w2, -, w3⟩ := R.gives (.inl (.inr (.inl (.inr (.tossOut r.seed i 0))))) (by norm_num)
    have sh (x y z) : shifts (programsFor X d i S B fun _ => 0).H x y z = shifts X.H x y z := by
      rw [shifts, shifts, stream_other _ _ _ _ _ _ (by decide)]
    unfold Pool.statement at hst
    simp only [sh] at hst
    simp only [zero_mul, Nat.add_zero, programsFor, keyFor, ← seedE, show Rotation.expand _ _ _ _ = _ from w2, Option.bind_eq_bind,
      Option.bind_some, Option.mem_def, Option.pure_def, Option.some.injEq] at hst
    rw [← hst, ← w1]
    simp only [w3, statement, cl, Nat.zero_div, hc, Late.chal_list, ← hct, ← lamE, s4, L.named.1, RingEquiv.apply_symm_apply, ← co, ← Late.link_eq]
    rfl
  have := R.proves d.1 (id, i, r.own.1) cl sd seed M f rad op
  dsimp only [cl] at this
  rw [Nat.zero_div, Nat.zero_mod, xκ] at this
  have := this (by norm_num) rfl (by rw [hB]) lt s2 s3 s5 ho
  rw [stm, s1] at k
  exact some' (Option.map_eq_none_iff.1 (Option.some.inj (this.symm.trans k)))
theorem proves_still (keys : Keys (Y := Y₀) dealt) {c} (fit : JointTest.Fit c) {e : Entry} {dir : Fin 257 → ℤ} {E x : Score} {y ct lam}
    (hw : w.shift = 0 ∧ w.shift' = 0) (eκ : e.κ = Y₀.Δ.shape 17 (Y₀.Δ.rest (dealt me).2.2.key Finset.univ me))
    (fx : still = ⟨.ofFn dir, .ofFn e.a, e.j.val, e.j'.val⟩) (hx : x = E + (units₀ : Score)) :
    Leaf.Proves (e, E, y) (⟨0, ct, c, w, lam, x, fun j => y j + lam j * E, 17⟩ : FullClaim Y₀.G) ((rho₀ + 2 ^ 53) / 2 ^ 54) := by
  obtain ⟨-, ea, ej, -⟩ := Fixed.mk.inj fx
  rw [zeros_eq] at ea
  have ea : e.a = fun _ => 0 := (List.ofFn_injective ea).symm
  have ej : e.j = 0 := (ZMod.val_eq_zero _).1 ej.symm
  have top : e.top (Y₀.G.row 17) w c = 0 := by simp [Entry.top, ea]
  have sh : e.shell w = 0 := by rw [Entry.shell, ej, hw.1]; rfl
  have k := keys.passes me _ mine
  have lo := ends_zero
  have := rho_near
  have := units_near
  have := row_half
  refine ⟨⟨⟨fun t => by rw [ea]; norm_num, eκ ▸ k.1, by simp [ea], ?_, by rw [top]; norm_num⟩, ?_, ?_, units₀ + row.half, ?_, ?_⟩, fun _ => rfl⟩
  · rw [Entry.room, eκ]; exact sub_nonneg.2 (Prem.room row_mem k.2 fit)
  · rw [sh, Set.mem_Icc]; omega
  · rw [sh, Set.mem_Icc]; omega
  · rw [slack, abs_le]; omega
  · show x - E + _ = _
    rw [top, hx, show Y₀.G.row 17 = row from rfl]; push_cast; ring
end Reach

end Refine.Glaze.Play
