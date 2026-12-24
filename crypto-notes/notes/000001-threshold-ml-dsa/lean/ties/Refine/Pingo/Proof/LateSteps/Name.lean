import Refine.Pingo.Proof.LateSteps.Stands
import Refine.Pingo.Proof.Draws.Joined
/-! # Name, the rules of the text and the own draws -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace Late
open Refine.Pingo.Bound (Kind Wait Free State)
open Refine.Pingo.Bound (bind_ok needs)
theorem name_step {Γ : Family} [Keys] (hw : Words64) (key : key.bound.Key) (hf : key.form = .Late) {K : Signer Γ} (hk : IsKey key.inner.val K) (O live)
    (request : Slice U8) (most : engine.Layout) (fresh) : Runs (session.bound.Pool.name key request most fresh)
      (Bound.opens K (most.blocks.val, most.attempts.val) (bytes key.build.val) (bytes fresh.val) (bytes request.val)).run (Res fun r y =>
        bytes r.2.val = y.1.1 ∧ (0 < y.1.2.1.1 * y.1.2.1.2 ∧ y.1.2.1.1 * y.1.2.1.2 ≤ 2 ^ 16 ∧ y.1.2.1.1 < 2 ^ 16 ∧ y.1.2.1.2 < 2 ^ 16) ∧
        StandsAt { K with blocks := y.1.2.1.1, size := y.1.2.1.2 } O live key.inner.val r.1 (y.1.2.2, none)) :=
  @Bound.name_step Γ _ kind hw key hf K hk O live request most fresh

theorem rules : Rules := by
  intro Γ K O D
  refine ⟨fun request s out y e => ?_, fun sum s y e => ?_, fun _ _ _ => rfl, fun x tr m b u y s r => ⟨fun e => ?_, fun e => ?_, fun e => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨z, e1, e⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨w, e2, rfl⟩ := Option.map_eq_some_iff.1 e1
    obtain ⟨v, e3, rfl⟩ := Option.map_eq_some_iff.1 e2
    rcases v with a | v
    · cases e
    obtain ⟨x, tr, m, g⟩ := (show Yields (K.ready s.1) fun r => ∃ x tr m, r.2 = .ready x tr m from by
      cases s.1 <;> first | exact .throw | skip
      unfold Signer.ready
      repeat' first | exact .pure ⟨_, _, _, rfl⟩ | refine .bind fun _ => ?_) _ _ e3
    dsimp only at e
    rw [g] at e
    cases e
    exact ⟨_, _, _, rfl⟩
  · obtain ⟨⟨st, h⟩, _ | w⟩ := s
    · cases e
    cases w <;> first | cases e | skip
    simp only [echo] at e
    split_ifs at e with a b <;> cases e
    exact ⟨_, _, _, rfl, rfl, b⟩
  · refine (show Yields (commit K O D x tr b u y) fun r => y.rank = 0 ∧ r.2.rank = 1 from ?_) _ _ e
    cases y <;> first | exact .throw | (unfold commit; repeat' first | exact .pure ⟨rfl, rfl⟩ | refine .bind fun _ => ?_)
  · refine (show Yields (prove K O x tr b y) fun r => 2 ≤ y.rank ∧ y.rank ≤ 3 ∧ r.2.rank = 4 from ?_) _ _ e
    cases y <;> first | exact .throw | (unfold prove; try unfold Bound.prove
                                        repeat' first | exact .pure (by simp [Bound.Held.rank]) | refine .bind fun _ => ?_)
  · refine (show Yields (answer K O x tr m b y) fun r => r.2 = .used from ?_) _ _ e
    unfold answer
    repeat' first | exact .throw | exact .pure rfl | refine .bind fun _ => ?_ | split
  · obtain ⟨_, _, e0, e⟩ := bind_ok e
    cases e0
    obtain ⟨k, _, e1, e⟩ := bind_ok e
    have ek : k = number (s.take 2) := by rw [run_num] at e1; split at e1 <;> cases e1; rfl
    cases y <;> first | cases e | skip
    · obtain ⟨_, _, e2, -⟩ := bind_ok e
      exact .inl ⟨_, by rw [← ek, needs _ _ _ _ e2]⟩
    · obtain ⟨_, _, -, e⟩ := bind_ok e
      obtain ⟨_, _, e2, -⟩ := bind_ok e
      obtain ⟨w, hw, g⟩ := needs _ _ _ _ e2
      cases hw
      exact .inr ⟨_, _, _, rfl, g⟩

theorem array_of (ρ : List ℤ) (l : ρ.length = 16) (h : InShells ρ) : ∃ a : Std.Array I128 16#usize, ints a.val = ρ := by
  have b (i : Fin 16) : ∃ x : I128, x.val = ρ[i.val]! := by
    have := shell_range h i.2
    generalize ρ[i.val]! = z at this
    exact ⟨⟨BitVec.ofInt _ z⟩, by
      show (BitVec.ofInt 128 z).toInt = z
      rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)⟩
  choose f hf using b
  refine ⟨.make 16#usize (List.ofFn f) (by simp), List.ext_getElem (by simp [ints, l]) fun i h1 h2 => ?_⟩
  have := hf ⟨i, l ▸ h2⟩
  rw [getElem!_pos ρ i h2] at this
  simp only [ints, List.getElem_map, Array.make_val, List.getElem_ofFn, this]
open Dr in
theorem joined : Joined := by
  intro _ hw key r O T S A hr ht hk
  have drew {x w} (h : (own O r T S (Fips204.toMat A)).Drew x w) : (∃ hat : Fin 257 → ℤ, IntsAre x.direction.val hat ∧ ∑ t, hat t ^ 2 ≤ (2 ^ 80 + 18) ^ 2 ∧
      x.u.val < 2 ^ 32) ∧ w.shift.val < 2 ^ 32 ∧ IsRotation w.rotation (T w) := by
    obtain ⟨⟨f, i, j, e⟩, tr, b, k, p, e'⟩ := h
    obtain ⟨⟨d, hd⟩, e⟩ := of_stream e
    obtain ⟨y, e, e1⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨r, h1, -, h2, -, h3⟩ := runs_some (Pingo.fixes hw d f i hd) e
    cases e1
    rw [← fixed_eq h1]
    exact ⟨⟨_, h1.1, h2, h1.2.2 ▸ h3⟩, ht tr b k p w e'⟩
  have lat {x w} (h : (own O r T S (Fips204.toMat A)).Drew x w) (ρ : Std.Array I128 16#usize) (hρ : InShells (ints ρ.val)) :
      latent.late.draw x ρ w ⦃ y => y = (ownDraws r T S (Fips204.toMat A)).latent x (ints ρ.val) w ∧ ∃ g : Fin 257 → ℤ,
        IsLatent y (Scores.shell (Scores.rank x.u.val w.shift.val), (ints ρ.val)[Scores.shell (Scores.rank x.u.val w.shift.val)]!, g) ∧ ∑ t, g t ^ 2 < 2 ^ 170 ⦄ := by
    obtain ⟨⟨hat, h1, h2, h3⟩, h4, h5⟩ := drew h
    have := (((radii hw).2 ρ hρ).2 x w hat (T w) h1 h2 h3 h4 h5)
    rw [← fn_of h1] at this
    exact spec_mono this fun y ⟨a1, a2⟩ => ⟨latent_eq a1, _, a1, a2⟩
  refine ⟨fun x ρ w h hρ => spec_mono (lat h ρ hρ) ?_, fun d f i n t l g v hd hn hg h lv rv => ?_⟩
  · rintro y ⟨a0, g, a1, a5⟩
    obtain ⟨s1, s2, s3⟩ := id a1
    dsimp only at s1 s2 s3
    refine ⟨a0, len_of s3, s1, by rw [s1]; exact s2, fun v hv => ?_⟩
    obtain ⟨t, e⟩ := mem_of a1.2.2 hv
    have := (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ t)).trans_lt a5
    exact e ▸ abs_lt_of_sq_lt_sq (this.trans (by norm_num)) (by norm_num)
  · obtain ⟨p1, p2, p3⟩ := hk n t hn
    obtain ⟨x, ρ, w, h, hρ, lρ, rfl⟩ := h
    obtain ⟨a, rfl⟩ := array_of ρ lρ hρ
    obtain ⟨l, -, e, G, hl, a5⟩ := spec_imp_exists (lat h a hρ)
    rw [← e] at hg ⊢
    obtain ⟨q1, q2⟩ := ((veils.2.2 hw).2 key.group.val r hr) A t (S n) d f i g G v p2 p3 hd (by rw [hg, ← show ints l.g.val = _ from hl.2.2]; exact List.map_take) a5 lv rv
    simp only [ownDraws, fn_of hl.2.2]
    refine runs_map ?_
    rcases e2 : nonceAt r (S n) (Fips204.toMat A) G (six v.val) f i with _ | z
    · exact q1 p1 e2
    refine Runs.some (spec_mono (q2 z e2) ?_)
    rintro ⟨r, d''⟩ ⟨b1, b2, b3, b4, b5, b6⟩
    refine ⟨b1, b2.ge.trans' (by norm_num), b5, fun p hp v hv => ?_, fun p hp v hv => ?_, ?_, funext fun k => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hp
      obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hv
      have ha' : a < 11 := by scalar_tac
      have hc' : c < 256 := by simpa using hc
      have := b4 ⟨256 * a + c, by omega⟩
      rw [← b3, Pingo.joined] at this
      dsimp only at this
      rw [show (256 * a + c) / 256 = a by omega, show (256 * a + c) % 256 = c by omega, getElem!_pos r.y.val a ha,
        getElem!_pos (r.y.val[a]).val c hc] at this
      exact this.trans (by norm_num)
    · have : v.val ∈ r.cells.val.flatMap (nats ·.val) := List.mem_flatMap.2 ⟨p, hp, List.mem_map_of_mem hv⟩
      rw [b6] at this
      obtain ⟨k, e⟩ := List.mem_ofFn.1 this
      exact e ▸ ZMod.val_lt _
    · dsimp only; rw [b6]
    · rw [← b3]; rfl

end Late
end Refine.Pingo
