import Refine.GyreHelpedBatch.Witness.Group
import Refine.GyreHelpedBatch.Main.Prepare
/-! # A preparer that reaches its sender, and what it refuses

The run is that of Witness/Group, and is not an honest one. -/
noncomputable section
namespace Refine.GyreHelpedBatch.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open prepare (Preparer)
open List (ofFn)

/-- Rounds in turn. -/
def turns [Streams] : Preparer → List (Slice U8) → Result Preparer
  | x, [] => ok x
  | x, b :: l => do let r ← x.round b; turns r.2 l
attribute [local irreducible] Circuit.groups Circuit.shows Circuit.size in
/-- **A preparer passes and gives its sender.** Before its first round it gives none. Under another `kid` in the key there is no preparer. Under
another `kid`, `ρ`, `t` or shape in the public value there is no preparer and no sender. The inner call `Sender::new` takes the same outputs under each valid key of the setting, so the
claims need its privacy. -/
theorem preparer_passes : Wide → ∃ (X : Streams) (O : Oracles) (P : Setting) (p : key.Public) (k : key.HelperKey)
    (y : HelperKey P) (task seed : Array U8 32#usize) (bs : List (Slice U8)) (x₀ x : Preparer) (s : hand_off.Sender) (v : alloc.vec.Vec U8),
    Draws X O ∧ IsPublic p P ∧ IsHelperKey k y ∧ P.m = 3 ∧
    Preparer.for_key p k task seed 1#usize = ok (some x₀) ∧ turns x₀ bs = ok x ∧ x.sender p = ok (some (s, v)) ∧
    x₀.sender p = ok none ∧ (∀ kid ≠ p.kid, Preparer.for_key p { k with kid := kid } task seed 1#usize = ok none) ∧
    (∀ p' : key.Public, p'.kid ≠ p.kid ∨ pinOf p' ≠ pinOf p →
      Preparer.for_key p' k task seed 1#usize = ok none ∧ ∀ r, x.sender p' = ok r → r = none) ∧
    ∀ k' (y' : HelperKey P), IsHelperKey k' y' →
      hand_off.Sender.new p k' s.kid s.rid x.engine.shape s.groups ⦃ r => ∃ z ∈ r, z.key = k' ⦄ := by
  intro W
  have hv : Valid ⟨3, 1, 1⟩ := ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide⟩
  let O : Oracles := ⟨0, 0, 1⟩
  obtain ⟨X, hX, -⟩ := (streamed W).2 O 0 ⟨fun _ => fail .panic, fun _ _ => fail .panic, fun _ _ => fail .panic⟩
  obtain ⟨rho, A, hA⟩ := GyreHelped.Witness.expands
  let P : Setting := ⟨(rho, Fips204.toMat A), 0, List.replicate 64 0, 2, 2, 3, 1, 1, 1, rfl, by decide, by decide⟩
  obtain ⟨p, hp⟩ := GyreHelped.Witness.exists_public P rfl ⟨A, hA, rfl⟩
  let y : HelperKey P := ⟨(0 : Fin 3), 0, fun _ => List.replicate 32 0, fun _ => List.replicate 32 0⟩
  obtain ⟨k, hk⟩ := exists_helperKey y (fun _ => rfl) fun _ => rfl
  let z : Array U8 32#usize := Array.repeat 32#usize 0#u8
  obtain ⟨R, h0, hR⟩ := prepared W X O hX P p hp k y hk 1#usize z z
  generalize hw : (⟨y.me, y.peer, P.kid, bytes z.val, bytes z.val, sizes P.k (1#usize).val,
    Circuit.groups (At P.k (helperPt y.me)) (1#usize).val P.a.2⟩ : Part ⟨P.m, P.h, P.k⟩ (Fin (1#usize).val → Circuit.Out P.k Fq)) = w at hR
  have sz : w.z = ⟨98416, 20532, 99952⟩ := by rw [← hw]; exact (Attempt.sizes_eq P.k (1#usize).val).trans (by simp [P])
  have wc : w.c = Circuit.groups (At 1 (helperPt (0 : Fin 3))) 1 P.a.2 := by rw [← hw]; rfl
  obtain ⟨bs, h1, h2⟩ := reach_any (w := w) (O := O) hv le_rfl (fun _ _ _ => rfl) (23 * 1 + 23)
    (fun τ => by rw [wc, ← hw, (asInGame.2.1 _ _).2.1]; exact Circuit.counts 1 1 _ _ τ)
    (fun τ => by rw [wc]; exact groups_few ..)
    (by rw [sz]; decide) (by rw [sz]; decide) (by rw [← hw]; simp [GyreHelped.Small])
  have go : ∀ (bs : List Bytes) x u, (∀ b ∈ bs, Small b) → R x u → (bs.foldl (fun y b => (y.round O w b).2) u).stage = .passed →
      ∃ ss x', turns x ss = ok x' ∧ x'.key = x.key ∧ ∃ r, x'.sender p = ok (some r) := fun bs => by
    induction bs with
    | nil =>
      intro x u _ h e
      obtain ⟨_ | r, er, c⟩ := WP.spec_imp_exists (hR x u h).2
      · exact absurd e c
      · exact ⟨[], x, rfl, rfl, r, er⟩
    | cons b bs ih =>
      intro x u hs h e
      obtain ⟨s, rfl⟩ := exists_slice (hs b List.mem_cons_self)
      obtain ⟨⟨r, x'⟩, e1, -, h'⟩ := WP.spec_imp_exists ((hR x u h).1 s (by simpa [GyreHelped.Small] using hs _ List.mem_cons_self))
      obtain ⟨ss, x'', a, b, c⟩ := ih x' _ (fun b hb => hs b (List.mem_cons_of_mem _ hb)) h' e
      refine ⟨s :: ss, x'', by rw [turns, e1, bind_tc_ok]; exact a, b.trans ?_, c⟩
      unfold Preparer.round at e1
      obtain ⟨_, -, e1⟩ := Preparing.bind_ok e1
      cases Preparing.ok_inj e1; rfl
  obtain ⟨_ | x₀, e₀, hx⟩ := WP.spec_imp_exists h0
  · exact hx.elim (absurd hv) (absurd · (by decide))
  obtain ⟨-, -, hx⟩ := hx
  obtain ⟨ss, x, et, ek, ⟨s, v⟩, es⟩ := go bs x₀ _ h1 hx h2
  have own := ownKey W
  have apart {kid pin p'} (ne : p'.kid ≠ p.kid ∨ pinOf p' ≠ pinOf p) (a : Pinned kid pin p) (b : Pinned kid pin p') : False :=
    ne.elim (· (b.1.symm.trans a.1)) (· (b.2.symm.trans a.2))
  refine ⟨X, O, P, p, k, y, z, z, ss, x₀, x, s, v, hX, hp, hk, rfl, e₀, et, es, ?_, fun kid ne => (own.1 ..).1 (.inl fun c => ne c.1.1),
    fun p' ne => ⟨(own.1 ..).1 (.inl fun c => apart ne (hk.pin.serves hp hk.kid) c.1), ?_⟩, fun k' y' hk' => ?_⟩
  · obtain ⟨_ | r, er, c⟩ := WP.spec_imp_exists (hR x₀ _ hx).2
    · exact er
    · cases c.1
  · rintro (_ | ⟨s', v'⟩) e
    · rfl
    · exact (apart ne ((own.2 x).2.2.2 p s v es).2.2.2.2 ((own.2 x).2.2.2 _ s' v' e).2.2.2.2).elim
  · rw [Preparing.sender_eq] at es
    obtain ⟨⟨_ | m, _⟩, -, es⟩ := Preparing.bind_ok es
    · cases Preparing.ok_inj es
    obtain ⟨g, -, es⟩ := Preparing.bind_ok es
    obtain ⟨_, -, es⟩ := Preparing.bind_ok es
    obtain ⟨_ | s', en, es⟩ := Preparing.bind_ok es <;> cases Preparing.ok_inj es
    obtain ⟨-, a, b, -⟩ := Preparing.new_fields en
    have kk : x.key = k := ek.trans ((own.1 ..).2 x₀ e₀).1
    have send := (sends O P p hX.toPlays hp).1
    have c := send k y x.engine.kid x.engine.rid x.engine.shape g.1 hk
    rw [← kk, en, WP.spec_ok] at c
    obtain ⟨c1, G, hG, eg, -⟩ := c
    rw [a, b, eg]
    obtain ⟨_ | z, ez, c⟩ := WP.spec_imp_exists (send k' y' x.engine.kid x.engine.rid x.engine.shape g.1 hk')
    · exact absurd ⟨c1, G, hG⟩ c
    · rw [ez]; exact (WP.spec_ok _).2 ⟨z, rfl, (Preparing.new_fields ez).1⟩
end Refine.GyreHelpedBatch.Witness
