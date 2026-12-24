import Refine.Glaze.Statement.Joined
import Refine.Glaze.Proof.Parts.Latent
import Refine.Glaze.Proof.Parts.Score
import Refine.Glaze.Proof.Parts.Rows
import Refine.Glaze.Proof.Rotation
import Refine.Glaze.Proof.Steer
import Refine.Glaze.Proof.Nonce
import Refine.GlazeProof.Main
/-! # The crate's own code meets the premises -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

theorem of_ok {α} {x : Result α} {P : α → Prop} {a} (h : x ⦃ P ⦄) (e : x = .ok a) : P a := by
  rw [e] at h; exact (spec_ok _).1 h

/-- What the proofs read of a group, but for its steering. -/
structure Formed [Ext] (g : session.Group) (A : MatrixOf g) (L : Argument.Level) : Prop where
  sized : Derives g.row g.derived ∧ Sized g.row g.derived
  key : PublicIs g A ∧ (setting g).k ≤ g.public.t0.length ∧ ∀ x ∈ g.public.t0.val, Small 40 (ip x)
  samplers : nonce.Samplers.new g.derived = .ok g.samplers
  proof : L ∈ Argument.levels ∧ Argument.ParamsIs g.proof L
  perBlock : g.per_block.val ≤ 2 ^ 10
section
variable [Ext] {g : session.Group} {A : MatrixOf g} {L}
theorem Made.sized (m : Made g A L) : Derives g.row g.derived ∧ Sized g.row g.derived :=
  of_ok (P := fun d => Derives g.row d ∧ Sized g.row d) (rowsHold.1 _ m.row) m.derived
theorem Made.formed (m : Made g A L) : Formed g A L := ⟨m.sized, m.key, m.samplers, m.proof, m.perBlock⟩
theorem Formed.salt (m : Formed g A L) : g.proof.salt_bytes.val < 2 ^ 10 := by
  have := m.proof.2.salt
  have h := m.proof.1
  simp only [Argument.levels, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> rw [this] <;> decide
theorem Formed.ok (m : Formed g A L) : (setting g).Ok g := by
  refine rowsHold.2.1 g m.sized.2 m.perBlock ?_ m.salt
  rw [m.key.1.pk]; cases g.row.format <;> decide
theorem Formed.cell (m : Formed g A L) : g.derived.cell.val = 8184 ∧ (setting g).bits = 10 ∨ g.derived.cell.val = 4092 ∧ (setting g).bits = 11 := by
  have h := m.sized.1.format.2.2
  have e : (setting g).bits = g.row.cell_bits.val := rfl
  rcases m.sized.2.sizes.1 with c | c <;> rw [c] at h e
  · exact .inl ⟨h.trans (by decide), e⟩
  · exact .inr ⟨h.trans (by decide), e⟩
theorem Formed.groupIn (m : Formed g A L) : Nonce.GroupIn g A := by
  refine ⟨m.samplers, ⟨m.sized.1.format.1, m.key.1.format⟩, m.key.1.matrix, ?_⟩
  rcases m.cell with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> decide
omit [glaze.Ext] in
theorem steers_at (p : fips.Public) (f) (e : p.format = f) (A : Vector (Vector Fips204.Rq (par (setOf f)).l) (par (setOf f)).k)
    (dev cell : I64) (hA : Mldsa.IsMatrix p.a A) (ht : (par (setOf f)).k ≤ p.t0.length ∧ ∀ x ∈ p.t0.val, Small 40 (ip x))
    (hd : 0 ≤ dev.val ∧ dev.val < 2 ^ 17) (hc : 0 ≤ cell.val ∧ cell.val < 2 ^ 14) : steer.Table.new p dev cell ⦃ table =>
      ∀ mu (x : Slice (Std.Array U16 256#usize)) (T : Usize), T.val < 2 ^ 16 → steer.steer table mu x T ⦃ r => r.map pickOf =
        Steering.steer (Steering.keyOf f A (p.t0.val.map ip) dev.val cell.val) (bytes mu.val) (cellsOf x.val) T.val ⦄ ⦄ := by
  subst e; exact (steers p A dev cell ⟨hA, ht, hd, hc⟩).1
theorem Formed.table (m : Formed g A L) : (0 ≤ g.row.dev2.val ∧ g.row.dev2.val < 2 ^ 17) ∧
    0 ≤ g.derived.cell.val ∧ g.derived.cell.val < 2 ^ 14 := by
  have := m.sized.2.sizes
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rcases m.cell with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a] <;> decide
theorem Made.cell (m : Made g A L) : g.derived.cell.val = 8184 ∧ (setting g).bits = 10 ∨ g.derived.cell.val = 4092 ∧ (setting g).bits = 11 :=
  m.formed.cell
theorem Made.ok (m : Made g A L) : (setting g).Ok g := m.formed.ok
end

theorem joined_with [Ext] {g A L K Z F} (hw : Words64) (m : Formed g A L) (hk : (keyOf K).Ok)
    (hin : Nonce.KeyIn (setting g).l (setting g).k (Nonce.restOf K.tested)) (hz : Proves g.proof Z)
    (hs : SteersAs g.steering (Steering.keyOf g.row.format A (g.public.t0.val.map ip) g.row.dev2.val g.derived.cell.val F)) :
    Premises g K (ownWith g A L K Z F) ranges := by
  unfold ownWith
  have hb := Nonce.builds
  have hy := Nonce.yields
  have sc := m.sized.2.scaled.1
  refine ⟨hw, m.ok, hk, ?_, ?_⟩
  · refine ⟨fun f i x hx => (fixes.2 f i x (by simpa only [own] using hx)).1, fun x h => by simp only [ranges] at h; exact h.2.2, fun s i k x hx => ?_, fun r _ x hx => ?_,
      fun x s r f i h1 h2 y e => ?_, fun x h => ?_, fun x f i h y e => ?_, fun kc x h1 h2 => pads.2 g.derived kc x sc h1 (by unfold sq; exact h2),
      fun θ f i h y e => (dithers.2 θ f i h y e).1, fun mu x t y e => (picks _ _ _ _ _ _ _ _ _ y e).1.2.2.2.1,
      hz.lengths.1, hz.lengths.2⟩
    · simp only [own, Option.mem_def] at hx
      split at hx
      · exact expand_range ‹_› hx
      · cases hx
    · simp only [own, Option.mem_def, Option.some.injEq] at hx
      exact hx ▸ matrix_length _ _
    · cases e; exact (drawsLatent.2 x s r f i h1 h2).1
    · simp only [ranges] at h
      exact ⟨h.1, by rw [abs_lt]; omega⟩
    · have c : g.derived.cell.val.toNat * 2 ^ (setting g).bits = q - 1 := by
        rcases m.cell with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> decide
      obtain ⟨-, a, b, -, -, -, c, d⟩ := hy _ _ _ A _ _ x f i hin c h y e
      exact ⟨a, b, c, d⟩
  · refine ⟨rfl, rfl, by obtain ⟨f1, -⟩ := fixes; simp only [own]; with_reducible exact f1, fun s i k hs => ?_, fun r h => rounded_spec hw r h, fun d f i x s r a b c e e' => ?_,
      fun fit => hb g A K _ hw m.ok m.groupIn fit hin, fun kc x a b => pads.1 g.derived kc x sc a (by unfold sq; exact b), dithers.1,
      fun mu x t _ _ ht => ?_, hz.blockCommit, hz.leaf, fun c k x s a b e e' => ?_, hz.prove, fun st π a b => ?_⟩
    · have := expand_runs hw s i k hs
      simp only [own]
      rwa [if_pos (by simpa using hs)]
    · refine Runs.some (spec_mono (drawsLatent.1 d f i x s r a b c e e') ?_)
      rintro ⟨y, d'⟩ ⟨h1, h2⟩
      have h3 := congrArg Prod.fst h1
      have h4 := congrArg Prod.snd h1
      exact ⟨h3, h4 ▸ h2⟩
    · exact hs mu x t ht
    · exact Argument.refines.2.1 L m.proof.1 _ m.proof.2 c k x _ s (Holds.of b) (by omega) (by omega) (by omega)
    · have := Argument.refines.1 hw L m.proof.1 _ m.proof.2 st a π b
      show Runs _ (Argument.accepts cshake L _ _) _
      unfold Argument.accepts
      cases e : Argument.verify cshake L (input st) (bytes π.val) with
      | none => rw [e] at this; exact this
      | some y => rw [e] at this; exact spec_mono this fun r hr => by simp [hr]
theorem own_none (g A L K Z) : ownWith g A L K Z none = own g A L K Z := by simp only [ownWith, own]
theorem joined : Joined := by
  intro _ g A L K Z hw m hk hin hz
  rw [← own_none]
  have s := of_ok (steers_at _ _ m.key.1.format A _ _ m.key.1.matrix m.key.2 m.formed.table.1 m.formed.table.2) m.steering
  exact joined_with hw m.formed hk hin hz s

end Refine.Glaze
