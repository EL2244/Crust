import Moulin.Proof.Engine.EndCountCost
import Moulin.Proof.Majority.Link.StringLaw
import MoulinUnaided.Proof.Shared.LinkWitJoin
import MoulinUnaided.Proof.Whole.Flat.FullHost
import MoulinUnaided.Proof.Whole.Flat.OneRow
open Moulin.Engine MoulinUnaided.Engine.Witness MoulinUnaided.Whole.BaseView MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.CrsLayer.Any MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.ProtocolView
noncomputable section
namespace MoulinUnaided.Engine.Shared.Carry.Even
open Classical Finset MoulinUnaided.Engine.Witness.Walk MoulinUnaided.Engine.Witness.Enter
open _root_.Common (ofCoins Two)
open MoulinUnaided.Whole.SeedLayer (Taking lower)
open MoulinUnaided.Whole.CrsLayer (Block Tell oracles)
open MoulinUnaided.Whole.LatticeCommit (seenOf ComKeys)
open MoulinUnaided.Whole.DigestLayer.Carry (Twin Carries)
variable {G : Setup} {F : Face G} {α α' β : Type} {W : Keyed F α} {K : Taking F.numbered α'} {ρ : Rules G}
  {OK : (z : W.K.Z) → W.K.V z} {OK' : (z : K.Z) → K.V z} {OG : Point G → Val G} {b₀ : Block} {s : Crs G} {τ : Unplaced.Tests}
  {name : Digest G → Piece} {gate : ℕ → ℕ} {P : W.K.σ → K.σ → Prop} {u u₁ : Notes G} {w : World G} {z : W.K.σ}
variable (τ ρ name gate) in
abbrev flat (x : Act (upper F.numbered)) (v : Ledger G) :=
  Any.layer (X := Unit) τ.1 name gate τ.2.1 τ.2.2 ρ.nb Whole.CrsLayer.pledges x v
theorem same_reply {c r held off v} : new (F := F) ρ ∅ name gate (.move (.reply c r held off)) v =
    flat ρ τ name gate (.move (.reply c r held off)) v := rfl
theorem same_gate {c y v} : new (F := F) ρ ∅ name gate (.move (.pass c y)) v = flat ρ τ name gate (.move (.pass c y)) v := rfl
theorem same_start {j x v} (h : source τ.1 gate τ.2.1 τ.2.2 v x = v.source ∅ gate x) :
    new (F := F) ρ ∅ name gate (.move (.start j x)) v = flat ρ τ name gate (.move (.start j x)) v := by
  simp only [new, flat, Whole.CrsLayer.layer, Any.layer, h]
  rfl
theorem start_flat {ts v z' t j x y} (H : Pair ρ OK OK' b₀ name P) (B : Beside ∅ gate P ts u w z v z')
    (hx : w.runs.length < t.1.runs.length → (Fit ∅ gate v x ∧ Reads ρ b₀ s x) ∧
      source τ.1 gate τ.2.1 τ.2.2 v x = v.source ∅ gate x)
    (h : Tells W ρ s OK OG (old ρ name (.move (.start j x)) u) (w, z) (y, u₁) t) :
    Ends ρ OK' OG b₀ ∅ gate P (flat ρ τ name gate (.move (.start j x)) v) v w z' y ts u₁ t := by
  by_cases more : w.runs.length < t.1.runs.length
  · exact same_start (hx more).2 ▸ start_both H B (fun _ => (hx more).1) h
  have made : v.notes.made = u.made := by rw [B.notes]; rfl
  simp only [old, Whole.LatticeCommit.layer] at h
  simp only [flat, Any.layer]
  split at h
  · obtain ⟨e, rfl⟩ := under_pure.1 h
    cases e
    exact ⟨v, z', by rw [if_pos (by rw [made, ← or_assoc]; exact .inl ‹_›)]; exact .pure _, B, List.prefix_rfl⟩
  rename_i free
  obtain ⟨_, _, h1, h2⟩ := under_bind.1 h
  obtain ⟨rfl, rfl⟩ := told_look h1
  obtain ⟨y₀, ⟨w₁, z₁⟩, h3, h4⟩ := under_bind.1 h2
  obtain ⟨e, S⟩ := goes_start.1 (told h3)
  dsimp only at e S
  subst e
  have len : (seenOf (world w)).length = w.runs.length := by simp [seenOf, world]
  rcases id S with ⟨no, rfl, rfl⟩ | ⟨yes, d, r, r1, r2, ey, ew⟩
  · obtain ⟨e, rfl⟩ := under_pure.1 h4
    cases e
    refine ⟨v, z', ?_, B, List.prefix_rfl⟩
    split
    · exact .pure _
    rcases source τ.1 gate τ.2.1 τ.2.2 v x with _ | o
    · exact .pure _
    refine say_look.bind ((say_start (y := none) o (goes_start.2 ⟨rfl, .inl ⟨?_, rfl, rfl⟩⟩)).bind (.pure _))
    intro k
    cases o <;> simp only [Opens, at_ok, at_old, at_new, at_to, len_world, count_world] at k <;> exact no k
  have runs : w₁.runs = w.runs ++ [land (fresh j x d) r] := by rw [ew, put_runs]; simp
  have et : t.1 = w₁ ∧ t.2 = z₁ := by
    rcases y₀ with _ | b
    · rw [(under_pure.1 h4).2]; exact ⟨rfl, rfl⟩
    · obtain ⟨_, _, h5, h6⟩ := under_bind.1 h4
      rw [(under_pure.1 h6).2, (under_sample.1 h5).2]; exact ⟨rfl, rfl⟩
  exact (more (by rw [et.1, runs]; simp)).elim
theorem to_flat {x y} {v v' : Ledger G} {w' : World G} {z z' : K.σ}
    (h : Says ρ OK' OG b₀ ∅ (flat ρ τ name gate x v) (ground ∅ w z) (y, v') (ground ∅ w' z')) :
    Walk (mid OK' OG b₀) ((Any.entire τ.1 name gate τ.2.1 τ.2.2 K ρ.numbered).host x (lay ∅ v w z)) (y, lay ∅ v' w' z') := by
  have a : Walk (low OK' OG b₀) ((Any.layered τ.1 name gate τ.2.1 τ.2.2 K ρ.numbered 0 fun _ : Unit => pure none).host x (v, ground ∅ w z))
      (y, v', ground ∅ w' z') := by
    rw [Rows.Flat.host_eq]
    exact Walk.map (fun r : (Reply x × Ledger G) × Whole.CrsLayer.Under ∅ K => (r.1.1, r.1.2, r.2)) h
  exact Walk.map (fun r : (Reply x × (Any.layered τ.1 name gate τ.2.1 τ.2.2 K ρ.numbered 0 fun _ : Unit => pure none).σ) × Unit => (r.1.1, r.1.2, r.2))
    (Walk.keep (O' := mid OK' OG b₀) (h := (oracles G Unit).inner K.V) (s := ()) (fun
      | .inl p => ((Walk.call (O := mid OK' OG b₀) (.inr (.inr p))).map _).bind (.pure _)
      | .inr y => (Walk.call (O := mid OK' OG b₀) (.inr (.inl y))).map _) a)
variable {It Pad Share Long : Type} [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long]
  (S : Side F It Pad Share Long W.K.σ) (regate : Finset (Party G) → Pairs G (Pad × Share) → K.σ → F.T × K.σ)
  (pads : K.σ → ℕ → List It → Option (Pairs G Long)) (repad : ℕ → List It → Party G → Pairs G Long → K.σ → S.Shown × K.σ)
variable {T : Moulin.Engine.Task G → Prop} {g₀ : List (Option (ℕ × Piece × ℕ))} {ts : List (Moulin.Engine.Task G)} {x x₁ : Whole.BaseView.St W} {x' : Whole.ProtocolView.St ∅ K}
theorem move_both {y : Move (face F)} {y' : Move (upper F.numbered)} {r r'} {ts'} (R : Rel s ∅ gate P g₀ ts x x')
    (h : Walk.Under (Walk.mid OK OG) (W.whole sidOf ρ).host (ofCoins (Whole.BaseView.move y)) x r x₁)
    (c : ∀ u w z v z' u₁ t, x = st s 0 u w z → x₁ = st s 0 u₁ t.1 t.2 → Beside ∅ gate P ts u w z v z' → g₀ <+: v.gates →
      Tells W ρ s OK OG (old ρ sidOf (.move y) u) (w, z) (r, u₁) t →
      Ends ρ OK' OG b₀ ∅ gate P (flat ρ τ sidOf gate (.move y') v) v w z' r' ts' u₁ t) :
    ∃ x₁', Walk.Under (mid OK' OG b₀) (Any.entire τ.1 sidOf gate τ.2.1 τ.2.2 K ρ.numbered).host (ofCoins (Whole.ProtocolView.move y')) x' r' x₁' ∧ Rel s ∅ gate P g₀ ts' x₁ x₁' := by
  obtain ⟨u, w, z, v, z', rfl, rfl, B, f⟩ := R
  obtain ⟨u₁, t, rfl, h1⟩ := of_whole (under_ccall.1 h)
  obtain ⟨v₁, z₁, p, q, g⟩ := c _ _ _ _ _ _ _ rfl rfl B f h1
  exact ⟨_, under_ccall.2 (to_flat p), _, _, _, _, _, rfl, rfl, q, f.trans g⟩
theorem carries (H : Pair ρ OK OK' b₀ sidOf P) (A : Sides P S regate pads repad)
    (hT : ∀ t, T t → Reads ρ b₀ s t ∧ ∀ v : Ledger G, g₀ <+: v.gates → Fit ∅ gate v t)
    (hτ : ∀ t, T t → ∀ v : Ledger G, source τ.1 gate τ.2.1 τ.2.2 v t = v.source ∅ gate t)
    (free : ∀ y x r x₁, (Whole.BaseView.stack W S).free y → Walk (Walk.mid OK OG) ((W.whole sidOf ρ).host y x) (r, x₁) → x₁ = x) :
    Carries (Λ := W.whole sidOf ρ) (Λ' := Any.entire τ.1 sidOf gate τ.2.1 τ.2.2 K ρ.numbered) (twin ∅ S regate pads repad) (Walk.mid OK OG) (mid OK' OG b₀)
      (Rel s ∅ gate P g₀) (fun x => seenOf (Whole.BaseView.world W x)) T where
  said := ⟨funext fun | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl, funext fun | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl⟩
  sees _ _ _ := sees S
  look ts x x' v x₁ R h := by
    obtain ⟨l, x₂, h1, h2⟩ := under_cbind.1 h
    obtain ⟨y, x₃, h3, h4⟩ := under_cbind.1 h2
    obtain ⟨rfl, rfl⟩ := under_cpure.1 h4
    obtain ⟨_, p1, R1⟩ := move_both (OK' := OK') (b₀ := b₀) (y' := .look) R h1 fun _ _ _ _ _ _ _ _ _ B _ h => (look_both B h).1
    obtain ⟨_, p2, R2⟩ := move_both (y' := .base (.inl S.look)) R1 h3 fun _ _ _ _ _ _ _ _ _ B _ h => (base_both H B h).1
    exact ⟨_, p1.cbind (p2.cbind (.pure _)), R2⟩
  act ts x x' y o x₁ R h hc := by
    have later (l) (h : Walk.Under (Walk.mid OK OG) (W.whole sidOf ρ).host (ofCoins (Whole.BaseView.later W S l)) x o x₁) : ∃ x₁',
        Walk.Under (mid OK' OG b₀) (Any.entire τ.1 sidOf gate τ.2.1 τ.2.2 K ρ.numbered).host (ofCoins (Whole.ProtocolView.later K (side S regate pads repad) l)) x' o x₁' ∧
        Rel s ∅ gate P g₀ (ts ++ []) x₁ x₁' := by
      obtain ⟨r, h1, rfl⟩ := under_cmap.1 h
      obtain ⟨_, p, q⟩ := move_both (y' := .base (.inl (S.step l))) R h1 fun _ _ _ _ _ _ _ _ _ B _ h => (base_both H B h).1
      exact ⟨_, p.cmap _, by rwa [List.append_nil]⟩
    cases y with
    | start j t =>
      obtain ⟨r, h1, rfl⟩ := under_cmap.1 h
      obtain ⟨_, p, q⟩ := move_both (y' := .start j t) R h1 fun _ _ _ _ _ _ _ e e' B f h => start_flat H B (fun l =>
        have := hc j t rfl (by subst e e'; simpa [seenOf] using l); ⟨⟨(hT t this).2 _ f, (hT t this).1⟩, hτ t this _⟩) h
      exact ⟨_, p.cmap _, (List.append_nil ts).symm ▸ q⟩
    | reply c r held off =>
      obtain ⟨r', h1, rfl⟩ := under_cmap.1 h
      obtain ⟨_, p, q⟩ := move_both (y' := .reply c r held off) R h1 fun _ _ _ _ _ _ _ _ _ B _ h => same_reply ▸ reply_both H B h
      exact ⟨_, p.cmap _, (List.append_nil ts).symm ▸ q⟩
    | gate c rid =>
      obtain ⟨r, h1, rfl⟩ := under_cmap.1 h
      obtain ⟨_, p, q⟩ := move_both (y' := .pass c (S.sid rid))
        (ts' := ts ++ if r.1.isSome then ((Whole.BaseView.world W x).runs[c]?.map (·.dg.1)).toList else []) R h1
        fun _ _ _ _ _ _ _ e _ B _ h' => by subst e; exact same_gate ▸ gate_both H B h'
      refine ⟨_, p.cmap _, ?_⟩
      rw [Carry.gain, Option.isSome_map, seenOf, List.getElem?_map, Option.map_map]
      exact q
    | net r j y => exact later _ h
    | relay r j y => exact later _ h
    | turn c y => exact later _ h
    | other e => exact e.elim
  free := free
  sealed := by
    rintro ts _ _ ⟨u, w, z, v, z', rfl, rfl, B, -⟩
    exact ⟨funext fun d => funext fun i => funext fun j => congrArg (Option.elim · _ _) backed_world, A.pads _ _ B.post⟩
  regate := by
    rintro ts _ _ Q π ⟨u, w, z, v, z', rfl, rfl, B, f⟩
    have a := A.regate Q π _ _ B.post
    exact ⟨congrArg (Sum.inr ∘ Sum.inl) a.1, u, w, _, v, _, rfl, rfl, ⟨B.notes, a.2, B.sound⟩, f⟩
  repad := by
    rintro ts _ _ g L j π ⟨u, w, z, v, z', rfl, rfl, B, f⟩
    have a := A.repad g L j π _ _ B.post
    exact ⟨congrArg (Sum.inr ∘ Sum.inr) a.1, u, w, _, v, _, rfl, rfl, ⟨B.notes, a.2, B.sound⟩, f⟩
end MoulinUnaided.Engine.Shared.Carry.Even
