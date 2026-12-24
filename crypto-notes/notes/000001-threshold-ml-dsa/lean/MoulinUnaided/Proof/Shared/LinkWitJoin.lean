import MoulinUnaided.Proof.Shared.LinkWitAct
import MoulinUnaided.Proof.Shared.LinkWitDig
open Moulin.Engine MoulinUnaided.Engine.Witness MoulinUnaided.Whole.BaseView MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.ProtocolView
noncomputable section
namespace MoulinUnaided.Engine.Shared.Carry
open Classical Finset MoulinUnaided.Engine.Witness.Walk
open _root_.Common (ofCoins Two)
open MoulinUnaided.Whole.SeedLayer (Taking lower)
open MoulinUnaided.Whole.CrsLayer (Block entire layered oracles)
open MoulinUnaided.Whole.LatticeCommit (seenOf ComKeys)
open MoulinUnaided.Whole.DigestLayer.Carry (Twin Carries)
variable {G : Setup} {F : Face G} {α α' β : Type} {W : Keyed F α} {K : Taking F.numbered α'} {ρ : Rules G}
  {OK : (z : W.K.Z) → W.K.V z} {OK' : (z : K.Z) → K.V z} {OG : Point G → Val G} {b₀ : Block} {s : Crs G} {D : Finset (Fin 256)}
  {name : Digest G → Piece} {gate : ℕ → ℕ} {P : W.K.σ → K.σ → Prop} {u : Notes G} {w : World G} {z : W.K.σ}
variable (D) in
abbrev lay (v : Ledger G) (w : World G) (z : K.σ) : Whole.ProtocolView.St D K := ((v, ground D w z), ())
theorem of_whole {K₀ x y t} (h : Walk (Walk.mid OK OG) ((W.whole name ρ).host x (st s K₀ u w z)) (y, t)) :
    ∃ u₁ t₁, t = st s K₀ u₁ t₁.1 t₁.2 ∧
      Tells W ρ s OK OG (Whole.LatticeCommit.layer name ρ.nb K₀ (fun j => Whole.LatticeCommit.pledges (K₀ j)) x u) (w, z) (y, u₁) t₁ := by
  obtain ⟨r, h1, e⟩ := walk_map.1 h
  cases e
  have h2 : Walk (Walk.low OK OG) ((W.over name ρ fun _ : Unit => comKeys 0).host x ((s, K₀), u, w, z)) r.1 :=
    Walk.of_keep (O' := Walk.mid OK OG) (h := (coins G Unit).inner W.K.V) (s := ()) (s' := r.2) (fun
      | .inl p => fun _ h => by
        cases h with | ask h => cases h; rfl
      | .inr y => fun _ h => by cases h with | ask h => cases h; rfl) h1
  obtain ⟨q, h3, e⟩ := walk_map.1 h2
  exact ⟨q.1.2, q.2, by rw [e]; rfl, e ▸ h3⟩
theorem to_entire {x y} {v v' : Ledger G} {w' : World G} {z z' : K.σ}
    (h : Says ρ OK' OG b₀ D (new ρ D name gate x v) (ground D w z) (y, v') (ground D w' z')) :
    Walk (mid OK' OG b₀) ((entire D name gate K ρ.numbered).host x (lay D v w z)) (y, lay D v' w' z') := by
  have a : Walk (low OK' OG b₀) ((layered D name gate K ρ.numbered 0 fun _ : Unit => pure none).host x (v, ground D w z))
      (y, v', ground D w' z') := by
    rw [host_eq]
    exact Walk.map (fun r : (Reply x × Ledger G) × Whole.CrsLayer.Under D K => (r.1.1, r.1.2, r.2)) h
  exact Walk.map (fun r : (Reply x × (layered D name gate K ρ.numbered 0 fun _ : Unit => pure none).σ) × Unit => (r.1.1, r.1.2, r.2))
    (Walk.keep (O' := mid OK' OG b₀) (h := (oracles G Unit).inner K.V) (s := ()) (fun
      | .inl p => ((Walk.call (O := mid OK' OG b₀) (.inr (.inr p))).map _).bind (.pure _)
      | .inr y => (Walk.call (O := mid OK' OG b₀) (.inr (.inl y))).map _) a)
variable {It Pad Share Long : Type} [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long]
  (S : Side F It Pad Share Long W.K.σ) (regate : Finset (Party G) → Pairs G (Pad × Share) → K.σ → F.T × K.σ)
  (pads : K.σ → ℕ → List It → Option (Pairs G Long)) (repad : ℕ → List It → Party G → Pairs G Long → K.σ → S.Shown × K.σ)
abbrev side : Side F.numbered It Pad Share Long K.σ :=
  ⟨S.Shown, S.free, S.step, S.shown, S.look, S.seen, S.sid, S.said, S.padded, S.near, S.request, S.listed, S.len, S.made, S.ring, S.key,
    regate, pads, repad⟩
variable (D) in
abbrev twin : Twin (Whole.BaseView.stack W S) (Whole.ProtocolView.St D K) (Reply (F := upper F.numbered)) :=
  let B := Whole.ProtocolView.stack D K (side S regate pads repad)
  ⟨B.free, B.act, B.look, B.said, B.padded, B.sealed, B.regate, B.pads, B.repad⟩
variable (s D gate P) in
def Rel (g₀ : List (Option (ℕ × Piece × ℕ))) (ts : List (Moulin.Engine.Task G)) (x : Whole.BaseView.St W) (x' : Whole.ProtocolView.St D K) : Prop := ∃ u w z v z',
  x = st s 0 u w z ∧ x' = lay D v (world w) z' ∧ Beside D gate P ts u w z v z' ∧ g₀ <+: v.gates
variable {T : Moulin.Engine.Task G → Prop} {g₀ : List (Option (ℕ × Piece × ℕ))} {ts : List (Moulin.Engine.Task G)} {x x₁ : Whole.BaseView.St W} {x' : Whole.ProtocolView.St D K}
theorem move_both {y : Move (face F)} {y' : Move (upper F.numbered)} {r r'} {ts'} (R : Rel s D gate P g₀ ts x x')
    (h : Walk.Under (Walk.mid OK OG) (W.whole sidOf ρ).host (ofCoins (Whole.BaseView.move y)) x r x₁)
    (c : ∀ u w z v z' u₁ t, x = st s 0 u w z → x₁ = st s 0 u₁ t.1 t.2 → Beside D gate P ts u w z v z' → g₀ <+: v.gates →
      Tells W ρ s OK OG (old ρ sidOf (.move y) u) (w, z) (r, u₁) t →
      Ends ρ OK' OG b₀ D gate P (new ρ D sidOf gate (.move y') v) v w z' r' ts' u₁ t) :
    ∃ x₁', Walk.Under (mid OK' OG b₀) (entire D sidOf gate K ρ.numbered).host (ofCoins (Whole.ProtocolView.move y')) x' r' x₁' ∧ Rel s D gate P g₀ ts' x₁ x₁' := by
  obtain ⟨u, w, z, v, z', rfl, rfl, B, f⟩ := R
  obtain ⟨u₁, t, rfl, h1⟩ := of_whole (under_ccall.1 h)
  obtain ⟨v₁, z₁, p, q, g⟩ := c _ _ _ _ _ _ _ rfl rfl B f h1
  exact ⟨_, under_ccall.2 (to_entire p), _, _, _, _, _, rfl, rfl, q, f.trans g⟩
variable (P) in
structure Sides : Prop where
  regate : ∀ Q π z z', P z z' → (regate Q π z').1 = (S.refinal Q π z).1 ∧ P (S.refinal Q π z).2 (regate Q π z').2
  pads : ∀ z z', P z z' → pads z' = S.pads z
  repad : ∀ g L j π z z', P z z' → (repad g L j π z').1 = (S.repad g L j π z).1 ∧ P (S.repad g L j π z).2 (repad g L j π z').2
theorem sees {v} (h : Walk.Under (Walk.mid OK OG) (W.whole sidOf ρ).host (ofCoins (Whole.BaseView.stack W S).look) x v x₁) :
    v.runs = seenOf (Whole.BaseView.world W x) ∧ seenOf (Whole.BaseView.world W x₁) = seenOf (Whole.BaseView.world W x) := by
  obtain ⟨⟨⟨s, K₀⟩, u, w, z⟩, _⟩ := x
  obtain ⟨l, x₂, h1, h2⟩ := under_cbind.1 h
  obtain ⟨y, x₃, h3, h4⟩ := under_cbind.1 h2
  obtain ⟨rfl, rfl⟩ := under_cpure.1 h4
  obtain ⟨_, _, rfl, a⟩ := of_whole (under_ccall.1 h1)
  obtain ⟨_, a', e⟩ := under_map.1 a
  cases e
  obtain ⟨rfl, rfl⟩ := told_look a'
  obtain ⟨_, t, rfl, b⟩ := of_whole (under_ccall.1 h3)
  obtain ⟨_, b', -⟩ := under_map.1 b
  have c := told b'
  unfold Goes at c
  rw [Moulin.Engine.answer] at c
  refine ⟨rfl, congrArg seenOf ?_⟩
  split at c
  · obtain ⟨_, -, e⟩ := under_cmap.1 c
    exact (Prod.mk.inj e).2
  · exact (Prod.mk.inj (under_cpure.1 c).1).2
theorem carries (H : Pair ρ OK OK' b₀ sidOf P) (A : Sides P S regate pads repad)
    (hT : ∀ t, T t → Reads ρ b₀ s t ∧ ∀ v : Ledger G, g₀ <+: v.gates → Fit D gate v t)
    (free : ∀ y x r x₁, (Whole.BaseView.stack W S).free y → Walk (Walk.mid OK OG) ((W.whole sidOf ρ).host y x) (r, x₁) → x₁ = x) :
    Carries (Λ := W.whole sidOf ρ) (Λ' := entire D sidOf gate K ρ.numbered) (twin D S regate pads repad) (Walk.mid OK OG) (mid OK' OG b₀)
      (Rel s D gate P g₀) (fun x => seenOf (Whole.BaseView.world W x)) T where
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
        Walk.Under (mid OK' OG b₀) (entire D sidOf gate K ρ.numbered).host (ofCoins (Whole.ProtocolView.later K (side S regate pads repad) l)) x' o x₁' ∧
        Rel s D gate P g₀ (ts ++ []) x₁ x₁' := by
      obtain ⟨r, h1, rfl⟩ := under_cmap.1 h
      obtain ⟨_, p, q⟩ := move_both (y' := .base (.inl (S.step l))) R h1 fun _ _ _ _ _ _ _ _ _ B _ h => (base_both H B h).1
      exact ⟨_, p.cmap _, by rwa [List.append_nil]⟩
    cases y with
    | start j t =>
      obtain ⟨r, h1, rfl⟩ := under_cmap.1 h
      obtain ⟨_, p, q⟩ := move_both (y' := .start j t) R h1 fun _ _ _ _ _ _ _ e e' B f h => start_both H B (fun l =>
        have := hc j t rfl (by subst e e'; simpa [seenOf] using l); ⟨(hT t this).2 _ f, (hT t this).1⟩) h
      exact ⟨_, p.cmap _, (List.append_nil ts).symm ▸ q⟩
    | reply c r held off =>
      obtain ⟨r', h1, rfl⟩ := under_cmap.1 h
      obtain ⟨_, p, q⟩ := move_both (y' := .reply c r held off) R h1 fun _ _ _ _ _ _ _ _ _ B _ h => reply_both H B h
      exact ⟨_, p.cmap _, (List.append_nil ts).symm ▸ q⟩
    | gate c rid =>
      obtain ⟨r, h1, rfl⟩ := under_cmap.1 h
      obtain ⟨_, p, q⟩ := move_both (y' := .pass c (S.sid rid))
        (ts' := ts ++ if r.1.isSome then ((Whole.BaseView.world W x).runs[c]?.map (·.dg.1)).toList else []) R h1
        fun _ _ _ _ _ _ _ e _ B _ h' => by subst e; exact gate_both H B h'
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
end MoulinUnaided.Engine.Shared.Carry
