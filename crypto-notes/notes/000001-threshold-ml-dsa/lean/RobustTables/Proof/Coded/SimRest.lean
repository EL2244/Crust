import RobustTables.Proof.Coded.SimPorts

/-! # The simulator on finite data: the calls beside accounts -/
noncomputable section
namespace RobustTables.Coded.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Checks Accounting holding only veil Mask)
open Adaptive.Records (Scheme)
open Firm Firm.Ledger
open RobustTables.Sworn (lowered logged)
variable {p : Profile} {X : Firm p} [X.Letters] {Y : X.Ledger} [Y.Letters] {C : Finset p.Party}
namespace Sim
variable {T : Y.Streams C} {C' : Finset p.Party} {s : X.Front × Set Item × Prop} {O : Oath Y C}
/-- The pair for a call. -/
abbrev Agree (T : Y.Streams C) (C' : Finset p.Party) (x : Bytes ⊕ Deed Y C) (s : X.Front × Set Item × Prop) (O : Oath Y C) : Prop :=
  Pair T (feigned C' x (s, O)) ((decoding T x).serve (feigned' C') (s, O.read T)) (fun r => (r.1, r.2.1, r.2.2.read T)) id fun r => r.2.2.Good
omit [X.Letters] [Y.Letters] in
theorem go_served (y : Y.Deed C) (u) : (own (V := Ledger.Deed.Reply) y : Y.Player C _).serve (feigned' C') u = feigned' C' (.inr y) u := serve_call ..
theorem of_served {x : Bytes ⊕ Deed Y C} {c'} (e : (decoding T x).serve (feigned' C') (s, O.read T) = c')
    (h : Pair T (feigned C' x (s, O)) c' (fun r => (r.1, r.2.1, r.2.2.read T)) id fun r => r.2.2.Good) : Agree T C' x s O := by
  rw [Agree, e]; exact h
/-- A deed on data beside a deed on functions with the same type of reply. -/
theorem pair_deed {ρ : Type} {c : Over Y C (Inner Y C) Inner.Val (ρ × Oath Y C)} {c' : Y.Over C (Y.Inner C) Ledger.Inner.Val (ρ × Y.Oath C)}
    (h : Pair T c c' (fun r => (r.1, r.2.read T)) id fun r => r.2.Good) :
    Pair T ((fun r => (r.1, s, r.2)) <$> c) ((fun r => (r.1, s, r.2)) <$> c') (fun r => (r.1, r.2.1, r.2.2.read T)) id fun r => r.2.2.Good :=
  pair_map fun L b => ⟨by
    have := (h L b).1.map fun r => ((r.1.1, s, r.1.2), r.2.1, r.2.2)
    rwa [Functor.map_map, Functor.map_map] at this, (h L b).2⟩
/-- A reply that leaves the record as it is. -/
theorem pair_still {ρ : Type} {c : Over Y C (Inner Y C) Inner.Val ρ} {c' : Y.Over C (Y.Inner C) Ledger.Inner.Val ρ} (good : O.Good)
    (h : Pair T c c' id id fun _ => True) :
    Pair T ((·, O) <$> c) ((·, O.read T) <$> c') (fun r => (r.1, r.2.read T)) id fun r => r.2.Good :=
  pair_map fun L b => ⟨by
    have := (h L b).1.map fun r => ((r.1, O.read T), r.2.1, r.2.2)
    rwa [Functor.map_map, Functor.map_map] at this, yields_bind (f := pure) (yields_true _) (fun _ _ => good) |> (bind_pure (low T c L.said b) ▸ ·)⟩

theorem on_hash (good : O.Good) (z) : Agree T C' (.inl z) s O := by
  rw [Agree, decoding, serve_call]
  exact pair_map (pair_port_end ((via_call _ _).trans (via_call _ _).symm) fun _ => ⟨rfl, good⟩)
theorem on_move (good : O.Good) (x bare) : Agree T C' (.inr (.move x bare)) s O := by
  obtain ⟨F, made⟩ := s
  refine of_served (go_served (.move x) _) ?_
  cases x <;> exact pair_ite Iff.rfl (fun _ => pair_pure rfl good) fun _ => pair_map (pair_port_end (via_play T _) fun _ => ⟨rfl, good⟩)
theorem on_ask (good : O.Good) (z) : Agree T C' (.inr (.ask z)) s O := by
  cases z
  · refine of_served (go_served (.ask (.name _ _)) _) ?_
    exact pair_deed (pair_still good (pair_port_end (via_name T _ _ _) fun _ => ⟨rfl, trivial⟩))
  · refine of_served (go_served (.ask (.step _ _ _)) _) ?_
    exact pair_deed (pair_still good (pair_port_end (via_step T _ _ _ _) fun _ => ⟨rfl, trivial⟩))
  · refine of_served (go_served (.ask (.summary _)) _) ?_
    exact pair_deed (pair_still good (pair_port_end (via_summary T _ _) fun _ => ⟨rfl, trivial⟩))
  · refine of_served (go_served (.ask (.sketch _ _)) _) ?_
    exact pair_deed (pair_still good (pair_port_end (via_sketch T _ _ _) fun _ => ⟨rfl, trivial⟩))
  · refine of_served (go_served (.ask (.pad _ _ _)) _) ?_
    exact pair_deed (pair_still good (pair_port_end (via_pad T _ _ _ _) fun _ => ⟨rfl, trivial⟩))
theorem on_known (good : O.Good) (z) : Agree T C' (.inr (.known z)) s O := by
  have (v) (e : tab T z = v) : Pair T (feigned C' (.inr (.known z)) (s, O)) (pure (v, s, O.read T)) (fun r => (r.1, r.2.1, r.2.2.read T)) id fun r => r.2.2.Good := by
    refine pair_map_left (pair_map_left ?_)
    rw [← bind_pure (port _)]
    exact pair_known (via_known T _ z) (pair_pure (by rw [e]; rfl) good)
  cases z <;> exact this _ rfl
theorem on_pairs (good : O.Good) : Agree T C' (.inr .pairs) s O := by
  refine of_served (go_served (.pairs) _) ?_
  exact pair_deed (pair_map (pair_port_end (via_pairs T _) fun _ => ⟨rfl, good⟩))
theorem on_keys (good : O.Good) : Agree T C' (.inr .keys) s O := by
  refine of_served (go_served (.keys) _) ?_
  exact pair_deed (pair_map (pair_service_end fun _ => ⟨rfl, good⟩))
theorem on_secret (good : O.Good) (j) : Agree T C' (.inr (.secret j)) s O := by
  refine of_served (go_served (.secret j) _) ?_
  exact pair_deed (pair_ite Iff.rfl (fun _ => pair_map (pair_service_end fun _ => ⟨rfl, good⟩)) fun _ => pair_pure rfl good)
theorem on_fix (good : O.Good) (n) : Agree T C' (.inr (.fix n)) s O := by
  refine of_served (go_served (.fix n.side (n.streams T)) _) ?_
  obtain ⟨_ | k, pr⟩ := O <;> exact pair_deed (pair_pure rfl good)
theorem on_sign (good : O.Good) (j l d mine ψ) : Agree T C' (.inr (.sign j l d mine ψ)) s O := by
  refine of_served (go_served (.sign j l d mine ψ) _) ?_
  refine pair_deed (pair_still good (pair_ite Iff.rfl (fun _ => pair_pure rfl trivial) fun _ => ?_))
  refine pair_port (via_told T _ _ _) fun a => pair_port (via_holds T _ _ _ _) fun a' => pair_ite Iff.rfl (fun _ => ?_) fun _ => pair_pure rfl trivial
  exact pair_port (via_sketch T _ _ _) fun D => pair_service_end fun _ => ⟨rfl, trivial⟩
theorem on_point (good : O.Good) (g j l d ψ ψ' σ σ') : Agree T C' (.inr (.point g j l d ψ ψ' σ σ')) s O := by
  refine of_served (go_served (.point g j l d ψ ψ' σ σ') _) ?_
  refine pair_deed (pair_still good ?_)
  obtain ⟨_ | k, pr⟩ := O
  · exact pair_pure rfl trivial
  refine pair_ite Iff.rfl (fun _ => pair_port (via_sketch T _ _ _) fun D => pair_service fun a => pair_service fun a' => ?_) fun _ => pair_pure rfl trivial
  exact pair_ite Iff.rfl (fun _ => pair_map (pair_port_end (via_world T _ _ _) fun _ => ⟨rfl, trivial⟩)) fun _ => pair_pure rfl trivial
end Sim
open Sim

theorem simRest : SimRest := by
  intro p X _ Y _ C C' T x s O L b _ ⟨a₁, a₂⟩ good
  refine call_of_pair T ?_ L b
  rcases x with z | x
  · exact on_hash good z
  cases x with
  | move x bare => exact on_move good x bare
  | ask z => exact on_ask good z
  | known z => exact on_known good z
  | pairs => exact on_pairs good
  | keys => exact on_keys good
  | secret j => exact on_secret good j
  | fix n => exact on_fix good n
  | prove j c => exact (a₁ ⟨j, c, rfl⟩).elim
  | answer l s σ => exact (a₂ ⟨l, s, σ, rfl⟩).elim
  | sign => exact on_sign good _ _ _ _ _
  | point => exact on_point good _ _ _ _ _ _ _ _

end RobustTables.Coded.Sworn
