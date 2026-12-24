import RobustTables.Proof.Coded.SimAnswer

/-! # The simulator on finite data: messages of honest provers -/
noncomputable section
namespace RobustTables.Coded.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Checks Accounting holding only veil Mask)
open Adaptive.Records (Scheme)
open Firm Firm.Ledger
open RobustTables.Sworn (lowered logged)
variable {p : Profile} {X : Firm p} [X.Letters] {Y : X.Ledger} [Y.Letters] {C : Finset p.Party}
namespace Sim
variable {T : Y.Streams C} {α α' β β' γ : Type} {f : α → γ} {f' : α' → γ} {P : α → Prop}
theorem pair_stated (right : YieldsRight) {x : Prog (Inner Y C) Inner.Val β} {y : Below Y C β} {x' : Below Y C β'} {g : β → β'} {I : β → Prop} {k k'}
    (e : x.via (feignedBy T) = y) (e' : x' = g <$> y) (i : Yields I y) (h : ∀ a, I a → Pair T (k a) (k' (g a)) f f' P) :
    Pair T (port x >>= k) (Ledger.port x' >>= k') f f' P := fun L b => by
  rw [low_seq, high_seq, low_port, high_port, e, e', Functor.map_map, bind_map_left, bind_map_left, _root_.map_bind, _root_.map_bind]
  exact ⟨right _ _ _ _ I y _ _ i fun a c => (h a c L b).1, yields_bind i fun a c => (h a c L b).2⟩
theorem pair_prove (right : YieldsRight) (talks : Talks) (tests : CodedTests) {j st} {S : Statement Y} {h h' k k'} (small : Small (G := (Y.accounting C).toChecks) 16 S)
    (c : ∀ t : Option (Said Y C), (∀ u ∈ t, Talk.Short 16 u) → Pair T (k t) (k' (t.map Talk.read)) f f' P) :
    Pair T (act (.prove j st S h) >>= k) (Ledger.act (.prove j st S.read h') >>= k') f f' P := fun L b => by
  obtain ⟨N, a, e⟩ := high_prove L b j st S.read h'
  obtain ⟨u, v⟩ := talks.2.2 _ _ (Y.accounting C) X.WireOf (fun _ u => u) S _ _ (stepOf (Y := Y) (C := C)) st 16 (depth (G := (Y.accounting C).toChecks) S + 2) le_rfl small
  have d : Checks.depth (G := (Y.accounting C).toChecks) S.read = depth (G := (Y.accounting C).toChecks) S :=
    (tests (Y.accounting C).toChecks X.WireOf (fun _ u => u) S []).2.2.1
  rw [low_seq, high_seq, low_prove, e, d, bind_map_left, bind_map_left, _root_.map_bind, _root_.map_bind]
  refine ⟨.trans ?_ (u.left _).symm, yields_bind v fun t i => (c t i L b).2⟩
  rw [bind_map_left]
  refine right _ _ _ _ _ _ _ _ v fun t i => ?_
  have := (c t i (N (t.map Talk.read)) b).1
  rwa [a] at this
theorem pair_seq {c : Over Y C (Inner Y C) Inner.Val α} {c' : Y.Over C (Y.Inner C) Ledger.Inner.Val α'} {x : Over Y C (Inner Y C) Inner.Val α} {x'}
    (e : x = c) (e' : x' = c') (h : Pair T c c' f f' P) : Pair T x x' f f' P := e ▸ e' ▸ h
end Sim
open Sim

theorem simProve_of (right : YieldsRight) (talks : Talks) (tests : CodedTests) (stated : Stated) : SimProve := by
  rintro p X _ Y _ C C' T x s O L b ok ⟨j, c, rfl⟩ good
  have main : Pair T (proving C' (falsePorts s.1) s.1 O j c) (Ledger.proving C' (Ledger.falsePorts s.1) s.1 (O.read T) j c) (fun r => (r.1, r.2.read T))
      (fun r => (r.1.map (Prod.map (Talk.write 16) id), r.2)) fun r => r.2.Good := by
    refine pair_elim O.fixed (fun n => (n.side, n.streams T)) (fun _ => pair_pure rfl good) fun n _ => ?_
    refine pair_elim (O.proved j c) (Option.map (Prod.map Talk.read id)) (fun _ => ?_) fun r e => pair_pure ?_ good
    swap
    · exact Prod.ext (write_read talks fun y hy => good j c y.1 y.2 (by rw [e]; exact congrArg some hy)).symm rfl
    refine pair_ite Iff.rfl (fun _ => pair_pure rfl good) fun _ => pair_port (via_told T _ _ _) fun a => pair_ite Iff.rfl (fun _ => ?_) fun _ => pair_pure rfl good
    obtain ⟨e, i⟩ := stated p X Y C _ _ (Ledger.falsePorts (Y := Y) (C := C) s.1).early (Ledger.falsePorts s.1).late s.1 j c ok
    refine pair_port (via_world T _ _ _) fun W => pair_stated right (via_statement T _ j c) e i fun S hS => pair_port (via_name T _ _ _) fun st => ?_
    refine pair_known (via_masksAt T _ n _) (pair_prove right talks tests hS.2 fun t short => ?_)
    have last (r : Option (Said Y C × Option Y.Γ.Sig)) (hr : ∀ y ∈ r, Talk.Short 16 y.1) :
        Pair T (pure (r, ({ O with proved := update O.proved j (update (O.proved j) c (some r)) } : Oath Y C)))
          (pure (r.map (Prod.map Talk.read id), ({ O.read T with
            proved := update (O.read T).proved j (update ((O.read T).proved j) c (some (r.map (Prod.map Talk.read id)))) } : Y.Oath C)))
          (fun r => (r.1, r.2.read T)) (fun r => (r.1.map (Prod.map (Talk.write 16) id), r.2)) fun r => r.2.Good :=
      pair_pure (Prod.ext (write_read talks hr).symm (read_note O j c r)) (good_note good j c hr)
    cases t with
    | none => exact last none nofun
    | some t =>
      refine pair_seq (bind_assoc ..) (bind_assoc ..) (pair_port ((via_summary T _ _).trans (by rw [read_plain hS.1 (short t rfl)])) fun sm => ?_)
      refine pair_seq (bind_map_left ..) (bind_map_left ..) (pair_service fun σ => last (some (t, σ)) ?_)
      rintro _ ⟨⟩
      exact short t rfl
  refine call_of_pair T (of_served ((serve_map ..).trans (congrArg _ (go_served (.prove j c) _))) (pair_map_left ?_)) L b
  intro L b
  refine ⟨?_, (main L b).2⟩
  have := (main L b).1.map fun r => ((r.1.1, s, r.1.2), r.2.1, r.2.2)
  rw [Functor.map_map, Functor.map_map] at this
  refine this.trans (.of_eq ?_)
  rw [high_map, Functor.map_map]
  have e : feigned' C' (.inr (.prove j c)) (s, O.read T) =
      (fun r => (r.1, s, r.2)) <$> Ledger.proving C' (Ledger.falsePorts s.1) s.1 (O.read T) j c := rfl
  rw [e]
  refine Eq.trans ?_ (congrArg _ (high_map L b (Ledger.proving C' (Ledger.falsePorts s.1) s.1 (O.read T) j c) fun r => (r.1, s, r.2)).symm)
  rw [Functor.map_map]
  rfl

end RobustTables.Coded.Sworn
