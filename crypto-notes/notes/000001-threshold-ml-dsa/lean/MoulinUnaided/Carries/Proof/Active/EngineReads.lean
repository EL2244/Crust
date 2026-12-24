import MoulinUnaided.Carries.Proof.EngineWire.WholeHost
import MoulinUnaided.Carries.Statement.EngineApart
import MoulinUnaided.Proof.Active.EngineReads
/-! # A message in the engine reads few streams and calls no oracle -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G}

variable (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G)
theorem reads_groundC (x : Op F ⊕ Prim Γ) (z : Held Γ) : (Named.groundC ρ s (.inl x) z).Calls Sum.isRight (streamsOf x) := by
  have one (o : Option (Moulin.Engine.Party G)) (k : Named Γ) (i j y) :
      ((stream k i j y).via fun y => (.ask (.inr (o, .inl y.2)) fun r => .ret r.1 : Named.Lines F Γ _)).Calls Sum.isRight 1 := by
    unfold stream; split_ifs
    exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  rcases x with x | x
  · exact Prog.Calls.map (Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0))
  · cases x with
    | toss x => exact Prog.Calls.map (Prog.Calls.serve (o := fun _ => false) (k := 0) (fun _ _ => by exact fun _ => trivial) (.none _ 0) _)
    | tag e i j d x => exact Prog.Calls.map (via_map .. ▸ Prog.Calls.map (one ..))
    | test e j i d x t => exact Prog.Calls.map (via_map .. ▸ Prog.Calls.map (one ..))
    | encrypt n i j m => exact Prog.Calls.map (via_map .. ▸ Prog.Calls.map (one ..))
    | receive n i sum =>
      refine Prog.Calls.map ?_
      simp only [primitives, via_map, via_list]
      exact Prog.Calls.map ((calls_mapM (a := 1) (fun j => Prog.Calls.map (one ..)) _).mono (by
        rw [length_sort, mul_one]; exact card_erase_le))
    | key => trivial
/-- A message reads 256 streams at most for each of the pad, the tests, the received points, the tags and the ciphertexts. -/
theorem reads_linesC (y : Move F Γ ⊕ Small Γ) (w) :
    (Named.linesC Φ ρ L s y w).Calls Sum.isRight (1280 * (Sum.elim isMessage (fun _ => false) y).toNat) := by
  have car (x : Move F Γ) (z) : (Named.carriedC ρ L s (.inl (.inl x)) z).Calls Sum.isRight (1024 * (isMessage x).toNat) := by
    refine Prog.Calls.map ?_
    rw [wiring, serve_via]
    exact Costs.serve (fun x h => by exact (reads_groundC ρ s x h).bind_le (b := 0) (fun _ => by exact trivial) le_rfl) (costs_wire L _ x z.1) _
  have mv (x : Move F Γ) (z) : ((Named.pass x).serve (Named.carriedC ρ L s) z).Calls Sum.isRight (1024 * (isMessage x).toNat) :=
    (car x z).bind_le (b := 0) (fun _ => trivial) le_rfl
  have kept {γ : Type} (x : Move F Γ) (f : x.Reply → γ) (z) : (Prog.serve (Named.carriedC ρ L s) (f <$> Named.pass x) z).Calls Sum.isRight
      (1280 * (isMessage x).toNat) := by
    rw [Common.serve_map]; exact (mv x z).map.mono (Nat.mul_le_mul_right _ (by decide))
  refine Prog.Calls.map ?_
  rcases y with y | y
  swap; · exact fun _ => trivial
  cases y with
  | reply c r held sum tags =>
    simp only [Named.padding]
    split
    swap; · exact kept ..
    split_ifs with h
    swap; · exact kept ..
    rw [serve_seq]
    refine Prog.Calls.bind_le (a := 256) (b := 1024) ?_ (fun z => ?_) le_rfl
    · refine (Costs.serve (w := Sum.elim (fun _ => 1024) fun _ => 1) (fun x z => ?_) (Costs.map (Costs.mapM (a := 1) (fun j => Costs.map ?_) _)) _).mono
        (peers_le _ subset_union_left h.2.2)
      · rcases x with (x | x) | x
        · exact (car x z).mono (Nat.mul_le_mul_left 1024 (Bool.toNat_le _))
        · exact fun _ => trivial
        · exact ⟨le_rfl, fun _ => trivial⟩
      · split_ifs
        exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
    · rw [Common.serve_map]; exact (mv ..).map
  | _ => exact kept ..
/-- Moves other than those of the later game make no marked call there. -/
theorem quiet_linesC {e : Top F → Bool} (hd : ∀ x l, e (.draw x l) = false) (he : ∀ v x, e (.enter v x) = false)
    {y : Move F Γ ⊕ Small Γ} (hy : ∀ x, y ≠ .inl (.base x)) (w) : (Named.linesC Φ ρ L s y w).Calls (Sum.elim e fun _ => false) 0 := by
  let o : Move F Γ ⊕ Small Γ → Bool | .inl (.base _) => true | _ => false
  have := Active.calls_padding Φ (o := o) (fun _ _ _ _ _ _ => rfl) y w.1
  rw [show (o y).toNat = 0 by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | rfl | exact absurd rfl (hy _)] at this
  refine Prog.Calls.map (Prog.Calls.serve (k := 1) (m := 0) (fun x z => ?_) this _)
  rcases x with x | x
  swap; · exact ⟨le_rfl, fun _ => trivial⟩
  refine Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun x h => ?_) (JoinedWhole.calls_wiring L (b := fun _ => true) (t := false) s.W x z.1) _).mono ?_)
  · rcases x with (x | x) | x
    · rw [Named.groundC]
      exact Prog.Calls.map (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩)
        (coins_calls (JoinedWhole.cnt_partiesC ρ s hd he x h.1)))
    · refine Prog.Calls.mono (a := 0) ?_ (Nat.zero_le _)
      cases x with
      | toss x => exact Prog.Calls.map (Prog.Calls.serve (o := fun _ => false) (k := 0) (fun _ _ => by exact fun _ => trivial) (.none _ 0) _)
      | _ => exact Prog.Calls.map (Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0))
    · exact fun _ => trivial
  · rcases x with (_ | _ | _ | _ | _ | _ | _) | _ <;> exact le_rfl
end MoulinUnaided.EngineWire
