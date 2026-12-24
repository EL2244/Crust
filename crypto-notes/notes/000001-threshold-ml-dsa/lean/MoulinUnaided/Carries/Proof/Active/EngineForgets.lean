import MoulinUnaided.Carries.Statement.EngineApart
import MoulinUnaided.Proof.Active.EngineForgets
/-! # The names of readers change nothing else -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G}

variable (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G)
theorem ground_forgetC (x : (Op F ⊕ Prim Γ) ⊕ Small Γ) (z : Held Γ) : (Named.groundC ρ s x z).via forget = groundC ρ s x z := by
  have prim (x : Prim Γ) : ((primitives x z.2.1).via fun y => (.ask (.inr (x.reader, .inl y.2)) fun r => .ret r.1 : Named.Lines F Γ _)).via forget =
      (primitives x z.2.1).via fun y => .ask (.inr (y.1, .inl (Γ.hashed y.2))) fun r => .ret r.1 := by
    rw [via_via, ← primitives_handle (g := fun y => (.ask (.inr (y.1, .inl (Γ.hashed y.2))) fun r => .ret r.1 : Lines F Γ _))]; rfl
  rcases x with (x | x) | y
  · rw [Named.groundC, via_map, via_via]; rfl
  · cases x with
    | toss x => rw [Named.groundC, via_map, closed_via]; rfl
    | _ => exact (via_map ..).trans (congrArg _ (prim _))
  · rfl
theorem lines_forgetC (x : Move F Γ ⊕ Small Γ) (w : Whole Γ) : (Named.linesC Φ ρ L s x w).via forget = linesC Φ ρ L s x w := by
  let H (y : (Move F Γ ⊕ Small Γ) ⊕ Read G) (z : Desk G × Held Γ) := (Named.carriedC ρ L s y z).via forget
  have move (y z) : H (.inl y) z = carriedC ρ L s (.inl y) z := by
    simp only [H, Named.carriedC, carriedC, via_map, via_serve, ground_forgetC]
  have ps (y : Move F Γ) (z) : (Named.pass y).serve H z = ((pass y).via fun
      | .inl y => (.ask (.inl (.inl y)) .ret : Prog _ (Two (Asking F Γ) fun _ : Handle G × PadInput G => Pad) _)
      | .inr y => .ask (.inr y) .ret).serve (carriedC ρ L s) z := (serve_call ..).trans ((move _ z).trans (serve_call ..).symm)
  rw [Named.linesC, linesC, via_map, via_serve]
  refine congrArg _ ?_
  show (Named.padding Φ x w.1).serve H w.2 = _
  rcases x with x | y
  swap; · exact congrArg (Prog.bind · _) (move (.inr y) w.2)
  cases x with
  | reply c r held sum tags =>
    simp only [Named.padding, paddingParts, padding]
    rcases w.1.runs[c]? with _ | ⟨i, t⟩
    · simp only [via_map, serve_map, ps]; rfl
    rcases w.1.ready.lookup c with _ | ⟨ns, x⟩
    · simp only [via_map, serve_map, ps]; rfl
    dsimp only
    split_ifs
    swap; · simp only [via_map, serve_map, ps]; rfl
    simp only [via_bind, via_map, serve_seq, serve_map, ps, Named.zeroShare, zeroShare, via_list]
    refine congrArg (fun p => (_ <$> p) >>= _) (serve_list (fun j z => ?_) _ _)
    generalize (t, [bare { r with nonces := ns }]) = d
    have e : keyOf (nameOf d) (min i j) (max i j) = keyOf (nameOf d) i j ∧ Γ.marked (min i j) (max i j) d = Γ.marked i j d := by
      rcases le_total i j with c | c
      · rw [min_eq_left c, max_eq_right c]; exact ⟨rfl, rfl⟩
      · rw [min_eq_right c, max_eq_left c]; exact ⟨keyOf_comm .., marked_comm ..⟩
    by_cases c : j ∈ G.C
    · simp only [if_pos c, Plain.handle, Suite.flat, e.1, e.2]; rfl
    · rw [if_neg c, if_neg c]
      exact congrArg (fun a => (Prog.ask (.inr a) fun y => .ret (if i < j then y.2 else -y.2, z) : Lines F Γ _))
        (show (Plain.handle (.inr (min i j, max i j, d)), Γ.flat (.inr (min i j, max i j, d))) =
          ((keyOf (nameOf d) i j, min i j, max i j), .inr (min i j, max i j, chain (Γ.hash ∘ .inl) (nameOf d) (Γ.marked i j d).2)) by
          simp only [Plain.handle, Suite.flat, e.1, e.2])
  | _ => simp only [Named.padding, paddingParts, padding, via_map, serve_map, ps]; rfl

theorem misread_groundC (x : (Op F ⊕ Prim Γ) ⊕ Small Γ) (z : Held Γ) :
    (Named.groundC ρ s x z).Calls misread (1 * (Sum.elim (onPrim toSelf) (fun _ => false) x).toNat) := by
  have one (o : Option (Party G)) (k : Named Γ) (i j y m) (h : (misread (O := Top F) (.inr (o, .inl y))).toNat ≤ m) :
      ((stream k i j y).via fun y => (.ask (.inr (o, .inl y.2)) fun r => .ret r.1 : Named.Lines F Γ _)).Calls misread m := by
    unfold stream; split_ifs
    exacts [trivial, ⟨h, fun _ => trivial⟩]
  have ok {i j : Party G} {y : In G} {b : Bool} (hb : b = false → i ≠ j) (h : (handle y).2 = (min i j, max i j)) :
      (misread (O := Top F) (.inr (some i, .inl y))).toNat ≤ 1 * b.toNat := by
    cases b
    · simp only [misread, Sum.elim_inr, Plain.handle, h, fits (hb rfl), not_true, decide_false]; rfl
    · exact Bool.toNat_le _
  rcases x with (x | x) | y
  · exact Prog.Calls.map (Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0))
  · cases x with
    | toss x => exact Prog.Calls.map (Prog.Calls.serve (o := fun _ => false) (k := 0) (fun _ _ => by exact fun _ => trivial) (.none _ 0) _)
    | tag e i j d x => exact Prog.Calls.map (via_map .. ▸ Prog.Calls.map (one _ _ _ _ _ _ (ok (by simp [onPrim, toSelf]) rfl)))
    | test e j i d x t =>
      exact Prog.Calls.map (via_map .. ▸ Prog.Calls.map (one _ _ _ _ _ _ (ok (j := j) (by simp [onPrim, toSelf, eq_comm])
        (by rw [min_comm, max_comm]; rfl))))
    | encrypt n i j m => exact Prog.Calls.map (via_map .. ▸ Prog.Calls.map (one _ _ _ _ _ _ (ok (by simp [onPrim, toSelf]) rfl)))
    | receive n i sum =>
      refine Prog.Calls.map ?_
      simp only [primitives, via_map, via_list]
      exact Prog.Calls.map (calls_mem fun j h => Prog.Calls.map (one _ _ _ _ _ _ (ok (j := j) (b := false)
        (fun _ => (ne_of_mem_erase ((mem_sort _).1 h)).symm) (by rw [min_comm, max_comm]; rfl))))
    | key => trivial
  · exact fun _ => trivial
theorem forgetsC : ForgetsC := fun G F Γ Φ ρ L s x w => by
  refine ⟨.trans (congrArg (Prog.via · _) (funext fun y => by cases y <;> rfl)) (lines_forgetC Φ ρ L s x w), ?_⟩
  refine Prog.Calls.map (Prog.Calls.serve (k := 1) (m := 0) (o' := misread) (fun y z => ?_) (misread_padding Φ x w.1) _)
  rcases y with y | y
  swap; · exact ⟨(one_mul _).ge, fun _ => trivial⟩
  refine Prog.Calls.map (Prog.Calls.serve (k := 1) (m := 0) (misread_groundC ρ s) ?_ _)
  rcases y with y | y
  · exact Prog.Calls.via (k := 1) (m := 0) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) (self_wire L _ y z.1)
  · exact ⟨le_rfl, fun _ => trivial⟩
end MoulinUnaided.EngineWire
