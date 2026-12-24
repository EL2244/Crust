import Model.PH.Shut
import Model.PH.FitS
/-! A third message that the simulator hands on rests on a row that was said with the values of the reply. -/
namespace E2E.SR.Ft
open Classical Skel E2E E2E.RO E2E.SK
variable {K : Kem1} (cd : Codec) (U : Setup) (cap : Caps) (E : Env) (np nk cm : Nat) (named : Bool)

def Rowed (σ : Sh K) (h t : Nat) (x : RReply) (v : Vec) : Prop := v.p ≠ [] → ∃ P rid cs φ, Live σ h t P rid cs φ ∧ (φ.r = 3 →
  (rid, P.i, .row ((U.par P.hd).partySlot P.i) φ.I ((U.par P.hd).opens cs φ.I x.x.com.ents), v) ∈ σ.said)
def Rows2 (σ : Sh K) (o : List ((Nat × Nat × RReply × Bytes × Nat) × Nat × Nat × Vec)) : Prop :=
  (o.map (·.1.1)).Nodup → ∀ e ∈ o, Rowed U σ e.1.1 e.1.2.1 e.1.2.2.1 e.2.2.2
variable {σ σ' : Sh K} {h t : Nat} {P : RProc K} {rid : Y} {cs : List Common} {φ : RPhase}
theorem Live.set (a : Live σ h t P rid cs φ) (m : More σ σ') (ψ : RPhase) :
    Live { σ' with w := σ'.w.put h { P with phases := P.phases.set t ψ } } h t { P with phases := P.phases.set t ψ } rid cs ψ :=
  ⟨List.getElem?_set_self (by rw [m.1]; exact (List.getElem?_eq_some_iff.1 a.1).1), a.2.1, a.2.2.1, a.2.2.2.1,
    List.getElem?_set_self (List.getElem?_eq_some_iff.1 a.2.2.2.2).1⟩
theorem row_one (a : Live σ h t P rid cs φ) (k x sum) :
    MAll (fun r => Rowed U r.2 h t x r.1.ent) (sOne cd U E nk cm σ h P rid cs k t φ x sum) := by
  unfold sOne
  refine MAll.skip _ fun ok => ?_
  split
  · exact .ret fun n => absurd rfl n
  refine MAll.skip _ fun tg => (all_speak (.refl σ) _ _ _ _).bind fun u hu => ?_
  split
  · exact .ret fun n => absurd rfl n
  refine (all_seeds _ _ _ hu.1).bind fun σ₁ m => MAll.skip _ fun o => ?_
  cases o with
  | none => exact .ret fun n => absurd rfl n
  | some L =>
    refine MAll.skip _ fun th => (all_speak m _ _ _ _).bind fun v hv => MAll.skip _ fun tags => .ret fun _ => ?_
    exact ⟨_, _, _, _, a.set hv.1 _, fun e => absurd e (by show (2 : Nat) ≠ 3; decide)⟩
theorem row_two (a : Live σ h t P rid cs φ) (x lk) : MAll (fun r => Rowed U r.2 h t x r.1.ent) (sTwo cd U nk cm σ h P rid cs t φ x lk) := by
  unfold sTwo
  refine MAll.skip _ fun tg => ?_
  split
  · exact .ret fun n => absurd rfl n
  exact (all_speak (.refl σ) _ _ _ _).bind fun v hv => MAll.skip _ fun l => .ret fun _ => ⟨_, _, _, _, a.set hv.1 _, fun _ => hv.2⟩
theorem row_phase (σ : Sh K) (h t x sum lk) :
    MAll (fun r => Rowed U r.2 h t x r.1.ent) (sstep0 cd U cap E np nk cm named σ (.phase h t x sum lk)) := by
  have q : MAll (K := K) (fun r : RAns K × Sh K => Rowed U r.2 h t x r.1.ent) (.ret (.quiet, σ)) := .ret fun n => absurd rfl n
  rw [sstep0]
  unfold sPhase
  split
  · next P a1 =>
    split
    · next rid cs k φ a2 a3 a4 _ a5 =>
      split
      · exact q
      dsimp only
      split
      · exact row_one cd U E nk cm ⟨a1, a2, a3, a4, a5⟩ _ _ _
      split
      · exact row_two cd U nk cm ⟨a1, a2, a3, a4, a5⟩ _ _
      · exact q
    · exact q
  · exact q
theorem all_and {Q A α : Type} {p q : α → Prop} {T : Prog Q A α} (a : All p T) (b : All q T) : All (fun x => p x ∧ q x) T := by
  induction T with
  | ret x => exact ⟨a, b⟩
  | ask c k ih => exact fun y => ih y (a y) (b y)
  | coin d k ih => exact fun y => ih y (a y) (b y)
attribute [local irreducible] sstep0 in
theorem row_replay : ∀ (l : List (Nat × Nat × RReply × Bytes × Nat)) (z : Sh K × SB K),
    All (fun r => Rows2 U r.2.1 (l.zip r.1)) ((replay l).via (sstep cd U cap E np nk cm named) z)
  | [], _ => fun _ _ m => nomatch m
  | y :: l, z => by
    have one : All (fun r => Rowed U r.2.1 y.1 y.2.1 y.2.2.1 r.1.ent)
        (sstep cd U cap E np nk cm named z (.phase y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2)) :=
      All.bind (row_phase cd U cap E np nk cm named _ y.1 y.2.1 _ _ _ z.2) fun _ m => m
    refine All.bind one fun u m1 => ?_
    show All _ (((replay l).bind _).via _ _)
    rw [via_bind]
    refine All.bind (all_and (all_replay cd U cap E np nk cm named l u.2) (row_replay l u.2)) fun r ⟨⟨r1, r2, r3, _⟩, r4⟩ n e m => ?_
    have n := List.nodup_cons.1 n
    rcases List.mem_cons.1 m with rfl | m
    · intro ne
      obtain ⟨P, rid, cs, φ, b1, b2⟩ := m1 ne
      have ln : l.length ≤ r.1.length := by have := congrArg List.length r1; simp only [List.length_map] at this; omega
      have eq : (l.zip r.1).map (·.1.1) = l.map (·.1) := by
        rw [← congrArg (List.map (·.1)) (List.map_fst_zip ln), List.map_map]; rfl
      exact ⟨P, rid, cs, φ, ⟨(r3 _ (eq ▸ n.1)).trans b1.1, b1.2⟩, fun c => r2 (b2 c)⟩
    · exact r4 n.2 e m
theorem all_rows {β : Type} (T : Prog (RCmd K) (RAns K) (List (Nat × Nat × RReply × Bytes × Nat) × β)) (z : Sh K × SB K) :
    All (fun r => Rows2 U r.2.1 r.1.1) ((T.bind fun a => (replay2 a.1).map (·, a.2)).via (sstep cd U cap E np nk cm named) z) := by
  rw [via_bind]
  refine All.bind' _ fun r => ?_
  unfold replay2 Prog.map
  rw [via_bind, via_bind]
  exact All.bind (All.bind (p' := fun u : List _ × Sh K × SB K => Rows2 U u.2.1 u.1)
    (row_replay cd U cap E np nk cm named r.1.1 r.2) fun _ a => a) fun _ a => a

end E2E.SR.Ft
