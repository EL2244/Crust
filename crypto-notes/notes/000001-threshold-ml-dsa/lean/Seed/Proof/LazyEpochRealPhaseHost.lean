import Seed.Proof.LazyEpochRealPhaseRound
import Seed.Statement.LazyEpochReal
/-! # The phase's host on digests reads few cells -/
noncomputable section
namespace Seed.Lz.ER.Dg
open Classical Common Function Finset Seed.Keys Seed.KeysSim Seed.Phase Seed.Phase.Real Seed.Lz.Ph
section
variable {F : Type} [Field F] {τ : Types}
def Allowed (q : Plan F τ) (first : Finset F) (σ : Scene F τ) (j : F) : Prop :=
  j ∈ q.committee \ first ∧ j ∉ σ.corrupt ∧ (j ∉ σ.wiped ∨ (σ.mem j).last = some .gatherKeys)
theorem out_eq [Fintype F] (g : Host F τ) (σ j x) : g.out σ j x = if Allowed g.plan g.first σ j then
    Phase.round g.plan (g.tables (nameOf g.plan (σ.mem j)) (g.listed (σ.mem j) (g.filtered σ x)))
      { g.env j with seed := fun _ => (g.env j).seed (nameOf g.plan (σ.mem j)) } (σ.mem j) (g.filtered σ x) else none :=
  ite_both Iff.rfl (round_seed ..) rfl
end
variable {w : EpochReal.World}
attribute [local irreducible] wide

abbrev Tabs (w : EpochReal.World) := KeysOpen.Tables w.Sd w.Cn w.keys w.Dg
theorem c_seed (n i) : Knows w.keysCells 1 fun e => e.1.1.1 n i := (((knows_one w.Bs).row i).row n).fst.fst.fst
theorem c_key (a) : Knows w.keysCells 1 fun e => e.1.1.2.1 a := ((knows_one w.Sd).row a).fst.snd.fst.fst
theorem c_coins (a) : Knows w.keysCells 1 fun e => e.1.1.2.2 a := ((knows_one w.Cn).row a).snd.snd.fst.fst
theorem c_values (r i s) : Knows w.keysCells 1 fun e => e.1.2.1.1 r i s :=
  ((((knows_one (w.I → Zp)).row s).row i).row r).fst.fst.snd.fst
theorem c_blind (r i s) : Knows w.keysCells 1 fun e => e.1.2.1.2 r i s :=
  ((((knows_one (Fin w.k' → Zp)).row s).row i).row r).snd.fst.snd.fst
theorem c_hash (a) : Knows w.keysCells 1 fun e => e.1.2.2.1 a := ((knows_one w.Dg).row a).fst.snd.snd.fst
theorem c_stream (r b i j u) : Knows w.keysCells 1 fun e => e.1.2.2.2.1 r b i j u :=
  ((((((knows_one (Point Zp w.keys.keys.τ)).row u).row j).row i).row b).row r).fst.snd.snd.snd.fst
theorem c_weigh (r b i u) : Knows w.keysCells 1 fun e => e.1.2.2.2.2 r b i u :=
  (((((knows_one w.G').row u).row i).row b).row r).snd.snd.snd.snd.fst

variable (θ : Left w.R)
abbrev hostOn (e : w.KeysDraws) : Host Zp w.τ := KeysOpen.hostAt w.kem e.1 θ
def digOf (e : w.KeysDraws) : Dig Zp w.τ := let q := (hostOn θ e).plan
  ⟨q.run, q.part, q.id, q.junk, q.junky, q.counted, q.slice, q.read, q.go, q.kem⟩
/-- The plan on fixed draws, for all that reads no cell. -/
def still : Plan Zp w.τ := (hostOn θ (Classical.arbitrary _)).plan
theorem plan_eq (e : w.KeysDraws) : (hostOn θ e).plan = withD (still θ) (digOf θ e) := rfl
theorem hashed : Hashed w.keysCells (digOf θ) where
  run n J := (c_hash (.run (n, J))).mono one_le_two
  part y := (c_hash (.part y)).mono one_le_two
  id r i a := (c_hash (.id (r, i, a))).mono one_le_two
  junk r i u := (c_hash (.part none)).bind (f := fun y e => e.1.2.2.1 (.id (r, i, fun _ => y, mark w.keys.keys i u)))
    fun _ => c_hash _
  junky y := ((c_hash (.slice none)).map (y = ·)).mono one_le_two
  counted r y := (c_hash (.counted (r, y))).mono one_le_two
  slice y := (c_hash (.slice y)).mono one_le_two
  read c y := (c_hash (.read (c, y))).mono one_le_two
  go c y := (c_hash (.go (c, y))).mono one_le_two
theorem fed (n J) : Fed w.keysCells (fun e => (digOf θ e).kem) fun e => (hostOn θ e).tables n J where
  pair n i s := ((c_key (n, i, s)).map fun u => ((w.kem.keygen u).1, (n, i, s))).mono one_le_two
  encaps ek _ i s j := ((c_coins ((n, J), i, s, j)).map (w.kem.encaps ek)).mono one_le_two
  decaps a t := ((c_key a).map fun u => w.kem.decaps (w.kem.keygen u).2 t).mono one_le_two
  values _ i s := (c_values (n, J) i s).mono one_le_two
  blind _ i s := (c_blind (n, J) i s).mono one_le_two
  stream r b i j u := (c_stream r b i j u).mono one_le_two
  weigh r b i u := (c_weigh r b i _).mono one_le_two

variable (σ : Scene Zp w.τ) (j : Zp) (x : Inbox Zp w.τ)
theorem k_filtered : Knows w.keysCells (1 + 1) fun e => (hostOn θ e).filtered σ x := by
  refine ((c_hash (.part none)).pair (c_hash (.slice none))).of_fixes fun e e' h => ?_
  rw [Prod.mk.injEq] at h
  have : (hostOn θ e).parses = (hostOn θ e').parses := funext fun b => by
    change Parses e.1.2.2.1 b = Parses e'.1.2.2.1 b
    rcases b with _ | _ | _ | _ | _ | _ | _ | _ | (_ | _) | _ | _ | _ <;> simp only [Parses, h.1, h.2]
  unfold Host.filtered Host.Counts
  rw [this]
theorem k_listed (m : Member Zp w.τ) : Knows w.keysCells (8 * wide Zp) fun e => (hostOn θ e).listed m x := by
  unfold Host.listed
  refine knows_ite _ (knows_const (joinsIn (still θ) m (view (still θ) m x).1)) ?_
  by_cases h : m.last = some .reveal
  · simp only [h, if_true, plan_eq]
    exact (k_catchUp (hashed θ) (still θ) m x).map fun n => (frameOf (still θ) n).joins
  · simp only [h, if_false]
    exact knows_const (frameOf (still θ) m).joins
theorem k_out : Knows w.keysCells (177 * (wide Zp * wide Zp)) fun e => (hostOn θ e).out σ j x := by
  have := sq (F := Zp)
  let m := σ.mem j
  let n := nameOf (still θ) m
  let en (s : w.Bs) : Env Zp w.τ := { (hostOn θ (Classical.arbitrary _)).env j with seed := fun _ => s }
  have e : ∀ e, (hostOn θ e).out σ j x = if Allowed (still θ) θ.1 σ j then Phase.round (withD (still θ) (digOf θ e))
        ((hostOn θ e).tables n ((hostOn θ e).listed m ((hostOn θ e).filtered σ x))) (en (e.1.1.1 n j)) m
        ((hostOn θ e).filtered σ x) else none := fun e => out_eq ..
  simp only [e]
  refine knows_ite _ (Knows.mono ((k_filtered θ σ x).bind (f := fun y e => Phase.round (withD (still θ) (digOf θ e))
    ((hostOn θ e).tables n ((hostOn θ e).listed m y)) (en (e.1.1.1 n j)) m y) fun y =>
    (k_listed θ y m).bind (f := fun J e => Phase.round (withD (still θ) (digOf θ e)) ((hostOn θ e).tables n J)
      (en (e.1.1.1 n j)) m y) fun J => (c_seed n j).bind (f := fun s e => Phase.round (withD (still θ) (digOf θ e))
        ((hostOn θ e).tables n J) (en s) m y) fun s => k_round (hashed θ) (fed θ n J) (still θ) (en s) m y)
    (by omega)) (knows_const _)
theorem k_family (m : Member Zp w.τ) :
    Knows w.keysCells (12 * (wide Zp * wide Zp)) fun e => (hostOn θ e).family σ m := by
  have := sq (F := Zp)
  refine (((allFF fun i => k_countedOf (hashed θ) (still θ) (σ.mem i)).pair
    (k_countedOf (hashed θ) (still θ) m)).of_fixes fun e e' h => ?_).mono (by omega)
  rw [Prod.mk.injEq] at h
  have h1 : ∀ i, countedOf (hostOn θ e).plan (σ.mem i) = countedOf (hostOn θ e').plan (σ.mem i) := congrFun h.1
  have h2 : countedOf (hostOn θ e).plan m = countedOf (hostOn θ e').plan m := h.2
  unfold Host.family
  simp only [h1, h2]
  rfl
def isRound (a : Act Zp w.τ) : Bool := a matches .round ..
/-- The round's effect, from its result and the values of the family at 0. -/
def turn (o : Out Zp w.τ) (v : Member Zp w.τ → KeyV w.R → Zp) : Option (Option (Post Zp w.τ)) × Scene Zp w.τ :=
  match o with
  | none => (none, σ)
  | some (m, y) => (some y, { σ with
      mem := Function.update σ.mem j m, log := (y.map fun y => (j, y.1, y.2.1)).toList ++ σ.log
      secret := if m.went ∧ σ.secret = none then
        some (if w.f < #(m.out ∪ σ.exposed) then none else some (v m)) else σ.secret })
theorem act_round (g : Host Zp w.τ) : EpochReal.World.act g σ (.round j x) =
    turn σ j (if σ.secret = some none then none else g.out { σ with exposed := univ } j x) (g.family σ · 0) := rfl
theorem k_turn {o : w.KeysDraws → Out Zp w.τ} {a : ℕ} (h : Knows w.keysCells a o) :
    Knows w.keysCells (a + 12 * (wide Zp * wide Zp)) fun e => turn σ j (o e) ((hostOn θ e).family σ · 0) :=
  h.bind (f := fun o e => turn σ j o ((hostOn θ e).family σ · 0)) fun o => by
    rcases o with _ | ⟨m, y⟩
    · exact knows_const (none, σ)
    · exact (k_family θ σ m).map fun v => turn σ j (some (m, y)) fun _ => v 0
theorem k_act {n : ℕ} (hn : 189 * (wide Zp * wide Zp) ≤ n) (a : Act Zp w.τ) :
    Knows w.keysCells (cost isRound n 0 a) fun e => EpochReal.World.act (hostOn θ e) σ a := by
  cases a with
  | round j x =>
    simp only [act_round]
    generalize (univ : Finset Zp) = U
    exact (k_turn θ σ j (knows_ite (σ.secret = some none) (knows_const none)
      (k_out θ { σ with exposed := U } j x))).mono (show _ ≤ n by omega)
  | _ => exact (knows_const ()).of_fixes fun _ _ _ => rfl
theorem k_look (u : w.KeysCall) : Knows w.keysCells 2 fun e => KeysOpen.look e.1 (hostOn θ e) σ u := by
  rcases u with _ | (⟨r, i, s⟩ | a | a | ⟨n, i⟩ | _) | a | ⟨r, b, i, j, u⟩ | ⟨r, b, i, u⟩
  · exact knows_const none
  · exact ((c_values r i s).pair (c_blind r i s)).map some
  · exact ((c_key a).map some).mono one_le_two
  · exact ((c_coins a).map some).mono one_le_two
  · refine ((c_seed n i).of_fixes fun e e' h => congrArg some (ite_both ?_ (congrArg some h) rfl)).mono one_le_two
    exact or_congr_right (iff_of_eq (congrArg (fun s => (i, Ctx.name n, Body.reveal s) ∈ σ.log) h))
  · exact knows_const none
  · exact ((c_hash a).map some).mono one_le_two
  · exact ((c_stream r b i j u).map some).mono one_le_two
  · exact ((c_weigh r b i u).map some).mono one_le_two
end Seed.Lz.ER.Dg
