import Signer.Uses
import Leaky.Key
/-! The solvers for the algorithm that shows more use the table of SampleInBall at most as often as they may ask their oracle. -/
namespace MlDsa.Signer.Leaky
open Skel Skel.Q Classical Spec Quant Quant.Cnt
open Problems (Y Env Rho Mat Sb Sol)
open Cover (Rets)
open Signer.Use
namespace Count
variable {G : Reg XQ Y} (xa : Rho → Mat) (pad : Orc.Pad) (k : Problems.Key)

theorem loud_eq (v : View) (sb sb' : Sb) (h : ∀ c ∈ keys v.y, sb c = sb' c) : loudOf ⟨xa, sb⟩ k v = loudOf ⟨xa, sb'⟩ k v := by
  unfold loudOf
  rw [pass_eq xa k v sb sb' h]
theorem wrap_vp (w : Top) (c : Cmd) (h : Ok w) : VP any (cost c) fun sb => Leaky.wrap ⟨xa, sb⟩ pad k w c := by
  cases c with
  | xof p => exact known_vp xa pad p fun o => (o.elim (askH p) .ret).map fun y => (Ans.y y, w)
  | sign g quick ext msg rnd =>
    simp only [Leaky.wrap]
    split
    · split
      · exact .ret _
      · exact VP.after _ fun μ => loop_vp _ (h.look _) (fun sb v => (passOf ⟨xa, sb⟩ k v).stops) (keys ·.y) (fun _ => Nat.le_refl 2)
          (fun sb => loudOf ⟨xa, sb⟩ k) (loud_eq xa k) (fun v sb sb' e => by rw [pass_eq xa k v sb sb' e]) _
          fun l p => (Ans.seen ((Leaky.events p).map outside), { w with memo := ((rnd, μ), l) :: w.memo })
    · exact .ret _
  | _ => exact .of_eq fun _ => rfl
theorem wrap_ok (E : Env) (w : Top) (c : Cmd) (h : Ok w) : Rets (fun r => Ok r.2) (Leaky.wrap E pad k w c) := by
  cases c with
  | xof p => exact Cover.rets_map _ fun _ => h
  | make =>
    simp only [Leaky.wrap]
    split
    · exact h
    · intro ss _
      dsimp only
      split
      · exact h
      · exact Cover.rets_map _ fun _ => h
  | sign g quick ext msg rnd =>
    simp only [Leaky.wrap]
    split
    · split
      · exact h
      · exact Cover.rets_bind _ fun μ => (loop_len _ (h.look _) _ _).map fun l hl e m =>
          (List.mem_cons.1 m).elim (fun z => z ▸ hl) (h e)
    · exact h
  | again g | expose g => exact Cover.rets_fail _

theorem hardQ_uses {A : AdvQ G} {q n : Nat} (hq : A.Budget Cmd.isXof 1 q) (hn : A.Budget Cmd.isSign 0 n) (M t) :
    Uses (q + 4096 * n + 1 + 2 * (1024 * n)) fun sb => (Leaky.hardQ A).solve sb M t :=
  uses_setUp M (fun x => (Leaky.simulateQ A x t).map (·.1)) fun xa pad ρ =>
    W.via (land_via xa pad (c := cost) (hq.add (hn.scale 4096)) (wrap_vp xa pad ⟨ρ, t⟩) (fun _ => wrap_ok pad _ _) (claim_vp xa _)
      (t := {}) (fun _ m => nomatch m)) (c := fun q => 2 * q.isReq) (fun _ => (H.lowered_req _ _ _ hn).scale 2) Book.ov
      (sim_vp xa (xa ρ) t) (fun _ _ _ => retsK_true _) _ []
theorem hard_uses (R : Reg Bytes Y) {A : Adv} {q n : Nat} (hq : A.Budget Cmd.isXof q) (hn : A.Budget Cmd.isSign n) (M t) :
    Uses (q + 4096 * n + 1 + 2 * (1024 * n)) fun sb => (.ofProg ((Leaky.hard A).solve sb M t) : QP R Bytes Y Sol) := by
  have bq : (QP.ofProg A : AdvQ Join.unit).Budget Cmd.isXof 0 q := .ofProg hq
  have bn : (QP.ofProg A : AdvQ Join.unit).Budget Cmd.isSign 0 n := .ofProg hn
  refine uses_setUp M (fun x => .ofProg ((((Leaky.simulate A x t).map (·.1)).via (spare inH) []).map (·.1))) fun xa pad ρ =>
    W.ofProg (VP.map (VP.via ?_ _ _) _)
  have a := vp_via (VP.const (k := 0) A) (c := cost) (fun _ => Join.of_ofProg (bq.add (bn.scale 4096))) (wrap_vp xa pad ⟨ρ, t⟩)
    (fun _ => wrap_ok pad _ _) (claim_vp xa ⟨ρ, t⟩) (t := {}) fun _ m => nomatch m
  have b := vp_via a (c := fun q => 2 * q.isReq) (m := 2 * (1024 * n)) (fun sb => by
      have z := (H.lowered_req ⟨xa, sb⟩ pad ⟨ρ, t⟩ bn).scale 2
      rw [Leaky.lowered, Join.land_ofProg, QP.via_ofProg, ← QP.ofProg_bind] at z
      exact Join.of_ofProg z) (I := fun _ => True) (fun l q _ => sim_vp xa (xa ρ) t l q) (fun _ _ _ _ => Cover.rets_true _)
    (k := 0) (fin := fun _ r => .ret r.1) (fun _ => .ret _) (t := []) trivial
  exact .more b (by omega)
end Count
open Count Join

variable {q k n : Nat}
theorem Count.one_uses (R : Reg Bytes Y) {P : Adv} (hq : P.Budget Cmd.isXof q) (hk : P.Budget Cmd.isMake k) (hn : P.Budget Cmd.isSign n)
    (g M t) : Uses (all q k n) fun sb => (.ofProg ((Leaky.hard (Leaky.one P g)).solve sb M t) : QP R Bytes Y Sol) :=
  have b := J.one_ofProg P g ▸ J.bud_one (bud_ofProg (G := unit) hq hk hn) g
  more (Count.hard_uses R (of_ofProg b.xof) (of_ofProg b.sign) M t) (by unfold all; omega)
/-- **Uses of the table**, for classical and for quantum adversaries. -/
theorem uses (R : Reg Bytes Y) (A : Prog (Cmd × Unit) Ans Forgery) (hq : A.Budget (·.1.isXof) q) (hk : A.Budget (·.1.isMake) k)
    (hn : A.Budget (·.1.isSign) n) (g M t) : Uses (all q k n) fun sb => (.ofProg ((Leaky.reduce A g).solve sb M t) : QP R Bytes Y Sol) :=
  Count.one_uses R (Cover.budget_mapQ (fun _ => Nat.le_refl _) hq) (Cover.budget_mapQ (fun _ => Nat.le_refl _) hk)
    (Cover.budget_mapQ (fun _ => Nat.le_refl _) hn) g M t
theorem usesQ (G : Reg XQ Y) (A : QP G (Cmd × Unit) Ans Forgery) (hP : Quant.Plain A) (hq : A.Budget (·.1.isXof) 1 q)
    (hk : A.Budget (·.1.isMake) 0 k) (hn : A.Budget (·.1.isSign) 0 n) (g M t) :
    Uses (all q k n) fun sb => (Leaky.reduceQ G A g).solve sb M t :=
  have b := J.bud_one (through_bud _ hP hq (sup_le hq) hk hn) g
  more (Count.hardQ_uses b.xof b.sign M t) (by unfold all; omega)
end MlDsa.Signer.Leaky
