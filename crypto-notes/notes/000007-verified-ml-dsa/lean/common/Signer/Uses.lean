import Signer.UsesA
import Signer.Run
/-! The solvers of SelfTargetMSIS use the table of SampleInBall at most as often as they may ask their oracle. -/
namespace MlDsa.Signer
open Skel Skel.Q Classical Spec Quant Quant.Cnt
open Problems (Y Env Rho Mat Sb Sol)
open Cover (Rets)
namespace Use
variable {G : Reg XQ Y} (xa : Rho → Mat) (pad : Orc.Pad) (k : Problems.Key)

theorem pass_eq (v : View) (sb sb' : Sb) (h : ∀ c ∈ keys v.y, sb c = sb' c) : passOf ⟨xa, sb⟩ k v = passOf ⟨xa, sb'⟩ k v := by
  unfold passOf
  rw [chal_eq xa h, full_eq xa h]
def Ok (w : Top) : Prop := ∀ e ∈ w.memo, e.2.length ≤ 1024
theorem Ok.look {w : Top} (h : Ok w) (a) (l) (e : w.memo.lookup a = some l) : l.length ≤ 1024 :=
  have ⟨x, m, z⟩ := lookup_mem e
  z ▸ h x m
def cost (c : Cmd) : Nat := c.isXof + 4096 * c.isSign
theorem wrap_vp (w : Top) (c : Cmd) (h : Ok w) : VP any (cost c) fun sb => wrap ⟨xa, sb⟩ pad k w c := by
  cases c with
  | xof p => exact known_vp xa pad p fun o => (o.elim (askH p) .ret).map fun y => (Ans.y y, w)
  | sign g quick ext msg rnd =>
    simp only [wrap]
    split
    · split
      · exact .ret _
      · exact VP.after _ fun μ => loop_vp _ (h.look _) (fun sb v => (passOf ⟨xa, sb⟩ k v).stops) (keys ·.y) (fun _ => Nat.le_refl 2)
          (fun sb => passOf ⟨xa, sb⟩ k) (pass_eq xa k) (fun v sb sb' e => by rw [pass_eq xa k v sb sb' e]) _
          fun l p => (Ans.seen ((.reveal (Problems.rhoBytes k.ρ) :: events quick p).map outside), { w with memo := ((rnd, μ), l) :: w.memo })
    · exact .ret _
  | _ => exact .of_eq fun _ => rfl
theorem wrap_ok (E : Env) (w : Top) (c : Cmd) (h : Ok w) : Rets (fun r => Ok r.2) (wrap E pad k w c) := by
  cases c with
  | xof p => exact Cover.rets_map _ fun _ => h
  | make =>
    simp only [wrap]
    split
    · exact h
    · intro ss _
      dsimp only
      split
      · exact h
      · exact Cover.rets_map _ fun _ => h
  | sign g quick ext msg rnd =>
    simp only [wrap]
    split
    · split
      · exact h
      · exact Cover.rets_bind _ fun μ => (loop_len _ (h.look _) _ _).map fun l hl e m =>
          (List.mem_cons.1 m).elim (fun z => z ▸ hl) (h e)
    · exact h
  | again g | expose g => exact Cover.rets_fail _
theorem w1_eq (σ : Bytes) {sb sb' : Sb} (e : sb (key (Sig.Encode.sigC σ)) = sb' (key (Sig.Encode.sigC σ))) :
    Problems.sigW1 ⟨xa, sb⟩ k σ = Problems.sigW1 ⟨xa, sb'⟩ k σ ∧ Problems.solOf ⟨xa, sb⟩ k σ = Problems.solOf ⟨xa, sb'⟩ k σ :=
  have x := sib_eq xa e
  ⟨by unfold Problems.sigW1; rw [x], by funext w μ; unfold Problems.solOf; rw [x]⟩
theorem claim_vp (r) : VP any 1 fun sb => claim ⟨xa, sb⟩ k r :=
  .loc [key (Sig.Encode.sigC r.1.2.2.nat)] (fun sb sb' e => by
    have x := w1_eq xa k r.1.2.2.nat (e _ List.mem_cons_self)
    unfold claim
    rw [x.1, x.2]) (Nat.le_refl _)
theorem sim_vp (M : Mat) (t) (l : Book) (q : Low) : VP any (2 * q.isReq) fun sb => simStep M (Env.chal ⟨xa, sb⟩) t l q := by
  cases q with
  | inl p => simp only [simStep]; exact .const _
  | inr r =>
    simp only [simStep]
    exact .coin _ fun y _ => .loc (keys y) (fun sb sb' e => by rw [simView_eq M t r (chal_eq xa e)]) (Nat.le_refl 2)

theorem hardQ_uses {A : AdvQ G} {q n : Nat} (hq : A.Budget Cmd.isXof 1 q) (hn : A.Budget Cmd.isSign 0 n) (M t) :
    Uses (q + 4096 * n + 1 + 2 * (1024 * n)) fun sb => (hardQ A).solve sb M t :=
  uses_setUp M (fun x => (simulateQ A x t).map (·.1)) fun xa pad ρ =>
    W.via (land_via xa pad (c := cost) (hq.add (hn.scale 4096)) (wrap_vp xa pad ⟨ρ, t⟩) (fun _ => wrap_ok pad _ _) (claim_vp xa _)
      (t := {}) (fun _ m => nomatch m)) (c := fun q => 2 * q.isReq) (fun _ => (lowered_req _ _ _ hn).scale 2) Book.ov
      (sim_vp xa (xa ρ) t) (fun _ _ _ => retsK_true _) _ []
theorem hard_uses (R : Reg Bytes Y) {A : Adv} {q n : Nat} (hq : A.Budget Cmd.isXof q) (hn : A.Budget Cmd.isSign n) (M t) :
    Uses (q + 4096 * n + 1 + 2 * (1024 * n)) fun sb => (.ofProg ((hard A).solve sb M t) : QP R Bytes Y Sol) := by
  have bq : (QP.ofProg A : AdvQ Join.unit).Budget Cmd.isXof 0 q := .ofProg hq
  have bn : (QP.ofProg A : AdvQ Join.unit).Budget Cmd.isSign 0 n := .ofProg hn
  refine uses_setUp M (fun x => .ofProg ((((simulate A x t).map (·.1)).via (spare inH) []).map (·.1))) fun xa pad ρ =>
    W.ofProg (VP.map (VP.via ?_ _ _) _)
  have a := vp_via (VP.const (k := 0) A) (c := cost) (fun _ => Join.of_ofProg (bq.add (bn.scale 4096))) (wrap_vp xa pad ⟨ρ, t⟩)
    (fun _ => wrap_ok pad _ _) (claim_vp xa ⟨ρ, t⟩) (t := {}) fun _ m => nomatch m
  have b := vp_via a (c := fun q => 2 * q.isReq) (m := 2 * (1024 * n)) (fun sb => by
      have z := (lowered_req ⟨xa, sb⟩ pad ⟨ρ, t⟩ bn).scale 2
      rw [lowered, Join.land_ofProg, QP.via_ofProg, ← QP.ofProg_bind] at z
      exact Join.of_ofProg z) (I := fun _ => True) (fun l q _ => sim_vp xa (xa ρ) t l q) (fun _ _ _ _ => Cover.rets_true _)
    (k := 0) (fin := fun _ r => .ret r.1) (fun _ => .ret _) (t := []) trivial
  exact .more b (by omega)
theorem more {X α : Type} {R : Reg X Y} {k k' : Nat} {F : Sb → QP R X Y α} (h : Uses k' F) (l : k' ≤ k) : Uses k F :=
  .same h l fun _ => ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ b => b⟩
end Use
open Use Join

variable {code : Entry → Lang.Proc} (F : Fine code) {q k n : Nat}
include F
theorem Use.one_uses (R : Reg Bytes Y) {P : Adv} (hq : P.Budget Cmd.isXof q) (hk : P.Budget Cmd.isMake k) (hn : P.Budget Cmd.isSign n)
    (g M t) : Uses (all q k n) fun sb => (.ofProg ((hard (one code P g)).solve sb M t) : QP R Bytes Y Sol) :=
  have b := one_ofProg code P g ▸ (bud_ofProg (G := unit) hq hk hn).one F g
  more (hard_uses R (of_ofProg b.xof) (of_ofProg b.sign) M t) (by unfold all; omega)
theorem Use.oneQ_uses {G : Reg XQ Y} {T : AdvQ G} (h : Bud T q q k n) (g M t) :
    Uses (all q k n) fun sb => (hardQ (oneQ code T g)).solve sb M t :=
  more (hardQ_uses (h.one F g).xof (h.one F g).sign M t) (by unfold all; omega)

variable {ι : Type} (tr : ι → Processor.Trs Entry)
theorem usesM (R : Reg Bytes Y) (A : Prog (Cmd × ι × Processor.Shell Entry) Ans Forgery) (hq : A.Budget (·.1.isXof) q)
    (hk : A.Budget (·.1.isMake) k) (hn : A.Budget (·.1.isSign) n) (g M t) :
    Uses (all q k n) fun sb => (.ofProg ((reduceM code tr A g).solve sb M t) : QP R Bytes Y Sol) :=
  one_uses (fine_opened F) R (through_budget (toMachine tr) hq) (through_budget _ hk) (through_budget _ hn) g M t
theorem usesMQ (G : Reg XQ Y) (A : QP G (Cmd × ι × Processor.Shell Entry) Ans Forgery) (hP : Quant.Plain A)
    (hq : A.Budget (·.1.isXof) 1 q) (hk : A.Budget (·.1.isMake) 0 k) (hn : A.Budget (·.1.isSign) 0 n) (g M t) :
    Uses (all q k n) fun sb => (reduceMQ code tr G A g).solve sb M t :=
  oneQ_uses (fine_opened F) (through_bud (toMachine tr) hP hq (sup_le hq) hk hn) g M t
end MlDsa.Signer
