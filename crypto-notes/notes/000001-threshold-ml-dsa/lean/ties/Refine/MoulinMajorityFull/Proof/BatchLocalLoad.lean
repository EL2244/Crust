import Refine.MoulinMajorityFull.Proof.BatchLoad
import Refine.MoulinMajorityFull.Proof.BatchSpread
import Refine.MoulinMajorityFull.Proof.OnlineLawsGv
import Refine.MoulinMajorityFull.Proof.StartServe
open Common
open moulin_majority_full.dist moulin_majority_full.link.Link.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Classical Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def PartyLoadAt (H0 : Here G) (k : ℕ) (x : link.Link) (H : Here G) : Prop :=
  LinkRel .committed x H ∧ H.l.task = H0.l.task ∧ H.l.party = H0.l.party ∧ H.l.start = H0.l.start ∧ H.l.attempts = H0.l.attempts ∧
    H.l.n = H0.l.n + k ∧ H.l.runBelow = H0.l.runBelow ∧ H.bare = false ∧ H.keys = H0.keys ∧ H.runs = H0.runs ∧ H.seeds = H0.seeds

variable (gok : G.Ok) (d : Duty G) (keep : OutputShares) (H0 : Here G)

include gok in
theorem party_load_spreadList (hw : System.Platform.numBits = 64) (htOk : H0.l.task.Ok) (hnp : NewPoints H0.l.task)
    (hsmall : Small H0.l.task) (hold : H0.l.party ∈ H0.l.task.parties) (hmk : ¬ (H0.l.task matches .keygen _))
    (hkeys0 : ∀ j ∈ H0.l.task.partyList, j ≠ H0.l.party → (H0.keys j).length = 64)
    (hshows0 : (H0.seeds.flatten ++ (H0.l.task.partners H0.l.party).flatMap H0.runs).length ≤ Usize.max)
    (hnew : H0.l.task.receiverList = []) (hk0 : H0.l.task.slots = 0) (hsz : H0.l.task.partyList.length ≤ 128) (htr : H0.l.attempts = 0) (hn2 : 2 ≤ H0.l.n)
    (hat : H0.l.runBelow = .inr 0)
    (hf0 : H0.l.task.rounds.getD H0.l.n [] = [.batched (nameOf wire.Name.Load) (false, 2816)])
    (hf1 : H0.l.task.rounds.getD (H0.l.n + 1) [] =
      [.echo (nameOf wire.Name.Loaded) H0.l.task.partyList H0.l.task.partyList [(false, H0.l.task.groups 2816)]]) :
    ∀ (x : link.Link) (s : Here G) (xv : OutputShares → Vals) (points : secret.Secret (alloc.vec.Vec field.Fp)),
      PartyLoadAt H0 0 x s →
      (if true = true then Audit.Tab IsP points.val 2816 (fun k => (cut (2816, 0) (xv keep) k).1) else points.val = []) →
      Meets X.toTables (fun x : link.Link => (x.line : Line)) endKind
        («open».spread_and_list field.Fp.Insts.Moulin_majority_fullOpenOpens Moulin_majority_fullOpenOpener x
          (Array.make 2#usize [wire.Name.Load, wire.Name.Loaded] (by simp)) points COORDINATES)
        ((lateP (partyRole X.K) keep (serve d keep) (openBatched H0.l.task H0.l.party (2816, 0) xv 0 .other)).run s) x.line
        fun r x' v => PartyLoadAt H0 2 x' v.2 ∧ ∃ vals y, r = core.result.Result.Ok vals ∧ v.1 = Last.done y ∧
          Goods fpLaws vals.val ∧ List.map fpLaws.val vals.val = halfRow halfP y.1 2816 := by
  intro x s xv points hx hpts
  obtain ⟨hR, ht, hse, hst', htr', hnk, hat', hb, hk, hr, hsd⟩ := hx
  have hco : COORDINATES.val = 2816 := Audit.coordinates
  have hg := Online.tab_halfRow_p (by simpa using hpts) (cut (2816, 0) (xv keep)) fun k _ => rfl
  have htr0 : s.l.attempts = 0 := by rw [htr', htr]
  have h := party_spread_and_list gok hw (q' := false) Coordinator.sided_p hR (by decide)
    (by rw [hat', hat]; simp) (by omega) (ht ▸ hmk) (ht ▸ htOk) (ht ▸ hnp) (ht ▸ hsmall) (ht ▸ hnew) (ht ▸ hk0) (ht ▸ hsz)
    (by rw [hse, ht]; exact hold) (by rw [ht, hse, hk]; exact hkeys0) (by rw [hsd, ht, hse, hr]; exact hshows0)
    (keep := keep) (serve := serve d keep) (xv := xv) (step := .other)
    (by simp) wire.Name.Load wire.Name.Loaded points COORDINATES (by omega) (by omega)
    (by simp only [Here.staged]; rw [Link.fields, if_pos htr0, hnk, ht, Nat.add_zero, hco]; exact hf0)
    (fun l₁ a b c _ e => by rw [Link.fields, if_pos (by rw [b]; exact htr0), e, hnk, a, ht, hco]; exact hf1)
    (by rw [hco]; rfl) hg.1 (by rw [hco]; simpa using hg.2)
  rw [← ht, ← hse]
  simp only [hco, Bool.false_eq_true, ↓reduceIte] at h
  refine meets_weaken h (fun _ _ k => k) ?_
  rintro r x' v ⟨hR', hTF, vals, y, rfl, hy, hgd, hv⟩
  exact ⟨⟨hR', hTF.t.trans ht, hTF.party.trans hse, hTF.start.trans hst', hTF.attempts.trans htr', by rw [hTF.n, hnk],
    hTF.at'.trans hat', by rw [hTF.bare]; exact hb, hTF.keys.trans hk, hTF.runs.trans hr, hTF.seeds.trans hsd⟩,
    vals, y, rfl, hy, hgd, hv⟩

include gok in
theorem partyLoadLaws (hw : System.Platform.numBits = 64) (htOk : H0.l.task.Ok) (hnp : NewPoints H0.l.task)
    (hsmall : Small H0.l.task) (hold : H0.l.party ∈ H0.l.task.parties) (hmk : ¬ (H0.l.task matches .keygen _))
    (hkeys0 : ∀ j ∈ H0.l.task.partyList, j ≠ H0.l.party → (H0.keys j).length = 64)
    (hshows0 : (H0.seeds.flatten ++ (H0.l.task.partners H0.l.party).flatMap H0.runs).length ≤ Usize.max)
    (hnew : H0.l.task.receiverList = []) (hk0 : H0.l.task.slots = 0) (hsz : H0.l.task.partyList.length ≤ 128) (htr : H0.l.attempts = 0) (hn2 : 2 ≤ H0.l.n)
    (hat : H0.l.runBelow = .inr 0)
    (hf0 : H0.l.task.rounds.getD H0.l.n [] = [.batched (nameOf wire.Name.Load) (false, 2816)])
    (hf1 : H0.l.task.rounds.getD (H0.l.n + 1) [] =
      [.echo (nameOf wire.Name.Loaded) H0.l.task.partyList H0.l.task.partyList [(false, H0.l.task.groups 2816)]]) :
    LoadLaws Moulin_majority_fullOpenOpener (fun x : link.Link => (x.line : Line)) (partyRole X.K) (LinkRel .committed)
      (PartyLoadAt H0) H0.l.task H0.l.party keep (serve d keep) true where
  rel _ _ _ h := h.1
  spreadList := party_load_spreadList gok d keep H0 hw htOk hnp hsmall hold hmk hkeys0 hshows0 hnew hk0 hsz htr hn2 hat hf0 hf1
  matrix s rho l := by
    have e : (serve d keep (.matrix rho) : Run G _) = lift (onOra (call (Box.Ora.a rho))) := rfl
    rw [e, exec_lift_onOra]; rfl

end Refine.MoulinMajorityFull.Batch
