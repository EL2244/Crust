import Model.PB.RfGate
set_option linter.unusedSectionVars false
namespace E2E.PB.Rf
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog
attribute [local instance] Semiring.natCast Ring.intCast

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h : VH} {g : G2} {s : SSt} {ps : FS} {τ : Tb}
attribute [local irreducible] pickPts FKey.key FKey.kr Env.chal muProg pickSeed hidK hidB hk d2Of tab look
  bytesOf FKey.rho liveOf HBat.w HBat.v Par.kits wsOf StH.at G2.tout G2.tkey Views.out Views.key shut zShare keyOf partOf Views.opens

theorem via_ask {α : Type} (n : Nat) (q : QH) (c : AH → FP' α) : (Prog.ask q c).via (funH E k n) ps =
    (funH E k n ps q).bind fun r => (c r.1).via (funH E k n) r.2 := rfl

section
variable (hI : Inv E cap k j (h, g)) (L0 : LinkB E cap k j (h, g) (s, ps) τ) {n : Nat} {i : Id} {R : Par} {x : Fix} (hB : IsBat g n R x)
include hI L0 hB
local notation "VV" => viewsOf E (G2.s g) R (Fix.cs x) n
theorem does_key {I l y} (hl : Legal E h cap (.form n i (.key I l y))) : Does E cap k j h g s ps τ n R x i (.key I l y) := by
  intro sh ke v ev
  obtain ⟨lt, t⟩ := truth_key hI hB (.inl hl)
  obtain ⟨-, o, c, -⟩ := picked hI L0 hB t
  have L1 := LB.of_link hI L0 (.form n i (.key I l y), .vec v)
  simp only [What.job, work, c, lt, if_true]
  refine Sure.ret ⟨congrArg AH.vec ev.symm, ?_⟩
  dsimp only
  split
  · exact LB.to_link (ps := { ps with ret := (back I l).map (g.s.blk n, ·) ++ ps.ret })
      { L1 with cov := fun n' R' x' a i' w v' f => covers_mono (L1.cov n' R' x' a i' w v' f) (fun _ m => m) (kept_sub fun _ m => m)
                  fun _ m => List.mem_append_right _ m }
      fun _ => ⟨trivial, fun _ c m => List.mem_append_left _ (List.mem_map_of_mem m)⟩
  · next q =>
    have z : v = .nil := ev.trans (if_neg q)
    exact L1.to_link fun _ => ⟨trivial, fun b => by rw [z] at b; cases b⟩

theorem encResp_eq {I y} (hl : Legal E h cap (.encResp n i I y)) :
    funH E k cap.blk ps (.job (g.s.blk n) i (y.job I)) = (shut (g.tout k n i) (g.tkey k n i) I y).map fun b => (.bytes b, ps) := by
  obtain ⟨sh, ke⟩ := has_shift hI L0 hB
  cases y with
  | encResp l c =>
    obtain ⟨-, -, -, st, L, v, a, t, f, e⟩ := hl
    obtain ⟨hi, hp⟩ := truth_ready hI hB (.inr ⟨v, f⟩) rfl
    obtain ⟨rd, o, c1, ln, all⟩ := picked hI L0 hB ⟨_, _, _, _, f⟩
    obtain ⟨e1, e2⟩ := (truth_vis hI hB hp).2 i hi
    have hy : o[l]? = some c := by rw [← rows_snd VV I o, ← all _ _ _ _ f, List.getElem?_map, e]; rfl
    have lt : l < 2 * (nonces I).length := ln ▸ (List.getElem?_eq_some_iff.1 hy).1
    have gd : o.getD l 0 = c := by rw [List.getD_eq_getElem?_getD, hy]; rfl
    rw [job_eq L0 hB rd hi ke, e1, e2]
    simp only [Shut.job, work, c1, lt, if_true, gd]
  | part G L l =>
    obtain ⟨-, -, -, -, p0, p1, v, f⟩ := hl
    obtain ⟨hi, hp⟩ := truth_ready hI hB (.inr ⟨v, f⟩) rfl
    obtain ⟨rfl, t, tr⟩ := truth_row hI hB (.inr ⟨v, f⟩)
    obtain ⟨rd, o, c1, -, all⟩ := picked hI L0 hB t
    obtain ⟨e1, e2⟩ := (truth_vis hI hB hp).2 i hi
    rw [job_eq L0 hB rd hi ke, e1, e2, tr o all]
    simp only [Shut.job, work, c1, p0, p1, and_self, if_true]
    rfl

theorem does_all {w} (nl : w.lin = false) (hr : n ∈ s.rdy) (hl : Legal E h cap (.form n i w)) : Does E cap k j h g s ps τ n R x i w := by
  cases w with
  | psi I M => exact does_psi hI L0 hB hr hl
  | v st I L => exact does_v hI L0 hB hl
  | row G I L => exact does_row hI L0 hB hl
  | chk G I l ys => exact does_chk hI L0 hB hl
  | key I l y => exact does_key hI L0 hB hl
  | _ => cases nl

/-- The batch is named ready at its first job. -/
theorem ent_job {w} (nl : w.lin = false) (hl : Legal E h cap (.form n i w)) (v0 : Vec) :
    Sure ((entry E s R x.cs n i v0 w).via (funH E k cap.blk) ps) τ (PostE E cap k j h g n i w) := by
  obtain ⟨hi, hp⟩ := truth_ready hI hB (.inl hl) nl
  obtain ⟨ok, tv⟩ := truth_vis hI hB hp
  have LL := LB.self L0
  have hb : s.blk n = g.s.blk n := by rw [L0.core]; rfl
  have hv : viewsOf E s R x.cs n = VV := by rw [L0.core]; rfl
  have ev : g.entry E k n i w = form E ((VV).out k (g.bat R n) i) ((VV).key k i) w := by
    simp only [G2.entry, nl, Bool.false_eq_true, if_false, (tv i hi).1, (tv i hi).2]
  have go : ∀ ps', LinkB E cap k j (h, g) ({ s with rdy := n :: s.rdy }, ps') τ →
      Sure ((Prog.ask (.job (g.s.blk n) i w.job) fun a => match a with
        | .vec z => (.ret (.vec z, { s with rdy := n :: s.rdy, msgs := msgsOf w s.msgs }) : FP' (VA × SSt))
        | _ => Prog.fail).via (funH E k cap.blk) ps') τ (PostE E cap k j h g n i w) := fun ps' L1 => by
    obtain ⟨sh, ke⟩ := has_shift hI L1 hB
    rw [via_ask, job_eq L1 hB List.mem_cons_self hi ke]
    refine (does_all hI L1 hB nl List.mem_cons_self hl sh ke _ ev).bind fun r τ' ⟨a, b⟩ => ?_
    rw [a]
    exact Sure.ret ⟨rfl, b⟩
  have cv : ∀ ps' : FS, ps'.phs = ps.phs → ps'.ret = ps.ret → ∀ n' R' x', IsBat g n' R' x' → ∀ i w v, h.Formed n' i w v →
      Covers (n :: s.rdy) ps' n' (g.s.blk n') v w := fun ps' e1 e2 n' R' x' a i' w' v' f =>
    covers_mono (LL.cov n' R' x' a i' w' v' f) (fun _ m => List.mem_cons_of_mem _ m) (kept_sub fun _ m => e1 ▸ m) fun _ m => e2 ▸ m
  unfold entry
  rw [if_neg (by rw [nl]; decide), hb, hv]
  dsimp only
  split
  · next c =>
    exact go ps (LB.link (s := { s with rdy := n :: s.rdy }) { LL with
      rdy := fun m a => LL.rdy m ((List.mem_cons.1 a).elim (fun e => e ▸ c) id)
      vw := fun b a => let ⟨m, d, e⟩ := LL.vw b a; ⟨m, List.mem_cons_of_mem _ d, e⟩
      cov := cv ps rfl rfl })
  · next c =>
    have ne : ∀ m ∈ s.rdy, g.s.blk m ≠ g.s.blk n := fun m a e => by
      obtain ⟨R', x', _, d, -⟩ := LL.rdy m a
      exact c ((LL.bat n R x hB).2 m R' x' d e ▸ a)
    have no : ps.vw (g.s.blk n) = none := Classical.byContradiction fun z => let ⟨m, a, e⟩ := LL.vw _ z; ne m a e.symm
    have e : funH E k cap.blk ps (.ready (g.s.blk n) VV) = .ret (.vec .nil, { ps with vw := upd ps.vw (g.s.blk n) (some VV) }) := by
      simp only [funH, (LL.bat n R x hB).1]
      rw [if_pos ⟨no, ok⟩]
    rw [via_ask, e]
    refine go _ (LB.link (s := { s with rdy := n :: s.rdy }) (ps := { ps with vw := upd ps.vw (g.s.blk n) (some VV) }) { LL with
      rdy := fun m a => ?_, vw := fun b a => ?_, cov := cv _ rfl rfl })
    · rcases List.mem_cons.1 a with rfl | a
      · exact ⟨R, x, _, hB, upd_self _ _ _, hp, vat_refl _ _⟩
      · obtain ⟨R', x', V, d1, d2, d3⟩ := LL.rdy m a
        exact ⟨R', x', V, d1, (upd_ne _ _ (ne m a)).trans d2, d3⟩
    · by_cases q : b = g.s.blk n
      · exact ⟨n, List.mem_cons_self, q⟩
      · obtain ⟨m, d, e⟩ := LL.vw b fun z => a ((upd_ne _ _ q).trans z)
        exact ⟨m, List.mem_cons_of_mem _ d, e⟩
end

end E2E.PB.Rf
