import Model.PB.RfHid
set_option linter.unusedSectionVars false
namespace E2E.PB.Rf
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog
attribute [local instance] Semiring.natCast Ring.intCast

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h : VH} {g : G2} {s : SSt} {ps : FS} {τ : Tb}
attribute [local irreducible] pickPts FKey.key FKey.kr Env.chal muProg pickSeed hidK hidB hk d2Of tab look
  bytesOf FKey.rho liveOf HBat.w HBat.v Par.kits wsOf StH.at G2.tout G2.tkey Views.out Views.key shut zShare keyOf partOf

def msgsOf (w : What) (l : List Bytes) : List Bytes := match w with | .psi _ M => M :: l | _ => l
/-- The functionality does the job for w as the vault forms it. -/
def Does (E : Env) (cap : Caps) (k : FKey) (j : Nat) (h : VH) (g : G2) (s : SSt) (ps : FS) (τ : Tb) (n : Nat) (R : Par) (x : Fix) (i : Id)
    (w : What) : Prop := ∀ sh, ps.kr.e = some sh → ∀ v, v = form E ((viewsOf E g.s R x.cs n).out k (g.bat R n) i) ((viewsOf E g.s R x.cs n).key k i) w →
  Sure (work E k sh ps (g.s.blk n) (g.bat R n) (viewsOf E g.s R x.cs n) i w.job) τ fun r τ' => r.1 = .vec v ∧
    LinkB E cap k j ((.form n i w, .vec v) :: h, g) ({ s with msgs := msgsOf w s.msgs }, r.2) τ'

section
variable (hI : Inv E cap k j (h, g)) (L0 : LinkB E cap k j (h, g) (s, ps) τ) {n : Nat} {i : Id} {R : Par} {x : Fix} (hB : IsBat g n R x)
include hI L0 hB
local notation "VV" => viewsOf E (G2.s g) R (Fix.cs x) n
theorem hid_load' {v ρ K} (hl : Legal E h cap (.form n i (.load ρ K))) :
    Sure ((hidden s n (.load ρ K)).via (funH E k cap.blk) ps) τ (Post E cap k j h g n i (.load ρ K) v) := by
  obtain ⟨rfl, rfl⟩ := truth_load hI hB (.inl hl)
  obtain ⟨hn, hk, ω, t, e⟩ := hB
  obtain ⟨_, _, a, _, _, c⟩ := hI.2.kb n hn R ω t x e
  have ws : s.ws n = wsOf E k (g.bat R n) := by rw [← (c hk).2.1, L0.core]; rfl
  refine Sure.ret ⟨?_, LB.of_link hI L0 _, fun _ => ⟨trivial, trivial⟩⟩
  rw [hid_bat ⟨hn, hk, ω, t, e⟩]
  exact (ws ▸ (hid_load E k (g.bat R n) _ _)).symm

theorem does_psi {I M} (hr : n ∈ s.rdy) (hl : Legal E h cap (.form n i (.psi I M))) : Does E cap k j h g s ps τ n R x i (.psi I M) := by
  intro sh ke v ev
  obtain ⟨sp, hp, hdis, hret⟩ := truth_psi hI hB (.inl hl)
  have L1 := LB.of_link hI L0 (.form n i (.psi I M), .vec v)
  simp only [What.job, work]
  cases c : ps.at (g.s.blk n) I with
  | some y =>
    obtain ⟨φ, u⟩ := y
    obtain ⟨c1, c2, rfl⟩ := at_some c
    obtain ⟨i2, v2, f2⟩ := ((LB.self L0).phAt hB (List.mem_of_getElem? c1) c2).1
    dsimp only
    rw [if_pos (same_msg sp (hdis i2 _ _ v2 f2))]
    exact Sure.ret ⟨congrArg AH.vec ev.symm, LB.to_link (s := { s with msgs := M :: s.msgs })
      { L1 with sg := fun M' m => List.mem_cons_of_mem _ (L1.sg M' m) }
      fun _ => ⟨trivial, hr, φ, List.mem_of_getElem? c1, c2, rfl, trivial⟩⟩
  | none =>
    have new := at_none c
    have test : Shape I ∧ phNo I < min nPh ((VV).vt.length / 3) ∧
        (∀ φ ∈ ps.phs, φ.b = g.s.blk n → ∀ c ∈ I, c ∉ φ.I) ∧ ∀ c ∈ I.dropLast, 32 ≤ c → (g.s.blk n, c) ∈ ps.ret := by
      refine ⟨sp, hp, fun φ m e => ?_, fun c m l => ?_⟩
      · obtain ⟨i', v', f⟩ := ((LB.self L0).phAt hB m e).1
        exact (hdis i' _ _ v' f).resolve_left fun z => new φ m e z.1
      · obtain ⟨i', I', l', y, f, q⟩ := hret c m l
        exact L1.cov n R x hB i' _ _ f rfl c q
    dsimp only
    rw [if_neg (not_not_intro test)]
    refine Sure.ret ⟨congrArg AH.vec ev.symm, LB.to_link (s := { s with msgs := M :: s.msgs })
      (ps := { ps with phs := ps.phs ++ [{ b := g.s.blk n, I := I, M := M }], msgs := M :: ps.msgs }) { L1 with
        phs := fun φ m => ?_, one := fun u u' φ φ' a a' b b' => ?_
        cov := fun n' R' x' a i' w v' f => covers_mono (L1.cov n' R' x' a i' w v' f) (fun _ m => m)
          (kept_sub fun _ m => List.mem_append_left _ m) fun _ m => m
        msgs := fun M' m => ?_, sg := fun M' m => ?_ }
      fun _ => ⟨trivial, hr, _, List.mem_append_right _ List.mem_cons_self, rfl, rfl, trivial⟩⟩
    · rcases List.mem_append.1 m with m | m
      · exact L1.phs φ m
      · cases List.mem_singleton.1 m
        exact ⟨n, R, x, hB, rfl, ⟨i, v, List.mem_cons_self⟩, nofun⟩
    · have key : ∀ (u : Nat) (φ : PhH), (ps.phs ++ [({ b := g.s.blk n, I := I, M := M } : PhH)])[u]? = some φ →
          ps.phs[u]? = some φ ∨ (u = ps.phs.length ∧ φ.b = g.s.blk n ∧ φ.I = I) := fun u φ a => by
        by_cases q : u < ps.phs.length
        · exact .inl (by rwa [List.getElem?_append_left q] at a)
        · rw [List.getElem?_append_right (by omega)] at a
          have := (List.getElem?_eq_some_iff.1 a).1
          simp only [List.length_singleton] at this
          rw [show u - ps.phs.length = 0 by omega] at a
          cases a; exact .inr ⟨by omega, rfl, rfl⟩
      rcases key u φ a with p | p <;> rcases key u' φ' a' with p' | p'
      · exact L1.one u u' φ φ' p p' b b'
      · exact absurd (b'.trans p'.2.2) (new φ (List.mem_of_getElem? p) (b.trans p'.2.1))
      · exact absurd (b'.symm.trans p.2.2) (new φ' (List.mem_of_getElem? p') (b.symm.trans p.2.1))
      · omega
    · rcases List.mem_cons.1 m with rfl | m
      · exact ⟨n, hB.1, i, I, v, List.mem_cons_self⟩
      · exact L1.msgs M' m
    · exact List.mem_cons.2 ((List.mem_cons.1 m).imp_right (L1.sg M'))

theorem does_v {st I L} (hl : Legal E h cap (.form n i (.v st I L))) : Does E cap k j h g s ps τ n R x i (.v st I L) := by
  intro sh ke v ev
  obtain ⟨hst, -, φ, u, o, tr, μ, c, ⟨t1, m1⟩, s1, hL, -, ec⟩ := picks0 hI L0 hB ke (.inl hl)
  obtain ⟨c1, c2, rfl⟩ := at_some c
  have L1 := LB.of_link hI L0 (.form n i (.v st φ.I L), .vec v)
  have ev' : v = form E ((VV).out k (g.bat R n) i) ((VV).key k i)
      (.v (tab 3840 fun m => ((g.bat R n).d.sh m : FP)) φ.I ((VV).rows φ.I (flatP o))) := by rw [← hst, ← hL]; exact ev
  simp only [What.job, work, c]
  refine (sure_mu _ φ.M τ).bind fun μ' τ1 ⟨e1, tr', t2, m2⟩ => (sure_seed E _ μ' _ _ τ1).bind fun o' τ2 ⟨e2, s2⟩ => ?_
  cases Option.some.inj (t2.symm.trans (e1 _ _ t1))
  cases Option.some.inj (m2.symm.trans (e1 _ _ m1))
  have s3 := SeedT.ext (e1.trans e2) s1
  have eo : o' = o.map some := SeedT.unique s2 s3
  rw [eo, mapM_some, Option.map_some, ec, if_neg (not_not_intro rfl)]
  have L2 := L1.ext (e1.trans e2)
  have p := L2.phAt hB (List.mem_of_getElem? c1) c2
  exact Sure.ret ⟨congrArg AH.vec ev'.symm, (L2.set (φ' := { φ with y := some (flatP o) }) hB c1 c2 rfl rfl (fun _ => nofun)
    ⟨p.1, fun y z => by cases z; exact ⟨i, st, L, v, List.mem_cons_self, ec.symm⟩⟩).to_link
    fun _ => ⟨trivial, _, List.mem_set (List.getElem?_eq_some_iff.1 c1).1 _, c2, rfl, nofun⟩⟩
end

end E2E.PB.Rf
