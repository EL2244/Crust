import Model.TR.PhK
import Model.TR.HrA
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x y : SB K} {σ σ' : Sh K} {z : RW K} {h t : Nat} {P Q : RProc K} {m : Inner}
  {ρ : Rec K} {P' : Proc} {rid th th' : Y} {cs : List Common} {k : Key} {cm : Common} {φ : RPhase} {γ δ : Type} {T : BP K γ}

theorem loc_echo (b : SB K) (n : Nat) {nm i j th v} :
    loc c.cd c.nk c.cm σ (getBig (.eval n (.echo nm i j th v))) b = gam (b.1.name n, .echo nm i j th v) b := by
  have e : readable (b.1.name n, (.echo nm i j th v : KCall K)) = true := by simp [readable]
  simp only [loc, getBig, Prog.via, locImpl, hid, if_true, gkey_no b.1 (b.1.name n) (c := .echo nm i j th v) rfl, look', e, M.bind, gam,
    Prog.bind]
  congr 1; funext a
  cases a <;> first | rfl | (simp only [Prog.fail, Prog.bind]; congr 1; funext e; cases e)
theorem ticket_tri (H : RInv c s x σ z) {n : Nat} {i j th v} (g : isVal (x.1.name n) = false → Noted c s x (x.1.name n) i j th v) :
    Tri c No (getBig (.eval n (.echo .acc i j th v))) (gam (x.1.name n, .echo .acc i j th v)) x z fun a y b z' =>
      b = a ∧ RInv c s y σ z' ∧ Grow x y ∧ y.1.names = x.1.names := by
  have T := Tri.acc (c := c) (σ := σ) (D := No) (h := n) (u := .echo .acc i j th v) rfl H.inv.same H.inv.sound
  have e : runR c (gam (x.1.name n, .echo .acc i j th v)) z = runR c (loc c.cd c.nk c.cm σ (getBig (.eval n (.echo .acc i j th v)))) z := by
    unfold runR; rw [loc_echo, H.inv.same.name]
  intro f u h1 h2 h3 h4
  rw [e]
  refine T f u (fun r r' ⟨q1, B, _, q3, _, N⟩ => h1 r r' ?_) h2 h3 h4
  exact ⟨q1, H.allow B (N.mono fun k ⟨q, nv⟩ => q ▸ Allowed.aside (nm := .acc) ((g nv).grow (.refl s) B.grow)), B.grow, q3⟩
theorem tickets_tri {ε : Type} (ok ok' : ε → Prop) [DecidablePred ok] [DecidablePred ok'] (n : ε → Nat) (v : ε → Vec) (i : Id) (b : ISt K) :
    ∀ (l : List ε) (x : SB K) (z : RW K), RInv c s x σ z → x.1.names = b.names →
    (∀ e ∈ l, (ok' e ↔ ok e) ∧ (¬ ok e → isVal (x.1.name (n e)) = false → Noted c s x (x.1.name (n e)) i i rid (v e))) →
    Tri c No (each (fun e => if ok e then Prog.ret (List.replicate 32 0) else
        (getBig (.eval (n e) (.echo .acc i i rid (v e)))).map (·.take 32)) l)
      (eachM (fun e => if ok' e then .ret (List.replicate 32 0) else
        (gam (b.name (n e), .echo .acc i i rid (v e))).bind fun u => .ret (u.take 32)) l) x z fun a y u z' => u = a ∧ RInv c s y σ z'
  | [], _, _, H, _, _ => Tri.ret ⟨rfl, H⟩
  | e :: l, x, z, H, en, hl => by
    obtain ⟨q1, q2⟩ := hl e List.mem_cons_self
    have nm : ∀ {y : SB K}, y.1.names = b.names → ∀ a, y.1.name a = b.name a := fun q a => by simp only [ISt.name, q]
    refine Tri.bind (Q := fun a y u z' => u = a ∧ RInv c s y σ z' ∧ Grow x y ∧ y.1.names = x.1.names) ?_ fun a y u z' ⟨e1, H', g, e2⟩ => ?_
    · dsimp only
      by_cases q : ok e
      · rw [if_pos q, if_pos (q1.2 q)]; exact Tri.ret ⟨rfl, H, .refl x, rfl⟩
      · rw [if_neg q, if_neg fun w => q (q1.1 w), ← nm en]
        exact Tri.bind ((ticket_tri H (q2 q)).mono (fun _ _ _ _ w => w) nofun) fun _ _ _ _ w => Tri.ret ⟨by rw [w.1], w.2⟩
    · refine Tri.bind ((tickets_tri ok ok' n v i b l y z' H' (e2.trans en) fun d hd => ⟨(hl d (List.mem_cons_of_mem _ hd)).1, ?_⟩).mono
        (fun _ _ _ _ w => w) nofun) fun _ _ _ _ w => Tri.ret ⟨by rw [e1, w.1], w.2⟩
      rw [nm (e2.trans en), ← nm en]
      exact fun a1 a2 => ((hl d (List.mem_cons_of_mem _ hd)).2 a1 a2).grow (.refl s) g
theorem chk_bit {E o key G I j ys} {e : Id × Nat} (h : e ∈ G.peers.zipIdx) :
    (form E o key (.chk G I j ys)).p.getD e.2 0 = 0 ↔ TermOk o (phNo I) j e.1 (slot11 ys e.2) := by
  have : G.peers.zipIdx[e.2]? = some e := by rw [List.getElem?_zipIdx, List.mem_zipIdx_iff_getElem?.1 h]; simp
  simp only [form, List.getD_eq_getElem?_getD, List.getElem?_map, this, Option.map_some, Option.getD_some]
  split
  · rename_i q; exact ⟨fun _ => q, fun _ => rfl⟩
  · rename_i q; exact ⟨fun w => absurd w (by decide), fun w => absurd w q⟩
theorem check_tri (H : RInv c s x σ z) (A : InPh s h t P rid cs k φ) (j : Nat) (ys : List FP) :
    Tri c (Lost c.U) (rcheck c.U s P rid φ j ys) (sCheck c.U σ (eraseP P) rid φ j ys) x z (Rel c) := by
  unfold rcheck sCheck
  refine tri_ite (fun _ => Tri.ret ⟨rfl, H⟩) fun q => ?_
  obtain ⟨r3, lt, -⟩ := Classical.not_not.1 q
  obtain ⟨Q, m, ρ, P', cm, He, ph⟩ := A.here H
  obtain ⟨up, hb, hR, hl, pi, hr, -⟩ := He.up H.inv
  obtain ⟨_, _, _, _, ps, -⟩ := ph.beg
  have sh : E2E.Shape φ.I := ps.ok.1
  have sp := speaks_chk (c := c) (u := z.w.2) up hb hR hl (j := j) (ys := ys)
    ⟨lt, _, _, _, _, (said_iff H.inv hr).2 (ph.two (by omega)).2.2⟩
  rw [pi] at sp
  refine He.speak H sp nofun fun σ' W _ H' _ => Tri.get ?_
  obtain ⟨P₀, _, _, ρ₀, a1, -, a3, ⟨kb, rd, _, _, _, _, _, eP⟩, -⟩ := He.rdy
  obtain ⟨_, co⟩ := a1.core'
  have B := H.inv.toInv0.base
  have e : P.i = P₀.i ∧ P.hd = P₀.hd ∧ P.pk = P₀.pk ∧ P.out = P₀.out := by rw [eP]; exact ⟨rfl, rfl, rfl, rfl⟩
  have j3 : j < 3 := by have := sh.2.2.1; simp only [nonces, List.length_map, List.length_dropLast] at lt; omega
  have := tickets_tri (rid := rid) (fun e : Id × Nat => TermOk P.out (phNo φ.I) j e.1 (slot11 ys e.2))
    (fun e => (form c.E P.out P.share.sec (.chk ((c.U.par P.hd).partySlot P.i) φ.I j ys)).p.getD e.2 0 = 0) (fun e => P.pk e.1)
    (fun e => ⟨nat e.1.val :: nat (phNo φ.I) :: nat j :: slot11 ys e.2, []⟩) P.i (z.pw W).x.1 (mates c.U P.hd P.i).zipIdx x _ H'
    (by rw [H'.inv.same.eq]; rfl) fun d hd => ⟨chk_bit hd, fun no nv => ?_⟩
  · exact Tri.bind (this.mono (fun _ _ _ _ w => w) nofun) fun _ _ _ _ w => Tri.ret ⟨by rw [w.1], w.2⟩
  have hd := List.fst_mem_of_mem_zipIdx hd
  rw [e.2.2.2] at no; rw [e.2.2.1] at nv ⊢; rw [e.1, ← a3]
  exact noted_ticket B co kb (by rw [(ph_r19 B co kb rd).2.1]; nofun) (by rw [← e.1, ← e.2.1]; exact hd) sh.2.2.2.2.1 j3 nv no
theorem keeps_check (c : Cx) (h t j : Nat) (ys : List FP) : Keeps (K := K) c (.check h t j ys) :=
  fun _ _ _ _ H => phase_tri H fun _ _ _ _ _ A => check_tri H A j ys

end E2E.TR
