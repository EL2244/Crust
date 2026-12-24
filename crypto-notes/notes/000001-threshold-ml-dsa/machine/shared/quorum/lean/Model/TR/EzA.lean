import Model.TR.FmE
import Model.TR.Box
set_option linter.unusedSimpArgs false
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {α β γ : Type} {x y : SB K} {z z' : RW K} {σ : Sh K} {s s' : RWorld K}
attribute [local irreducible] unifT

def er (r : RAns K × RWorld K) : RAns K × RWorld K := (r.1, erase r.2)
theorem ez_assoc (T : BP K α) (f : α → BP K β) (g : β → BP K γ) : (T.bind f).bind g = T.bind fun a => (f a).bind g := by
  induction T with
  | ret a => rfl
  | ask q u ih => exact congrArg _ (funext ih)
  | coin d u ih => exact congrArg _ (funext ih)
theorem ez_map (T : BP K α) (f : α → BP K β) (g : β → γ) : (T.bind f).map g = T.bind fun a => (f a).map g := ez_assoc T f _
theorem ez_fail (g : α → β) : (Prog.fail : BP K α).map g = Prog.fail :=
  congrArg (Prog.coin (Dist.zero : Dist Empty)) (funext fun b => b.elim)
theorem ez_id (T : BP K α) : T.bind .ret = T := by
  induction T with
  | ret a => rfl
  | ask q u ih => exact congrArg _ (funext ih)
  | coin d u ih => exact congrArg _ (funext ih)
theorem erase_loads (p hd name) : rloads (erase s) p hd name = (rloads s p hd name).map eraseD := by
  unfold rloads; split
  · show List.find? _ (List.map eraseD _) = _; rw [List.find?_map]; rfl
  · rfl
theorem erase_admit (U : Setup) (p hd name) : RAdmit U (erase s) p hd name = RAdmit U s p hd name := by
  have : (∃ p', ∃ d ∈ (erase s).disk p', some d.name = name) = ∃ p', ∃ d ∈ s.disk p', some d.name = name := propext
    ⟨fun ⟨p', d, h, e⟩ => by obtain ⟨d', h', rfl⟩ := List.mem_map.1 h; exact ⟨p', d', h', e⟩,
     fun ⟨p', d, h, e⟩ => ⟨p', _, List.mem_map_of_mem h, e⟩⟩
  unfold RAdmit; simp only [erase_loads, Option.isSome_map, this]
theorem erase_hello (U : Setup) (p hd name per seed) : rhello U (erase s) p hd name per seed = (rhello U s p hd name per seed).map er := by
  unfold rhello
  simp only [erase_loads]
  generalize (if decide (hd.kind = .reshare ∧ p.1 = hd.newDesc) = true then newId p.2 else oldId p.2) = i
  have e : (if hd.kind = Kind.keygen then none else (rloads s p hd name).map eraseD) =
      (if hd.kind = Kind.keygen then none else rloads s p hd name).map eraseD := by split <;> rfl
  rw [e]
  generalize (if hd.kind = Kind.keygen then none else rloads s p hd name) = old
  simp only [ez_map]
  by_cases hS : i ∈ (U.par hd).S <;> cases old <;>
    simp only [hS, if_true, if_false, Prog.map, ez_assoc, Prog.bind, er, erase, List.map_append, List.map_cons, List.map_nil, Option.map] <;> rfl
theorem erase_refuse (h : Nat) (P : RProc K) (j : Option Id) : rrefuse (erase s) h (eraseP P) j = (rrefuse s h P j).map er :=
  congrArg (fun w => (Prog.ret (_, w) : RP K)) (erase_put h { P with dead := true }).symm
def EasyCmd : RCmd K → Prop
  | .first .. => False | .reply .. => False | .fin .. => False | .request .. => False | .phase .. => False | .free .. => False
  | .unseal .. => False | .check .. => False | .hear .. => False | _ => True
theorem erase_step (q : RCmd K) (h : EasyCmd q) :
    rstep c.U c.cap c.E c.np c.named (erase s) q = (rstep c.U c.cap c.E c.np c.named s q).map er := by
  have len : (erase s).procs.length = s.procs.length := List.length_map _
  cases q with
  | hash => simp only [rstep, Prog.map, ez_assoc]; rfl
  | ro => simp only [rstep, Prog.map, ez_assoc]; rfl
  | ek => simp only [rstep, Prog.map, ez_assoc]; rfl
  | setEk p e =>
    simp only [rstep]; rw [show (erase s).eks = s.eks from rfl]; split <;> rfl
  | okRun => rfl
  | withdraw => rfl
  | approve => simp only [rstep]; split <;> rfl
  | task p hd name per seed =>
    simp only [rstep, erase_admit, len]
    rw [show (erase s).eks = s.eks from rfl, show (erase s).okRun = s.okRun from rfl]
    generalize (if hd.kind = .reshare ∧ p.1 = hd.newDesc then newId p.2 else oldId p.2) = i
    split
    · rfl
    · split
      · exact (ez_fail _).symm
      · split
        · exact erase_hello _ _ _ _ _ _
        · split
          · rename_i u _; exact erase_hello (s := { s with okRun := s.okRun.erase u }) _ _ _ _ _ _
          · rfl
  | drop n =>
    simp only [rstep, erase_get]
    cases s.procs[n]? with
    | none => rfl
    | some P => exact congrArg (fun w => still w) (erase_put n { P with dead := true }).symm
  | copy n =>
    simp only [rstep, erase_get, len]
    cases s.procs[n]? with
    | none => rfl
    | some P =>
      simp only [Option.map]; split
      · exact (ez_fail _).symm
      · simp only [still, Prog.map, Prog.bind, er, erase, List.map_append, List.map_cons, List.map_nil]
  | handed n tags =>
    simp only [rstep, erase_get]
    cases s.procs[n]? with
    | none => rfl
    | some P =>
      simp only [Option.map]; rw [show (eraseP P).dead = P.dead from rfl]; split
      · rfl
      · unfold rhanded; dsimp only
        by_cases q : ¬ (P.hd.kind = .batch ∧ 3 ≤ P.round ∧ ¬ P.t.dead P.i ∧ (P.cs.getD []).length < (c.U.par P.hd).k + 9 ∧
            (P.i ∈ (c.U.par P.hd).S ∨ P.round < (c.U.par P.hd).k + 8))
        · rw [if_pos q, if_pos (show ¬ ((eraseP P).hd.kind = .batch ∧ 3 ≤ (eraseP P).round ∧ ¬ (eraseP P).t.dead (eraseP P).i ∧
            ((eraseP P).cs.getD []).length < (c.U.par (eraseP P).hd).k + 9 ∧
            ((eraseP P).i ∈ (c.U.par (eraseP P).hd).S ∨ (eraseP P).round < (c.U.par (eraseP P).hd).k + 8)) from q)]; rfl
        · rw [if_neg q, if_neg (show ¬ ¬ ((eraseP P).hd.kind = .batch ∧ 3 ≤ (eraseP P).round ∧ ¬ (eraseP P).t.dead (eraseP P).i ∧
            ((eraseP P).cs.getD []).length < (c.U.par (eraseP P).hd).k + 9 ∧
            ((eraseP P).i ∈ (c.U.par (eraseP P).hd).S ∨ (eraseP P).round < (c.U.par (eraseP P).hd).k + 8)) from q), ez_map]
          exact congrArg _ (funext fun _ => erase_refuse _ _ _)
  | _ => exact h.elim
theorem plain_hello (U : Setup) (p hd name per seed) : AllQ Plain (rhello U s p hd name per seed) := by
  unfold rhello
  refine (AllQ.getEk (by trivial)).bind fun _ => (AllQ.getH (by trivial)).bind fun _ => (AllQ.getH (by rfl)).bind fun _ =>
    (AllQ.getH (by rfl)).bind fun _ => (AllQ.each fun j _ => AllQ.map ?_ _).bind fun _ => (AllQ.getBig (by rfl)).map _
  split
  · split
    · exact .getCt (by trivial)
    · exact .fail
  · exact .getCt (by trivial)
theorem ez_mapR {D} {T : BP K α} {T' : M K β} {φ : β → γ} {Q : α → SB K → β → RW K → Prop} {S : α → SB K → γ → RW K → Prop}
    (h : Tri c No T T' x z Q) (H : ∀ a y b v, Q a y b v → S a y (φ b) v) : Tri c D T (T'.bind fun b => .ret (φ b)) x z S := by
  rw [← ez_id T]
  exact Tri.bind (h.mono (fun _ _ _ _ q => q) fun _ _ d => d.elim) fun a y b v q => Tri.ret (H a y b v q)
theorem ez_sim {Q A δ ε ζ : Type} (T : Prog Q A δ) (f : δ → Prog Q A ε) (g : ε → Prog Q A ζ) :
    (T.bind f).bind g = T.bind fun a => (f a).bind g := by
  induction T with
  | ret a => rfl
  | ask q u ih => exact congrArg _ (funext ih)
  | coin d u ih => exact congrArg _ (funext ih)
theorem easy_eq {q : RCmd K} (h : EasyCmd q) (e : σ.w = erase s) : sstep0 c.cd c.U c.cap c.E c.np c.nk c.cm c.named σ q =
    (loc c.cd c.nk c.cm σ (rstep c.U c.cap c.E c.np c.named s q)).bind fun r => .ret (r.1, { σ with w := erase r.2 }) := by
  have : sstep0 c.cd c.U c.cap c.E c.np c.nk c.cm c.named σ q = asIs c.cd c.nk c.cm σ (rstep c.U c.cap c.E c.np c.named σ.w q) := by
    cases q <;> first | rfl | exact h.elim
  rw [this, e, erase_step q h]
  unfold asIs Prog.map; rw [loc_bind]
  funext u
  show Prog.bind (Prog.bind _ _) _ = Prog.bind _ _
  generalize loc c.cd c.nk c.cm σ (rstep c.U c.cap c.E c.np c.named s q) u = T
  induction T with
  | ret a => rfl
  | ask q k ih => exact congrArg _ (funext ih)
  | coin d k ih => exact congrArg _ (funext ih)
abbrev Okay (c : Cx) (x : SB K) (σ : Sh K) (z : RW K) (r : RAns K × RWorld K) (y : SB K) : Prop :=
  ∀ z', Both x z y z' → RInv c r.2 y { σ with w := erase r.2 } z'
theorem easy_tri {q : RCmd K} (h : EasyCmd q) (R : RInv c s x σ z) (hP : AllQ Plain (rstep c.U c.cap c.E c.np c.named s q))
    (post : Post c (rstep c.U c.cap c.E c.np c.named s q) x (Okay c x σ z)) :
    Tri c (Lost c.U) (rstep c.U c.cap c.E c.np c.named s q) (sstep0 c.cd c.U c.cap c.E c.np c.nk c.cm c.named σ q) x z (Rel c) := by
  rw [easy_eq h R.shadow]
  refine ez_mapR ((Tri.loc hP R.inv.same R.inv.sound).post post) fun r y r' v p => ?_
  obtain ⟨⟨rfl, B, _⟩, p1⟩ := p
  exact ⟨rfl, p1 v B⟩

end E2E.TR
