import Model.AR.FaceX
import Model.AR.Rules
/-! One program below the labels, run on both sides. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E E2E.RO
variable {K : Kem1} {c : Cx} {α : Type} {x : SB K} {z : RW K} {Q : α → SB K → RW K → Prop}
attribute [local irreducible] unifT

noncomputable def viaX (c : Cx) (T : AK.XP K α) : M K α := fun u => T.via (locX c.cd c.nk c.cm) u
def TX (c : Cx) (T : AK.XP K α) (x : SB K) (z : RW K) (Q : α → SB K → RW K → Prop) : Prop :=
  TriD c No (T.run (c.kx K) x) (viaX c T) z fun a y b v => b = a ∧ Q a y v
theorem adv_kxL {bx nk cm q r} (h : (kx (K := K) bx nk cm x q).Supp r) : r.2.2.L = x.2.L := by
  obtain ⟨u, _, e⟩ := supp_map h; rw [e]
theorem adv_runL {bx nk cm} {T : AK.XP K α} {r} (h : (T.run (kx bx nk cm) x).Supp r) : r.2.2.L = x.2.L := by
  induction T generalizing x with
  | ret a => rw [supp_pure h]
  | ask q k ih => obtain ⟨u, hu, h⟩ := supp_bind h; rw [ih _ h, adv_kxL hu]
  | coin d k ih => obtain ⟨u, _, h⟩ := supp_bind h; exact ih _ h
noncomputable def oneX (c : Cx) (q : AK.BQX K) : M K (AK.BAX K) := fun u => locX c.cd c.nk c.cm u q
noncomputable def oneI (c : Cx) (q : BQ K) : M K (BA K) := fun u => locImpl c.cd c.nk c.cm [] u q
theorem viaX_ask (q : AK.BQX K) (k : AK.BAX K → AK.XP K α) :
    viaX c (.ask q k) = M.bind (oneX c q) fun a => viaX c (k a) := rfl
theorem adv_coin {β : Type} (d : SB K → Dist (β × SB K)) (g : β × RW K → Rat) :
    (runR c (fun u => .coin (d u) .ret) z).E g = (d z.x).E fun r => g (r.1, { z with x := r.2 }) := by
  simp only [runR, Prog.via, Prog.run, E_map, E_bind, E_pure]
namespace TX
theorem ret {a : α} (h : Q a x z) : TX c (.ret a) x z Q := fun f g H _ _ _ => by
  rw [show viaX c (.ret a : AK.XP K α) = M.ret a from rfl, Fr.runR_ret]; simp only [Prog.run, E_pure]; exact H (a, x) (a, z) ⟨rfl, h⟩
theorem fail : TX c (Prog.fail : AK.XP K α) x z Q := fun f g _ _ H _ => by rw [E_run_fail]; exact E_nonneg _ H
theorem coin {β : Type} {d : Dist β} {k : β → AK.XP K α} (h : ∀ b, d.Supp b → TX c (k b) x z Q) : TX c (.coin d k) x z Q :=
    fun f g H1 H2 H3 H4 => by
  have e : (runR c (viaX c (.coin d k)) z).E g = d.E fun b => (runR c (viaX c (k b)) z).E g := by
    simp only [runR, viaX, Prog.via, Prog.run, E_map, E_bind]
  rw [e]; simp only [Prog.run, E_bind]
  exact E_mono_supp fun b hb => h b hb f g H1 H2 H3 H4
theorem ask {q : AK.BQX K} {k : AK.BAX K → AK.XP K α} {R} (h : TriD c No (c.kx K x q) (oneX c q) z R)
    (H : ∀ a y b v, R a y b v → b = a ∧ TX c (k a) y v Q) : TX c (.ask q k) x z Q := fun f g H1 H2 H3 H4 => by
  rw [viaX_ask, Fr.runR_bind]; simp only [Prog.run, E_bind]
  refine h _ _ (fun r r' p => ?_) (fun _ d => d.elim) (fun _ => E_nonneg _ H3) fun b z => Fr.stable_run (viaX c (k b)) g H4 z
  obtain ⟨e, t⟩ := H _ _ _ _ p
  rw [e]; exact t f g H1 H2 H3 H4
end TX
/-- Calls that pass the labels. -/
def ThruA : BQ K → Prop | .ro _ => True | .eval .. => True | .derive .. => True | _ => False
theorem adv_thru {bx nk cm} {q : BQ K} (h : ThruA q) (F : AK.BAX K × SB K → Rat) :
    (kx bx nk cm x (.q q)).E F = (ks bx nk cm x q).E fun r => F (.a r.1, r.2) := by
  cases q <;> first | exact h.elim | skip
  all_goals simp only [ks, ksA, AK.boxL, AK.low, kx, AK.boxX, Prog.run, E_map, E_bind, E_pure]; rfl
theorem TX.low {γ : Type} {q : BQ K} (p : ThruA q) {k : AK.BAX K → AK.XP K α} {G : BA K → BP K γ} {f : γ → AK.XP K α} {R}
    (hG : ∀ a, (G a = Prog.fail ∧ k (.a a) = Prog.fail) ∨ ∃ v, G a = .ret v ∧ k (.a a) = f v) (σ : Sh K)
    (h : Tri c No (.ask q G) (loc c.cd c.nk c.cm σ (.ask q G)) x z R) (H : ∀ a y b v, R a y b v → b = a ∧ TX c (f a) y v Q) :
    TX c (.ask (.q q) k) x z Q := fun F g H1 H2 H3 H4 => by
  have := h (fun r => ((f r.1).run (c.kx K) r.2).E F) (fun r => (runR c (viaX c (f r.1)) r.2).E g) (fun r r' u => by
    obtain ⟨e, t⟩ := H _ _ _ _ u
    rw [e]; exact t F g H1 H2 H3 H4) (fun _ d => d.elim) (fun _ => E_nonneg _ H3) fun b z => Fr.stable_run (viaX c (f b)) g H4 z
  refine Rat.le_trans (le_of_eq' ?_) (Rat.le_trans this (le_of_eq' ?_))
  · simp only [Prog.run, E_bind]
    refine (adv_thru p _).trans (E_congr _ fun r => ?_)
    rcases hG r.1 with ⟨a, b⟩ | ⟨v, a, b⟩ <;> dsimp only <;> rw [a, b]
    · rw [E_run_fail, E_run_fail]
    · simp only [Prog.run, E_pure]
  · have e1 : loc c.cd c.nk c.cm σ (.ask q G) = M.bind (oneI c q) fun a => loc c.cd c.nk c.cm σ (G a) := rfl
    have e2 : oneX c (.q q) = M.bind (oneI c q) fun a => .ret (.a a) := rfl
    rw [viaX_ask, e1, e2, Fr.runR_bind, Fr.runR_bind, Fr.runR_bind]
    refine E_congr _ fun r => ?_
    rw [Fr.runR_ret]
    rcases hG r.1 with ⟨a, b⟩ | ⟨v, a, b⟩ <;> dsimp only <;> rw [a, b]
    · simp [runR, loc, viaX, Prog.fail, Prog.via, Prog.run]
    · exact Fr.runR_ret v r.2 _
theorem TX.lowB {q : BQ K} (p : ThruA q) {f : Big → AK.XP K α} {R} (σ : Sh K)
    (h : Tri c No (getBig q) (loc c.cd c.nk c.cm σ (getBig q)) x z R) (H : ∀ a y b v, R a y b v → b = a ∧ TX c (f a) y v Q) :
    TX c (AK.lowB q f) x z Q :=
  TX.low p (fun a => by cases a <;> first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨_, rfl, rfl⟩) σ h H
theorem TX.lowH {q : BQ K} (p : ThruA q) {f : Nat → AK.XP K α} {R} (σ : Sh K)
    (h : Tri c No (getH q) (loc c.cd c.nk c.cm σ (getH q)) x z R) (H : ∀ a y b v, R a y b v → b = a ∧ TX c (f a) y v Q) :
    TX c (AK.lowH (.q q) f) x z Q :=
  TX.low p (fun a => by cases a <;> first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨_, rfl, rfl⟩) σ h H
theorem TX.pad (e : z.x.1.names = x.1.names) {f : Nat → AK.XP K α}
    (H : TX c (f x.1.names.length) (x.1.push (.val []), x.2) { z with x := (z.x.1.push (.val []), z.x.2) } Q) :
    TX c (AK.lowH .pad f) x z Q := by
  refine TX.ask (R := fun a y b v => a = .a (.h x.1.names.length) ∧ b = a ∧ y = (x.1.push (.val []), x.2) ∧
    v = { z with x := (z.x.1.push (.val []), z.x.2) }) (fun F g H1 _ _ _ => ?_) fun a y b v ⟨a1, a2, a3, a4⟩ => ⟨a2, by subst a1 a3 a4; exact H⟩
  refine Rat.le_trans ?_ (le_of_eq' (adv_coin (fun u => kx (boxI c.cd true) c.nk c.cm u .pad) g).symm)
  simp only [Cx.kx, kx, AK.boxX, ISt.give, Prog.run, E_map, E_pure]
  exact H1 _ _ ⟨rfl, by rw [e], rfl, rfl⟩
noncomputable def namesA (x : SB K) (L : AK.LSt K) : List (KN K) :=
  (x.1.names.map fun n => if SB.isTree n then n else .val []).zipIdx.map fun u => (look L.mk' u.2).getD u.1
theorem TX.named (e : z.x.1.names = x.1.names) {L : AK.LSt K} {f : List (KN K) → AK.XP K α} (H : TX c (f (namesA x L)) x z Q) :
    TX c (AK.named L f) x z Q := by
  refine TX.ask (R := fun a y b v => a = .names (x.1.names.map fun n => if SB.isTree n then n else .val []) ∧ b = a ∧ y = x ∧ v = z)
    (fun F g H1 _ _ _ => ?_) fun a y b v ⟨a1, a2, a3, a4⟩ => ⟨a2, by subst a1 a3 a4; exact H⟩
  refine Rat.le_trans ?_ (le_of_eq' (adv_coin (fun u => kx (boxI c.cd true) c.nk c.cm u .trees) g).symm)
  simp only [Cx.kx, kx, AK.boxX, E_map, E_pure]
  exact H1 _ _ ⟨rfl, by rw [e], rfl, rfl⟩
/-- From the program to the call with labels. -/
theorem TX.top {T : AK.LSt K → AK.XP K (AK.BAA K × AK.LSt K)} {Q} {S : AK.BAA K → SB K → RW K → Prop} (e : z.x.2 = x.2)
    (h : TX c (T x.2.L) x z Q) (H : ∀ a y v, Q a y v → y.2.L = x.2.L → S a.1 (setL y a.2) { v with x := setL v.x a.2 }) :
    TriD c No (((T x.2.L).run (c.kx K) x).map fun r => (r.1.1, setL r.2 r.1.2)) (onX c.cd c.nk c.cm T) z fun a y b v => b = a ∧ S a y v :=
    fun f g H1 _ H3 H4 => by
  have := h (fun r => if r.2.2.L = x.2.L then f (r.1.1, setL r.2 r.1.2) else 0) (fun r => g (r.1.1, { r.2 with x := setL r.2.x r.1.2 }))
    (fun r r' u => by
      split
      · rename_i q; rw [u.1]; exact H1 (_, _) (_, _) ⟨rfl, H _ _ _ u.2 q⟩
      · exact H3 _) (fun _ d => d.elim) (fun _ => H3 _) fun b z => H4 b.1 { z with x := setL z.x b.2 }
  rw [E_map]
  refine Rat.le_trans (le_of_eq' (E_congr_supp fun r hr => (if_pos (adv_runL hr)).symm)) (Rat.le_trans this (le_of_eq' ?_))
  rw [Fr.E_runR, Fr.E_runR]
  simp only [onX, viaX, e, Prog.map, Fr.via_bind, Prog.via, Prog.run, E_pure]

def Mute {β : Type} : KP K β → Prop | .ret _ => True | .ask .. => False | .coin _ k => ∀ b, Mute (k b)
theorem Mute.run {β τ τ' : Type} {T : KP K β} (h : Mute T) (st) (k : τ) (st') (k' : τ') (F : β × τ → Rat) :
    (T.run st k).E F = (T.run st' k').E fun r => F (r.1, k) := by
  induction T with
  | ret a => simp only [Prog.run, E_pure]
  | ask => exact h.elim
  | coin d f ih => simp only [Prog.run, E_bind]; exact E_congr _ fun b => ih b (h b)
theorem mute_reveal {β : Type} {f : ISt K → KP K β} (h : ∀ s, Mute (f s)) : ∀ l s, Mute (ISt.reveal l s f)
  | [], s => h s
  | _ :: l, s => by
    simp only [ISt.reveal]; split
    · exact fun b => b.elim
    · exact mute_reveal h l _
theorem mute_expose {β : Type} {f : ISt K → KP K β} (h : ∀ s, Mute (f s)) (s : ISt K) (n) : Mute (s.expose n f) := by
  unfold ISt.expose; split
  · exact h s
  · exact fun _ => mute_reveal h _ _

end E2E.AR
