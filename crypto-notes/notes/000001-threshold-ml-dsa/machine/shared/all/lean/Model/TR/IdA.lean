import Model.TR.Rules
import Model.TR.Face
import Model.PL.Key
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
attribute [local irreducible] unifT

def emStrip : RunOut → RunOut | .pass _ cs f => .pass Vec.nil.sec cs f | o => o
def emKeep (v : VSt) (n : Nat) (i : Id) : RunOut → VSt | .pass o .. => { v with out := upd2 v.out n i o } | _ => v
section
variable (E : Env) (cap : Caps) (d : Dist Om) (v : VSt) (τ : Table Bytes Y) (L : List LSt) {γ : Type}
noncomputable def emStep : Step LSt EngQ RunOut := (engC d).step
noncomputable def emLow : Step (Table Bytes Y × List LSt) LQ LA := (low (engC d) cap.run).step
theorem em_vst : vst E cap d = Prog.wrap (vault E) (emLow cap d) := rfl
theorem em_low (n : Nat) (q : EngQ) {s : LSt} (h : L[n]? = some s) (G : LA × Table Bytes Y × List LSt → Rat) :
    (emLow cap d (τ, L) (.inr (n, q))).E G = (emStep d s q).E fun r => G (.inr r.1, (τ, L.set n r.2)) := by
  have e : vecStep (emStep d) L (n, q) = (emStep d s q).map fun r => (r.1, L.set n r.2) := by
    unfold vecStep; simp only [h]
  have e2 : emLow cap d (τ, L) (.inr (n, q)) =
      (((vecStep (emStep d) L (n, q)).map fun r => ((.inr r.1 : LA), r.2)).map fun r => (r.1, (τ, r.2))) := rfl
  rw [e2, e]; simp only [E_map]
theorem em_call (n : Nat) (i : Id) (q : EngQ) {s : LSt} (h : L[n]? = some s) (G : (VA × VSt) × Table Bytes Y × List LSt → Rat) :
    ((callRun v n i q).run (emLow cap d) (τ, L)).E G =
      (emStep d s q).E fun r => G ((.out (emStrip r.1), emKeep v n i r.1), (τ, L.set n r.2)) := by
  simp only [callRun, Prog.run, E_bind]
  rw [em_low cap d τ L n q h]
  refine E_congr _ fun r => ?_
  obtain ⟨o, u⟩ := r
  cases o <;> simp [Prog.run, emStrip, emKeep]
theorem em_form (n : Nat) (i : Id) (q : What) (k : Vec → Prog VQ VA γ) (f : γ × VSt × Table Bytes Y × List LSt → Rat) :
    ((askVec (.form n i q) k).run (vst E cap d) (v, τ, L)).E f =
      ((k (form E (v.out n i) (v.key n i).sec q)).run (vst E cap d) (v, τ, L)).E f := by
  simp [askVec, Prog.run, em_vst, Prog.wrap, vault]
theorem em_new (R : Par) (ok : R.Ok) (h : L[v.kinds.length]? = some none) (k : VA → Prog VQ VA γ)
    (f : γ × VSt × Table Bytes Y × List LSt → Rat) :
    ((Prog.ask (.new R) k).run (vst E cap d) (v, τ, L)).E f = ((k (.out .quiet)).run (vst E cap d)
      ({ v with kinds := v.kinds ++ [R.kind] }, τ, L.set v.kinds.length (some (R, zeroOm, .none, .init)))).E f := by
  simp only [Prog.run, E_bind]
  rw [em_vst]
  simp only [Prog.wrap, vault, E_map]
  rw [em_call cap d _ τ L _ _ _ h]
  have e : emStep d none (.init R) = .pure (.quiet, some (R, zeroOm, .none, .init)) := if_pos ok
  rw [e, E_pure]; try rfl
theorem em_act (c : Om) {n : Nat} {R : Par} {ω : Om} {p : Pin} {t : RunSt} (h : L[n]? = some (some (R, ω, p, t))) (i : Id) (x : RunIn)
    (k : RunOut → Prog VQ VA γ) (q : VQ) (v' : VSt) (hq : vault E v q = callRun v' n i (.act x))
    (f : γ × VSt × Table Bytes Y × List LSt → Rat) :
    ((askOut q k).run (vst E cap (.pure c)) (v, τ, L)).E f =
      ((k (emStrip (R.step (p.merge ω c) t x).1)).run (vst E cap (.pure c)) (emKeep v' n i (R.step (p.merge ω c) t x).1, τ,
        L.set n (some (R, p.merge ω c, p.need R t x, (R.step (p.merge ω c) t x).2)))).E f := by
  simp only [askOut, Prog.run, E_bind]
  rw [em_vst]
  simp only [Prog.wrap, E_map, hq]
  rw [em_call cap _ _ τ L _ _ _ h]
  have e : emStep (.pure c) (some (R, ω, p, t)) (.act x) = (Dist.pure c).map fun c =>
      ((R.step (p.merge ω c) t x).1, some (R, p.merge ω c, p.need R t x, (R.step (p.merge ω c) t x).2)) := rfl
  rw [e, E_map, E_pure]; try rfl
theorem em_store (n : Nat) (i : Id) (p : Party) (k : Key) (dv : Vec) (g : VA → Prog VQ VA γ) (f : γ × VSt × Table Bytes Y × List LSt → Rat) :
    ((Prog.ask (.store n i p k dv) g).run (vst E cap d) (v, τ, L)).E f = ((g (.bit true)).run (vst E cap d)
      ({ v with disk := upd v.disk p (stored (v.kinds.getD n .batch) (v.out n i) dv) }, τ, L)).E f := by
  simp [Prog.run, em_vst, Prog.wrap, vault]
theorem Ph.form (n : Nat) (i : Id) (q : What) (k : Vec → Prog VQ VA γ) :
    Eqv ((askVec (.form n i q) k).run (vst E cap d) (v, τ, L)) ((k (form E (v.out n i) (v.key n i).sec q)).run (vst E cap d) (v, τ, L)) :=
  fun f => by
    have e : ∀ G : VA × VSt × Table Bytes Y × List LSt → Rat, (vst E cap d (v, τ, L) (.form n i q)).E G =
        G (.vec (E2E.form E (v.out n i) (v.key n i).sec q), (v, τ, L)) := fun G => (E_map _ _ _).trans (E_pure _ _)
    simp only [askVec, Prog.run, E_bind, e]
end

section
variable {cap : Caps} {d d' n n' : Nat}
theorem code_div (h : n ≤ cap.run) : code cap d n / (cap.run + 1) = d := by
  unfold code; rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.div_eq_of_lt (by omega), Nat.zero_add]
theorem code_mod (h : n ≤ cap.run) : code cap d n % (cap.run + 1) = n := by
  unfold code; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
theorem code_inj (h : n ≤ cap.run) (h' : n' ≤ cap.run) (e : code cap d n = code cap d' n') : d = d' ∧ n = n' :=
  ⟨by rw [← code_div (d := d) h, e, code_div h'], by rw [← code_mod (d := d) h, e, code_mod h']⟩
theorem wide_com (U : Setup) (h : n ≤ cap.run) : (wide U cap).com (code cap d n) = U.com d := by
  show U.com _ = _; rw [code_div h]
variable {U : Setup} {names : List (Y × Name × Nat)} {hd : Head} {name : Option Y}
theorem hdI_com (h : n ≤ cap.run) (hi : idxOf names name ≤ cap.run) :
    (wide U cap).com (hdI cap names hd name n).desc = U.com hd.desc ∧ (wide U cap).com (hdI cap names hd name n).newDesc = U.com hd.newDesc :=
  ⟨wide_com U (by split <;> assumption), wide_com U h⟩
theorem hdI_par (h : n ≤ cap.run) (hi : idxOf names name ≤ cap.run) : (wide U cap).par (hdI cap names hd name n) = U.par hd := by
  have e := hdI_com (U := U) (hd := hd) h hi
  unfold Setup.par; rw [e.1, e.2]; rfl
theorem hdI_party (j : Id) : partyAt (hdI cap names hd name n) j =
    (code cap (partyAt hd j).1 (if j.val < 128 then (if hd.kind = .keygen then n else idxOf names name) else n), (partyAt hd j).2) := by
  unfold partyAt; split <;> rfl
theorem hdI_ne (h : n ≤ cap.run) (hi : idxOf names name ≤ cap.run) (e : hd.desc ≠ hd.newDesc) :
    (hdI cap names hd name n).desc ≠ (hdI cap names hd name n).newDesc := fun q =>
  e (code_inj (by split <;> assumption) h q).1
theorem hdI_form {K : Kem1} {s : RWorld K} {p : Party} (h : n ≤ cap.run) (hi : idxOf names name ≤ cap.run) (a : RAdmit U s p hd name) :
    HeadForm (wide U cap) (hdI cap names hd name n) := by
  have e := hdI_com (U := U) (hd := hd) h hi
  obtain ⟨a1, a2, a3, a4⟩ := a
  refine ⟨a1, by rw [e.1]; exact a2, by rw [e.1]; exact a3, fun k => ?_, fun k => ?_, fun k => hdI_ne h hi fun q => ?_⟩ <;>
    rw [show hd.kind = _ from k] at a4
  · rw [e.1]; exact a4.2.1
  · rw [e.1]; exact a4.2
  · have := a4.2.1; rw [q] at this; omega
end

end E2E.TR
