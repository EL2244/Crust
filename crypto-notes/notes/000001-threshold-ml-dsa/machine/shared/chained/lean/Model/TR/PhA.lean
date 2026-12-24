import Model.TR.Rules
import Model.TR.Face
import Model.PL.Key
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
open MM.Share (groups)
variable {K : Kem1} [Tb K]
attribute [local irreducible] unifT

section
variable (E : Env) (cap : Caps) (d : Dist Om) (v : VSt) (τ : Table Bytes Y) (L : List LSt) {γ : Type}
theorem PhV.hash (x : Bytes) (G : VA × VSt × Table Bytes Y × List LSt → Rat) :
    (vst E cap d (v, τ, L) (.hash x)).E G = (lazy (univ Y) τ x).E fun r => G (.y r.1, (v, (r.2, L))) :=
  PL.hash_step E (engC d) cap.run v τ L x G
theorem PhV.liftV {α : Type} (T : Prog Bytes Y α) (G : α × VSt × Table Bytes Y × List LSt → Rat) :
    ((liftV T).run (vst E cap d) (v, τ, L)).E G = (T.run (lazy (univ Y)) τ).E fun r => G (r.1, (v, (r.2, L))) := by
  induction T generalizing τ with
  | ret x => simp [E2E.liftV, Prog.run]
  | ask x k ih => simp only [E2E.liftV, Prog.run, E_bind, PhV.hash]; exact E_congr _ fun r => ih r.1 r.2
  | coin d k ih => simp only [E2E.liftV, Prog.run, E_bind]; exact E_congr _ fun b => ih b τ
theorem PhV.form (n : Nat) (i : Id) (q : What) (k : Vec → Prog VQ VA γ) :
    Eqv ((askVec (.form n i q) k).run (vst E cap d) (v, τ, L)) ((k (form E (v.out n i) (v.key n i).sec q)).run (vst E cap d) (v, τ, L)) :=
  fun f => by
    have e : ∀ G : VA × VSt × Table Bytes Y × List LSt → Rat, (vst E cap d (v, τ, L) (.form n i q)).E G =
        G (.vec (E2E.form E (v.out n i) (v.key n i).sec q), (v, τ, L)) := fun G => (E_map _ _ _).trans (E_pure _ _)
    simp only [askVec, Prog.run, E_bind, e]
theorem PhV.encResp (S : Sys EngQ RunOut) (m : Nat) (es : List S.σ) (n : Nat) (i : Id) (I : List Nat) (j : Nat) (a : Sig.NP Int)
    (F : VA × VSt × Table Bytes Y × List S.σ → Rat) : (PL.vStep E S m (v, (τ, es)) (.encResp n i I j a)).E F =
      ((encRespProg (E2E.keyOf (v.out n i) (phNo I) j) (zShare (v.out n i) (v.key n i).sec ((nonces I).getD (j / 2) 0) a)).run
        (lazy (univ Y)) τ).E fun r => F (.bytes r.1, (v, (r.2, es))) := by
  simp only [PL.vStep_eq, Prog.wrap, vault, E_map, Prog.E_run_map, PL.liftL_run]
theorem PhV.encResps (n : Nat) (i : Id) (I : List Nat) (l : List (Sig.NP Int × Nat)) (G : List Bytes × VSt × Table Bytes Y × List LSt → Rat) :
    ((askEncResps n i I l).run (vst E cap d) (v, τ, L)).E G =
      ((encRespsProg (v.out n i) (v.key n i).sec I l).run (lazy (univ Y)) τ).E fun r => G (r.1, (v, (r.2, L))) := by
  induction l generalizing τ G with
  | nil => simp [askEncResps, encRespsProg, Prog.run]
  | cons a l ih =>
    have e : ∀ F : VA × VSt × Table Bytes Y × List LSt → Rat, (vst E cap d (v, τ, L) (.encResp n i I a.2 a.1)).E F =
        ((encRespProg (E2E.keyOf (v.out n i) (phNo I) a.2) (zShare (v.out n i) (v.key n i).sec ((nonces I).getD (a.2 / 2) 0) a.1)).run
          (lazy (univ Y)) τ).E fun r => F (.bytes r.1, (v, (r.2, L))) := fun F => PhV.encResp E v τ (engC d) cap.run L n i I a.2 a.1 F
    simp only [askEncResps, encRespsProg, Prog.run, E_bind, e, Prog.E_run_bind, Prog.E_run_map, ih]
theorem PhV.again {α : Type} {T : Prog Bytes Y α} {a : α} (h : Eqv (T.run (lazy (univ Y)) τ) (.pure (a, τ))) (k : α → Prog VQ VA γ) :
    Eqv (((E2E.liftV T).bind k).run (vst E cap d) (v, τ, L)) ((k a).run (vst E cap d) (v, τ, L)) := fun f => by
  rw [Prog.E_run_bind, PhV.liftV, h]; simp
end

def PDoes (c : Cx) (u : VSt × Table Bytes Y × List LSt) (W : World) (q : Cmd) (a : Ans) (W' : World) : Prop :=
  ∀ d : Dist Om, Eqv ((ctrl (wide c.U c.cap) c.cap c.E false W q).run (vst c.E c.cap d) u) (.pure ((a, W'), u))
def RW.pw (z : RW K) (W : World) : RW K := { z with w := (W, z.w.2) }

variable {c : Cx} {x : SB K} {z : RW K}
theorem Ph.bind_assoc {α β γ : Type} (T : M K α) (k : α → M K β) (l : β → M K γ) :
    (T.bind k).bind l = T.bind fun a => (k a).bind l := by
  funext y
  show ((T y).bind fun r => k r.1 r.2).bind _ = (T y).bind fun r => (k r.1 r.2).bind _
  generalize T y = P
  induction P with
  | ret a => rfl
  | ask q u ih => exact congrArg _ (funext ih)
  | coin d u ih => exact congrArg _ (funext ih)
theorem ph_doesP {q : Cmd} {a : Ans} {W' : World} (h : PDoes c z.w.2 z.w.1 q a W') :
    Tri c No (.ret ()) (idlP [] q) x z fun _ y b z' => y = x ∧ b = (a, []) ∧ z' = z.pw W' := fun f g H _ _ _ => by
  rw [Fr.E_runR]
  have e : ∀ (G : Ans × IW → Rat) (ω : Om), (ist c.U c.cap c.E (.pure ω) z.w q).E G = G (a, (W', z.w.2)) := fun G ω => by
    simp only [ist, Prog.wrap, E_map]; rw [h (.pure ω)]; simp
  simp only [idlP, Prog.via, implG, fresh, List.filter_nil, List.map_nil, List.nodup_nil, List.not_mem_nil, false_implies, implies_true,
    and_self, not_true_eq_false, if_false, asks, Prog.bind, Prog.run, E_bind, E_pure, e, List.zip_nil_left, List.nil_append]
  rw [PF.E_one Fr.mass_om]
  exact H ((), x) ((a, []), z.pw W') ⟨rfl, rfl, rfl⟩
variable {γ δ : Type} {F : γ → SB K → Prop} {S : γ → SB K → δ → RW K → Prop} {T : BP K γ} {q : Cmd} {W' : World}
theorem ph_does {k' : Ans → M K δ} {a : Ans} (h : PDoes c z.w.2 z.w.1 q a W') (H : Tri c F T (k' a) x (z.pw W') S) :
    Tri c F T ((idl q).bind k') x z S := by
  unfold idl; rw [Ph.bind_assoc]
  exact Tri.bindR (R := fun b z' => b = (a, []) ∧ z' = z.pw W') (ph_doesP h) fun _ _ ⟨e1, e2⟩ => by rw [e1, e2]; exact H
theorem ph_doesM {k' : Msg × List (GK K × Big) → M K δ} {m : Msg} (h : PDoes c z.w.2 z.w.1 q (.out (.msg m)) W')
    (H : Tri c F T (k' (m, [])) x (z.pw W') S) : Tri c F T ((idlMsg [] q).bind k') x z S := by
  unfold idlMsg; rw [Ph.bind_assoc]
  exact Tri.bindR (R := fun b z' => b = (.out (.msg m), []) ∧ z' = z.pw W') (ph_doesP h) fun _ _ ⟨e1, e2⟩ => by rw [e1, e2]; exact H

theorem ph_judge {a : At} {tags : List PTag} {nm : Tn} {pre : Prop} {ok : Id → Bool} {e e' : Id → Vec} {len : Nat × Nat} :
    a.judge tags nm pre ok e len = .ok e' ↔ pre ∧ (∀ j ∈ a.G, j ≠ a.i → ok j = true ∧
      (a.C j = true ∨ (a.link j = true ∧ ⟨a.n, nm, j, a.i, a.th, e j⟩ ∈ tags))) ∧ FitV a.f a.G e len ∧ e' = e := by
  unfold At.judge
  by_cases p : pre
  case neg => simp [p]
  rw [if_neg (not_not_intro p)]
  split
  · rename_i j l h
    have : j ∈ a.G.filter fun j => j ≠ a.i ∧ ¬ (ok j = true ∧ (a.C j = true ∨ (a.link j = true ∧ ⟨a.n, nm, j, a.i, a.th, e j⟩ ∈ tags))) :=
      h ▸ List.mem_cons_self
    obtain ⟨h1, h2⟩ := List.mem_filter.1 this
    have h2 := _root_.of_decide_eq_true h2
    exact ⟨nofun, fun u => absurd (u.2.1 j h1 h2.1) h2.2⟩
  · rename_i h
    have g : ∀ j ∈ a.G, j ≠ a.i → ok j = true ∧ (a.C j = true ∨ (a.link j = true ∧ ⟨a.n, nm, j, a.i, a.th, e j⟩ ∈ tags)) := fun j hj ne =>
      Classical.byContradiction fun b => List.filter_eq_nil_iff.1 h j hj (decide_eq_true ⟨ne, b⟩)
    split
    · rename_i f; exact ⟨fun u => ⟨p, g, f, by cases u; rfl⟩, fun u => by rw [u.2.2.2]⟩
    · rename_i f; exact ⟨nofun, fun u => absurd u.2.2.1 f⟩

variable {u : VSt × Table Bytes Y × List LSt} {W : World} {h n t : Nat} {P' : Proc} {cs : List Common} {k : Key}
structure PUp (W : World) (h n : Nat) (P' : Proc) (cs : List Common) (k : Key) : Prop where
  here : W.procs[h]? = some P'
  dead : P'.dead = false
  run : ∃ ns, P'.run = some (n, ns)
  cs : P'.cs = some cs
  key : P'.key = some k
noncomputable def preqW (c : Cx) (W : World) (h n : Nat) (P' : Proc) (cs : List Common) (I : List Nat) (μ : Y) (m : Bytes) : World :=
  { W.put h { P' with unused := P'.unused.filter (· ∉ I), phases := P'.phases ++ [{ I := I, M := m, μ := μ }] }
      ((P'.at (wide c.U c.cap) n (cs, some (I, m, []))).mkTags .sign fun _ => .nil) with
    log := .begun n P'.i cs I m :: (if m.head? = some 255 then [.approved P'.p ⟨P'.name, m, some P'.hd.W⟩] else []) ++ W.log }
theorem pdoes_request (U : PUp W h n P' cs k) {I : List Nat} {μ : Y} {m : Bytes}
    (ok : P'.hd.kind = .batch ∧ cs.length = ((wide c.U c.cap).par P'.hd).k + 9 ∧ Admits W P' m ∧ Shape I ∧ ∀ t ∈ I, t ∈ P'.unused)
    (ad : Eqv ((muProg k m).run (lazy (univ Y)) u.2.1) (.pure (μ, u.2.1))) :
    PDoes c u W (.request h I m) (.out (.msg {})) (preqW c W h n P' cs I μ m) := fun d => by
  obtain ⟨ns, hr⟩ := U.run
  unfold ctrl; simp only [U.here, U.dead, hr, U.cs, U.key]
  unfold begin; rw [if_neg (not_not_intro ok)]
  exact (PhV.again c.E c.cap d _ _ _ ad _).trans (Eqv.refl _)
noncomputable def pphW (c : Cx) (W : World) (h n t : Nat) (P' : Proc) (cs : List Common) (ψ : Phase) (nm : Option Tn) : World :=
  W.put h { P' with phases := P'.phases.set t ψ }
    (match nm with
      | some nm => (P'.at (wide c.U c.cap) n (cs, some (ψ.I, ψ.M, ψ.cs))).mkTags nm (tval ((wide c.U c.cap).par P'.hd).f nm ψ.sent)
      | none => [])
section
variable {φ : Phase} {y : Reply} {R : Par} (U : PUp W h n P' cs k) (hφ : P'.phases[t]? = some φ) (ho : φ.over = false)
  (ad : Admits W P' φ.M) (hb : P'.hd.kind = .batch) (hR : (wide c.U c.cap).par P'.hd = R) {e : Id → Vec}
include U hφ ho
theorem pdoes_phase {a : Ans} {W' : World}
    (H : ∀ d, Eqv ((online (wide c.U c.cap) c.E W h P' n cs k t φ y).run (vst c.E c.cap d) u) (.pure ((a, W'), u))) :
    PDoes c u W (.phase h t y) a W' := fun d => by
  obtain ⟨ns, hr⟩ := U.run
  unfold ctrl; simp only [U.here, U.dead, hr, U.cs, U.key, hφ, ho, Bool.false_eq_true, if_false]
  exact H d
include ad hb hR
omit U hφ ho ad in
theorem ph_at (th : Th) : (P'.at (wide c.U c.cap) n th).f = R.f ∧ (P'.at (wide c.U c.cap) n th).G = R.S := by
  unfold Proc.at; rw [hR, hb]; exact ⟨rfl, rfl⟩
theorem pdoes_r0 (r : φ.cs.length = 0)
    (tk : (P'.at (wide c.U c.cap) n (cs, some (φ.I, φ.M, φ.cs))).echo W.tags .sign φ.sent (0, 0) (· = .none) y = .ok e) {v : Vec}
    (hv : v = form c.E (u.1.out n P'.i) (u.1.key n P'.i).sec (.psi φ.I φ.M)) :
    PDoes c u W (.phase h t y) (.out (.msg { ent := v })) (pphW c W h n t P' cs { φ with cs := φ.cs ++ [y.com], sent := v } (some .wListed)) :=
  pdoes_phase U hφ ho fun d => by
    unfold online
    simp only [ad, not_true_eq_false, if_false, r, if_true, tk, onOk, show ¬ (3 ≤ 0) by decide]
    exact (PhV.form c.E c.cap d _ _ _ _ _ _ _).trans (by rw [← hv]; exact Eqv.refl _)
theorem pdoes_r1 (r : φ.cs.length = 1) (tk : (P'.at (wide c.U c.cap) n (cs, some (φ.I, φ.M, φ.cs))).echo W.tags .wListed φ.sent
      (10, 0) (· = .none) y = .ok e) {L : List (Sig.NP Int)}
    (pk : Eqv ((picksOf c.E (c.E.xa k.ρ) R cs P'.wh φ.μ (valV R.S e (10, 0)).p φ.I).run (lazy (univ Y)) u.2.1) (.pure (some L, u.2.1)))
    {v : Vec} (hv : v = form c.E (u.1.out n P'.i) (u.1.key n P'.i).sec (.v P'.st φ.I (withKits φ.I (R.kits cs φ.I) L))) :
    PDoes c u W (.phase h t y) (.out (.msg { ent := v }))
      (pphW c W h n t P' cs { φ with cs := φ.cs ++ [y.com], sent := v, picks := L } (some (.gv L))) :=
  pdoes_phase U hφ ho fun d => by
    unfold online
    simp only [ad, not_true_eq_false, if_false, r, if_true, onOk, (ph_at hb hR _).2, Nat.succ_ne_zero, tk, hR,
      show ¬ (3 ≤ 1) by decide]
    refine (PhV.again c.E c.cap d _ _ _ pk _).trans ?_
    exact (PhV.form c.E c.cap d _ _ _ _ _ _ _).trans (by rw [← hv]; exact Eqv.refl _)
theorem pdoes_r2 (r : φ.cs.length = 2) (tk : (P'.at (wide c.U c.cap) n (cs, some (φ.I, φ.M, φ.cs))).echo W.tags (.gv φ.picks)
      φ.sent (φ.picks.length, 0) (· = .none) y = .ok e) {v : Vec}
    (hv : v = form c.E (u.1.out n P'.i) (u.1.key n P'.i).sec (.gate φ.I (lag ptP R.S P'.i 0) (R.S.idxOf P'.i) R.S.length
      ((sides (R.kits cs φ.I)).zip (valV R.S e (φ.picks.length, 0)).p))) (d : Dist Om) (G : (Ans × World) × VSt × Table Bytes Y × List LSt → Rat) :
    ((ctrl (wide c.U c.cap) c.cap c.E false W (.phase h t y)).run (vst c.E c.cap d) u).E G =
      ((encRespsProg (u.1.out n P'.i) (u.1.key n P'.i).sec φ.I (locked R.f (R.S.idxOf P'.i) R.S.length φ.I φ.picks)).run (lazy (univ Y)) u.2.1).E
        fun a => G ((.out (.msg { sum := v, encResps := a.1 }), pphW c W h n t P' cs { φ with cs := φ.cs ++ [y.com], sent := .nil } none),
          (u.1, a.2, u.2.2)) := by
  obtain ⟨ns, hr⟩ := U.run
  obtain ⟨v₀, τ, L⟩ := u
  unfold ctrl; simp only [U.here, U.dead, hr, U.cs, U.key, hφ, ho, Bool.false_eq_true, if_false]
  unfold online
  simp only [ad, not_true_eq_false, if_false, r, onOk, (ph_at hb hR _).1, (ph_at hb hR _).2, Nat.succ_ne_zero, tk, hR,
    show ¬ (2 = 1) by decide, show ¬ (3 ≤ 2) by decide]
  rw [PhV.form c.E c.cap d _ _ _ _ _ _ _ G, Prog.E_run_bind, PhV.encResps]
  dsimp only at hv
  rw [← hv]; refine E_congr _ fun _ => (E_pure _ _).trans ?_
  rw [ho]; rfl
end
theorem pdoes_free {φ : Phase} (U : PUp W h n P' cs k) (hφ : P'.phases[t]? = some φ) {j : Nat} (r : φ.cs.length = 3 ∧ j < φ.picks.length)
    (a : List FP) : PDoes c u W (.free h t j a)
      (if a = E2E.keyOf (u.1.out n P'.i) (phNo φ.I) j then .out (.msg {}) else .out .quiet)
      (if a = E2E.keyOf (u.1.out n P'.i) (phNo φ.I) j then W.put h { P' with unused := returns (P'.phases.flatMap (·.I)) P'.unused φ.I j } else W) :=
  fun d => by
    obtain ⟨ns, hr⟩ := U.run
    unfold ctrl keyed; simp only [U.here, hr, hφ, r, and_self, not_true_eq_false, if_false]
    refine (PhV.form c.E c.cap d _ _ _ _ _ _ _).trans ?_
    by_cases e : a = E2E.keyOf (u.1.out n P'.i) (phNo φ.I) j
    · simp only [form, if_pos e]; exact Eqv.refl _
    · simp only [form, if_neg e]; exact Eqv.refl _

end E2E.TR
