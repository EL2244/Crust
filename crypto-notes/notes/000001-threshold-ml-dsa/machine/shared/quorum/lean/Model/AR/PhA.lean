import Model.AR.Rules
import Model.AR.Hot
import Model.PL.Key
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
open MM.Share (groups)
variable {K : Kem1}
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
theorem PhV.encResp (S : Sys EngQ RunOut) (m : Nat) (es : List S.σ) (n : Nat) (i : Id) (I : List Nat) (a : Shut)
    (F : VA × VSt × Table Bytes Y × List S.σ → Rat) : (PL.vStep E S m (v, (τ, es)) (.encResp n i I a)).E F =
      ((shut (v.out n i) (v.key n i).sec I a).run (lazy (univ Y)) τ).E fun r => F (.bytes r.1, (v, (r.2, es))) := by
  simp only [PL.vStep_eq, Prog.wrap, vault, E_map, Prog.E_run_map, PL.liftL_run]
theorem PhV.again {α : Type} {T : Prog Bytes Y α} {a : α} (h : Eqv (T.run (lazy (univ Y)) τ) (.pure (a, τ))) (k : α → Prog VQ VA γ) :
    Eqv (((E2E.liftV T).bind k).run (vst E cap d) (v, τ, L)) ((k a).run (vst E cap d) (v, τ, L)) := fun f => by
  rw [Prog.E_run_bind, PhV.liftV, h]; simp
end

def PDoes (c : Cx) (u : VSt × Table Bytes Y × List LSt) (W : World) (q : Cmd) (a : Ans) (W' : World) : Prop :=
  ∀ d : Dist Om, Eqv ((AL.ctrl1 (wide c.U c.cap) c.cap c.E false W q).run (vst c.E c.cap d) u) (.pure ((a, W'), u))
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
structure PUp (c : Cx) (W : World) (h n : Nat) (P' : Proc) (cs : List Common) (k : Key) : Prop where
  here : W.procs[h]? = some P'
  dead : P'.dead = false
  run : ∃ ns, P'.run = some (n, ns)
  cs : P'.cs = some cs
  key : P'.key = some k
  free : ¬ Corrupted (wide c.U c.cap) P'.p
/-- The step q of P' gives the entry of the form w. -/
def Speaks (c : Cx) (u : VSt × Table Bytes Y × List LSt) (W : World) (h n : Nat) (i : Id) (q : Say) (w : What) : Prop :=
  PDoes c u W (.say h q) (.out (.msg { ent := form c.E (u.1.out n i) (u.1.key n i).sec w }))
    { W with said := (n, i, w, form c.E (u.1.out n i) (u.1.key n i).sec w) :: W.said }
section
variable {R : Par} (U : PUp c W h n P' cs k) (hb : P'.hd.kind = .batch) (hR : (wide c.U c.cap).par P'.hd = R) (hl : cs.length = R.k + 9)
  {I : List Nat} {M : Bytes} {e : Id → Vec}
include U hb hR hl
theorem ctrl_say (q : Say) : AL.ctrl1 (wide c.U c.cap) c.cap c.E false W (.say h q) = online (wide c.U c.cap) c.E W P' n cs k q := by
  obtain ⟨ns, hr⟩ := U.run
  unfold AL.ctrl1
  rw [if_neg fun ⟨_, a, b⟩ => by cases U.here.symm.trans a; exact U.free b]
  unfold ctrl; simp only [U.here, hr, U.cs, U.key]
  rw [if_pos ⟨hb, by rw [hR]; exact hl⟩]
theorem speaks_psi (ok : Shape I ∧ phNo I < R.nph cs ∧ Fresh (W.Said n) I M) : Speaks c u W h n P'.i (.psi I M) (.psi I M) := fun d => by
  rw [ctrl_say U hb hR hl]; unfold online; dsimp only; rw [hR, if_neg (not_not_intro ok)]
  exact (PhV.form c.E c.cap d _ _ _ _ _ _ _).trans (Eqv.refl _)
theorem speaks_v (ok : Shape I ∧ Seen W R n (· = .psi I M) e 10) {μ L} (mu : Again (muProg k M) μ u.2.1)
    (pk : Again (picksOf c.E (c.E.xa k.ρ) R cs P'.wh μ (valV R.S e (10, 0)).p I) (some L) u.2.1) :
    Speaks c u W h n P'.i (.v I M e) (.v P'.st I (withKits I (R.kits cs I) L)) := fun d => by
  rw [ctrl_say U hb hR hl]; unfold online; dsimp only; rw [hR, if_neg (not_not_intro ok)]
  refine (PhV.again c.E c.cap d _ _ _ (a := some L) (fun f => ?_) _).trans ?_
  · rw [Prog.E_run_bind, mu _ fun _ _ e => e, E_pure]; exact pk _ (fun _ _ e => e) f
  · dsimp only; rw [if_neg (not_not_intro trivial)]
    exact (PhV.form c.E c.cap d _ _ _ _ _ _ _).trans (Eqv.refl _)
theorem speaks_row (ok : Seen W R n (What.isV I) e (2 * (nonces I).length)) :
    Speaks c u W h n P'.i (.row I e) (.row (R.partySlot P'.i) I (R.opens cs I e)) := fun d => by
  rw [ctrl_say U hb hR hl]; unfold online; dsimp only; rw [hR, if_neg (not_not_intro ok)]
  exact (PhV.form c.E c.cap d _ _ _ _ _ _ _).trans (Eqv.refl _)
theorem speaks_key {g a} (ok : g < 2 * (nonces I).length ∧ Tested (W.Said n) I) : Speaks c u W h n P'.i (.key I g a) (.key I g a) :=
    fun d => by
  rw [ctrl_say U hb hR hl]; unfold online; dsimp only; rw [if_neg (not_not_intro ok)]
  exact (PhV.form c.E c.cap d _ _ _ _ _ _ _).trans (Eqv.refl _)
theorem speaks_chk {j ys} (ok : j < (nonces I).length ∧ Tested (W.Said n) I) :
    Speaks c u W h n P'.i (.chk I j ys) (.chk (R.partySlot P'.i) I j ys) := fun d => by
  rw [ctrl_say U hb hR hl]; unfold online; dsimp only; rw [hR, if_neg (not_not_intro ok)]
  exact (PhV.form c.E c.cap d _ _ _ _ _ _ _).trans (Eqv.refl _)
theorem pdoes_shut {a : Shut} (ok : ShutOk (W.Said n) P'.i I a) (d : Dist Om) (G : (Ans × World) × VSt × Table Bytes Y × List LSt → Rat) :
    ((AL.ctrl1 (wide c.U c.cap) c.cap c.E false W (.say h (.shut I a))).run (vst c.E c.cap d) u).E G =
      ((shut (u.1.out n P'.i) (u.1.key n P'.i).sec I a).run (lazy (univ Y)) u.2.1).E
        fun r => G ((.out (.msg { encResps := [r.1] }), W), (u.1, r.2, u.2.2)) := by
  obtain ⟨v₀, τ, L⟩ := u
  rw [ctrl_say U hb hR hl]; unfold online; dsimp only; rw [if_neg (not_not_intro ok)]
  refine (E_bind _ _ _).trans ((PhV.encResp c.E v₀ τ (engC d) c.cap.run L n P'.i I a _).trans ?_)
  exact E_congr _ fun _ => E_pure _ _
end

end E2E.AR
