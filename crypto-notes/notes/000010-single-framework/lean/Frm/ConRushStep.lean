import Frm.ConRushDef
import Frm.ConAct
import Frm.CmaAbs
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Sig Frm.Lss
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
  (lam : List Pt → Pt → K) (P : Pol Pt) (D : Dist (Y × (Pt → X))) (uY : List HY)

def Always {σ Q B α : Type} (st : Step σ Q B) (T : Prog Q B α) (s : σ) (R : α → σ → Prop) : Prop :=
  ∀ G : α × σ → Rat, (∀ a t, R a t → 1 ≤ G (a, t)) → 1 ≤ (T.run st s).E G
section
variable {σ Q B α β : Type} {st : Step σ Q B} {s : σ}
theorem Always.ret {a : α} {R} (h : R a s) : Always st (.ret a) s R := fun G hG => by rw [E_ret]; exact hG _ _ h
theorem Always.bind {T : Prog Q B α} {f : α → Prog Q B β} {R R'} (h : Always st T s R) (hf : ∀ a t, R a t → Always st (f a) t R') :
    Always st (T.bind f) s R' := fun G hG => by rw [E_run_bind]; exact h _ fun a t r => hf a t r G hG
theorem Always.map {T : Prog Q B α} {f : α → β} {R} {R' : β → σ → Prop} (h : Always st T s R) (hf : ∀ a t, R a t → R' (f a) t) :
    Always st (T.map f) s R' := h.bind fun a t r => .ret (hf a t r)
theorem one_le {γ : Type} {d : Dist γ} (hd : d.mass = 1) {f : γ → Rat} (h : ∀ x, d.Supp x → 1 ≤ f x) : 1 ≤ d.E f :=
  hd ▸ E_mono_supp h
end

abbrev RoS (Pt In X Y HX HY : Type) := PS Pt In X (Pt → Y) × (DS Pt Y X × LoS Pt In (Pt → Y) HX HY)
noncomputable def rushS : Step (RoS Pt In X Y HX HY) (RoQ Pt In Y HX) (RoA Pt In X Y HY) := (real (oneNonce S lam) P D uY).sys.step
noncomputable def nS : Step (List (Appr Pt In) × RoS Pt In X Y HX HY) (RoQ Pt In Y HX) (RoA Pt In X Y HY) := wrap Frm.note (rushS S lam P D uY)
variable (ps : PS Pt In X (Pt → Y)) (dl : DS Pt Y X) (log : Log Pt In (Pt → Y)) (τ : Table HX HY)
theorem ro_hash (x G) : (rushS S lam P D uY (ps, (dl, (log, τ))) (.inl (.hash x))).E G =
    (lazy uY τ x).E fun r => G (.inl (.y r.1), (ps, (dl, (log, r.2)))) :=
  (E_map _ _ _).trans ((r_hash _ P D uY ps dl _ x _).trans ((lo_R uY P _ log τ _).trans (E_call _ _ _ _)))
theorem ro_appr (a G) : (rushS S lam P D uY (ps, (dl, (log, τ))) (.inl (.approve a))).E G =
    G (.inl .unit, (put ps a.1 (a :: (ps a.1).1, (ps a.1).2), (dl, (log, τ)))) :=
  (E_map _ _ _).trans (r_appr _ P D uY ps dl _ a _)
theorem ro_key (i G) : (rushS S lam P D uY (ps, (dl, (log, τ))) (.inl (.key i))).E G =
    G (.inl (.key ((held dl i).map (·.1))), (ps, (dl, (log, τ)))) := (E_map _ _ _).trans (r_key _ P D uY ps dl _ i _)
theorem ro_deal (d G) : (rushS S lam P D uY (ps, (dl, (log, τ))) (.inr (.inr (.inl d)))).E G =
    ((dealer D P.cor).adv dl d).E fun r => G (.inr (.inr (.inl r.1)), (ps, (r.2, (log, τ)))) :=
  (E_map _ _ _).trans (r_deal _ P D uY ps dl _ d _)
theorem ro_act {i k} (c : P.cor i = false) (h : held dl i = some k) (x G) :
    (rushS S lam P D uY (ps, (dl, (log, τ))) (.inr (.inl (i, x)))).E G =
      ((act (oneNonce S lam) P.ok i k (ps i).1 (ps i).2 x).run (loH P uY) (log, τ)).E fun r =>
        G (.inr (.inl r.1.1), (put ps i ((ps i).1, r.1.2), (dl, r.2))) :=
  (E_map _ _ _).trans (r_act _ P D uY ps dl _ i x k _ (by simp [c]) h)

variable (ok : List Pt → Prop) (i : Pt) (k : Y × X) (ap : List (Appr Pt In)) (σ : LSt Pt In X (Pt → Y)) (a : Nat)
theorem a_draw (h : σ.slot a = none) (G) : ((act (oneNonce S lam) ok i k ap σ (.draw a)).run (loH P uY) (log, τ)).E G =
    (unif S.uX).E fun n => G ((.img (S.φ n), { σ with slot := put σ.slot a (some n) }), (log, τ)) := by
  simp only [act, if_pos h, E_coin, E_ret]; rfl
theorem a_begin {n W m} (B) (h : σ.slot a = some n) (hr : σ.run a = none) (c : ok W ∧ i ∈ W ∧ Approved ap i W m) (G) :
    ((act (oneNonce S lam) ok i k ap σ (.begin a W m B)).run (loH P uY) (log, τ)).E G =
      G ((.msg none, { σ with run := put σ.run a (some (W, m, [B])) }), ((i, (W, m, [B])) :: log, τ)) := by
  simp only [act, h, hr, if_pos c]; rw [snd]; exact E_ret _ _ _ _
theorem a_reply {n W m B y} (h : σ.slot a = some n) (hr : σ.run a = some (W, m, [B])) (c : Pass P log (W, m, [B]))
    (e : B i = S.φ n) (l : look τ (S.enc k.1 (msum K W B) m) = some y) (G) :
    ((act (oneNonce S lam) ok i k ap σ (.reply a B)).run (loH P uY) (log, τ)).E G =
      G ((.msg (some (n + smul (S.chal y * lam W i) k.2)), { σ with run := put σ.run a (some (W, m, [B, B])) }),
        ((i, (W, m, [B, B])) :: log, τ)) := by
  simp only [act, h, hr]
  rw [E_run_bind, gate (oneNonce S lam) uY P (W, m, [B]), decide_eq_true fun _ => c]
  simp only [if_true]
  rw [snd]
  simp only [oneNonce, List.cons_append, List.nil_append, if_pos e, HP.prog]
  rw [E_ask, E_lazy_some l, E_ret]

end Frm.Con
