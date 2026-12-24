import Model.PB.Gen
namespace E2E.PB
open Skel Skel.Dist Skel.Prog Classical MM

theorem E_iid_det {γ : Type} {d : Dist γ} {x : γ} (h : ∀ G, d.E G = G x) (n : Nat) (G : List γ → Rat) :
    (iid d n).E G = G (List.replicate n x) := by
  induction n generalizing G with
  | zero => simp [iid]
  | succ n ih => simp only [iid, E_bind, E_map]; rw [h, ih]; rfl

theorem ex_via_bind {Q A α β σ : Type} (impl : σ → Q → PH (A × σ)) (X : Prog Q A α) (f : α → Prog Q A β) (s : σ) (τ : Tb)
    (G : β × σ → Tb → Rat) :
    ex ((X.bind f).via impl s) τ G = ex (X.via impl s) τ fun r τ' => ex ((f r.1).via impl r.2) τ' G := by
  induction X generalizing s τ with
  | ret x => simp only [Prog.bind, via, ex_ret]
  | ask q k ih => simp only [Prog.bind, via, ex_bind, ih]
  | coin d k ih => simp only [Prog.bind, via, ex_coin, ih]

theorem ex_via_via (E : Env) (cap : Caps) (k : FKey) (j : Nat) {α : Type} (T : Prog VQ VA α) (s : SSt) (ps : FS) (τ : Tb)
    (G : SSt × FS → Tb → Rat) :
    ex ((T.via (sim E j) s).via (funH E k cap.blk) ps) τ (fun r τ' => G (r.1.2, r.2) τ') = val (coreF E cap k j) G T (s, ps) τ := by
  induction T generalizing s ps τ with
  | ret x => rw [val_ret]; simp only [via, ex_ret]
  | ask q c ih => rw [val_ask]; simp only [via, ex_via_bind, ih, coreF, ex_map]
  | coin d c ih => rw [val_coin]; simp only [via, ex_coin, ih]

theorem out_ex (P : PH Bool) : (P.out sysH).Pr id = ex P [] fun x _ => ind x := by
  simp only [Prog.out, sysH, Dist.Pr, E_map, E_bind, E_pure, ex, id]
/-- The end of the game against the functionality. -/
noncomputable def endF (E : Env) (k : FKey) (r : (Bytes × Bytes) × StH) : PH Bool :=
  match r.2.kr.e with
  | some e => if r.1.1 ∈ r.2.msgs then .ret false else verifyProg E (k.key E e) r.1.1 r.1.2
  | none => .ret false
theorem realWin_eq (E : Env) (cap : Caps) (k : FKey) (j : Nat) {α : Type} (T : Prog VQ VA α) :
    ((((simAdv E j T).via (funH E k cap.blk) {}).bind (endF E k)).out sysH).Pr id
      = val (coreF E cap k j) (winF E k) T ({}, {}) [] := by
  rw [out_ex, ex_bind, ← ex_via_via, simAdv, ex_via_bind]
  refine E_congr _ fun r => ?_
  unfold winF endF
  dsimp only
  cases r.1.1.2.out with
  | none => simp [ex, via, Prog.fail, run]
  | some o =>
    simp only [via, ex_ret]
    cases r.1.2.kr.e with
    | none => simp only [ex_ret, ind_false]
    | some e =>
      dsimp only
      split
      · simp only [ex_ret, ind_false]
      · rfl

end E2E.PB
