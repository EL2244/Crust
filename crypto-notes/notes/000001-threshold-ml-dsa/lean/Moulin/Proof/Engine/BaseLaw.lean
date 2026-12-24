import Moulin.Engine.Rules
import Moulin.Proof.Circuit.Base2
import Moulin.Proof.First.Mean.Base
open Common Common.Coin Shared.Circuit
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {Q' Q₂ Q₃ α β γ σ σ' : Type} {R : Q' → Type} {R₂ : Q₂ → Type} {R₃ : Q₃ → Type} {G : Setup}

theorem mean_le_of_le {p p' : PMF α} {c : ℝ≥0∞} (h : ∀ a, p a ≤ c * p' a) (g : α → ℝ≥0∞) : mean p g ≤ c * mean p' g := by
  unfold mean; rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun a => by rw [← mul_assoc]; exact mul_le_mul_left (h a) _
def lawOf (a : (x : Q') → PMF (R x)) : Coin.Prog Q' R α → PMF α
  | .ret v => .pure v
  | .coin n k => (PMF.uniformOfFintype (Fin (n + 1))).bind fun i => lawOf a (k i)
  | .ask x k => (a x).bind fun r => lawOf a (k r)
section
variable (a : (x : Q') → PMF (R x))
theorem lawOf_pure (v : α) : lawOf a (pure v : Coin.Prog Q' R α) = .pure v := rfl
theorem lawOf_coin (n : ℕ) (k : Fin (n + 1) → Coin.Prog Q' R α) :
    lawOf a (.coin n k) = (PMF.uniformOfFintype _).bind fun i => lawOf a (k i) := rfl
theorem lawOf_call (x : Q') : lawOf a (Coin.call x : Coin.Prog Q' R (R x)) = a x :=
  PMF.bind_pure _
theorem lawOf_bind (p : Coin.Prog Q' R α) (f : α → Coin.Prog Q' R β) : lawOf a (p >>= f) = (lawOf a p).bind fun v => lawOf a (f v) := by
  induction p with
  | ret v => exact (PMF.pure_bind v fun v => lawOf a (f v)).symm
  | coin n k ih => rw [lawOf_coin, PMF.bind_bind]; exact (lawOf_coin a _ _).trans (congrArg _ (funext ih))
  | ask x k ih => exact (congrArg (a x).bind (funext ih)).trans (PMF.bind_bind _ _ _).symm
theorem lawOf_map (f : α → β) (p : Coin.Prog Q' R α) : lawOf a (f <$> p) = (lawOf a p).map f :=
  lawOf_bind a p _
theorem lawOf_bind_congr (p : Coin.Prog Q' R α) {f f' : α → Coin.Prog Q' R β} (h : ∀ v ∈ (lawOf a p).support, lawOf a (f v) = lawOf a (f' v)) :
    lawOf a (p >>= f) = lawOf a (p >>= f') := by
  rw [lawOf_bind, lawOf_bind]; exact Base.bind_congr h
theorem lawOf_unif (β : Type) [Fintype β] [Nonempty β] : lawOf a (Coin.unif β : Coin.Prog Q' R β) = PMF.uniformOfFintype β :=
  Base.uniform_map_equiv _
theorem leaf_of_lawOf {p : Coin.Prog Q' R α} {v : α} (hv : v ∈ (lawOf a p).support) : Leaf p v := by
  induction p with
  | ret b => exact (PMF.mem_support_pure_iff _ _).1 hv ▸ Leaf.ret _
  | coin n k ih => obtain ⟨i, -, hi⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv; exact .coin i (ih i hi)
  | ask x k ih => obtain ⟨i, -, hi⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv; exact .ask i (ih i hi)
theorem lawOf_comm (p : Coin.Prog Q' R α) (p' : Coin.Prog Q' R β) (k : α → β → Coin.Prog Q' R γ) :
    lawOf a (do let x ← p; let y ← p'; k x y) = lawOf a (do let y ← p'; let x ← p; k x y) := by
  simp only [lawOf_bind]; exact PMF.bind_comm _ _ _
theorem lawOf_drop (p : Coin.Prog Q' R α) (p' : Coin.Prog Q' R β) : lawOf a (p >>= fun _ => p') = lawOf a p' := by
  rw [lawOf_bind, PMF.bind_const]
end

theorem serve_bind (h : (x : Q') → σ → Coin.Prog Q₂ R₂ (R x × σ)) (p : Coin.Prog Q' R α) (f : α → Coin.Prog Q' R β) (s : σ) :
    (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2 := by
  induction p generalizing s with
  | ret v => rfl
  | coin n k ih => exact congrArg (Prog.coin n) (funext fun i => ih i s)
  | ask x k ih => rw [ask_bind, serve_ask, serve_ask, bind_assoc]; exact congrArg _ (funext fun r => ih _ _)
theorem serve_map (h : (x : Q') → σ → Coin.Prog Q₂ R₂ (R x × σ)) (f : α → β) (p : Coin.Prog Q' R α) (s : σ) :
    (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s :=
  serve_bind h p _ s
theorem serve_serve (h : (x : Q') → σ → Coin.Prog Q₂ R₂ (R x × σ)) (h' : (y : Q₂) → σ' → Coin.Prog Q₃ R₃ (R₂ y × σ'))
    (p : Coin.Prog Q' R α) (s : σ) (s' : σ') : (p.serve h s).serve h' s' = (fun r => ((r.1, r.2.1), r.2.2)) <$>
      p.serve (fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (h x u.1).serve h' u.2) (s, s') := by
  induction p generalizing s s' with
  | ret v => rfl
  | coin n k ih => exact congrArg (Prog.coin n) (funext fun i => ih i s s')
  | ask x k ih =>
    rw [serve_ask, serve_ask, serve_bind, map_bind, bind_map_left]
    exact congrArg _ (funext fun r => ih _ _ _)
def askLaw (H : Bytes → Out) : (x : Ask) → PMF x.Reply
  | .hash x => .pure (H x)
  | .gauss s c => gauss s c
  | .pick μ => μ
def portLaw (exact : Bool) : (x : Port G) → PMF x.Reply
  | .draw l => l.pmf exact
  | .send _ => .pure (⟨{}, 0, 0, (0, 0, 1, 0), 0, none⟩ : Got G)
theorem lawM_eq (H : Bytes → Out) (p : M α) : distM H p = lawOf (askLaw H) p := by
  induction p with
  | ret v => rfl
  | coin n k ih => exact congrArg (PMF.bind _) (funext ih)
  | ask x k ih =>
    cases x with
    | hash x => exact (ih _).trans (PMF.pure_bind _ fun r => lawOf (askLaw H) (k r)).symm
    | gauss s c => exact congrArg (PMF.bind _) (funext ih)
    | pick μ => exact congrArg (PMF.bind _) (funext ih)
theorem lawH_eq (H : Bytes → Out) (p : Coin.P α) : Stock.lawH H p = lawOf (fun x => .pure (H x)) p := by
  induction p with
  | ret v => rfl
  | coin n k ih => exact congrArg (PMF.bind _) (funext ih)
  | ask x k ih => exact (ih _).trans (PMF.pure_bind _ fun r => lawOf (fun x => .pure (H x)) (k r)).symm
theorem lawD_eq (exact : Bool) (p : PartyProg G α) : lawD exact p = lawOf (portLaw exact) p := by
  unfold lawD
  induction p with
  | ret v => exact PMF.pure_map _ _
  | coin n k ih => exact (PMF.map_bind _ _ _).trans (congrArg (PMF.bind _) (funext ih))
  | ask x k ih =>
    cases x with
    | draw l => exact (PMF.map_bind _ _ _).trans (congrArg (PMF.bind _) (funext ih))
    | send m =>
      refine (PMF.map_bind _ _ _).trans ((PMF.pure_bind _ _).trans ((ih _).trans ?_))
      exact (PMF.pure_bind _ fun r => lawOf (portLaw exact) (k r)).symm
section
variable (H : Bytes → Out)
theorem lawM_pure (v : α) : distM H (pure v) = .pure v := rfl
theorem lawM_bind (p : M α) (f : α → M β) : distM H (p >>= f) = (distM H p).bind fun v => distM H (f v) := by
  simp only [lawM_eq, lawOf_bind]
theorem lawM_map (f : α → β) (p : M α) : distM H (f <$> p) = (distM H p).map f := by
  simp only [lawM_eq, lawOf_map]
theorem lawM_unif (β : Type) [Fintype β] [Nonempty β] : distM H (Coin.unif β) = PMF.uniformOfFintype β := by
  rw [lawM_eq, lawOf_unif]
theorem lawM_gauss (s c : ℝ) : distM H (Coin.call (Ask.gauss s c)) = gauss s c :=
  PMF.bind_pure _
theorem lawM_drop (p : M α) (p' : M β) : distM H (p >>= fun _ => p') = distM H p' := by
  rw [lawM_bind, PMF.bind_const]
theorem PrM_eq (p : M Bool) : PrM H p = (mean (distM H p) fun b => if b then 1 else 0).toReal := by
  rw [PrM, ← Base.mean_point]; congr 2; funext b; cases b <;> simp
theorem PrM_bind (p : M α) (f : α → M Bool) : PrM H (p >>= f) = (mean (distM H p) fun v => distM H (f v) true).toReal := by
  rw [PrM, lawM_bind, PMF.bind_apply]; rfl
end
section
variable (exact : Bool)
theorem lawD_pure (v : α) : lawD exact (pure v : PartyProg G α) = .pure v :=
  lawD_eq _ _
theorem lawD_bind (p : PartyProg G α) (f : α → PartyProg G β) : lawD exact (p >>= f) = (lawD exact p).bind fun v => lawD exact (f v) := by
  simp only [lawD_eq, lawOf_bind]
theorem lawD_map (f : α → β) (p : PartyProg G α) : lawD exact (f <$> p) = (lawD exact p).map f := by
  simp only [lawD_eq, lawOf_map]
theorem lawD_draw (l : Dist) : lawD exact (draw (G := G) l) = l.pmf exact :=
  (lawD_eq _ _).trans (lawOf_call _ (Port.draw l))
theorem lawD_unif (β : Type) [Fintype β] [Nonempty β] : lawD exact (Coin.unif β : PartyProg G β) = PMF.uniformOfFintype β := by
  rw [lawD_eq, lawOf_unif]
end
end Moulin.Engine
