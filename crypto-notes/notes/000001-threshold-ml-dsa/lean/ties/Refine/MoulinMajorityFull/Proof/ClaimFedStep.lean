import Refine.MoulinMajorityFull.Proof.ClaimFedComp
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
open Common (Layer Nothing Game)
variable {G : Setup} {Q T α β σ : Type} {R : Q → Type}

theorem fedDist_nil {Z : Type} {V : Z → Type} (ans : (z : Z) → V z) (p : Prog Z V α) :
    (fedDist T ans p []).map (·.1) = fixed ans p := by
  induction p with
  | ret a => simp [fedDist, fixed, PMF.pure_map]
  | ask z k ih => simp only [fedDist, PMF.map_comp]; exact ih _
  | draw p k ih => rw [fedDist_nil_draw, PMF.map_bind]; exact congrArg p.bind (funext ih)
theorem distWith_fmap {γ : Type} (h0 : (x : Q) → σ → PMF (R x × σ)) (f : α → γ) (p : Prog Q R α) :
    ∀ s, lawWith h0 (f <$> p) s = (lawWith h0 p s).map fun (r : α × σ) => (f r.1, r.2) := by
  induction p with
  | ret a => intro s; simp [lawWith, PMF.pure_map]; rfl
  | draw p k ih => intro s; simp only [lawWith, PMF.map_bind]; exact congrArg p.bind (funext fun b => ih b s)
  | ask x k ih => intro s; simp only [lawWith, PMF.map_bind]; exact congrArg _ (funext fun (r : R x × σ) => ih r.1 r.2)
theorem distCount_drop [Fintype T] [Nonempty T] (h0 : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) :
    ∀ s, (distCount T h0 p s).map (fun r => (r.1, r.2.1)) = lawWith h0 p s := by
  induction p with
  | ret a => intro s; simp [distCount, lawWith, PMF.pure_map]
  | ask x k ih => intro s; simp only [distCount, lawWith, PMF.map_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
  | draw p k ih =>
    intro s
    simp only [distCount, lawWith, PMF.map_bind, PMF.map_comp]
    exact congrArg p.bind (funext fun b => (congrArg (PMF.map · _) rfl).trans (ih b s))

def safeLens (G : Setup) : Lens (Safe G × KemState G) ((Safe G × List Sixty) × KemState G) Sixty :=
  ⟨fun s l => ((s.1, l), s.2), fun s => ((s.1.1, s.2), s.1.2), fun _ _ => rfl, fun _ => rfl⟩
theorem fair_safe (k : Kit G) (gF : (f : Fun) → f.Ans) (gR : (e : Empty) → Nothing e) :
    FairGame Sixty ((safe k true).comp (kemGame k)) ((safeFed k).comp (kemGame k)) (both gF gR) (both gF gR) (safeLens G) := by
  refine ⟨fun (y : SecretCall G) (t : Safe G × KemState G) => (distCount Sixty (innerDist (kemGame k) gF gR) (t.1.answer k true y) t.2).map
    fun (r : (SecretCall.Reply y × Safe G) × KemState G × ℕ) => (r.1.1, (r.1.2, r.2.1), r.2.2), ?_, ?_⟩
  · intro y t
    refine Eq.trans ?_ (comp_fixed (safe k true) (kemGame k) gF gR y t.1 t.2).symm
    rw [← distCount_drop (T := Sixty)]
    refine (PMF.map_comp _ _ _).trans (Eq.trans ?_ (PMF.map_comp (fun (r : (SecretCall.Reply y × Safe G) × KemState G × ℕ) => (r.1, r.2.1)) _
      (fun (r : (SecretCall.Reply y × Safe G) × KemState G) => (r.1.1, r.1.2, r.2))).symm)
    rfl
  · intro y t n
    have e : ∀ l, (fixed (ans1 (both gF gR)) (((safeFed k).comp (kemGame k)).host y ((t.1, l), t.2))).map
        (fun r => (r.1, (safeLens G).proj r.2)) =
        ((lawWith (innerDist (kemGame k) gF gR) (popFeed Sixty (t.1.answer k true y) l) t.2).map
          fun r => (r.1.1, r.2, r.1.2)).map fun r => (r.1.1, ((r.1.2, r.2.1), r.2.2)) := by
      intro l
      refine (congrArg (PMF.map _) (comp_fixed (safeFed k) (kemGame k) gF gR y (t.1, l) t.2)).trans ?_
      show PMF.map (fun r : SecretCall.Reply y × (Safe G × List Sixty) × KemState G => (r.1, ((r.2.1.1, r.2.2), r.2.1.2)))
        (PMF.map (fun r : (SecretCall.Reply y × Safe G × List Sixty) × KemState G => (r.1.1, r.1.2, r.2))
          (lawWith (innerDist (kemGame k) gF gR) ((fun r : (SecretCall.Reply y × Safe G) × List Sixty => (r.1.1, r.1.2, r.2)) <$>
            popFeed Sixty (t.1.answer k true y) l) t.2)) = _
      refine (congrArg (fun z => PMF.map _ (PMF.map _ z)) (distWith_fmap _ _ _ _)).trans ?_
      refine ((congrArg (PMF.map _) (PMF.map_comp _ _ _)).trans (PMF.map_comp _ _ _)).trans (Eq.trans ?_ (PMF.map_comp
        (fun (r : ((SecretCall.Reply y × Safe G) × List Sixty) × KemState G) => (r.1.1, r.2, r.1.2)) _
        (fun (r : (SecretCall.Reply y × Safe G) × KemState G × List Sixty) => (r.1.1, ((r.1.2, r.2.1), r.2.2)))).symm)
      rfl
    refine (congrArg (PMF.bind (unifList Sixty n)) (funext e)).trans ?_
    refine ((PMF.map_bind _ _ _).symm).trans ?_
    refine (congrArg (PMF.map _) (fair_popFeed (T := Sixty) (innerDist (kemGame k) gF gR) (t.1.answer k true y) t.2 n)).trans ?_
    refine (PMF.map_bind _ _ _).trans ?_
    refine Eq.trans ?_ (map_bind_eq _ _ _).symm
    refine congrArg _ (funext fun r => ?_)
    exact PMF.map_comp _ _ _

variable (k : Kit G) (L : PlainRelay G α β) (out : β → D G (Bool × Win)) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool)
def gB (g : Tables) : (z : (beside k L out last).Z) → (beside k L out last).V z :=
  both (fun e => e.elim) (both (fun e => e.elim) (both (both (fun e => e.elim) (both (fun e => e.elim) fun z => g.ora z))
    (both (fun f => g.fn f) (fun e => e.elim))))
def lensB : Lens (beside k L out last).σ (besideOn k L out last).σ Sixty :=
  (((safeLens G).under (above k last).σ).under (approvalLayer k out).σ).under L.layer.σ
theorem fair_beside (g : Tables) :
    FairGame Sixty (beside k L out last) (besideOn k L out last) (gB k L out last g) (gB k L out last g) (lensB k L out last) :=
  fairGame_comp L.layer (fairGame_comp (approvalLayer k out) (fairGame_comp (above k last)
    (fair_safe k (fun f => g.fn f) (fun e => e.elim)) _) _) _
theorem step_core (g : Tables) (x : Move G) (t : (beside k L out last).σ) :
    (PMF.uniformOfFintype (Fin 3 → Sixty)).bind (fun u => (fixed (ans1 (gB k L out last g))
      ((besideOn k L out last).host x ((lensB k L out last).inj t (List.ofFn u)))).map
        fun r => (r.1, ((lensB k L out last).proj r.2).1)) =
      fixed (ans1 (gB k L out last g)) ((beside k L out last).host x t) := by
  have h1 := unif_bind_ofFn (T := Sixty) 3 (fun l => (fixed (ans1 (gB k L out last g))
    ((besideOn k L out last).host x ((lensB k L out last).inj t l))).map fun r => (r.1, ((lensB k L out last).proj r.2).1))
  have h2 := fairGame_mean (fair_beside k L out last g) x t 3
  exact h1.trans h2
end Refine.MoulinMajorityFull
