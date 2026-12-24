import DealtWrap.Proof.Run
import Gyre.Online.Proof.Top
import Common.Tools.Calls
/-! # The run with every query simulated is the reduction's run inside the stock game -/
noncomputable section
namespace DealtWrap.Form
open Classical
open Finset hiding image
open Common hiding law
open Gyre.Online (Log Key Closed law_ret law_pure law_draw law_bind law_bind' law_map law_sample wins valid muOf embed serve_embed
  Asking signing wins_mono overKeys law_matrix law_sample_mean)
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal
variable {F : Form}

/-- A simulation with no key: a coin that says whether to ask the signer, what Sign shows after the answer, and Spoil. -/
structure Sim (F : Form) where
  coin : Bytes → Closed Prop
  after : F.Kind → Bytes → Option Sig → Closed F.Shown
  spoil : F.Kind → Closed (F.Early × (F.Named → F.Late))
/-- Written answers follow the simulation, beside a signer. -/
def Sim.Follows {Q : Type} {R : Q → Type} (S : F.Sim) (signer : Bytes → Prog Q R (Option Sig)) (ans : F.Answers Q R) : Prop :=
  (∀ j k m mu, ans.sign j k m mu = embed (S.coin mu) >>= fun a => (if a then signer m else pure none) >>= fun σ =>
    (·, σ) <$> embed (S.after k mu σ)) ∧ ∀ j k, ans.spoil j k = embed (S.spoil k)
theorem embed_self {α : Type} (p : Closed α) : (embed p : Closed α) = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x => exact x.elim

theorem val_le {H : Bytes → Out} {pk : PK} {strong : Bool} (S : F.Sim) (signer : Bytes → Closed (Option Sig))
    {own : F.Answers Empty fun _ => Unit} (ho : S.Follows signer own)
    {ans : F.Answers (Empty ⊕ Bytes) (Two (fun _ : Empty => Unit) fun _ => Option Sig)}
    (ha : S.Follows (fun m => call (R := Two (fun _ : Empty => Unit) fun _ => Option Sig) (Sum.inr m)) ans) (up)
    (p : F.Run) (st st' : F.State) (log' : Log) (sub : log' ⊆ st.log) (hh : st'.held = st.held) :
    val (own.law H pk) (wins H pk strong) p st ≤
      mean (law ((p.serve (F.host up (fun x => pure (H x)) pk ans) st').serve (signing signer) log'))
        fun r => wins H pk strong r.1.1 r.2 := by
  induction p generalizing st st' log' with
  | ret o => exact (wins_mono sub).trans_eq (by rw [Prog.serve, Prog.serve, law_ret, mean_pure])
  | draw p k ih =>
    rw [val, Prog.serve, Prog.serve, law_draw, mean_bind]
    exact mean_mono _ fun b _ => ih b _ _ _ sub hh
  | ask x k ih =>
    rcases x with y | (⟨kd, m⟩ | kd | ⟨i, c⟩)
    · exact y.elim
    · have e : F.host up (fun x => pure (H x)) pk ans (.inr (.sign kd m)) st' =
          ans.sign st'.count kd m (muOf H pk m) >>= fun r => pure (r.1, ⟨(m, r.2) :: st'.log, st'.held⟩) := rfl
      rw [val, Prog.serve, Law.serve_bind, law_bind', mean_bind, e, ha.1]
      simp only [Answers.law, ho.1, embed_self, serve_map, serve_seq, serve_embed, serve_pure, law_map, law_bind, law_pure,
        mean_map, mean_bind, mean_pure]
      refine mean_mono _ fun a _ => ?_
      split_ifs
      · simp only [serve_call, signing, law_map, mean_map]
        exact mean_mono _ fun s _ => mean_mono _ fun x _ => ih x _ _ _ (List.cons_subset_cons _ sub) hh
      · simp only [serve_pure, law_pure, mean_pure]
        exact mean_mono _ fun x _ => ih x _ _ _ (List.subset_cons_of_subset _ sub) hh
    · have e : F.host up (fun x => pure (H x)) pk ans (.inr (.spoil kd)) st' =
          ans.spoil st'.count kd >>= fun r => pure (r.1, ⟨st'.log, st'.held ++ [some r.2]⟩) := rfl
      rw [val, Prog.serve, Law.serve_bind, law_bind', mean_bind, e, ha.2]
      simp only [Answers.law, ho.2, embed_self, serve_seq, serve_embed, serve_pure, law_map, law_bind, law_pure,
        mean_map, mean_bind, mean_pure]
      exact mean_mono _ fun x _ => ih x.1 _ _ _ sub (by rw [hh])
    · refine (ih _ ⟨st.log, st.held.set i none⟩ ⟨st'.log, st'.held.set i none⟩ log' sub (by rw [hh])).trans_eq ?_
      rw [← hh]; rfl

variable (H : Bytes → Out) (expandA : Rho → Mat) (strong : Bool) (L : ℕ) (B : F.Forger (.plain H expandA))
  (ans : (Bytes → LowerBounds.Exact.Asker (.plain H expandA) Out) → Key → (Bytes → LowerBounds.Exact.Asker (.plain H expandA) (Option Sig)) →
    F.Answers ((World.plain H expandA).Q ⊕ Bytes) (Two (World.plain H expandA).R fun _ => Option Sig))
/-- The chance of a win in the stock game, for one seed and key. -/
def stockAt (a : Rho × Mat) (s : Pair) : ℝ≥0∞ :=
  mean (law ((F.toStock (.plain H expandA) L B ans (a, image a.2 s)).serve
    (((World.plain H expandA).mldsa true Stock.key L 55).oracle (a, s)) [])) fun r =>
    wins H (.of a (image a.2 s)) strong r.1 r.2

theorem stockAt_le_one (a s) : stockAt H expandA strong L B ans a s ≤ 1 :=
  mean_le_one _ fun _ => Gyre.Online.wins_le_one ..

theorem stock_eq : (if strong then (World.plain H expandA).suf65 true L (F.toStock _ L B ans)
    else (World.plain H expandA).euf65 true L (F.toStock _ L B ans)) =
    (overKeys expandA (stockAt H expandA strong L B ans)).toReal := by
  cases strong <;>
  · refine congrArg ENNReal.toReal ?_
    refine (mean_ind_true _).symm.trans ((congrArg (fun z => mean (law z) ind) (Law.bind_assoc ..)).trans ?_)
    refine (law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_))
    refine (law_sample_mean _ _ _).trans (congrArg _ (funext fun s => ?_))
    refine (congrArg (mean · ind) (law_bind' ((F.toStock (.plain H expandA) L B ans ((rho, expandA rho), image (expandA rho) s)).serve
      (((World.plain H expandA).mldsa true Stock.key L 55).oracle ((rho, expandA rho), s)) []) _)).trans
      ((mean_bind _ _ _).trans (congrArg _ (funext fun r => ?_)))
    refine (congrArg (mean · ind) (law_bind' (accepts (fixedHash H) 55 _ r.1.1 r.1.2) _)).trans ?_
    dsimp only [wins, valid]
    rw [mean_bind, ← mean_ind_true, ← mean_mul_const]
    exact congrArg _ (funext fun b => by rw [← ind_and]; exact (congrArg (mean · ind) (law_ret _)).trans (mean_pure _ _))

theorem inside (a : Rho × Mat) (s : Pair) (S : F.Sim) {own : F.Answers Empty fun _ => Unit}
    (ho : S.Follows (Stock.sign (fixedHash H) 55 L a s) own)
    (ha : S.Follows (fun m => call (R := Two (fun _ : Empty => Unit) fun _ => Option Sig) (Sum.inr m))
      (ans (fun x => pure (H x)) (a, image a.2 s) fun m => call (R := Two (fun _ : Empty => Unit) fun _ => Option Sig) (Sum.inr m))) :
    val (own.law H (.of a (image a.2 s))) (wins H (.of a (image a.2 s)) strong) (B (a, image a.2 s)) ⟨[], []⟩ ≤
      stockAt H expandA strong L B ans a s := by
  have e : ((World.plain H expandA).mldsa true Stock.key L 55).oracle (a, s) = signing (Stock.sign (fixedHash H) 55 L a s) := by
    funext x log
    rcases x with y | m
    · exact y.elim
    · rfl
  unfold stockAt
  rw [e]
  refine (val_le S _ ho ha (fun y => call (R := Two (fun _ : Empty => Unit) fun _ => Option Sig) (Sum.inl y)) _ _ ⟨[], []⟩ []
    (List.Subset.refl _) rfl).trans_eq ?_
  refine Eq.symm ((congrArg (fun z => mean (law z) _) (serve_map ..)).trans ?_)
  rw [law_map, mean_map]
  rfl

/-- The reduction asks for one signature at most on Sign, and for none on Spoil, if its answers do. -/
theorem asks_of (W : World) (L n : ℕ) (B : F.Forger W) (ans) (pk : Key)
    (hB : (B pk).Calls (Sum.elim (fun _ => false) Ask.signs) n)
    (h : ∀ hash signer, (∀ x, (hash x).Calls Sum.isRight 0) → (∀ m, (signer m).Calls Sum.isRight 1) →
      (∀ j k m mu, ((ans hash pk signer).sign j k m mu).Calls Sum.isRight 1) ∧
        ∀ j k, ((ans hash pk signer).spoil j k).Calls Sum.isRight 0) :
    (F.toStock W L B ans pk).Calls Sum.isRight n := by
  have hh (x : Bytes) : (LowerBounds.Exact.up W (W.hash x)).Calls Sum.isRight 0 := by
    exact Prog.Calls.via (Q' := W.Q ⊕ Bytes) (o := fun _ => false) (k := 0) (m := 0)
      (fun y => Prog.Calls.call_zero rfl _) (Prog.Calls.none (W.hash x) 0)
  obtain ⟨h1, h2⟩ := h _ (fun m => call (R := Two W.R fun _ => Option Sig) (Sum.inr m)) hh fun m => Prog.Calls.call_one _
  refine Prog.Calls.map ?_
  rw [← one_mul n]
  refine Prog.Calls.serve (k := 1) ?_ hB _
  rintro (y | (⟨kd, m⟩ | kd | ⟨i, c⟩)) st
  · exact Prog.Calls.map (Prog.Calls.call_zero rfl _)
  · exact Prog.Calls.bind (a := 0) (b := 1) (Prog.Calls.digest (k := 0) hh _ m) fun mu =>
      Prog.Calls.bind (a := 1) (b := 0) (h1 _ _ _ _) fun _ => trivial
  · exact Prog.Calls.bind (a := 0) (b := 0) (h2 _ _) fun _ => trivial
  · trivial
end DealtWrap.Form
