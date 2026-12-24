import Sylvanite.Spec.Tokens.Whole
import Sylvanite.Proof.Impl.Tokens.View
import Sylvanite.Proof.Math.Tokens.Bis
import Sylvanite.Proof.Math.Tokens.Records
import Sylvanite.Proof.Math.Oracle.Eager
/-! Many MAC keys reduce to one. -/
open ENNReal
namespace Sylvanite.Tok.Whole
open Final Final.Model
variable {Q : Type} {R : Q → Type} {α β ι : Type} {M : Model Q R} (mac : Bytes → Bytes → Comp Q R Bytes)
  [DecidableEq ι]

def holders (keys : Keys ι) (q : ι × MacQ) (s : ι → Sealed) : Comp Q R (Many ι q × (ι → Sealed)) :=
  (fun o => (o.1, Function.update s q.1 o.2)) <$> holder mac (List.ofFn (keys q.1)) q.2 (s q.1)

theorem always_of_bis {Φ : α → β → Prop} {c : Comp Q R α} {c' P} (h : Bis Φ c c') (hp : c'.Always P) :
    c.Always fun a => ∃ b, Φ a b ∧ P b := by
  induction h with
  | pure h => exact ⟨_, h, hp⟩
  | query q _ ih => exact fun r => ih r (hp r)
  | sample p _ ih => exact fun r => ih r (hp r)

theorem bis_single (keys : Keys ι) (j k) (B : M.Adv (ι × MacQ) (Many ι) α) (s : ι → Sealed) :
    Bis (fun o o' => o.2 = o'.2 j)
      (serve (holder mac (List.ofFn k)) (wrap (fun q (u : Unit) => (·, u) <$>
        if q.1 = j then call (RG := MacQ.Ans) q.2 else keyed mac (List.ofFn (keys q.1)) q.2) B ()) (s j))
      (serve (holders mac (Function.update keys j k)) B s) := by
  induction B generalizing s with
  | pure a => exact .pure rfl
  | sample p f ih => exact .sample p fun r => ih r s
  | query q f ih =>
    rcases q with q | ⟨i, m⟩
    · exact .query q fun r => ih r s
    · change Bis _ (serve _ (wrap _ (call (RG := Many ι) (i, m) >>= f) _) _) (serve _ (call (RG := Many ι) (i, m) >>= f) _)
      simp only [wrap_bind, serve_bind, wrap_call, serve_call, holders, serve_map, hon_map, bind_map_left]
      split
      · subst i
        simp only [serve_call, Function.update_self]
        refine .same _ fun o => ?_
        simpa using ih o.1 (Function.update s j o.2)
      · rename_i ne
        rw [Function.update_of_ne ne]
        have h := fun x v => ih x (Function.update s i v)
        simp only [Function.update_of_ne (Ne.symm ne)] at h
        cases m <;> simp only [keyed, holder, serve_map, serve_alone, hon_map, bind_map_left, Functor.map_map] <;>
          exact .same _ fun o => h _ _

variable [Fintype ι]

theorem keys_update (j : ι) : ((PMF.uniformOfFintype (Fin 32 → Byte)).bind fun k =>
    (PMF.uniformOfFintype (Keys ι)).map (Function.update · j k)) = PMF.uniformOfFintype (Keys ι) := by
  have := piPMF_update (R := fun _ : ι => Fin 32 → Byte) (fun _ => PMF.uniformOfFintype _) j
  rwa [Privacy.piPMF_uniform] at this

theorem many_le (B : M.Adv (ι × MacQ) (Many ι) α) :
    Pr ((PMF.uniformOfFintype (Keys ι)).bind fun keys => M.run (serve (holders mac keys) B fun _ => {}))
      (fun o => ∃ j, (o.2 j).forged = true) ≤ ∑ j, macAdv mac (single mac j B) := by
  have e : ∀ j, macAdv mac (single mac j B) = Pr ((PMF.uniformOfFintype (Keys ι)).bind fun keys =>
      M.run (serve (holders mac keys) B fun _ => {})) fun o => (o.2 j).forged = true := fun j => by
    rw [← keys_update j, PMF.bind_bind, macAdv, withMac, pr_bind_ex, pr_bind_ex]
    refine ex_congr _ fun k _ => ?_
    simp only [single, serve_bind, serve_coin, bind_map_left, run_coin_bind, PMF.bind_map, pr_bind_ex, serve_map]
    refine ex_congr _ fun keys _ => ?_
    have := ((bis_single mac keys j k B fun _ => {}).map (f := fun o => o.2.forged) (g := fun o => (o.2 j).forged)
      (Ψ := Eq) fun _ _ e => by rw [e]).eq
    have := congrArg (fun c => Pr (M.run c) (· = true)) this
    simpa only [run_map', Privacy.Pr_map, Function.comp_def] using this
  simp only [e]
  generalize PMF.bind _ _ = p
  rw [show (fun o : α × (ι → Sealed) => ∃ j, (o.2 j).forged = true) = fun o => ∃ j ∈ Finset.univ, (o.2 j).forged = true by simp]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [Pr]
  | insert a s h ih =>
    rw [Finset.sum_insert h]
    simp only [Finset.mem_insert, exists_eq_or_imp]
    exact (Privacy.Pr_or _ _ _).trans (add_le_add le_rfl ih)

end Sylvanite.Tok.Whole
