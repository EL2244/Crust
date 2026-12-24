import MoulinMajority.Proof.AllKeys.EndStep
open Common.Hop Moulin.Proof.Box Moulin.Proof.OneKey MoulinMajority.OnBytes
noncomputable section
namespace MoulinMajority.AllKeys.End
open Classical Finset Function Common Moulin.Proof MoulinMajority.IdealSigner
open Shared.Games
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Cover)
open Shared.Gauss (Key)
open Common (Game Layer Nothing)
open scoped ENNReal
variable (C : Box.Caps) (G : (z : Ora ⊕ Bytes) → OnBytes.Cells z)

def lastL (a : Box.Output) (s : LeftS) : Prog (Ora ⊕ Bytes) OnBytes.Cells Bool :=
  ((toKeys C).last a s.1 : Prog (Ask ⊕ Ora) (Two Ask.Reply Ora.Ans) Box.Output).serve
    (Hop.under Ora.Ans (reply C fun _ => .first)) s.2 >>= fun r => second (ending r.1 r.2)
def lastR (a : Box.Output) (t : RightS) : Prog (Empty ⊕ Ora) (Two Nothing Ora.Ans) Bool :=
  ((toBare C).last a t.1 : Prog (IdealSigner.Call ⊕ Empty) (Two IdealSigner.Call.Reply Nothing) Box.Output).serve
    (Hop.under Nothing (boxB C)) t.2 >>= fun r => second (verdict r.1 r.2)
def forgedL (o : Box.Output) (σ : Store) : P Bool := match o.forgery with
  | some (i, m, s) => match σ.1[i]? with
    | some k => apart (Chain.read σ.2) k.pk (musOf (σ.1.map Kept.tries)) m s
    | none => pure false
  | none => pure false
theorem ending_eq (o : Box.Output) (σ : Store) : ending o σ =
    forgedL o σ >>= fun b => pure (b || decide (∃ g ∈ o.guesses, ∃ k ∈ σ.1[g.1]?, Finds k.A k.T g.2)) := by
  obtain ⟨_ | ⟨i, m, s⟩, gs⟩ := o
  · rfl
  · rcases h : σ.1[i]? with _ | k
    · simp only [ending, forgedL, h]
    · simp only [ending, forgedL, h]
theorem lost_fin (a : Box.Output) (s : LeftS) (h : Lost s) : fixed G (lastL C a s) true = 0 := by
  obtain ⟨⟨l, js, fl⟩, ks, cov⟩ := s
  dsimp only [Lost] at h
  subst h
  change fixed G (second (ending ⟨none, []⟩ (ks, cov))) true = 0
  rw [fixed_second']
  exact PMF.pure_apply_of_ne _ _ (by simp)
theorem last_fin (a : Box.Output) (s : LeftS) (t : RightS) (h : Fits s t) :
    fixed G (lastL C a s) true ≤ fixed (rightOf G) (lastR C a t) true := by
  obtain ⟨⟨l, js, fl⟩, ks, cov⟩ := s
  obtain ⟨⟨ss, cov'⟩, l'⟩ := t
  obtain ⟨h1, h2, h3, hf⟩ := h
  dsimp only at h1 h2 h3 hf
  subst h1 h2 h3
  change fixed G (second (ending ⟨a.forgery.bind fun f => if f.1 ∈ js then some (js.idxOf f.1, f.2) else none,
    (a.guesses.filter (·.1 ∈ js)).map fun g => (js.idxOf g.1, g.2)⟩ (ks, cov))) true ≤
    fixed (rightOf G) (second (verdict a l)) true
  rw [fixed_second', fixed_second', fixed_verdict]
  rw [ending_eq, fixed_or]
  split_ifs with cL cR cR
  · exact le_rfl
  · exfalso
    obtain ⟨g, hg, k, hk, hfd⟩ := cL
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    obtain ⟨m0, j0⟩ := List.mem_filter.1 hg0
    have j0' : g0.1 ∈ js := of_decide_eq_true j0
    obtain ⟨κ, h0, x0, a1, b1, -, e1⟩ := hf.kept _ k hk
    obtain rfl : κ = g0.1 := Option.some.inj (a1.symm.trans (List.getElem?_idxOf j0'))
    exact cR ⟨g0, m0, h0, b1, (k.pk, k.T), e1.2.2.2, hfd⟩
  · exact PMF.coe_le_one ..
  · obtain ⟨_ | ⟨κ, m, σ⟩, gs⟩ := a
    · exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by simp)) zero_le
    dsimp only [forgedL]
    by_cases hj : κ ∈ js
    · simp only [Option.bind_some, hj, if_true]
      obtain ⟨k, hk⟩ : ∃ k, ks[js.idxOf κ]? = some k :=
        ⟨_, List.getElem?_eq_getElem (hf.klen ▸ List.idxOf_lt_length_of_mem hj)⟩
      obtain ⟨κ', h0, x0, a1, b1, -, e1⟩ := hf.kept _ k hk
      obtain rfl : κ' = κ := Option.some.inj (a1.symm.trans (List.getElem?_idxOf hj))
      have tb := hf.bare h0 (List.mem_of_getElem? b1)
      obtain ⟨c0, s0, r0, sh0, live0, t0⟩ := h0
      dsimp only at tb e1
      subst tb
      obtain rfl : live0 = some (k.pk, k.T) := e1.2.2.2
      simp only [hk, forged, b1]
      rw [← forges_via hashX, fixed_via' _ (fun y => G (.inr y)) (fun _ => rfl)]
      exact apart_le _ hf.cells k.pk m σ
    · simp only [Option.bind_some, hj, if_false]
      exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by simp)) zero_le
end MoulinMajority.AllKeys.End
