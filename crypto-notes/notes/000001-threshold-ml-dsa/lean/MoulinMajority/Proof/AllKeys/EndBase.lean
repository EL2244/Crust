import Moulin.Proof.Chain.EndAll
import MoulinMajority.Proof.AllKeys.Plan
open Common.Hop MoulinMajority.IdealSigner MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.AllKeys.End
open Classical Finset Function Common Moulin.Proof MoulinMajority.IdealSigner
open Shared.Games
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Cover)
open Shared.Gauss (Key)
open Common (Game Layer Nothing)
open scoped ENNReal
open Shared.Gauss.Core (muOf highOf eval_verify noDraw_verify length_muOf pure_le)
open Common (length_take48 length_take64)
variable {γ : Type}

theorem sum_set (f : γ → ℕ) (l : List γ) (i : ℕ) (a : γ) (h : i < l.length) :
    ((l.set i a).map f).sum + f l[i] = (l.map f).sum + f a := by
  induction l generalizing i with
  | nil => simp at h
  | cons b l ih =>
    rcases i with _ | i
    · simp; omega
    · simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      have := ih i (by simpa using h); omega
theorem sum_erase (f : γ → ℕ) (l : List γ) (i : ℕ) (h : i < l.length) :
    ((l.eraseIdx i).map f).sum + f l[i] = (l.map f).sum := by
  induction l generalizing i with
  | nil => simp at h
  | cons b l ih =>
    rcases i with _ | i
    · simp; omega
    · simp only [List.eraseIdx_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      have := ih i (by simpa using h); omega

def roomAt (C : Caps) (b m : ℕ) : IdealSigner.Use → Prop | .block .. => b < C.blocks | .commit .. => m < C.opens | _ => True
theorem room_eq (C : Caps) (l : List Attempts) (u : IdealSigner.Use) :
    Room C l u = roomAt C (l.map (·.blocks.length)).sum (l.map (·.mus.length)).sum u := by cases u <;> rfl
theorem simulate_less (C C' : Caps) (b m : ℕ) (hb : C'.blocks = C.blocks - b) (hm : C'.opens = C.opens - m) (r : Row)
    (pk : PK) (T : Vec 6 Fq) (u : IdealSigner.Use) (t : Attempts) (set : Cover) :
    simulate C' r pk T u (t, set) = if roomAt C (b + t.blocks.length) (m + t.mus.length) u then
      simulate C r pk T u (t, set) else pure none := by
  by_cases h : roomAt C (b + t.blocks.length) (m + t.mus.length) u
  · rw [if_pos h]
    cases u with
    | block no a =>
      simp only [roomAt] at h
      simp only [simulate, hb]
      congr 1; exact propext ⟨fun x => ⟨x.1, by omega⟩, fun x => ⟨x.1, by omega⟩⟩
    | commit no i msg W =>
      simp only [roomAt] at h
      simp only [simulate, hm]
      split
      · congr 1; exact propext ⟨fun _ => by omega, fun _ => by omega⟩
      · rfl
    | test no i c => rfl
    | release no i => rfl
  · rw [if_neg h]
    cases u with
    | block no a =>
      simp only [roomAt] at h
      simp only [simulate, hb]
      split_ifs with h' <;> first | rfl | omega
    | commit no i msg W =>
      simp only [roomAt] at h
      simp only [simulate, hm]
      split
      · split_ifs with h' <;> first | rfl | omega
      · rfl
    | test no i c => exact (h trivial).elim
    | release no i => exact (h trivial).elim

theorem length_w1 (w : Vec 6 (ZMod 16)) : (w1Encode w).length = 768 := by
  simp only [w1Encode_form, bitPack, List.length_ofFn]
theorem length_pk (k : PK) : k.encode.length = 1952 := by
  simp only [PK.encode_form, bitPack, List.length_append, List.length_ofFn]
def Written (cov : Cover) (mus : List Bytes) : Prop := ∀ y, cov y ≠ none → ∃ mu ∈ mus, mu.length = 64 ∧ ∃ w, y = mu ++ w1Encode w
variable (g : Bytes → Out)
theorem apart_le {cov : Cover} {mus : List Bytes} (hc : Written cov mus) (pk : PK) (m : Bytes) (σ : Sig) :
    fixed g (apart (Chain.read cov) pk mus m σ) true ≤ fixed g (forges (call : Bytes → P Out) pk [] m σ) true := by
  refine (congrArg (· true) (fixed_eval g ?a)).trans_le (le_of_le_of_eq ?_ (congrArg (· true) (fixed_eval g ?b)).symm)
  case a => exact noDraw_bind (noDraw_verify (Chain.noDraw_read _) _ _ _) fun _ =>
    noDraw_bind (Chain.noDraw_digest ..) fun _ => noDraw_bind (noDraw_map _ (Chain.noDraw_read _ _)) fun _ => trivial
  case b => exact noDraw_bind (noDraw_verify (fun _ => noDraw_call _) _ _ _) fun _ =>
    noDraw_bind (noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial) fun _ => trivial
  refine pure_le fun h => ?_
  have rd (y : Bytes) (hy : ∀ mu ∈ mus, mu.length = 64 → ∀ w, y ≠ mu ++ w1Encode w) : Hop.eval g (Chain.read cov y) = g y :=
    Chain.eval_read g (by by_contra c; obtain ⟨mu, a, l, w, e⟩ := hc y c; exact hy mu a l w e)
  have e0 : Hop.eval g (Chain.read cov pk.encode) = g pk.encode := rd _ fun mu _ l w e => by
    have := congrArg List.length e; rw [length_pk, List.length_append, l, length_w1] at this; omega
  simp only [apart, forges, eval_bind, eval_pure, eval_map, decide_eq_true_eq, List.not_mem_nil, not_false_eq_true,
    and_true, e0] at h ⊢
  obtain ⟨ok, hmu, htr⟩ := h
  have e1 : Hop.eval g (Chain.read cov (take 64 (g pk.encode) ++ m)) = g (take 64 (g pk.encode) ++ m) := rd _ fun mu a l w e =>
    htr ((List.append_inj e ((length_take64 _).trans l.symm)).1 ▸ a)
  have dig : Hop.eval g (digest (Chain.read cov) pk m) = muOf (fun x => Hop.eval g (Chain.read cov x)) pk m := by
    simp only [digest, eval_bind, eval_pure]; rfl
  rw [eval_verify] at ok ⊢
  simp only [eval_call] at ok ⊢
  have mu1 : muOf (fun x => Hop.eval g (Chain.read cov x)) pk m = muOf g pk m := by simp only [muOf, e0, e1]
  have ct : Hop.eval g (Chain.read cov σ.ct) = g σ.ct := rd _ fun mu _ l w e => by
    have := (congrArg List.length ok.2).trans (length_take48 _)
    rw [e, List.length_append, l] at this; omega
  have hi : highOf (fun x => Hop.eval g (Chain.read cov x)) pk σ = highOf g pk σ := by unfold highOf; beta_reduce; rw [ct]
  rw [mu1, hi] at ok
  rw [dig, mu1] at hmu
  rw [rd _ fun mu a l w e => hmu ((List.append_inj e ((length_muOf _ _ _).trans l.symm)).1 ▸ a)] at ok
  exact ok
end MoulinMajority.AllKeys.End
