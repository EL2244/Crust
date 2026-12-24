import Rime.Mldsa87.Masked.Proof.Sessions.DrawFit
import Rime.Mldsa87.Masked.Proof.Sessions.DrawRight
open Common.Hop Rime.Mldsa87.MaskedForm.Masked
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Share.Draw
open Classical Finset Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.MaskedForm.Masked (Wraps)
variable {ρ : Row} {W : World ρ.n} {α β : Type} (g : Fix ρ W) (i : Fin ρ.n) (k : Fin ρ.n → Key) (T : Own ρ)
def tab : (x : Ask (Gs ρ W) (Pt ρ W)) → x.Reply Masked.Point.Ans
  | .h x => g (.s x) | .f y => g (.f y) | .own u => (T (i, u)).getD (g (.own i u)) | .pair j u => pairAt g i k j u
def Sure : Masked.Z ρ W α → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask x f => (∀ u, x = .own u → (T (i, u)).isSome) ∧ Sure (f (tab g i k T x))
variable {g i k T}
theorem ev_sure {p : Masked.Z ρ W α} (h : Sure g i k T p) : ∀ K, ∃ K', ev g i k p (K, T) = .pure (eval (tab g i k T) p, K', T) := by
  induction p with
  | ret a => exact fun K => ⟨K, rfl⟩
  | draw p f ih => exact h.elim
  | ask x f ih =>
    intro K
    have : ∃ K₁, hostA g i k x (K, T) = .pure (tab g i k T x, K₁, T) := by
      cases x with
      | h x => exact ⟨_, hostA_h g i k x _⟩
      | f y => exact ⟨_, hostA_f g i k y _⟩
      | pair j u => exact ⟨_, hostA_pair g i k j u _⟩
      | own u =>
        obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (h.1 u rfl)
        exact ⟨K, by rw [hostA_some g i k (s := (K, T)) e, tab, e]; rfl⟩
    obtain ⟨K₁, e⟩ := this
    obtain ⟨K', e'⟩ := ih _ h.2 K₁
    exact ⟨K', by rw [ev, lawWith, e, PMF.pure_bind]; exact e'⟩
theorem sure_pure (a : α) : Sure g i k T (pure a) := trivial
theorem sure_bind {p : Masked.Z ρ W α} {f : α → Masked.Z ρ W β} (h : Sure g i k T p) (h' : Sure g i k T (f (eval (tab g i k T) p))) :
    Sure g i k T (p >>= f) := by
  show Sure g i k T (p.bind f)
  induction p with
  | ret a => exact h'
  | draw p f ih => exact h.elim
  | ask x f ih => exact ⟨h.1, ih _ h.2 h'⟩
theorem sure_map {p : Masked.Z ρ W α} (f : α → β) (h : Sure g i k T p) : Sure g i k T (f <$> p) := sure_bind h trivial
theorem sure_each : ∀ {n : ℕ} {p : Fin n → Masked.Z ρ W α}, (∀ j, Sure g i k T (p j)) → Sure g i k T (each n p)
  | 0, _, _ => trivial
  | _ + 1, _, h => sure_bind (h 0) (sure_bind (sure_each fun j => h j.succ) trivial)
theorem sure_H (x : Pt ρ W) : Sure g i k T (Masked.H x) := ⟨(fun _ e => nomatch e), trivial⟩
theorem sure_fips (y : Bytes) : Sure g i k T (Masked.fips y) := ⟨(fun _ e => nomatch e), trivial⟩
theorem sure_pair (j u) : Sure g i k T (call (Ask.pair j u)) := ⟨(fun _ e => nomatch e), trivial⟩
theorem sure_own {u : Use} (h : (T (i, u)).isSome) : Sure g i k T (Masked.own u) := ⟨fun _ e => by cases e; exact h, trivial⟩
theorem sure_digest (pk msg) : Sure g i k T (digest Masked.fips pk msg) := sure_bind (sure_fips _) (sure_bind (sure_fips _) trivial)
theorem sure_steer (A t hidden mu w) : Sure g i k T (steer Masked.fips A t hidden mu w) := by
  unfold steer
  exact sure_bind (sure_each fun _ => sure_map _ (sure_fips _)) (sure_bind (sure_each fun _ => sure_map _ (sure_fips _)) (sure_pure _))
theorem sure_picks (G : Group (Gs ρ W)) (c : Session ρ W) (pad) : Sure g i k T (Masked.picks G Masked.fips c pad) :=
  sure_each fun _ => sure_steer ..
theorem le_sure_bind {γ : Type} {p : Masked.Z ρ W α} {f : α → Masked.Z ρ W γ} {s : LS ρ W} {P : PMF β} {Post} {a : α}
    (h : Sure g i k s.2 p) (e : eval (tab g i k s.2) p = a)
    (h' : ∀ K', Calls.Apart K' → Grow s (K', s.2) → Le g i k (f a) (K', s.2) P Post) : Le g i k (p >>= f) s P Post := by
  obtain ⟨K', e'⟩ := ev_sure h s.1
  exact le_det (e ▸ e') fun x => h' K' x (ev_grow g i k p s _ (by rw [show s = (s.1, s.2) from rfl, e']; exact (PMF.mem_support_pure_iff _ _).2 rfl))
theorem ev_H (x : Pt ρ W) (s : LS ρ W) : ev g i k (Masked.H x) s = .pure (g (.s x), (x, mark x (g (.s x))) :: s.1, s.2) :=
  (ev_call g i k _ s).trans (hostA_h g i k x s)
theorem ev_own {u : Use} {s : LS ρ W} (h : s.2 (i, u) = none) :
    ev g i k (Masked.own u) s = u.law.map fun v => (v, s.1, Function.update s.2 (i, u) (some v)) :=
  (ev_call g i k _ s).trans (hostA_none g i k h)

variable (g) (g' : Table ρ W)
def mix : Table ρ W
  | .s x => g (.s x) | .f y => g (.f y) | .mk i j lab => maskOf (g (.pair i j (.mask (pairNumber (G := Gs ρ W) i j) lab)))
  | .tok n => g' (.tok n) | .pad gid i d => g' (.pad gid i d)
variable {g} {G : Group (Gs ρ W)} {ks : Key} {E : PieceSet (Gs ρ W) → Pair}
theorem eval_mu (msg) : eval (tab g i k T) (digest Masked.fips G.pk msg) = muR (mix g g') G msg := by
  rw [muR, eval_digest, eval_digest]; rfl
theorem eval_picks' (c : Session ρ W) (sd) : eval (tab g i k T) (Masked.picks G Masked.fips c (∑ j, (padsR (mix g g') G c sd j).2)) =
    picksR (mix g g') G c sd := by
  rw [picksR, eval_picks, eval_picks]; rfl
theorem pairNo_minmax (i j : Fin ρ.n) : pairNumber (G := Gs ρ W) (min i j) (max i j) = pairNumber (G := Gs ρ W) i j := by
  rcases le_total i j with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, pairNumber, pairNumber, min_comm, max_comm]
theorem mix_mk (j : Fin ρ.n) (lab) : mix g g' (.mk (min i j) (max i j) lab) =
    maskOf (g (.pair (min i j) (max i j) (.mask (pairNumber (G := Gs ρ W) i j) lab))) := by
  rw [← pairNo_minmax i j]; rfl
theorem sure_masks (S lab) : Sure g i k T (Masked.masks ⟨i, ks, E⟩ S lab) :=
  sure_bind (sure_each fun j => by split_ifs; exacts [sure_map _ (sure_pair _ _), trivial]) trivial
theorem eval_masks (S lab) :
    eval (tab g i k T) (Masked.masks ⟨i, ks, E⟩ S lab) = outer i k S lab + innerAt (mix g g') i S lab := by
  simp only [Masked.masks, eval_bind, eval_each, eval_pure, outer, innerAt, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j ∈ S.1.erase i
  · have ne := (mem_erase.1 h).1
    by_cases c : j ∈ W.C <;>
      simp only [h, c, ne, if_true, eval_map, eval_call, tab, pairAt, mix_mk, ne_eq, not_false_eq_true, and_self,
        not_true_eq_false, and_false, if_false] <;> split_ifs <;> simp
  · simp only [h, if_false, false_and, eval_pure]; split_ifs <;> simp
def valuesOf (G : Group (Gs ρ W)) (i : Fin ρ.n) (u : Dig) (salt : Key) (a : Tok ρ) : Masked.Values ρ :=
  ⟨tauAt g G i u salt, fun j => some (a.x j), a.sd, a.cm, (g (.s (.commit G.gid i a.sd))).2⟩
theorem values_sure {u salt a} (h : Holds g G T i u salt a) : Sure g i k T (Masked.values G ⟨i, ks, E⟩ u salt) ∧
    eval (tab g i k T) (Masked.values G ⟨i, ks, E⟩ u salt) = valuesOf (g := g) G i u salt a := by
  have sd : tab g i k T (.own (.abort (tauAt g G i u salt))) = a.sd := by rw [tab, h.2.1]; rfl
  constructor
  · refine sure_bind (sure_H _) (sure_bind (sure_each fun j => sure_bind (sure_H _) (sure_map _ (sure_own ?_)))
      (sure_bind (sure_own (Option.isSome_iff_exists.2 ⟨_, h.2.1⟩)) (sure_bind (sure_H _) trivial)))
    obtain ⟨X, e, -⟩ := h.1 j; exact Option.isSome_iff_exists.2 ⟨X, e⟩
  · simp only [Masked.values, Masked.H, Masked.own, eval_bind, eval_each, eval_map, eval_call, eval_pure, valuesOf]
    rw [Masked.Values.mk.injEq]
    refine ⟨rfl, ?_, sd, ?_, ?_⟩
    · funext j
      obtain ⟨X, e, e'⟩ := h.1 j
      rw [← e']; exact congrArg _ (show (T (i, .nonce (g (.s (.nonce (tauAt g G i u salt) j))))).getD _ = X by rw [e]; rfl)
    · rw [h.2.2]; exact congrArg (fun d => (g (.s (.commit G.gid i d))).1) sd
    · exact congrArg (fun d => (g (.s (.commit G.gid i d))).2) sd
theorem le_offer (s : LS ρ W) : Le g i k Masked.offer s (offerR (mix g g'))
    fun u s' u' => u = u' ∧ ∃ r, s' = ((.handle r, u) :: s.1, s.2) :=
  le_couple (unif Seed) (fun r => (g (.s (.handle r)), (.handle r, g (.s (.handle r))) :: s.1, s.2)) _
    (by rw [Masked.offer, ev_bind, ev_sample, PMF.bind_map]; exact congrArg _ (funext fun r => ev_H _ _)) rfl
    fun r _ => ⟨rfl, r, rfl⟩
end Rime.Mldsa87.MaskedForm.Share.Draw
