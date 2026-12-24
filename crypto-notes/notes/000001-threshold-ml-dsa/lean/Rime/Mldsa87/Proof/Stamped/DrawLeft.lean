import Rime.Mldsa87.Proof.Stamped.DrawBase
import Rime.Mldsa87.Proof.Stamped.DrawRight
open Common.Hop Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Share.Draw
open Classical Finset Shared.Games Shared.GamesRime Common
attribute [local irreducible] cells
variable {ρ : Row} {W : World ρ.n} {α β : Type} (g : Fix ρ W) (i : Fin ρ.n) (k : Fin ρ.n → Key) (T : Own ρ)
def tab : (x : Ask (Gs ρ W) (Pt ρ W)) → x.Reply Stamped.Point.Ans
  | .h x => g (.s x) | .f y => g (.f y) | .own u => (T (i, u)).getD (g (.own i u)) | .pair j u => pairAt g i k j u
def Sure : Z ρ W α → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask x f => (∀ u, x = .own u → (T (i, u)).isSome) ∧ Sure (f (tab g i k T x))
variable {g i k T}
theorem ev_sure {p : Z ρ W α} (h : Sure g i k T p) : ∀ K, ∃ K', ev g i k p (K, T) = .pure (eval (tab g i k T) p, K', T) := by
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
theorem sure_bind {p : Z ρ W α} {f : α → Z ρ W β} (h : Sure g i k T p) (h' : Sure g i k T (f (eval (tab g i k T) p))) :
    Sure g i k T (p >>= f) := by
  show Sure g i k T (p.bind f)
  induction p with
  | ret a => exact h'
  | draw p f ih => exact h.elim
  | ask x f ih => exact ⟨h.1, ih _ h.2 h'⟩
theorem sure_map {p : Z ρ W α} (f : α → β) (h : Sure g i k T p) : Sure g i k T (f <$> p) := sure_bind h trivial
theorem sure_each : ∀ {n : ℕ} {p : Fin n → Z ρ W α}, (∀ j, Sure g i k T (p j)) → Sure g i k T (each n p)
  | 0, _, _ => trivial
  | _ + 1, _, h => sure_bind (h 0) (sure_bind (sure_each fun j => h j.succ) trivial)
theorem sure_H (x : Pt ρ W) : Sure g i k T (Stamped.H x) := ⟨(fun _ e => nomatch e), trivial⟩
theorem sure_fips (y : Bytes) : Sure g i k T (fips y) := ⟨(fun _ e => nomatch e), trivial⟩
theorem sure_pair (j u) : Sure g i k T (call (Ask.pair j u)) := ⟨(fun _ e => nomatch e), trivial⟩
theorem sure_muOf (pk msg) : Sure g i k T (muOf fips pk msg) := sure_bind (sure_fips _) (sure_bind (sure_fips _) trivial)
theorem sure_pick (filt x) : Sure g i k T (pick fips filt x) :=
  sure_bind (sure_map _ (sure_fips _)) (sure_bind (sure_fips _) trivial)
theorem le_sure_bind {γ : Type} {p : Z ρ W α} {f : α → Z ρ W γ} {s : LS ρ W} {P : PMF β} {Post} {a : α}
    (h : Sure g i k s.2 p) (e : eval (tab g i k s.2) p = a)
    (h' : ∀ K', Calls.Apart K' → Grow s (K', s.2) → Le g i k (f a) (K', s.2) P Post) : Le g i k (p >>= f) s P Post := by
  obtain ⟨K', e'⟩ := ev_sure h s.1
  exact le_det (e ▸ e') fun x => h' K' x (ev_grow g i k p s _ (by rw [show s = (s.1, s.2) from rfl, e']; exact (PMF.mem_support_pure_iff _ _).2 rfl))
theorem le_sure_pure {p : Z ρ W α} {s : LS ρ W} {b : β} {Post} (h : Sure g i k s.2 p)
    (h' : ∀ K', Grow s (K', s.2) → Post (eval (tab g i k s.2) p) (K', s.2) b) : Le g i k p s (.pure b) Post := by
  rw [← bind_pure p]
  exact le_sure_bind h rfl fun K' _ gr => le_pure (h' K' gr)
theorem ev_H (x : Pt ρ W) (s : LS ρ W) (h : marked x := by rfl) :
    ev g i k (Stamped.H x) s = .pure (g (.s x), (x, mark x (g (.s x))) :: s.1, s.2) :=
  (ev_call g i k _ s).trans ((hostA_h g i k x s).trans (by rw [logs, if_pos h]))
theorem ev_own {u : Use} {s : LS ρ W} (h : s.2 (i, u) = none) :
    ev g i k (own u) s = u.law.map fun v => (v, s.1, Function.update s.2 (i, u) (some v)) :=
  (ev_call g i k _ s).trans (hostA_none g i k h)

theorem le_own {u : Use} {s : LS ρ W} (h : s.2 (i, u) = none) (φ : u.Ans → β) : Le g i k (own u) s (u.law.map φ)
    fun v s' b => b = φ v ∧ s' = (s.1, Function.update s.2 (i, u) (some v)) :=
  le_couple u.law _ φ (ev_own h) rfl fun _ _ => ⟨rfl, rfl⟩

variable (g) (g' : Tbl ρ W)
def mix : Tbl ρ W
  | .s x => g (.s x) | .f y => g (.f y) | .mk i j lab => maskOf (g (.pair i j (.mask (pairNumber (G := Gs ρ W) i j) lab)))
  | .tok n => g' (.tok n) | .pad gid i d => g' (.pad gid i d) | .dig n => g' (.dig n) | .mu n y => g' (.mu n y)
  | .ct n mu => g' (.ct n mu) | .digits n mu j => g' (.digits n mu j) | .offset n mu j => g' (.offset n mu j) | .gm h => g' (.gm h)
variable {g} {G : Group (Gs ρ W)} {ks : Key} {E : PieceSet (Gs ρ W) → Pair}
theorem eval_mu (msg) : eval (tab g i k T) (muOf fips G.pk msg) = muR (mix g g') G msg := by
  rw [muR, eval_muOf, eval_muOf]; rfl
theorem picks_sure (total : Wh ρ) (D mu : Dig) (d : Fin ρ.K → Digits ρ) :
    let p : Z ρ W _ := each ρ.K fun j => Stamped.H (.offset D mu j) >>= fun y =>
      pick fips ρ.filt (pointAt G.A ρ.hidden mu (aim G.A (partsOf total) j y (d j)))
    Sure g i k T p ∧ eval (tab g i k T) p = picksR (mix g g') G total D mu d :=
  ⟨sure_each fun _ => sure_bind (sure_H _) (sure_pick _ _), by simp only [eval_each, eval_bind, eval_pick]; rfl⟩
theorem pairNo_minmax (i j : Fin ρ.n) : pairNumber (G := Gs ρ W) (min i j) (max i j) = pairNumber (G := Gs ρ W) i j := by
  rcases le_total i j with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, pairNumber, pairNumber, min_comm, max_comm]
theorem mix_mk (j : Fin ρ.n) (lab) : mix g g' (.mk (min i j) (max i j) lab) =
    maskOf (g (.pair (min i j) (max i j) (.mask (pairNumber (G := Gs ρ W) i j) lab))) := by
  rw [← pairNo_minmax i j]; rfl
theorem sure_masks (S lab) : Sure g i k T (masks ⟨i, ks, E⟩ S lab) :=
  sure_bind (sure_each fun j => by split_ifs; exacts [sure_map _ (sure_pair _ _), trivial]) trivial
theorem eval_masks (S lab) :
    eval (tab g i k T) (masks ⟨i, ks, E⟩ S lab) = outer i k S lab + innerAt (mix g g') i S lab := by
  simp only [masks, eval_bind, eval_each, eval_pure, outer, innerAt, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j ∈ S.1.erase i
  · have ne := (mem_erase.1 h).1
    by_cases c : j ∈ W.C <;>
      simp only [h, c, ne, if_true, eval_map, eval_call, tab, pairAt, mix_mk, ne_eq, not_false_eq_true, and_self,
        not_true_eq_false, and_false, if_false] <;> split_ifs <;> simp
  · simp only [h, if_false, false_and, eval_pure]; split_ifs <;> simp
theorem le_offer (s : LS ρ W) : Le g i k Stamped.offer s (offerR (mix g g'))
    fun u s' u' => u = u' ∧ ∃ r, s' = ((.handle r, u) :: s.1, s.2) :=
  le_couple (unif Seed) (fun r => (g (.s (.handle r)), (.handle r, g (.s (.handle r))) :: s.1, s.2)) _
    (by rw [Stamped.offer, ev_bind, ev_sample, PMF.bind_map]; exact congrArg _ (funext fun r => ev_H _ _)) rfl
    fun r _ => ⟨rfl, r, rfl⟩
end Rime.Mldsa87.Share.Draw
