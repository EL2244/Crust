import Rime.Mldsa87.Proof.Game.Plan
import Rime.Mldsa87.Proof.Game.SessBase
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Sess
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Masked
open Function (update update_self update_of_ne update_eq_self)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {O : Type} {Rep : O → Type} (g : Table ρ W)

section
variable {Q α β τ : Type} {R : Q → Type} (h : (x : Q) → τ → PMF (R x × τ))
theorem lawWith_bind (p : Prog Q R β) (f : β → Prog Q R α) (t : τ) :
    lawWith h (p >>= f) t = (lawWith h p t).bind fun r => lawWith h (f r.1) r.2 := by
  show lawWith h (p.bind f) t = _
  induction p generalizing t with
  | ret a => exact (PMF.pure_bind (a, t) fun r => lawWith h (f r.1) r.2).symm
  | draw p k ih => exact (congrArg p.bind (funext fun b => ih b t)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact (congrArg (h x t).bind (funext fun r => ih r.1 r.2)).trans (PMF.bind_bind ..).symm
theorem mean_bind (p : Prog Q R β) (f : β → Prog Q R α) (t : τ) (F) :
    avg (lawWith h (p >>= f) t) F = avg (lawWith h p t) fun r => avg (lawWith h (f r.1) r.2) F := by
  rw [lawWith_bind]; exact avg_bind ..
theorem mean_pure (a : α) (t : τ) (F) : avg (lawWith h (pure a) t) F = F (a, t) := avg_pure ..
theorem mean_map (p : Prog Q R β) (f : β → α) (t : τ) (F) :
    avg (lawWith h (f <$> p) t) F = avg (lawWith h p t) fun r => F (f r.1, r.2) :=
  (mean_bind h p (fun b => pure (f b)) t F).trans (by simp only [mean_pure])
end
theorem avg_dead {α : Type} {p : PMF α} {F : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a, F a = 0) : avg p F ≤ c :=
  (avg_le_avg fun a _ => (h a).le).trans ((avg_const p 0).le.trans zero_le)

abbrev Proc (ρ : Row) (W : World ρ.n) := Group (setting ρ W) × Held (setting ρ W)
def answers (a : Held (setting ρ W)) : Answers ρ W := fun x => eval g (a.answer (T := signer ρ W) x)
abbrev notes (P : Proc ρ W) (n : List (Note (setting ρ W))) : Log ρ W := n.map (P.1.gid, P.2.i, ·)
abbrev upper (s : State ρ W) (m : ℕ) (st : Store ρ W) (n : Log ρ W) : State ρ W :=
  { s with kept := update s.kept m st, log := n ++ s.log }
abbrev lower (b : Low ρ W) (m l : ℕ) (x : Link ρ W) (n : Log ρ W) : Low ρ W :=
  { b with links := update b.links (m, l) x, log := n ++ b.log }
theorem upper_same (s : State ρ W) (m) : upper s m (s.kept m) [] = s := by simp [upper]
theorem lower_same (b : Low ρ W) (m l) : lower b m l (b.links (m, l)) [] = b := by simp [lower]
variable {g}
theorem valued {P : Proc ρ W} {hd salt v} : Valued g P hd salt v ↔ v = eval (answers g P.2) (values P.1 P.2.toShare hd salt) := by
  unfold Valued
  rw [fixed_via g (still_answer P.2), fixed_eval _ (still_values ..).out]
  refine ⟨fun e => ?_, fun e => by rw [e]; rfl⟩
  have := (PMF.mem_support_pure_iff v v).2 rfl
  rw [← e] at this; exact (PMF.mem_support_pure_iff ..).1 this
theorem up_none {s : State ρ W} {m} (h : s.processes[m]? = none) (y F) :
    avg (fixed g (answer strict (.request m y) s)) F = F (none, s) := by
  simp only [answer, h]; exact avg_pure ..
theorem up_some {s : State ρ W} {m P} (h : s.processes[m]? = some P) (y F) :
    avg (fixed g (answer strict (.request m y) s)) F = avg (fixed (answers g P.2) (session P.1 P.2.toShare y (s.kept m)))
      fun r => F (r.1, upper s m r.2.1 (notes P r.2.2)) := by
  simp only [answer, h]
  rw [fixed_map, avg_map, fixed_via g (still_answer P.2)]; rfl
variable (γ : (o : O) → Rep o)
theorem low_send (y : Send ρ W) (b : Low ρ W) : lawWith (low g γ) (send y) b = fixed g (Mldsa87.answer y.call b) := PMF.bind_pure _
theorem low_none {b : Low ρ W} {m} (h : b.signers[m]? = none) (l y F) :
    avg (lawWith (low g γ) (send (.request m l y)) b) F = F (none, b) := by
  rw [low_send]; simp only [Mldsa87.answer, h]; exact avg_pure ..
theorem low_some {b : Low ρ W} {m P} (h : b.signers[m]? = some P) (l y F) :
    avg (lawWith (low g γ) (send (.request m l y)) b) F = avg (fixed (answers g P.2)
      (Masked.step P.1 P.2.toShare (room (G := setting ρ W) b.log P.1.gid) y (b.links (m, l))))
      fun r => F (r.1, lower b m l r.2.1 (notes P r.2.2)) := by
  rw [low_send]; simp only [Mldsa87.answer, h]
  rw [fixed_map, avg_map, fixed_via g (still_answer P.2)]; rfl

theorem _root_.Rime.Mldsa87.MaskedForm.Model.Kept.frame {P st st' L L' lk lk' m hd} (h : Kept g P st L lk m hd)
    (e : st'.offered hd = st.offered hd ∧ st'.committed hd = st.committed hd ∧ st'.revealed hd = st.revealed hd)
    (f : L'.offered (m, hd) = L.offered (m, hd) ∧ L'.committed (m, hd) = L.committed (m, hd) ∧
      L'.revealed (m, hd) = L.revealed (m, hd))
    (lks : ∀ l, lk' (m, l) = lk (m, l) ∨ lk (m, l) ≠ ⟨some hd, none⟩ ∧ (∀ salt c, (lk (m, l)).other ≠ some ((hd, salt), c)) ∧
      ∀ salt c, (lk' (m, l)).other ≠ some ((hd, salt), c)) : Kept g P st' L' lk' m hd := by
  obtain ⟨e1, e2, e3⟩ := e; obtain ⟨f1, f2, f3⟩ := f
  refine ⟨by rw [e1, f1]; exact h.offered, fun l hl => ?_, fun v hv => ?_, fun hv l hl salt => ?_, fun v hv => ?_,
    fun hv l hl salt c => ?_⟩
  · have := h.offer l (f1 ▸ hl)
    exact (lks l).elim (fun e => e ▸ this) fun e => (e.1 this.2).elim
  · obtain ⟨l, hl, salt, o, a⟩ := h.committed v (e2 ▸ hv)
    exact ⟨l, f2 ▸ hl, salt, (lks l).elim (fun e => e ▸ o) fun e => (e.2.1 _ _ o).elim, a⟩
  · exact (lks l).elim (fun e => e ▸ h.uncommitted (e2 ▸ hv) l (f2 ▸ hl) salt) fun e => e.2.2 _ _
  · obtain ⟨l, hl, salt, o, a⟩ := h.revealed v (e3 ▸ hv)
    exact ⟨l, f3 ▸ hl, salt, (lks l).elim (fun e => e ▸ o) fun e => (e.2.1 _ _ o).elim, a⟩
  · exact (lks l).elim (fun e => e ▸ h.unrevealed (e3 ▸ hv) l (f3 ▸ hl) salt c) fun e => e.2.2 _ _
def Keyed (hd : Dig) (x : Link ρ W) : Prop := ∀ k c, x.other = some (k, c) → k.1 = hd
theorem _root_.Rime.Mldsa87.MaskedForm.Model.Rel.change {s : State ρ W} {L L' b m l hd st x n n'} (h : Rel g s L b)
    (own : Kept g s.processes[m]? st L' (update b.links (m, l) x) m hd)
    (e : ∀ u ≠ hd, st.offered u = (s.kept m).offered u ∧ st.committed u = (s.kept m).committed u ∧
      st.revealed u = (s.kept m).revealed u)
    (f : ∀ y ≠ (m, hd), L'.offered y = L.offered y ∧ L'.committed y = L.committed y ∧ L'.revealed y = L.revealed y)
    (old : (∀ u, b.links (m, l) = ⟨some u, none⟩ → u = hd) ∧ Keyed hd (b.links (m, l))) (new : Keyed hd x)
    (next : L.next ≤ L'.next ∧ l < L'.next) (logs : Logs (n ++ s.log) (n' ++ b.log)) :
    Rel g (upper s m st n) L' (lower b m l x n') := by
  refine { h with free := fun m' l' hl => ?_, kept := fun m' u => ?_, logs := logs }
  · refine (update_of_ne ?_ ..).trans (h.free m' l' (next.1.trans hl))
    rintro ⟨⟩; omega
  by_cases hm : m' = m
  swap
  · refine (h.kept m' u).frame (by simp [update_of_ne hm]) (f _ (by simp [hm])) fun l' => .inl (update_of_ne (by simp [hm]) ..)
  subst hm
  show Kept g _ (update s.kept m' st m') _ (update b.links (m', l) x) _ _
  rw [update_self]
  by_cases hu : u = hd
  · exact hu ▸ own
  refine (h.kept m' u).frame (e u hu) (f _ (by simp [hu])) fun l' => ?_
  by_cases hl : l' = l
  · subst hl
    exact .inr ⟨fun e => hu (old.1 u e), fun _ _ e => hu (old.2 _ _ e), fun _ _ e => hu (new _ _ (by rwa [update_self] at e))⟩
  · exact .inl (update_of_ne (by simp [hl]) ..)
theorem _root_.Rime.Mldsa87.MaskedForm.Model.Rel.used {s : State ρ W} {L b m l} (h : Rel g s L b) (e : b.links (m, l) ≠ ⟨none, none⟩) : l < L.next :=
  Nat.lt_of_not_le fun c => e (h.free m l c)
theorem at_link {lk : ℕ × ℕ → Link ρ W} {m l l' x} : l' = l ∧ update lk (m, l) x (m, l') = x ∨
    l' ≠ l ∧ update lk (m, l) x (m, l') = lk (m, l') := by
  by_cases e : l' = l
  · exact .inl ⟨e, e ▸ update_self ..⟩
  · exact .inr ⟨e, update_of_ne (by simp [e]) ..⟩
theorem keyed_old {x : Link ρ W} {hd salt c} (o : x.other = some ((hd, salt), c)) :
    (∀ u, x = ⟨some u, none⟩ → u = hd) ∧ Keyed hd x :=
  ⟨fun u e => (by rw [e] at o; cases o), fun k c e => by rw [e] at o; cases o; rfl⟩
end Rime.Mldsa87.MaskedForm.Model.Sess
