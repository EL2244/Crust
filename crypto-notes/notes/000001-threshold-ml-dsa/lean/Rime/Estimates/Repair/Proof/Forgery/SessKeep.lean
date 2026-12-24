import Rime.Estimates.Repair.Proof.Forgery.Plan
import Rime.Estimates.Repair.Proof.Forgery.SessBase
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Model.Sess
open Classical Finset Shared.Games Shared.GamesRime Common
open Rime.Estimates.Masked
open Function (update update_self update_of_ne update_eq_self)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {O : Type} {Rep : O → Type} (g : Table ρ W)

def answers (a : Held (setting ρ W)) : Answers ρ W := fun x => eval g (a.answer (T := signer ρ W) x)
abbrev notes (P : Proc ρ W) (n : List (Note (setting ρ W))) : Log ρ W := n.map (P.1.gid, P.2.i, ·)
abbrev upper (s : State ρ W) (m : ℕ) (st : Store ρ W) (n : Log ρ W) : State ρ W :=
  { s with kept := update s.kept m st, log := n ++ s.log }
abbrev lower (b : Low ρ W) (m l : ℕ) (x : Link ρ W) (n : Log ρ W) : Low ρ W :=
  { b with links := update b.links (m, l) x, log := n ++ b.log }
theorem upper_same (s : State ρ W) (m) : upper s m (s.kept m) [] = s := by simp [upper]
variable {g}
theorem valued {P : Proc ρ W} {hd salt v} :
    Valued g P hd salt v ↔ v = eval (answers g P.2) (values P.1.toGroup P.2.toShare hd salt) := by
  unfold Valued
  rw [fixed_via g (still_answer P.2), fixed_eval _ (still_values ..).out]
  refine ⟨fun e => ?_, fun e => by rw [e]; rfl⟩
  have := (PMF.mem_support_pure_iff v v).2 rfl
  rw [← e] at this; exact (PMF.mem_support_pure_iff ..).1 this
theorem up_none {s : State ρ W} {m} (h : s.processes[m]? = none) (d y F) :
    avg (fixed g (answer d (.request m y) s)) F = F (none, s) := by
  simp only [answer, h]; exact avg_pure ..
theorem up_some {s : State ρ W} {m P} (h : s.processes[m]? = some P) (d y F) :
    avg (fixed g (answer d (.request m y) s)) F = avg (fixed (answers g P.2) (session P.1 P.2.toShare y (s.kept m)))
      fun r => F (r.1, upper s m r.2.1 (notes P r.2.2)) := by
  simp only [answer, h]
  rw [fixed_map, avg_map, fixed_via g (still_answer P.2)]; rfl
variable {k : Counts} (γ : (o : O) → Rep o)
theorem low_send (y : Send ρ W) (b : Low ρ W) :
    lawWith (low g k γ) (send y) b = fixed g (Plain.answer (M := k.caps) y.call b) := PMF.bind_pure _
theorem plain_request [Caps] (m l y) (b : Low ρ W) :
    Plain.answer (T := signer ρ W) (.request m l y) b = Repair.answer (T := signer ρ W) (.request m l y) b := rfl
theorem low_none {b : Low ρ W} {m} (h : b.signers[m]? = none) (l y F) :
    avg (lawWith (low g k γ) (send (.request m l y)) b) F = F (none, b) := by
  rw [low_send, @plain_request _ _ k.caps, @Repair.answer.eq_def _ _ k.caps]; simp only [h]; exact avg_pure ..
theorem low_some {b : Low ρ W} {m P} (h : b.signers[m]? = some P) (l y F) :
    avg (lawWith (low g k γ) (send (.request m l y)) b) F = avg (fixed (answers g P.2)
      (Masked.step P.1 P.2.toShare (room (G := setting ρ W) b.log P.1.gid) y (b.links (m, l))))
      fun r => F (r.1, lower b m l r.2.1 (notes P r.2.2)) := by
  rw [low_send, @plain_request _ _ k.caps, @Repair.answer.eq_def _ _ k.caps]; simp only [h]
  rw [fixed_map, avg_map, fixed_via g (still_answer P.2)]; rfl

section
variable {P : Option (Proc ρ W)} {lk lk' : ℕ → Link ρ W} {hd : Dig}
theorem tied_none : Tied g P lk hd none none := ⟨rfl, nofun⟩
theorem tied_new {l salt v c} (o : (lk l).other = some ((hd, salt), c)) (hv : ∃ a ∈ P, Valued g a hd salt v) :
    Tied g P lk hd (some (v, c)) (some l) := ⟨rfl, by rintro _ ⟨⟩ _ ⟨⟩; exact ⟨salt, o, hv⟩⟩
theorem tied_keep {u o} (h : Tied g P lk hd u o)
    (e : ∀ l, lk' l = lk l ∨ ∀ y ∈ u, ∀ salt, (lk l).other ≠ some ((hd, salt), y.2)) : Tied g P lk' hd u o :=
  ⟨h.noted, fun y hy l hl => let ⟨salt, a, b⟩ := h.link y hy l hl
    ⟨salt, (e l).elim (fun e => e ▸ a) fun e => (e y hy salt a).elim, b⟩⟩
theorem tied_some {y o} (h : Tied g P lk hd (some y) o) :
    ∃ l, o = some l ∧ ∃ salt, (lk l).other = some ((hd, salt), y.2) ∧ ∃ a ∈ P, Valued g a hd salt y.1 := by
  cases o with
  | none => exact nomatch h.noted
  | some l => exact ⟨l, rfl, h.link y rfl l rfl⟩
theorem tied_unnoted {o} (h : Tied g P lk hd none o) : o = none := by
  cases o with
  | none => rfl
  | some l => exact nomatch h.noted
end
theorem at_link {lk : ℕ × ℕ → Link ρ W} {m l l' x} : l' = l ∧ update lk (m, l) x (m, l') = x ∨
    l' ≠ l ∧ update lk (m, l) x (m, l') = lk (m, l') := by
  by_cases e : l' = l
  · exact .inl ⟨e, e ▸ update_self ..⟩
  · exact .inr ⟨e, update_of_ne (by simp [e]) ..⟩
theorem tied_off {P} {lk : ℕ × ℕ → Link ρ W} {m l hd u o} (x) (h : Tied g P (lk ⟨m, ·⟩) hd u o)
    (ne : ∀ y ∈ u, ∀ salt, (lk (m, l)).other ≠ some ((hd, salt), y.2)) : Tied g P (update lk (m, l) x ⟨m, ·⟩) hd u o :=
  tied_keep h fun l' => (at_link (lk := lk) (m := m) (l := l) (l' := l') (x := x)).elim (fun e => .inr (e.1 ▸ ne)) fun e => .inl e.2
theorem offer_off {P st L} {lk : ℕ × ℕ → Link ρ W} {m l hd} (x) (h : Kept g P st L lk m hd) (ne : lk (m, l) ≠ ⟨some hd, none⟩) :
    ∀ l' ∈ L.offered (m, hd), P.isSome ∧ update lk (m, l) x (m, l') = ⟨some hd, none⟩ := fun l' hl' => by
  have := h.offer l' hl'
  rcases at_link (lk := lk) (m := m) (l := l) (l' := l') (x := x) with ⟨rfl, -⟩ | ⟨-, e⟩
  exacts [(ne this.2).elim, e ▸ this]

theorem _root_.Rime.Estimates.Repair.Model.Kept.frame {P st st' L L' lk lk' m hd} (h : Kept g P st L lk m hd)
    (e : st'.offered hd = st.offered hd ∧ st'.committed hd = st.committed hd ∧ st'.revealed hd = st.revealed hd ∧
      st'.flagged hd = st.flagged hd)
    (f : L'.offered (m, hd) = L.offered (m, hd) ∧ L'.committed (m, hd) = L.committed (m, hd) ∧
      L'.revealed (m, hd) = L.revealed (m, hd) ∧ L'.flagged (m, hd) = L.flagged (m, hd))
    (lks : ∀ l, lk' (m, l) = lk (m, l) ∨ lk (m, l) ≠ ⟨some hd, none⟩ ∧ ∀ salt c, (lk (m, l)).other ≠ some ((hd, salt), c)) :
    Kept g P st' L' lk' m hd := by
  obtain ⟨e1, e2, e3, e4⟩ := e; obtain ⟨f1, f2, f3, f4⟩ := f
  have keep {u o} (t : Tied g P (lk ⟨m, ·⟩) hd u o) : Tied g P (lk' ⟨m, ·⟩) hd u o :=
    tied_keep t fun l => (lks l).imp_right fun e y _ salt => e.2 salt y.2
  refine ⟨by rw [e1, f1]; exact h.offered, fun l hl => ?_, by rw [e2, f2]; exact keep h.committed,
    by rw [e3, f3]; exact keep h.revealed, by rw [e4, f4]; exact keep h.flagged⟩
  have := h.offer l (f1 ▸ hl)
  exact (lks l).elim (fun e => e ▸ this) fun e => (e.1 this.2).elim
def Keyed (hd : Dig) (x : Link ρ W) : Prop := ∀ k c, x.other = some (k, c) → k.1 = hd
theorem _root_.Rime.Estimates.Repair.Model.Rel.change {s : State ρ W} {L L' b m l hd st x n n'} (h : Rel g s L b)
    (own : Kept g s.processes[m]? st L' (update b.links (m, l) x) m hd)
    (e : ∀ u ≠ hd, st.offered u = (s.kept m).offered u ∧ st.committed u = (s.kept m).committed u ∧
      st.revealed u = (s.kept m).revealed u ∧ st.flagged u = (s.kept m).flagged u)
    (f : ∀ y ≠ (m, hd), L'.offered y = L.offered y ∧ L'.committed y = L.committed y ∧ L'.revealed y = L.revealed y ∧
      L'.flagged y = L.flagged y)
    (old : (∀ u, b.links (m, l) = ⟨some u, none⟩ → u = hd) ∧ Keyed hd (b.links (m, l)))
    (next : L.next ≤ L'.next ∧ l < L'.next) (places : L'.places = L.places) (logs : Logs (n ++ s.log) (n' ++ b.log)) :
    Rel g (upper s m st n) L' (lower b m l x n') := by
  refine { h with places := places.trans h.places, free := fun m' l' hl => ?_, kept := fun m' u => ?_, logs := logs }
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
    exact .inr ⟨fun e => hu (old.1 u e), fun _ _ e => hu (old.2 _ _ e)⟩
  · exact .inl (update_of_ne (by simp [hl]) ..)
theorem _root_.Rime.Estimates.Repair.Model.Rel.used {s : State ρ W} {L b m l} (h : Rel g s L b) (e : b.links (m, l) ≠ ⟨none, none⟩) :
    l < L.next := Nat.lt_of_not_le fun c => e (h.free m l c)
theorem keyed_old {x : Link ρ W} {hd salt c} (o : x.other = some ((hd, salt), c)) :
    (∀ u, x = ⟨some u, none⟩ → u = hd) ∧ Keyed hd x :=
  ⟨fun u e => (by rw [e] at o; cases o), fun k c e => by rw [e] at o; cases o; rfl⟩
end Rime.Estimates.Repair.Model.Sess
