import Rime.Mldsa87.Proof.Game.SessKeep
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Sess
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Masked
open Function (update update_self update_of_ne update_eq_self)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {g : Table ρ W} {O : Type} {Rep : O → Type} (γ : (o : O) → Rep o)

abbrev noted (L : Links) (m : ℕ) (u : Dig) : Links := { L with next := L.next + 1, offered := update L.offered (m, u) L.next }
theorem kept_bare {P st st' L L'} {lk : ℕ × ℕ → Link ρ W} {m hd l x} (h : Kept g P st L lk m hd) (o : (lk (m, l)).other = none)
    (ox : x.other = none) (e : st'.committed hd = st.committed hd ∧ st'.revealed hd = st.revealed hd)
    (f : L'.committed (m, hd) = L.committed (m, hd) ∧ L'.revealed (m, hd) = L.revealed (m, hd))
    (a : st'.offered hd = (L'.offered (m, hd)).isSome)
    (b : ∀ l' ∈ L'.offered (m, hd), P.isSome ∧ update lk (m, l) x (m, l') = ⟨some hd, none⟩) :
    Kept g P st' L' (update lk (m, l) x) m hd := by
  have same (l') : (update lk (m, l) x (m, l')).other = (lk (m, l')).other := by
    rcases at_link (lk := lk) (m := m) (l := l) (l' := l') with ⟨rfl, e⟩ | ⟨-, e⟩ <;> rw [e]
    rw [o, ox]
  refine ⟨a, b, ?_, ?_, ?_, ?_⟩ <;> simp only [same, e.1, e.2, f.1, f.2]
  exacts [h.committed, h.uncommitted, h.revealed, h.unrevealed]
theorem rel_fresh {s : State ρ W} {L b m P n n'} (h : Rel g s L b) (hP : s.processes[m]? = some P)
    (logs : Logs (n ++ s.log) (n' ++ b.log)) (u : Dig) :
    Rel g (upper s m { s.kept m with offered := update (s.kept m).offered u true } n) (noted L m u)
      (lower b m L.next ⟨some u, none⟩ n') := by
  have free := h.free m _ le_rfl
  refine h.change (hd := u) (kept_bare (h.kept m u) (by rw [free]) rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (by simp) fun l hl => ?_)
    (fun _ hu => ⟨update_of_ne hu .., rfl, rfl⟩) (fun _ hy => ⟨update_of_ne hy .., rfl, rfl⟩) (by rw [free]; exact ⟨nofun, nofun⟩)
    nofun ⟨Nat.le_succ _, Nat.lt_succ_self _⟩ logs
  obtain rfl : L.next = l := by simpa using hl
  exact ⟨by rw [hP]; rfl, update_self ..⟩
theorem mean_fresh {b : Low ρ W} {L : Links} {m P} (hP : b.signers[m]? = some P) (free : b.links (m, L.next) = ⟨none, none⟩)
    (rm : (room (G := setting ρ W) b.log P.1.gid).offer) (F) : avg (lawWith (low g γ) (fresh m L) b) F =
      avg (handle (answers g P.2)) fun u => F ((some u, noted L m u), lower b m L.next ⟨some u, none⟩ (notes P [.offer])) := by
  unfold fresh
  rw [mean_bind, low_some γ hP, lower_offer, if_pos rm, avg_map, free]
  simp only [mean_pure]; rfl
theorem offer (lg : Plan.Logged) {k : Counts} (fits : ∀ s : State ρ W, ¬ Over k s → Fits k s.log)
    (rm : ∀ (l l' : Log ρ W) gid, Logs l l' → ∀ n : Log ρ W, Fits k (n ++ l) → (room (G := setting ρ W) l' gid).offer) (m) :
    Moves g k (.request m .offer) := by
  intro O Rep γ s L b F F' h hF dead
  simp only [relay]
  cases hP : s.processes[m]? with
  | none =>
    rw [up_none hP, fresh, mean_bind, low_none γ (h.procs ▸ hP), mean_pure]
    exact hF _ _ _ _ { h with
      free := fun m l hl => h.free m l (Nat.le_of_succ_le hl)
      kept := fun m hd => (h.kept m hd).frame ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ fun _ => .inl rfl }
  | some P =>
  rw [up_some hP, upper_offer, avg_map]
  by_cases c : Fits k (notes P [.offer] ++ s.log)
  swap
  · exact avg_dead fun u => dead _ _ (by_contra fun live => c (fits _ live))
  rw [mean_fresh γ (h.procs ▸ hP) (h.free m _ le_rfl) (rm _ _ _ h.logs _ c)]
  exact avg_le_avg fun u _ => hF _ _ _ _ (rel_fresh h hP ((lg _ _ _ _ h.logs).1 _) u)

theorem kept_commit {P st L} {lk : ℕ × ℕ → Link ρ W} {m hd l salt v u} (h : Kept g P st L lk m hd)
    (o : lk (m, l) = ⟨some hd, none⟩) (hv : ∃ a ∈ P, Valued g a hd salt v) :
    Kept g P { st with offered := update st.offered hd false, committed := update st.committed hd v }
      { L with offered := update L.offered (m, hd) none, committed := update L.committed (m, hd) l }
      (update lk (m, l) ⟨u, some ((hd, salt), none)⟩) m hd := by
  refine ⟨by simp, by simp, fun y hy => ?_, fun hv => ?_, fun v hv => ?_, fun hv l' hl' salt c => ?_⟩
  · obtain rfl : v = y := by simpa using hy
    exact ⟨l, update_self .., salt, by rw [update_self], hv⟩
  · simp at hv
  · obtain ⟨l', hl', salt, o', a⟩ := h.revealed v hv
    rcases at_link (lk := lk) (m := m) (l := l) (l' := l') with ⟨rfl, -⟩ | ⟨-, e⟩
    · rw [o] at o'; cases o'
    · exact ⟨l', hl', salt, e ▸ o', a⟩
  · rcases at_link (lk := lk) (m := m) (l := l) (l' := l') with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    exacts [nofun, h.unrevealed hv l' hl' salt c]
theorem upper_twice (s : State ρ W) (m st st' n) : upper (upper s m st n) m st' [] = upper s m st' n := by simp [upper]
theorem commit (lg : Plan.Logged) {k : Counts} (fits : ∀ s : State ρ W, ¬ Over k s → Fits k s.log)
    (rm : ∀ (l l' : Log ρ W) gid, Logs l l' → ∀ n : Log ρ W, Fits k (n ++ l) → (room (G := setting ρ W) l' gid).offer)
    (rc : ∀ (l l' : Log ρ W) gid, Logs l l' → ∀ (n : Log ρ W) j, (gid, j, Note.commit) ∈ n → Fits k (n ++ l) →
      (room (G := setting ρ W) l' gid).commit) (m hd salt) : Moves g k (.request m (.commit hd salt)) := by
  intro O Rep γ s L b F F' h hF dead
  have K := h.kept m hd
  cases hl : L.offered (m, hd) with
  | none =>
    have no : ¬ (s.kept m).offered hd := by rw [K.offered, hl]; nofun
    simp only [relay, hl, mean_pure]
    cases hP : s.processes[m]? with
    | none => rw [up_none hP]; exact hF _ _ _ _ h
    | some P =>
      rw [up_some hP, upper_commit_none _ _ _ no, avg_pure]
      simp only [notes, List.map_nil, upper_same]; exact hF _ _ _ _ h
  | some l =>
  have yes : (s.kept m).offered hd := by rw [K.offered, hl]; rfl
  obtain ⟨hP, o⟩ := K.offer l hl
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 hP
  have hb : b.signers[m]? = some P := h.procs ▸ hP
  have old : (∀ u, b.links (m, l) = ⟨some u, none⟩ → u = hd) ∧ Keyed hd (b.links (m, l)) := by
    rw [o]; exact ⟨fun _ e => by cases e; rfl, nofun⟩
  have used : L.next ≤ L.next ∧ l < L.next := ⟨le_rfl, h.used (by rw [o]; nofun)⟩
  have room (n) (hn : .commit ∈ n) (c : Fits k (notes P n ++ s.log)) := (⟨by rw [o], rm _ _ P.1.gid h.logs _ c,
    rc _ _ P.1.gid h.logs _ P.2.i (List.mem_map.2 ⟨_, hn, rfl⟩) c⟩ : (b.links (m, l)).offer = some hd ∧ _ ∧ _)
  simp only [relay, hl]
  rw [up_some hP, upper_commit _ _ _ yes, mean_bind, low_some γ hb]
  dsimp only
  split_ifs with c1
  swap
  · rw [avg_pure]
    refine (_root_.em (Over k _)).elim (fun out => (dead _ _ out).le.trans zero_le) fun live => ?_
    rw [lower_commit _ _ _ (room [.commit] (by simp) (fits _ live))]
    simp only [if_neg c1, avg_pure, mean_pure]
    exact hF _ _ _ _ (h.change (hd := hd) (kept_bare K (by rw [o]) (by rw [o]) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (by simp) (by simp))
      (fun _ hu => ⟨update_of_ne hu .., rfl, rfl⟩) (fun _ hy => ⟨update_of_ne hy .., rfl, rfl⟩) old (by rw [o]; nofun) used
      ((lg _ _ _ _ h.logs).1 _))
  rw [avg_map]
  by_cases c : Fits k (notes P [.offer, .commit] ++ s.log)
  swap
  · exact avg_dead fun u => dead _ _ (by_contra fun live => c (fits _ live))
  rw [lower_commit _ _ _ (room _ (by simp) c)]
  simp only [if_pos c1, avg_map]
  refine (avg_const _ _).ge.trans (avg_le_avg fun u _ => ?_)
  have mid := h.change (kept_commit (u := some u) (salt := salt) K o ⟨P, hP, valued.2 rfl⟩)
    (fun _ hu => ⟨update_of_ne hu .., update_of_ne hu .., rfl⟩) (fun _ hy => ⟨update_of_ne hy .., update_of_ne hy .., rfl⟩)
    old (fun _ _ e => by cases e; rfl) used ((lg _ _ _ _ h.logs).1 (notes P [.offer, .commit]))
  dsimp only [Function.comp]
  rw [mean_bind, mean_fresh γ (mid.procs.symm ▸ hP) (mid.free m _ le_rfl) (rm _ _ P.1.gid mid.logs [] c)]
  refine avg_le_avg fun u' _ => ?_
  rw [mean_pure]
  have last := rel_fresh (n := []) (n' := notes P [.offer]) mid hP ((lg _ _ _ _ h.logs).2.1 _ _ _ (by simp [offers, notes])) u'
  rw [upper_twice] at last
  simp only [update_self] at last
  exact hF _ _ _ _ last
end Rime.Mldsa87.MaskedForm.Model.Sess
