import Twins.UnfoldingLastStep
import Twins.ToyJudgeTotal
/-! The toy under EvLast: closed instances, honest runs; off the events the judge passes exactly what unfolds. -/
open Classical
noncomputable section
namespace LazyTwins
namespace Sys
variable {T : Ty} {S : Sys T} {D : L T}
theorem jud_total {ev} (h : Free ev D) {n u M} (x : S.UnfLast D u) :
    ∃ r, run (get D) (S.jud n u (D, M)) = some r ∧ ∀ s ∈ r, s.1 = D := by
  induction n generalizing u M with
  | zero => exact ⟨none, rfl, nofun⟩
  | succ n ih =>
    obtain ⟨f, c⟩ := x
    obtain ⟨o, a, -⟩ := f.acc
    simp only [jud, show run _ _ = _ from a, f.tab]
    split_ifs
    · exact ⟨_, rfl, fun s e => by cases e; rfl⟩
    swap
    · exact ⟨none, rfl, nofun⟩
    rw [run_bind, run_logged (a := ()) (each_pairs.2 (f.out h List.suffix_rfl).2), Option.bind_some]
    split_ifs
    swap
    · exact ⟨none, rfl, nofun⟩
    suffices ∀ (l : List (Node T)) M, (∀ c ∈ l, S.UnfLast D c) → ∃ r, run (get D) (every (S.jud n) l (D, M)) = some r ∧
        ∀ s ∈ r, s.1 = D by
      obtain ⟨r, e, g⟩ := this _ M c
      exact ⟨_, by rw [run_bind, e]; rfl, fun s m => by obtain ⟨y, i, rfl⟩ := Option.map_eq_some_iff.1 m; exact g y i⟩
    intro l
    induction l with
    | nil => exact fun M _ => ⟨_, rfl, fun s e => by cases e; rfl⟩
    | cons y l il =>
      intro M c
      obtain ⟨c1, c2⟩ := List.forall_mem_cons.1 c
      obtain ⟨_ | ⟨G, M'⟩, e, g⟩ := ih (M := M) c1 <;> simp only [every, run_bind, e, Option.bind_some]
      · exact ⟨none, rfl, nofun⟩
      · cases g _ rfl; exact il M' c2
/-- off the events a hearing on logged calls passes exactly the objects that unfold: refusing is no way out -/
theorem hear_iff (H : S.SoundL) (k : S.Keys D) (h : Free S.EvLast D) {u} :
    (∃ M, run (get D) (S.hear u (D, [])) = some (some (D, M))) ↔ S.UnfLast D u := by
  have j : ∀ {o}, S.Semi D u o → ∀ x ∈ run (get D) (S.jud (S.size D) u (D, [])), ∃ M', x = some (D, M') ∧ S.Fin D M' ∧
      S.AccG D u := fun a => by
    obtain ⟨z, ac⟩ := ver_at k h List.suffix_rfl a.1 le_rfl
    obtain ⟨_, _, _, v, -, -, -, m, p⟩ := ac.ch k
    exact (jud_ok H k h a ac (size_lt (older_cons (h.get m)) p) (M := []) nofun).2
  refine ⟨fun ⟨M, e⟩ => ?_, fun x => ?_⟩
  · obtain ⟨y, e1, e2⟩ := run_bind_some.1 e
    obtain ⟨q, e1⟩ := logged_run e1
    obtain ⟨o, a, t⟩ := run_bind_some.1 e1
    rw [q] at e2
    exact (j ⟨a, run_test.1 t⟩ _ e2).choose_spec.2.2.unf H.toBase k h
  · obtain ⟨r, e, -⟩ := jud_total h (n := S.size D) (M := []) x
    obtain ⟨⟨-, -, ⟨o, a, t⟩, -⟩, -⟩ := x
    obtain ⟨M, rfl, -⟩ := j ⟨a, t⟩ r e
    exact ⟨M, run_bind_some.2 ⟨_, run_logged (run_bind_some.2 ⟨o, a, run_test.2 t⟩ : _ = some ()), e⟩⟩
theorem SoundBoth.soundL {b : Com T} (H : S.SoundBoth b) (c : ∀ i, b.com i) : S.SoundL :=
  ⟨H.toBase, fun s lam t v0 h P => by
    obtain ⟨r, e⟩ : ∃ r, nth t (b.an s.id) = some r := by
      have l : b.an s.id < t.length := by rw [P.1]; exact Nat.lt_succ_of_le (H.an _).1
      clear P
      induction t with
      | nil => cases l
      | cons y t ih => unfold nth; split_ifs with e; exacts [⟨_, rfl⟩, ih (by simp at l; omega)]
    exact (H.HCommitted s lam t v0 h (c _) P r e).1⟩
end Sys
namespace BindingToy
open Sys
variable {K : Type} [Fintype K] [Inhabited K] {cm : ℕ → Prop} {D : L (T K)}
theorem kapLast_le (Q : ℕ) : kapRows (1 / Fintype.card K) (fun _ : Unit => 0) (fun _ => 2) 0 1 Q + Q * (1 / Fintype.card K) ≤
    Q * (3 * Q + 5) / Fintype.card K := by
  refine le_trans (add_le_add le_rfl ?_) (kap_le Q)
  have : (0 : ℝ) ≤ Q * (1 / Fintype.card K) := by positivity
  push_cast; linarith
theorem soundL : (S fun _ => True : Sys (T K)).SoundL := sound.soundL fun _ => trivial
theorem closed_judge {W : World (T K)} {q n Q : ℕ} (w : W.Bound q n) (hQ : Q = q + n * 9) :
    ex (fun r E => if (S fun _ => True).Upheld [] r E then 0 else 1) (W.court (S fun _ => True) ([], []) []) [] ≤
      Q * (3 * Q + 5) / Fintype.card K :=
  (judge_unfold (D0 := []) soundL rare keys trivial adds8 w (by simp [size, hQ])).trans (kapLast_le Q)
theorem closed_verifier {W : WorldInterleaved (T K)} {q n Q : ℕ} (w : W.Bound q n) (hQ : Q = q + n * 9) :
    pr (W.prog (S cm) (b cm) []) [] (fun E => ¬ (S cm).AlwaysLast ((S cm).AccBoth (b cm)) [] E) ≤ Q * (3 * Q + 5) / Fintype.card K :=
  (twin_unfold (D0 := []) sound rare keys trivial ((uptoLast_mix sound (len_ver_all (k := 8) fun _ _ => le_of_eq rfl) w keys).le
    (by simp [size, hQ]))).trans (kapLast_le Q)
theorem Inv.tabLast {s} (i : Inv cm (get D) s) (f : Free (S cm).Ev D) : (S cm).tab D (nd s.k) = some s.w := by
  obtain ⟨y, m, e⟩ := i.2.2.2
  obtain ⟨W, t, -, l⟩ := (readout_table sound keys f i.semi).2 y (i.2.2.1 _ m).1
  exact t.trans (congrArg _ (l.trans e))
theorem hon_down {n s} (a : run (get D) (hon cm n) = some s) (f : Free (S cm).Ev D) : Down cm D (n + 1) (nd s.k) := by
  induction n generalizing s with
  | zero =>
    simp only [hon, run_call, run_bind, Option.bind_eq_some_iff] at a
    obtain ⟨r, e, s0, a, r', e', a'⟩ := a
    obtain ⟨i0, z, -⟩ := grow_ok a (by simp [e]) (by simp) (by simp) nofun (.inl ⟨rfl, rfl⟩) (by simp [ap, LazyTwins.get])
    obtain ⟨i1, z', q⟩ := grow_ok a' (List.forall_mem_cons.2 ⟨⟨e', by simp⟩, i0.1⟩) (by simp) (by simp [i0]) i0.2.2.1
      (.inr (.inl ⟨rfl, by simp [z]⟩)) (by simp [ap, LazyTwins.get])
    exact ⟨nd s0.k, ⟨_, i1.tabLast f, q ▸ List.mem_cons_self⟩, trivial⟩
  | succ n ih =>
    obtain ⟨s0, a, a'⟩ := run_bind_some.1 a
    obtain ⟨i0, z, -⟩ := hon_ok a
    obtain ⟨i1, z', q⟩ := grow_ok a' i0.1 (by simp) (by simp [i0]) i0.2.2.1 (.inr (.inr ⟨rfl, _, z, rfl⟩)) rfl
    exact ⟨nd s0.k, ⟨_, i1.tabLast f, q ▸ List.mem_cons_self⟩, ih a⟩
/-- **Honest runs** at any depth: no event, accepted, unfolded at that depth (so the judge passes, by hear_iff). -/
theorem honestLast (n) {Q : ℕ} (hQ : Q = 22 + 10 * n) :
    1 - (Q * (3 * Q + 5) : ℝ) / Fintype.card K ≤ pr (hon cm n : P (T K) _) [] fun E => Free (S cm).EvLast E ∧
      ∃ u, (S cm).AccBoth (b cm) E u ∧ (S cm).UnfLast E u ∧ Down cm E (n + 1) u := by
  refine le_trans ?_ (pr_mono (E := Free (S cm).EvLast) fun r E x f => ⟨f, ?_⟩)
  · have := (eventLast_le (P := hon cm n) (D0 := []) (Q := Q) (rare (K := K) (cm := cm)) trivial fun r E x D s _ =>
      (List.countP_le_length.trans s.length_le).trans (by simpa [hQ] using ((hon_tot n).ends x).2)).trans (kapLast_le Q)
    rw [pr_not] at this
    linarith
  · obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.1 ((hon_tot n).ends x).1
    obtain ⟨i, -⟩ := hon_ok x.ran
    obtain ⟨y, m, -⟩ := i.2.2.2
    have a := accBoth_ok i.2.2.1 i.semi m
    exact ⟨_, a, (a.accG sound keys (freeLast f)).unf sound.toBase keys f, hon_down x.ran (freeLast f)⟩
theorem unfLast_app {u} (h : (S cm).UnfLast D u) : ∃ p ∈ D, p.1.1 = 9 ∧ p.2 = u.root := by
  induction h with
  | @mk u W z f _ ih =>
    have a : run _ (ap u.id _) = _ := f.app
    unfold ap at a
    split at a
    · exact ⟨_, (upto_suffix D z).subset (get_mem (by simpa using a)), rfl, rfl⟩
    · exact ⟨_, (upto_suffix D z).subset (get_mem (by simpa using a)), rfl, rfl⟩
    · rename_i e
      obtain ⟨c, m, rfl⟩ := List.mem_map.1 (e ▸ List.mem_cons_self)
      exact Option.some.inj a ▸ ih c m
    · cases a
end BindingToy
end LazyTwins
