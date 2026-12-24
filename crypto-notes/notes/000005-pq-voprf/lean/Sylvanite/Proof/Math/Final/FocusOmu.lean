import Sylvanite.Proof.Math.Final.FocusStep
import Sylvanite.Proof.Math.Final.Judge
import Sylvanite.Proof.Math.Final.PoprfReal
/-! A forger wins under one key, so all the others may be corrupt from the start. -/
open ENNReal
namespace Sylvanite

theorem ex_le_sum_lift {α β : Type} {p : PMF α} {p' : ℕ → PMF β} {f : α → ℝ≥0∞}
    {g : ℕ → β → ℝ≥0∞} (s : Finset ℕ) (sel : α → ℕ) (hf : ∀ a, f a ≤ 1)
    (hs : ∀ a ∈ p.support, f a ≠ 0 → sel a ∈ s)
    (h : ∀ n ∈ s, Lift (fun a b => sel a = n → f a ≤ g n b) 0 p (p' n)) :
    Ex p f ≤ ∑ n ∈ s, Ex (p' n) (g n) := by
  calc Ex p f ≤ Ex p fun a => ∑ n ∈ s, if sel a = n then f a else 0 := ex_mono _ fun a ha => by
        by_cases e : f a = 0
        · exact e.trans_le zero_le
        · simp [hs a ha e]
    _ = ∑ n ∈ s, Ex p fun a => if sel a = n then f a else 0 := by
        simp only [Ex, Finset.mul_sum]; exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ ≤ _ := Finset.sum_le_sum fun n hn => (h n hn _ _ (fun a => by split_ifs; exacts [hf a, zero_le])
        fun a b hab => by split_ifs with e; exacts [hab e, zero_le]).trans_eq (add_zero _)

namespace Final.Scheme
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} (S : Scheme Q R Leak) {u n : ℕ}

/-- The secrets of the keys other than number `n`. -/
def secsOf (u n : ℕ) (ks : List S.Minted) : List (ℕ × Option Bytes) :=
  (butOne u n).map fun j => (j, ((ks.map Prod.snd).getD j none).map fun k => S.secret k.1)

theorem secsOf_lookup (ks) (i) (hi : i < u) (hn : i ≠ n) : ((S.secsOf u n ks).lookup i).join =
    ((ks.map Prod.snd).getD i none).map fun k => S.secret k.1 := by
  have : i ∈ butOne u n := by simp [butOne, hi, hn]
  unfold secsOf
  generalize butOne u n = l at this
  induction l with
  | nil => cases this
  | cons j l ih =>
    by_cases e : i = j
    · subst e; simp
    · simp only [List.map_cons, List.lookup_cons, beq_false_of_ne e]
      exact ih ((List.mem_cons.1 this).resolve_left e)

theorem serve_opening {β} (k : _ → _ → M.Adv Srv (Srv.Ans Leak) β) :
    serve S.fresh.servers (opening srv u n k) {} = hon (S.keys u) >>= fun ks =>
      serve S.fresh.servers (k (ks.map S.given) (S.secsOf u n ks)) { keys := ks.map Prod.snd } := by
  have e : ∀ u, keysBy (M := M) (Leak := Leak) srv u = newKeys u := fun u => by
    induction u with
    | zero => rfl
    | succ u ih => simp only [keysBy, newKeys, ih]
  have c : ∀ (s : S.fresh.Servers) (l : List ℕ), serve S.fresh.servers
      (l.mapM fun j => (srv (.corrupt j) : M.Adv Srv (Srv.Ans Leak) _)) s =
      pure (l.map fun j => (s.keys.getD j none).map fun k => S.secret k.1, s) := fun s l => by
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [List.mapM_cons, serve_bind, List.map_cons]
      erw [srv_corrupt]
      simp only [onAll, bind_map_left, ih]
      rcases e : s.keys.getD j none with _ | k <;> erw [e] <;> rfl
  simp only [opening, serve_bind, e, serve_newKeys, bind_map_left, c, pure_bind]
  congr 1; funext ks; congr 2
  simp only [secsOf, List.zip_eq_zipWith, List.zipWith_map_right, List.zipWith_self]
  rfl

theorem serve_focusSrv (made secs q) (s : Focus × Book × S.Servers) :
    (fun o => (o.1.1, o.1.2, o.2)) <$> serve (M := M) (S.bookIf S.servers true)
      (focusSrv srv u made secs q s.1) s.2 = hon (S.focusC u made secs true q s) := by
  cases q <;> simp only [focusSrv, focusC, Focus.on, onC] <;> (try split_ifs) <;>
    first | rfl | (simp only [serve_map, srv, hon_map, Functor.map_map]; erw [serve_call])

theorem serve_noted' (h : ∀ q : Srv, S.Servers → Comp Q R (q.Ans Leak × S.Servers)) {α}
    (A : M.Adv Srv (Srv.Ans Leak) α) (b s) : serve h (wrap S.noted A b) s =
      (fun o => ((o.1, o.2.1), o.2.2)) <$> serve (S.bookIf h true) A (b, s) :=
  serve_wrap_of _ _ _ (fun q s => by
    simp only [noted, serve_map, bookIf, hon_map, Functor.map_map, if_true]; erw [serve_call]) ..

theorem FRel.start (ks : List S.Minted) :
    S.FRel u n ks ({}, {}) ({}, openBook u n, { keys := ks.map Prod.snd }) :=
  ⟨rfl, rfl, by simp, by simp, by simp, rfl, rfl, rfl, rfl, .slnil, .slnil, rfl⟩

theorem note_keys (b : Book) (q r) : (S.note b q r).keys ≤ b.keys + q.wKey := by
  cases q <;> simp only [note, Book.answer, Srv.wKey] <;> (try split_ifs) <;> simp

variable {S} {H : ∀ q, R q} {τ : Type} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ)

theorem keys_fresh_eq (u) : S.fresh.keys u = S.keys u := by
  induction u with
  | zero => rfl
  | succ u ih => simp only [keys, ih]; rfl

theorem ex_sum {α ι : Type} (p : PMF α) (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    ∑ n ∈ s, Ex p (f n) = Ex p fun a => ∑ n ∈ s, f n a := by
  simp only [Ex, Finset.mul_sum]; exact (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm

theorem pr_passes_none {x} {l : List (Bytes × Bytes)} (h : l ≠ []) :
    Pr ((S.passes none x l).eval H) (· = true) = 0 := by
  obtain _ | ⟨a, l⟩ := l
  · exact absurd rfl h
  refine pr_eq_zero fun b hb => ?_
  simp [passes, every_cons] at hb
  simp [hb]

theorem omu_focus_at {A : M.Adv Srv (Srv.Ans Leak) Forgery} (hu : Calls A Srv.wKey u) :
    Pr ((M.at H e t).run (Prod.fst <$> serve (M := M) S.fresh.servers (S.omu A) {})) (· = true) ≤
      ∑ n ∈ Finset.range u, Pr ((M.at H e t).run
        (Prod.fst <$> serve (M := M) S.fresh.servers (S.omu (focusS u n A)) {})) (· = true) := by
  have fin : ∀ o s, Prod.fst <$> serve (M := M) S.fresh.servers (S.omuEnd o) s =
      hon (S.omuJudge o.1 o.2 s) := fun o s => by
    unfold omuEnd omuJudge; split_ifs
    · erw [serve_checks]; simp; rfl
    · rfl
  have r : ∀ n, Pr ((M.at H e t).run (Prod.fst <$> serve (M := M) S.fresh.servers
      (S.omu (focusS u n A)) {})) (· = true) = Ex ((S.keys u).eval H) fun ks =>
      Ex ((M.at H e t).run (serve (M := M) (S.fresh.focusC u (ks.map S.given) (S.secsOf u n ks) true)
        A ({}, openBook u n, { keys := ks.map Prod.snd })))
        fun o => Pr ((S.omuJudge o.1 o.2.2.1 o.2.2.2).eval H) (· = true) := fun n => by
    rw [omu_focusS, serve_opening, map_bind, at_run_hon_bind, pr_bind_ex]
    congr 1; funext ks
    rw [serve_bind, map_bind]
    simp only [fin]
    erw [serve_noted' S.fresh, serve_map, serve_wrap_of _ _ _ (S.fresh.serve_focusSrv _ _)]
    simp only [Functor.map_map, bind_map_left]
    rw [at_run_bind_hon, pr_bind_ex]
  have l : Pr ((M.at H e t).run (Prod.fst <$> serve (M := M) S.fresh.servers (S.omu A) {}))
      (· = true) = Ex ((S.keys u).eval H) fun ks =>
      Ex ((M.at H e t).run (serve (M := M) (S.fresh.bookIf (S.fresh.preset (ks[·]?)) true) A ({}, {})))
        fun o => Pr ((S.omuJudge o.1 o.2.1 o.2.2).eval H) (· = true) := by
    erw [real_omu S.fresh, at_run_bind_hon, pr_bind_ex]
    rw [← at_serve H e t, serve_early_at e t S.fresh_fresh u, ex_bind, keys_fresh_eq]
    congr 1; funext ks
    rw [at_serve H e t, serve_noted' S.fresh, run_map' (M := M.at H e t), ex_map]
    rfl
  simp only [r, l, ex_sum]
  refine ex_mono _ fun ks hk => ?_
  have hl := keys_length hk
  have m : ∀ o ∈ ((M.at H e t).run (serve (M := M) (S.fresh.bookIf (S.fresh.preset (ks[·]?)) true)
      A ({}, {}))).support, o.2.1.keys ≤ u ∧ o.2.2.keys.length ≤ u := fun o ho =>
    ⟨by simpa using serve_measure e t (fun s => s.1.keys) (fun q s o ho => by
        simp only [bookIf, May, eval_map, PMF.mem_support_map_iff] at ho
        obtain ⟨o, -, rfl⟩ := ho
        exact note_keys ..) hu _ o ho,
      by simpa using serve_measure e t (fun s => s.2.keys.length) (fun q s o ho => by
        simp only [bookIf, May, eval_map, PMF.mem_support_map_iff] at ho
        obtain ⟨o, ho, rfl⟩ := ho
        exact (early_length ho).le) hu _ o ho⟩
  refine ex_le_sum_lift _ (·.1.1) (fun _ => Privacy.Pr_le_one ..) (fun o ho h => ?_) fun n hn => ?_
  · by_contra c
    refine h ?_
    have : o.2.2.keys[o.1.1]? = none := List.getElem?_eq_none (by
      have := (m o ho).2; simp only [Finset.mem_range] at c; omega)
    unfold omuJudge; split_ifs with w
    · erw [this]; exact pr_passes_none (List.ne_nil_of_length_pos (by have := w.2.1; omega))
    · simp [Pr]
  rw [← at_serve H e t, ← at_serve H e t]
  refine (serve_until_bad e t (S.fresh.FRel u n ks) (fun s => FBad u n s.1) (fun _ => False)
    (fun q s b o ho => ?_) (by simp) (fun q s s' h b _ => (focus_step (S := S.fresh) hl
      (S.secsOf_lookup ks) H true q (.inl rfl) h b).mono (fun _ _ x => x.imp_right .inr) le_rfl) A
    (FRel.start S.fresh ks)).mono_support ?_
  · simp only [bookIf, eval_map, PMF.mem_support_map_iff] at ho
    obtain ⟨o, -, rfl⟩ := ho
    exact b.note ..
  rintro ⟨f, b, s⟩ ho ⟨f', st, b', s'⟩ - h rfl
  unfold omuJudge
  by_cases w : S.OneMore b f
  swap; · simp [w, Pr]
  rcases h with (h | h) | h | ⟨rfl, h⟩
  · exact absurd h w.1
  · exact absurd (m _ (at_serve H e t .. ▸ ho)).1 (not_le.2 h)
  · exact h.elim
  have w' : S.OneMore b' f := ⟨by rw [show b'.corrupt = _ from h.corrupt]; simp [butOne],
    (show b.cnt = b'.cnt from h.cnt) ▸ w.2.1, w.2.2.1, fun io a c => w.2.2.2 io a (h.given.subset c)⟩
  have j : ∀ l : List (Option (S.SK × Bytes)), l[f.1]?.join = l.getD f.1 none := fun l => by
    rw [List.getD_eq_getElem?_getD]; cases l[f.1]? <;> rfl
  simp only [w, w', if_true]
  erw [j, j, h.key, h.all]
  split_ifs
  · exact le_rfl
  · exact (pr_passes_none (List.ne_nil_of_length_pos (by have := w.2.1; omega))).trans_le zero_le

/-- **One-more unforgeability** with all calls, from the case of one key that is not corrupt. -/
theorem omu_focus {ok} (hM : M.Pointwise ok) {ε} (hK : S.KdfCore M ε)
    {A : M.Adv Srv (Srv.Ans Leak) Forgery} {qH} (hH : Model.Hashes A qH) (hu : Calls A Srv.wKey u) :
    S.omuAdv A ≤ ε qH u + ∑ n ∈ Finset.range u, S.fresh.real (S.omu (focusS u n A)) true := by
  have h := (hK (S.omu A) qH u (S.omu_hashes hH) (S.omu_calls (fun _ _ _ _ => rfl) hu) (· = true)).1
  rw [pr_true_eq, add_comm] at h
  refine h.trans (add_le_add le_rfl ?_)
  have := hM.pr_le_sum (Finset.range u) (a := fun _ => 1) (ε := 0) (E := (· = true))
    (c := Prod.fst <$> serve (M := M) S.fresh.servers (S.omu A) {}) (B := fun _ => Bool)
    (d := fun n => Prod.fst <$> serve (M := M) S.fresh.servers (S.omu (focusS u n A)) {})
    (F := fun _ => (· = true)) fun H _ τ e t => by
      simp only [one_mul, add_zero]; exact omu_focus_at (H := H) e t hu
  simp only [one_mul, add_zero] at this
  simp only [← pr_true_eq]
  exact this

end Final.Scheme
end Sylvanite
