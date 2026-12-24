import Refine.OgiveGame.Proof.Frame
import Refine.OgiveGame.Proof.Opens.Text
/-! # Take -/
noncomputable section
namespace Refine.Ogive.Play.Opens
open Classical Function
open Common hiding part
open Common.Hop (eval eval_each eval_map)
open _root_.Ogive (Ora Code Hash Salt below padsOf takeBlock)
variable {α β : Type}

theorem ok_bind (a : α) (F : α → Step β) : (Except.ok a >>= F : Step β) = F a := rfl
theorem error_bind (w : Why) (F : α → Step β) : (Except.error w >>= F : Step β) = .error w := rfl
theorem must_some (w : Why) (a : α) : must w (some a) = .ok a := rfl
theorem must_none (w : Why) : must w (none : Option α) = .error w := rfl
theorem need_pos {p : Prop} (h : p) (w : Why) : need p w = .ok () := if_pos h
theorem need_true (w : Why) : need True w = .ok () := if_pos trivial
theorem need_neg {p : Prop} (h : ¬ p) (w : Why) : need p w = .error w := if_neg h
theorem pure_eq (a : α) : (pure a : Step α) = .ok a := rfl
theorem filter_first {m : ℕ} (c : ℕ) (F : Fin m → α) : ((List.finRange m).filter (·.val < c)).map F = first c F := by
  rw [first, List.ofFn_eq_map, ← List.map_take]
  refine congrArg _ (List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ x y => absurd x (not_lt_of_gt y))
    ((List.pairwise_lt_finRange m).filter _) ((List.pairwise_lt_finRange m).sublist (List.take_sublist ..)) ?_)
  refine (List.perm_ext_iff_of_nodup (.filter _ (List.nodup_finRange _)) ((List.nodup_finRange _).sublist (List.take_sublist ..))).2 fun t => ?_
  rw [show (List.finRange m).take c = first c id by rw [first, List.ofFn_id], mem_first]
  simp
theorem rel_first {m c : ℕ} {R : α → β → Prop} {x : Fin m → α} {y : Fin m → β} (h : ∀ t, t.val < c → R (x t) (y t)) :
    List.Forall₂ R (first c x) (first c y) :=
  List.forall₂_of_length_eq_of_get (by simp [first]) fun j h1 h2 => by
    simp only [first, List.length_take, List.length_ofFn, lt_min_iff] at h1
    simpa [first] using h ⟨j, h1.2⟩ h1.1

variable {f : Shape} {Y : Setup f} {W : World Y} {i : Y.Party} {K : Keeper} {k : Kept Y} {Q σ : Type} {R : Q → Type}
  {h : (x : Ora f Y.Γ ⊕ Q) → σ → Code f Y.Γ (Two Ora.Reply R x × σ)}
set_option maxRecDepth 4000 in
theorem takes_same (H : Holds W i K k) (T : Tidy K) (hh : Answers h) (w : Wire Y R) (s : σ) (put : Kept Y → σ) (b : Bytes)
    (hw : ∀ pid a c sd, eval W.g ((w.take pid a c sd).serve h s) =
      ((eval W.g (takeBlock k pid a c sd)).1, put (eval W.g (takeBlock k pid a c sd)).2)) :
    let z := eval W.g ((takes w (bare K) b).serve h s); let y := done (K.take (W.K.φ W.g 0) b)
    z.1 = (y.1, bare y.2) ∧ ((z.2 = s ∧ Holds W i y.2 k) ∨ ∃ k', z.2 = put k' ∧ Holds W i y.2 k') := by
  have nd : (((K.take (W.K.φ W.g 0) b).1).free.map Attempt.id).Nodup := (T.move (W.K.φ W.g 0) (.take b) nofun).free
  unfold takes
  unfold Keeper.take at nd ⊢
  rcases onBlock_bare K b with ⟨e, t1, t2⟩ | ⟨y, rest, len, perm, sub, e1, e2, t1, t2⟩
  · rw [t1, t2]; exact ⟨rfl, .inl ⟨rfl, H⟩⟩
  obtain ⟨pid, P, has, c1, c2, cj, -, -, -, dr, st⟩ := H.blocks y (perm.symm.subset (by simp))
  obtain ⟨q, eq⟩ := has.found
  have p := has.at T.pools eq
  have left : Holds W i { K with blocks := rest } k := H.sub sub.subset (fun _ => id) fun _ => id
  rw [t1, eq, ok_bind] at nd
  rw [t1, t2, eq, ok_bind, ok_bind]
  rcases st with ⟨o, -⟩ | ⟨cm, sum, ct, sb, o, kb⟩
  · simp only [bareB, o, must_none, error_bind]; exact ⟨rfl, .inl ⟨rfl, left⟩⟩
  simp only [bareB, o, must_some, ok_bind] at nd ⊢
  by_cases c : (readHead b).2.2 = y.count
  swap; · simp only [need_neg c, error_bind]; exact ⟨rfl, .inl ⟨rfl, left⟩⟩
  simp only [c, need_true, ok_bind, p.set.2.2.1, List.length_ofFn] at nd ⊢
  cases e : anyOf fun sd : Fin f.places → Salt => b.drop 19 = joined sd with
  | none =>
    rw [need_neg (p := b.length = 19 + 48 * f.places) fun l => by
      obtain ⟨x, hx⟩ := joined_surj (n := 384) (m := f.places) (k := 48) (b := b.drop 19) rfl (by rw [List.length_drop]; omega)
      exact anyOf_none.1 e x hx.symm]
    exact ⟨rfl, .inl ⟨rfl, left⟩⟩
  | some sd =>
    have eb := anyOf_spec e
    have l : b.length = 19 + 48 * f.places := by have := congrArg List.length eb; rw [List.length_drop, joined_length] at this; omega
    have J := p.counts
    have S := sums (W.K.reads W.g 0 W.drawn) W.a W.t pid P.S (b := y.first) (by omega) c2 cm sum sd
    have M := (hw pid y.first y.count sd).trans (congrArg (fun r => (r.1, put r.2)) (eval_take W.g k pid y.first y.count has.1 kb sd))
    rw [anyOf_eq (x := sum) ⟨sb, rfl⟩ fun x hx => sumVals_inj c2 hx.1 sb hx.2]
    simp only [need_pos l, must_some, ok_bind, pure_eq, bare_at, bareP, p.set.2.1, p.names.2.2.1, seatsOf_seats W.fit p.set.1, unless_ok,
      onPass_ok, hashOf_bits, eb, H.signer.1] at nd ⊢
    have block := H.setBlock T perm has.name none
    split at S
    · rename_i all
      rw [if_pos all] at M
      rw [ev_onReply_some _ _ _ _ M, ev_bind, ev_openly _ hh (.each fun _ => .map _ (.H _)), ev_pure]
      rw [S] at nd ⊢
      simp only [ok_bind, unless_ok, eval_each, eval_map, eval_H] at nd ⊢
      have pad (l) : (padsOf y.count (W.g (.inr (.inl (.commit pid y.first y.count (P.S l) (sd l))))).2).getD 0 =
          (padAt W.g pid y.first y.count P.S cm sd l).getD 0 := by
        have := all l
        unfold padAt at this ⊢
        dsimp only at this ⊢
        split at this
        · rw [if_pos ‹_›]
        · cases this
      refine ⟨congrArg (fun x => (some [], ({ bare { K with blocks := rest } with free := K.free.map bareA ++ x } : Keeper))) ?_ |>.trans
        (by simp only [done, bare, List.map_append]; rfl), .inr ⟨_, rfl, block.release ?_ nd⟩⟩
      · rw [show hashOf (bare { K with blocks := rest }).pools[q]!.pid = pid by rw [bare_at]; exact p.names.2.2.1 ▸ hashOf_bits pid]
        simp only [pad]
        refine List.ext_getElem (by simp [upTo, first_length _ c2]) fun j h1 h2 => ?_
        have : j < y.count := by simpa [upTo] using h2
        simp [upTo, bareA, getElem!_pos, first_length _ c2, this]
      · rw [filter_first, upTo_eq_first c2 (x := fun t => _) fun _ _ => rfl]
        exact rel_first fun t ht => ⟨P, has.same rfl rfl, rfl, rfl, show y.first + t.val < 4096 by omega, rfl, first_get _ t ht, rfl, dr t ht⟩
    · rename_i all
      obtain ⟨u, S⟩ := S
      rw [if_neg all] at M
      rw [ev_onReply_none _ _ _ _ M, S]
      exact ⟨rfl, .inr ⟨_, rfl, block⟩⟩
end Refine.Ogive.Play.Opens
