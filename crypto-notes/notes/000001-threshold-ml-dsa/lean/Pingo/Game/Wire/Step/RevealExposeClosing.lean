import Pingo.Game.Wire.Step.RevealBase
import Pingo.Game.Wire.Step.RevealExposeHash
import Pingo.Game.Wire.Tables

/-! # Pingo: the test whether an opening completes a content -/
noncomputable section
namespace Pingo.Game.Expose
open Classical Finset Function
open Common Common.Threshold Coin Relation Pingo.Ledger
variable {Γ : Family} {X : Ctx Γ} {h : Ghost Γ} {s : Mir Γ} {L : Rec Γ} {J : Job Γ} {p : Place Γ}

/-- The value under a commitment of party `i`, read from its input. -/
def sdOf (pid : Dig) (b : Serial) (i : Party Γ) : Option (Point Γ) → Option Sd
  | some (.commit pid' b' i' sd) => if (pid', b', i') = (pid, b, i) then some sd else none
  | _ => none
theorem sdOf_some {pid b i sd} {o : Option (Point Γ)} (e : sdOf pid b i o = some sd) : o = some (.commit pid b i sd) := by
  unfold sdOf at e
  split at e
  · split_ifs at e with q; cases q; cases e; rfl
  · cases e
theorem sdOf_commit (pid b sd) (i : Party Γ) : sdOf pid b i (some (.commit pid b i sd)) = some sd := if_pos rfl

/-- What the result of the test says, for the opening of place `p`. -/
def Closes (J : Job Γ) (X : Ctx Γ) (s : Mir Γ) (L : Rec Γ) (p : Place Γ) : Option Cells → Prop
  | none => (∀ l, J.Y.S l ∉ X.C → Γ.Active J.b l → l ≠ p → s.book.opened J.ct l) → ∃ a, L.Later fun L' =>
      ¬ ∃ sd, L'.Gave (.commit J.pid J.b (J.Y.S (Γ.seat p J.b a)) sd) (J.cm a)
  | some c => s.book.live J.pid = some J.tr ∧
      (∀ l, J.Y.S l ∉ X.C → s.book.bound J.ct l ∧ (Γ.Active J.b l → l ≠ p → s.book.opened J.ct l)) ∧ ∃ sum sd,
      L.Gave (.sum J.pid J.b sum) J.d ∧ (∀ a, L.Gave (.commit J.pid J.b (J.Y.S (Γ.seat p J.b a)) (sd a)) (J.cm a)) ∧
      ∀ k < J.Y.size, nonceCells X.p.key s.truth J.pid J.b p k + c k = openedOn X.g J.Y p J.pid J.b k sd sum

/-- The state of an active place other than `p` is not hidden, once all honest ones have opened. -/
theorem shown (H : X.Held h s L) (pl : s.ledger.place J.ct = some (J.pid, J.b, J.Y))
    (o : ∀ l, J.Y.S l ∉ X.C → Γ.Active J.b l → l ≠ p → s.book.opened J.ct l) {q} (ac : Γ.Active J.b q) (ne : q ≠ p) (sd : Sd) :
    ¬ ∃ Y ∈ s.ledger.layout J.pid, ∃ j, Y.S j = J.Y.S q ∧ s.ledger.Has (.commit J.pid J.b j) ∧ s.truth.sd J.pid J.b j = sd ∧
      ¬ s.ledger.Opened J.pid J.b j := by
  rintro ⟨Y, e, j, ej, c, -, n⟩
  cases (place_layout pl).symm.trans e
  cases J.Y.S.injective ej
  obtain ⟨Y', e', hon, -⟩ := H.legal.backed c
  cases e.symm.trans e'
  obtain ⟨z, m⟩ := (H.names.opened _ _).1.1 (o q hon ac ne)
  exact n ⟨_, _, z, pl, m⟩
/-- If all other honest active places have opened and the gates to `p` are sent, all honest signers are bound. -/
theorem all_bound (H : X.Held h s L) (pl : s.ledger.place J.ct = some (J.pid, J.b, J.Y)) (rp : s.book.replied J.ct p)
    (gt : p ∈ Γ.keepers J.b → ∀ l, J.Y.S l ∉ X.C → ¬ Γ.Active J.b l → s.book.gated J.ct l p)
    (o : ∀ l, J.Y.S l ∉ X.C → Γ.Active J.b l → l ≠ p → s.book.opened J.ct l) (l) (hl : J.Y.S l ∉ X.C) :
    s.ledger.Has (.bind J.ct l) := by
  by_cases ac : Γ.Active J.b l
  · by_cases e : l = p
    · exact e ▸ ((H.names.replied _ _).2 rp).1
    · exact ((H.names.replied _ _).2 ((H.names.opened _ _).2 (o l hl ac e)).1).1
  · obtain ⟨q, kq, hq⟩ := exists_honest_keeper X.row X.few J.Y J.b
    by_cases e : q = p
    · exact (H.legal.backed ((H.names.gated _ _ _).1 (gt (e ▸ kq) l hl ac))).1
    · exact ((H.names.opened _ _).2 (o q hq (active_of_keeper kq) e)).2 _ pl kq l hl ac

theorem tri_ite {α : Type} {c : Prop} [Decidable c] {m m' : M Γ α} {Q} (a : c → X.Tri m s L Q) (b : ¬ c → X.Tri m' s L Q) :
    X.Tri (if c then m else m') s L Q := by
  split; exacts [a ‹_›, b ‹_›]
theorem steady_pad {c : Prop} [Decidable c] (u : Pad 10) (pid b i sd k) :
    Steady (if c then pure u else M.other X.C X.p.key X.part (.pad pid b i sd k) : M Γ (Pad 10)) := by
  split; exacts [.pure _, .other ..]
/-- The pads of one attempt. -/
theorem pads (hc : Calls) (hu : Unmoved) (H : X.Held h s L) (sd : Slot Γ → Sd) (k : Serial) (u : Pad 10)
    (safe : ∀ a, Γ.seat p J.b a ≠ p → ¬ s.Hit X.C (.pad J.pid J.b (J.Y.S (Γ.seat p J.b a)) (sd a) k)) :
    X.Tri ((List.finRange Γ.row.active).mapM fun a => if Γ.seat p J.b a = p then pure u else
      M.other X.C X.p.key X.part (.pad J.pid J.b (J.Y.S (Γ.seat p J.b a)) (sd a) k)) s L fun l s' L' =>
      X.Held h s' L' ∧ Quiet X.C s L s' L' ∧ l.sum = ∑ a, if Γ.seat p J.b a = p then u else
        show Pad 10 from X.g (.other (.pad J.pid J.b (J.Y.S (Γ.seat p J.b a)) (sd a) k)) := by
  refine Ctx.Tri.mapM_range (v := fun _ => 0) (fun n v s' L' => X.Held h s' L' ∧ Quiet X.C s L s' L' ∧ ∀ a : Slot Γ, a.val < n →
    v a = if Γ.seat p J.b a = p then u else show Pad 10 from X.g (.other (.pad J.pid J.b (J.Y.S (Γ.seat p J.b a)) (sd a) k)))
    ⟨H, .refl, by simp⟩ (fun i v s' L' ⟨H', q, e⟩ => ?_) (fun v s' L' ⟨H', q, e⟩ => ⟨H', q, ?_⟩)
    fun _ => steady_pad ..
  · have next (w : Pad 10) (hw : w = if Γ.seat p J.b i = p then u else
        show Pad 10 from X.g (.other (.pad J.pid J.b (J.Y.S (Γ.seat p J.b i)) (sd i) k))) (a : Slot Γ) (ha : a.val < i.val + 1) :
        update v i w a = if Γ.seat p J.b a = p then u else
          show Pad 10 from X.g (.other (.pad J.pid J.b (J.Y.S (Γ.seat p J.b a)) (sd a) k)) := by
      by_cases ai : a = i
      · subst ai; rw [update_self, hw]
      · rw [update_of_ne ai]; exact e a (by have := Fin.val_ne_of_ne ai; omega)
    split_ifs with c
    · exact .pure ⟨H', q, next u (if_pos c).symm⟩
    · exact .other hc hu H' (.inr (q.hit ▸ safe i c)) fun s'' L'' H'' q' _ => ⟨H'', q.trans q', next _ (if_neg c).symm⟩
  · rw [List.sum_ofFn]; exact sum_congr rfl fun a _ => e a a.2
/-- The opened sums less the cells of `p`. -/
theorem sums (hc : Calls) (hu : Unmoved) (H : X.Held h s L) (sd : Slot Γ → Sd) (u sum : Cells)
    (safe : ∀ a k, Γ.seat p J.b a ≠ p → ¬ s.Hit X.C (.pad J.pid J.b (J.Y.S (Γ.seat p J.b a)) (sd a) k)) :
    X.Tri ((List.finRange J.Y.size).mapM fun k => do
      let v ← (List.finRange Γ.row.active).mapM fun a => if Γ.seat p J.b a = p then pure (u (k.castLE J.Y.size.2.le)) else
        M.other X.C X.p.key X.part (.pad J.pid J.b (J.Y.S (Γ.seat p J.b a)) (sd a) (k.castLE J.Y.size.2.le))
      pure (sum (k.castLE J.Y.size.2.le) - v.sum)) s L fun l s' L' =>
      X.Held h s' L' ∧ Quiet X.C s L s' L' ∧ ∀ k < J.Y.size, l.getD k 0 = sum k - ∑ a, if Γ.seat p J.b a = p then u k else
        show Pad 10 from X.g (.other (.pad J.pid J.b (J.Y.S (Γ.seat p J.b a)) (sd a) k)) := by
  refine Ctx.Tri.mapM_range (v := fun _ => 0) (fun n v s' L' => X.Held h s' L' ∧ Quiet X.C s L s' L' ∧
    ∀ k : Fin J.Y.size, k.val < n → v k = sum (k.castLE J.Y.size.2.le) - ∑ a, if Γ.seat p J.b a = p then u (k.castLE J.Y.size.2.le) else
      show Pad 10 from X.g (.other (.pad J.pid J.b (J.Y.S (Γ.seat p J.b a)) (sd a) (k.castLE J.Y.size.2.le))))
    ⟨H, .refl, by simp⟩ (fun i v s' L' ⟨H', q, e⟩ => ?_) (fun v s' L' ⟨H', q, e⟩ => ⟨H', q, fun k hk => ?_⟩)
    fun _ => .seq (.maps (fun _ => steady_pad ..) _) fun _ => .pure _
  · refine (pads hc hu H' sd _ _ fun a c => q.hit ▸ safe a _ c).seq fun l s'' L'' ⟨H'', q', e'⟩ =>
      .pure ⟨H'', q.trans q', fun k hk => ?_⟩
    by_cases ki : k = i
    · subst ki; rw [update_self, e']
    · rw [update_of_ne ki]; exact e k (by have := Fin.val_ne_of_ne ki; omega)
  · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_ofFn]
    exact e ⟨k, hk⟩ hk

theorem opened_eq {ι A : Type} [Fintype ι] [AddCommGroup A] {P : ι → Prop} [DecidablePred P] {a₀ : ι} (only : ∀ a, P a ↔ a = a₀)
    {c u : A} (S : A) {f f' : ι → A} (e₀ : u = c + f' a₀) (e : ∀ a, ¬ P a → f a = f' a) :
    c + (S - ∑ a, if P a then u else f a) = S - ∑ a, f' a := by
  have : ∑ a, (if P a then u else f a) = ∑ a, (f' a + if a = a₀ then c else 0) := sum_congr rfl fun a _ => by
    by_cases q : a = a₀
    · rw [if_pos ((only a).2 q), if_pos q, e₀, q, add_comm]
    · rw [if_neg (mt (only a).1 q), if_neg q, add_zero, e a (mt (only a).1 q)]
  rw [this, sum_add_distrib, sum_ite_eq', if_pos (mem_univ _)]; abel

theorem closing (hc : Calls) (hu : Unmoved) (K : J.Known X h s L) (H : X.Held h s L) (nb : ¬ Broken X.C s L)
    (pl : s.ledger.place J.ct = some (J.pid, J.b, J.Y)) (rp : s.book.replied J.ct p)
    (gt : p ∈ Γ.keepers J.b → ∀ l, J.Y.S l ∉ X.C → ¬ Γ.Active J.b l → s.book.gated J.ct l p) :
    X.Tri (M.closing X.C X.p.key X.part J.Y J.pid J.ct J.b p) s L fun r s' L' =>
      X.Held h s' L' ∧ Quiet X.C s L s' L' ∧ Closes J X s L p r := by
  have one := H.single nb
  obtain ⟨-, y, hy, ac, tr, mu, cm, x, sum, gc, gs, own⟩ := (H.names.replied _ _).2 rp
  cases pl.symm.trans hy
  cases one _ _ _ K.content gc
  have e1 := H.tabs.source one K.content id
  have e2 := H.tabs.source one gs id
  unfold M.closing
  refine Ctx.Tri.book_seq ?_
  rw [e1]; dsimp only; rw [e2]; dsimp only
  change X.Tri (if _ ∧ _ ∧ _ ∧ ∀ a, Γ.seat p J.b a ≠ p →
    (sdOf J.pid J.b (J.Y.S (Γ.seat p J.b a)) (s.book.source (J.cm a))).isSome then _ else _) s L _
  refine tri_ite (fun c => ?_) fun c => ?_
  · obtain ⟨lv, -, bd, sm⟩ := c
    obtain ⟨z, rz⟩ := (H.names.replied _ _).1.1 rp
    obtain ⟨-, y, hy, -, tw, cm⟩ := H.legal.backed rz
    cases pl.symm.trans hy
    refine Ctx.Tri.map ((sums hc hu H (fun a => (sdOf J.pid J.b (J.Y.S (Γ.seat p J.b a)) (s.book.source (J.cm a))).getD 0)
      (s.book.padded J.pid J.b p) sum fun a k ne => shown H pl (fun l hl => (bd l hl).2) (active_seat ..) ne _).mono
      fun l s' L' ⟨H', q, e⟩ => ⟨H', q, lv, bd, sum, fun a => if Γ.seat p J.b a = p then s.truth.sd J.pid J.b p else
        (sdOf J.pid J.b (J.Y.S (Γ.seat p J.b a)) (s.book.source (J.cm a))).getD 0, gs, fun a => ?_, fun k hk => ?_⟩)
    · dsimp only
      by_cases q : Γ.seat p J.b a = p
      · rw [if_pos q, q, own a q]; exact H.tabs.cm _ _ _ _ K.layout cm
      · obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (sm a q)
        rw [if_neg q, e]; exact H.tabs.of_source (sdOf_some e)
    · obtain ⟨a₀, e₀⟩ := ac
      obtain ⟨m, pd⟩ := H.tabs.pad _ _ k _ _ K.layout (tw k hk)
      obtain ⟨Y', e', -, -, -, lf⟩ := H.legal.backed cm
      cases K.layout.symm.trans e'
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 ((H.tabs.att _ _ _ _).2 (lf k hk))
      have only a : Γ.seat p J.b a = p ↔ a = a₀ := ⟨fun e => seat_injective X.row p J.b (e.trans e₀.symm), fun e => e ▸ e₀⟩
      refine (congrArg (_ + ·) (e k hk)).trans (opened_eq only _ ?_ fun a ne => by dsimp only; rw [if_neg ne])
      dsimp only
      rw [if_pos e₀, e₀, pd t ht, nonceCells, ht]
      exact congrArg (_ + ·) (H.tabs.mints _ _ m)
  · refine .pure ⟨H, .refl, fun o => ?_⟩
    have all := all_bound H pl rp gt o
    have lv := H.names.live_of_bound H.tabs.mints one X.row X.few pl K.content all
    obtain ⟨a, ne, n⟩ : ∃ a, Γ.seat p J.b a ≠ p ∧
        ¬ (sdOf J.pid J.b (J.Y.S (Γ.seat p J.b a)) (s.book.source (J.cm a))).isSome := by
      by_contra n
      exact c ⟨lv, rfl, fun l hl => ⟨(H.names.bound _ _).1.2 (all l hl), o l hl⟩, fun a ne => by_contra fun q => n ⟨a, ne, q⟩⟩
    refine ⟨a, fun L' r nc once ⟨sd, m⟩ => n ?_⟩
    have m := m.early once nc r (Rec.saw_note K.note (by simp))
    rw [H.tabs.source one m (shown H pl o (active_seat ..) ne sd), sdOf_commit]; rfl
end Pingo.Game.Expose
