import Rime.Estimates.Repair.Proof.Forgery.Plan
import Rime.Proof.Game.CapsLog
open Common.Hop Rime.Model.Caps
noncomputable section
namespace Rime.Estimates.Repair.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Model.Caps
variable {ρ : Row} {W : World ρ.n} {α β : Type}

theorem once_prefix (l : List β) (x : β) : l <+: once l x := by
  unfold once; split
  exacts [List.prefix_refl _, List.prefix_append _ _]
structure Grows (s s' : State ρ W) : Prop where
  (runs : s.runs.map (·.1) <+: s'.runs.map (·.1)) (log : s.log <:+ s'.log) (pairs : s.keys <+: s'.keys)
  (gifts : s.helped <+: s'.helped) (takes : s.restores ≤ s'.restores)
theorem Grows.refl (s : State ρ W) : Grows s s := ⟨List.prefix_refl _, List.suffix_refl _, List.prefix_refl _, List.prefix_refl _, le_rfl⟩
theorem count_party (l : List (Fin ρ.n × β)) (j : Fin ρ.n) : l.countP (·.1 = j) = (l.map (·.1)).countP (· = j) := by
  rw [List.countP_map]; rfl
theorem Grows.within {s s' : State ρ W} {k : Counts} {least : Prop} (h : Grows s s') (w : Within k least s') :
    Within k least s := by
  obtain ⟨⟨r, hr⟩, ⟨l, hl⟩, p, q, t⟩ := h
  obtain ⟨a, ⟨j, hj, b, c⟩, ⟨d, e⟩, f, i, m, n⟩ := w
  refine ⟨?_, ⟨j, hj, b, ?_⟩, ⟨?_, fun gid => ?_⟩, p.length_le.trans f, q.length_le.trans i,
    fun gid x ek => (q.sublist.countP_le).trans (m gid x ek), t.trans n⟩
  · have := congrArg List.length hr; simp at this; omega
  · rw [count_party] at c ⊢; rw [← hr, List.countP_append] at c; omega
  · rw [← hl, List.countP_append] at d; omega
  · obtain ⟨e₁, e₂⟩ := e gid
    rw [← hl, under_append] at e₁ e₂
    rw [List.countP_append] at e₁; rw [contents_append] at e₂
    exact ⟨by omega, (card_le_card subset_union_right).trans e₂⟩
theorem parties_set (l : List (Fin ρ.n × β)) {m : ℕ} {j : Fin ρ.n} {a : β} (b : β) (h : l[m]? = some (j, a)) :
    (l.set m (j, b)).map (·.1) = l.map (·.1) := by
  rw [List.map_set]
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_set]
  split
  · next e =>
    subst e
    obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 h
    simp [lt, e]
  · rfl
def Yields (P : α → Prop) (p : Y (signer ρ W) α) : Prop := Leaves (fun o : Option α => ∀ a ∈ o, P a) p.run
theorem Yields.bind {P : β → Prop} (p : Y (signer ρ W) α) {f : α → Y (signer ρ W) β} (h : ∀ a, Yields P (f a)) : Yields P (p >>= f) :=
  leaves_bind (P := fun _ => True) (leaves_true p.run) fun o _ => by
    cases o with
    | none => exact fun _ e => nomatch e
    | some a => exact h a
theorem Yields.pure {P : α → Prop} {a : α} (h : P a) : Yields (W := W) P (Pure.pure a) := by rintro _ ⟨⟩; exact h
theorem Yields.getD {P : α → Prop} {p : Y (signer ρ W) α} (h : Yields P p) {a : α} (ha : P a) : Leaves P ((·.getD a) <$> p.run) :=
  leaves_bind h fun o e => by
    cases o with
    | none => exact ha
    | some b => exact e b rfl
theorem answer_grows (d : ℕ) (y : Move ρ W) (s : State ρ W) : Leaves (fun r => Grows s r.2) (answer d y s) := by
  have same : Grows s s := Grows.refl s
  cases y with
  | name p => show Grows s _; split <;> exact { same with }
  | start j =>
    simp only [answer]
    split
    · split
      · exact leaves_map _ fun o => { same with runs := by simp }
      · exact same
    · exact same
  | deliver m r =>
    simp only [answer]
    split
    · next h => exact leaves_map _ fun o => { same with runs := by rw [parties_set _ _ h] }
    · exact same
  | recover j r =>
    simp only [answer]
    split
    · split
      · exact leaves_map _ fun o => { same with }
      · exact same
    · exact same
  | ack j gid =>
    simp only [answer]
    split
    · exact leaves_bind (leaves_true _) fun o _ => leaves_map _ fun _ => same
    · exact same
  | request m y =>
    simp only [answer]
    split
    · exact leaves_map _ fun _ => { same with log := List.suffix_append _ _ }
    · exact same
  | requestRepair k r q =>
    exact Yields.getD (.bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ =>
      .pure { same with pairs := once_prefix .. }) same
  | help m q ek =>
    simp only [answer]
    split
    · split
      · exact leaves_map _ fun _ => { same with gifts := by dsimp only; split; exacts [once_prefix .., List.prefix_refl _] }
      · exact same
    · exact same
  | restore k r q l =>
    exact Yields.getD (.bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ =>
      .bind _ fun _ => .pure { same with pairs := once_prefix .., takes := Nat.le_succ _ }) same
  | recoverDevice k r q b =>
    exact Yields.getD (.bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .pure { same with }) same
theorem answer_over (d : ℕ) (k : Counts) (least : Prop) (y : Move ρ W) {s : State ρ W} (h : ¬ Within k least s) :
    Leaves (fun r => ¬ Within k least r.2) (answer d y s) :=
  by simpa using leaves_bind (P' := fun r => ¬ Within k least r.2) (f := pure) (answer_grows d y s) fun r g w => h (g.within w)
theorem final_over (k : Counts) (least : Prop) (c : Win) (f : Forgery (setting ρ W)) {s : State ρ W} (h : ¬ Within k least s) :
    Leaves (· = false) (final k least c f s) := by
  unfold final
  cases s.description with
  | none => exact rfl
  | some p =>
    refine leaves_bind (leaves_true _) fun o _ => ?_
    cases o with
    | none => exact rfl
    | some g => exact leaves_bind (leaves_true _) fun a _ => leaves_bind (leaves_true _) fun b _ => decide_eq_false fun w => h w.2.2

theorem Logs.quiet {l l' : Log ρ W} (h : Logs l l') : Model.Caps.quiet (G := setting ρ W) l = Model.Caps.quiet l' := by
  have e := h.same.symm
  unfold Model.Caps.quiet
  convert e using 2 <;> (funext ⟨_, _, n⟩; cases n <;> rfl)
theorem offers_append (l l' : Log ρ W) : offers (l ++ l') = offers l + offers l' := List.countP_append
theorem room_offer {l : Log ρ W} (gid : Dig) (h : offers l < W.qOff) : (room (G := setting ρ W) l gid).offer := by
  refine decide_eq_true (lt_of_eq_of_lt ?_ h)
  exact List.countP_congr fun ⟨_, _, n⟩ _ => by cases n <;> rfl
theorem Fits.commits {k : Counts} {l : Log ρ W} (h : Fits k l) (gid : Dig) {p : Fin ρ.n × Note (setting ρ W) → Bool}
    (hp : ∀ y, p y → y.2 = .commit) : (under (G := setting ρ W) l gid).countP p ≤ k.qC :=
  (List.countP_mono_left fun y _ e => by rw [hp y e]).trans (h.2 gid).1
namespace Plan
theorem stays : Stays := fun _ _ g k _ d y _ h => fixed_leaves g (answer_over d k False y h)
theorem loses : Loses := fun _ _ g k _ c f _ h => by
  by_contra e
  exact Bool.noConfusion (fixed_leaves g (final_over k False c f h) true e)
theorem room' : Room := fun ρ W _ k ⟨u₁, u₂, u₃, u₄, u₅⟩ => by
  refine ⟨fun s h => (not_not.1 h).2.2.1, fun s j o h => ?_, fun l l' gid h => ⟨fun n w => ?_, fun n j m w => ?_, fun j S c msg w => ?_⟩⟩
  · obtain ⟨a, ⟨i, -, b, c⟩, -⟩ := not_not.1 h
    refine ⟨by simp at a; omega, ?_⟩
    rintro rfl
    obtain rfl := b.resolve_left id
    simp only [List.countP_append, List.countP_singleton, decide_true, if_true] at c
    omega
  · have a := w.1; have b := h.twice
    rw [offers_append] at a
    exact room_offer gid (by omega)
  · refine room_commit h.quiet u₄ (le_trans ?_ (w.commits gid (p := (·.2 = .commit)) fun _ => of_decide_eq_true))
    rw [under_append, List.countP_append, add_comm]
    refine Nat.add_le_add (List.countP_pos_iff.2 ⟨(j, .commit), mem_under.2 m, by simp⟩) ?_
    exact List.countP_mono_left fun ⟨_, n⟩ _ => by cases n <;> simp
  · exact room_bind h.quiet u₅ (contents_bind l gid j S c msg ▸ (w.2 gid).2)
theorem logged : Logged := fun ρ W l l' h => by
  have b := h.twice
  refine ⟨fun n => ⟨?_, ?_⟩, fun n gid j o => ⟨?_, ?_⟩⟩
  · rw [List.filter_append, List.filter_append, h.same]
  · rw [offers_append, offers_append]; omega
  · rw [List.filter_cons_of_neg (by simp), List.filter_append, List.filter_append, h.same]
  · rw [show offers ((gid, j, .offer) :: (n ++ l')) = offers (n ++ l') + 1 from List.countP_cons_of_pos rfl,
      offers_append, offers_append]; omega
end Plan
end Rime.Estimates.Repair.Model
