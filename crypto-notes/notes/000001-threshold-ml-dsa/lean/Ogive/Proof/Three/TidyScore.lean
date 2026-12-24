import Ogive.Proof.Three.TidyLists
/-! # Lists stay tidy: Score, and all calls -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Finset Function Common Three.Front
set_option maxRecDepth 8000
variable {Γ : Setting} {v : Way} {a : Rho × Mat} {x₀ : Option Pair} {β β' : Books Γ} {e e' : Extra Γ} {i : Γ.Party} {d₁ : Hash} {P : Pool Γ}

theorem startOf_prefix (h : β.stages (i, d₁) <+: β'.stages (i, d₁)) {t : ℕ} (k : t ≤ (β.stages (i, d₁)).length) : startOf β' i d₁ t = startOf β i d₁ t := by
  cases t with
  | zero => rfl
  | succ t => simp only [startOf]; rw [prefix_get h (List.getElem?_eq_getElem k), List.getElem?_eq_getElem k]
theorem startOf_length : startOf β i d₁ (β.stages (i, d₁)).length = covered' β i d₁ := by
  unfold covered'
  rw [List.getLast?_eq_getElem?]
  cases h : (β.stages (i, d₁)).length with
  | zero => rw [List.length_eq_zero_iff.1 h]; rfl
  | succ t => rfl
theorem picked_length {l : List Attempt} {start n places} (h : Picked l start n places) : places.length ≤ n := by
  have : (places.map (·.1)).toFinset ⊆ Finset.Ico start (start + n) := fun m hm => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hm); exact Finset.mem_Ico.2 ⟨(h.2 z hz).1, (h.2 z hz).2.1⟩
  have k := card_le_card this
  rwa [List.toFinset_card_of_nodup (h.1.imp ne_of_lt), List.length_map, Nat.card_Ico, Nat.add_sub_cancel_left] at k
variable {l : Listed (Ask .three Γ)} {rq : Request Γ} {done : ℕ} {y : Scored Γ}
/-- An entry after a Score is an old one, or the new one at the end. -/
theorem stage_cases {x t z} (h : ((noteStage β i d₁ y).stages x)[t]? = some z) :
    (β.stages x)[t]? = some z ∨ x = (i, d₁) ∧ t = (β.stages (i, d₁)).length ∧ z = y := by
  simp only [noteStage] at h
  by_cases k : x = (i, d₁)
  · subst k; rw [update_self] at h; exact (get_snoc h).imp_right fun h => ⟨rfl, h⟩
  · rw [update_of_ne k] at h; exact .inl h
theorem stage_new : ((noteStage β i d₁ y).stages (i, d₁))[(β.stages (i, d₁)).length]? = some y := by simp [noteStage]
theorem done_eq (pre : Pre β e (.score i d₁ rq)) (s : Scores β i d₁ l rq done y) : done = covered' β i d₁ := by
  obtain ⟨_, -, -, -, -, -, h⟩ := pre
  have b := s.begun
  unfold covered'
  cases rq with
  | first => rw [h.1]; exact b.2
  | later => obtain ⟨z, hz, -⟩ := h; rw [Option.mem_def.1 hz]; exact (b z hz).2.2
  | release => exact h.elim
theorem coined_new (t : TidyLists v β e) (li : β.lists (i, d₁) = some l) (pre : Pre β e (.score i d₁ rq)) (s : Scores β i d₁ l rq done y) :
    e.coined (i, d₁) = some y.coin := by
  obtain ⟨_, -, -, -, -, -, h⟩ := pre
  have b := s.begun
  cases rq with
  | first => rw [b.1]; exact h.2
  | later => obtain ⟨z, hz, -⟩ := h; rw [(b z hz).1]; exact (t.stage i d₁ l _ z li (List.getLast?_eq_getElem? ▸ hz)).2.2.2.2.1
  | release => exact h.elim
theorem tidy_score (t : Tidy v β e) (pre : Pre β e (.score i d₁ rq)) (h : β.at i d₁ = some (l, P)) (s : Scores β i d₁ l rq done y) {digs}
    (h₁ : ∀ x, x ≠ (i, d₁) → digs x = e.digs x) : TidyLists v (noteStage β i d₁ y)
      { e with digs := digs, kits := update e.kits (i, l.pid) (rq.sizes.2 + y.st.places.length) } := by
  have b := t.lists
  have li := (at_iff.1 h).1
  have dn := done_eq pre s
  have co := coined_new b li pre s
  obtain ⟨l', m, gv, n₁, n₂, kit, shape⟩ := pre
  obtain rfl : l' = l := Option.some.inj (Option.mem_def.1 m ▸ li)
  have pf (x) : β.stages x <+: (noteStage β i d₁ y).stages x := prefix_update _ _ x
  have le {x t z} (k : (β.stages x)[t]? = some z) : t < (β.stages x).length := (List.getElem?_eq_some_iff.1 k).1
  refine { b with
    empty := fun x k => ?_, stage := fun i' d l u z k m => ?_, first := fun x z m => ?_, later := fun x u z z' m m' => ?_
    kits := fun i' d d' l l'' u u' z z' k k' p m m' ne => ?_, gave := fun x z k => ?_ }
  · have ne : x ≠ (i, d₁) := fun m => by rw [m] at k; exact nomatch li.symm.trans k
    obtain ⟨u₁, u₂, u₃, u₄, u₅, u₆⟩ := b.empty x k
    exact ⟨(update_of_ne ne ..).trans u₁, u₂, u₃, u₄, (h₁ x ne).trans u₅, u₆⟩
  · rcases stage_cases m with m | ⟨m₁, rfl, rfl⟩
    · have := b.stage i' d l u z k m
      rw [startOf_prefix (β := β) (pf _) (le m).le]
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1, this.2.2.2.2.2.2.1,
        this.2.2.2.2.2.2.2.1.trans (le_update (by omega) _), this.2.2.2.2.2.2.2.2⟩
    · cases m₁
      obtain rfl : l = l' := Option.some.inj (k.symm.trans li)
      rw [startOf_prefix (β := β) (pf _) le_rfl, startOf_length, ← dn, s.same, s.ends, s.kit]
      exact ⟨rfl, n₁, dn ▸ n₂, rfl, co, s.picked.1, s.picked.2, by dsimp only; rw [update_self], s.cut⟩
  · rcases stage_cases m with o | ⟨-, o, rfl⟩
    · exact b.first x z o
    · rw [s.same]
      cases rq with
      | first => rw [s.begun.1]; rfl
      | later => obtain ⟨z, hz, -⟩ := shape; rw [List.length_eq_zero_iff.1 o.symm] at hz; cases hz
      | release => exact shape.elim
  · rcases stage_cases m' with o | ⟨rfl, o, rfl⟩
    · have := le o
      rw [prefix_get (pf x) (List.getElem?_eq_getElem (by omega : u < _))] at m
      exact b.later x u z z' ((List.getElem?_eq_getElem _).trans m) o
    · have last : (β.stages (i, d₁)).getLast? = some z := by
        rw [prefix_get (pf _) (List.getElem?_eq_getElem (by omega : u < _))] at m
        rw [List.getLast?_eq_getElem?, ← o, Nat.add_sub_cancel, ← m]; exact List.getElem?_eq_getElem _
      rw [s.same]
      cases rq with
      | first => rw [shape.1] at last; cases last
      | later n kit told =>
        obtain ⟨w, hw, cut⟩ := shape
        obtain rfl : w = z := Option.some.inj (Option.mem_def.1 hw ▸ last)
        exact ⟨(s.begun w hw).2.1, told, rfl, cut⟩
      | release => exact shape.elim
  · have old {d l} {u : ℕ} {z : Scored Γ} (k : β.lists (i, d) = some l) (p : l.pid = l'.pid) (m : (β.stages (i, d))[u]? = some z) : z.st.kit + z.st.places.length ≤ y.st.kit := by
      have := (b.stage i d l u z k m).2.2.2.2.2.2.2.1
      rw [p] at this; rw [s.kit]; omega
    rcases stage_cases m with o | ⟨o₁, o₂, rfl⟩ <;> rcases stage_cases m' with o' | ⟨o₁', o₂', rfl⟩
    · exact b.kits i' d d' l l'' u u' z z' k k' p o o' ne
    · cases o₁'; exact .inl (old k (p.trans (congrArg (·.pid) (Option.some.inj (k'.symm.trans li)))) o)
    · cases o₁; exact .inr (old k' (p.symm.trans (congrArg (·.pid) (Option.some.inj (k.symm.trans li)))) o')
    · cases o₁; cases o₁'; exact (ne (by rw [o₂, o₂'])).elim
  · have ne : x ≠ (i, d₁) := fun m => by rw [m] at k; exact nomatch gv.symm.trans k
    have := b.gave x z k
    rwa [← show (noteStage β i d₁ y).stages x = β.stages x from update_of_ne ne ..] at this
theorem tidyLists (t : Tidy v β e) {x r} (pre : Pre β e x) (h : Next v a x₀ β e x r β' e') (fine : e'.Fine) : TidyLists v β' e' := by
  have g := grows t pre h fine
  have b := t.lists
  cases h with
  | dead h => exact (h fine).elim
  | idle => exact b
  | toss => exact { b with lists := fun _ _ _ k => b.lists' g k }
  | «open» => exact { b with lists := fun _ _ _ k => b.lists' g k }
  | complete => exact { b with lists := fun _ _ _ k => b.lists' g k }
  | take => exact { b with lists := fun _ _ _ k => b.lists' g k }
  | @list i r places P mu d _ _ s len same no =>
    obtain ⟨P₀, m, sit, S, -⟩ := id pre
    have none := live_none b same sit.1 (S ▸ sit.2)
    refine tidy_list t pre len same g (fun d' => ?_) fun dir i' d' l y k u => ?_ <;> by_cases m' : d' = d
    · subst m'
      refine iff_of_false (by rw [none]; nofun) fun ⟨i', l, k, o⟩ => no ?_
      rw [note_same same k] at o; exact (seat_eq s m).1 ▸ S ▸ o
    · exact live_other b m'
    · subst m'; rw [none] at u; cases u
    · exact verdicts_other b dir m' k u
  | @opening i r places P mu d _ y _ s len same yes hy =>
    obtain ⟨P₀, m, sit, S, -⟩ := id pre
    refine tidy_list t pre len same g (fun d' => ?_) fun dir i' d' l y k u => ?_ <;> by_cases m' : d' = d
    · subst m'
      exact iff_of_true (by rw [update_self]; rfl) ⟨i, _, update_self .., by show Books.Opens _ r.S _; rw [S, ← (seat_eq s m).1]; exact yes⟩
    · rw [update_of_ne m']; exact live_other b m'
    · subst m'
      rw [update_self] at u; cases u
      rw [if_pos dir] at hy; rw [note_same same k, List.length_map]; exact hy.1
    · rw [update_of_ne m'] at u; exact verdicts_other b dir m' k u
  | @coin i d c l P h live =>
    refine { b with empty := fun y k => ?_, coined := fun i' d' k => ?_, stage := fun i' d' l u y k m => ?_ }
    · obtain ⟨u₁, u₂, u₃, u₄, u⟩ := b.empty y k
      exact ⟨u₁, u₂, u₃, (update_of_ne (fun m => by rw [m] at k; exact nomatch (at_iff.1 h).1.symm.trans k) ..).trans u₄, u⟩
    · obtain ⟨c', k⟩ := Option.isSome_iff_exists.1 k
      rcases update_some k with ⟨m, -⟩ | ⟨-, u⟩
      · cases m; exact live
      · exact b.coined i' d' (by rw [u]; rfl)
    · have := b.stage i' d' l u y k m
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, g.coined _ _ this.2.2.2.2.1, this.2.2.2.2.2⟩
  | scoreDigest _ _ _ _ _ _ _ h s => exact tidy_score t pre h s fun x k => update_of_ne k ..
  | scoreName _ _ _ _ _ h s => exact tidy_score t pre h s fun _ _ => rfl
  | close _ _ _ _ _ _ _ h s => exact { tidy_score t pre h s (digs := e.digs) fun _ _ => rfl with }
  | releaseDigest _ _ _ _ _ _ _ h => exact tidy_release t pre h (fun x k => update_of_ne k ..) (.inl rfl)
  | releaseLast _ _ _ _ _ _ _ nm h _ _ _ last => exact tidy_release t pre h (fun x k => update_of_ne k ..) (.inr ⟨_, rfl, all_gave t nm h last⟩)
  | releaseName _ _ _ _ h => exact tidy_release t pre h (fun _ _ => rfl) (.inl rfl)
  | releaseEvent _ _ _ _ _ _ h rel =>
    exact tidy_release t pre h (fun _ _ => rfl) (.inr ⟨_, rfl, fun q hq => let ⟨_, k, _⟩ := (rel.2.2 q hq).2; by rw [Option.mem_def.1 k]; rfl⟩)
  | showsNo h | shows h =>
    refine { b with empty := fun y k => ?_, shown := fun x k => (List.mem_cons.1 k).elim (· ▸ pre.1) (b.shown x) }
    obtain ⟨u₁, u₂, u₃, u₄, u₅, u₆, u₇⟩ := b.empty y k
    exact ⟨u₁, u₂, u₃, u₄, u₅, u₆, fun m => (List.mem_cons.1 m).elim (fun m => by rw [m] at k; exact nomatch (at_iff.1 h).1.symm.trans k) u₇⟩
  | _ => exact { b with }
end Ogive.Three.Proof
