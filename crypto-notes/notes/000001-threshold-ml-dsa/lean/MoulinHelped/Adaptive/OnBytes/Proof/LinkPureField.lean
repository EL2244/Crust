-- Counterpart under static corruption: `MoulinHelped.Proof.LinkPureField`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPureBytes
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Pure
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte MoulinHelped.Adaptive.OnBytes.Byte MoulinHelped.Adaptive.OnBytes.Linking.Keep
attribute [local instance] noBad
variable {G : Setup} {t : Task G} {F F' : List (Field G)} {f f' : Field G} {i j : Party G}

def Lists : Field G → Prop | .nonces | .list _ | .echo .. => True | _ => False
def Fine (t : Task G) (wave : Bool) (F : List (Field G)) : Prop := ∀ f, F.find? Field.Tags = some f →
  Small (text (nameOf' f)) ∧ (∀ j ∈ f.senders t, j ∈ t.partyList ++ t.receiverList) ∧ (∀ i, ∀ j ∈ f.targets t i, j ∈ t.partyList ++ t.receiverList) ∧
  if f matches .batched .. then F = [f] ∧ (wave ∨ t.receivers = ∅) else ∀ f' ∈ F, Lists f' → f' = f
theorem small_text {w : String} (h : w.length < 100 := by decide) : Small (text w) := by
  rw [Small, text, List.length_map, String.length_toList]; omega
theorem fine_nil {w} : Fine t w [] := fun _ h => by simp at h
theorem fine_echo {w name by' to' a b} {pre post : List (Field G)} (h : Small (text name)) (h1 : ∀ j ∈ by', j ∈ t.partyList ++ t.receiverList)
    (h2 : ∀ j ∈ to', j ∈ t.partyList ++ t.receiverList) (p : ∀ f ∈ pre, ¬ Lists f ∧ Field.Tags f = false) (p' : ∀ f ∈ post, ¬ Lists f) :
    Fine t w (pre ++ .echo name by' to' a b :: post) := fun f e => by
  rw [List.find?_append, List.find?_eq_none.2 (fun x m => by simp [(p x m).2]), Option.none_or, List.find?_cons_of_pos (by rfl)] at e
  cases e
  refine ⟨h, h1, fun i j m => h2 j (List.mem_of_mem_erase m), ?_⟩
  simp only [Bool.false_eq_true, if_false, List.mem_append, List.mem_cons]
  rintro f' (m | rfl | m) l
  exacts [absurd l (p _ m).1, rfl, absurd l (p' _ m)]
theorem fine_spread {w : Bool} {name x} (h : Small (text name)) (n : w ∨ t.receivers = ∅) : Fine t w [.batched name x] := fun f e => by
  cases e
  exact ⟨h, fun j m => List.mem_append_left _ m, fun i j m => List.mem_append_left _ (List.mem_of_mem_erase m), by simp [n]⟩
theorem fine_none {w} (h : ∀ f ∈ F, Field.Tags f = false) : Fine t w F := fun f e => by
  have := List.find?_some e; rw [h f (List.mem_of_find?_eq_some e)] at this; cases this
theorem fine_flights : ∀ F ∈ t.rounds, Fine t false F := by
  have a : ∀ j ∈ t.partyList, j ∈ t.partyList ++ t.receiverList := fun j m => List.mem_append_left _ m
  have b : ∀ j ∈ t.receiverList, j ∈ t.partyList ++ t.receiverList := fun j m => List.mem_append_right _ m
  have c : ∀ j ∈ t.partyList ++ t.receiverList, j ∈ t.partyList ++ t.receiverList := fun j m => m
  have one {name by' to' x y} (h : Small (text name)) (h1) (h2) : Fine t false [.echo name by' to' x y] :=
    fine_echo (pre := []) h h1 h2 (by simp) (by simp)
  have ch : ∀ F ∈ checkRounds t, Fine t false F := by
    simp only [checkRounds, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨fine_none (by simp [Field.Tags]), fine_none (by simp [Field.Tags]), fine_none (by simp [Field.Tags]),
      fine_none (by simp [Field.Tags]), fine_none (by simp [Field.Tags]), one small_text a a, one small_text a a⟩
  have sh (l : List ℕ) : ∀ F ∈ l.map fun n => [Field.sum t.dealers [(false, n)]], Fine t false F := by
    simp only [List.mem_map]; rintro _ ⟨n, -, rfl⟩; exact fine_none (by simp [Field.Tags])
  have ts {s : List (Party G)} (h : ∀ j ∈ s, j ∈ t.partyList ++ t.receiverList) (n : ℕ) : ∀ F ∈ tagTestRounds s n, Fine t false F := by
    simp only [tagTestRounds, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨one small_text h h, one small_text h h, one small_text h h, one small_text h h⟩
  have kp : ∀ j ∈ Packed.dealtTo t true, j ∈ t.partyList ++ t.receiverList := fun j m =>
    a j ((mem_sort _).2 (t.holders_subset ((mem_sort _).1 m)))
  rcases t with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> simp only [Task.rounds, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  · exact ⟨⟨⟨⟨⟨⟨fine_none (by simp [Field.Tags]), fine_none (by simp [Field.Tags]),
      fine_echo (pre := [_]) (name := "dealt") small_text a a (by simp [Lists, Field.Tags]) (by simp)⟩, sh _⟩, ch⟩, fine_none (by simp [Field.Tags]),
      one small_text a a, fine_spread (name := "Tz") small_text (.inr rfl), one small_text a a⟩, ts a _⟩, one small_text a a⟩
  · exact ⟨⟨⟨⟨fine_none (by simp [Field.Tags]), fine_none (by simp [Field.Tags]),
      fine_echo (pre := [_]) (name := "dealt") small_text a a (by simp [Lists, Field.Tags]) (by simp [Lists]), fine_none (by simp [Field.Tags])⟩, sh _⟩, ch⟩,
      fine_spread (name := "load") small_text (.inr rfl), one small_text a a, fine_none (by simp [Field.Tags])⟩
  · refine ⟨?_, ?_, fine_echo (pre := [_]) (name := "dealt") small_text a kp (by simp [Lists, Field.Tags]) (by simp [Lists]), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fine_echo (pre := [_, _]) (name := "held") small_text a kp (by simp [Lists, Field.Tags]) (by simp), ?_, ?_, ?_, ?_, ?_,
      one small_text a kp, one small_text a kp⟩
    all_goals exact fine_none (by simp [Field.Tags])
  · exact ⟨⟨⟨fine_none (by simp [Field.Tags]), fine_none (by simp [Field.Tags]), one small_text c c, fine_none (by simp [Field.Tags])⟩,
      ts b _⟩, one small_text b b⟩
theorem briefly_tags (tr live n : ℕ) : ((fastRounds t tr live).getD n []).find? Field.Tags = none := by
  rcases n with _ | _ | _ | _ | n <;> rfl
theorem fine_at (n tr st live taken : ℕ) {short : Bool} : Fine t (tr ≠ 0) (fieldsAt t n tr st live taken short) := by
  have a : ∀ j ∈ t.partyList, j ∈ t.partyList ++ t.receiverList := fun j m => List.mem_append_left _ m
  have one {name x y} (h : Small (text name)) : Fine t true [.echo name t.partyList t.partyList x y] := fine_echo (pre := []) h a a (by simp) (by simp)
  unfold fieldsAt; split_ifs with c u
  · rw [List.getD_eq_getElem?_getD]
    cases e : t.rounds[n]? with
    | none => exact fine_nil
    | some F => simpa [c] using fine_flights F (List.mem_of_getElem? e)
  · exact fun f e => by rw [briefly_tags] at e; cases e
  · rw [decide_eq_true c]
    rcases n - st with _ | _ | _ | _ | _ | _ | m
    exacts [one small_text, fine_spread (name := "w") small_text (.inl rfl), one small_text, one small_text, one small_text,
      fine_none (by simp [onlineRounds, Field.Tags]), fine_nil]
theorem size_inj {a b : ℕ} (h : Form.size [(false, a)] = Form.size [(false, b)]) : a = b := by simp [Form.size, width] at h; omega
theorem form_same {n tr st live taken live' taken' short} (h : (fieldsAt t n tr st live taken short).find? Field.Tags = some f)
    (h' : (fieldsAt t n tr st live' taken' short).find? Field.Tags = some f') (e : (formOf t j f).size = (formOf t j f').size) : f = f' := by
  unfold fieldsAt at h h'; split_ifs at h h' with c u
  · exact Option.some.inj (h.symm.trans h')
  · rw [briefly_tags] at h; cases h
  · revert h h'
    rcases n - st with _ | _ | _ | _ | _ | _ | m <;> simp only [onlineRounds, List.getD_cons_zero, List.getD_cons_succ] <;> intro h h'
    iterate 3 exact Option.some.inj (h.symm.trans h')
    iterate 2 cases h; cases h'; simp only [formOf, Field.entry, ite_self, List.append_nil, Bool.false_eq_true, if_false] at e; rw [size_inj e]
    all_goals simp [Field.Tags] at h

variable {common : Bytes} {cs cs' : List ((Field G × Option (Party G)) × Bytes)}
theorem cut_length {l : List (Form × ℕ)} {d : Bytes} {p : List Bytes} (h : cutBy l d = some p) : d.length = (l.map fun x => x.1.size + x.2).sum := by
  obtain ⟨rfl, b⟩ := cut_sound l d p h; clear h
  induction b with
  | nil => rfl
  | cons a _ ih => simp [a.1, ih]
theorem sum_same {T : List (Party G)} {F : ℕ → Form} (inj : ∀ a b, (F a).size = (F b).size → a = b) {live live'}
    (h : csOf t [.sum T (F live)] common = some cs) (h' : csOf t [.sum T (F live')] common = some cs') : cs = cs' := by
  obtain ⟨p, a, -⟩ := Option.map_eq_some_iff.1 h; obtain ⟨p', a', -⟩ := Option.map_eq_some_iff.1 h'
  have e := (cut_length a).symm.trans (cut_length a')
  obtain rfl : live = live' := inj _ _ (by cases T <;> simpa [Field.senders, Field.common] using e)
  exact Option.some.inj (h.symm.trans h')
theorem cs_same (ht : t.Ok) {n tr st live taken live' taken' short} (h : csOf t (fieldsAt t n tr st live taken short) common = some cs)
    (h' : csOf t (fieldsAt t n tr st live' taken' short) common = some cs') : cs = cs' := by
  have ne : t.partyList ≠ [] := fun e => by have := ht.2.1.card_pos; rw [← length_sort (· ≤ ·)] at this; exact this.ne' (congrArg _ e)
  have key {name live live'} (h : csOf t [.echo name t.partyList t.partyList [(false, live)]] common = some cs)
      (h' : csOf t [.echo name t.partyList t.partyList [(false, live')]] common = some cs') : live = live' := by
    obtain ⟨p, a, -⟩ := Option.map_eq_some_iff.1 h; obtain ⟨p', a', -⟩ := Option.map_eq_some_iff.1 h'
    have z (x : ℕ) : (t.partyList.map some ++ [none]).zip (t.partyList.map fun _ => (([(false, x)] : Form), 0)) =
        t.partyList.map fun j => (some j, [(false, x)], 0) := by
      generalize t.partyList = l; induction l <;> simp_all
    have e := (cut_length a).symm.trans (cut_length a')
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Field.senders, Field.common, Field.entry, ite_self, z] at e
    simp only [List.map_map, comp_def, List.map_const', List.map_replicate, List.sum_replicate, smul_eq_mul, add_zero] at e
    exact size_inj (Nat.eq_of_mul_eq_mul_left (List.length_pos_iff.2 ne) e)
  unfold fieldsAt at h h'; split_ifs at h h' with c u
  · exact Option.some.inj (h.symm.trans h')
  · revert h h'
    rcases n - st with _ | _ | _ | _ | m <;> simp only [fastRounds, List.getD_cons_zero, List.getD_cons_succ] <;> intro h h'
    · exact Option.some.inj (h.symm.trans h')
    · exact sum_same (F := fun x => [(false, x), (true, 8 * x)]) (fun a b e => by simp [Form.size, width] at e; omega) h h'
    · refine sum_same (F := fun x => [(false, 4 * x), (true, 8 * #t.signers * x)]) (fun a b e => ?_) h h'
      simp only [Form.size, width, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e
      by_contra n
      rcases Nat.lt_or_gt_of_ne n with v | v <;> have := Nat.mul_le_mul_left (8 * #t.signers) v.le <;> simp at e <;> omega
    · exact sum_same (F := fun x => [(false, 1280 * x)]) (fun a b e => by simp [Form.size, width] at e; omega) h h'
    · exact Option.some.inj (h.symm.trans h')
  · revert h h'
    rcases n - st with _ | _ | _ | _ | _ | _ | m <;> simp only [onlineRounds, List.getD_cons_zero, List.getD_cons_succ] <;> intro h h'
    iterate 3 exact Option.some.inj (h.symm.trans h')
    iterate 2 obtain rfl := key h h'; exact Option.some.inj (h.symm.trans h')
    · simp only [csOf, List.flatMap_cons, Field.common, List.zip_nil_right, List.map_nil, List.flatMap_nil, List.append_nil] at h h'
      exact Option.some.inj (h.symm.trans h')
    · exact Option.some.inj (h.symm.trans h')
end MoulinHelped.Adaptive.OnBytes.Linking.Pure
