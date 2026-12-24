import Refine.MoulinMajorityFull.Proof.CoordinatorPlain
import MoulinMajority.Proof.CallFormAll
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Committed
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.ByteBlame (taking sentForm)
open MoulinMajority.ByteBlame.Road (Batch Fitted Counts one_part formed_of_parts unpack_nil listed_spec listed_some csOf' psOf cut_formed)
open MoulinMajority.Linking.Keep (mem_olds)
variable {G : Setup} {α : Type} {X : Tables} {l : Link G} {e : ℕ} {n : ℕ × ℕ} {m : Party G → ByteBlame.Parts G} {b : Board G} {t : MoulinMajority.Task G}

theorem ends_unique {p : Play G α} {a a'} (h : Ends X p a) (h' : Ends X p a') : a = a' := by
  induction h with
  | ret a => cases h'; rfl
  | ora _ ih => cases h' with | ora h' => exact ih h'
  | fn _ ih => cases h' with | fn h' => exact ih h'
theorem evals_unique {q : ByteBlame.Coordinator G α} {a a'} (h : Evals X q a) (h' : Evals X q a') : a = a' :=
  congrArg Prod.fst (ends_unique (h ([], ∅)) (h' _))
theorem taking_late {v l' r x} (hn : 3 ≤ l.n) (h : Evals X (taking l v) (l', r, x)) : (∃ d, l' = { l with n := l.n + 1, digest := d }) ∧
    x = (l.cut v.common (v.own l.party)).getD ⟨[], []⟩ ∧ r.list = fun j => (x.listed j).elim 0 fun y => MoulinMajority.unpack (y.1.entry l.task j) y.2 := by
  have a : l.n ≠ 0 := by omega
  have c : l.n + 1 ≠ 3 := by omega
  have d : l.n + 1 ≠ 2 := by omega
  unfold taking at h
  simp only [if_neg a, if_neg c, if_neg d] at h
  cases evals_unique h ((evals_pure _).bind ((evals_hashAt _ _).bind ((evals_pure _).bind (evals_pure _))))
  exact ⟨⟨_, rfl⟩, rfl, rfl⟩

theorem plain_form (hb : Batch t) (k0 : t.slots = 0) : ∃ S key K w, t = .batch S key ⟨K, 0, w⟩ := by
  obtain ⟨S, key, ⟨K, k, w⟩, rfl⟩ := hb.form
  obtain rfl : k = 0 := k0
  exact ⟨_, _, _, _, rfl⟩
theorem kinds (hb : Batch l.task) (k0 : l.task.slots = 0) (h : Counts l e n) (he : e ≤ 5 ∨ e = 17 ∨ e = 18) :
    ((e = 1 ∨ e = 17) ∧ ∃ w₀ y, l.fields = [.batched w₀ y]) ∨
    (¬ (e = 1 ∨ e = 17) ∧ e ≠ 5 ∧ ∃ w₀ f, l.fields = [.echo w₀ l.task.partyList l.task.partyList f []] ∧ (e = 0 ∨ ∃ y, f = [y])) ∨
    (e = 5 ∧ ∃ y, l.fields = [.toCoordinator l.task.partyList [y]]) := by
  obtain ⟨S, key, K, w', ht⟩ := plain_form hb k0
  rcases h with ⟨h1, rfl, h3, rfl⟩ | ⟨h1, h2, h3, rfl⟩
  · rw [Link.fields, if_pos h1]
    obtain h | h : l.n = 17 ∨ l.n = 18 := by omega
    · exact .inl ⟨.inr h, _, _, by rw [h, ht]; rfl⟩
    · exact .inr (.inl ⟨by omega, by omega, _, _, by rw [h, ht]; rfl, .inr ⟨_, rfl⟩⟩)
  · rw [Link.fields, if_neg h1, show l.n - l.start = e by omega]
    interval_cases e
    exacts [.inr (.inl ⟨by omega, by omega, _, _, rfl, .inl rfl⟩), .inl ⟨by omega, _, _, rfl⟩,
      .inr (.inl ⟨by omega, by omega, _, _, rfl, .inr ⟨_, rfl⟩⟩), .inr (.inl ⟨by omega, by omega, _, _, rfl, .inr ⟨_, rfl⟩⟩),
      .inr (.inl ⟨by omega, by omega, _, _, rfl, .inr ⟨_, rfl⟩⟩), .inr (.inr ⟨rfl, _, rfl⟩)]
theorem one_field {f : MoulinMajority.Field G} (F : l.fields = [f]) (hs : f.senders l.task = l.task.partyList) (h : Fitted l m) (j : Party G) :
    (j ∉ l.task.parties ∧ m j = []) ∨ ∃ x, m j = [(f, x)] ∧ List.Forall₂ Road.Fills (sentForm l j f) x ∧ (j ∉ l.task.parties → x = []) := by
  rcases h j with ⟨d, u⟩ | u
  · have v := formed_of_parts u
    obtain ⟨x, u⟩ := one_part (v.1.trans F)
    have w := v.2 _ (u ▸ List.mem_singleton_self _)
    refine .inr ⟨x, u, w, fun out => ?_⟩
    rw [show sentForm l j (f, x).1 = [] from if_pos (hs ▸ mt mem_olds.1 out)] at w
    cases w; rfl
  · exact .inl u
theorem getD_olds (g : Party G → Bytes) (j : Party G) : (t.partyList.map g).getD (t.partyList.idxOf j) [] = if j ∈ t.parties then g j else [] := by
  split_ifs with h
  · have := List.idxOf_lt_length_of_mem (mem_olds.2 h)
    rw [List.getD_eq_getElem _ _ (by simpa using this), List.getElem_map, List.getElem_idxOf]
  · rw [List.idxOf_eq_length (mt mem_olds.1 h), List.getD_eq_default _ _ (by simp)]
theorem held_spread {w₀ y} (F : l.fields = [.batched w₀ y]) (hb : b.fields = l.fields) (h : Fitted l m) :
    (fun j => MoulinMajority.unpack [firstForm l.fields] ((b.cargo l.task m).entry l.task 0 j)) = fun j => (m j).toCoordinator := funext fun j => by
  rw [Cargo.entry, Board.cargo, Board.held, hb, F]
  show MoulinMajority.unpack [y] ((l.task.partyList.map fun j => (pieceAt m j 0).headD []).getD _ []) = _
  rw [getD_olds, pieceAt]
  rcases one_field F rfl h j with ⟨out, u⟩ | ⟨x, u, -, w⟩ <;> rw [u]
  · rw [if_neg out]; exact unpack_nil _
  · split_ifs with c
    · rfl
    · rw [w c]; rfl
theorem held_told {y} (F : l.fields = [.toCoordinator l.task.partyList [y]]) (hb : b.fields = l.fields) (lg : b.logged = false) (h : Fitted l m) :
    (fun j => MoulinMajority.unpack [firstForm l.fields] ((b.cargo l.task m).entry l.task 0 j)) = fun j => (m j).toCoordinator := funext fun j => by
  rw [Cargo.entry, Board.cargo, Board.held, hb, F]
  show MoulinMajority.unpack [y] ((if b.logged ∧ b.n = 2 then _ else l.task.partyList.map fun j => (pieceAt m j 0).flatten).getD _ []) = _
  rw [if_neg (by simp [lg]), getD_olds, pieceAt]
  rcases one_field F rfl h j with ⟨out, u⟩ | ⟨x, u, v, w⟩ <;> rw [u]
  · rw [if_neg out]; exact unpack_nil _
  · split_ifs with c
    · rw [show sentForm l j (.toCoordinator l.task.partyList [y]) = [([y], 0)] from if_neg (not_not.2 (mem_olds.2 c))] at v
      rcases v with _ | ⟨-, _ | _⟩
      simp only [List.getElem?_cons_zero, Option.elim, List.flatten_cons, List.flatten_nil, List.append_nil]; rfl
    · rw [w c]; rfl
theorem list_echo {w₀ f} (hb : Batch l.task) (F : l.fields = [.echo w₀ l.task.partyList l.task.partyList f []]) (h : Fitted l m)
    (hi : l.party ∈ l.task.parties) (j : Party G) : let v := ByteBlame.formReply l m []
    (((l.cut v.common (v.own l.party)).getD ⟨[], []⟩).listed j).elim 0 (fun y => MoulinMajority.unpack (y.1.entry l.task j) y.2) =
      (m j).values fun f => some (f.entry l.task j) := by
  intro v
  rw [cut_formed hb h ⟨by simp [F], by simp [F], by simp [F]⟩ rfl rfl, Option.getD_some]
  by_cases c : j ∈ l.task.parties
  · obtain ⟨y, hy⟩ := listed_some (m := m) (word := []) (ps := psOf l m 0 l.party) (f := .echo w₀ l.task.partyList l.task.partyList f [])
      (F ▸ List.mem_singleton_self _) trivial (mem_olds.2 c)
    obtain ⟨n, a, -, -, rfl⟩ := listed_spec hy
    obtain rfl : n = 0 := by simpa [F] using a
    obtain ⟨x, u⟩ := one_part ((h.formed c).1.trans F)
    rw [hy, Road.atN, u]; rfl
  · rcases u : (⟨csOf' l m [], psOf l m 0 l.party⟩ : Cut G).listed j with _ | ⟨F', y⟩
    · rcases one_field F rfl h j with ⟨-, u⟩ | ⟨x, u, -, w⟩ <;> rw [u]
      · rfl
      · rw [w c]; exact (unpack_nil _).symm
    · obtain ⟨n, a, -, v, -⟩ := listed_spec u
      exact (c (Road.senders_old hb (List.fst_mem_of_mem_zipIdx a) v)).elim
theorem told_vector {f : MoulinMajority.Field G} {y} (F : l.fields = [f]) (hf : (∃ w₀, f = .batched w₀ y) ∨ f = .toCoordinator l.task.partyList [y]) (h : Fitted l m) (j) :
    ∃ d, (m j).toCoordinator = MoulinMajority.unpack [y] d := by
  rcases one_field F (by rcases hf with ⟨_, rfl⟩ | rfl <;> rfl) h j with ⟨-, u⟩ | ⟨x, u, -⟩ <;> rw [u]
  · exact ⟨[], (unpack_nil _).symm⟩
  · rcases hf with ⟨_, rfl⟩ | rfl <;> exact ⟨_, rfl⟩
theorem echo_vector {w₀ y} (F : l.fields = [.echo w₀ l.task.partyList l.task.partyList [y] []]) (h : Fitted l m) (j) :
    ∃ d, ((m j).values fun f => some (f.entry l.task j)) = MoulinMajority.unpack [y] d := by
  rcases one_field F rfl h j with ⟨-, u⟩ | ⟨x, u, -⟩ <;> rw [u]
  · exact ⟨[], (unpack_nil _).symm⟩
  · refine ⟨x.headD [], ?_⟩
    show MoulinMajority.unpack ([y] ++ if j ∈ _ then [] else []) _ = _
    rw [ite_self]; rfl

theorem is_names (few : t.partyList.length ≤ 128) (p : Party G → Bool) :
    Told.As { blamed := (t.partyList.filter p).map G.point } t.f t.partyList { blamed := t.partyList.filter p } :=
  ⟨⟨fun _ => Iff.rfl, .nil, rfl, ⟨List.filter_subset_self _, nofun, nofun⟩, trivial⟩,
    (List.length_map _).trans_le ((List.length_filter_le ..).trans (by omega)), by simp, .nil, nofun⟩
theorem is_columns {y : Bool × ℕ} {x : Party G → Vals} (few : y.2 ≤ 2 ^ 16) (h : ∀ j, ∃ d, x j = MoulinMajority.unpack [y] d) :
    (columns t y x).As t.f t.partyList { misfit := some x } := by
  refine ⟨⟨fun _ => Iff.rfl, .nil, rfl, ⟨nofun, nofun, nofun⟩, rfl, rfl, y.1, y.2, fun j _ k => ?_, ?_⟩, by simp [columns], by simp, .nil, by
    rintro _ ⟨⟩; exact (List.length_map _).trans_le ((List.length_filter_le ..).trans (List.length_range.trans_le few))⟩
  · obtain ⟨d, e⟩ := h j
    obtain ⟨_ | _, c⟩ := y <;> simp only [e, MoulinMajority.unpack, cat, span] <;> simp
    all_goals intro hk; simp [Nat.not_lt.2 hk]
  · rw [show t.partyList.toFinset = t.parties from sort_toFinset ..]
theorem as_up {U : MoulinMajority.Task G} {y : Told} {z : Finding G} (h : y.As U.afterCommit.f U.afterCommit.partyList z) : y.As U.f (partiesFor U z) z := by
  rw [U.after_f] at h
  unfold partiesFor
  split_ifs with c
  · exact h
  have up := (after_olds U).subset
  obtain ⟨⟨a1, a2, a3, ⟨b1, b2, b3⟩, a5⟩, a6⟩ := h
  refine ⟨⟨a1, a2, a3, ⟨List.Subset.trans b1 up, fun e m => (b2 e m).trans fun _ u => List.mem_toFinset.2 (up (List.mem_toFinset.1 u)), List.Subset.trans b3 up⟩, ?_⟩, a6, ‹_›, ‹_›, ‹_›⟩
  rcases e : z.misfit with _ | x
  · rw [e] at a5; rcases e' : y.misfit with _ | _ <;> rw [e'] at a5; exacts [trivial, a5.elim]
  · exact (c (by rw [e]; rfl)).elim
theorem first_short (hb : Batch l.task) (k0 : l.task.slots = 0) (h : Counts l e n) (he : e ≤ 5 ∨ e = 17 ∨ e = 18) (a : l.attempts ≤ 32) (b : 3 ≤ e → e ≤ 4 → l.live ≤ 32)
    (c : e = 5 → l.taken ≤ 32) : (firstForm l.fields).2 ≤ 2 ^ 16 := by
  have g (m : ℕ) : l.task.groups m ≤ m := by
    show (m + (l.task.f + 1) - 1) / (l.task.f + 1) ≤ m
    rcases m with _ | m
    · exact (Nat.div_eq_of_lt (by omega)).le
    · exact Nat.div_le_of_le_mul (by rw [Nat.add_mul, Nat.mul_add]; omega)
  obtain ⟨S, key, K, w', ht⟩ := plain_form hb k0
  rcases h with ⟨h1, rfl, h3, rfl⟩ | ⟨h1, h2, h3, rfl⟩
  · rw [Link.fields, if_pos h1]
    obtain h | h : l.n = 17 ∨ l.n = 18 := by omega
    · rw [h, ht]; show 2816 ≤ _; omega
    · have := g 2816; rw [h]; rw [ht] at this ⊢; exact this.trans (by omega)
  · rw [Link.fields, if_neg h1, show l.n - l.start = e by omega]
    have := g (1536 * l.attempts)
    interval_cases e <;> simp only [onlineRounds, List.getD_cons_zero, List.getD_cons_succ, firstForm] <;> omega
theorem join_nil (y : Told) (h : y.disputes = []) (h' : y.silent = []) : Told.join {} y = y := by
  obtain ⟨a, b, c, d⟩ := y
  cases h; cases h'
  cases d <;> rfl
theorem symbols_fit {x : Party G → Vals} (h : (fit G.point t.parties t.f x).isSome) (a : ℕ) :
    (fit G.point t.parties t.f fun j => codeword t.f (x j) a).isSome := by
  obtain ⟨c, hc⟩ := fit_isSome.1 h
  exact fit_isSome.2 ⟨fun k => codeword t.f (c k) a, fun j hj => (congrArg (codeword t.f · _) (hc j hj)).trans (map_curve (symbolsL _ _) ..)⟩
end Refine.MoulinMajorityFull.Coordinator.Committed
