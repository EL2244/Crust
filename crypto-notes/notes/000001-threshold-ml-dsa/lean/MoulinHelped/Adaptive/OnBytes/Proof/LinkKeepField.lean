-- Counterpart under static corruption: `MoulinHelped.Proof.LinkKeepField`.
import MoulinHelped.Proof.BytePack
import MoulinHelped.Adaptive.OnBytes.Proof.ByteFacts
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepChain
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
attribute [local instance] noBad
variable {G : Setup} {t : Task G} {i j : Party G} {l : Link G}

theorem mem_olds : j ∈ t.partyList ↔ j ∈ t.parties := Finset.mem_sort _
theorem mem_news : j ∈ t.receiverList ↔ j ∈ t.receivers := Finset.mem_sort _
theorem card_on (ok : G.Fit) (ρ : ℕ) : #(G.members ρ) ≤ 128 := by
  have := card_le_card_of_injOn (t := Icc 1 128) G.point (fun j _ => by simpa using ok.1 j) (ok.2 ρ).1.injOn
  simpa using this
theorem apart_seats (h : t.Ok) (a : j ∈ t.parties) (b : j ∈ t.receivers) : False := by
  have := h.1 a
  cases t with
  | reshare S key ρ => exact h.2.2.2.1 ((mem_filter.1 b).2.symm.trans (mem_filter.1 this).2)
  | _ => simp [Task.receivers] at b
theorem all_nodup (h : t.Ok) : (t.partyList ++ t.receiverList).Nodup := List.nodup_append.2 ⟨Finset.sort_nodup .., Finset.sort_nodup ..,
  fun _ a _ b e => apart_seats h (mem_olds.1 a) (mem_news.1 (e ▸ b))⟩
theorem all_length (ok : G.Fit) (h : t.Ok) : (t.partyList ++ t.receiverList).length ≤ 256 := by
  have a : #t.parties ≤ 128 := (card_le_card h.1).trans (card_on ok _)
  have b : #t.receivers ≤ 128 := by cases t <;> first | exact card_on ok _ | simp [Task.receivers]
  simp only [Task.partyList, Task.receiverList, List.length_append, length_sort]; omega
theorem mem_others_iff (h : l.task.Ok) : j ∈ others l ↔ j ≠ l.party ∧ (j ∈ l.task.parties ∨ j ∈ l.task.receivers) := by
  rw [others, Link.others, (all_nodup h).mem_erase_iff, List.mem_append, mem_olds, mem_news]
theorem dealers_sub : t.dealers ⊆ t.partyList := by
  cases t <;> first
    | exact fun _ m => m
    | exact fun _ m => mem_olds.2 (Task.holders_subset _ ((mem_sort _).1 (List.mem_of_mem_take m)))
theorem partners_sub (h : l.task.Ok) (m : j ∈ l.task.partners l.party) : j ∈ others l := by
  unfold Task.partners at m; split_ifs at m with c
  · exact m
  · rw [List.erase_of_not_mem fun u => c (.inl u)] at m
    exact (mem_others_iff h).2 ⟨fun e => c (.inl (e ▸ m)), .inl (mem_olds.1 (dealers_sub m))⟩
def sources (l : Link G) : List (Party G) := (l.task.rounds.getD 0 []).flatMap (·.sources l.task l.party)
theorem k1_seats (h : l.task.Ok) (m : l.party ∈ l.task.parties ∪ l.task.receivers) : (targets l).Nodup ∧ (sources l).Nodup ∧ (∀ j, j ∈ sources l ↔ j ∈ targets l) ∧
    ∀ j ∈ targets l, j ∈ others l ∧ (l.task matches .keygen _ ∨ j ∈ l.task.receivers ∨ l.party ∈ l.task.receivers) := by
  have A := all_nodup h; have O := fun j => mem_others_iff (j := j) h; have D := fun j => apart_seats (j := j) h
  have no : l.task.partyList.Nodup := Finset.sort_nodup ..
  have nn : l.task.receiverList.Nodup := Finset.sort_nodup ..
  rcases l with ⟨i, t, _⟩; simp only [targets, sources] at *
  cases t with
  | keygen ρ =>
    have m' : i ∈ (Task.keygen ρ).partyList := by simpa [mem_olds, Task.receivers] using m
    simp [Task.rounds, Field.sources, Field.senders, Field.targets, m', no.erase, no.filter, no.mem_erase_iff, O, mem_olds, ne_comm]
    tauto
  | batch S key K =>
    rcases K with ⟨_, _ | _, _⟩ <;> simp [Task.rounds, Field.sources, Field.senders, Field.targets, List.filter_cons] <;> split_ifs <;> simp
  | reshare S key ρ =>
    by_cases c : i ∈ (Task.reshare S key ρ).partyList
    · have c' : i ∉ (Task.reshare S key ρ).receiverList := fun u => D i (mem_olds.1 c) (mem_news.1 u)
      simp [Task.rounds, Field.sources, Field.senders, Field.targets, c, c', nn.filter, nn.mem_erase_iff, A.mem_erase_iff, nn, O,
        List.erase_of_not_mem c', mem_news]
      exact ⟨mt mem_news.2 c', fun j u => ⟨⟨fun e => c' (mem_news.2 (e ▸ u)), .inr u⟩, .inl u⟩⟩
    · have c' : i ∈ (Task.reshare S key ρ).receiverList := by simpa [mem_olds, mem_news] using (mem_union.1 m).resolve_left (mt mem_olds.2 c)
      simp [Task.rounds, Field.sources, Field.senders, Field.targets, c, c', A.erase, A.mem_erase_iff, O, mem_news.1 c']
      refine ⟨List.nodup_append.2 ⟨no.filter _, nn.filter _, fun _ a _ b e => D _ (mem_olds.1 (List.mem_of_mem_filter a)) (mem_news.1 (e ▸ List.mem_of_mem_filter b))⟩,
        fun j => ⟨?_, ?_⟩, fun j u v => ⟨u, v.imp mem_olds.1 mem_news.1⟩⟩
      · rintro (u | u); exacts [⟨fun e => c (e ▸ u.1), .inl u.1⟩, ⟨Ne.symm u.2, .inr u.1⟩]
      · rintro ⟨u, v | v⟩; exacts [.inl ⟨v, by simpa [nn.mem_erase_iff, c'] using Ne.symm u⟩, .inr ⟨v, Ne.symm u⟩]
theorem fields_eq (l : Link G) : l.fields = fieldsAt l.task l.n l.attempts l.start l.live l.taken l.fast := rfl
theorem mem_getD {α : Type} {L : List (List α)} {n : ℕ} {P : List α → Prop} (h : ∀ F ∈ L, P F) (e : P []) : P (L.getD n []) := by
  rw [List.getD]; rcases f : L[n]? with _ | F
  exacts [e, h F (List.mem_of_getElem? f)]
theorem find_one {α : Type} {p : α → Bool} {F : List α} (h : F.countP p ≤ 1) {f} (m : f ∈ F) (u : p f) : F.find? p = some f := by
  induction F with
  | nil => cases m
  | cons a F ih =>
    by_cases c : p a
    · rw [List.countP_cons_of_pos c] at h; rw [List.find?_cons_of_pos c]
      rcases List.mem_cons.1 m with rfl | m
      exacts [rfl, absurd (List.countP_pos_iff.2 ⟨f, m, u⟩) (by omega)]
    · rw [List.countP_cons_of_neg c] at h; rw [List.find?_cons_of_neg c]
      exact ih h ((List.mem_cons.1 m).resolve_left fun e => c (e ▸ u))
theorem one_tag {f : Field G} (m : f ∈ l.fields) (u : Field.Tags f) : l.fields.find? Field.Tags = some f := by
  refine find_one ?_ m u
  have a : l.task.rounds.all (fun F => (F.countP Field.Tags).ble 1) = true := by rcases l.task with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> rfl
  have b : (onlineRounds l.task l.attempts l.live l.taken).all (fun F => (F.countP Field.Tags).ble 1) = true := rfl
  have c : (fastRounds l.task l.attempts l.live).all (fun F => (F.countP Field.Tags).ble 1) = true := rfl
  unfold Link.fields; split_ifs
  · exact mem_getD (P := fun F => F.countP Field.Tags ≤ 1) (fun F m => Nat.le_of_ble_eq_true (List.all_eq_true.1 a F m)) (by simp)
  · exact mem_getD (P := fun F => F.countP Field.Tags ≤ 1) (fun F m => Nat.le_of_ble_eq_true (List.all_eq_true.1 c F m)) (by simp)
  · exact mem_getD (P := fun F => F.countP Field.Tags ≤ 1) (fun F m => Nat.le_of_ble_eq_true (List.all_eq_true.1 b F m)) (by simp)
theorem octets_at {R} (m : Field.octets R ∈ l.fields) (n : 2 ≤ l.n) (u : l.party ∈ R) :
    l.attempts = 0 ∧ l.n = 3 ∧ l.party ∈ l.task.rounders ∧ (passAt l.task = 17 ∨ passAt l.task = 18) := by
  unfold Link.fields at m; split_ifs at m with c
  · obtain ⟨n', e⟩ := Nat.exists_eq_add_of_le' n; rw [e] at m ⊢
    rcases n' with _ | _ | n'
    · revert m; rcases l.task with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> simp [Task.rounds]
    · revert m u; rcases l.task with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> simp [Task.rounds, passAt, c]
      all_goals rintro u rfl; simpa using u
    · exfalso; revert m
      refine mem_getD (L := l.task.rounds.drop 4) (n := n') (P := fun F => Field.octets R ∉ F) ?_ (by simp) ∘ ?_
      · rcases l.task with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> simp [Task.rounds, checkRounds, tagTestRounds]
      · simp [List.getD, add_comm, add_left_comm]
  · exact (mem_getD (P := fun F => Field.octets R ∉ F) (by simp [fastRounds]) (by simp) m).elim
  · exact (mem_getD (P := fun F => Field.octets R ∉ F) (by simp [onlineRounds]) (by simp) m).elim
theorem ready_fields (c : l.attempts = 0) (k0 : l.task.slots = 0) (n : l.n = 19) (tr : l.task.attempts ≠ 0) : ∃ a b, l.fields = [.sum a b] := by
  unfold Link.fields; rw [if_pos c, n]; revert k0 tr
  rcases l.task with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> intro k0 tr <;> first | exact ⟨_, _, rfl⟩ | exact (tr rfl).elim | cases k0
theorem short_fields (h : l.fast) (c : l.attempts ≠ 0) : ∀ f ∈ l.fields, ∃ a b, f = .sum a b := by
  unfold Link.fields; rw [if_neg c, if_pos h]
  exact mem_getD (P := fun F => ∀ f ∈ F, ∃ a b, f = Field.sum a b) (by simp [fastRounds]) (by simp)
theorem dealt_echo : ∃ f, (t.rounds.getD 2 []).find? Field.Tags = some f ∧ ∀ j ∈ t.partyList ++ t.receiverList, j ∈ f.senders t := by
  rcases t with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> simp [Task.rounds, Field.Tags, Field.senders, Task.receiverList, Task.receivers]
theorem no_tag_first (n : l.n = 0) (c : l.attempts = 0) : l.fields = l.task.rounds.getD 0 [] ∧ ∀ f ∈ l.fields, Field.Tags f = false := by
  have : l.fields = l.task.rounds.getD 0 [] := by rw [Link.fields, if_pos c, n]
  rw [this]; exact ⟨rfl, by rcases l.task with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> simp [Task.rounds, Field.Tags]⟩
variable {x : Cut G} {common private' : Bytes}
theorem cut_parts (h : l.cut common private' = some x) : csOf l.task l.fields common = some x.cs ∧
    x.ps.map (·.1) = l.fields.flatMap (fun f => (f.sources l.task l.party).map (f, ·)) ∧
    ∀ z ∈ x.ps, z.2.length = (z.1.1.pieceAt l.task z.1.2).1.size + (z.1.1.pieceAt l.task z.1.2).2 := by
  simp only [Link.cut, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨c, hc, p, hp, rfl⟩ := h
  have u := (Byte.cut_sound _ _ _ hp).2
  refine ⟨by simp only [csOf, hc, Option.map_some], List.map_fst_zip (by simpa using u.length_eq.le), fun z m => ?_⟩
  rw [List.forall₂_map_left_iff] at u
  exact (List.forall₂_zip u m).1
theorem cs_parts {F cs} (h : csOf t F common = some cs) : ∀ z ∈ cs, z.1.1 ∈ F ∧ ∃ w ∈ z.1.1.common t, z.2.length = w.1.size + w.2 := by
  simp only [csOf, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, rfl⟩ := h
  have u := (Byte.cut_sound _ _ _ hc).2
  rw [List.forall₂_map_left_iff] at u
  intro z m₀; rw [List.zip_map_left] at m₀
  obtain ⟨⟨⟨f, s, w⟩, y⟩, m, rfl⟩ := List.mem_map.1 m₀
  obtain ⟨f', mf, m'⟩ := List.mem_flatMap.1 (List.of_mem_zip m).1
  obtain ⟨_, m', e⟩ := List.mem_map.1 m'; cases e
  exact ⟨mf, w, (List.of_mem_zip m').2, (List.forall₂_zip u m).1⟩
theorem cs_keys {F cs} (h : csOf t F common = some cs) : cs.map (·.1) =
    F.flatMap fun f => (((f.senders t).map some ++ [none]).zip (f.common t)).map fun y => (f, y.1) := by
  simp only [csOf, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, rfl⟩ := h
  rw [List.map_fst_zip (by simpa using (Byte.cut_sound _ _ _ hc).2.length_eq.le)]
  simp [List.map_flatMap, Function.comp_def]
theorem listed_mem {y} (h : x.listed j = some y) : ((y.1, some j), y.2) ∈ x.cs := by
  simp only [Cut.listed, Option.map_eq_some_iff] at h
  obtain ⟨⟨⟨f, s⟩, b⟩, e, rfl⟩ := h
  have := List.find?_some e; simp only [decide_eq_true_eq] at this
  exact this.1 ▸ List.mem_of_find?_eq_some e
theorem first_listed (h : csOf t (t.rounds.getD 0 []) common = some x.cs) : if j ∈ t.partyList ++ t.receiverList then
    ∃ b, x.listed j = some (.nonces, b) ∧ b.length = 64 else x.listed j = none := by
  have e : x.cs.map (·.1) = (t.partyList ++ t.receiverList).map fun j => (Field.nonces, some j) := by
    rw [cs_keys h]
    have (L : List (Party G)) : ((L.map some ++ [none]).zip (L.map fun _ => (([] : Form), 64))).map (fun y : Option (Party G) × Form × ℕ => (Field.nonces (G := G), y.1)) =
        L.map fun j => (Field.nonces, some j) := by induction L <;> simp_all
    rcases t with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> simp only [Task.rounds, List.getD_cons_zero, List.cons_append, List.flatMap_cons, Field.common, Field.senders,
      List.zip_nil_right, List.map_nil, List.flatMap_nil, List.append_nil, this]
  have all (z) (m : z ∈ x.cs) : z.1.1 = .nonces ∧ ∀ j, z.1.2 = some j → j ∈ t.partyList ++ t.receiverList := by
    obtain ⟨j', m', e'⟩ := List.mem_map.1 (show z.1 ∈ _ from e ▸ List.mem_map_of_mem m)
    rw [← e']; exact ⟨rfl, fun j u => Option.some.inj u ▸ m'⟩
  split_ifs with c
  · obtain ⟨z, m, e'⟩ := List.mem_map.1 (show (Field.nonces, some j) ∈ x.cs.map (·.1) from e ▸ List.mem_map_of_mem c)
    rcases f : x.listed j with _ | y
    · simp only [Cut.listed, Option.map_eq_none_iff, List.find?_eq_none] at f
      exact absurd (by simp [e']) (f z m)
    · have m' := listed_mem f; obtain ⟨f', b⟩ := y; obtain rfl : f' = .nonces := (all _ m').1
      obtain ⟨-, w, mw, u⟩ := cs_parts h _ m'
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 mw
      exact ⟨b, rfl, u⟩
  · rcases f : x.listed j with _ | y
    exacts [rfl, (c ((all _ (listed_mem f)).2 j rfl)).elim]
theorem word_second (h : csOf t (t.rounds.getD 1 []) common = some x.cs) (c : t.attempts ≠ 0) : x.word ≠ [] := by
  cases t with
  | batch S key K =>
    have e : x.cs.map (·.1) = [(.word 64, none)] := by rw [cs_keys h]; rcases K with ⟨_, _ | _, _⟩ <;> simp [Task.rounds, Field.common, Field.senders]
    obtain ⟨⟨_, b⟩, e1, rfl⟩ := List.map_eq_singleton_iff.1 e
    obtain ⟨-, w, mw, u⟩ := cs_parts h _ (e1 ▸ List.mem_singleton_self _)
    obtain rfl := List.mem_singleton.1 mw
    simp only [Cut.word, Cut.find, e1, List.findSome?_cons, Option.map_some, Option.elim]
    rintro rfl; simp at u
  | _ => exact (c rfl).elim
end MoulinHelped.Adaptive.OnBytes.Linking.Keep
