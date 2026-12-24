import RobustTables.Witness.Names.InBatch

/-! # A batch with no event, and the list after it -/
noncomputable section
namespace RobustTables.Witness.Names
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Rows Signs Counts Sound Sound.Session
open MoulinCores (Chal bits)
variable {p : Profile} {d : MoulinTables.Chains} {X : Firm p} {C C' : Finset p.Party} {Q k n : ℕ} {ε : ℝ} {msg : Books p → Bytes} {key : Key} {g : X.Fixed} {t : Twist X}
namespace Second
/-- The weight 1 marks the order for the second half of (D3). -/
def pairs : Bytes ⊕ X.Order → ℕ | .inr (.pair ..) => 1 | _ => 0
/-- The code gives no such order. -/
abbrev Shut {α : Type} (x : X.Work α) : Prop := Pays pairs x 0 fun _ _ => True
/-- Another order. -/
theorem shut_order (x : X.Order) (h : pairs (.inr x) = 0 := by rfl) : Takes pairs (order x) 0 := (Cost.call (w := pairs) (Sum.inr x)).mono h.le
/-- The same, as a step. -/
theorem shut_orders (x : X.Order) (h : pairs (.inr x) = 0 := by rfl) : Shut (orders x) := .lift (shut_order x h)
/-- Two parts in a row. -/
theorem Shut.seq {α β : Type} {x : X.Work α} {f : α → X.Work β} (h : Shut x) (hf : ∀ a, Shut (f a)) : Shut (x >>= f) := .step h le_rfl hf
/-- An event. -/
theorem shut_raise (e : Event p) : Shut (X := X) (raise e) := by unfold raise; split; exacts [.throw _, .pure trivial]
/-- A round. -/
theorem shut_round (S : Finset p.Party) (r : X.Round) : Shut (Firm.round S r) := (shut_orders _).seq fun _ => (shut_raise _).seq fun _ => .pure trivial
/-- Accounts. -/
theorem shut_accounts (S : Finset p.Party) (c) : Shut (X := X) (accounts S c) := Shut.seq (.lift (.map (shut_order _))) fun _ => shut_raise _
/-- An ideal step. -/
theorem shut_settle (b K) : Shut (X := X) (settle b K) := (shut_orders _).seq fun r => by cases r; exacts [.pure trivial, .throw _]
/-- The tests on an audited attempt. -/
theorem shut_examine (S K s a slot c y) : Shut (X := X) (examine S K s a slot c y) := by
  unfold examine
  refine (shut_orders _).seq fun w => ?_
  extract_lets said rest
  have last : Shut (rest ()) := by
    refine (shut_raise _).seq fun _ => ?_
    split
    · refine (shut_round _ _).seq fun z => ?_
      dsimp only
      split
      exacts [(shut_accounts ..).seq fun _ => shut_raise _, shut_raise _]
    · exact .pure trivial
  split
  exacts [(shut_accounts ..).seq fun _ => last, last]
/-- A root that is formed again. -/
theorem shut_rootOf (A b K j o) : Takes pairs (rootOf (X := X) A b K j o) 0 := by
  refine .step (a := 0) (Cost.mapM (a := 0) (fun a => ?_) _) le_rfl fun _ => shut_order _
  split
  · refine .step (a := 0) (.step (shut_order _) le_rfl fun _ => .step (a := 0) (.each (a := 0) fun _ => ?_) le_rfl fun _ => .pure trivial) le_rfl fun _ => shut_order _
    split; exacts [shut_order _, .pure trivial]
  · exact shut_order _
/-- A batch gives no such order. -/
theorem shut_prepare (A b size) : Shut (X := X) (prepare A b size) := by
  unfold prepare
  exact (shut_orders _).seq fun _ => (shut_settle ..).seq fun _ => (shut_round ..).seq fun _ => (shut_orders _).seq fun _ => Shut.seq (.lift (.sample fun _ _ => trivial)) fun _ =>
    (shut_settle ..).seq fun _ => (shut_round ..).seq fun _ => Shut.seq (.lift (.sample fun _ _ => trivial)) fun _ => (shut_round ..).seq fun _ =>
    Shut.seq (.forM (a := 0) (fun _ => shut_examine ..) _) fun _ => Shut.seq (.lift (.each (a := 0) fun _ => shut_rootOf ..)) fun _ => (shut_raise _).seq fun _ =>
    .mapM (a := 0) (fun _ => (shut_orders _).seq fun _ => .pure trivial) _
end Second
open Second
/-- A batch opens no pair. -/
theorem prepare_opened (fine : X.Fine C C' ε) {A b size r} {u u' : Here C key t} (h : Runs C C' Q key g _ (prepare A b size).run u r u') : u'.2.2.1.opened = u.2.2.1.opened :=
  Stays.path_takes (L := fun u u' : Here C key t => u'.2.2.1.opened = u.2.2.1.opened) (fun _ => rfl) (fun _ _ _ a b => b.trans a)
    (fun x u r u' w s => (staysHeld p X C C' Q ε key g t fine _ u r u' s.1).2.2 fun j l d ψ ψ' e => by cases e; cases w) (shut_prepare A b size).run h
/-- An admitted list meets the premises of the claims on lists. -/
theorem listed_of {next B l plan} {u : Here C key t} (i : Inv C C' key g _ next B u) (z : Zero u.2) (ad : B.Admits X Q (.list l plan))
    (pick : ∀ x y, firstRank (chalAt g.hash key l x y) ≠ none) : Listed C key g t l plan u := by
  obtain ⟨act, card, mk, nd, ne, short, coin, stock, sum, chain⟩ := ad
  have item (y) (h : y ∈ .coin l.coin :: l.items) : Begun B (X.batch y) ∧ ∀ j ∈ X.makers y \ C, u.2.2.1.desk.book.mark j y = some .free := by
    rcases List.mem_cons.1 h with rfl | h
    · exact i.others _ (List.mem_append_right _ (List.mem_map_of_mem coin))
    · obtain ⟨x, hx, rfl | rfl⟩ := mem_items.1 h
      · obtain ⟨y, hy, e, -⟩ := (stock x hx).2
        exact e ▸ ⟨i.given y (i.attempts y hy).1, fun j hj => ((i.attempts y hy).2 j hj).1⟩
      · exact i.others _ (List.mem_append_left _ (List.mem_map_of_mem (stock x hx).1))
  have into {y} (h : y ∈ .coin l.coin :: l.items) {j} (hj : j ∈ l.signers \ C) : j ∈ X.makers y \ C := sdiff_subset_sdiff (mk y h) le_rfl hj
  refine ⟨i.set, z, ⟨card, mk, nd, ne, short⟩, fun j hj => ⟨fun y h => (item y h).2 j (into h hj), fun x hx => ?_, by_contra fun c => (i.answered j _ c).2 coin⟩,
    fun y h => i.fixed y (item y h).1, sum, chain, pick⟩
  obtain ⟨y, hy, e, e'⟩ := (stock x hx).2
  rw [← e, ← e']
  exact ((i.attempts y hy).2 j (e ▸ into (List.mem_cons_of_mem _ (mem_items.2 ⟨x, hx, .inl rfl⟩)) hj)).2
variable (C' key g) in
/-- The leaves of the cheaters in the batch were known calls on the Commits of honest code. -/
def Rooted (b : Name) (N : X.Net (Memory X)) : Prop := ∀ j ∈ C, (N.roots b).1 j = some (root key g b j) ∧ Known key g (N.roots b).2 b j
/-- So each attempt of the batch is clean. -/
theorem Rooted.clean (fine : X.Fine C C' ε) {b a : Name} {u : Here C key t} (h : Rooted (C := C) key g b u.1) (z : Zero u.2) (ha : a ∈ X.attempts b) :
    Clean C u.1 a (g.honest C' key u.2.1 u.2.2.2 a) := by
  intro j hj
  obtain ⟨m, c⟩ := mem_inter.1 hj
  have la := Batch.mem_leaves.2 ⟨ha, m⟩
  rw [(Batch.batch_attempt fine.ok).1 ha, (trueAhead p X C C' 0 ε key g t fine u.2 z j (fine.sub c) a).2.1]
  refine ⟨_, 0, _, _, (h j c).1, (h j c).2.1, List.length_map _, ?_, (h j c).2.2 a la⟩
  rw [leafs, List.zip_map_right]
  exact List.mem_map.2 ⟨(a, a), by rw [List.zip_eq_zipWith, List.zipWith_self]; exact List.mem_map_of_mem la, rfl⟩
/-- With true keys and Commits, the first batch gives 35 attempts, and the first `T` holders serve a list on the oldest items. -/
theorem second_list (h : Met p d X) (fine : X.Fine C C' (bits 256)) (hk : KeyTest key.2) (hQ : 36 ≤ Q) (k1 : 1 ≤ k) (k5 : k ≤ 5) (tk : t.keys = 0) (tc : t.commit = 0)
    (pick : ∀ (l : Listing p) x y, firstRank (chalAt g.hash key l x y) ≠ none) {B' : Books p} {u' : Here C key t}
    (run : Runs' C C' Q key g _ (coordinator' X Q (rule X k msg) (n + 2)) ({ own := (cheat C key.pub t).start }, {}, {}, {}) B' u') : let b := fresh X {}
    ∃ x K w r v, let B := ({} : Books p).afterBatch X b (.ok x); let l := oldest X B k (msg B)
      X.crew b = univ ∧ K ⊆ (X.attempts b).toFinset ∧ #K = 1 ∧ x.map (·.attempt) = (X.attempts b).filter (· ∉ K) ∧ (∀ j, j ∈ l.signers ↔ j.val < p.T) ∧
      (36 * b ∉ K → l.positions[0]? = some ⟨36 * b, commitment B (36 * b), 128 * b⟩) ∧
      Listed C key g t l (List.replicate k 3) w ∧ w.2.2.1.opened = ∅ ∧ Runs' C C' Q key g _ (serve' key.pub B.sum l (List.replicate k 3)) w r v ∧
      Rooted (C := C) key g b v.1 ∧ Zero v.2 ∧ Inv C C' key g _ (rule X k msg) (B.afterList l r) v ∧
      Runs' C C' Q key g _ (session' key.pub Q (rule X k msg) n (B.afterList l r)) v B' u' := by
  intro b
  obtain ⟨crew, u, r, w, i, h1, shut, inv, h2⟩ := first_batch h fine hk hQ run
  obtain ⟨⟨x, rfl⟩, roots⟩ := batchPasses_of staysZero p X C C' Q _ key g t fine tk tc _ _ u r w i h1
  obtain ⟨K, sub, one, xs⟩ := prepare_gave h.laid i.size h1
  have nd : (x.map (·.attempt)).Nodup := xs ▸ (h.laid.apart b).1.filter _
  have own : ∀ y ∈ x, y.attempt ∈ X.attempts b := fun y hy => (List.mem_filter.1 (xs ▸ List.mem_map_of_mem hy)).1
  have len : x.length = 35 := by
    rw [← List.length_map (·.attempt), ← List.toFinset_card_of_nodup nd, xs, List.toFinset_filter, show ({a ∈ _ | decide (a ∉ K) = true} : Finset ℕ) =
      (X.attempts b).toFinset \ K by ext; simp [b], card_sdiff_of_subset sub, (h.laid.apart b).2, one]
  have nx := rule_lists (k := k) h.laid h.ok k5 msg (B := {}) (b := b) (x := x) (by rw [crew]; exact subset_univ _) nd own (by omega)
  dsimp only at nx
  set B := ({} : Books p).afterBatch X b (.ok x) with eB
  have ⟨act, a₂, κ₂⟩ : B.active = univ ∧ B.attempts = x ∧ B.kits = List.range' (128 * b) 128 := by
    simp [eB, Books.afterBatch, Books.active, h.laid.items, List.filterMap_append, List.filterMap_map]
  have big : p.T ≤ p.N := by have := h.ok.holders; omega
  have enough : Enough X B k := by_contra fun n => by rw [rule, if_neg n] at nx; cases nx
  have ad : B.Admits X Q (.list (oldest X B k (msg B)) (List.replicate k 3)) := oldest_admitted k1 k5 (by simpa [act] using big) enough _
  obtain ⟨r, v, h3, h4⟩ := turn_list nx ad h2
  have zw : Zero w.2 := staysZero p X C C' Q _ key g t fine _ _ _ _ _ (runs_plain.2 h1) i.zero
  have L := listed_of inv zw ad (pick _)
  have beside := (serves p X C C' Q _ key g _ fine _ _ _ w r v L.set L.form L.free L.fixed L.sum L.chain h3).1
  refine ⟨x, K, w, r, v, crew, sub, one, xs, fun j => ?_, fun audited => ?_, L, (prepare_opened fine h1).trans shut, h3,
    fun j hj => beside.roots ▸ roots j (mem_inter.2 ⟨crew ▸ mem_univ j, hj⟩), staysZero p X C C' Q _ key g t fine _ _ _ _ _ h3 zw,
    inv.list Sound.keeps keepsNet serves fine ad h3, h4⟩
  · show j ∈ panel B.active 0 p.T ↔ _
    simp only [act, panel, mem_filter, mem_univ, true_and, rank_univ, card_univ, Fintype.card_fin, Nat.zero_add]
    exact ⟨fun ⟨i, hi, e⟩ => by rw [e, Nat.mod_eq_of_lt (by omega)]; exact hi, fun e => ⟨j, e, (Nat.mod_eq_of_lt j.2).symm⟩⟩
  · have made {y : Item} (hy : y ∈ X.items b) : B.active ⊆ X.makers y := by rw [makers, ((h.ok.items b).2 y).1 hy, crew]; exact subset_univ _
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' k1
    rw [oldest, a₂, κ₂, serving_all nd fun n hn => made (by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hn; simpa [h.laid.items, h.laid.attempts] using own y hy),
      serving_all (List.nodup_range' (step := 1)) fun n hn => made (by simpa [h.laid.items] using hn), xs, h.laid.attempts, List.range'_succ (n := 35),
      List.filter_cons_of_pos (by simpa using audited), List.range'_succ (n := 127)]
    rfl

end RobustTables.Witness.Names
