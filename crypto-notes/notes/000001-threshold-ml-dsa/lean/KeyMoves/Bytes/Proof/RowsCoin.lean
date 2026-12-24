import KeyMoves.Bytes.Proof.RowsKit

/-! # Bytes and symbols: the reply to round 3 of a resharing -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open Case hiding str bits value run Key Word Run
variable {T : Sorts} {F : Frame T} (X : Case F) (C : Picks (On T)) (i : Bool)

variable {X}
theorem seal_honest {b : Book F} {z k} (e : b.seal X.G z = .honest k) : b.Has (.seal k) := by
  unfold Book.seal at e
  split at e
  · split at e
    · next a => cases e; exact find_has a
    all_goals cases e
  all_goals cases e
theorem all_lines {K : Com (On T)} (ok : K.Ok X.G.D) {j} (m : j ∈ K.all) : j ∈ lines := by
  have := mem_Icc.1 m; have := ok.2.1; simp only [lines, List.mem_range'_1]; omega
/-- The hashes of cells in a reply to round 3, and their readings. -/
theorem listed_seals {u : Store F} {b₀ : Book F} {p m h} (kept : X.Kept u.book b₀ (Act.openCoin p m h).strings) {S A : Finset ℕ} (hS : ∀ j ∈ S, j ∈ lines)
    (hA : ∀ j ∈ A, j ∈ lines) : X.Stays u.book (·.seals X.G (listed S fun j => listed (A.erase j) (h j)))
      (listed S fun j => listed (A.erase j) fun l => b₀.seal X.G (h j l)) ∧
    ∀ j ∈ S, X.Stays u.book (·.sealRow X.G (listed (A.erase j) (h j))) (listed (A.erase j) fun l => b₀.seal X.G (h j l)) := by
  have row (j) (m : j ∈ S) : X.Stays u.book (·.sealRow X.G (listed (A.erase j) (h j))) (listed (A.erase j) fun l => b₀.seal X.G (h j l)) := by
    have := Kept.sealRow (x := listed (A.erase j) (h j)) (kept.mono fun d e => by
      simp only [listed, List.map_map, List.mem_map, mem_rising, Function.comp] at e
      obtain ⟨l, a, rfl⟩ := e
      simp only [Act.strings, List.mem_flatMap, List.mem_map]
      exact ⟨j, hS j m, l, hA l (mem_of_mem_erase a), rfl⟩)
    simpa only [Book.sealRow, listed, List.map_map, Function.comp_def] using this
  refine ⟨fun b l f => ?_, row⟩
  simp only [Book.seals]
  conv_lhs => rw [listed, List.map_map]
  exact List.map_congr_left fun j m => congrArg (j, ·) (row j (mem_rising.1 m) b l f)
theorem entries_append {b : Book F} {end_ th a a' c c'} (h : X.Entries b end_ th a a') (h' : X.Entries b end_ th c c') : X.Entries b end_ th (a ++ c) (a' ++ c') :=
  List.rel_append h h'
theorem all_two {A B α : Type} (l : List A) (l' : List B) (f : A ⊕ B → Code F Bool) (g : Unit → Code F α) :
    (all l (fun a => f (.inl a)) >>= fun _ => all l' (fun a => f (.inr a)) >>= g) = all (l.map .inl ++ l'.map .inr) f >>= g := by
  simp only [all, List.forM_eq_forM, List.forM_append, List.forM_map, bind_assoc]
theorem ite_both {β : Type} {A H : Prop} {_ : Decidable A} {_ : Decidable H} {g : Unit → Option β} :
    (if A then (if H then some () else none).bind g else none) = (if A ∧ H then some () else none).bind g := by
  by_cases A <;> by_cases H <;> simp [*]
variable (X)

theorem step_openCoin (p m h) : X.StepOk C i (.openCoin p m h) := StepOk.heeding rfl fun k u s s' tr b₀ ev st => by
  have sl {r r'} (fl : X.Fields u.book r r') (fine : r'.Fine X.G.D p m) := listed_seals st.kept (S := r.sets.2) (A := (r.invite.side true).all)
    (fl.sets ▸ (cast_length fine).2.2.2.2) fun j a => all_lines (fine.sides true).1 (by rwa [fl.side, Scene.com_all])
  refine and_assoc.1 ⟨tied_on st.base fun r r' rel fl fine => ⟨?_, ?_⟩, fun u₁ base le mode pr => ⟨fun _ _ => False, ?_⟩⟩
  · show List.Forall₂ _ (if r.me.new then _ else _) (if r'.me.new then _ else heed r' _ (r'.others.map _ ++ (listed r'.sets.2 fun j => listed ((r'.invite.side true).all.erase j) _).map _))
    rw [fl.me, fl.others, fl.sets, fl.side, Scene.com_all]
    split
    · exact .nil
    refine heed_any rel fine st.base.fine (entries_append (entries_plain all_empty) ?_) fun z => by simp [others_nil z, z, listed, rising]
    simp only [listed.eq_1 r.sets.2, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun j a => ⟨rfl, fun b l f => congrArg Entry.seals ((sl fl fine).2 j (mem_rising.1 a) b l f)⟩
  · have := cast_length fine
    show List.length (if r'.me.new then _ else _) ≤ _
    split
    · exact Nat.zero_le _
    · refine heed_length.trans ?_
      simp only [roles, List.length_map, List.length_append, veil_others, veil_sets, listed] at this ⊢; omega
  simp only [Book.act, Tr.Capped, not_false_eq_true, and_true, step, KeyMoves.step, openCoin, KeyMoves.openCoin, val_bind, val_guard, val_pure] at pr ⊢
  refine done_eq ite_bind (Done.bind (rowsRun_sim base.rel base.fine) ?_)
  rintro u₂ ⟨r, old, new⟩ ⟨r', old', new'⟩ - n ⟨lv, hs, rows, rfl, rfl, rows'⟩
  have fl := lv.rel.fields base.fine
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := fl.values
  dsimp only at *
  simp only [heeds, veil_runs, lv.run', Option.map_some, Option.elim_some, heed_veil, veil_others, veil_sets] at pr ⊢
  have fine := lives_fine lv base
  obtain ⟨all, row⟩ := listed_seals st.kept (S := r.sets.2) (A := new.all) (fl.sets ▸ (cast_length fine).2.2.2.2) fun j a =>
    all_lines (fine.sides true).1 (by rwa [rows'.sides.2, Scene.com_all])
  have nw : r'.me.new = r.me.new := by rw [fl.me]
  simp only [show r'.veil.me.new = r.me.new from nw, show r'.veil.invite.side true = X.G.com new from rows'.sides.2, nw, fl.sets, fl.others, Scene.com_all] at pr ⊢
  rw [if_pos (c := ∀ y ∈ listed r.sets.2 _, _) (by
    simp only [listed, List.forall_mem_map]
    intro j _ l _ x e
    split at e <;> cases e
    exact base.sound _ ((seal_honest ‹_›).up (st.le.trans le))), Option.bind_some]
  have last {v} (n : X.Next (X.Calm s' tr) u₁ v) {o o'} (e : o = o') : X.Done (X.Calm s' tr) (fun _ _ => False) v
      (hash (.seals r.th (listed r.sets.2 fun j => listed (new.all.erase j) (h j))) >>= fun d => pure (o, [], s.putRun p m
        (some { r with step := 5, seals := listed r.sets.2 fun j => listed (new.all.erase j) (h j), th := d })))
      (some (o', s'.putRun p m (some { r' with step := 5, seals := listed r.sets.2 fun j => listed (new.all.erase j) fun l => b₀.seal X.G (h j l), th := X.G.H (.seals r'.th (listed r.sets.2 fun j => listed (new.all.erase j) fun l => b₀.seal X.G (h j l))) })))
      (X.Post C i u₁ s' tr (.openCoin p m fun j l => b₀.seal X.G (h j l)) fun _ _ => False) :=
    Done.given (hash_gives (w' := .seals r'.th _) fun b l f => by simp only [Book.word, fl.th (by omega) b (n.le.trans l) f, all b (le.trans (n.le.trans l)) f])
      fun v' n' q => .of (.pure (post_run rfl base (n.trans n') e (.some (rows_next (lv.rel.up (n.trans n').le) n'.fine (by omega) rows (by omega)
        (stays_name q n'.wf.fit) (all.up (le.trans (n.trans n').le)) ⟨v2, v3, v4, v5, v6, v7, v8⟩))))
  by_cases new? : r.me.new = true
  · simp only [new?, if_true, List.not_mem_nil, false_imp_iff, implies_true]
    refine Done.bind (Sim.guard ?_) fun v _ _ _ n' _ => last (n.trans n') rfl
    rw [← fl.seals _ le_rfl base.fine, ← all _ le base.fine]
    have inj : Injective fun y : ℕ × List (ℕ × Seal (On T)) => (y.1, u₁.book.sealRow X.G y.2) := fun a c e =>
      Prod.ext (Prod.mk.inj e).1 (base.fine.sealRow_inj (Prod.mk.inj e).2)
    simp only [Book.seals, List.forall_mem_map, List.mem_map_of_injective inj]
  simp only [new?, Bool.false_eq_true, if_false] at pr ⊢
  let g (w : ℕ → ℕ → Seal (On T)) : Role ⊕ ℕ → Role × Entry (On T) := Sum.elim (·, .empty) fun j => (⟨true, j⟩, .seals (listed (new.all.erase j) (w j)))
  have e (w) : (r.others.map Sum.inl ++ (rising r.sets.2).map Sum.inr).map (g w) = r.others.map (·, .empty) ++
      (listed r.sets.2 fun j => listed (new.all.erase j) (w j)).map fun y => (⟨true, y.1⟩, .seals y.2) := by simp [g, listed.eq_1 r.sets.2]
  have := hears_sim (S := X.Calm s' tr) (i := 3) (ev := ev) (x := r.others.map Sum.inl ++ (rising r.sets.2).map Sum.inr) (g := g h) (g' := g fun j l => b₀.seal X.G (h j l))
    (s' := s') (lv.rel.up n.le) fine (by omega) (by
      rw [e, e]
      refine entries_append (entries_plain all_empty) ?_
      simp only [listed.eq_1 r.sets.2, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      exact fun j a => ⟨rfl, fun b l f => congrArg Entry.seals (row j (mem_rising.1 a) b (le.trans (n.le.trans l)) f)⟩)
    (by rw [e, n.signed]; exact pr) (by rintro (a | a) _ w ⟨⟩)
  rw [e, n.signed] at this
  have code := fun (z : Unit → Step F) => (all_two r.others (rising r.sets.2) (fun a => hears ev r 3 (g h a).1 (g h a).2) z)
  simp only [g, Sum.elim_inl, Sum.elim_inr] at code
  rw [show ∀ z : Unit → Step F, (Bytes.all (listed r.sets.2 fun j => listed (new.all.erase j) (h j)) (fun y => hears ev r 3 ⟨true, y.1⟩ (.seals y.2)) >>= z) =
    Bytes.all (rising r.sets.2) (fun j => hears ev r 3 ⟨true, j⟩ (.seals (listed (new.all.erase j) (h j)))) >>= z from fun z => by
      simp only [Bytes.all, listed.eq_1 r.sets.2, List.forM_eq_forM, List.forM_map], code]
  refine done_eq ite_both (Done.bind (this.cond (and_congr_right fun _ => ?_)) fun v _ _ _ n' _ => last (n.trans n') (congrArg (fun a => [ofCheck a]) v3.symm))
  simp only [List.forall_mem_append, List.forall_mem_map, listed.eq_1 r.sets.2, g, Sum.elim_inl, Sum.elim_inr]

end KeyMoves.Bytes
