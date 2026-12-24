import Refine.FrazilLarge.Proof.Rules.Moves
import Refine.FrazilLarge.Proof.Profile.Sets
noncomputable section
namespace Refine.FrazilLarge.Holder
open Aeneas Aeneas.Std Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical Rule
open frazil_large.list (Signer)
open Common (Bytes)
variable {m m' : Memory} {seen : List Bytes} {log : List Event} {b : Bytes} {s : Signer}

theorem Rule.Ok.step (h : Ok m seen log) {i o y t} (e : m.lists[i]? = some o) (f : ∀ C K A a c, Inv ⟨C, K, A, a ++ rowOf o :: c⟩ seen log →
    Inv ⟨C, K, A, a ++ rowOf y :: c⟩ seen (log ++ t)) : Ok { m with lists := m.lists.set i y } seen (log ++ t) ∧ Ok (m.close i) seen (log ++ t) := by
  obtain ⟨a, c, e1, e2, e3⟩ := parted e
  have inv := h.inv
  rw [st, e1, List.map_append, List.map_cons] at inv
  have : Ok { m with lists := m.lists.set i y } seen (log ++ t) := ⟨by simpa [st, e3] using f _ _ _ _ _ inv, h.apart, h.known⟩
  exact ⟨this, this.less (.refl _) (by simp [Memory.close, e2, e3])⟩
theorem Rule.Ok.answer (h : Ok m seen log) {p j A kind x} (fit : ∀ o ∈ m.lists, FitList p j o) (e : m.answer s A kind b = some x) :
    Ok x.2 seen (log ++ answered s m A kind b) := by
  unfold Memory.answer at e
  unfold answered
  rcases l : m.list b with _ | ⟨i, o⟩ <;> simp only [l] at e ⊢
  · cases e
    split
    · simpa using h
    · rcases A with _ | A
      · simpa using h
      · rcases c : m.start { s with loads := m.loads } A b with _ | x
        · simpa [c, Except.toOption] using h
        · obtain ⟨o, _, _, e, -, -, -, -, -, z⟩ := start_ok (seen := seen) (log := log) c
          simpa [c, Except.toOption, e] using (z h).2
  · have at' := list_at l
    have f := fit o (List.mem_of_getElem? at')
    by_cases k0 : kind = 0
    · simp only [k0, if_true] at e ⊢
      cases e
      simpa using h.close i
    simp only [k0, if_false] at e ⊢
    obtain ⟨y, r, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [r]
    rcases y with _ | y
    · simpa using h.close i
    by_cases k1 : kind = 1
    · simp only [k1, if_true] at r ⊢
      obtain ⟨a, c, d⟩ := number_row r f.positions.1
      simpa using (h.step (y := y.1) at' fun _ _ _ _ _ z => d ▸ z.number (fun n => n a) c).1
    · simp only [k1, if_false] at r ⊢
      have u : o.picks ≠ [] := by
        split at r
        · exact ((tested _ o _ y).1 r).1
        · exact f.told.elim (fun z => absurd z.1 ((tested _ o _ y).2.1 r)) (·.1)
      obtain ⟨c, d, le⟩ := sends_row (show _ ∨ _ by split at r; exacts [.inl r, .inr r])
      have n : y.1.keys.length = o.keys.length + c := congrArg Row.sent d
      have := h.step (y := y.1) at' fun _ _ _ _ _ z => d ▸ Inv.sends u c _ _ le z
      rw [n]
      split
      exacts [this.2, this.1]
theorem Rule.Ok.call (h : Ok m seen log) {γ t} (fit : ∀ o ∈ m.lists, FitList s.share.group.profile s.share.me.val o) (c : Call s m γ t m')
    (new : ∀ x ∈ γ, x ∉ seen) : Ok m' (seen ++ γ.toList) (log ++ t) := by
  cases c with
  | salt b => simpa using (Ok.settle _ _ _ _ h).2
  | take i x b x' e t => simpa using h.less (m' := { m with store := m.store.set i x' }) (.took e t) (.refl _)
  | withdraw => simpa using (h.less (m' := { m with lists := [] }) (.refl _) (List.nil_sublist _)).sweep
  | discard loads => simpa using h.less (m' := ⟨[], [], loads⟩) (.of_sublist (List.nil_sublist _)) (List.nil_sublist _)
  | sign A b x e =>
    obtain ⟨u, v⟩ := Ok.settle (p := s.share.group.profile) 1024 m b log h
    unfold Memory.sign at e
    unfold events
    rcases c : m.settle s.share.group.profile 1024 b with ⟨_ | _ | ⟨kind, r⟩, m₁⟩ <;> rw [c] at u v e <;> simp only at e ⊢
    · cases e; simpa using v
    · cases e; simpa using v
    · split at e <;> rename_i z
      · cases e; simpa [z] using v
      · obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e
        simpa [z] using (v.answer (fun o ho => fit o (u.subset ho)) e').sweep
  | pass made _ e =>
    have more (x : stock.Held) (d : x.digest = made.digest) :
        Ok { m with store := m.store ++ [x] } (seen ++ [bytes made.digest.val]) log := by
      have d : dig x = bytes made.digest.val := by rw [dig, d]
      have f {α : Type} (g : stock.Held → alloc.vec.Vec (Option α)) (y) (z : Has g (m.store ++ [x]) y) :
          Has g m.store y ∨ some (bytes made.digest.val) = some y.1 := by
        obtain ⟨w, a, c⟩ := z
        rcases List.mem_append.1 a with a | a
        · exact .inl ⟨w, a, c⟩
        · obtain rfl : w = x := by simpa using a
          exact .inr (congrArg some (d.symm.trans c.1))
      refine ⟨h.inv.less (σ' := st _) (some _) new (f _) (f _) (f _) (.refl _), ?_, fun y z => ?_⟩
      · rw [List.map_append, List.nodup_append]
        exact ⟨h.apart, by simp, fun a ha c hc e => new _ rfl (by simpa [← d, ← show c = dig x by simpa using hc, ← e] using h.known a ha)⟩
      · rw [List.map_append, List.mem_append] at z
        exact z.elim (fun z => List.mem_append_left _ (h.known y z)) fun z => List.mem_append_right _ (by simpa [d] using z)
    unfold Holding at e
    split at e
    · obtain ⟨x, rfl, d, -⟩ := e; simpa using more x d
    · obtain ⟨x, rfl, d, -⟩ := e; simpa using more x d
    · obtain ⟨x, rfl, -⟩ := e
      exact ⟨by simpa [st] using h.inv.less (σ' := st m) (some _) new (fun _ => .inl) (fun _ => .inl) (fun _ => .inl) (.refl _), h.apart,
        fun y z => List.mem_append_left _ (h.known y z)⟩
theorem Lived.ok (h : Lived s m seen log) : Ok m seen log ∧ ∀ o ∈ m.lists, FitList s.share.group.profile s.share.me.val o := by
  induction h with
  | new loads => exact ⟨⟨Inv.new.less (σ' := st ⟨[], [], loads⟩) none (by simp) (by simp [st, Rule.Has]) (by simp [st, Rule.Has])
      (by simp [st, Rule.Has]) (by simp [st]), by simp, by simp⟩, by simp⟩
  | more _ c new fit ih => exact ⟨ih.1.call ih.2 c new, fit.lists.2⟩

theorem oneUse_holds : OneUse := fun s m seen log h =>
  have g := h.ok.1.inv.good
  ⟨g.coins, g.kits, g.sents, g.nums, fun before e after z => by have := g.order before e after z; cases e <;> exact this⟩
theorem final_holds : Final := by
  intro s m seen log h x hx i y n S μ l k e
  obtain ⟨a, c, d⟩ := h.ok.1.inv.final n S μ l k e
  exact ⟨fun z => by_contra fun w => a ⟨x, hx, by rw [z]; rfl, by rw [z]; exact w⟩, fun z => by_contra fun w => c _ z ⟨x, hx, rfl, w⟩,
    fun j z u => by_contra fun w => d j _ z u ⟨x, hx, rfl, w⟩⟩
theorem showings_shown {p} : ∀ n m b, ∀ e ∈ showings p n m b, ∃ c i, e = .shown c i
  | 0, _, _ => by simp [showings]
  | n + 1, m, b => by
    unfold showings
    split
    · simp
    · rcases m.entry p b with _ | x
      · simp
      · intro e he
        rcases List.mem_append.1 he with he | he
        · obtain ⟨y, -, rfl⟩ := List.mem_map.1 he
          exact ⟨_, _, rfl⟩
        · exact showings_shown n _ _ e he
theorem approves_holds : Approves := by
  intro s m A b g _ l
  obtain ⟨F, hl, F1, F2⟩ : ∃ F : Event → Option (Bytes × Bytes), l = (events s m A b).filterMap F ∧
      (∀ n S μ l k, F (.listed n S μ l k) = some (setBytes g.profile S, μ)) ∧ ∀ e, (∀ n S μ l k, e ≠ .listed n S μ l k) → F e = none :=
    ⟨_, rfl, fun _ _ _ _ _ => rfl, fun e h => by cases e <;> first | rfl | exact absurd rfl (h _ _ _ _ _)⟩
  have z (t : List Event) (h : ∀ e ∈ t, ∀ n S μ l k, e ≠ .listed n S μ l k) : t.filterMap F = [] :=
    List.filterMap_eq_nil_iff.2 fun e he => F2 e (h e he)
  rw [hl, events, List.filterMap_append]
  rw [z _ fun e he => by obtain ⟨c, i, rfl⟩ := showings_shown _ _ _ e he; simp, List.nil_append]
  split
  · rename_i kind r m₁ _
    split
    · exact .inl rfl
    unfold answered
    rcases m₁.list r with _ | ⟨i, o⟩ <;> dsimp only
    · split
      · exact .inl rfl
      rcases A with _ | A
      · exact .inl rfl
      rcases c : m₁.start { s with loads := m₁.loads } A r with _ | x
      · exact .inl (by simp [c, Except.toOption])
      · obtain ⟨o, S, set, e, rfl, e2, e3, e4, e5, -⟩ := start_ok (seen := []) (log := []) c
        unfold signersOf at e3
        split at e3 <;> rename_i t
        · exact .inr ⟨A, rfl, e4, by simp [c, Except.toOption, F1, e, e2, e5, ← Option.some.inj e3, g, Proof.setBytes_setOf t.1]⟩
        · cases e3
    · refine .inl (z _ fun e he => ?_)
      split at he
      · cases he
      · split at he
        · split at he
          · obtain rfl := List.mem_singleton.1 he; simp
          · obtain ⟨y, -, rfl⟩ := List.mem_map.1 he; simp
        · cases he
  · exact .inl rfl
/-- s' offers no more than s, but for attempts that meet F. -/
def Back (s' s : Store) (F : Frazil.Ident → Prop) : Prop := (∀ x, Rule.Has (·.coins) s' x → Rule.Has (·.coins) s x) ∧
  (∀ x, Rule.Has (·.kits) s' x → Rule.Has (·.kits) s x) ∧ ∀ x, Rule.Has (·.attempts) s' x → Rule.Has (·.attempts) s x ∨ F x
theorem Rule.Sub.back {s' s : Store} (h : Sub s' s) (F) : Back s' s F := ⟨h.coins, h.kits, fun x z => .inl (h.attempts x z)⟩
theorem Back.trans {a b c : Store} {F F' G} (h : Back a b F') (h' : Back b c F) (u : ∀ x, F x → G x) (v : ∀ x, F' x → G x) : Back a c G :=
  ⟨fun x z => h'.1 x (h.1 x z), fun x z => h'.2.1 x (h.2.1 x z), fun x z => (h.2.2 x z).elim
    (fun z => (h'.2.2 x z).imp_right (u x)) fun z => .inr (v x z)⟩
theorem Freed.more {t t' x} (h : Freed m t x) (l : m.lists.Sublist m'.lists) (u : t ⊆ t') : Freed m' t' x :=
  let ⟨o, a, i, j, c, d, e⟩ := h; ⟨o, l.subset a, i, j, c, u d, e⟩
theorem swept (m : Memory) : Sub m.sweep.store m.store := .of_sublist List.filter_sublist
theorem entry_lists {p x} (e : m.entry p b = some x) : x.2.lists.Sublist m.lists := by
  unfold Memory.entry at e
  dsimp only at e
  split_ifs at e <;> cases e <;> cases m.list (b.drop 1) <;>
    first | exact .refl _ | exact List.eraseIdx_sublist .. | exact List.filter_sublist
theorem settle_lists {p} : ∀ n (m : Memory) b, (Memory.settle p n m b).2.lists.Sublist m.lists
  | 0, m, b => .refl _
  | n + 1, m, b => by
    unfold Memory.settle
    split
    · exact .refl _
    · rcases e : m.entry p b with _ | x
      exacts [.refl _, (settle_lists n x.2 _).trans (entry_lists e)]
theorem entry_back {p x} (e : m.entry p b = some x) : Back x.2.store m.store (Freed m
    (((m.list (b.drop 1)).filter fun y => byteAt b 0 = 7 ∧ y.2.keys[byteAt b 11]? = some ((b.drop 12).take 32)).toList.map
      fun y => .shown y.2.label (byteAt b 11))) := by
  have at11 : byteAt (b.drop 1) 10 = byteAt b 11 := by simp [byteAt, List.getD_eq_getElem?_getD]
  unfold Memory.entry at e
  dsimp only at e
  split_ifs at e with c1 c2 c3 c4 <;> cases e <;> try omega
  all_goals rcases l : m.list (b.drop 1) with _ | ⟨k, o⟩
  all_goals simp only [Option.elim, Option.filter, *, true_and, List.drop_drop]
  all_goals first
    | exact (swept _).back _
    | (refine ((swept _).trans ?_).back _
       unfold Memory.spend
       cases m.store.batch _
       exacts [.refl _, .erased ..])
    | skip
  by_cases t : o.keys[byteAt b 11]? = some ((b.drop 12).take 32)
  · obtain ⟨-, f2, f3, f4⟩ := freed_has (o.positions.drop (byteAt b 11 + 1)).reverse m.store
    have u := swept (m.show k o (byteAt b 11) ((b.drop 12).take 32))
    have es : (m.show k o (byteAt b 11) ((b.drop 12).take 32)).store = (o.positions.drop (byteAt b 11 + 1)).reverse.foldl Memory.freed m.store := by
      simp [Memory.show, t]
    refine ⟨fun x z => f2 x (es ▸ u.coins x z), fun x z => f3 x (es ▸ u.kits x z), fun x z => (f4 x (es ▸ u.attempts x z)).imp_right fun z => ?_⟩
    rw [List.map_reverse, List.mem_reverse, List.map_drop] at z
    obtain ⟨j, hj⟩ := List.getElem?_of_mem z
    exact ⟨o, List.mem_of_getElem? (list_at l), byteAt b 11, byteAt b 11 + 1 + j, by omega, by simp [t], by rwa [List.getElem?_drop] at hj⟩
  · refine ((swept _).trans ?_).back _
    simp only [Memory.show, t, if_false]
    exact .refl _
theorem settle_back {p} : ∀ n (m : Memory) b, Back (Memory.settle p n m b).2.store m.store (Freed m (showings p n m b))
  | 0, m, b => (Sub.refl _).back _
  | n + 1, m, b => by
    unfold Memory.settle showings
    split
    · exact (Sub.refl _).back _
    · rcases e : m.entry p b with _ | x
      · exact (Sub.refl _).back _
      · exact (settle_back n x.2 (b.drop x.1)).trans (entry_back e) (fun _ z => z.more (.refl _) (List.subset_append_left ..))
          fun _ z => z.more (entry_lists e) (List.subset_append_right ..)
theorem answer_sub (h : Ok m seen log) {A kind x} (e : m.answer s A kind b = some x) : Sub x.2.store m.store := by
  unfold Memory.answer at e
  rcases l : m.list b with _ | ⟨i, o⟩ <;> simp only [l] at e
  · cases e
    split
    · exact .refl _
    · rcases A with _ | A
      · exact .refl _
      · rcases c : m.start { s with loads := m.loads } A b with _ | x <;> simp only [Option.elim, c]
        · exact .refl _
        · obtain ⟨o, _, _, -, -, -, -, -, -, z⟩ := start_ok (seen := seen) (log := log) c
          exact (z h).1
  · split at e
    · cases e; exact .refl _
    · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 e
      rcases y with _ | y
      · exact .refl _
      · dsimp only; split <;> exact .refl _
theorem erased_holds : Erased := by
  refine ⟨fun s m seen log γ t m' h c x new => ?_, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  have done {t} (z : Back m'.store m.store (Freed m t)) : (Offers (·.coins) m' x → Offers (·.coins) m x) ∧ (Offers (·.kits) m' x → Offers (·.kits) m x) ∧
    (Offers (·.attempts) m' x → Offers (·.attempts) m x ∨ Freed m t x) := ⟨z.1 x, z.2.1 x, z.2.2 x⟩
  cases c with
  | salt b => exact done (settle_back ..)
  | take i y b y' e t => exact done ((Sub.took e t).back _)
  | withdraw => exact done ((swept _).back _)
  | discard loads => exact done ((Sub.of_sublist (List.nil_sublist _)).back _)
  | sign A b y e =>
    refine done ?_
    have v := (Ok.settle (p := s.share.group.profile) 1024 m b log h.ok.1).2
    have u := settle_back (p := s.share.group.profile) 1024 m b
    unfold Memory.sign at e
    unfold events
    rcases c : m.settle s.share.group.profile 1024 b with ⟨_ | _ | ⟨kind, r⟩, m₁⟩ <;> rw [c] at u v e <;> simp only at e ⊢
    · cases e; simpa using u
    · cases e; simpa using u
    · split at e
      · cases e; exact ((Sub.refl _).back fun _ => False).trans u (fun _ z => z.more (.refl _) (List.subset_append_left ..)) fun _ => False.elim
      · obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e
        exact (((swept _).trans (answer_sub v e')).back fun _ => False).trans u (fun _ z => z.more (.refl _) (List.subset_append_left ..))
          fun _ => False.elim
  | pass made _ e =>
    have f {α : Type} (g : stock.Held → alloc.vec.Vec (Option α)) (y : stock.Held) (d : y.digest = made.digest)
        (z : Offers g { m with store := m.store ++ [y] } x) : Offers g m x := by
      obtain ⟨w, a, c⟩ := z
      rcases List.mem_append.1 a with a | a
      · exact ⟨w, a, c⟩
      · obtain rfl : w = y := by simpa using a
        exact absurd (congrArg some (d ▸ c.1)) new
    unfold Holding at e
    split at e
    · obtain ⟨y, rfl, d, -⟩ := e; exact ⟨f _ y d, f _ y d, fun z => .inl (f _ y d z)⟩
    · obtain ⟨y, rfl, d, -⟩ := e; exact ⟨f _ y d, f _ y d, fun z => .inl (f _ y d z)⟩
    · obtain ⟨y, rfl, -⟩ := e; exact ⟨id, id, .inl⟩
theorem tested_holds : Tested := tested

end Refine.FrazilLarge.Holder
