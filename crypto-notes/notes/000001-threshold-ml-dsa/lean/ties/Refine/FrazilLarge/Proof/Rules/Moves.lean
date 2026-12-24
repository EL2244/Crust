import Refine.FrazilLarge.Proof.Rules.Stores
/-! # Each call keeps the rules -/
noncomputable section
namespace Refine.FrazilLarge.Holder.Rule
open Aeneas Aeneas.Std Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.stock (Held)
open frazil_large.list (Signer Position)
open frazil_large.party (Approval)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Frazil (Ident)

section
variable {α β : Type}
theorem ebind {x : Except Abort α} {f : α → Except Abort β} {r} (h : (x >>= f) = .ok r) : ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x <;> simp_all [Bind.bind, Except.bind]
theorem test_ok {c : Prop} {e u} (h : test c e = .ok u) : c := by
  by_contra z
  simp [test, z] at h
theorem orElse_ok {e} {x : Option α} {a} (h : orElse e x = .ok a) : x = some a := by cases x <;> simp_all [orElse]
theorem obind {x : Option α} {f : α → Option β} {r} (h : (x >>= f) = some r) : ∃ a, x = some a ∧ f a = some r := Option.bind_eq_some_iff.1 h
theorem omapM (f : α → Option β) : ∀ (l : List α) r, l.mapM f = some r → List.Forall₂ (fun a b => f a = some b) l r
  | [], r, h => by obtain rfl : [] = r := by simpa using h
                   exact .nil
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    obtain ⟨x, hx, h⟩ := obind h
    obtain ⟨y, hy, h⟩ := obind h
    obtain rfl : x :: y = r := by simpa using h
    exact .cons hx (omapM f l y hy)
theorem left_of {R : α → β → Prop} {l r} (h : List.Forall₂ R l r) {a} (m : a ∈ l) : ∃ b, R a b := by
  induction h with
  | nil => simp at m
  | cons x _ ih => rcases List.mem_cons.1 m with rfl | m; exacts [⟨_, x⟩, ih m]
theorem map_of {γ : Type} {f : α → γ} {g : β → γ} {l r} (h : List.Forall₂ (fun a b => g b = f a) l r) : r.map g = l.map f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [x, ih]
theorem parted {l : List α} {i o} (h : l[i]? = some o) : ∃ a c, l = a ++ o :: c ∧ l.eraseIdx i = a ++ c ∧ ∀ y, l.set i y = a ++ y :: c := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact ⟨l.take i, l.drop (i + 1), by simp, List.eraseIdx_eq_take_drop_succ .., fun y => by rw [List.set_eq_take_append_cons_drop, if_pos lt]⟩
end

def st (m : Memory) : St := ⟨Has (·.coins) m.store, Has (·.kits) m.store, Has (·.attempts) m.store, m.lists.map rowOf⟩
structure Ok (m : Memory) (seen : List Bytes) (log : List Event) : Prop where
  inv : Inv (st m) seen log
  apart : (m.store.map dig).Nodup
  known : ∀ d ∈ m.store.map dig, d ∈ seen
variable {m m' : Memory} {seen : List Bytes} {log : List Event} {p : Profile} {b : Bytes} {s : Signer}
theorem Ok.less (h : Ok m seen log) (u : Sub m'.store m.store) (l : m'.lists.Sublist m.lists) : Ok m' seen log :=
  ⟨by simpa using h.inv.less (σ' := st m') none (by simp) (fun x z => .inl (u.coins x z)) (fun x z => .inl (u.kits x z)) (fun x z => .inl (u.attempts x z)) (l.map _),
    h.apart.sublist u.digs, fun d z => h.known d (u.digs.subset z)⟩
theorem Ok.sweep (h : Ok m seen log) : Ok m.sweep seen log := h.less (.of_sublist List.filter_sublist) (.refl _)
theorem Ok.close (h : Ok m seen log) (i : ℕ) : Ok (m.close i) seen log := h.less (.refl _) (List.eraseIdx_sublist ..)
theorem list_at {i o} (h : m.list b = some (i, o)) : m.lists[i]? = some o := by
  obtain ⟨j, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨x, a, e⟩ := Option.map_eq_some_iff.1 h
  cases e; exact a
theorem Ok.show (h : Ok m seen log) {k o i key} (e : m.lists[k]? = some o) (t : o.keys[i]? = some key) :
    Ok (m.show k o i key) seen (log ++ [.shown o.label i]) := by
  obtain ⟨a, c, e1, e2, -⟩ := parted e
  obtain ⟨f1, f2, f3, f4⟩ := freed_has (o.positions.drop (i + 1)).reverse m.store
  have inv := h.inv
  rw [st, e1, List.map_append, List.map_cons] at inv
  have inv := inv.show (A' := Has (·.attempts) ((o.positions.drop (i + 1)).reverse.foldl Memory.freed m.store)) (i := i)
    (List.getElem?_eq_some_iff.1 t).1 fun x z => (f4 x z).imp_right fun z => by
      rw [List.map_reverse, List.mem_reverse, List.map_drop] at z
      obtain ⟨j, hj⟩ := List.getElem?_of_mem z
      exact ⟨i + 1 + j, by omega, by rw [List.getElem?_drop] at hj; exact hj⟩
  have es : (m.show k o i key).store = (o.positions.drop (i + 1)).reverse.foldl Memory.freed m.store := by simp [Memory.show, t]
  refine ⟨?_, by rw [es, f1]; exact h.apart, by rw [es, f1]; exact h.known⟩
  simpa [rowOf] using inv.less (σ' := st (m.show k o i key)) none (by simp) (fun x z => .inl (f2 x (es ▸ z))) (fun x z => .inl (f3 x (es ▸ z)))
    (fun x z => .inl (es ▸ z)) (by simp [st, Memory.show, Memory.close, e2])
theorem Ok.entry (h : Ok m seen log) {x} (e : m.entry p b = some x) : x.2.lists.Sublist m.lists ∧ Ok x.2 seen (log ++
    ((m.list (b.drop 1)).filter fun y => byteAt b 0 = 7 ∧ y.2.keys[byteAt b 11]? = some ((b.drop 12).take 32)).toList.map
      fun y => .shown y.2.label (byteAt b 11)) := by
  have at11 : byteAt (b.drop 1) 10 = byteAt b 11 := by simp [byteAt, List.getD_eq_getElem?_getD]
  unfold Memory.entry at e
  dsimp only at e
  split_ifs at e with c1 c2 c3 c4 <;> cases e <;> try omega
  all_goals rcases l : m.list (b.drop 1) with _ | ⟨k, o⟩
  all_goals simp only [Option.elim, Option.filter, Option.toList, List.map_nil, List.append_nil, *, true_and, false_and, decide_false,
    Bool.false_eq_true, if_false, List.drop_drop]
  all_goals first
    | exact ⟨.refl _, h.sweep⟩
    | exact ⟨List.eraseIdx_sublist .., (h.close _).sweep⟩
    | (refine ⟨List.filter_sublist, Ok.sweep (h.less ?_ List.filter_sublist)⟩
       unfold Memory.spend
       cases m.store.batch _
       exacts [.refl _, .erased ..])
    | skip
  refine ⟨List.eraseIdx_sublist .., ?_⟩
  by_cases t : o.keys[byteAt b 11]? = some ((b.drop 12).take 32)
  · simpa [t] using (h.show (list_at l) t).sweep
  · simpa [t, Memory.show, Memory.close] using (h.close k).sweep
theorem Ok.settle : ∀ n m b log, Ok m seen log → (Memory.settle p n m b).2.lists.Sublist m.lists ∧ Ok (Memory.settle p n m b).2 seen (log ++ showings p n m b)
  | 0, m, b, log, h => by simpa [Memory.settle, showings] using h
  | n + 1, m, b, log, h => by
    unfold Memory.settle showings
    split
    · simpa using h
    · rcases e : m.entry p b with _ | x
      · simpa using h
      · obtain ⟨u, v⟩ := h.entry e
        obtain ⟨u', v'⟩ := Ok.settle n x.2 (b.drop x.1) _ v
        exact ⟨u'.trans u, by simpa using v'⟩

theorem find_at {x} (h : m.find b = some x) : At (m.store.map dig) x ∧ ∃ y, m.store[x.1]? = some y ∧ dig y = (ident x.2).1 := by
  obtain ⟨j, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨y, a, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨by simp [At, a, dig, ident], y, a, rfl⟩
theorem has_at {α : Type} {f : Held → alloc.vec.Vec (Option α)} {x : ℕ × view.Name} {v} (a : At (m.store.map dig) x)
    (h : (m.store[x.1]?.bind fun y => (f y).val[x.2.index.val]?.join) = some v) : Has f m.store (ident x.2) := by
  obtain ⟨y, e, h⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨y, List.mem_of_getElem? e, by simpa [At, e] using a, by simp [ident, h]⟩
theorem at_inj {d : List Bytes} (nd : d.Nodup) {x y : ℕ × view.Name} (a : At d x) (b : At d y) (e : ident x.2 = ident y.2) : x = y := by
  obtain ⟨i, ⟨u, v⟩⟩ := x
  obtain ⟨j, ⟨u', v'⟩⟩ := y
  obtain ⟨e1, e2⟩ : bytes u.val = bytes u'.val ∧ v.val = v'.val := by simpa [ident] using e
  obtain rfl : i = j := (List.getElem?_inj (List.getElem?_eq_some_iff.1 a).1 nd).1 (a.trans ((congrArg some e1).trans b.symm))
  obtain rfl : v = v' := UScalar.eq_of_val_eq e2
  obtain rfl : u = u' := Std.Array.ext _ _ (bytes_injective e1)
  rfl
theorem start_ok {A x} (e : m.start s A b = .ok x) : ∃ o S set, x.2.lists = m.lists ++ [o] ∧ o.signers = S ∧ o.mu = bytes A.mu.val ∧
    signersOf s.share.group.profile set = some S ∧ A.key = (s.share.group.kid, s.share.group.tr) ∧ bytes A.set.val = set ∧
    (Ok m seen log → Sub x.2.store m.store ∧ Ok x.2 seen (log ++ [.listed o.label o.signers o.mu (o.positions.map attemptName) (o.positions.map kitName)])) := by
  unfold Memory.start at e
  obtain ⟨_, -, e⟩ := ebind e
  obtain ⟨S, hS, e⟩ := ebind e
  obtain ⟨_, hA, e⟩ := ebind e
  obtain ⟨coin, h1, e⟩ := obind (orElse_ok e)
  obtain ⟨κ, h2, e⟩ := obind e
  obtain ⟨items, h3, e⟩ := obind e
  obtain ⟨positions, h4, e⟩ := obind e
  obtain ⟨_, h5, e⟩ := obind e
  cases e
  refine ⟨_, S, _, rfl, rfl, rfl, orElse_ok hS, (test_ok hA).1, (test_ok hA).2.1, fun h => ?_⟩
  have nd : (items.flatMap fun x => [x.1, x.2]).Nodup := by simpa [guard] using h5
  have ats : ∀ x ∈ items, At (m.store.map dig) x.1 ∧ At (m.store.map dig) x.2 := fun x hx => by
    obtain ⟨i, e⟩ := left_of (omapM _ _ _ h3).flip hx
    obtain ⟨u, hu, e⟩ := obind e
    obtain ⟨v, hv, e⟩ := obind e
    cases e
    exact ⟨(find_at hu).1, (find_at hv).1⟩
  have each : List.Forall₂ (fun x (y : Position) => attemptName y = ident x.1.2 ∧ kitName y = ident x.2.2 ∧
      (At (m.store.map dig) x.1 → Has (·.attempts) m.store (ident x.1.2)) ∧ (At (m.store.map dig) x.2 → Has (·.kits) m.store (ident x.2.2))) items positions :=
    (omapM _ _ _ h4).imp fun x y e => by
      obtain ⟨u, hu, e⟩ := obind e
      obtain ⟨v, hv, e⟩ := obind e
      cases e
      exact ⟨rfl, rfl, fun a => has_at a (Option.filter_eq_some_iff.1 hu).1, fun a => has_at a hv⟩
  have na : positions.map attemptName = items.map (ident ·.1.2) := map_of (each.imp fun _ _ a => a.1)
  have nk : positions.map kitName = items.map (ident ·.2.2) := map_of (each.imp fun _ _ a => a.2.1)
  obtain ⟨l1, l2, l3⟩ := lent_has items m.store h.apart ats
  let g : Held → Held := fun h => { h with coins := putAt h.coins coin.2.index.val none }
  have u : Sub ((items.foldl Memory.lent m.store).modify coin.1 g) (items.foldl Memory.lent m.store) :=
    .modify _ _ (g := g) (fun _ => rfl) (fun _ _ z => (put_none z).1) (fun _ _ => id) fun _ _ => id
  have d : ((items.foldl Memory.lent m.store).modify coin.1 g).map dig = m.store.map dig := (digs_modify _ _ (g := g) fun _ => rfl).trans l1
  have pw := (List.nodup_flatMap.1 nd).2
  refine ⟨u.trans l2, ?_, d ▸ h.apart, d ▸ h.known⟩
  have := h.inv.list (r := rowOf (starts s S (bytes A.mu.val) (ident coin.2) κ positions).1)
    (C' := Has (·.coins) _) (K' := Has (·.kits) _) (A' := Has (·.attempts) _)
    (let ⟨_, z, _⟩ := Option.map_eq_some_iff.1 h2; has_at (find_at h1).1 z) (fun x hx => ?_) (fun x hx => ?_) ⟨?_, ?_⟩ ⟨fun z => z rfl, rfl⟩
    (fun x z => ⟨l2.coins x (u.coins x z), fun e => has_gone (f := (·.coins)) (g := g) (l1 ▸ h.apart) (fun _ => rfl) (l1 ▸ (find_at h1).1) (by subst e; exact z)⟩)
    (fun x z => ⟨l2.kits x (u.kits x z), fun e => ?_⟩) fun x z => ⟨l2.attempts x (u.attempts x z), fun e => ?_⟩
  · simpa [st, rowOf] using this
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (show x ∈ items.map (ident ·.2.2) from nk ▸ hx)
    obtain ⟨z, e⟩ := left_of each hy
    exact e.2.2.2 (ats y hy).2
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (show x ∈ items.map (ident ·.1.2) from na ▸ hx)
    obtain ⟨z, e⟩ := left_of each hy
    exact e.2.2.1 (ats y hy).1
  · show (positions.map attemptName).Nodup
    rw [na, List.Nodup, List.pairwise_map]
    exact pw.imp_of_mem fun hx hy z e => z (a := _) (List.mem_cons_self ..) (by simp [at_inj h.apart (ats _ hx).1 (ats _ hy).1 e])
  · show (positions.map kitName).Nodup
    rw [nk, List.Nodup, List.pairwise_map]
    exact pw.imp_of_mem fun hx hy z e => z (a := _) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by simp [at_inj h.apart (ats _ hx).2 (ats _ hy).2 e])
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (show x ∈ items.map (ident ·.2.2) from nk ▸ e)
    exact (l3 y hy).2 (u.kits _ z)
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (show x ∈ items.map (ident ·.1.2) from na ▸ e)
    exact (l3 y hy).1 (u.attempts _ z)

end Refine.FrazilLarge.Holder.Rule
