import Refine.Frazil.Proof.Coordinator.Quiet
/-! # The books stay in order -/
noncomputable section
namespace Refine.Frazil.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open Refine.SeedEngine hiding sixFrom sixBytes unpackP IsSix
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.key (Group)
open frazil.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open seed_engine.relay (Relay)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P unpackP sixFrom sixBytes IsSix)
variable {g : Group} {b : Board} {S : ℕ} {μ : Bytes}

abbrev Item := ℕ × Ident
/-- The batches l agree with the items U that are not spent. -/
structure Agree (l : List Stored) (U : List Item) : Prop where
  once : U.Nodup
  names : (l.map (·.digest)).Nodup
  left : ∀ s ∈ l, s.left = U.countP (·.2.1 = s.digest)
  held : ∀ x ∈ U, ∃ s ∈ l, s.digest = x.2.1 ∧ (x.1 = 0 → s.attempts[x.2.2]?.join.isSome)
theorem Agree.perm {l U V} (h : Agree l U) (e : U.Perm V) : Agree l V :=
  ⟨e.nodup_iff.1 h.once, h.names, fun s hs => (h.left s hs).trans (e.countP_eq _), fun x hx => h.held x (e.mem_iff.2 hx)⟩
theorem same_digest {l : List Stored} (h : (l.map (·.digest)).Nodup) {s t} (hs : s ∈ l) (ht : t ∈ l) (e : s.digest = t.digest) : s = t :=
  List.inj_on_of_nodup_map h hs ht e
theorem kept_of {x : Ident} {s} (h : (b.batches.map (·.digest)).Nodup) (hs : s ∈ b.batches) (e : s.digest = x.1) :
    b.kept x = s.attempts[x.2]?.join := by
  unfold Board.kept
  rcases f : b.batches.find? (·.digest = x.1) with _ | t
  · simpa [e] using List.find?_eq_none.1 f s hs
  · have k : t.digest = x.1 := by simpa using List.find?_some f
    rw [f, same_digest h hs (List.mem_of_find?_eq_some f) (e.trans k.symm)]; rfl
theorem books_iff : Books g b ↔ Agree b.batches (b.unspent g) ∧ if Three g.profile ∧ ¬ Spreads g.profile then b.turn = 0 else b.turn < g.profile.n.val := by
  refine ⟨fun h => ⟨⟨h.once.1, h.once.2, h.left, fun x hx => ?_⟩, h.turn⟩, fun ⟨h, t⟩ => ⟨⟨h.once, h.names⟩, h.left, fun x hx => ?_, t⟩⟩
  · obtain ⟨⟨s, hs, e⟩, k⟩ := h.held x hx
    exact ⟨s, hs, e, fun z => kept_of h.once.2 hs e ▸ k z⟩
  · obtain ⟨s, hs, e, k⟩ := h.held x hx
    exact ⟨⟨s, hs, e⟩, fun z => (kept_of h.names hs e).symm ▸ k z⟩
theorem Books.moved {b b' : Board} (h : Books g b) (e : b'.unspent g = b.unspent g) (e' : b'.batches = b.batches) (t : b'.turn = b.turn) : Books g b' :=
  books_iff.2 (by rw [e, e', t]; exact books_iff.1 h)

theorem spend_agrees {y : Item} {U} (h : Agree b.batches (y :: U)) : Agree (b.spend y.1 y.2).batches U := by
  obtain ⟨s, hs, es, -⟩ := h.held y (by simp)
  obtain ⟨A, B, e⟩ := List.append_of_mem hs
  have nd := h.names
  rw [e, List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons, ← List.map_append] at nd
  have other : ∀ t ∈ A ++ B, t ∈ b.batches ∧ t.digest ≠ y.2.1 := fun t ht =>
    ⟨by rw [e]; simp at ht ⊢; tauto, fun k => nd.1 (List.mem_map.2 ⟨t, ht, k.trans es.symm⟩)⟩
  have idx : b.batches.findIdx (·.digest = y.2.1) = A.length := by
    rw [e, List.findIdx_append, List.findIdx_eq_length.2 fun t ht => by simpa using (other t (by simp [ht])).2]
    simp [List.findIdx_cons, es]
  have ls := h.left s hs
  rw [List.countP_cons_of_pos (by simp [es])] at ls
  have left : ∀ t ∈ A ++ B, t.left = U.countP (·.2.1 = t.digest) := fun t ht => by
    rw [h.left t (other t ht).1, List.countP_cons_of_neg (by simpa using (other t ht).2.symm)]
  have split : ∀ t ∈ b.batches, t = s ∨ t ∈ A ++ B := fun t ht => by rw [e] at ht; simp at ht ⊢; tauto
  have once := List.nodup_cons.1 h.once
  unfold Board.spend
  simp only [idx]
  rw [show b.batches[A.length]? = some s by simp [e], Option.elim]
  split_ifs with c
  · rw [show Board.batches _ = A ++ B by simp [Board.oweAll, e, List.eraseIdx_append_of_length_le]]
    refine ⟨once.2, nd.2, left, fun x hx => ?_⟩
    obtain ⟨t, ht, k⟩ := h.held x (by simp [hx])
    refine ⟨t, (split t ht).resolve_left fun z => ?_, k⟩
    have := (List.countP_pos_iff (p := fun x : Item => x.2.1 = s.digest)).2 ⟨x, hx, by simp [← k.1, z]⟩
    omega
  all_goals
    rw [show Board.batches _ = A ++ _ :: B by simp only [e, List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero]; rfl]
    refine ⟨once.2, by simpa [e] using h.names, fun t ht => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.1 (List.perm_middle.mem_iff.1 ht) with rfl | ht
      · dsimp only; omega
      · exact left t ht
    · obtain ⟨t, ht, k⟩ := h.held x (by simp [hx])
      rcases split t ht with rfl | ht'
      · refine ⟨_, List.mem_append_right _ List.mem_cons_self, k.1, fun z => ?_⟩
        first
          | (rw [List.getElem?_set_ne fun q => once.1 ((show y = x from Prod.ext (‹y.1 = 0›.trans z.symm) (Prod.ext (es.symm.trans k.1) q)) ▸ hx)]
             exact k.2 z)
          | exact k.2 z
      · exact ⟨t, by simp at ht' ⊢; tauto, k⟩
theorem spends_agree (L : List Item) {U} (h : Agree b.batches (L ++ U)) : Agree (L.foldl (fun b y => b.spend y.1 y.2) b).batches U := by
  induction L generalizing b with
  | nil => exact h
  | cons y L ih => exact ih (spend_agrees h)
theorem spends_keep (L : List Item) (b : Board) : (L.foldl (fun b y => b.spend y.1 y.2) b).unspent g = b.unspent g ∧
    (L.foldl (fun b y => b.spend y.1 y.2) b).turn = b.turn := by
  induction L generalizing b with
  | nil => exact ⟨rfl, rfl⟩
  | cons y L ih =>
    obtain ⟨-, a, c, d, e, -⟩ := spend_keeps b y.1 y.2
    refine ⟨(ih _).1.trans (by simp only [Board.unspent, a, c, d, e]), (ih _).2.trans ?_⟩
    beta_reduce; rw [spend_eq]; split <;> [rfl; (split_ifs <;> rfl)]

/-- The items of a position that the end of a list spends. -/
def spentAt (t : Prop) (k m : ℕ) (x : (Ident × Ident) × ℕ) : List Item :=
  (if x.2 < k then [(0, x.1.1)] else []) ++ if t ∧ x.2 < m then [(1, x.1.2)] else []
theorem spent_perm (t : Prop) (k m : ℕ) (l : List (Ident × Ident)) (i : ℕ) :
    ((l.zipIdx i).flatMap (spentAt t k m) ++ (((l.drop (k - i)).map Prod.fst).map (0, ·) ++
      (if t then (l.drop (m - i)).map Prod.snd else []).map (1, ·))).Perm
      (l.flatMap fun x : Ident × Ident => ((0, x.1) : Item) :: if t then [(1, x.2)] else []) := by
  refine List.perm_iff_count.2 fun a => ?_
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    have := ih (i + 1)
    have d : ∀ n, (x :: l).drop (n - i) = if i < n then l.drop (n - (i + 1)) else x :: l.drop (n - (i + 1)) := fun n => by
      split_ifs with c
      · rw [show n - i = n - (i + 1) + 1 by omega, List.drop_succ_cons]
      · rw [show n - i = 0 by omega, show n - (i + 1) = 0 by omega]; rfl
    rw [d k, d m]
    by_cases c : t <;> by_cases c1 : i < k <;> by_cases c2 : i < m <;>
      simp only [spentAt, c, c1, c2, if_true, if_false, List.zipIdx_cons, List.flatMap_cons, List.count_append, List.map_cons, List.count_cons,
        List.count_nil, true_and, false_and, List.map_nil] at this ⊢ <;> omega
theorem ends_books {f : Live} (k : ℕ) (h : Books g { b with run := some f }) (hb : b.run = none) : Books g (b.ends g f k) := by
  obtain ⟨h, t⟩ := books_iff.1 h
  let L := f.positions.zipIdx.reverse.flatMap (spentAt (Three g.profile) k (max k (f.named + f.asked))) ++ [(2, f.coin)]
  let b₁ : Board := { b with
    attempts := (f.positions.drop k).map Prod.fst ++ b.attempts
    kits := (if Three g.profile then (f.positions.drop (max k (f.named + f.asked))).map Prod.snd else []) ++ b.kits }
  have e : b.ends g f k = L.foldl (fun b y => b.spend y.1 y.2) b₁ := by
    unfold Board.ends
    simp only [L, List.foldl_append, List.foldl_flatMap, List.foldl_cons, List.foldl_nil]
    congr 2
    funext b x
    unfold spentAt
    split_ifs <;> rfl
  rw [e, books_iff, (spends_keep ..).1, (spends_keep (g := g) ..).2]
  refine ⟨spends_agree L (h.perm (List.perm_iff_count.2 fun a => ?_)), t⟩
  have := (spent_perm (Three g.profile) k (max k (f.named + f.asked)) f.positions 0).count_eq a
  have r := ((List.reverse_perm f.positions.zipIdx).flatMap_right (spentAt (Three g.profile) k (max k (f.named + f.asked)))).count_eq a
  simp only [Board.unspent, L, b₁, hb, Option.elim, List.map_append, List.count_append, List.count_cons, List.count_nil, Nat.sub_zero] at this r ⊢
  omega

theorem taken_perm (t : Prop) (A K : List Ident) (n : ℕ) (a : Item) :
    let Z := (A.zip (if t then K else A)).take n
    (Z.flatMap fun x => (0, x.1) :: if t then [(1, x.2)] else []).count a + ((A.drop Z.length).map (0, ·)).count a +
      ((if t then K.drop Z.length else K).map (1, ·)).count a = (A.map (0, ·)).count a + (K.map (1, ·)).count a := by
  by_cases c : t <;> simp only [c, if_true, if_false]
  · induction n generalizing A K with
    | zero => simp
    | succ n ih =>
      rcases A with _ | ⟨x, A⟩ <;> rcases K with _ | ⟨y, K⟩ <;> try simp
      have := ih A K
      simp only [List.count_cons, List.length_take, List.length_zip, List.map_drop] at this ⊢
      omega
  · induction n generalizing A with
    | zero => simp
    | succ n ih =>
      rcases A with _ | ⟨x, A⟩ <;> try simp
      have := ih A
      simp only [List.count_cons, List.length_take, List.length_zip, min_self, List.map_drop] at this ⊢
      omega
theorem resume_books (h : Books g b) : Books g (b.resume g).2 ∧ (b.resume g).1 ≠ .error .Used := by
  unfold Board.resume
  split
  swap
  · exact ⟨h, nofun⟩
  rename_i S μ _ hr
  dsimp only
  split
  · exact ⟨h, nofun⟩
  rename_i coin hc
  split
  · rename_i hm
    refine absurd ((mapM_isSome _ _).2 fun x hx => ?_) (by rw [hm]; nofun)
    have := (List.of_mem_zip (List.mem_of_mem_take hx)).1
    simpa using (h.held (0, x.1) (by simp [Board.unspent, this])).2 rfl
  · refine ⟨books_iff.2 ⟨(books_iff.1 h).1.perm (List.perm_iff_count.2 fun a => ?_), h.turn⟩, nofun⟩
    obtain ⟨C, eC⟩ : ∃ C, b.coins = coin :: C := List.head?_eq_some_iff.1 (Option.filter_eq_some_iff.1 hc).1
    have := taken_perm (Three g.profile) b.attempts b.kits b.schedule.length.val a
    simp only [Board.unspent, Board.send, Board.taken, hr, eC, Option.elim, List.count_append, List.count_cons, List.map_cons, List.count_nil,
      List.tail_cons] at this ⊢
    omega
theorem ended_books {f c} (h : Books g b) (hr : b.run = some f) (e : Ended g b f c) : Books g c := by
  obtain ⟨counts, owed, f', k, rfl, a, c⟩ := e
  exact ends_books k (Books.moved h (by simp only [Board.unspent, hr, Option.elim, a, c]) rfl rfl) rfl
theorem abandon_books (h : Books g b) : Books g (b.abandon g) := by
  unfold Board.abandon
  rcases e : b.run with _ | f
  · exact h
  · exact ended_books h e (close_ended b f f _ rfl rfl)

theorem length_mapM_ok {α β ε : Type} {f : α → Except ε β} {l : List α} {k : List β} (h : l.mapM f = .ok k) : k.length = l.length := by
  induction l generalizing k with
  | nil => cases h; rfl
  | cons a l ih =>
    rw [List.mapM_cons] at h
    rcases e : f a with _ | y <;> rcases e' : l.mapM f with _ | z <;> rw [e, e'] at h <;> cases h
    exact congrArg (· + 1) (ih e')
theorem add_books {γ o m x} (hp : Served g.profile) (h : Books g b) (hn : New b γ) (e : b.add g γ o m = .ok x) : Books g x.2 := by
  unfold Board.add at e
  dsimp only at e
  split_ifs at e
  all_goals
    rcases ea : (List.range o.attempts.val).mapM (keptAt g γ o m) with _ | all <;> rw [ea] at e <;> cases e
    have la : all.length = o.attempts.val := by simpa using length_mapM_ok ea
    obtain ⟨h, -⟩ := books_iff.1 h
    replace hn : ∀ s ∈ b.batches, s.digest ≠ γ := fun s hs c => hn s hs (c ▸ List.take_prefix ..)
    let V : List Item := (namesOf γ o.attempts.val).map (0, ·) ++ (namesOf γ o.kits.val).map (1, ·) ++ (namesOf γ o.coins.val).map (2, ·)
    have hV : ∀ y ∈ V, y.2.1 = γ ∧ (y.1 = 0 → y.2.2 < o.attempts.val) := by
      simp only [V, namesOf, List.map_map, List.mem_append, List.mem_map, List.mem_range]
      rintro _ ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) <;> simp [hi]
    have hU : ∀ y ∈ b.unspent g, y.2.1 ≠ γ := fun y hy k => by obtain ⟨s, hs, es, -⟩ := h.held y hy; exact hn s hs (es.trans k)
    refine books_iff.2 ⟨Agree.perm (U := b.unspent g ++ V) ⟨?_, ?_, fun s hs => ?_, fun y hy => ?_⟩ (List.perm_iff_count.2 fun a => ?_), ?_⟩
    · refine h.once.append ?_ fun y hy hy' => hU y hy (hV y hy').1
      have nd : ∀ (k n : ℕ), ((namesOf γ n).map (k, ·)).Nodup := fun k n =>
        (List.nodup_range.map (Prod.mk_right_injective γ)).map (Prod.mk_right_injective k)
      refine ((nd ..).append (nd ..) ?_).append (nd ..) ?_ <;> intro y <;> simp only [List.mem_append, List.mem_map] <;> grind
    · rw [List.map_append, List.map_singleton]
      exact h.names.append (List.nodup_singleton _) fun d hd hd' => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hd; exact hn s hs (List.mem_singleton.1 hd')
    · rw [List.countP_append]
      rcases List.mem_append.1 hs with hs | hs
      · rw [h.left s hs, (List.countP_eq_zero (l := V)).2 fun y hy => by simpa [(hV y hy).1] using (hn s hs).symm]; rfl
      · obtain rfl := List.mem_singleton.1 hs
        rw [List.countP_eq_zero.2 fun y hy => by simpa using hU y hy, List.countP_eq_length.2 fun y hy => by simpa using (hV y hy).1]
        simp [V, namesOf, Nat.add_assoc]
    · rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨s, hs, k⟩ := h.held y hy
        exact ⟨s, List.mem_append_left _ hs, k⟩
      · refine ⟨_, List.mem_append_right _ List.mem_cons_self, (hV y hy).1.symm, fun z => ?_⟩
        simp [List.getElem?_eq_getElem (la ▸ (hV y hy).2 z : y.2.2 < all.length)]
    · simp only [Board.unspent, V, List.map_append, List.count_append]; omega
    · have n0 : 0 < g.profile.n.val := by have := hp.sizes; omega
      show if _ then nextTurn _ o = 0 else nextTurn _ o < _
      unfold nextTurn
      by_cases a : Three g.profile <;> by_cases c : Spreads g.profile <;> simp [a, c, Nat.mod_lt _ n0]

theorem Books.listed (h : Books g b) : ∀ f ∈ b.run, Listed' b f := fun f hr y hy => (h.held (0, y.1) (by
  simp only [Board.unspent, show b.run = some f from hr, Option.elim, List.mem_append, List.mem_cons, List.mem_flatMap]
  exact .inr (.inr ⟨y, hy, .inl rfl⟩))).2 rfl
theorem round_books {answers x} (hf : FitBoard g.profile b) (h : Books g b) (e : b.round g answers = some x) : Books g x.2 ∧ x.1 ≠ .error .Used := by
  obtain rfl | ⟨f, hr, ⟨c, hc, k⟩ | ⟨u, counts, owed, f', e, a, c⟩⟩ := round_ends hf (Books.listed h) e
  · exact ⟨h, nofun⟩
  · have := ended_books h hr hc
    obtain rfl | ⟨u, e | e⟩ := k
    exacts [resume_books this, ⟨e ▸ this, u⟩, ⟨e ▸ Books.moved this rfl rfl rfl, u⟩]
  · exact ⟨e ▸ Books.moved h (by simp only [Board.unspent, show b.run = some f from hr, Option.elim, a, c]) rfl rfl, u⟩

/-! ## What is kept does not change -/
def Sub (l l' : List Stored) : Prop := ∀ s' ∈ l', ∃ s ∈ l, s.digest = s'.digest ∧ ∀ (i : ℕ) h, s'.attempts[i]?.join = some h → s.attempts[i]?.join = some h
theorem Sub.refl (l) : Sub l l := fun s hs => ⟨s, hs, rfl, fun _ _ e => e⟩
theorem Sub.trans {l l' l''} (a : Sub l l') (c : Sub l' l'') : Sub l l'' := fun s hs =>
  let ⟨t, ht, e, k⟩ := c s hs; let ⟨u, hu, e', k'⟩ := a t ht; ⟨u, hu, e'.trans e, fun i h q => k' i h (k i h q)⟩
theorem Sub.fades {b' : Board} (h : Books g b) (s : Sub b.batches b'.batches) : Fades b b' := fun x k e => by
  obtain ⟨t, ht, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨u, hu, d, q⟩ := s t (List.mem_of_find?_eq_some ht)
  rw [kept_of h.once.2 hu (d.trans (by simpa using List.find?_some ht))]
  exact q _ _ e
theorem spend_sub (b : Board) (kind : ℕ) (x : Ident) : Sub b.batches (b.spend kind x).batches := by
  rw [spend_eq]
  split
  · exact .refl _
  rename_i s hs
  split
  · exact fun t ht => ⟨t, List.mem_of_mem_eraseIdx ht, rfl, fun _ _ e => e⟩
  · intro t ht
    rcases List.mem_or_eq_of_mem_set ht with c | rfl
    · exact ⟨t, c, rfl, fun _ _ e => e⟩
    refine ⟨s, List.mem_of_getElem? hs, rfl, fun i h e => ?_⟩
    dsimp only at e
    split at e
    · rw [List.getElem?_set] at e
      split at e
      · split at e <;> cases e
      · exact e
    · exact e
theorem ends_sub (b : Board) (f : Live) (k : ℕ) : Sub b.batches (b.ends g f k).batches := by
  have fold : ∀ (L : List ((Ident × Ident) × ℕ)) (c : Board) (masked : ℕ), Sub c.batches (L.foldl (init := c) fun b x =>
      let b := if x.2 < k then b.spend 0 x.1.1 else b
      if Three g.profile ∧ x.2 < masked then b.spend 1 x.1.2 else b).batches := fun L => by
    induction L with
    | nil => exact fun _ _ => .refl _
    | cons x L ih =>
      intro c masked
      refine .trans ?_ (ih _ masked)
      dsimp only
      split_ifs
      exacts [Sub.trans (spend_sub _ _ _) (spend_sub _ _ _), spend_sub _ _ _, spend_sub _ _ _, .refl _]
  unfold Board.ends
  dsimp only
  refine Sub.trans ?_ (spend_sub _ _ _)
  generalize hc : ({ b with attempts := _, kits := _ } : Board) = c
  exact (show c.batches = b.batches by rw [← hc]) ▸ fold _ c _
theorem resume_batches (b : Board) : (b.resume g).2.batches = b.batches := by
  unfold Board.resume
  split
  · dsimp only
    split
    · rfl
    · split <;> rfl
  · rfl
theorem ended_sub {f c} (e : Ended g b f c) : Sub b.batches c.batches := by
  obtain ⟨counts, owed, f', k, rfl, -⟩ := e
  exact ends_sub { b with counts, owed, run := none } f' k
theorem abandon_sub (b : Board) : Sub b.batches (b.abandon g).batches := by
  unfold Board.abandon
  rcases b.run with _ | f
  · exact .refl _
  · exact ended_sub (close_ended b f f _ rfl rfl)
theorem round_sub {answers x} (hf : FitBoard g.profile b) (h : Books g b) (e : b.round g answers = some x) : Sub b.batches x.2.batches := by
  obtain rfl | ⟨f, hr, ⟨c, hc, k⟩ | ⟨u, counts, owed, f', e, a, c⟩⟩ := round_ends hf (Books.listed h) e
  · exact .refl _
  · have := ended_sub hc
    obtain rfl | ⟨u, e | e⟩ := k
    exacts [resume_batches c ▸ this, e ▸ this, e ▸ this]
  · exact e ▸ .refl _
theorem committed_kept {γ o m} {x : Ident} (hx : x.1 ≠ γ) : (b.committed g γ o m).2.kept x = b.kept x := by
  unfold Board.committed
  split
  swap
  · unfold Board.dropped; split <;> rfl
  rename_i y e
  split at e
  swap
  · cases e
  unfold Board.add at e
  dsimp only at e
  split at e
  swap
  · cases e
  rcases ea : (List.range o.attempts.val).mapM (keptAt g γ o m) with _ | all <;> rw [ea] at e <;> cases e
  simp [Board.kept, List.find?_append, hx.symm]

theorem keeps_holds : Keeps := fun g hp => by
  have := hp.sizes
  refine ⟨fun s => ⟨by simp [Board.unspent, fresh], nofun, by simp [Board.unspent, fresh], by show if _ then 0 = 0 else 0 < _; split <;> omega⟩, fun b hf h =>
    ⟨fun _ _ _ _ _ => Books.moved h rfl rfl rfl, ⟨by simp [Board.unspent, fresh], nofun, by simp [Board.unspent, fresh], h.turn⟩,
      fun γ o m _ => ⟨?_, fun k => by simp [Board.committed, Board.dropped, k], fun _ => committed_kept⟩, ⟨abandon_books h, (abandon_sub b).fades h⟩, ?_, fun o ho e t => ?_⟩⟩
  · unfold Board.committed Board.dropped
    by_cases hn : New b γ <;> simp only [hn, if_true, if_false]
    · split
      · exact add_books hp h hn ‹_›
      · exact Books.moved h rfl rfl rfl
    · exact h
  · rintro x (rfl | ⟨S, ctx, M, rfl⟩ | ⟨answers, e⟩)
    · exact ⟨(resume_books h).1, (resume_books h).2, Sub.fades h (by rw [resume_batches]; exact .refl _)⟩
    · unfold Board.begin
      split_ifs
      · exact ⟨h, nofun, fun _ _ e => e⟩
      · have := resume_books (Books.moved (b' := { b.abandon g with task := some (S, Board.muOf g ctx M) }) (abandon_books h) rfl rfl rfl)
        exact ⟨this.1, this.2, Sub.fades h (by rw [resume_batches]; exact abandon_sub b)⟩
      · exact ⟨h, nofun, fun _ _ e => e⟩
    · exact ⟨(round_books hf h e).1, (round_books hf h e).2, (round_sub hf h e).fades h⟩
  · simp only [Board.usual, Prod.mk.injEq, true_and] at e
    have := h.turn
    have := Nat.div_mul_le_self 512 g.profile.slots.val
    unfold Admits
    by_cases a : Three g.profile <;> by_cases c : Spreads g.profile <;> simp only [a, c, not_true, not_false_iff, and_true, and_false, false_and,
      if_true, if_false] at * <;> omega

end Refine.Frazil.Desk.Proof
