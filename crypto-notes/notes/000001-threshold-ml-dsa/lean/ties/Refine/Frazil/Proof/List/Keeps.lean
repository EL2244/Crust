import Refine.Frazil.Proof.List.Joined
/-! # What a step keeps, and the reading of a list -/
noncomputable section
namespace Refine.Frazil.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.list (Signer Seeds Pass)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P Fp Six inSix sixFrom sixBytes pBytes pointP unpackP RedP RedSix IsP IsSix resP elSix elsSix)
open _root_.MoulinCores (Chal)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served Proof.modulus_served
attribute [local step] Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served Proof.in_slot_served Proof.order_fits_served

/-! ## The reading of a list -/
theorem nats_inj {ty : UScalarTy} {a b : List (UScalar ty)} (h : nats a = nats b) : a = b :=
  List.map_injective_iff.2 (fun _ _ e => UScalar.eq_of_val_eq e) h
theorem ints_inj {ty : IScalarTy} {a b : List (IScalar ty)} (h : ints a = ints b) : a = b :=
  List.map_injective_iff.2 (fun _ _ e => IScalar.eq_of_val_eq e) h
theorem taken_inj : Function.Injective taken := by
  rintro ⟨a, b, c, d, e⟩ ⟨a', b', c', d', e'⟩ h
  simp only [taken, Taken.mk.injEq, Shelf.bytes_eq] at h
  obtain ⟨h1, h2, rfl, h4, h5⟩ := h
  rw [UScalar.eq_of_val_eq h1, Shelf.vec_ext (nats_inj h2), Aeneas.Std.Array.ext _ _ (ints_inj h4), Aeneas.Std.Array.ext _ _ (ints_inj h5)]
theorem taken_iff (r : moulin_core.pick.Pick) (x : Chosen) : taken r = x.taken ↔ IsPick r x := by
  simp only [taken, Chosen.taken, Taken.mk.injEq, IsPick, Below, IntsAre]
theorem opened_inj : Function.Injective opened := by
  rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ h
  simp only [opened, Opened.mk.injEq, Shelf.bytes_eq, Shelf.ident_inj] at h
  obtain ⟨rfl, h2, h3, rfl, rfl, rfl, h7, rfl, h9, h10, h11, h12, h13, rfl, h15, rfl, h17⟩ := h
  have e2 := (List.map_injective_iff (f := fun x : view.Name × view.Name => (ident x.1, ident x.2))).2
    (fun x y e => Prod.ext (Shelf.ident_inj.1 (congrArg Prod.fst e)) (Shelf.ident_inj.1 (congrArg Prod.snd e))) h2
  have e13 := (List.map_injective_iff (f := fun x : Array U8 64#usize => bytes x.val)).2 (fun x y e => Shelf.bytes_eq.1 e) h13
  have e17 := (List.map_injective_iff (f := fun x : alloc.vec.Vec U8 => bytes x.val)).2 (fun x y e => Shelf.vec_ext (bytes_injective e)) h17
  rw [Shelf.vec_ext e2, UScalar.eq_of_val_eq h3, UScalar.eq_of_val_eq h7, Shelf.vec_ext (List.map_injective_iff.2 elK_inj h9),
    Shelf.vec_ext (bytes_injective h10), Shelf.vec_ext (List.map_injective_iff.2 taken_inj h11), Shelf.vec_ext (nats_inj h12), Shelf.vec_ext e13,
    elK_inj h15, Shelf.vec_ext e17]

/-! ## Steps that may refuse -/
section
variable {α β : Type}
theorem try_inj {a b : Except Abort α} : @Eq (Try α) (some a) (some b) ↔ a = b := Option.some_inj
theorem try_none {a : Except Abort α} : ¬ @Eq (Try α) none (some a) := nofun
theorem bind_some {x : Try α} {f : α → Try β} {z : Except Abort β} :
    (x >>= f) = some z ↔ (∃ e, x = some (.error e) ∧ z = .error e) ∨ ∃ a, x = some (.ok a) ∧ f a = some z := by
  rcases x with _ | e | a
  · exact ⟨fun h => (nomatch h), by rintro (⟨_, ⟨⟩, -⟩ | ⟨_, ⟨⟩, -⟩)⟩
  · exact ⟨fun h => .inl ⟨e, rfl, (Option.some.inj h).symm⟩, by rintro (⟨_, ⟨⟩, rfl⟩ | ⟨_, ⟨⟩, -⟩); rfl⟩
  · exact ⟨fun h => .inr ⟨a, rfl, h⟩, by rintro (⟨_, ⟨⟩, -⟩ | ⟨_, ⟨⟩, h⟩); exact h⟩
theorem bind_ok {x : Try α} {f : α → Try β} {y : β} : (x >>= f) = some (.ok y) ↔ ∃ a, x = some (.ok a) ∧ f a = some (.ok y) := by
  simp [bind_some]
theorem pure_some {a : α} {z : Except Abort α} : (pure a : Try α) = some z ↔ z = .ok a :=
  ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩
theorem pure_ok {a b : α} : (pure a : Try α) = some (.ok b) ↔ b = a := by simp [pure_some]
theorem throw_some {e : Abort} {z : Except Abort α} : (throw e : Try α) = some z ↔ z = .error e :=
  ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩
theorem must_ok {e : Abort} {x : Option α} {a : α} : must e x = some (.ok a) ↔ x = some a := by
  cases x <;> simp [must, orElse, try_inj]
theorem must_error {e e' : Abort} {x : Option α} : must e x = some (.error e') ↔ x = none ∧ e' = e := by
  cases x <;> simp [must, orElse, try_inj, eq_comm]
theorem drawn_some {x : Option α} {z : Except Abort α} : drawn x = some z ↔ ∃ a, x = some a ∧ z = .ok a := by
  cases x
  · exact ⟨fun h => (nomatch h), by rintro ⟨_, ⟨⟩, -⟩⟩
  · exact ⟨fun h => ⟨_, rfl, (Option.some.inj h).symm⟩, by rintro ⟨_, ⟨⟩, rfl⟩; rfl⟩
theorem drawn_ok {x : Option α} {a : α} : drawn x = some (.ok a) ↔ x = some a := by simp [drawn_some]

/-- What each turn keeps holds after all turns. -/
theorem inTurn_ind {f : Opened → α → Try (Opened × Bytes)} (I : ℕ → Opened → Prop)
    (hs : ∀ n o x y, I n o → f o x = some (.ok y) → I (n + 1) y.1) {l : List α} {o : Opened} {y} (h0 : I 0 o)
    (e : o.inTurn f l = some (.ok y)) : I l.length y.1 := by
  suffices h : ∀ (l : List α) n (a : Opened × Bytes), I n a.1 →
      @Eq (Try _) (l.foldlM (init := a) fun a x => do let b ← f a.1 x; pure (b.1, a.2 ++ b.2)) (some (.ok y)) → I (n + l.length) y.1 by
    simpa using h l 0 (o, []) h0 e
  intro l
  induction l with
  | nil => intro n a h e; rw [List.foldlM_nil, pure_ok] at e; exact e ▸ h
  | cons x l ih =>
    intro n a h e
    rw [List.foldlM_cons, bind_ok] at e
    obtain ⟨b, e1, e2⟩ := e
    obtain ⟨d, e3, e4⟩ := bind_ok.1 e1
    rw [pure_ok] at e4
    subst e4
    have := ih (n + 1) (d.1, a.2 ++ d.2) (hs n _ x d h e3) e2
    rwa [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
end

/-! ## What the steps keep -/
/-- The list o' has the coin, positions and signers of o, a more picks, and b more accept keys after those of o. Earlier picks and numbers
stay, and so do μ, d₁, the points, the coin κ*, the count of steps, the form and earlier rests. -/
structure Grown (o o' : Opened) (a b : ℕ) : Prop where
  coin : o'.coin = o.coin
  positions : o'.positions = o.positions
  signers : o'.signers = o.signers
  picks : o'.picks.length = o.picks.length + a
  picksPre : o.picks <+: o'.picks
  numbersPre : o.numbers <+: o'.numbers
  kept : o'.mu = o.mu ∧ o'.first = o.first ∧ o'.points = o.points ∧ o'.shown = o.shown ∧ o'.steps = o.steps ∧ o'.waits = o.waits
  accept : o.accept <+: o'.accept ∧ o'.accept.length = o.accept.length + b
  index : o'.index = o.index ∧ o.rests <+: o'.rests
theorem Grown.refl (o : Opened) : Grown o o 0 0 :=
  ⟨rfl, rfl, rfl, rfl, List.prefix_rfl, List.prefix_rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨List.prefix_rfl, rfl⟩, rfl, List.prefix_rfl⟩
theorem Grown.trans {o o' o'' a b c d} (h : Grown o o' a b) (h' : Grown o' o'' c d) : Grown o o'' (a + c) (b + d) :=
  ⟨h'.coin.trans h.coin, h'.positions.trans h.positions, h'.signers.trans h.signers, by rw [h'.picks, h.picks, Nat.add_assoc],
    h.picksPre.trans h'.picksPre, h.numbersPre.trans h'.numbersPre, ⟨h'.kept.1.trans h.kept.1, h'.kept.2.1.trans h.kept.2.1,
    h'.kept.2.2.1.trans h.kept.2.2.1, h'.kept.2.2.2.1.trans h.kept.2.2.2.1, h'.kept.2.2.2.2.1.trans h.kept.2.2.2.2.1, h'.kept.2.2.2.2.2.trans h.kept.2.2.2.2.2⟩,
    ⟨h.accept.1.trans h'.accept.1, by rw [h'.accept.2, h.accept.2, Nat.add_assoc]⟩, h'.index.1.trans h.index.1, h.index.2.trans h'.index.2⟩

variable {aes : Cipher} {s : Signer} {m : Store} {o : Opened}
theorem pickAt_grown {i y} (e : o.pickAt s m i = some (.ok y)) : Grown o y.1 1 0 := by
  simp only [Opened.pickAt, bind_ok, pure_ok] at e
  obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := e
  exact ⟨rfl, rfl, rfl, by simp, List.prefix_append .., List.prefix_append .., ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨List.prefix_rfl, rfl⟩, rfl, List.prefix_rfl⟩
theorem sealed_grown (a terms reject accept) : Grown o (o.sealed s a terms reject accept).1 0 1 :=
  ⟨rfl, rfl, rfl, rfl, List.prefix_rfl, List.prefix_rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨List.prefix_append .., by simp [Opened.sealed]⟩, rfl,
    by simp only [Opened.sealed]; split <;> simp⟩
theorem bodyTwo_grown {y} (e : o.bodyTwo s m = some (.ok y)) : Grown o y.1 0 1 := by
  simp only [Opened.bodyTwo, bind_ok, pure_ok] at e
  obtain ⟨_, -, _, -, rfl⟩ := e
  exact sealed_grown ..
theorem bodyThree_grown {w y} (e : o.bodyThree s m w = some (.ok y)) : Grown o y.1 0 1 := by
  simp only [Opened.bodyThree, bind_ok, pure_ok] at e
  obtain ⟨_, -, rfl⟩ := e
  exact sealed_grown ..
theorem keepers_grown {w l y} (e : o.keepers s w l = some (.ok y)) : Grown o y.1 0 0 := by
  simp only [Opened.keepers, bind_ok, pure_ok] at e
  obtain ⟨_, -, rfl⟩ := e
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl, List.prefix_rfl, List.prefix_rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨List.prefix_rfl, rfl⟩, rfl, List.prefix_rfl⟩
  · exact .refl _
theorem inTurn_grown {α : Type} {f : Opened → α → Try (Opened × Bytes)} {a b : ℕ}
    (hs : ∀ o x y, f o x = some (.ok y) → Grown o y.1 a b) {l : List α} {y} (e : o.inTurn f l = some (.ok y)) :
    Grown o y.1 (l.length * a) (l.length * b) :=
  inTurn_ind (fun n o' => Grown o o' (n * a) (n * b)) (fun n o' x y h e => by simpa [Nat.succ_mul] using h.trans (hs o' x y e))
    (by simpa using Grown.refl o) e
theorem mapM_length {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r → r.length = l.length
  | [], r, e => by simp at e; simp [← e]
  | x :: l, r, e => by
    rw [List.mapM_cons] at e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨_, -, _, e, rfl⟩ := e
    simp [mapM_length e]
theorem waiting_length {told l} (e : o.waiting aes s m told = some l) : l.length = told.length := by
  simpa using mapM_length e
theorem release_grown {told y} (e : o.release aes s m told = some (.ok y)) : Grown o y.1 0 told.length := by
  simp only [Opened.release, bind_ok, must_ok] at e
  obtain ⟨l, hl, e⟩ := e
  rw [← waiting_length hl]
  cases l with
  | nil => rw [pure_ok] at e; subst e; exact .refl _
  | cons w l =>
    simp only [bind_ok, pure_ok] at e
    obtain ⟨a, e1, b, e2, rfl⟩ := e
    simpa using (keepers_grown e1).trans (inTurn_grown (fun _ _ _ => bodyThree_grown) e2)

/-! ## The lengths of the parts of an answer -/
theorem kp_paddedK_len (pads : List (Tape × Bool)) (terms : List K) : (paddedK pads terms).length = 32 * terms.length := by
  rw [paddedK, List.length_flatMap, List.map_congr_left (g := fun _ => 32) fun _ _ => kBytes_len _]; simp [Nat.mul_comm]
theorem kp_under_length (t : Tape) (x : Bytes) : (under t x).length = x.length := by simp [under, xorBytes, Refine.Mldsa.read]
theorem kp_sealed_length (a : items.Attempt) (terms reject accept : Bytes) :
    (o.sealed s a terms reject accept).2.length = terms.length + if o.index then 8 else (bundles s.share.group.profile * 23 + 7) / 8 := by
  cases h : o.index <;> simp only [Opened.sealed, h, wrapped, locked, kp_under_length, List.length_append, pack, le_length, List.length_map, List.length_range,
    if_true, if_false, Bool.false_eq_true, List.length_take, List.length_replicate, List.length_nil] <;> omega
/-- Each turn gives n bytes, so the turns over l give l.length * n bytes, and I stays. -/
theorem kp_inTurn_length {α : Type} {f : Opened → α → Try (Opened × Bytes)} {n : ℕ} (I : Opened → Prop)
    (hs : ∀ o x y, I o → f o x = some (.ok y) → I y.1 ∧ y.2.length = n) :
    ∀ (l : List α) {o : Opened} {y}, I o → o.inTurn f l = some (.ok y) → I y.1 ∧ y.2.length = l.length * n := by
  suffices h : ∀ (l : List α) (a : Opened × Bytes) {y}, I a.1 →
      @Eq (Try _) (l.foldlM (init := a) fun a x => do let b ← f a.1 x; pure (b.1, a.2 ++ b.2)) (some (.ok y)) →
        I y.1 ∧ y.2.length = a.2.length + l.length * n by
    intro l o y h0 e; simpa using h l (o, []) h0 e
  intro l
  induction l with
  | nil => intro a y h e; rw [List.foldlM_nil, pure_ok] at e; subst e; simp [h]
  | cons x l ih =>
    intro a y h e
    rw [List.foldlM_cons, bind_ok] at e
    obtain ⟨b, e1, e2⟩ := e
    obtain ⟨d, e3, e4⟩ := bind_ok.1 e1
    rw [pure_ok] at e4
    subst e4
    obtain ⟨i1, l1⟩ := hs _ _ _ h e3
    obtain ⟨i2, l2⟩ := ih (d.1, a.2 ++ d.2) i1 e2
    refine ⟨i2, ?_⟩
    rw [l2, List.length_append, l1, List.length_cons]; ring
theorem kp_bodyThree_length {p j w y} (h : Signs p j o.signers) (hp : p = s.share.group.profile) (h3 : Three p)
    (e : o.bodyThree s m w = some (.ok y)) : Signs p j y.1.signers ∧ y.2.length = if o.index then headBytes p else bodyBytes p := by
  refine ⟨(bodyThree_grown e).signers ▸ h, ?_⟩
  simp only [Opened.bodyThree, bind_ok, pure_ok] at e
  obtain ⟨_, -, rfl⟩ := e
  subst hp
  rw [kp_sealed_length, kp_paddedK_len, List.length_map, h.1]
  split <;> simp only [headBytes, bodyBytes, termsBytes, if_pos h3]
theorem kp_flat_len {α β : Type} {l : List α} {f : α → List β} {n : ℕ} (h : ∀ a ∈ l, (f a).length = n) :
    (l.flatMap f).length = n * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, h a (by simp), ih fun b hb => h b (by simp [hb])]; ring
theorem kp_bodyTerms_len {p : Profile} (h : InTwo p) {j S G v labels steps t b} (hl : (rising G).length = late p + 1)
    (e : bodyTerms p j S G v labels steps t = some b) : b.length = termsBytes p := by
  simp only [bodyTerms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, hl] at e
  obtain ⟨d, -, rfl⟩ := e
  rw [h.bytes.2.2.2.2.2, List.length_append, le_length, kp_flat_len (n := 33 * 5) fun g _ => by
    rw [kp_flat_len (n := 33) fun _ _ => Proof.packed_length .., Proof.primes_length], List.length_range]
theorem kp_bodyTwo_length {p j y} (hl : Served p) (h : Signs p j o.signers) (hp : p = s.share.group.profile) (h2 : ¬ Three p)
    (e : o.bodyTwo s m = some (.ok y)) : Signs p j y.1.signers ∧ y.2.length = if o.index then headBytes p else bodyBytes p := by
  refine ⟨(bodyTwo_grown e).signers ▸ h, ?_⟩
  simp only [Opened.bodyTwo, bind_ok, pure_ok] at e
  obtain ⟨a, -, terms, et, rfl⟩ := e
  subst hp
  have hn := hl.sizes
  rw [kp_sealed_length, kp_bodyTerms_len ⟨hl, h2⟩ (garblers_facts hl _ _).2.1 (drawn_ok.1 et)]
  split <;> rfl
theorem kp_keepers_length {p j w l y} (hl : Served p) (h : Signs p j o.signers) (hp : p = s.share.group.profile)
    (e : o.keepers s w l = some (.ok y)) : Signs p j y.1.signers ∧ y.2.length = 37 * (late p + 1) := by
  refine ⟨(keepers_grown e).signers ▸ h, ?_⟩
  simp only [Opened.keepers, bind_ok, pure_ok] at e
  obtain ⟨_, -, rfl⟩ := e
  subst hp
  have := wide_sizes hl
  rw [List.length_flatMap, List.map_congr_left (g := fun _ => 37) fun _ _ => Large.sixBytes_length _]
  simp [List.length_take, h.1]; omega
theorem kp_coinKeys_length (o : Opened) : (o.coinKeys s).length = 32 * s.share.group.profile.t.val := by
  simp [Opened.coinKeys, kp_paddedK_len]
theorem kp_masks_length {i c x} (e : o.masks s i c = some x) : x.length = (c * 49 + 7) / 8 := by
  obtain ⟨v, ev, rfl⟩ := Option.map_eq_some_iff.1 e
  rw [pBytes, Large.pack_length', List.length_map, mapM_length ev, List.length_range']

/-- The tests on lengths and the reported numbers, and what follows them. -/
def toldOf (o : Opened) (c : ℕ) (reply : Bytes) : Try (List ℕ) :=
  if (o.steps = 0 ∧ reply.length ≠ 64) ∨ o.positions.length < o.picks.length + c ∨ c + (o.picks.length - o.accept.length) = 0 then
    throw .Malformed
  else if o.steps = 0 then pure [] else must .Malformed (unpackP (o.picks.length - o.accept.length) reply)
def afterTold (aes : Cipher) (s : Signer) (m : Store) (o : Opened) (c : ℕ) (reply : Bytes) (told : List ℕ) : Try (Bytes × Opened × Store) := do
  let p := s.share.group.profile
  let a ← Opened.inTurn { o with shown := if o.steps = 0 then reply else o.shown } (Opened.pickAt s m) (List.range' o.picks.length c)
  let o' := { a.1 with d := stepDigest o.d c a.2 reply, steps := o.steps + 1 }
  let first := o.accept = [] ∧ 0 < (if Three p then o.picks.length - o.accept.length else c)
  let keys := if first then o'.coinKeys s else []
  let o' := if first then o'.tagged s else o'
  if Three p then
    let b ← o'.release aes s m told
    let x ← drawn (o'.masks s o.picks.length c)
    pure (keys ++ b.2 ++ x, b.1, o.marked m o.picks.length c)
  else
    let b ← o'.inTurn (fun o _ => o.bodyTwo s m) (List.range c)
    pure (keys ++ b.2, b.1, m)
theorem step_eq (c : ℕ) (reply : Bytes) : o.step aes s m c reply = toldOf o c reply >>= afterTold aes s m o c reply := by
  unfold Opened.step toldOf afterTold
  dsimp only
  split
  · rfl
  · by_cases h : o.steps = 0
    · simp only [if_pos h]
    · simp only [if_neg h]
/-- After the tests, the positions suffice, and in three rounds each waiting position has its number. -/
theorem toldOf_ok {p j c reply t} (h : FitList p j o) (e : toldOf o c reply = some (.ok t)) :
    o.picks.length + c ≤ o.positions.length ∧ 0 < c + (o.picks.length - o.accept.length) ∧ (o.steps = 0 → reply.length = 64) ∧
    o.accept.length + t.length = o.picks.length ∧ ∀ x ∈ t, x < P := by
  unfold toldOf at e
  have ha : o.accept.length ≤ o.picks.length := by have := h.accept; split at this <;> omega
  have hs := h.steps.2
  split at e
  · rw [throw_some] at e; cases e
  refine ⟨by omega, by omega, fun _ => by omega, ?_⟩
  split at e
  · rename_i h0
    rw [if_pos h0] at hs; rw [pure_ok] at e; subst e
    rw [hs] at ha ⊢; simpa using ha
  · exact ⟨by rw [Large.unpackP_length (must_ok.1 e)]; omega, Large.unpackP_lt (must_ok.1 e)⟩

theorem toldOf_tested {c reply} : (o.Tested c reply ∧ ∃ t, toldOf o c reply = some (.ok t)) ∨
    (¬ o.Tested c reply ∧ toldOf o c reply = some (.error .Malformed)) := by
  unfold toldOf Opened.Tested
  dsimp only
  by_cases h : (o.steps = 0 ∧ reply.length ≠ 64) ∨ o.positions.length < o.picks.length + c ∨ c + (o.picks.length - o.accept.length) = 0
  · rw [if_pos h]
    refine .inr ⟨fun ⟨a, b, d⟩ => ?_, rfl⟩
    rcases h with ⟨h, h'⟩ | h | h
    · exact h' (by rwa [if_pos h] at d)
    · omega
    · omega
  rw [if_neg h]
  by_cases z : o.steps = 0
  · simp only [if_pos z]
    exact .inl ⟨⟨by omega, by omega, by omega⟩, _, rfl⟩
  · simp only [if_neg z]
    cases e : unpackP (o.picks.length - o.accept.length) reply
    · exact .inr ⟨by simp, rfl⟩
    · exact .inl ⟨⟨by omega, by omega, rfl⟩, _, rfl⟩
theorem untested {c reply} (h : ¬ o.Tested c reply) : o.step aes s m c reply = some (.error .Malformed) := by
  rw [step_eq, (toldOf_tested.resolve_left fun x => h x.1).2]; rfl

theorem kp_release_length {p j told y} (hl : Served p) (h : Signs p j o.signers) (hp : p = s.share.group.profile) (h3 : Three p)
    (e : o.release aes s m told = some (.ok y)) : y.2.length =
      if told = [] then 0 else 37 * (late p + 1) + told.length * if o.index then headBytes p else bodyBytes p := by
  simp only [Opened.release, bind_ok, must_ok] at e
  obtain ⟨l, hw, e⟩ := e
  have len := waiting_length hw
  cases l with
  | nil =>
    rw [pure_ok] at e; subst e
    have : told = [] := List.eq_nil_of_length_eq_zero (by simpa using len.symm)
    simp [this]
  | cons w l =>
    simp only [bind_ok, pure_ok] at e
    obtain ⟨a, e1, b, e2, rfl⟩ := e
    have n : told ≠ [] := fun c => by simp [c] at len
    obtain ⟨s1, l1⟩ := kp_keepers_length hl h hp e1
    obtain ⟨-, l2⟩ := kp_inTurn_length (fun o' => Signs p j o'.signers ∧ o'.index = o.index) (fun o' _ y h e =>
      ⟨⟨(kp_bodyThree_length h.1 hp h3 e).1, (bodyThree_grown e).index.1.trans h.2⟩, h.2 ▸ (kp_bodyThree_length h.1 hp h3 e).2⟩) (w :: l)
      ⟨s1, (keepers_grown e1).index.1⟩ e2
    rw [if_neg n, List.length_append, l1, l2, ← len]

/-- One step from o to o': the steps before the first Pick and after the last one. -/
theorem stepped {o₀ a o' b : Opened} {c n : ℕ} (reply : Bytes) (h0 : o₀ = { o with shown := if o.steps = 0 then reply else o.shown })
    (g : Grown o₀ a c 0) (ho' : o' = { a with d := o'.d, steps := o.steps + 1, chain := o'.chain, own := o'.own }) (g' : Grown o' b 0 n) :
    b.coin = o.coin ∧ b.positions = o.positions ∧ b.signers = o.signers ∧ b.picks.length = o.picks.length + c ∧
    o.accept <+: b.accept ∧ b.accept.length = o.accept.length + n ∧ o.picks <+: b.picks ∧ o.numbers <+: b.numbers ∧ b.mu = o.mu ∧
    b.first = o.first ∧ b.points = o.points ∧ b.steps = o.steps + 1 ∧ (o.steps ≠ 0 → b.shown = o.shown) ∧ b.waits = o.waits ∧
    b.index = o.index ∧ o.rests <+: b.rests := by
  subst h0
  have e : o'.coin = a.coin ∧ o'.positions = a.positions ∧ o'.signers = a.signers ∧ o'.picks = a.picks ∧ o'.numbers = a.numbers ∧
      o'.accept = a.accept ∧ o'.mu = a.mu ∧ o'.first = a.first ∧ o'.points = a.points ∧ o'.shown = a.shown ∧ o'.steps = o.steps + 1 := by
    rw [ho']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have ew : o'.waits = a.waits ∧ o'.index = a.index ∧ o'.rests = a.rests := by rw [ho']; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := g.kept
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := g'.kept
  refine ⟨g'.coin.trans (e.1.trans g.coin), g'.positions.trans (e.2.1.trans g.positions), g'.signers.trans (e.2.2.1.trans g.signers),
    by rw [g'.picks, e.2.2.2.1, g.picks]; simp, ?_, by rw [g'.accept.2, e.2.2.2.2.2.1, g.accept.2]; simp,
    ?_, ?_, j1.trans (e.2.2.2.2.2.2.1.trans k1), j2.trans (e.2.2.2.2.2.2.2.1.trans k2), j3.trans (e.2.2.2.2.2.2.2.2.1.trans k3),
    j5.trans e.2.2.2.2.2.2.2.2.2.2, fun n0 => ?_, j6.trans (ew.1.trans k6), g'.index.1.trans (ew.2.1.trans g.index.1),
    g.index.2.trans (ew.2.2 ▸ g'.index.2)⟩
  · have := g.accept.1; rw [e.2.2.2.2.2.1.symm] at this; exact this.trans g'.accept.1
  · have := g.picksPre; rw [e.2.2.2.1.symm] at this; exact this.trans g'.picksPre
  · have := g.numbersPre; rw [e.2.2.2.2.1.symm] at this; exact this.trans g'.numbersPre
  · rw [j4, e.2.2.2.2.2.2.2.2.2.1, k4]; simp [n0]

theorem keeps_holds : Keeps := by
  intro aes s m o c reply y h e o'
  rw [step_eq, bind_ok] at e
  obtain ⟨t, e0, e⟩ := e
  obtain ⟨hp, -, -, ht, -⟩ := toldOf_ok h e0
  obtain ⟨a, e1, e⟩ := bind_ok.1 e
  have g : Grown { o with shown := if o.steps = 0 then reply else o.shown } a.1 c 0 := by
    simpa using inTurn_grown (fun _ _ _ => pickAt_grown) e1
  have ha := h.accept
  dsimp only at e
  generalize eo : (if o.accept = [] ∧ 0 < (if Three s.share.group.profile then o.picks.length - o.accept.length else c) then Opened.tagged s _ else _) = o₂ at e
  have ho : o₂ = { a.1 with d := o₂.d, steps := o.steps + 1, chain := o₂.chain, own := o₂.own } := by rw [← eo]; split_ifs <;> rfl
  have sg : Signs s.share.group.profile s.share.me.val o₂.signers ∧ o₂.index = o.index := by
    rw [ho]; exact ⟨g.signers ▸ h.signers, g.index.1⟩
  clear eo
  split at e
  · rename_i h3
    simp only [bind_ok, pure_ok] at e
    obtain ⟨b, e2, x, ex, rfl⟩ := e
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := stepped reply rfl g ho (release_grown e2)
    refine ⟨c1, c2, c3, c4, c4 ▸ c2 ▸ hp, c5, ?_, c7, c8, c9, c10, c11, c12, c13, fun hl => ?_, c14⟩
    · rw [if_pos h3]; exact ⟨rfl, c6.trans ht⟩
    · have lr := kp_release_length hl sg.1 rfl h3 e2
      rw [sg.2] at lr
      have lm := kp_masks_length (drawn_ok.1 ex)
      have tl : t.length = o.picks.length - o.accept.length := by omega
      generalize o.picks.length - o.accept.length = w at tl ⊢
      simp only [List.length_append, lr, lm, answerLength, if_pos h3, true_and, decide_eq_true_eq]
      rcases Nat.eq_zero_or_pos w with w0 | w0
      · subst w0
        rw [if_pos (List.eq_nil_of_length_eq_zero tl)]
        simp
      · have nt : t ≠ [] := fun c => by simp [c] at tl; omega
        have k3 : Three s.share.group.profile ∧ 0 < w := ⟨h3, w0⟩
        simp only [if_neg nt, tl, if_pos k3]
        by_cases a0 : o.accept = []
        · have k : o.accept = [] ∧ 0 < w := ⟨a0, w0⟩
          simp only [if_pos k, kp_coinKeys_length]; ring
        · have k : ¬ (o.accept = [] ∧ 0 < w) := fun x => a0 x.1
          simp only [if_neg k, List.length_nil]; ring
  · rename_i h3
    simp only [bind_ok, pure_ok] at e
    obtain ⟨b, e2, rfl⟩ := e
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ :=
      stepped (n := c) reply rfl g ho (by simpa using inTurn_grown (fun _ _ _ => bodyTwo_grown) e2)
    refine ⟨c1, c2, c3, c4, c4 ▸ c2 ▸ hp, c5, ?_, c7, c8, c9, c10, c11, c12, c13, fun hl => ?_, c14⟩
    · rw [if_neg h3] at ha ⊢
      exact ⟨rfl, by rw [c6, c4, ha]⟩
    · obtain ⟨-, lb⟩ := kp_inTurn_length (fun o' => Signs _ _ o'.signers ∧ o'.index = o.index) (fun o' _ y h e =>
        ⟨⟨(kp_bodyTwo_length hl h.1 rfl h3 e).1, (bodyTwo_grown e).index.1.trans h.2⟩, h.2 ▸ (kp_bodyTwo_length hl h.1 rfl h3 e).2⟩) (List.range c) sg e2
      have k3 : ¬ (Three s.share.group.profile ∧ 0 < o.picks.length - o.accept.length) := fun x => h3 x.1
      simp only [List.length_append, lb, List.length_range, answerLength, if_neg h3, if_neg k3, decide_eq_true_eq, Nat.add_zero]
      rcases Nat.eq_zero_or_pos c with c0 | c0
      · subst c0; simp
      · by_cases a0 : o.accept = []
        · have k : o.accept = [] ∧ 0 < c := ⟨a0, c0⟩
          simp only [if_pos k, kp_coinKeys_length, Nat.add_zero]; ring
        · have k : ¬ (o.accept = [] ∧ 0 < c) := fun x => a0 x.1
          simp only [if_neg k, List.length_nil, Nat.add_zero, Nat.zero_add]; ring

end Refine.Frazil.Proof.Lists
