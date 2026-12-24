import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeInv
/-! # Numbers of nonces and names of batches -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {D : Lot c} {k k' k'' : Notes c} {t t' : Trace c}

/-- The notes grow, and new nonces are none of the strings listed before. -/
structure Widens (k k' : Notes c) : Prop where
  procs : ∀ n, ∀ e ∈ k.procs n, ∃ e' ∈ k'.procs n, e'.j = e.j ∧ e'.r = e.r ∧ e'.t = e.t ∧ e'.given = e.given
  strange : k.strange <+: k'.strange
  made : ∃ l, k'.made = k.made ++ l ∧ ∀ x ∈ l, x.1 ∉ k.strange
  given : ∃ l, k'.given = k.given ++ l ∧ ∀ x ∈ l, x.1 ∉ k.strange
  seen : k.seen <:+ k'.seen
  lists : k.labels <+: k'.labels ∧ k.spoken <:+ k'.spoken ∧ k.taken <+: k'.taken ∧ k.echoes <:+ k'.echoes ∧ k.asked <:+ k'.asked
theorem Widens.refl (k : Notes c) : Widens k k := ⟨fun _ e h => ⟨e, h, rfl, rfl, rfl, rfl⟩, List.prefix_rfl, ⟨[], by simp⟩, ⟨[], by simp⟩,
  List.suffix_rfl, List.prefix_rfl, List.suffix_rfl, List.prefix_rfl, List.suffix_rfl, List.suffix_rfl⟩
theorem Widens.trans (h : Widens k k') (h' : Widens k' k'') : Widens k k'' := by
  obtain ⟨l1, e1, f1⟩ := h.made; obtain ⟨l2, e2, f2⟩ := h'.made; obtain ⟨l3, e3, f3⟩ := h.given; obtain ⟨l4, e4, f4⟩ := h'.given
  refine ⟨fun n e he => ?_, h.strange.trans h'.strange, ⟨l1 ++ l2, by rw [e2, e1, List.append_assoc], fun x hx => ?_⟩,
    ⟨l3 ++ l4, by rw [e4, e3, List.append_assoc], fun x hx => ?_⟩, h.seen.trans h'.seen, h.lists.1.trans h'.lists.1,
    h.lists.2.1.trans h'.lists.2.1, h.lists.2.2.1.trans h'.lists.2.2.1, h.lists.2.2.2.1.trans h'.lists.2.2.2.1, h.lists.2.2.2.2.trans h'.lists.2.2.2.2⟩
  · obtain ⟨e', a, b1, b2, b3, b4⟩ := h.procs n e he
    obtain ⟨e'', a', c1, c2, c3, c4⟩ := h'.procs n e' a
    exact ⟨e'', a', c1.trans b1, c2.trans b2, c3.trans b3, c4.trans b4⟩
  · exact (List.mem_append.1 hx).elim (f1 x) fun m s => f2 x m (h.strange.subset s)
  · exact (List.mem_append.1 hx).elim (f3 x) fun m s => f4 x m (h.strange.subset s)
theorem Widens.list (k : Notes c) (l) : Widens k (k.list l) := { Widens.refl k with strange := List.prefix_append _ _ }
theorem Widens.see (k : Notes c) (y) : Widens k { k with seen := y :: k.seen } := { Widens.refl k with seen := List.suffix_cons _ _ }
theorem Widens.other (h : Widens k k') {s} (m : s ∈ k.strange) : k'.other s = k.other s := by
  obtain ⟨l, e⟩ := h.strange
  rw [Notes.other, ← e, List.idxOf_append_of_mem m]; rfl
theorem find_stable {α : Type} {p p' : α → Bool} {l l' : List α} (h : ∀ x ∈ l, p' x = p x) (h' : ∀ x ∈ l', p' x = false) :
    (l ++ l').find? p' = l.find? p := by
  rw [List.find?_append, show l'.find? p' = none from List.find?_eq_none.2 fun x hx => by simp [h' x hx], Option.or_none]
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.find?_cons, List.find?_cons, h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
/-- Each nonce that was made has a helper. -/
abbrev Owned (k : Notes c) : Prop := ∀ s n, (s, n) ∈ k.made → (k.procs n).isSome
theorem Numbered.owned (h : Numbered D k t) : Owned k := fun s n m => let ⟨_, _, e, _⟩ := h.made s n m; by rw [e]; rfl
theorem Widens.helperNo (h : Widens k k') (o : Owned k) {τ a s} (m : s ∈ k.strange) (m' : ofFn τ ++ s ∈ k.strange) :
    k'.helperNo τ a s = k.helperNo τ a s := by
  obtain ⟨l, e, f⟩ := h.made
  rw [Notes.helperNo, Notes.helperNo, h.other m', e]
  congr 3
  refine find_stable (fun x hx => ?_) fun x hx => @decide_eq_false _ (_) fun g => f x hx (g.1 ▸ m)
  obtain ⟨e₀, h₀⟩ := Option.isSome_iff_exists.1 (o x.1 x.2 hx)
  obtain ⟨e', h', a1, -, -, a2⟩ := h.procs _ e₀ h₀
  simp only [h₀, show k'.procs x.2 = some e' from h', Option.mem_def, Option.some.injEq, exists_eq_left', a1, a2]
theorem Widens.signerNo (h : Widens k k') {r i s} (m : s ∈ k.strange) : k'.signerNo r i s = k.signerNo r i s := by
  obtain ⟨l, e, f⟩ := h.given
  rw [Notes.signerNo, Notes.signerNo, h.other m, e]
  congr 3
  exact find_stable (fun _ _ => rfl) fun x hx => @decide_eq_false _ (_) fun g => f x hx (g.1 ▸ m)
theorem Widens.request (h : Widens k k') {r} {q : GyreHelped.Request} (fits : q.Fits) (rules : q.Rules (c.setting r 0)) (m : q.nonces ⊆ k.strange) :
    k'.request r q = k.request r q := by
  refine congrArg (fun f => ({ requestOf r q with nonces := f } : Engine.Request c.p)) (funext fun i => @ite_congr _ _ _ _ _ _ _ (_) (_) rfl (fun hi => ?_) fun _ => rfl)
  refine h.signerNo (m ?_)
  have l : (q.S (c.setting r 0)).length = q.signers.length := by simpa using congrArg List.length rules.facts.1
  have : (q.S (c.setting r 0)).idxOf i < q.nonces.length := by rw [fits.2.2.2.2.1, ← l]; exact List.idxOf_lt_length_of_mem hi
  exact (List.getD_eq_getElem _ _ this).symm ▸ List.getElem_mem _
theorem mem_listing {M : ℕ} {τ b : Bytes} (a : Fin M) : chunks M b a ∈ listing M τ b ∧ τ ++ chunks M b a ∈ listing M τ b :=
  ⟨List.mem_append_left _ (List.mem_ofFn.2 ⟨a, rfl⟩), List.mem_append_right _ (List.mem_ofFn.2 ⟨a, rfl⟩)⟩
theorem Widens.ridIs (h : Widens k k') (o : Owned k) {ρ rid} (r : RidIs D k ρ rid) : RidIs D k' ρ rid := by
  obtain ⟨τ, b, h1, h2, h3, h4, h5, h6⟩ := r
  exact ⟨τ, b, h1, h2, List.Subset.trans h3 h.strange.subset, fun a => (h4 a).trans (h.helperNo o (h3 (mem_listing a).1) (h3 (mem_listing a).2)).symm, h5,
    (h.seen.map _).subset h6⟩
theorem Widens.formed (h : Widens k k') (o : Owned k) {y S} (f : Formed D k y S) : Formed D k' y S := by
  obtain ⟨q, rid, lane, h1, h2, h3, h4, h5, h6, h7, h8⟩ := f
  exact ⟨q, rid, lane, h1, h2, h3, h4, h.ridIs o h5, List.Subset.trans h6 h.strange.subset, h7.trans (h.request h1 h2 h6).symm, h8⟩

/-! ## Values -/
theorem two_lt : (2 : ℕ) ^ 255 + 2 ^ 511 ≤ 2 ^ 512 := by
  have (a b : ℕ) (h : a ≤ b) : 2 ^ a + 2 ^ b ≤ 2 ^ (b + 1) := by rw [pow_succ, mul_two]; exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) h) _
  exact this 255 511 (by decide)
theorem no_val {n : ℕ} (h : n < 2 ^ 255 + 2 ^ 511) : (Fin.ofNat (2 ^ 512) n).val = n := Nat.mod_eq_of_lt (h.trans_le two_lt)
theorem other_lt (short : k.strange.length < 2 ^ 511) (s) : 2 ^ 255 ≤ k.other s ∧ k.other s < 2 ^ 255 + 2 ^ 511 :=
  ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (List.idxOf_le_length.trans_lt short) _⟩
theorem seed_inj {x y : ℕ ⊕ ℕ} (hx : x.elim id id < 2 ^ 255) (hy : y.elim id id < 2 ^ 255) (h : ofFn (c.seed x) = ofFn (c.seed y)) : x = y :=
  c.seed_new hx hy (List.ofFn_injective h)
theorem holder_lt (i : Fin c.N) : i.val < 2 ^ 32 := by have := c.valid.1.2.2; have := i.2; omega
variable (N : Numbered D k t)
include N
theorem made_one {s s' n n'} (h : (s, n) ∈ k.made) (h' : (s', n') ∈ k.made) : s = s' ↔ n = n' := by
  refine ⟨fun e => ?_, fun e => (Prod.mk.inj (List.inj_on_of_nodup_map N.once.1 h h' e)).1⟩
  obtain ⟨l, x, hx, r, v⟩ := N.made s n h
  obtain ⟨l', x', hx', r', v'⟩ := N.made s' n' h'
  have := N.apart.inj _ r _ r' s v (e ▸ v')
  simp only [nonceSpot, Spot.hid.injEq, Point.dig.injEq, Prod.mk.injEq, List.cons.injEq] at this
  have g := (N.procs n x hx).2.1
  have g' := (N.procs n' x' hx').2.1
  exact Sum.inl.inj (seed_inj (x := .inl n) (y := .inl n') l l' (by rw [← g, ← g']; exact this.2.2.2.2.1))
theorem num_one {s i r m s' i' r' m'} (h : (s, i, r, m) ∈ k.given) (h' : (s', i', r', m') ∈ k.given) (e : s = s' ∨ m = m') :
    (s, i, r, m) = (s', i', r', m') := by
  refine List.inj_on_of_nodup_map N.once.2 h h' (e.elim (fun e => ?_) id)
  obtain ⟨-, l, n, x, v⟩ := N.given _ _ _ _ h
  obtain ⟨-, l', n', x', v'⟩ := N.given _ _ _ _ h'
  have := N.apart.inj _ x _ x' s v (e ▸ v')
  simp only [signerSpot, Spot.hid.injEq, Point.dig.injEq, Prod.mk.injEq, List.cons.injEq] at this
  exact Sum.inr.inj (seed_inj (x := .inr m) (y := .inr m') l l' this.2.2.2.2.1)
theorem num_given {s i r m} (h : (s, i, r, m) ∈ k.given) : (k.signerNo r i s).val = m ∧ m < k.nonces := by
  refine ⟨?_, (N.given _ _ _ _ h).1⟩
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun x => x.1 = s ∧ x.2.1 = i ∧ x.2.2.1 = r).2 ⟨_, h, by simp⟩)
  have p : x.1 = s ∧ x.2.1 = i ∧ x.2.2.1 = r := by simpa using List.find?_some e
  have := num_one N (s := x.1) (i := x.2.1) (r := x.2.2.1) (m := x.2.2.2) (List.mem_of_find?_eq_some e) h (.inl p.1)
  unfold Notes.signerNo
  erw [e]
  rw [Option.map_some, Option.getD_some, show x.2.2.2 = m from congrArg (·.2.2.2) this]
  exact no_val ((N.given _ _ _ _ h).2.1.trans_le (Nat.le_add_right _ _))
/-- A listed nonce reads as the number of its helper, or as a number above all helpers. -/
theorem helperNo_cases (τ a s) : (∃ n e, (s, n) ∈ k.made ∧ k.procs n = some e ∧ e.j = a ∧ e.given.2 = τ ∧ (k.helperNo τ a s).val = n) ∨
    (k.helperNo τ a s).val = k.other (ofFn τ ++ s) := by
  unfold Notes.helperNo
  generalize e : List.find? _ k.made = o
  rcases o with _ | x
  · exact .inr (no_val (other_lt N.strange.2 _).2)
  · obtain ⟨rfl, y, p1, p2, p3⟩ := @of_decide_eq_true _ (_) (List.find?_some (a := x) e)
    have m := List.mem_of_find?_eq_some e
    exact .inl ⟨x.2, y, m, p1, p2, p3, no_val ((N.made _ _ m).1.trans_le (Nat.le_add_right _ _))⟩
theorem num_own {s n e} (h : (s, n) ∈ k.made) (he : k.procs n = some e) : (k.helperNo e.given.2 e.j s).val = n := by
  unfold Notes.helperNo
  generalize f : List.find? _ k.made = o
  rcases o with _ | x
  · exact absurd (@decide_eq_true _ (_) ⟨rfl, e, he, rfl, rfl⟩) (List.find?_eq_none.1 f _ h)
  have := (made_one N (s := x.1) (n := x.2) (List.mem_of_find?_eq_some f) h).1 (@of_decide_eq_true _ (_) (List.find?_some (a := x) f)).1
  rw [Option.map_some, Option.getD_some, this]
  exact no_val ((N.made _ _ h).1.trans_le (Nat.le_add_right _ _))
theorem helperNo_inj {τ τ' : TaskName} {a s s'} (m : ofFn τ ++ s ∈ k.strange) (h : k.helperNo τ a s = k.helperNo τ' a s') : τ = τ' ∧ s = s' := by
  have h := congrArg Fin.val h
  rcases helperNo_cases N τ a s with ⟨n, e, m1, p, -, g, v⟩ | v <;> rcases helperNo_cases N τ' a s' with ⟨n', e', m2, p', -, g', v'⟩ | v'
  · obtain rfl : n = n' := v.symm.trans (h.trans v')
    exact ⟨by rw [← g, ← g', Option.some.inj (p.symm.trans p')], (made_one N m1 m2).2 rfl⟩
  · have := (N.made _ _ m1).1; have := (other_lt N.strange.2 (ofFn τ' ++ s')).1; omega
  · have := (N.made _ _ m2).1; have := (other_lt N.strange.2 (ofFn τ ++ s)).1; omega
  · have e : ofFn τ ++ s = ofFn τ' ++ s' := (List.idxOf_inj m).1 (Nat.add_left_cancel (v.symm.trans (h.trans v')))
    obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
    exact ⟨List.ofFn_injective e1, e2⟩
omit N in
theorem chunks_inj {M : ℕ} {b b' : Bytes} (h : b.length = 64 * M) (h' : b'.length = 64 * M) (e : ∀ a, chunks M b a = chunks M b' a) : b = b' := by
  refine List.ext_getElem (h.trans h'.symm) fun i h1 h2 => ?_
  have lt : i / 64 < M := by omega
  have := congrArg (·[i % 64]?) (e ⟨i / 64, lt⟩)
  simp only [chunks, List.getElem?_take_of_lt (Nat.mod_lt i (by decide : 0 < 64)), List.getElem?_drop, Nat.div_add_mod] at this
  rwa [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.some.injEq] at this
/-- A batch of the model has one name in bytes, and one input for it. -/
theorem rid_one {ρ rid rid'} (h : RidIs D k ρ rid) (h' : RidIs D k ρ rid') : rid = rid' := by
  obtain ⟨τ, b, h1, -, h3, h4, rfl, -⟩ := h
  obtain ⟨τ', b', g1, -, -, g4, rfl, -⟩ := h'
  have all (a) := helperNo_inj N (h3 (mem_listing a).2) ((h4 a).symm.trans (g4 a))
  rw [(all ⟨0, by have := c.valid.2.2.1; omega⟩).1, chunks_inj h1 g1 fun a => (all a).2]
/-- A name in bytes stands for one batch. -/
theorem rid_back (seen : ∀ y ∈ k.seen, y.2 = D.u (.dig y.1) ∧ Spot.dig y.1 ∈ t.read) {ρ ρ' rid} (h : RidIs D k ρ rid) (h' : RidIs D k ρ' rid) :
    ρ = ρ' := by
  obtain ⟨τ, b, -, h2, -, h4, h5, h6⟩ := h
  obtain ⟨τ', b', -, g2, -, g4, g5, g6⟩ := h'
  obtain ⟨y, hy, e⟩ := List.mem_map.1 h6
  obtain ⟨y', hy', e'⟩ := List.mem_map.1 g6
  have := N.apart.dig_inj (e ▸ (seen y hy).2) (e' ▸ (seen y' hy').2) (h5.symm.trans g5)
  simp only [Prod.mk.injEq, List.cons.injEq, true_and, and_true] at this
  obtain ⟨e1, e2, rfl⟩ := this
  obtain rfl := List.ofFn_injective e2
  obtain ⟨r, tk, ns⟩ := ρ; obtain ⟨r', tk', ns'⟩ := ρ'
  obtain rfl : r = r' := Fin.ext (dig_inj (run_lt _) (run_lt _) e1)
  dsimp only at h2 g2 h4 g4
  rw [h2, g2, funext h4, funext g4]
end Refine.GyreHelpedBatch.Play.Hashed
