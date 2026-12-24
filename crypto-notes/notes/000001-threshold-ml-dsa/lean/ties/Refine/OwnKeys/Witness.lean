import Refine.OwnKeys.Main
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.OwnKeys
open Aeneas Aeneas.Std Result Rust Classical Finset Seed Seed.OwnKeys own_key_timelock
variable {N : ℕ}
/-! # The premises can be met: each KEM and all hash functions are computed by some outside calls, and a run opens -/

def value (a : Array U16 21#usize) : Value := fun i => (a.val[i.val]!.val : ZMod 3329)
def words (v : Value) : Array U16 21#usize := .from (List.ofFn fun i => ⟨BitVec.ofNat 16 (v i).val⟩) (by simp)
theorem holds_words (v : Value) : Holds (words v) v := by
  simp only [Holds, Below, nats, words, Array.from_val, List.map_ofFn]
  congr 1; funext i
  exact Nat.mod_eq_of_lt ((v i).val_lt.trans (by decide))
theorem value_eq {a v} (h : Holds a v) : value a = v := funext fun i => by
  have := congrArg (·[i.val]?) h
  have l : a.val.length = 21 := a.property
  have l' : i.val < a.val.length := by rw [l]; exact i.2
  simp only [nats, List.getElem?_map, List.getElem?_ofFn, i.2, dif_pos, List.getElem?_eq_getElem l', Option.map_some,
    Option.some.injEq] at this
  rw [value, getElem!_pos a.val i.val l', this, ZMod.natCast_zmod_val]
/-- f at party i, or a default past the last party. -/
def atParty {α : Type} (i : U64) (f : Fin N → α) : Result α := if h : i.val < N then ok (f ⟨i.val, h⟩) else fail .panic
theorem atParty_eq {α : Type} {i : U64} {j : Fin N} (h : i.val = j) (f : Fin N → α) : atParty i f = ok (f j) := by
  rw [atParty, dif_pos (h ▸ j.2)]; congr 2; exact Fin.ext h
/-- Outside calls that compute k and H. The other hashes give zeros, and all keys are valid. -/
@[reducible] def calls (hN : N ≤ 128) (k : MlKem) (H : Oracles N) : Ext where
  ext_keygen s := ok (k.keygen s)
  ext_public_key s := ok (k.keygen s).1
  ext_valid_key _ := ok true
  ext_encaps e m := ok (k.encaps e m)
  ext_decaps d c := ok (k.decaps d c)
  hash_context _ _ := ok default
  hash_release _ _ _ := ok (0 : Word)
  hash_announce _ i r := atParty i fun j => H.announce (j, r)
  hash_seed _ s i r := atParty i fun j => H.seed (s, j, r)
  hash_table _ := ok default
  hash_batch _ := ok default
  hash_secret _ _ _ _ := ok (words 0)
  hash_expand _ a _ := ok (.from (List.ofFn fun j => words ((H.expand (value a)).1 j)) (by have := usize_big; simp; omega),
    .from (List.ofFn (H.expand (value a)).2) (by have := usize_big; simp; omega))
  hash_mask d l a := ok (H.mask ((d, l), value a))
  hash_wrap d l w v i c κ := atParty i fun j =>
    (words (H.wrap (((d, l), w, v), j, c, κ)).1, (H.wrap (((d, l), w, v), j, c, κ)).2)
theorem runs (hN : N ≤ 128) (k : MlKem) (H : Oracles N) (cx : Long) : Runs (calls hN k H) cx k H where
  keygen _ := rfl
  key _ := rfl
  encaps _ _ := rfl
  decaps _ _ := rfl
  announce _ _ _ h := atParty_eq h _
  seed _ _ _ _ h := atParty_eq h _
  mask _ _ _ _ _ h := by rw [← value_eq h]; rfl
  wrap _ _ _ _ _ _ _ _ _ h := ⟨_, atParty_eq h _, holds_words _⟩
  expand a σ n h _ := ⟨_, _, rfl, by simp, by simp [value_eq h], fun j => by simpa [value_eq h] using holds_words _⟩

/-- The other way round: outside calls that return, with values below 3,329 and lists of the length asked for, compute
some KEM and some hash functions. -/
theorem exists_model (X : Ext) (cx : Long) (hN : N ≤ 128) (h1 : ∀ s, ∃ y, X.ext_keygen s = ok y ∧ X.ext_public_key s = ok y.1)
    (h2 : ∀ e m, ∃ y, X.ext_encaps e m = ok y)
    (h3 : ∀ d c, ∃ y, X.ext_decaps d c = ok y) (h4 : ∀ i r, ∃ y, X.hash_announce cx i r = ok y)
    (h5 : ∀ s i r, ∃ y, X.hash_seed cx s i r = ok y) (h6 : ∀ d l σ, ∃ y, Short l → X.hash_mask d l (words σ) = ok y)
    (h7 : ∀ d l w v i c κ, ∃ a g y, Short l → X.hash_wrap d l w v i c κ = ok (a, g) ∧ Holds a y)
    (h8 : ∀ σ (n : Usize), ∃ c m, n.val = N → X.hash_expand cx (words σ) n = ok (c, m) ∧ c.val.length = N ∧
      m.val.length = N ∧ ∀ j < N, ∃ y, Holds c.val[j]! y) : ∃ (k : MlKem) (H : Oracles N), Runs X cx k H := by
  choose f1 h1 h1' using h1; choose f2 h2 using h2; choose f3 h3 using h3; choose f4 h4 using h4; choose f5 h5 using h5
  choose f6 h6 using h6; choose a7 g7 y7 h7 using h7; choose c8 m8 h8 using h8
  let u (j : Fin N) : U64 := ⟨BitVec.ofNat 64 j.val⟩
  have hu : ∀ (i : U64) (j : Fin N), i.val = j → i = u j := fun i j h => UScalar.eq_of_val_eq (by
    have := j.2
    rw [h]; exact (Nat.mod_eq_of_lt (by show j.val < 2 ^ 64; omega)).symm)
  let n : Usize := ⟨BitVec.ofNat _ N⟩
  have hn : n.val = N := usize_mk_val N (by have := usize_big; omega)
  have hw : ∀ a σ, Holds a σ → a = words σ := fun a σ h => Aeneas.Std.Array.ext _ _
    (List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) (h.trans (holds_words σ).symm))
  refine ⟨⟨f1, f2, f3⟩, ⟨fun p => f4 (u p.1) p.2, fun p => f5 p.1 (u p.2.1) p.2.2,
    fun σ => (fun j => value (c8 σ n).val[j.val]!, fun j => (m8 σ n).val[j.val]!),
    fun p => f6 p.1.1 p.1.2 p.2, fun p => (y7 p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 (u p.2.1) p.2.2.1 p.2.2.2,
      g7 p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 (u p.2.1) p.2.2.1 p.2.2.2)⟩, h1, h1', h2, h3,
    fun i j r h => hu i j h ▸ h4 _ _, fun s i j r h => hu i j h ▸ h5 _ _ _, fun d l a σ s h => hw a σ h ▸ h6 _ _ _ s,
    fun d l w v i j c κ s h => hu i j h ▸ ⟨_, h7 _ _ _ _ _ _ _ s⟩, fun a σ n' h e => ?_⟩
  rw [show n' = n from UScalar.eq_of_val_eq (e.trans hn.symm), hw a σ h]
  obtain ⟨e8, l8, l8', v8⟩ := h8 σ n hn
  refine ⟨_, _, e8, l8, List.ext_getElem (by simp [l8']) fun i h1 h2 => by simp [h1], fun j => ?_⟩
  obtain ⟨y, hy⟩ := v8 j.val j.2
  show Holds _ (value _)
  rw [value_eq hy]; exact hy

open OwnKeysHash in
/-- With the crate's own hash functions and a KEM that returns, Runs holds under the premise Ends. -/
theorem hashes_run (X : Ext) (cx : Long) (hN : N ≤ 128) (h1 : ∀ s, ∃ y, X.ext_keygen s = ok y ∧ X.ext_public_key s = ok y.1)
    (h2 : ∀ e m, ∃ y, X.ext_encaps e m = ok y) (h3 : ∀ d c, ∃ y, X.ext_decaps d c = ok y)
    (e4 : X.hash_announce = own_keys_hash.hash.announce) (e5 : X.hash_seed = own_keys_hash.hash.seed)
    (e6 : X.hash_mask = own_keys_hash.hash.mask) (e7 : X.hash_wrap = own_keys_hash.hash.wrap)
    (e8 : X.hash_expand = own_keys_hash.hash.expand)
    (he : Ends N) :
    ∃ (k : MlKem) (H : Oracles N), Runs X cx k H := by
  obtain ⟨-, -, g4, g5, -, -, g6⟩ := digests_refine
  obtain ⟨-, g7, g8⟩ := values_refine
  refine exists_model X cx hN h1 h2 h3 (fun i r => e4 ▸ (WP.spec_imp_exists (g4 cx i r)).imp fun _ h => h.1)
    (fun s i r => e5 ▸ (WP.spec_imp_exists (g5 cx s i r)).imp fun _ h => h.1) (fun d l σ => ?_) (fun d l w v i c κ => ?_) fun σ n => ?_
  · by_cases s : Short l
    · exact e6 ▸ (WP.spec_imp_exists (g6 d l _ σ s (holds_words σ))).imp fun _ h _ => h.1
    · exact ⟨default, fun h => absurd h s⟩
  · by_cases s : Short l
    · obtain ⟨y, j, hy⟩ := he.2.1 d l w v i c κ
      obtain ⟨⟨a, g⟩, h, h'⟩ := WP.spec_imp_exists (g7 d l w v i c κ y j s hy)
      exact ⟨a, g, y, fun _ => ⟨e7 ▸ h, h'.1⟩⟩
    · exact ⟨default, default, 0, fun h => absurd h s⟩
  · by_cases s : n.val = N
    · obtain ⟨A, j, hl, hy⟩ := he.2.2 cx σ
      obtain ⟨⟨c, m⟩, h, h', h''⟩ := WP.spec_imp_exists (g8 cx _ σ n A j (by omega) (holds_words σ) (hl.trans s.symm) hy)
      have lc : c.val.length = N := h'.length_eq.trans hl
      refine ⟨c, m, fun _ => ⟨e8 ▸ h, lc, by simpa [s] using congrArg List.length h'', fun i hi => ⟨A[i], ?_⟩⟩⟩
      rw [getElem!_pos c.val i (by omega)]
      exact (List.forall₂_iff_get.1 h').2 i (by omega) (by omega)
    · exact ⟨.new _, .new _, fun h => absurd h s⟩

/-- Decapsulation is right on the keys of the releases r and the coins that the secret σ gives: N pairs of a key and coins. -/
def Right (k : MlKem) (H : Oracles N) (salt : Word) (r : Fin N → Word) (σ : Value) : Prop := ∀ j,
  let key := k.keygen (H.seed (salt, j, r j)); let c := k.encaps key.1 ((H.expand σ).2 j)
  k.decaps key.2 c.1 = c.2
theorem read_right (k : MlKem) (H : Oracles N) (tb : Table N Word Key) (l : Place) (hf : Fit point tb) (σ M) (r : Fin N → Word) (d)
    (ht : tb.t ≤ #{j | Passes k H tb j (r j)}) (hk : Right k H tb.salt r σ) :
    read point k H tb l (sealWith point k H tb l σ M) (fun j => some (r j)) d = .accept M := by
  have good : ∀ j κ, keyFrom k H tb (sealWith point k H tb l σ M) (fun j => some (r j)) j = some κ →
      shareFrom H l (sealWith point k H tb l σ M) j κ = some (poly tb.t σ (H.expand σ).1 (point j)) := by
    intro j κ h
    simp only [keyFrom, Option.bind_some] at h
    split_ifs at h with hp
    have he : tb.entry j = some _ := hp
    simp only [sealWith, he, Option.map_some, Option.some.injEq] at h
    rw [← h, hk j]
    exact share_true point k H tb l σ M j _ he
  refine read_sealed point k H tb l hf σ M _ d (fun j y hy => ?_) (ht.trans (card_le_card fun j hj => ?_))
  · obtain ⟨κ, hκ, hy⟩ := Option.bind_eq_some_iff.1 hy
    rw [good j κ hκ] at hy
    exact (Option.some.inj hy).symm
  · obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 (key_of_passes k H tb (b := sealWith point k H tb l σ M)
      (g := fun j => some (r j)) (by simp [sealWith]) ⟨r j, rfl, (mem_filter.1 hj).2⟩)
    simp [hκ, good j κ hκ]
theorem opens_right [X : Ext] {k : MlKem} {H : Oracles N} {tb label M fresh a σ out given d} {r : Fin N → Word} (hg : Good N tb)
    (hr : Runs X tb.cx k H) (hl : Short label) (h : X.hash_secret tb.d label M fresh = ok a) (ha : Holds a σ)
    (hs : «seal» tb label M fresh = ok out) (hr' : releases given = fun j => some (r j))
    (ht : tb.t.val ≤ #{j | Passes k H (model N tb) j (r j)}) (hk : Right k H tb.salt r σ) :
    «open» tb label given out.deref d = ok (.Accept M) := by
  have s := seal_refines k H tb label M fresh a σ hg hr hl h ha
  rw [hs, WP.spec_ok] at s
  obtain ⟨v, hv, -⟩ := WP.spec_imp_exists (open_refines k H tb label given out.deref d hg hr hl)
  have e := read_right k H (model N tb) (tb.d, label) (fit hg) σ M r (dec d) ht hk
  rw [hv, verdict_inj (v' := .Accept M) (((of_run hg hr hl hv).1 _ (by simpa using s)).trans (hr' ▸ e))]

/-- An honest run over calls, for the five hash functions of the scheme, for each hash that gives the secret, and for each KEM whose
decapsulation is right on the N parties' keys and coins (OnBytes.right_rate gives the chance for inputs fixed ahead of the oracles). All parties announce the keys and digests of their releases, for_rule gives a table
under either rule, and the message that seal gave opens from all releases. -/
theorem honest_run (h4 : 4 ≤ N) (hN : N ≤ 128) (k : MlKem) (H : Oracles N) (r : Fin N → Word) (σ : _ → _ → _ → _ → Value)
    (epoch : table.Epoch) (he : epoch.n.val = N) (view salt M label fresh reading) (hl : Short label)
    (hk : Right k H salt r (σ default label M fresh)) :
    letI : Ext := {calls hN k H with hash_secret := fun d l M fresh => ok (words (σ d l M fresh))}
    ∃ tb out, table.Table.for_rule epoch view salt (.from (List.ofFn fun j =>
        some ⟨(k.keygen (H.seed (salt, j, r j))).1, H.announce (j, r j)⟩) (by have := usize_big; simp; omega)) = ok (some tb) ∧
      «seal» tb label M fresh = ok out ∧
      «open» tb label (.from (List.ofFn fun j => some (r j)) (by have := usize_big; simp; omega)) out.deref reading =
        ok (.Accept M) := by
  let X : Ext := {calls hN k H with hash_secret := fun d l M fresh => ok (words (σ d l M fresh))}
  generalize ha : Slice.from (List.ofFn fun j => some (⟨(k.keygen (H.seed (salt, j, r j))).1, H.announce (j, r j)⟩ : table.Entry)) _ = an
  have hl' : an.val.length = N := by simp [← ha]
  have en : ∀ j : Fin N, entries an.val j = some ((k.keygen (H.seed (salt, j, r j))).1, H.announce (j, r j)) := fun j => by
    rw [← ha, entries, Slice.from_val, getElem!_pos _ j.val (by simp), List.getElem_ofFn]; rfl
  obtain ⟨o, ho, h⟩ := WP.spec_imp_exists (table_refines (N := N) (fun _ => true) (fun _ _ => default) (fun _ => default)
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) epoch view salt an hl')
  cases o with
  | none => simp [en] at h; omega
  | some tb =>
    obtain ⟨_, _, _, hg, _, hs, _, hen, _, hd⟩ := h
    have hr : Runs X tb.cx k H := {runs hN k H tb.cx with}
    obtain ⟨out, hs', -⟩ := WP.spec_imp_exists (seal_refines k H tb label M fresh _ (σ tb.d label M fresh) hg hr hl rfl (holds_words _))
    refine ⟨tb, out, ho, hs', opens_right (r := r) hg hr hl rfl (holds_words _) hs' (funext fun j => by simp [releases]) ?_
      (by rw [hs, show tb.d = default from hd]; exact hk)⟩
    refine hg.le.trans (hg.slots.trans_le (card_le_card fun j hj => mem_filter.2 ⟨mem_univ _, ?_⟩))
    have := (mem_filter.1 hj).2
    rw [Passes, hen, show (model N tb).salt = salt from hs, en] at *
    split_ifs at this ⊢ <;> first | rfl | cases this
end Refine.OwnKeys
