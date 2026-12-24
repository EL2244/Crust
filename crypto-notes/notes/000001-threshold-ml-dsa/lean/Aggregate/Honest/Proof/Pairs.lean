import Aggregate.Honest.Proof.PairsTree
import Aggregate.Honest.Proof.Registration
import Aggregate.Honest.Statement.Pairs
open Aggregate.Iop.Entries Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim Aggregate.Unregistered

/-! # The tests on trees over pairs are sound -/

open Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Fidelity Aggregate.Reader Fips204 Digest.Family
open Aggregate.Iop.KeyLists (Salt addr cleared)
open Aggregate.Iop.Fields (K)
open Common (Bytes)

namespace Aggregate.Honest.Reg.Pair

theorem kept_lt (x : Draws 8600) (j : ℕ) : (keptIn x).getD j 0 < Digest.P := by
  rw [List.getD_eq_getElem?_getD]
  cases e : (keptIn x)[j]? with
  | none => decide
  | some v => exact of_decide_eq_true (List.mem_filter.1 (List.mem_of_getElem? e)).2
theorem read_eq {limit : ℕ} {x : Draws 8600} (hx : 8192 ≤ (keptIn x).length) : (Streams.pairs limit).read x =
    some (pair fun i : Fin 8192 => (((keptIn x).getD i 0 : ℕ) : ZMod Digest.P)) := by
  unfold Streams.pairs valuesOf
  dsimp only
  rw [if_neg (not_lt.2 hx), Option.map_some]
/-- The two elements of a stream's pair are its kept draws. -/
theorem entry_eq {limit : ℕ} {x : Draws 8600} (hx : 8192 ≤ (keptIn x).length) (t) {u : ℕ} (hu : u < 4096) :
    ((((Streams.pairs limit).read x).getD 0) t 0 (.ofNat _ u)).val =
      (keptIn x).getD (t.elim (fun _ => 0) (fun _ => 4096) + u) 0 := by
  rw [read_eq hx, Option.getD_some, ← ZMod.val_cast_of_lt (kept_lt x _)]
  refine congrArg (fun j => (((keptIn x).getD j 0 : ℕ) : ZMod Digest.P).val) ?_
  show (_ + u % 4096) % 8192 = _
  rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt (by rcases t with t | t <;> simp <;> omega)]
theorem pairRows_eq (x : Draws 8600) (π : Fin 2) {c u : ℕ} (hc : c < 32) (hu : u < 256) :
    (((pairRows π x).getD c #[]).getD u 0 : ℤ) = ((keptIn x).getD (4096 * (c / 16) + 16 * u + c % 16) 0 : ℕ) % Decode.qHalf π := by
  simp only [pairRows, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hc, hu, dif_pos, Option.getD_some,
    List.getElem?_toArray, ← List.getD_eq_getElem?_getD]
  fin_cases π <;> rfl
theorem size_pairRows (h x) : (pairRows h x).size = 32 := Array.size_ofFn
attribute [local irreducible] keyRows pairRows matrix

/-- The rows below 69. -/
def below (rows : ℕ → ℕ → ℕ → ℕ → ℤ) (π i c u : ℕ) : ℤ := if c < 69 then rows π i c u else 0

theorem hold {keys : List (_root_.Common.Bytes × Draws 8600)} {S : Decode.Shard} (hn : keys.length ≤ 256) (h0 : S.nKeys = keys.length)
    (h1 : ∀ i (h : i < keys.length), S.pk i = keys[i].1 ∧ ∀ u < 4096, S.a i u = ((keptIn keys[i].2).getD u 0 : ℕ) ∧
      S.b i u = ((keptIn keys[i].2).getD (4096 + u) 0 : ℕ)) (h2 : ∀ i, keys.length ≤ i → ∀ u, S.a i u = 0 ∧ S.b i u = 0)
    (hA : ∀ pk ∈ S.absent :: keys.map Prod.fst, (matrix (pkDecode ml65 pk).1).isSome) :
    Hold #[((keys.map fun k => keyRows true k.1 ++ pairRows 0 k.2) ++ [keyRows false S.absent]).toArray,
      (keys.map fun k => Array.replicate 37 #[] ++ pairRows 1 k.2).toArray] keys.length (below (Built.rowsOf Built.expand S)) := by
  refine ⟨hn, fun π i hi c hc u hu => ?_⟩
  have sz := size_keyRows
  have sp := size_pairRows
  have posn : ∀ h : Fin 2, ((#[((keys.map fun k => keyRows true k.1 ++ pairRows 0 k.2) ++ [keyRows false S.absent]).toArray,
      (keys.map fun k => Array.replicate 37 #[] ++ pairRows 1 k.2).toArray] : Rows).getD h #[]).getD (min i keys.length) #[] =
      if hi : i < keys.length then (if h = 0 then keyRows true keys[i].1 else Array.replicate 37 #[]) ++ pairRows h keys[i].2
      else if h = 0 then keyRows false S.absent else #[] := fun h => by
    by_cases a : i < keys.length <;> fin_cases h <;>
      simp [a, min_eq_left, min_eq_right, le_of_lt, not_lt.1, List.getElem?_append_left, List.getElem?_append_right]
  simp only [Rows.at, posn, below]
  refine congrArg (Int.cast (R := ZMod _)) (?_ : _ = ((_ : ℕ) : ℤ)) |>.trans (Int.cast_natCast _)
  by_cases c69 : c < 69
  swap
  · rw [if_neg c69]
    split_ifs <;> simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none, sz, sp, show 69 ≤ c by omega, show 37 ≤ c by omega]
  rw [if_pos c69]
  by_cases c37 : 37 ≤ c
  · by_cases a : i < keys.length
    · have e : ((if π = 0 then keyRows true keys[i].1 else Array.replicate 37 #[]) ++ pairRows π keys[i].2).getD c #[] =
          (pairRows π keys[i].2).getD (c - 37) #[] := by
        split_ifs <;> simp [Array.getD_eq_getD_getElem?, Array.getElem?_append_right, sz, c37]
      rw [dif_pos a, e, pairRows_eq _ _ (by omega) hu, Built.rowsOf]
      split_ifs with b
      · rw [Decode.part, ((h1 i a).2 _ (by omega)).2, show 4096 * ((c - 37) / 16) + 16 * u + (c - 37) % 16 =
          4096 + (16 * u + (c - 53)) by omega]
      · rw [Decode.part, ((h1 i a).2 _ (by omega)).1, show 4096 * ((c - 37) / 16) + 16 * u + (c - 37) % 16 =
          16 * u + (c - 37) by omega]
    · rw [dif_neg a, Built.rowsOf]
      simp only [Decode.part, h2 i (not_lt.1 a), if_pos c37, Int.zero_emod, ite_self]
      split_ifs <;> simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none, sz, c37]
  by_cases b : π = 0
  · subst b
    rw [show ((0 : Fin 2) : ℕ) = 0 from rfl, keyRows_eq _ i ?_ (by omega) hu, h0]
    · by_cases a : i < keys.length <;> simp [a, h1, Array.getD_eq_getD_getElem?, Array.getElem?_append_left, sz, not_le.1 c37]
    · rw [h0]
      split_ifs with a
      · rw [(h1 i a).1]
        exact hA _ (.tail _ (List.mem_map_of_mem (List.getElem_mem _)))
      · exact hA _ (.head _)
  · have : (π : ℕ) ≠ 0 := fun e => b (Fin.ext e)
    rw [Built.rowsOf]
    simp only [if_neg (show ¬ 53 ≤ c by omega), if_neg c37, if_pos this, if_neg b]
    split_ifs <;> simp [Array.getD_eq_getD_getElem?, Array.getElem?_append_left, not_le.1 c37]

/-- The digest of the descriptor of a tree of class 8. -/
theorem shard_eq {T : Built.Tree} (hx : T.x.pins = pins8) (hc : T.x.c.descPre = [8, 3, 8, 512, 25, 19, 4, 2, 1]) {R n}
    (h : Hold R n (below T.rows)) {salt : List UInt64} (hs : ∀ i : Fin 7, T.salt i = Fidelity.wd (salt.getD i 0)) :
    Built.hashed limbs T.salt 0 0x1d (Shown.input (T.descriptor limbs n)).1 =
      (root ⟨8, 44, 160, 86, 362506, [8, 3, 8, 512, 25, 19, 4, 2, 1, n.toUInt64]⟩ R n salt).map Fidelity.wd := by
  have st : T.steps = List.replicate 9 2 := by rw [Built.Tree.steps, hx]; rfl
  have len : (T.descriptor limbs n).length < 2 ^ 24 := by
    simp [Built.Tree.descriptor, hc, hx, Built.hashed, List.length_flatMap, pins8]
  rw [← root_eq h ⟨.inr rfl, le_rfl, le_rfl, show 86 ≤ 160 by omega, show 41 < 362506 by omega⟩ hs (D := fun d i => Built.hashed limbs T.salt 1 (T.dom (List.replicate d 2))
    (T.node limbs (List.replicate d 2) i)) ⟨fun i => ?_, fun d i => ?_⟩, Shown.input, dif_pos len]
  · dsimp only
    rw [Built.Tree.descriptor, hc, hx, st]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, wd_toUInt64]
    rfl
  · have it : ∀ (π : Fin 2) w, 2 * w < (if π = 0 then 276 else 128) + 44 → leafItem β ⟨T.rows, ∅, fun _ => [], fun _ _ => 0⟩ 8 π
        (i / 2 ^ 9 % 512, i / 2 ^ (9 + 9) * 2 ^ 9 + i % 2 ^ 9) w = item ⟨8, 44, 160, 86, 362506, [8, 3, 8, 512, 25, 19, 4, 2, 1,
          n.toUInt64]⟩ (below T.rows) π i w := fun π w hw => by
      have w' : 2 * w < 320 := hw.trans_le (by split_ifs <;> omega)
      have col : ∀ z c k, c < 69 → keyCol ⟨below T.rows, ∅, fun _ => [], fun _ _ => 0⟩ 8 π z c k =
          keyCol ⟨T.rows, ∅, fun _ => [], fun _ _ => 0⟩ 8 π z c k := fun z c k hc => by simp only [keyCol, below, if_pos hc]
      rw [leafItem, if_pos (by exact hw), item]
      simp only [leafVal, show np 8 = 44 from rfl]
      refine congrArg _ (congrArg₂ (fun a b : ZMod _ => a.val + 2 ^ 32 * b.val) ?_ ?_) <;> split_ifs <;>
        first | rfl | (refine (col _ _ _ ?_).symm; omega)
    simp only [List.replicate, Built.Tree.node, Built.Tree.inner, Built.Tree.dom, hx, if_true]
    refine congrArg _ (congrArg₂ (· ++ ·) (List.map_congr_left fun w hw => it 0 w ?_) (List.map_congr_left fun w hw => it 1 w ?_))
    · have : w < 160 := List.mem_range.1 hw
      show _ < 276 + 44
      omega
    · have : w < 86 := List.mem_range.1 hw
      show _ < 128 + 44
      omega
  · simp only [List.replicate_succ, Built.Tree.node]
    rw [Built.Tree.dom, if_neg (List.cons_ne_nil _ _), hx]
    rfl

theorem salt_eq (σ : Salt) (i : Fin 7) : Built.saltOf σ i = Fidelity.wd (((List.range 7).map fun i =>
    (cleared i (((chunks8 (List.ofFn σ)).map BitVec.toFin).getD i 0)).val.toUInt64).getD i 0) := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range, wd_toUInt64]
  refine congrArg (fun w => Fields.word (cleared i w).val) ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (chunks8 (List.ofFn σ))[(i : ℕ)]? <;> rfl
theorem read_off {l : List K} {r : List UInt64} (e : l = r.map Fidelity.wd) (h : r.length = 7) :
    (List.ofFn fun i : Fin 7 => KeyLists.wd (Ran.num (l.getD i 0))) = r.map (·.toFin) := by
  refine List.ext_getElem (by simp [h]) fun i hi hi' => ?_
  subst e
  rw [List.getElem_ofFn, List.getElem_map, ← num_wd, getD_wd, List.getD_eq_getElem]
theorem half_pair {limit} {x : Draws 8600} (hx : 8192 ≤ (keptIn x).length) {v : Vals} (hv : ∀ r, v r = .ofNat _
    (Streams.values (((Streams.pairs limit).read x).getD 0) r).val) {u : ℕ} (hu : u < 4096) :
    KeyLists.half v 0 u = ((keptIn x).getD u 0 : ℕ) ∧ KeyLists.half v 4096 u = ((keptIn x).getD (4096 + u) 0 : ℕ) := by
  have lt := kept_lt x
  constructor <;> rw [KeyLists.half, dif_pos ⟨hu, by omega⟩, hv, Streams.values, Fin.val_ofNat]
  · rw [if_pos (by simpa using hu), entry_eq hx _ (by simpa using hu)]
    exact congrArg _ ((Nat.mod_eq_of_lt (lt _)).trans (by simp))
  · rw [if_neg (by simp), show (Fin.ofNat 4096 (4096 + u)) = .ofNat 4096 u from Fin.ext (by simp), entry_eq hx _ hu]
    exact congrArg _ (Nat.mod_eq_of_lt (lt _))

theorem ring : Ring := by
  intro F₀ file P sol keys σ com he h l
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, hn⟩, hd⟩, hk⟩, hA⟩, rfl⟩ := h
  have nd : (keys.map fun k => addr k.1).Nodup := List.Nodup.map_on (fun a ha b hb e =>
    List.inj_on_of_nodup_map hd ha hb (addr_eq e)) (.of_map _ hd)
  have kl : l.map Prod.fst = keys.map Prod.fst := by simp [l]
  refine ⟨table_of _ _ nd, fun T hT => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · have nd' : ((l.map Prod.fst).map addr).Nodup := by simpa [l, List.map_map, Function.comp_def] using nd
    rintro (e | e | e | (⟨x, hx, e⟩ | e) | e | ⟨x, hx, e⟩)
    · exact h0 (List.map_eq_nil_iff.1 e)
    · simp [l] at e; omega
    · exact e (.of_map _ nd')
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; cases e
    · simp [l, List.map_map, Function.comp_def] at e; omega
    · exact e nd'
    · obtain ⟨k, hk', rfl⟩ := List.mem_map.1 hx; exact e (hk k hk').1
  · intro pk hp
    obtain ⟨k, hk', rfl⟩ := List.mem_map.1 (kl ▸ hp : pk ∈ keys.map Prod.fst)
    refine ⟨?_, .least, matrix_eq _ ▸ hA _ (.tail _ (List.mem_map_of_mem hk'))⟩
    rw [hT k hk']
    exact Option.isSome_iff_exists.2 ⟨_, read_eq (hk k hk').2⟩
  · have cl : Entries.classOf keys.length = ⟨8, 8⟩ := if_pos hn
    have se : (⟨8, 8⟩ : Entries.Shape).indices keys.length 0 = keys.length := by simp [Shape.indices, Shape.H, hn]
    have st : ∀ i, (⟨8, 8⟩ : Entries.Shape).index 0 i = i := fun i => by simp [Shape.index]
    have S : Built.shard F₀ (keys.map Prod.fst) (RingForm.pairs T l) 0 = (roster F₀ l (RingForm.pairs T l)).reg ⟨8, 8⟩ 0 := by
      simp only [Built.shard, List.length_map, cl, List.map_map, l]; rfl
    have := shard_eq (T := Built.tree F₀ (keys.map Prod.fst) (RingForm.pairs T l) σ 0)
      (by simp only [Built.tree, List.length_map, cl]; rfl) (by simp only [Built.tree, List.length_map, cl]; rfl)
      (by
        show Hold _ _ (below (Built.rowsOf F₀.eA (Built.shard F₀ _ _ 0)))
        rw [he, S]
        refine hold (keys := keys) hn (by simp only [Roster.reg, roster, l, List.length_map, se])
          (fun i hi => ?_) (fun i hi u => ?_) hA <;> simp only [Roster.reg, roster, l, List.length_map, se, st]
        · simp only [if_pos hi, RingForm.pairs, RingForm.keys, List.map_map]
          rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
            List.getElem_map]
          refine ⟨rfl, fun u hu => half_pair (limit := 4096) (hk _ (List.getElem_mem hi)).2 (fun r => ?_) hu⟩
          rw [← hT _ (List.getElem_mem hi)]
          rfl
        · simp [not_lt.2 hi]) (salt_eq σ)
    have rt := read_off (l := Built.indexDig limbs (Built.regCall limbs F₀ (keys.map Prod.fst) (RingForm.pairs T l) σ)
      (Built.regCall limbs F₀ (keys.map Prod.fst) (RingForm.pairs T l) σ).depth 0) (by
        simp only [Built.regCall, S, List.length_map, cl, Nat.sub_self, Built.indexDig, Roster.reg, roster, l, se,
          if_pos (List.length_pos_iff.2 h0), Option.elim_some]
        exact this) rfl
    refine Subtype.ext ?_
    have u : ∀ x ∈ l, x.2 = 1 := fun x hx => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; rfl
    simp only [build, cut, if_pos u, if_true, List.append_nil, mul_one, kl, show l.length = keys.length from List.length_map _]
    exact congrArg (fun r => (_ :: r ++ _).take _) rt

theorem tree : Tree := by
  intro F absent keys σ com h l
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, hn⟩, hd⟩, hk⟩, hA⟩, rfl⟩ := h
  have nd : (keys.map fun k => addr k.1).Nodup := List.Nodup.map_on (fun a ha b hb e =>
    List.inj_on_of_nodup_map hd ha hb (addr_eq e)) (.of_map _ hd)
  have kl : Tree.keys l = keys.map Prod.fst := by simp [l, Tree.keys]
  have ll : l.length = keys.length := List.length_map _
  refine ⟨table_of _ _ nd, fun T hT => ⟨⟨by omega, by simpa [kl, List.map_map, Function.comp_def] using nd, fun pk hp => ?_⟩, ?_⟩⟩
  · obtain ⟨k, hk', rfl⟩ := List.mem_map.1 (kl ▸ hp : pk ∈ keys.map Prod.fst)
    refine ⟨(hk k hk').1, ?_, .least, matrix_eq _ ▸ hA _ (.tail _ (List.mem_map_of_mem hk'))⟩
    rw [hT k hk']
    exact Option.isSome_iff_exists.2 ⟨_, read_eq (hk k hk').2⟩
  · have cl : Tree.sizeOf keys.length = ⟨8, 8⟩ := if_pos hn
    have nk : (Tree.shardAt absent (keys.map Prod.fst) (Tree.pairs T l) 0).nKeys = keys.length := by
      simp only [Tree.shardAt, List.length_map, cl]; omega
    have := shard_eq (T := Tree.treeAt absent (keys.map Prod.fst) (Tree.pairs T l) σ 0)
      (by simp only [Tree.treeAt, List.length_map, cl]; rfl) (by simp only [Tree.treeAt, List.length_map, cl]; rfl)
      (hold (keys := keys) hn nk (fun i hi => by
        simp only [Tree.shardAt, zero_mul, zero_add, Tree.pairs, ll]
        rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
          List.getElem_map, List.getElem_range]
        refine ⟨rfl, fun u hu => half_pair (limit := 6048) (hk _ (List.getElem_mem hi)).2 (fun r => ?_) hu⟩
        rw [← hT _ (List.getElem_mem hi), Tree.pairOf, Tree.key, kl, List.getD_eq_getElem _ _ (by simpa using hi),
          List.getElem_map]
        rfl) (fun i hi u => by
        simp only [Tree.shardAt, zero_mul, zero_add]
        rw [List.getD_eq_default _ _ (by simpa [Tree.pairs, ll] using hi)]
        simp [KeyLists.half]) hA) (salt_eq σ)
    have rt := read_off (l := Built.indexDig limbs (Tree.registration absent (keys.map Prod.fst) (Tree.pairs T l) σ)
      (Tree.registration absent (keys.map Prod.fst) (Tree.pairs T l) σ).depth 0) (by
        simp only [Tree.registration, nk, List.length_map, cl, Tree.Rec.Size.height, Nat.sub_self, Built.indexDig,
          if_pos (List.length_pos_iff.2 h0), Option.elim_some]
        exact this) rfl
    have u : ∀ x ∈ l, x.2 = 1 := fun x hx => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; rfl
    simp only [Tree.build, if_pos u, if_true, List.append_nil, mul_one, kl, ll]
    exact congrArg (fun r => cut (_ :: r ++ _)) rt

theorem any : Any := by
  intro ts key file P streams T hl hx hT
  obtain ⟨Tr, hTr⟩ : ∃ Tr, Tr = Built.Any.tree (ts.map (·.toNat)) (upperAt T) (lowerAt T) 6 := ⟨_, rfl⟩
  have tx : Tr.x = ⟨Pins.Any.c6, Any.any6, Any.Pin.tabs6⟩ := by
    rw [hTr, Built.Any.tree, PinsTie.Any.classes, List.find?_cons_of_pos (by decide)]; rfl
  have hp : Tr.x.pins = Any.any6 := by rw [tx]
  have ha : Tr.a = upperAt T ∧ Tr.b = lowerAt T ∧ Tr.salt = Shown.Any.saltOf (ts.map (·.toNat)) := hTr ▸ ⟨rfl, rfl, rfl⟩
  have hs : ∀ i : Fin 7, Tr.salt i = Fidelity.wd (ts.getD i 0) := fun i => by
    rw [ha.2.2]
    show Fields.word ((ts.map (·.toNat)).getD i 0) = _
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ts[(i : ℕ)]? <;> rfl
  let l : Circuit.Unregistered.KOk.KInner := ⟨Tr.a, Tr.b, [], fun _ _ => 0⟩
  let rows (π i c u : ℕ) : ℤ := if 16 ≤ i ∧ i < 64 ∧ 37 ≤ c ∧ c < 69 then l.rows π i c u else 0
  have h : Hold #[(List.replicate 16 #[] ++ streams.map fun x => Array.replicate 37 #[] ++ pairRows 0 x).toArray,
      (List.replicate 16 #[] ++ streams.map fun x => Array.replicate 37 #[] ++ pairRows 1 x).toArray] 64 rows := by
    refine ⟨by omega, fun π i hi c hc u hu => ?_⟩
    have posn : ((#[(List.replicate 16 #[] ++ streams.map fun x => Array.replicate 37 #[] ++ pairRows 0 x).toArray,
        (List.replicate 16 #[] ++ streams.map fun x => Array.replicate 37 #[] ++ pairRows 1 x).toArray] : Rows).getD π #[]).getD
        (min i 64) #[] = if hi : 16 ≤ i ∧ i - 16 < streams.length then Array.replicate 37 #[] ++ pairRows π streams[i - 16]
        else #[] := by
      have : ∀ (f : Draws 8600 → Array (Array ℕ)), (List.replicate 16 #[] ++ streams.map f).toArray.getD (min i 64) #[] =
          if hi : 16 ≤ i ∧ i - 16 < streams.length then f streams[i - 16] else #[] := fun f => by
        rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]
        split_ifs with a
        · rw [min_eq_left (by omega), List.getElem?_append_right (by simpa using a.1), List.length_replicate,
            List.getElem?_map, List.getElem?_eq_getElem a.2]
          rfl
        · by_cases b : i < 16
          · rw [min_eq_left (by omega), List.getElem?_append_left (by simpa using b), List.getElem?_replicate, if_pos b]; rfl
          · rw [min_eq_right (by omega), List.getElem?_eq_none (by simp; omega)]; rfl
      fin_cases π <;> exact this _
    simp only [Rows.at, posn, rows]
    refine congrArg (Int.cast (R := ZMod _)) (?_ : _ = ((_ : ℕ) : ℤ)) |>.trans (Int.cast_natCast _)
    have sp := size_pairRows
    split_ifs with a b b
    · have e : (Array.replicate 37 #[] ++ pairRows π streams[i - 16]).getD c #[] = (pairRows π streams[i - 16]).getD (c - 37) #[] := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_append_right, a.2.2.1]
      have ent := fun t u hu => entry_eq (limit := 1008) (hx _ (List.getElem_mem b.2)) t (u := u) hu
      rw [e, pairRows_eq _ _ (by omega) hu, Circuit.Unregistered.KOk.KInner.rows]
      refine congrArg (· % _) ?_
      split_ifs with d
      · show Tr.a i _ = _
        rw [ha.1]
        unfold upperAt Ring.upper Streams.matrices
        rw [if_pos a.1, hT _ b.2, ent _ _ (by omega)]
        exact congrArg (fun j => (((keptIn _).getD j 0 : ℕ) : ℤ)) (by show 0 + _ = _; omega)
      · show Tr.b i _ = _
        rw [ha.2.1]
        unfold lowerAt Ring.lower Streams.matrices
        rw [if_pos a.1, hT _ b.2, ent _ _ (by omega)]
        exact congrArg (fun j => (((keptIn _).getD j 0 : ℕ) : ℤ)) (by show 4096 + _ = _; omega)
    · omega
    · by_cases d : c < 37
      · simp [Array.getD_eq_getD_getElem?, Array.getElem?_append_left, d]
      · simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none, sp, show 69 ≤ c by omega]
    · simp
  have := root_eq (S := ⟨6, 28, 80, 78, 624138, [6, 3, 6, 512, 20, 19, 4, 2, 1, 64]⟩) h (by decide) hs
    (D := fun d i => Built.hashed limbs Tr.salt 1 (Tr.dom (List.replicate d 2)) (Tr.node limbs (List.replicate d 2) i))
    ⟨fun i => ?_, fun d i => by
      simp only [List.replicate_succ, Built.Any.Tree.node]
      rw [Built.Any.Tree.dom, if_neg (List.cons_ne_nil _ _), hp]
      rfl⟩
  · refine Eq.trans ?_ (read_off this rfl)
    refine congrArg List.ofFn (funext fun i => congrArg (fun k => KeyLists.wd (Ran.num k)) ?_)
    have d : Tr.descriptor limbs = ([6, 3, 6, 512, 20, 19, 4, 2, 1, 64] : List UInt64).map Fidelity.wd ++ (List.range 16).flatMap fun e =>
        Built.hashed limbs Tr.salt 1 (Tr.dom (List.replicate 9 2)) (Tr.node limbs (List.replicate 9 2) e) := by
      rw [Built.Any.Tree.descriptor, show Tr.steps = List.replicate 9 2 by rw [Built.Any.Tree.steps, hp]; rfl, hp,
        show Tr.x.c.descPre = [6, 3, 6, 512, 20, 19, 4, 2, 1] by rw [tx]; rfl]
      rfl
    rw [← d, Built.hashed, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range, ha.2.2]
    unfold Built.Any.top
    rw [← hTr, Shown.Any.hashA, if_neg (by decide)]
  · have it : ∀ (π : Fin 2) w, w < 80 → Any.leafItem β l 6 π (i / 2 ^ 9 % 512, i / 2 ^ (9 + 9) * 2 ^ 9 + i % 2 ^ 9) w =
        item ⟨6, 28, 80, 78, 624138, [6, 3, 6, 512, 20, 19, 4, 2, 1, 64]⟩ rows π i w := fun π w hw => by
      have col : ∀ z c k, 37 ≤ c → c < 69 → keyCol ⟨rows, ∅, fun _ => [], fun _ _ => 0⟩ 8 π z c k =
          Any.pairCol l 6 π z c k := fun z c k h1 h2 => by
        rw [keyCol, Any.pairCol]
        refine (sum_subset (range_mono (by norm_num)) fun x _ hx => sum_eq_zero fun k _ => ?_).symm.trans
          (sum_congr rfl fun x hx => sum_congr rfl fun k _ => ?_)
        · have : ¬ x < 64 := by simpa using hx
          simp [rows, this]
        · have : x < 64 := by simpa using hx
          by_cases a : x < 16 <;> simp [rows, Any.pairRow, a, this, h1, h2, not_le.2, not_lt.1]
      have zero : ∀ z c k, c < 37 → keyCol ⟨rows, ∅, fun _ => [], fun _ _ => 0⟩ 8 π z c k = 0 := fun z c k h => by
        simp [keyCol, rows, not_le.2 h]
      rw [Any.leafItem, item]
      simp only [Any.leafVal, show np 6 = 28 from rfl]
      refine congrArg _ (congrArg₂ (fun a b : ZMod _ => a.val + 2 ^ 32 * b.val) ?_ ?_) <;> split_ifs
      exacts [(col _ _ _ (by omega) (by omega)).symm, rfl, (zero _ _ _ (by omega)).symm,
        (col _ _ _ (by omega) (by omega)).symm, rfl, (zero _ _ _ (by omega)).symm]
    simp only [List.replicate, Built.Any.Tree.node, Built.Any.Tree.inner, Built.Any.Tree.dom, hp, if_true]
    exact congrArg _ (congrArg₂ (· ++ ·) (List.map_congr_left fun w hw => it 0 w (List.mem_range.1 hw))
      (List.map_congr_left fun w hw => it 1 w ((List.mem_range.1 hw).trans (by decide))))

end Aggregate.Honest.Reg.Pair
