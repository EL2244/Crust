import Aggregate.Built.Proof.Fips
import Aggregate.Honest.Proof.RegTree
import Aggregate.Honest.Statement.Registration
import Aggregate.Proof.LazyLattice
open Aggregate.Iop.Fields Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim Aggregate.Iop.Mod.Fidelity Aggregate.Iop.Mod.Indices Aggregate.Iop.RingPair

/-! # The test of registration is sound -/

open Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Fidelity Aggregate.Reader Fips204 Fips204.Run Aggregate.Built
open Aggregate.Iop.KeyLists (Salt addr cleared)
open Aggregate.Iop.Mod.Scheme (build Fixed)
open Aggregate.Iop.Mod.Fidelity.End (fixed)
open Common (Bytes q)

namespace Aggregate.Honest.Reg

theorem squeeze_get (r : ℕ) (M : Bytes) {n i : ℕ} (h : i < n) : (squeeze r M n).getD i 0 = Keccak.sponge r 0x1F M i := by
  have a := Kept.start_ok r 0x1F M
  have b := Kept.grow_ok (n / r) _ a.1
  simp only [squeeze, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, h, dif_pos, Option.getD_some]
  exact (Kept.read_ok r 0x1F M _ b.1 (b.2.1.trans a.2) i).1

theorem matrix_eq (rho : Bytes) : matrix rho = expandA ml65 real .least rho := by
  refine congrArg every (funext fun r => congrArg every (funext fun s => congrArg first256 ?_))
  refine List.filterMap_congr fun t ht => ?_
  have : t < 298 := List.mem_range.1 ht
  dsimp only
  rw [squeeze_get _ _ (by omega), squeeze_get _ _ (by omega), squeeze_get _ _ (by omega), ← Keccak.shake128_form]
  rfl

theorem expand_eq {rho A} (hA : matrix rho = some A) (k : Fin 6) (m : Fin 5) : expand rho k m = A[k][m].get := by
  rw [matrix_eq] at hA
  have ex : ∃ b, (expandA ml65 real b rho).isSome := ⟨.least, by rw [hA]; rfl⟩
  let b := Bound.least
  let n : Bound := ⟨max b.ball ex.choose.ball, max b.bounded ex.choose.bounded, max b.ntt ex.choose.ntt,
    max b.tries ex.choose.tries⟩
  funext i
  rw [expand, dif_pos ex, Option.some.inj ((expandA_keeps _ _ n ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _,
    le_max_right _ _⟩ _ (Option.some_get _).symm).symm.trans (expandA_keeps _ _ n ⟨le_max_left _ _, le_max_left _ _,
      le_max_left _ _, le_max_left _ _⟩ _ hA))]
  rfl

theorem tr_get (pk : Bytes) {i : ℕ} (h : i < 64) : (tr pk).getD i 0 = Keccak.sponge 136 0x1F pk i := by
  rw [tr, Hash.shake_eq, Xof.h, List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn,
    ← Keccak.shake256_form]
  rfl

theorem getD_map {α : Type} (v : Vector α 256) (f : α → ℕ) {u : ℕ} (hu : u < 256) : (v.toArray.map f).getD u 0 = f v[u] := by
  simp [Array.getD_eq_getD_getElem?, hu]

theorem keyRows_eq (S : Decode.Shard) (i : ℕ) (hA : (matrix (pkDecode ml65 (if i < S.nKeys then S.pk i else S.absent)).1).isSome)
    {c u : ℕ} (hc : c < 37) (hu : u < 256) : Built.rowsOf expand S 0 i c u =
      (((keyRows (i < S.nKeys) (if i < S.nKeys then S.pk i else S.absent)).getD c #[]).getD u 0 : ℕ) := by
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 hA
  simp only [Built.rowsOf, keyRows, hA, Option.getD_some, Array.getD_eq_getD_getElem? (xs := Array.ofFn _), Array.getElem?_ofFn,
    hc, dif_pos, if_neg (show ¬ 53 ≤ c by omega), if_neg (show ¬ 37 ≤ c by omega), ne_eq, not_true, if_false]
  by_cases h36 : c = 36
  · subst h36
    simp only [if_true, Decode.rowTR, show ¬ 36 < 30 by omega, show ¬ 36 < 36 by omega, if_false,
      Array.getD_eq_getD_getElem? (xs := Array.ofFn _), Array.getElem?_ofFn, decide_eq_true_eq]
    split_ifs with a b
    · rw [Option.getD_some, squeeze_get _ _ (by omega), ← tr_get _ (by omega)]; rfl
    all_goals rfl
  generalize (if i < S.nKeys then S.pk i else S.absent) = pk at hA ⊢
  rw [if_neg h36, Decode.coef, Decode.coef, dif_pos hu, dif_pos hu]
  by_cases h30 : 30 ≤ c
  · rw [if_pos h30, if_neg (by omega), if_pos (by omega), ← Std.pkDecode_snd, getD_map _ _ hu,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    generalize (pkDecode ml65 pk).2 = t
    rfl
  · rw [if_neg h30, if_pos (by omega), ← Std.pkDecode_fst, expand_eq hA, Std.intt_eq, ← intt_get,
      getD_map _ _ hu]
    generalize intt A[Fin.ofNat 6 (c / 5)][Fin.ofNat 5 c] = v
    rfl

theorem streamRows_eq {x : Digest.Stream} (hx : 9216 ≤ (Digest.kept x).length) (π : Fin 2) {c u : ℕ} (hc : c < 36) (hu : u < 256) :
    Mod.entry Mod.pinned (residues ((Digest.matrixOf x).getD 0)) (c / 2) (c % 2) u % Decode.qHalf π =
      (((streamRows π x).getD c #[]).getD u 0 : ℕ) := by
  have lt : ∀ j, (Digest.kept x).getD j 0 < Digest.P := fun j => by
    rw [List.getD_eq_getElem?_getD]
    cases e : (Digest.kept x)[j]? with
    | none => decide
    | some v => exact of_decide_eq_true (List.mem_filter.1 (List.mem_of_getElem? e)).2
  generalize hk : Digest.kept x = v at hx lt
  have e : Mod.entry Mod.pinned (residues ((Digest.matrixOf x).getD 0)) (c / 2) (c % 2) u =
      (v.getD (256 * c + u) 0 : ℕ) := by
    have h2 : c % 2 < 2 := Nat.mod_lt _ two_pos
    have val : ∀ j, ((Fin.ofNat RingPair.P ((v.getD j 0 : ℕ) : ZMod Digest.P).val : Fin RingPair.P) : ℕ) = v.getD j 0 := fun j => by
      rw [ZMod.val_cast_of_lt (lt j), Fin.val_ofNat]; exact Nat.mod_eq_of_lt (lt j)
    rw [Digest.matrixOf, hk, if_neg (by omega), Option.getD_some, Mod.entry]
    split_ifs with h16
    · rw [Mod.grid, dif_pos ⟨h16, h2⟩, Mod.int, dif_pos hu]
      rw [show 256 * c + u = 256 * (2 * (c / 2) + c % 2) + u by omega, ← val]
      rfl
    · replace h16 : ¬ c / 2 < 16 := h16
      rw [Mod.grid, dif_pos ⟨show c / 2 - 16 < 2 by omega, h2⟩, Mod.int, dif_pos hu]
      rw [show 256 * c + u = 256 * (2 * (16 + (c / 2 - 16)) + c % 2) + u by omega, ← val]
      rfl
  simp only [e, streamRows, hk, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hc, hu, dif_pos, Option.getD_some,
    List.getElem?_toArray, ← List.getD_eq_getElem?_getD]
  fin_cases π <;> rfl

theorem size_keyRows (b pk) : (keyRows b pk).size = 37 := Array.size_ofFn
attribute [local irreducible] keyRows streamRows matrix
variable {keys : List (Bytes × Digest.Stream)}

theorem hold {F : Mod.Scheme.Fixed Nw} (he : F.eA = expand) (hn : keys.length ≤ 256) {T : Addr → Digest.Stream}
    (hT : ∀ k ∈ keys, T (addr k.1) = k.2) (hx : ∀ k ∈ keys, 9216 ≤ (Digest.kept k.2).length)
    (hA : ∀ pk ∈ F.absent :: keys.map Prod.fst, (matrix (pkDecode ml65 pk).1).isSome) :
    Hold (rows keys F.absent) keys.length (End.rowsOf F.eA (End.shard F (keys.map Prod.fst)
      ((keys.map Prod.fst).map fun pk => residues (matrices T (addr pk))) 0)) := by
  refine ⟨hn, fun π i hi c hc u hu => ?_⟩
  have cl : Mod.Indices.classOf keys.length = ⟨8, 8⟩ := if_pos hn
  have se : (⟨8, 8⟩ : Mod.Indices.Class).keysIn keys.length 0 = keys.length := by
    simp [Class.keysIn, Class.H, hn]
  have st : (⟨8, 8⟩ : Mod.Indices.Class).index 0 i = i := by simp [Class.index]
  have sz := size_keyRows
  have posn : ∀ h : Fin 2, ((rows keys F.absent).getD h #[]).getD (min i keys.length) #[] = if hi : i < keys.length then
      (if h = 0 then keyRows true keys[i].1 else Array.replicate 37 #[]) ++ streamRows h keys[i].2
      else if h = 0 then keyRows false F.absent else #[] := fun h => by
    by_cases a : i < keys.length <;> fin_cases h <;>
      simp [rows, a, min_eq_left, min_eq_right, le_of_lt, not_lt.1, List.getElem?_append_left, List.getElem?_append_right]
  simp only [End.rowsOf, End.shard, List.length_map, cl, Class.reg, se, st, he, Rows.at, posn]
  refine congrArg (Int.cast (R := ZMod _)) (?_ : _ = ((_ : ℕ) : ℤ)) |>.trans (Int.cast_natCast _)
  by_cases c37 : 37 ≤ c
  · rw [if_pos c37]
    split_ifs with a b b
    iterate 2
      rw [List.getD_eq_getElem _ _ (by simpa using a), List.getElem_map, List.getElem_map, matrices, hT _ (List.getElem_mem a),
        streamRows_eq (hx _ (List.getElem_mem a)) π (by omega) hu]
      rw [Array.getD_eq_getD_getElem? (xs := _ ++ _), Array.getElem?_append_right (by simpa [sz] using c37),
        ← Array.getD_eq_getD_getElem?]
      simp only [sz, Array.size_replicate]
    · simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none, sz, c37]
    · simp
  rw [if_neg c37]
  by_cases b : π = 0
  · subst b
    rw [show ((0 : Fin 2) : ℕ) = 0 from rfl, keyRows_eq _ i ?_ (by omega) hu]
    · dsimp only
      rw [st]
      by_cases a : i < keys.length <;> simp [a, Array.getD_eq_getD_getElem?, Array.getElem?_append_left, sz, not_le.1 c37]
    · dsimp only
      rw [st]
      split_ifs with a
      · rw [List.getD_eq_getElem _ _ (by simpa using a)]
        exact hA _ (.tail _ (List.getElem_mem _))
      · exact hA _ (.head _)
  · have : (π : ℕ) ≠ 0 := fun e => b (Fin.ext e)
    rw [Built.rowsOf]
    simp only [if_neg (show ¬ 53 ≤ c by omega), if_neg c37, if_pos this, if_neg b]
    split_ifs <;> simp [Array.getD_eq_getD_getElem?, Array.getElem?_append_left, not_le.1 c37]

theorem addr_eq {a b : Bytes} (h : addr a = addr b) : squeeze 136 a 8 = squeeze 136 b 8 := by
  refine Array.ext (by simp [squeeze]) fun i hi hi' => ?_
  have h8 : i < 8 := by simpa [squeeze] using hi
  have g : ∀ (v : Array (Fin 256)) (h : i < v.size), v[i] = v.getD i 0 := fun v h => by simp [h]
  rw [g, g, squeeze_get _ _ h8, squeeze_get _ _ h8, ← tr_get a (by omega), ← tr_get b (by omega)]
  exact congrFun h ⟨i, h8⟩

theorem num_wd (w : UInt64) : KeyLists.wd (Ran.num (Fidelity.wd w)) = w.toFin := by
  have ex : ∃ v < 2 ^ 64, Fidelity.wd w = Fields.word v := ⟨_, w.toNat_lt, rfl⟩
  rw [Ran.num, dif_pos ex, ← word_injOn w.toNat_lt ex.choose_spec.1 ex.choose_spec.2]
  exact Fin.ext (Nat.mod_eq_of_lt w.toNat_lt)

theorem table_of {α β γ : Type} [Nonempty γ] (f : α × γ → β) : ∀ l : List (α × γ), (l.map f).Nodup → ∃ T : β → γ, ∀ k ∈ l, T (f k) = k.2
  | [], _ => ⟨fun _ => Classical.arbitrary _, by simp⟩
  | a :: l, h => by
    classical
    obtain ⟨T, hT⟩ := table_of f l (List.nodup_cons.1 h).2
    refine ⟨Function.update T (f a) a.2, List.forall_mem_cons.2 ⟨Function.update_self .., fun k hk => ?_⟩⟩
    rw [Function.update_of_ne fun e => (List.nodup_cons.1 h).1 (List.mem_map.2 ⟨k, hk, e⟩), hT k hk]

theorem sound : Sound := by
  intro F₀ file P sol keys σ com he h l
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, hn⟩, hd⟩, hk⟩, hA⟩, rfl⟩ := h
  have nd : (keys.map fun k => addr k.1).Nodup := List.Nodup.map_on (fun a ha b hb e =>
    List.inj_on_of_nodup_map hd ha hb (addr_eq e)) (.of_map _ hd)
  have kl : Built.keys l = keys.map Prod.fst := by simp [Built.keys, l]
  refine ⟨table_of _ _ nd, fun T hT => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · have nd' : ((l.map Prod.fst).map addr).Nodup := by simpa [l, List.map_map, Function.comp_def] using nd
    rintro ((e | e | e | (⟨x, hx, e⟩ | e) | e | ⟨x, hx, e⟩) | e)
    · exact h0 (List.map_eq_nil_iff.1 e)
    · simp [l] at e; omega
    · exact e (.of_map _ nd')
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; cases e
    · simp [l, List.map_map, Function.comp_def] at e; omega
    · exact e nd'
    · obtain ⟨k, hk', rfl⟩ := List.mem_map.1 hx; exact e (hk k hk').1
    · simp [l] at e; omega
  · intro pk hp
    rw [kl] at hp
    obtain ⟨k, hk', rfl⟩ := List.mem_map.1 hp
    exact ⟨by rw [hT k hk', Digest.matrixOf, if_neg (not_lt.2 (hk k hk').2)]; rfl, .least,
      matrix_eq _ ▸ hA _ (.tail _ hp)⟩
  · have cl : Mod.Indices.classOf keys.length = ⟨8, 8⟩ := if_pos hn
    have se : (⟨8, 8⟩ : Mod.Indices.Class).keysIn keys.length 0 = keys.length := by
      simp [Class.keysIn, Class.H, hn]
    have pos : 0 < keys.length := List.length_pos_iff.2 h0
    let sw := (chunks8 (List.ofFn σ)).map BitVec.toFin
    have := root_eq (T := End.tree F₀ (keys.map Prod.fst) (mats T l) σ 0)
      (salt := (List.range 7).map fun i => (cleared i (sw.getD i 0)).val.toUInt64)
      (by simp only [End.tree, List.length_map, cl]; rfl) (by simp only [End.tree, List.length_map, cl]; rfl)
      (by rw [mats, kl]; exact hold he hn hT (fun k h => (hk k h).2) hA) fun i => by
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range, wd_toUInt64]
        refine congrArg (fun w => Fields.word (cleared i w).val) ?_
        simp only [sw, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (chunks8 (List.ofFn σ))[(i : ℕ)]? <;> rfl
    have rt : List.ofFn ((fixed F₀ file P sol).root (l.map Prod.fst) (mats T l) σ) = (root (rows keys F₀.absent) keys.length
        ((List.range 7).map fun i => (cleared i (sw.getD i 0)).val.toUInt64)).map (·.toFin) := by
      have e : Built.indexDig limbs (End.regCall limbs F₀ (keys.map Prod.fst) (mats T l) σ)
          (End.regCall limbs F₀ (keys.map Prod.fst) (mats T l) σ).depth 0 = (root (rows keys F₀.absent)
          keys.length ((List.range 7).map fun i => (cleared i (sw.getD i 0)).val.toUInt64)).map Fidelity.wd := by
        simp only [End.regCall, End.shard, List.length_map, cl, Nat.sub_self, Built.indexDig,
          Class.reg, se, if_pos pos, Option.elim_some]
        exact this
      rw [show l.map Prod.fst = keys.map Prod.fst from kl]
      refine List.ext_getElem (by simp [root, hash]) fun i hi hi' => ?_
      rw [List.getElem_ofFn, List.getElem_map, ← num_wd]
      refine congrArg (fun w => KeyLists.wd (Ran.num w)) ((congrArg (List.getD · i 0) e).trans ?_)
      rw [getD_wd, List.getD_eq_getElem]
    refine Subtype.ext ?_
    have u : ∀ x ∈ l, x.2 = 1 := fun x hx => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; rfl
    simp only [Mod.Scheme.build, cut, if_pos u, rt, if_true, List.append_nil, mul_one, show l.length = keys.length from List.length_map _]
    rfl

end Aggregate.Honest.Reg
