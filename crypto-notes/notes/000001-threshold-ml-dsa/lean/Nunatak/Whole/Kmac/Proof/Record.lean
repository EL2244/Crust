import Nunatak.Whole.Kmac.Statement
import Nunatak.Whole.Proof.Bytes
/-! # The record of a run from uniform bytes

The bytes that the solver reads lie at distinct inputs and places. They give the design's record unless a sampler runs past
them, and uniform bytes give a uniform record but for six samplers. -/
noncomputable section
namespace Nunatak.Whole.Kmac
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
open Nunatak.Engine.Labels hiding Label input Streams Within Place streamsOf design answer Item Gave Src unpack pack only
open Fips204.Keccak (leftEncode)
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : Keygen.FieldQ} {L : ℕ} (d : (Fin 11 → Fq) ≃ G.E)

/-! ## Distinct addresses -/
theorem frame_inj {s s' : Sid} {t t' : Bytes} {n n' : ℕ} (ht : 0 < t.length ∧ t.length < 256) (ht' : 0 < t'.length ∧ t'.length < 256)
    (hn : n < 2 ^ 32) (hn' : n' < 2 ^ 32)
    (h : bytesOf (n := 64) s ++ leftEncode t.length ++ t ++ (List.range 4).map (fun i => Fin.ofNat 256 (n / 256 ^ i)) =
      bytesOf (n := 64) s' ++ leftEncode t'.length ++ t' ++ (List.range 4).map fun i => Fin.ofNat 256 (n' / 256 ^ i)) :
    s = s' ∧ t = t' ∧ n = n' := by
  obtain ⟨h1, h2⟩ := List.append_inj' h (by simp)
  rw [List.append_assoc, List.append_assoc] at h1
  obtain ⟨h3, h4⟩ := List.append_inj h1 (by simp [bytesOf])
  obtain ⟨-, h5⟩ := List.append_inj h4 (by rw [leftEncode_length ht, leftEncode_length ht'])
  refine ⟨bytesOf_inj (n := 64) h3, h5, ?_⟩
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil, List.cons_append,
    List.cons.injEq, Fin.ext_iff, Fin.val_ofNat] at h2
  omega
theorem key_text_inj : ∀ l l' : Label, ascii l.text = ascii l'.text → l = l' := by decide +kernel
theorem key_text_length : ∀ l : Label, 0 < (ascii l.text).length ∧ (ascii l.text).length < 256 := by decide +kernel
theorem text_apart : ∀ (l : Label) (l' : Labels.Label), ascii l.text ≠ ascii l'.text := by decide +kernel
theorem key_items_le (l : Label) : l.items ≤ 6 := by cases l <;> simp [Label.items]
theorem apart (s s' : Sid) (u : Place) (v : Places L (.inl s')) : addressAt (L := L) (.inr s) u ≠ addressAt (.inl s') v := fun h => by
  have := key_items_le u.1
  rcases v with v | ⟨i, j, t⟩
  · have := items_le v.1
    exact text_apart _ _ (frame_inj (key_text_length _) (text_length _) (by omega) (by omega) (congrArg Prod.fst h)).2.1
  · exact text_apart _ _ (frame_inj (key_text_length _) (text_length _) (by omega) (by omega) (congrArg Prod.fst h)).2.1
theorem batch_inj : Injective (uncurry (address (L := L))) := by
  rintro ⟨s, u | ⟨i, j, t⟩⟩ ⟨s', u' | ⟨i', j', t'⟩⟩ h
  · obtain ⟨a, b⟩ := addr_inj (x := (0, s)) (x' := (0, s')) (u := u) (u' := u') (congrArg (Prod.mk 0) h)
    rw [(Prod.mk.inj a).2, b]
  · exact absurd (congrArg (Prod.mk 0) h).symm (padAddr_ne (0, s', i', j') t' (0, s) u)
  · exact absurd (congrArg (Prod.mk 0) h) (padAddr_ne (0, s, i, j) t (0, s') u')
  · obtain ⟨a, b⟩ := padAddr_inj (x := (0, s, i, j)) (x' := (0, s', i', j')) (t := t) (t' := t') (congrArg (Prod.mk 0) h)
    simp only [Prod.mk.injEq, true_and] at a
    rw [a.1, a.2.1, a.2.2, Fin.ext b]
theorem address_inj : Injective fun x : Σ x : Keygen.Name, Places L x => addressAt x.1 x.2 := by
  rintro ⟨s | s, u⟩ ⟨s' | s', u'⟩ h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (batch_inj (a₁ := (s, u)) (a₂ := (s', u')) h)
    rfl
  · exact absurd h.symm (apart _ _ _ _)
  · exact absurd h (apart _ _ _ _)
  · obtain ⟨l, n, i⟩ := u
    obtain ⟨l', n', i'⟩ := u'
    replace h : (input s l n, i.val) = (input s' l' n', i'.val) := h
    have := key_items_le l; have := key_items_le l'
    obtain ⟨rfl, a, b⟩ := frame_inj (key_text_length l) (key_text_length l') (by omega) (by omega) (congrArg Prod.fst h)
    obtain rfl := key_text_inj _ _ a
    rw [Fin.ext b, Fin.ext (congrArg Prod.snd h)]

/-! ## The design's record -/
theorem recordOf_same {str str' : Streams} (s : ∀ l n, n < l.items → Same l.len (str l n) (str' l n)) (h : Within str) :
    recordOf d str = recordOf d str' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have b32 : ∀ (l : Label) n, n < l.items → l.len = 32 → bitsAt (str l n) 0 256 = bitsAt (str' l n) 0 256 := fun l n a b =>
    (s l n a).bitsAt 32 le_rfl (by omega)
  unfold recordOf
  congr 1
  · exact b32 .pair 0 one_pos rfl
  · funext e
    have t : Same (2 * tries 5632) _ _ := s .digit 0 one_pos
    obtain ⟨a, b⟩ := (h1.same (loc_below 3 3) t (by simp [below])).2 e e.isLt
    rw [a, t.masked 3 b]
  · exact funext fun p => Same.residue (s .dealt 0 one_pos) h2 p.isLt
  · exact Prod.ext (funext fun j => Same.residue (s .piece 0 one_pos) h3 (by omega))
      (funext fun j => Same.residue (s .piece 0 one_pos) h3 (by omega))
  · exact funext fun j => s .rho 0 one_pos j j.isLt
  · exact funext fun p => funext fun j => congrArg d (funext fun t => Same.residue (s .proof p p.isLt) (h4 p p.isLt) (by omega))
  · exact funext fun p => b32 .salt p p.isLt rfl
  · exact b32 .held 0 one_pos rfl
  · exact funext fun j => b32 .opening j j.isLt rfl
  · exact funext fun i => b32 .echo i i.isLt rfl
  · exact b32 .pieceSalt 0 one_pos rfl
theorem readAt_design (K : PairKey → Bytes × ℕ → Fin 256) (k : PairKey) (x : Keygen.Name)
    (h : FitsAt (L := L) x fun u => K k (addressAt x u)) : readAt d x (fun u => K k (addressAt x u)) = joint L K (design d K) k x := by
  rcases x with s | s
  · rfl
  · exact congrArg (Prod.mk _) (recordOf_same d (fun l n hn i hi => dif_pos (And.intro hn hi)) h)

/-! ## Uniform bytes -/
variable (G) in
/-- The value of one stream of a label. -/
abbrev Item : Label → Type
  | .digit => Keygen.Digits | .dealt => Keygen.Dealt | .piece => ModPair | .rho => Rho | .proof => Keygen.Tape G
  | .pair | .salt | .held | .opening | .echo | .pieceSalt => Keygen.Str32
instance (l : Label) : Finite (Item G l) := by cases l <;> infer_instance
instance (l : Label) : Nonempty (Item G l) := by cases l <;> infer_instance
/-- The count of samplers on one stream of a label. -/
def Label.cost : Label → ℕ | .digit | .dealt | .piece | .proof => 1 | _ => 0
/-- The stream gives the value, and its sampler keeps to the bytes read. -/
def Gave : (l : Label) → Flow → Item G l → Prop
  | .digit, f, y => (below 3 3).Fits f 0 5632 ∧ y = fun e : Fin 5632 => ((masked 3 f ((below 3 3).spot f 0 e.val) : ℕ) : ZMod 3)
  | .dealt, f, y => belowQ.Fits f 0 11264 ∧ y = fun p : Fin 11264 => residue f p.val
  | .piece, f, y => belowQ.Fits f 0 2816 ∧ y = (fun j : Fin 1280 => residue f j.val, fun j : Fin 1536 => residue f (1280 + j.val))
  | .rho, f, y => y = fun j : Fin 32 => f j.val
  | .proof, f, y => belowQ.Fits f 0 1408 ∧ y = fun j : Fin 128 => d fun t => residue f (11 * j.val + t.val)
  | .pair, f, y | .salt, f, y | .held, f, y | .opening, f, y | .echo, f, y | .pieceSalt, f, y => y = bitsAt f 0 256
theorem near_gave (l : Label) : Near (fun (x : Fin l.len → Fin 256) y => Gave d l (ext x) y) (l.cost * Rd.eps) := by
  have b32 : Near (fun (x : Fin 32 → Fin 256) (y : B32) => y = bitsAt (ext x) 0 256) ((0 : ℕ) * Rd.eps) :=
    (seg_bits 0 32 rfl le_rfl).near.mono (fun _ _ r => r) le_rfl (by simp)
  cases l
  case digit =>
    refine ((Rd.gives_take (fair_keepB 3 2 16384 (by norm_num) (by norm_num) (by norm_num)) 5632).near (Rd.depth_take _ _)
      (R := fun f v => Gave d .digit f v) fun f v j r => ⟨(run_B r).1, funext fun t => ((run_B r).2.2 t).symm⟩).mono
      (fun _ _ r => r) le_rfl (by simp [Label.cost])
  case dealt =>
    exact (near_residues (n := 11264) (seg_run 0 11264 (by omega))).mono (fun _ _ r => by simp only [zero_add] at r; exact r) le_rfl
      (by simp [Label.cost])
  case piece =>
    exact (near_residues (n := 2816) ((seg_run 0 1280 (by omega)).pair (seg_run 1280 1536 (by omega)) (by omega) (by omega))).mono
      (fun _ _ r => by simp only [zero_add] at r; exact r) le_rfl (by simp [Label.cost])
  case rho => exact (seg_run 0 32 le_rfl).near.mono (fun _ _ r => by simp only [zero_add] at r; exact r) le_rfl (by simp [Label.cost])
  case proof =>
    exact (near_residues (n := 1408) (Seg.vec (a := 0) (w := 11) (n := 128) (t := fun j f => d fun t => f (0 + 11 * j + t.val))
      fun j hj => (seg_run (0 + 11 * j) 11 (by omega)).push (push_equiv d))).mono (fun _ _ r => by simp only [zero_add] at r; exact r)
      le_rfl (by simp [Label.cost])
  all_goals exact b32
/-- The streams of a record. -/
abbrev Src := Σ l : Label, Fin l.items
/-- A record as the values of its streams. -/
def unpack (v : Keygen.KRec G) : (x : Src) → Item G x.1
  | ⟨.pair, _⟩ => v.pair | ⟨.digit, _⟩ => v.digit | ⟨.dealt, _⟩ => v.dealt | ⟨.piece, _⟩ => v.piece | ⟨.rho, _⟩ => v.rho
  | ⟨.proof, k⟩ => v.proof k | ⟨.salt, k⟩ => v.salt k | ⟨.held, _⟩ => v.held | ⟨.opening, k⟩ => v.opening k
  | ⟨.echo, k⟩ => v.echo k | ⟨.pieceSalt, _⟩ => v.hashSalt
/-- The record with the given values of its streams. -/
def pack (w : (x : Src) → Item G x.1) : Keygen.KRec G :=
  ⟨w ⟨.pair, Labels.only⟩, w ⟨.digit, Labels.only⟩, w ⟨.dealt, Labels.only⟩, w ⟨.piece, Labels.only⟩, w ⟨.rho, Labels.only⟩,
    fun k => w ⟨.proof, k⟩, fun k => w ⟨.salt, k⟩, w ⟨.held, Labels.only⟩, fun k => w ⟨.opening, k⟩, fun k => w ⟨.echo, k⟩,
    w ⟨.pieceSalt, Labels.only⟩⟩
theorem push_unpack : Push (unpack (G := G)) := by
  refine push_equiv ⟨unpack, pack, fun _ => rfl, fun w => funext fun x => ?_⟩
  obtain ⟨l, k⟩ := x
  cases l <;> first | rfl | (obtain rfl : k = Labels.only := Subsingleton.elim (α := Fin 1) _ _; rfl)
theorem streamsOf_eq (x : Place → Fin 256) (s : Src) :
    streamsOf x s.1 s.2.val = ext (x ∘ fun j : Fin s.1.len => (⟨s.1, s.2, j⟩ : Place)) := by
  funext i
  unfold streamsOf Labels.ext
  by_cases h : i < s.1.len
  · rw [dif_pos ⟨s.2.isLt, h⟩, dif_pos h]; rfl
  · rw [dif_neg fun c => h c.2, dif_neg h]
theorem cost_sum : ∑ s : Src, s.1.cost = 6 := by
  rw [Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  decide
theorem near_record : Near (fun (x : Place → Fin 256) (v : Keygen.KRec G) => Within (streamsOf x) ∧ recordOf d (streamsOf x) = v)
    (6 * Rd.eps) := by
  have g := Gets.pi (ι := Src) (fun s => gets_part (u := fun j : Fin s.1.len => (⟨s.1, s.2, j⟩ : Place))
    (fun _ _ h => by simpa using h) (near_gave d s.1)) fun s s' ne => Set.disjoint_left.2 (by
      rintro _ ⟨j, rfl⟩ ⟨j', h⟩
      obtain ⟨l, k⟩ := s; obtain ⟨l', k'⟩ := s'
      obtain ⟨rfl, h⟩ := Sigma.mk.inj h
      exact ne (congrArg (Sigma.mk _) (Prod.mk.inj (eq_of_heq h)).1.symm))
  refine (near_pull g.near push_unpack).mono (fun x v r => ?_) le_rfl
    (by rw [← sum_mul, ← Nat.cast_sum, cost_sum]; rfl)
  replace r : ∀ s : Src, Gave d s.1 (streamsOf x s.1 s.2.val) (unpack v s) := fun s => streamsOf_eq x s ▸ r s
  refine ⟨⟨(r ⟨.digit, Labels.only⟩).1, (r ⟨.dealt, Labels.only⟩).1, (r ⟨.piece, Labels.only⟩).1, fun p hp => (r ⟨.proof, ⟨p, hp⟩⟩).1⟩, ?_⟩
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11⟩ := v
  unfold recordOf
  congr 1
  exacts [(r ⟨.pair, Labels.only⟩).symm, (r ⟨.digit, Labels.only⟩).2.symm, (r ⟨.dealt, Labels.only⟩).2.symm,
    (r ⟨.piece, Labels.only⟩).2.symm, (r ⟨.rho, Labels.only⟩).symm, funext fun p => (r ⟨.proof, p⟩).2.symm,
    funext fun p => (r ⟨.salt, p⟩).symm, (r ⟨.held, Labels.only⟩).symm, funext fun p => (r ⟨.opening, p⟩).symm,
    funext fun p => (r ⟨.echo, p⟩).symm, (r ⟨.pieceSalt, Labels.only⟩).symm]
instance (x : Keygen.Name) : Nonempty (Places L x) := by
  cases x
  exacts [⟨.inl ⟨.salt, Labels.only, ⟨0, by decide⟩⟩⟩, ⟨⟨.pair, Labels.only, ⟨0, by decide⟩⟩⟩]
theorem near_read (x : Keygen.Name) : Near (fun (b : Places L x → Fin 256) (y : Raw L × Keygen.KRec G) =>
    FitsAt x b ∧ readAt d x b = maskAt x y) (x.isRight.toNat * (6 * Rd.eps)) := by
  rcases x with s | s
  · have p : Push fun b : Places L (.inl s) → Fin 256 => ((fun u => b (.inl u), fun i j t => b (.inr (i, j, t))) : Raw L) :=
      push_equiv ⟨fun b => (fun u => b (.inl u), fun i j t => b (.inr (i, j, t))),
        fun y => Sum.elim y.1 fun z => y.2 z.1 z.2.1 z.2.2, fun b => funext fun u => by rcases u with u | ⟨i, j, t⟩ <;> rfl, fun _ => rfl⟩
    exact (near_pull p.near push_fst).mono (fun b y r => ⟨trivial, Prod.ext r.symm rfl⟩) le_rfl (by simp)
  · exact (near_pull (near_record d) push_snd).mono (fun b y r => ⟨r.1, Prod.ext rfl r.2⟩) le_rfl (by simp)
end Nunatak.Whole.Kmac
