import Refine.GlazeLasting.Proof.Relation.Text
import Refine.GlazeLasting.Proof.Complete
import Refine.GlazeJoined.Witness.Verdicts
/-! # Both provers of the merged block give proofs -/
noncomputable section
namespace Refine.GlazeLasting.Witness.Proving
open Merged GlazeJoined Glaze Finset GlazeLasting.Prover
set_option maxRecDepth 100000

/-- The rotation 0, and a statement at the numbers of row 211 with the challenge 0. -/
def rot0 : List ℤ := List.replicate (257 * 257) 0
theorem rot_len : rot0.length = 257 * 257 := by rw [rot0, List.length_replicate]
theorem rot_get (i : ℕ) : rot0[i]! = 0 := by
  rw [rot0, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
attribute [local irreducible] rot0
def s0 (C r : ℤ) : Merged.Input := ⟨[], [], 0, ⟨38, 320, 44069, C, 1577000000, 1092631⟩, Vector.replicate 256 0, rot0, (0, 0), 0,
  ((C - r * (38 * 0 + 320 * r) : ℤ) : F), 0⟩
def b0 : Merged.Block := ⟨[], [], List.replicate 128 0⟩
def x0 : Merged.Leaf := ⟨4101 :: List.replicate 256 0, (0, 0), 0, 0⟩
theorem formed (C r : ℤ) (h : |C| < 2 ^ 40) : (s0 C r).Formed := by
  have k : (0 : ℕ) < 32 ∧ (0 : ℤ) < 38 ∧ (38 : ℤ) < 2 ^ 7 ∧ (0 : ℤ) ≤ 320 ∧ (320 : ℤ) < 2 ^ 11 ∧ (0 : ℤ) < 44069 ∧ (44069 : ℤ) ≤ 45200 ∧ (0 : ℤ) < 1577000000 ∧ (1577000000 : ℤ) < 2 ^ 32 ∧ (0 : ℤ) < 1092631 ∧ (1092631 : ℤ) ≤ 1120700 := by decide
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := k
  refine ⟨rot_len, k0, k0, k1, k2, k3, k4, k5, k6, h, k7, k8, k9, k10, fun x hx => ?_⟩
  obtain rfl := (Vector.mem_replicate.1 hx).2
  decide
theorem kc (C r) : kcT b0 (s0 C r) = List.replicate 256 0 := by
  have : Refine.Mldsa.intProduct (adjoined b0.kappa) (Vector.replicate 256 0) = Vector.replicate 256 0 := by
    apply Vector.ext; intro k hk; simp [Refine.Mldsa.intProduct]
  show (Refine.Mldsa.intProduct (adjoined b0.kappa) (Vector.replicate 256 0)).toList = _
  rw [this, Vector.toList_replicate]
theorem f0 (C r) : fT (s0 C r) x0 = List.replicate 257 0 := by
  show (List.range 257).map (fun t => ∑ i ∈ range 257, rot0[257 * t + i]! * x0.a[i]!) = _
  simp only [rot_get, zero_mul, sum_const_zero, List.map_const', List.length_range]
theorem room (C r) : roomT b0 (s0 C r) = 44069 ^ 2 := by rw [roomT, kc]; show (44069 : ℤ) ^ 2 - _ = _; decide +kernel
theorem inn (C r) : innerT b0 (s0 C r) x0 = 0 := by rw [innerT, kc, f0, room]; decide +kernel
theorem n1 (C r) : n1T b0 (s0 C r) x0 = 0 := by rw [n1T, inn]; decide +kernel
theorem slack (C r) : slackT b0 (s0 C r) x0 r = 0 := by
  rw [slackT, n1]; show (((C - r * (38 * 0 + 320 * r) : ℤ) : F) - 0 - ((C - r * (38 * 0 + 320 * r) : ℤ) : F)).valMinAbs = 0
  rw [sub_zero, sub_self, ZMod.valMinAbs_zero]
theorem shell (C r) : shellT (s0 C r) x0 = 0 := by show (if (0 + 0) % 32 = 31 then _ else (0 + 0) % 32) = 0; rfl
theorem lo : low[0]! = 9725 ∧ high[0]! = 15066 := by
  unfold low high glaze.tables.LOW glaze.tables.HIGH; decide +kernel
theorem some_witness (C : ℤ) : (witness b0 (s0 C 9725) x0 9725).isSome := by
  rw [witness_eq, if_pos]; rfl
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide +kernel, by unfold InRange; decide +kernel⟩, fun m hm h1 => ?_, fun j => by simp [x0, s0]⟩
  rw [partT, if_neg h1, valsT, slack, n1, inn, room, shell, lo.1, lo.2]
  show (split (Refine.GlazeJoined.Prover.reachOf 1092631 1577000000 m) _ ([4101 ^ 2 - Refine.Glaze.sq x0.a, 0, _, _, _, _, 0 + 1092631, _, 0 + 1577000000])[m]!).2 = 0
  revert m; decide +kernel

open Rust Common
open Refine.Mldsa (read)
open Refine.Glaze.Argument (Reads many many_of matrix_zero sample sample_of)
open Refine.GlazeJoined.Witness (pointFlow)
def fl : Flow := fun j => if j % 48 = 23 then 127 else 0
def H1 : Hash := fun l x => if l = "glaze-lasting/trials" then fl else Refine.GlazeJoined.Witness.plain l x
theorem H1_zero (l x) (h0 : l ≠ "glaze-lasting/trials") (h1 : l ≠ "glaze-joined/points") (h2 : l ≠ "glaze-joined/positions") : H1 l x = 0 := by
  rw [H1, if_neg h0, Refine.GlazeJoined.Witness.plain, if_neg h1, if_neg h2]
theorem per (k a n : ℕ) : read fl (48 * k + a) n = read fl a n := by
  unfold Mldsa.read; congr 1; funext j; simp only [fl, add_assoc, Nat.mul_add_mod]
def Tot {α : Type} (p : Reads α) : Prop := ∀ i, ∃ y, p i = some y
theorem tot_sample : Tot (sample 0) := fun i => ⟨_, sample_of 0 i 0 (by simp [Mldsa.read, number, Nat.ofDigits]) (by decide)⟩
theorem tot_many {α : Type} {p : Reads α} (n : ℕ) (h : Tot p) : Tot (many n p) := fun i => by
  induction n with
  | zero => exact ⟨_, rfl⟩
  | succ n ih =>
    obtain ⟨⟨xs, j⟩, e⟩ := ih
    obtain ⟨⟨x, k⟩, e'⟩ := h j
    exact ⟨_, by unfold many at e ⊢; simp only [draws, e, e', bind, Option.bind_some, pure]; rfl⟩
theorem tot_bind {α β : Type} {p : Reads α} {q : α → Reads β} (h : Tot p) (g : ∀ a, Tot (q a)) : Tot (p >>= q) := fun i => by
  obtain ⟨⟨a, j⟩, e⟩ := h i
  obtain ⟨y, e'⟩ := g a j
  exact ⟨y, by simp only [bind, StateT.bind, e, Option.bind_some, e']⟩
theorem tot_pure {α : Type} (a : α) : Tot (pure a : Reads α) := fun _ => ⟨_, rfl⟩
theorem tot_map {α β : Type} {p : Reads α} (f : α → β) (h : Tot p) : Tot (f <$> p) := by
  rw [← bind_pure_comp]; exact tot_bind h fun _ => tot_pure _
theorem tot_mapM {α β : Type} (l : List α) {f : α → Reads β} (h : ∀ a, Tot (f a)) : Tot (l.mapM f) := by
  induction l with
  | nil => exact tot_pure _
  | cons a l ih => rw [List.mapM_cons]; exact tot_bind (h a) fun _ => tot_bind ih fun _ => tot_pure _
theorem sealed_any {W L} (S : Argue.Sizes W L) : ∃ y, Merged.sealed H1 S b0 = some y := by
  have c : coins H1 b0.context b0.seed = 0 := H1_zero _ _ (by decide) (by decide) (by decide)
  obtain ⟨⟨x, i⟩, e1⟩ := tot_many 467 tot_sample 27
  obtain ⟨⟨sp, j⟩, e2⟩ := tot_many (W * S.rows - 2096) tot_sample i
  obtain ⟨v, ev⟩ : ∃ v, Merged.masks H1 S b0 = some (v, j) := ⟨_, by simp only [Merged.masks, c, e1, e2, bind, Option.bind_some, pure]; rfl⟩
  have t : Tot (Argue.sealing S (byPlace W v) 0) := by
    unfold Argue.sealing
    exact tot_bind (tot_many _ tot_sample) fun _ => tot_bind (tot_mapM _ fun _ => tot_map _ (tot_many _ tot_sample)) fun _ =>
      tot_bind (tot_many _ (tot_map _ (tot_many _ tot_sample))) fun _ => tot_bind (tot_many _ (tot_many _ (tot_many _ tot_sample))) fun _ =>
      tot_bind (tot_many _ (tot_many _ tot_sample)) fun _ => tot_bind (tot_many _ (tot_many _ tot_sample)) fun _ => tot_pure _
  obtain ⟨y, e3⟩ := t j
  exact ⟨_, by simp only [Merged.sealed, ev, c, e3, bind, Option.bind_some, pure]; rfl⟩
theorem sealed_some : ∃ y, Merged.sealed H1 Argue.tossed b0 = some y := sealed_any _
def k1 (b : Bytes) : Option ℤ :=
  let x := number b % 2 ^ 191
  let z := roundedUp (Normal.invert glaze.tables.NORMAL (x + 1)) 32
  if x < 2 ^ 96 then none else some (if number b < 2 ^ 191 then z else -z)
def k2 (c : ℤ) (b : Bytes) : Option ℤ :=
  let r := c - roundedUp c 64 * 2 ^ 64
  let place := (List.range 449).countP (Normal.mass · ≤ Normal.wide b)
  let y : ℤ := place - 224
  let keep := Normal.chebyshev (ints glaze.tables.KEEP.val) ((2 * y * r - rounded (r * r) 64) * 2 ^ 40) / 2 ^ 48
  if place < 449 ∧ (number (b.drop 16) : ℤ) < keep then some (roundedUp c 64 + y) else none
def z0 : ℤ := (k1 (read fl 0 24)).getD 0
def c0 : ℤ := rounded (Nat.sqrt ((sigma ^ 2 - 256).toNat * 2 ^ 192) * z0) 112
def y0 : ℤ := (k2 c0 (read fl 24 24)).getD 0
theorem e1 : k1 (read fl 0 24) = some z0 := by decide +kernel
theorem e2 : k2 c0 (read fl 24 24) = some y0 := by decide +kernel
theorem entry0 (k : ℕ) : maskEntry fl (0 + 48 * k) = some (y0, 0 + 48 * (k + 1)) := by
  have a : Normal.standard fl (0 + 48 * k) = some (z0, 0 + 48 * k + 24) :=
    firstKept_first (keep := k1) (by rw [add_comm, per]; exact e1)
  have b : Normal.round c0 fl (0 + 48 * k + 24) = some (y0, 0 + 48 * k + 24 + 24) :=
    firstKept_first (keep := k2 c0) (by rw [zero_add, per]; exact e2)
  simp only [maskEntry, a, bind, Option.bind_some]
  exact b
theorem fold0 (j : ℕ) (l : List ℕ) (x : List ℤ) (hx : ∀ v ∈ x, v = 0) :
    ∃ y, l.foldlM (fun (p : List ℤ × ℕ) _ => some (p.1 ++ [0], p.2)) (x, j) = some (y, j) ∧ ∀ v ∈ y, v = 0 := by
  induction l generalizing x with
  | nil => exact ⟨_, rfl, hx⟩
  | cons i l ih => exact ih _ (by simpa [or_imp] using hx)
theorem test1 (T) : ∃ G, Merged.testMatrix H1 T = some G ∧ ∀ i : ℕ, G[i]! = 0 := by
  have row : ∀ a, ∃ x, matrixRow 0 a = some (x, a + 1028) ∧ ∀ v ∈ x, v = 0 := fun a => by
    have z : ∀ i, number (read 0 i 4) = 0 := fun _ => by simp [Mldsa.read, number, Nat.ofDigits]
    have s : ((sizes.take 190).countP (· ≤ 0) : ℕ) = 0 := by decide +kernel
    simp only [matrixRow, z, Nat.zero_div, Nat.ofNat_pos, if_true, Option.elim_some, Option.map_some, s, Nat.cast_zero, mul_zero]
    exact fold0 _ _ _ (by simp)
  choose x hx h0 using row
  rw [Merged.testMatrix, Glaze.Argument.challenges, H1_zero _ _ (by decide) (by decide) (by decide),
    many_of _ 1028 (fun i => x (0 + 1028 * i)) _ 0 fun i _ => by rw [hx, mul_add, mul_one, add_assoc]]
  refine ⟨_, rfl, fun i => ?_⟩
  rw [List.getElem!_eq_getElem?_getD]
  cases e : (List.flatten _)[i]? with
  | none => rfl
  | some v =>
    obtain ⟨l, hl, hv⟩ := List.mem_flatten.1 (List.mem_of_getElem? e)
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hl
    exact h0 _ _ hv
set_option maxHeartbeats 1600000 in theorem kept : Keeps narrow ((List.range 70).map fun _ => y0) ((List.range 70).map fun j => ((List.range 70).map fun _ => y0)[j]!) fl (0 + 48 * 70) := by
  unfold Keeps
  refine ⟨fun j hj => ?_, ?_, ?_, ?_⟩
  · revert j; decide +kernel
  all_goals decide +kernel
theorem trial1 (T mask a) : ∃ y, Merged.trials H1 T mask a fl 4096 0 = some (some y) := by
  have m := many_of (maskEntry fl) 48 (fun _ => y0) 70 0 fun i _ => entry0 i
  obtain ⟨G, hG, g0⟩ := test1 (withMask T ((List.range 70).map fun j => (((((List.range 70).map fun _ => y0)[j]! : ℤ)) : F) - mask.getD (268 + j) 0))
  rw [show 4096 = 4095 + 1 from rfl, Merged.trials]
  simp only [m, bind, Option.bind_some, hG, g0, zero_mul, sum_const_zero, add_zero, kept, if_true, pure]
  exact ⟨_, rfl⟩
/-- Under chosen streams the tossed prover gives a first part, at the numbers of row 211, on each cap of the due length and each choice of coefficients. -/
theorem fixes (C : ℤ) (hC : |C| < 2 ^ 40) (cap : Bytes) (hc : cap.length = 2 ^ (13 - 5) * 48) (γ fresh) :
    ∃ y, fix H1 b0 (s0 C 9725) cap γ x0 9725 fresh = some (.ok y) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (some_witness C)
  obtain ⟨⟨mask, y⟩, hs⟩ := sealed_some
  have st : ∀ p, stream H1 "glaze-lasting/trials" p = fl := fun _ => by rw [stream, H1, if_pos rfl]
  have mix : ∀ s G m, ∃ g, Merged.combined H1 Argue.tossed s G m = some g := fun s G m => by
    rw [Merged.combined, Argue.combinations, Glaze.Argument.challenges, H1_zero _ _ (by decide) (by decide) (by decide), matrix_zero]; exact ⟨_, rfl⟩
  choose g hg using mix
  choose t ht using trial1
  obtain ⟨r, hr⟩ : ∃ r, begun H1 Argue.tossed b0 (fun y => some (Argue.under H1 Argue.tossed y cap γ)) (s0 C 9725) cap x0 9725 fresh = some (.ok r) := by
    rw [begun, if_neg (by rw [not_or, not_or]; exact ⟨not_not.2 (formed C _ hC), not_not.2 rfl, not_not.2 hc⟩), hw]
    simp only [hs, bind, Option.bind_some, st, ht, hg, pure]
    exact ⟨_, rfl⟩
  obtain ⟨c, m, gg⟩ := r
  have c1 : ∀ T n, counted H1 label T "glaze-joined/points" n = pointFlow := fun _ _ => by
    rw [counted, H1, if_neg (by decide), Refine.GlazeJoined.Witness.plain, if_pos rfl]
  have w1 : Works pointFlow 8 := by unfold Works; decide
  have ls : ∀ T, ∃ n, least H1 label T "glaze-joined/points" 8 = some n := fun T => by
    unfold least leastOf
    exact ⟨_, dif_pos ⟨0, by norm_num, by beta_reduce; rw [c1]; exact w1⟩⟩
  choose n hn using ls
  obtain ⟨e, he⟩ : ∃ e, Argue.points Argue.tossed pointFlow = some e := GlazeJoined.Witness.points_drawn ⟨48, 81, 3, 5, 5, 11, 12⟩ (by decide)
  rw [Merged.fix, hr]
  simp only [bind, Option.bind_some, Argue.front, hn, c1, he, Option.map_some, Option.elim_some]
  exact ⟨_, rfl⟩
/-- The root of that block is made, with a cap of the due length, and so are its digest and its leaves: the premises of TossedCompletes are met together. -/
theorem met (C : ℤ) (hC : |C| < 2 ^ 40) (γ fresh) : ∃ root cap d l y, rootBlock H1 b0 = some (root, cap) ∧ digestUnder H1 b0 root γ = some d ∧
    Merged.leaves H1 Argue.tossed b0 0 [x0] = some l ∧ x0.a.length = 257 ∧ (s0 C 9725).attempt = 0 + 0 ∧
    Merged.fix H1 b0 (s0 C 9725) cap γ x0 9725 fresh = some (.ok y) := by
  obtain ⟨⟨mask, y⟩, hs⟩ := sealed_some
  have hm : ∃ v, Merged.masks H1 Argue.tossed b0 = some v := by
    cases e : Merged.masks H1 Argue.tossed b0 with
    | none => simp [Merged.sealed, e] at hs
    | some v => exact ⟨v, rfl⟩
  obtain ⟨v, hv⟩ := hm
  have len : (Argue.capOf H1 Argue.tossed b0.context y).length = 2 ^ (13 - 5) * 48 := by
    have : ∀ i, (Argue.grown H1 Argue.tossed (y.leaf H1 Argue.tossed b0.context) 5 i).length = 48 := fun i => by
      rw [Argue.grown, Argue.treeNode, short, Mldsa.read, List.length_ofFn]; rfl
    rw [Argue.capOf, List.length_flatMap]
    simp only [this, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
  obtain ⟨p, hp⟩ := fixes C hC _ len γ fresh
  exact ⟨_, _, _, _, p, by rw [rootBlock, hs]; rfl, by rw [digestUnder, hs]; rfl, by rw [Merged.leaves, hv]; rfl, by decide +kernel, rfl, hp⟩
/-- With TossedCompletes: the honest two parts are accepted. -/
theorem honest (C : ℤ) (hC : |C| < 2 ^ 40) (γ fresh P) (hP : Relation.Rising P) : ∃ root cap y o, rootBlock H1 b0 = some (root, cap) ∧
    Merged.fix H1 b0 (s0 C 9725) cap γ x0 9725 fresh = some (.ok y) ∧ verifyTossed H1 (s0 C 9725) root γ P (y.opened H1 P) = some (some o) := by
  obtain ⟨root, cap, d, l, y, a, b, c, e, f, g⟩ := met C hC γ fresh
  exact ⟨root, cap, y, _, a, g, Relation.complete.2 H1 b0 _ root cap γ d 0 [x0] l 0 9725 fresh y P a b c (by decide) e f g hP⟩
/-- The plain prover gives a proof on the cap of its block, and the verifier accepts it. -/
theorem plainly (C : ℤ) (hC : |C| < 2 ^ 40) (fresh) : ∃ d cap π o, Merged.commitBlock H1 b0 = some (d, cap) ∧ Merged.prove H1 b0 (s0 C 9725) cap x0 9725 fresh = some (.ok π) ∧
    Merged.verify H1 (s0 C 9725) π = some (some o) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (some_witness C)
  obtain ⟨⟨mask, y⟩, hs⟩ := sealed_any Argue.plain
  obtain ⟨v, hv⟩ : ∃ v, Merged.masks H1 Argue.plain b0 = some v := by
    cases e : Merged.masks H1 Argue.plain b0 with
    | none => simp [Merged.sealed, e] at hs
    | some v => exact ⟨v, rfl⟩
  obtain ⟨cap, hcap⟩ : ∃ cap, cap = Argue.capOf H1 Argue.plain b0.context y := ⟨_, rfl⟩
  have len : cap.length = 2 ^ (14 - 5) * 48 := by
    have : ∀ i, (Argue.grown H1 Argue.plain (y.leaf H1 Argue.plain b0.context) 5 i).length = 48 := fun i => by
      rw [Argue.grown, Argue.treeNode, short, Mldsa.read, List.length_ofFn]; rfl
    rw [hcap, Argue.capOf, List.length_flatMap]
    simp only [this, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
  obtain ⟨h, hh⟩ : ∃ h, Argue.onCap H1 Argue.plain b0.context y cap = some h := by
    rw [Argue.onCap, Argue.testChallenge, H1_zero _ _ (by decide) (by decide) (by decide), matrix_zero]; exact ⟨_, rfl⟩
  have hcp : h.cap = cap := by
    rw [Argue.onCap] at hh; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hh; rfl
  have cb : Merged.commitBlock H1 b0 = some (h.digest H1 Argue.plain b0.context, cap) := by
    simp only [Merged.commitBlock, hs, ← hcap, hh, bind, Option.bind_some, pure, hcp]
  have st : ∀ p, stream H1 "glaze-lasting/trials" p = fl := fun _ => by rw [stream, H1, if_pos rfl]
  have mix : ∀ s G m, ∃ g, Merged.combined H1 Argue.plain s G m = some g := fun s G m => by
    rw [Merged.combined, Argue.combinations, Glaze.Argument.challenges, H1_zero _ _ (by decide) (by decide) (by decide), matrix_zero]; exact ⟨_, rfl⟩
  choose g hg using mix
  choose t ht using trial1
  obtain ⟨⟨c, m, gg⟩, hr⟩ : ∃ r, begun H1 Argue.plain b0 (Argue.onCap H1 Argue.plain b0.context · cap) (s0 C 9725) cap x0 9725 fresh = some (.ok r) := by
    rw [begun, if_neg (by rw [not_or, not_or]; exact ⟨not_not.2 (formed C _ hC), not_not.2 rfl, not_not.2 len⟩), hw]
    simp only [hs, hh, bind, Option.bind_some, st, ht, hg, pure]
    exact ⟨_, rfl⟩
  have c1 : ∀ T n, counted H1 Merged.label T "glaze-joined/points" n = pointFlow := fun _ _ => by
    rw [counted, H1, if_neg (by decide), Refine.GlazeJoined.Witness.plain, if_pos rfl]
  have c2 : ∀ T n, counted H1 Merged.label T "glaze-joined/positions" n = GlazeJoined.Witness.placeFlow := fun _ _ => by
    rw [counted, H1, if_neg (by decide), Refine.GlazeJoined.Witness.plain, if_neg (by decide), if_pos rfl]
  have w1 : Works pointFlow 8 := by unfold Works; decide
  have w2 : Works GlazeJoined.Witness.placeFlow 14 := by unfold Works; decide
  have l1 : ∀ T, ∃ n, least H1 Merged.label T "glaze-joined/points" 8 = some n := fun T => by
    unfold least leastOf
    exact ⟨_, dif_pos ⟨0, by norm_num, by beta_reduce; rw [c1]; exact w1⟩⟩
  have l2 : ∀ T, ∃ n, least H1 Merged.label T "glaze-joined/positions" 14 = some n := fun T => by
    unfold least leastOf
    exact ⟨_, dif_pos ⟨0, by norm_num, by beta_reduce; rw [c2]; exact w2⟩⟩
  choose n hn using l1
  choose n' hn' using l2
  obtain ⟨e, he⟩ : ∃ e, Argue.points Argue.plain pointFlow = some e := GlazeJoined.Witness.points_drawn narrow.block (by decide)
  have pl : Argue.positions Argue.plain GlazeJoined.Witness.placeFlow = some (List.range 21) := GlazeJoined.Witness.places_drawn narrow.block (by decide)
  obtain ⟨π, hπ⟩ : ∃ π, Merged.prove H1 b0 (s0 C 9725) cap x0 9725 fresh = some (.ok π) := by
    rw [Merged.prove, hr]
    simp only [bind, Option.bind_some, Argue.finish, Argue.front, hn, hn', c1, c2, he, pl, Option.map_some, Option.elim_some]
    exact ⟨_, rfl⟩
  exact ⟨_, cap, π, _, cb, hπ, Relation.complete.1 H1 b0 _ _ cap 0 [x0] _ 0 9725 fresh π cb (by rw [Merged.leaves, hv]; rfl) (by decide) (by decide +kernel) rfl hπ⟩
end Proving

theorem proved : Relation.Proved := ⟨Proving.H1, Proving.b0, Proving.s0 0 9725, Proving.x0, 9725, rfl, fun fresh =>
  ⟨Proving.plainly 0 (by decide) fresh, fun γ P h => Proving.honest 0 (by decide) γ fresh P h⟩⟩

end Refine.GlazeLasting.Witness
