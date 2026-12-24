import LargeRobust.Statement.Wire.Translator
import LargeRobust.Witness.Rows
import OutsideTables.Witness.Wins
import SeedEngine.Proof.CheckVerdict
import SeedEngine.Proof.SharingTools
import SeedEngine.Proof.Pads

/-! # On messages: the premises are met, the game can be won and lost, and the sums show the true values

The win is that of a forger who sends no message. Runs on messages are in Lift. -/
noncomputable section
namespace LargeRobust.Witness
open Common Common.KeyOnly SeedEngine Finset Function Classical LargeRobust.Wire
open scoped Polynomial
open LargeTables (Profile)
open LargeFew.Witness (exists_galois field_points card_field card_first)
open MoulinCores.Wire.Witness.Wins (rob one_call)
open MoulinTables (KeyTest)
open MoulinTables.Witness (shownKey pr_zero)
open OutsideTables.Witness (pr_game heavy heavy_refused)

/-- **The premises on messages hold** at the sizes of rows, with a field of 2^256 elements and bundles of 4 on points and slots that differ. -/
theorem wire_rows : ∀ s ∈ sizes, ∃ (W : Wires (row s)) (_ : Fintype W.E) (R : Rings W), Fintype.card W.E = 2 ^ 256 ∧ R.κz = 4 ∧
    Injective (Sum.elim R.slotsQ R.ptsQ.x) ∧ ∀ C C' : Finset (row s).Party, C ⊆ C' → #C' = s.f → Bounded W C C' := by
  intro s hs
  obtain ⟨W, -, -, -, h⟩ := rows s hs
  have b : s.N ≤ 200 := by
    simp only [sizes, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  let _ := Fintype.ofFinite (GaloisField 2 256)
  have cK := card_field (n := 256) (by norm_num)
  obtain ⟨y, hy⟩ := field_points (Option (row s).Party) (GaloisField 2 256) (by
    rw [cK]; simp only [Fintype.card_option, Fintype.card_fin]; exact (show s.N + 1 ≤ 2 ^ 8 by omega).trans (Nat.pow_le_pow_right two_pos (by norm_num)))
  obtain ⟨z, hz⟩ := field_points (Fin 4 ⊕ (row s).Party) Fq (by rw [ZMod.card]; simp only [Fintype.card_sum, Fintype.card_fin, Common.q]; omega)
  have enc : ZMod (2 ^ 256) ≃ GaloisField 2 256 := Fintype.equivOfCardEq (by rw [cK, ZMod.card])
  refine ⟨⟨W.F, W.pts, W.slot, W.tr, W.one, GaloisField 2 256, ⟨fun j => y (some j), fun _ _ e => hy _ _ (by simpa using e)⟩, y none⟩, Fintype.ofFinite _,
    ⟨enc, ⟨fun j => z (.inr j), fun _ _ e => hz _ _ (by simpa using e)⟩, 4, fun i => z (.inl i)⟩, cK, rfl, ?_,
    fun C C' a e => let k := h C C' a e; ⟨⟨k.ok.base, k.ok.single, k.ok.quorum, ⟨k.ok.slot.1, fun _ => hy _ _ nofun⟩, k.ok.one⟩, a, e⟩⟩
  intro u v e
  by_contra ne
  have := hz u v ne
  rw [show z u = z v by rcases u with u | u <;> rcases v with v | v <;> exact e, sub_self] at this
  exact not_isUnit_zero this

variable {p : Profile} {W : Wires p} [Fintype W.E] (R : Rings W) {α : Type} (C C' : Finset p.Party) (Q : ℕ)
/-- A forger with no bound on its work asks for the key, finds a short key for t and signs the empty message. -/
def thiefOnMessages : Player W (Bytes × Sig) := call (R := Two (fun _ => Out) Move.Reply) (.inr (.call .key)) >>= fun r =>
  (rob r).via fun z => call (R := Two (fun _ => Out) Move.Reply) (.inl z)
theorem winnableOnMessages : Pr (Wire.game R C C' Q thiefOnMessages) = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal ∧ 0.66 ≤ Pr (Wire.game R C C' Q thiefOnMessages) := by
  refine pr_game (Prog.Same.right _ fun key => ?_)
  have e : (move (R := R) C C' Q key (.call .key) {}).Same (pure (shownKey key, { book := { key := shownKey key, keyed := True } })) := by
    rw [move, if_pos (show Wire.Plain (W := W) .key from trivial), Desk.booked, id, Book.step, if_neg not_false, serve_map, vault, serve_call]
    simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    refine (Prog.Same.left (.of_eq (congrArg sample (PMF.pure_map ..))) _).trans ((Prog.Same.sample_pure _ _).trans (.of_eq ?_))
    simp only [ite_self]; rfl
  refine ((one_call (A := Move.Reply (W := W)) (σ := Desk W) Table.law
    (h := fun | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => move C C' Q key x s)
    (fun _ _ => rfl) e rob).left _).trans (.of_eq ?_)
  rw [bind_map_left]; rfl
theorem losableOnMessages (A : Player W α) (msg : Bytes) : Pr (Wire.game R C C' Q ((fun _ => (msg, heavy)) <$> A)) = 0 :=
  pr_zero fun H a ha => by
    obtain ⟨key, -, ha⟩ := (Threshold.Witness.mem_support_fixed_bind H).1 ha
    obtain ⟨r, hr, ha⟩ := (Threshold.Witness.mem_support_fixed_bind H).1 ha
    rw [aside, serve_map, serve_map, Functor.map_map, Threshold.Witness.fixed_map, PMF.mem_support_map_iff] at hr
    obtain ⟨y, -, rfl⟩ := hr
    exact heavy_refused H _ _ a ha

variable {C C'}
/-- What the sum for the owner l shows, beside its key. -/
def shows (u : Use) (v : View W) (x : Values W) (l : p.Party) : W.E := match u with
  | .list => x.coin | .number => blindOf x.blind v.list.signers l * (x.coin - (v.toss.map R.enc).getD 0)
  | .release => blindOf x.blind v.list.signers l * (1 - if x.bit then 1 else 0) | .refusal => x.refusal * if x.bit then 1 else 0
/-- **The padded terms of the honest signers and the bare terms of the others sum to the values in shows,** with the key of the owner in steps 2 and 3. For
steps 1 to 3 these are the sums in the proof of Lemma 2 of proofs/frazil-large.md. -/
theorem sums_show (ok : Bounded W C C') (u : Use) (v : View W) (hS : #v.list.signers = p.T) (N : Names W) (x : Values W) (k : p.Party → W.E)
    (π : Sym2 p.Party → p.Party → W.E) {l : p.Party} (hl : l ∈ u.owners v.list.signers) :
    ∑ j ∈ v.list.signers \ C, padded C u v π (term R u v (points R C' N v x j) (k j) j) j l + ∑ j ∈ v.list.signers ∩ C, term R u v (points R C' N v x j) (k j) j l =
      shows R u v x l + if u = .number ∨ u = .release then k l else 0 := by
  have mem : l ∈ v.list.signers := by cases u <;> first | exact hl | exact (mem_filter.1 hl).1
  have big : p.f + p.f < #v.list.signers := by have := ok.ok.quorum; omega
  have fill (a : W.E) (y) : W.ptsE.Shares W.slotE v.list.signers p.f (W.ptsE.fill W.slotE C' a y) a := ok.card ▸ Points.shares_fill ok.ok.slot.2 _ C' a y
  have const (a : W.E) : W.ptsE.Shares W.slotE v.list.signers p.f (fun _ => a) a := ⟨.C a, by simp, by simp, by simp⟩
  have sub {y y' : p.Party → W.E} {a a'} (h : W.ptsE.Shares W.slotE v.list.signers p.f y a) (h' : W.ptsE.Shares W.slotE v.list.signers p.f y' a') :
      W.ptsE.Shares W.slotE v.list.signers p.f (fun j => y j - y' j) (a - a') := by
    obtain ⟨g, d, e, z⟩ := h; obtain ⟨g', d', e', z'⟩ := h'
    exact ⟨g - g', (Polynomial.natDegree_sub_le ..).trans (max_le d d'), by simp [e, e'], fun j hj => by simp [z j hj, z' j hj]⟩
  have blind : W.ptsE.Shares W.slotE v.list.signers p.f (fun j => blindOf (points R C' N v x j).blind v.list.signers l) (blindOf x.blind v.list.signers l) := by
    choose g d e z using fun i => fill (x.blind i) fun j => (N.of (.attempt v.attempt)).blind j i
    refine ⟨∑ i : Fin p.T with i.val = #{l' ∈ v.list.signers | l' < l}, g i, Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => d i, ?_, fun j hj => ?_⟩
    · simp only [Polynomial.eval_finset_sum, e, blindOf]
    · simp only [Polynomial.eval_finset_sum, z _ j hj, blindOf, Wire.points]
  simp only [padded, if_pos hl, sum_add_distrib, Proof.Pad.sum_signed _ fun z => π z l, add_zero]
  rw [add_comm, sum_inter_add_sum_sdiff]
  simp only [term, if_pos hl, sum_add_distrib]
  congr 1
  · cases u
    · simpa only [mul_one, shows, Wire.points] using Proof.Check.sum_weight_mul W.ptsE big (fill x.coin _) (const 1)
    · exact Proof.Check.sum_weight_mul W.ptsE big blind (sub (fill x.coin _) (const _))
    · exact Proof.Check.sum_weight_mul W.ptsE big blind (sub (const 1) (fill _ _))
    · exact Proof.Check.sum_weight_mul W.ptsE big (fill x.refusal _) (fill _ _)
  · by_cases c : u = .number ∨ u = .release <;> simp [c, mem]

/-- **The blinds are needed.** With a zero blind the sum for an honest owner shows its key, also on a false coin and at a refusal. With one blind for all owners the sums for
an honest owner l and for an owner l' whose key is known show the key of l. -/
theorem blinds_needed (u : Use) (hu : u = .number ∨ u = .release) (v : View W) (x : Values W) (l l' : p.Party) (k k' : W.E) :
    (blindOf x.blind v.list.signers l = 0 → shows R u v x l + k = k) ∧
    (blindOf x.blind v.list.signers l = blindOf x.blind v.list.signers l' → (shows R u v x l + k) - (shows R u v x l' + k') + k' = k) := by
  rcases hu with rfl | rfl <;> exact ⟨fun e => by simp [shows, e], fun e => by simp only [shows, e]; ring⟩
variable (C C')
omit [Fintype W.E] in
/-- With slots apart from the points, the points of a bundle lie on a polynomial of degree f + κ_z - 1 whose slots hold the response. -/
theorem bundles_open (h : ∀ a b : Fin R.κz ⊕ p.Party, a ≠ b → IsUnit (Sum.elim R.slotsQ R.ptsQ.x a - Sum.elim R.slotsQ R.ptsQ.x b)) (Z : Vec 5 Fq) (y : p.Party → Vec 5 Fq)
    (i : Fin (5 * 256)) (hi : R.κz ∣ i.val) : ∃ g : Polynomial Fq, g.natDegree ≤ R.κz + #C' - 1 ∧ (∀ j, g.eval (R.ptsQ.x j) = bundled R C' Z y j i) ∧
      ∀ (ς : Fin R.κz) (l : Fin (5 * 256)), l.val = i.val + ς.val → g.eval (R.slotsQ ς) = Z l := by
  refine ⟨Interp.through (Sum.elim R.slotsQ R.ptsQ.x) (univ.disjSum C') (Sum.elim (fun ς => ∑ l : Fin (5 * 256) with l.val = i.val + ς.val, Z l) (y · i)), ?_, fun j => ?_, fun ς l e => ?_⟩
  · simpa using Interp.natDegree_through (Sum.elim R.slotsQ R.ptsQ.x) (univ.disjSum C') _
  · rw [Interp.eval_through, bundled, if_pos hi, lagrange]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_comm]
    exact congrArg _ (prod_congr (by ext; simp) fun _ _ => rfl)
  · have := Interp.eval_through_node (Sum.elim R.slotsQ R.ptsQ.x) (univ.disjSum C') (fun a _ b _ => h a b)
      (Sum.elim (fun ς => ∑ l : Fin (5 * 256) with l.val = i.val + ς.val, Z l) (y · i)) (j := .inl ς) (by simp)
    refine this.trans ?_
    rw [Sum.elim_inl]
    exact sum_eq_single l (fun b hb ne => (ne (Fin.ext ((mem_filter.1 hb).2.trans e.symm))).elim) fun h' => (h' (mem_filter.2 ⟨mem_univ _, e⟩)).elim
/-- On messages, Release goes on at the own key and a true point, whatever the records hold, and stops at any other key. -/
theorem release_goes (key : Key) (D : Desk W) (j : p.Party) (n : MoulinTables.Name) (P : W.F[X]) (k : W.E) (v : View W) (c) (pk : Public)
    (a : D.book.key = some pk) (b : D.book.lists j n = some v) (hc : v.chal = some c) (hp : v.poly = none) (hh : D.book.Holds j v) (hd : P.natDegree ≤ p.f)
    (hon : P.eval (W.pts.x j) = W.pts.fill W.slot C' (D.vault.value key v.attempt v.kit c) ((D.names.later (v.attempt, v.kit, some c)).getD {}).number j) :
    move (R := R) C C' Q key (.release j n P k) D = look (.key v j) >>= fun k' => if k = k' then
      let D' : Desk W := { D with book := D.book.send j { v with poly := some P } }
      (fun y => (some y, D')) <$> sending C C' key j n D' else pure (none, D) := by
  rw [move, b, Option.elim_some, if_pos ⟨by simp [hc], hp, hh⟩]
  congr 1
  funext k'
  split_ifs with e
  · have s : Book.step C C' Q (.release j n P) { D.book with opened := Set.univ } =
        (fun ok => if ok then (some {}, ({ D.book with opened := Set.univ } : Book W).send j { v with poly := some P }) else (none, { D.book with opened := Set.univ })) <$>
          vault (.onP j v.attempt v.kit c C' P) := by
      simp only [Book.step, a, Book.act, b, Option.elim_some, hc]
      rw [if_pos ⟨hp, hh, .inl trivial⟩, Book.meets, if_pos hd]
    rw [Desk.booked, s, serve_map, vault, serve_call]
    simp only [map_pure, pure_bind, onward, hon, if_true, Option.isSome_some, Finset.notMem_empty, if_false]
    rfl
  · rfl

end LargeRobust.Witness
