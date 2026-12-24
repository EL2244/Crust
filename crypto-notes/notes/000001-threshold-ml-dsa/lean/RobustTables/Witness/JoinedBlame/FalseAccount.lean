import RobustTables.Witness.JoinedBlame.Fail

/-! # Blame with joined accounts and the run on messages: a false account has `Δ` other than zero -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit Bench
open Firm.Joint (hand wider Record Matter Board sourcesOf flat Allowed Net Dossier ending noted fails joinedRun)
open RobustTools (Checks Accounting Committing Lies veil only holding)
open RobustTables.Knitting (Fns Hid Records more keysIn boardOf worldOf statedOf recordOf)
open RobustTables.Sworn (Keys)
open Adaptive.Records (Scheme)
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party} {α β : Type}
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {t : J.Streams C} {ε : ℝ} {n : Name}
set_option linter.unusedSectionVars false
namespace Failing
open Clerk
open RobustTables.Witness.Run (message entered blankKnown blankOffer blankGround ownEntry zeroWords Alike)
open RobustTools (Quad Claim)
open RobustTools.Checks (said coin omega depth)
open RobustTools.Proof.Form (said_of_lt)

section Carried
open Groups Groups.Form
variable {H : Checks} {S : Groups.Statement H} {m : H.Talk} {c : H.Rg} {h : H.Hand}
theorem lag_unit {K : Type} [CommRing K] {ν : ℕ → K} (nodes : Nodes ν) {z : K} (far : ¬ SeedEngine.Meets ν z) {b : ℕ} (hb : b ≤ 15) : IsUnit (lag ν b 0 z) :=
  IsUnit.prod_iff.2 fun k hk => by
    have lt : k < 15 := (mem_range.1 (mem_of_mem_erase hk)).trans_le hb
    exact (by_contra fun q => far ⟨k, lt, q⟩ : IsUnit (z - ν k)).mul (isUnit_ringInverse.2 (nodes 0 (by omega) k lt (ne_of_mem_erase hk).symm))
/-- On the parts of honest code, and coins off the nodes, `Δ` is a unit times the weighted sum of the rows. -/
theorem carried (ok : H.Ok) (v : Groups.Valid S) (hl : m.length = depth (spread S) + 2) (hp : ∀ n (hn : n < m.length), m[n].1 c = part S (m.take n) h c)
    (far : ∀ n < (spread S c).blocks.length, ¬ SeedEngine.Meets (H.node c) (coin m c (n + 1))) : ∃ u, IsUnit u ∧
    delta S m c (h c) = u * ((spread S c).all.map fun y => omega m c y.2 * y.1.eval ((spread S c).wires (h c) (part S [] h c))).sum := by
  have := le_depth S c
  have all (n) (hn : n ≤ (spread S c).blocks.length) : ∃ u, IsUnit u ∧ (folded S m c (h c) n).error (len S c n) =
      u * ((spread S c).all.map fun y => omega m c y.2 * y.1.eval ((spread S c).wires (h c) (part S [] h c))).sum := by
    induction n with
    | zero => exact ⟨1, isUnit_one, by rw [first_error v, said_of_lt (by omega), hp 0 (by omega), List.take_zero, one_mul]⟩
    | succ n ih =>
      obtain ⟨-, h1, h8⟩ := blocks_ok v c (n := n) hn
      obtain ⟨u, hu, e⟩ := ih (by omega)
      refine ⟨_, (lag_unit (ok c).2.1 (far n hn) (b := 2 * (spread S c).blocks.getD n 0 - 1) (by omega)).mul hu, ?_⟩
      rw [(len_step v hn).2, folded, SeedEngine.Proof.Check.error_next_true (ok c).2.1 h1 h8, ← (len_step v hn).1, e, mul_assoc]
      intro k hk
      rw [said_of_lt (by omega), hp _ (by omega), part_level h (by simp; omega) hn (mem_Ico.1 hk).1 (by have := (mem_Ico.1 hk).2; omega), folded_take _ n.lt_succ_self, Fintype.sum_unique]
      exact add_sub_cancel ..
  obtain ⟨u, hu, e⟩ := all _ le_rfl
  refine ⟨u, hu, ?_⟩
  rw [delta_eq, e]
  split_ifs with q
  · exact add_zero _
  · rw [said_of_lt (by omega), hp _ (by omega), part_last h (by simp; omega) q, folded_take _ (by omega), sub_self, mul_zero, add_zero]
theorem part_congr {h' : H.Hand} (e : h c = h' c) : part S m h c = part S m h' c := by unfold Groups.part; rw [e]
end Carried

/-- Two entries give the same rows but for the constant of the last one. -/
theorem last_row (θ : Name → List J.Bundle) (j : p.Party) (u : J.R.Sight) (l) (e e' : J.R.Λ) :
    let S := flat C (joinedRun θ n j ⟨u, l, some e⟩) .word; let S' := flat C (joinedRun θ n j ⟨u, l, some e'⟩) .word
    S.inner = S'.inner ∧ ∃ A q q', S.all = (A ++ [q]).zipIdx ∧ S'.all = (A ++ [q']).zipIdx ∧ ∀ v, q.eval v = q'.eval v + (J.ι e' - J.ι e) := by
  intro S S'
  have one : (Joint.onTally n j u e).1 = (Joint.onTally n j u e').1 := by unfold Joint.onTally; cases J.R.blocks n <;> rfl
  have two : (Joint.onTally n j u e).2.other = (Joint.onTally n j u e').2.other ∧ (Joint.onTally n j u e).2.prods = (Joint.onTally n j u e').2.prods ∧
      ∀ v, (Joint.onTally n j u e).2.rest v = (Joint.onTally n j u e').2.rest v + (J.ι e' - J.ι e) := by
    unfold Joint.onTally Joint.onEntry
    cases J.R.blocks n <;> exact ⟨rfl, rfl, fun v => by dsimp only; ring⟩
  have inner : S.inner = S'.inner := congrArg (List.map _) one
  have rows (e) : (flat C (joinedRun θ n j ⟨u, l, some e⟩) .word).rows = (flat C (joinedRun θ n j ⟨u, l, none⟩) .word).rows ++
      [(Joint.onTally n j u e).2.spread ((Joint.keyPlaces J.toJoint n).map (· ∘ Prod.fst))] := by
    show List.map _ (_ ++ [_]) = List.map _ (_ ++ []) ++ _
    rw [List.map_append, List.append_nil]; rfl
  refine ⟨inner, S.inner.mapIdx (fun i q => q.less i) ++ (flat C (joinedRun θ n j ⟨u, l, none⟩) .word).rows, (Joint.onTally n j u e).2.spread ((Joint.keyPlaces J.toJoint n).map (· ∘ Prod.fst)),
    (Joint.onTally n j u e').2.spread ((Joint.keyPlaces J.toJoint n).map (· ∘ Prod.fst)), ?_, ?_, fun v => ?_⟩
  · rw [Claim.all, rows, List.append_assoc]
  · rw [Claim.all, rows, List.append_assoc, inner]
  · simp only [Quad.eval, Groups.Row.spread, two.1, two.2.1, two.2.2, add_assoc]

/-! ## A cheater with a false entry -/
variable (U n) in
/-- The points of `i` on the wires of words, if zeros are named. -/
def ownPoints (i : p.Party) : (c : Ring) → J.WireOf c → J.Y.carrier c
  | .word, .inr y => J.ι (Joint.Stage.point (C := C) U { known := some (blankKnown J.R), offers := fun b => if b ∈ [n] then some (blankOffer J.R, 0) else none } i y)
  | _, _ => 0
variable (U g) in
/-- The parts that honest code gives on these points. -/
def ownParts (i : p.Party) (n : Name) (r : J.Record) (u : (J.accounting C).Talk) : (J.accounting C).Part :=
  Groups.part (G := (J.accounting C).toChecks) (J.account n i r) u (withKnown (0, 0) i (more g (.name i (.inr (n, r)))) (J.account n i r) i (ownPoints (C := C) U n i))
variable (U g n) in
/-- The cheater `i` sends its true message, commits to its true entry plus 1 and reveals this value. It runs the code of an honest prover on its record, and signs by `sign`. -/
def forger (i : p.Party) (sign : Bytes → J.Y.Γ.Sig) : Lines J C where
  i := i
  say j := message C U (blankGround J.R) n (zeroWords _) (first g n) j
  commit y j := g (.inl (.inr (.inr (.commit (second g n y).last j (fun _ => ownEntry U n (second g n y) j () + 1) 0))))
  reveal a _ _ := 1 - ∑ j ∈ X.crew n \ C, ((a j).getD default).1 ()
  account
    | .inl _ => none
    | .inr y => let m := spoken g (ownParts U g i y.1 y.2) y.1 i y.2; some (m.map (·.1), sign (signedText g i (.inr y) (J.account y.1 i y.2) m))
/-- All weights of rows on words are units. -/
def Units (g : Fns J C) : Prop := ∀ r d e, (∀ a, IsUnit (((more g (.step r d e)).2 .word).1.1 a)) ∧ ∀ a, IsUnit (((more g (.step r d e)).2 .word).1.2 a)
variable {i : p.Party} {sign : Bytes → J.Y.Γ.Sig} {G : J.R.Ground} {L : Finset Name} {μ : J.R.Masks} {s : J.Inside C} {K : Records J} {b : Keys J.Y}
theorem chat_coined (next) (k d) {u : (J.accounting C).Talk} (h : Coined g u) : Coined g (chat g next k d u) := by
  induction k generalizing d u with
  | zero => exact h
  | succ k ih => exact ih _ (h.snoc _ _ _)
/-- The revealed entry is the true one plus 1. -/
theorem forger_entry (fine : X.Fine C U.1 ε) (ok : J.Ok C) (flat : J.R.blocks n = none) (sub : L ⊆ (X.attempts n).toFinset) (one : X.crew n ∩ C = {i}) (like : Alike (blankGround J.R) G)
    {a E} (h : Sent U w g n G (forger U g n i sign) L a E) : (forger U g n i sign).reveal E i () = ownEntry U n (second g n (replyTo n L (first g n) a)) i () + 1 := by
  have hi : i ∈ X.crew n ∩ C := one ▸ mem_singleton_self i
  have zero := (flat_passes fine ok.course flat sub (G := G) (s := w.1) (m := a) (fun j hj => (split (C := C) hj).elim (fun c => (h.1 j c).trans
    (cheater_forms fine like _ _ w.2 w.2 n _ (mem_inter.1 c).2).1) fun c => (h.2 j c).1) (g (.inl (.inr (.inl (.step 1 (first g n).last (replyTo n L (first g n) a))))))).2.2.2.2 w.2
  rw [← sum_sdiff (inter_subset_left (s₂ := C)), sdiff_inter_self_left, one, sum_singleton] at zero
  rw [show ownEntry U n _ i = entered C U G n w.2 _ i from (cheater_forms fine like w.1 w.1 _ _ n _ (mem_inter.1 hi).2).2]
  show 1 - ∑ j ∈ X.crew n \ C, ((E j).getD default).1 () = _
  rw [sum_congr rfl fun j hj => by obtain ⟨σ, e⟩ := (h.2 j hj).2; rw [e, Option.getD_some], eq_neg_of_add_eq_zero_left zero]
  ring
theorem forger_spoils (fine : X.Fine C U.1 ε) (ok : J.Ok C) (flat : J.R.blocks n = none) (sub : L ⊆ (X.attempts n).toFinset) (one : X.crew n ∩ C = {i}) (like : Alike (blankGround J.R) G) :
    Spoils U w g n G (forger U g n i sign) L := fun a E h => ⟨fun j hj => by
  obtain rfl : j = i := mem_singleton.1 (one ▸ hj)
  rw [show (forger U g n j sign).reveal E j = fun _ => _ from funext fun _ => forger_entry fine ok flat sub one like h]; rfl, by
  rw [one, sum_singleton]; exact (add_sub_cancel ..).trans_ne one_ne_zero⟩
/-- The points of a cheater on words are those that it forms. -/
theorem own_points (fine : X.Fine C U.1 ε) (hi : i ∈ C) (like : Alike (blankGround J.R) G) (st : Before key n μ G L (outOf s)) (r : J.Record) (side) :
    hand U (worldOf w key (routes g).low (keysIn g) s (sourcesOf (J := J.toJoint) (.inr (n, r))).1 (sourcesOf (J := J.toJoint) (.inr (n, r))).2 side) i .word = ownPoints (C := C) U n i .word := by
  have z (a) : (s.1.1.1.at' (some (.attempt a))).x₁ = 0 ∧ (s.1.1.1.at' (some (.attempt a))).x₂ = 0 := by
    have := st.1.ground; subst this; exact ⟨(like.x₁ a).symm, (like.x₂ a).symm⟩
  funext y
  rcases y with (⟨a, k⟩ | ⟨a, k⟩) | y
  · refine (congrArg J.Y.in₁ (Run.fill_named _ _ (J.R.isSlot _) _ _ _ _ (fine.sub hi))).trans ?_
    simp only [worldOf, Sworn.worldOf, Ledger.named]
    split_ifs <;> simp [z, ownPoints]
  · refine (congrArg J.Y.in₂ (Run.fill_named _ _ (fine.ok.rings.slots _).2.2 _ _ _ _ (fine.sub hi))).trans ?_
    simp only [worldOf, Sworn.worldOf, Ledger.named]
    split_ifs <;> simp [z, ownPoints]
  · refine congrArg J.ι (Knitting.Wiring.point_mem fine.sub st.1.known (fun b => ?_) hi y)
    dsimp only [worldOf, sourcesOf]
    split_ifs with c
    · rw [List.mem_singleton.1 c, show s.1.2.1.offers n = _ from st.1.offers]; rfl
    · rfl
/-- **The account of this cheater has a signature that passes and `Δ` other than zero.** -/
theorem forger_odd (fine : X.Fine C U.1 ε) (ok : J.Ok C) (room : ∀ j (r : J.Record), r.said.length = 1 → Allowed C (J.account n j r)) (flat' : J.R.blocks n = none)
    (sub : L ⊆ (X.attempts n).toFinset) (one : X.crew n ∩ C = {i}) (far : ∀ S, Far g S) (units : Units g) (signs : ∀ m, J.Y.Γ.checks (b.key i).1 m (sign m))
    (like : Alike (blankGround J.R) G) {a E} (h : Sent U w g n G (forger U g n i sign) L a E) (kept : Knitting.Kept U w key (routes g).low s K) (st : Before key n μ G L (outOf s)) (side) :
    Odd U w key g t n (forger U g n i sign) s (side, 0, 0) b
      ⟨second g n (replyTo n L (first g n) a), [(first g n, (forger U g n i sign).say i)], some ((forger U g n i sign).reveal E i ())⟩ := by
  have hi := mem_inter.1 (one ▸ mem_singleton_self i : i ∈ X.crew n ∩ C)
  rw [forger_entry fine ok flat' sub one like h]
  generalize second g n (replyTo n L (first g n) a) = v
  generalize hr : (⟨v, [(first g n, (forger U g n i sign).say i)], some (ownEntry U n v i () + 1)⟩ : J.Record) = r
  rintro _ ⟨⟩
  refine ⟨_, rfl, signs _, fun zero => ?_⟩
  have adm := room i r (by rw [← hr]; rfl)
  have form := chat_form (g := g) (ownParts U g i n r) (Checks.depth (G := (J.accounting C).toChecks) (flat C (J.account n i r)) + 2) (more g (.name i (.inr (n, r)))) []
  have coined : Coined g (spoken g (ownParts U g i n r) n i r) := chat_coined _ _ _ nofun
  have len : (spoken g (ownParts U g i n r) n i r).length = Checks.depth (G := (J.accounting C).toChecks) (flat C (J.account n i r)) + 2 := form.1.trans (Nat.zero_add _)
  replace zero := zero .word
  change Groups.delta (G := (J.accounting C).toChecks) (J.account n i r) (spoken g (ownParts U g i n r) n i r) .word (handIn U w key g t s (side, 0, 0) i (.inr (n, r)) (J.account n i r) i .word) = 0 at zero
  have points (c) : (handIn U w key g t s (side, 0, 0) i (.inr (n, r)) (J.account n i r) i c).1 = hand U (worldOf w key (routes g).low (keysIn g) s
    (sourcesOf (J := J.toJoint) (.inr (n, r))).1 (sourcesOf (J := J.toJoint) (.inr (n, r))).2 side) i c := rfl
  have same : withKnown (C := C) (0, 0) i (more g (.name i (.inr (n, r)))) (J.account n i r) i (ownPoints (C := C) U n i) .word =
      handIn U w key g t s (side, 0, 0) i (.inr (n, r)) (J.account n i r) i .word := by
    rw [handIn, Knitting.Fitting.masked_mem _ _ _ _ hi.2]
    simp only [withKnown, Accounting.masked, own_points fine hi.2 like st r side]
  generalize handIn U w key g t s (side, 0, 0) i (.inr (n, r)) (J.account n i r) i = H at zero points same
  obtain ⟨u, hu, e⟩ := carried (H := (J.accounting C).toChecks) (h := H) (c := Ring.word) (Knitting.fine_of ok).1 adm.1 len (fun k hk => (congrFun (form.2.2 k hk (Nat.zero_le _)) _).trans (part_congr same)) fun k hk q =>
    goes_on (far _) coined ⟨.word, k, hk, len ▸ Nat.add_lt_add_of_lt_of_le (hk.trans_le (Groups.Form.le_depth (G := (J.accounting C).toChecks) (J.account n i r) .word)) (by omega), q⟩
  have names := (kept.offers n (st.1.offers.trans_ne nofun)).2
  let W := worldOf w key (routes g).low (keysIn g) s (sourcesOf (J := J.toJoint) (.inr (n, r))).1 (sourcesOf (J := J.toJoint) (.inr (n, r))).2 side
  have item {x} (hx : x ∈ X.attempts n) : Item.attempt x ∈ (sourcesOf (J := J.toJoint) (.inr (n, r))).1.items := List.mem_map_of_mem hx
  have like' : Alike (blankGround J.R) ⟨W.2.under, blankKnown J.R, blankOffer J.R, μ, fun x => s.1.1.1.at' (some (.attempt x))⟩ := by
    have := st.1.ground; subst this; exact ⟨rfl, rfl, like.x₁, like.x₂⟩
  have sound := (joinedRunRows p X J.toJoint C U ε W ⟨W.2.under, blankKnown J.R, blankOffer J.R, μ, fun x => s.1.1.1.at' (some (.attempt x))⟩
    (Reader.bundles (J := J)) n i ⟨v, [(first g n, (forger U g n i sign).say i)], some (ownEntry U n v i ())⟩ H fine ok.toOk hi.1
    ⟨rfl, st.1.known, (if_pos (List.mem_singleton_self n)).trans st.1.offers, fun x hx => ⟨Sworn.Bridge.named_some _ _ _ (item hx), kept.slots x _ (Sworn.Keeping.at_named (names x hx)),
      (if_pos (item hx)).trans (congrArg (·.x) (if_pos (item hx) : W.1.vault.nonces x = _)).symm⟩⟩ points).2 ⟨fun y hy => by
        obtain rfl := List.mem_singleton.1 hy
        have := (cheater_forms fine like' (zeroWords _) w.1 w.2 w.2 n (first g n) hi.2).1
        exact ⟨fun B _ => congrArg _ this, fun x _ => congrFun this _⟩, fun x hx => by
        cases hx; exact congrFun (cheater_forms fine like' w.1 w.1 _ w.2 n v hi.2).2 ()⟩ .word
  obtain ⟨inner, A, q, q', e₁, e₂, e₃⟩ := last_row (C := C) (n := n) (Reader.bundles (J := J)) i v [(first g n, (forger U g n i sign).say i)] (ownEntry U n v i () + 1) (ownEntry U n v i ())
  rw [hr, ← Reader.joined (J := J)] at inner e₁
  rw [← Reader.joined (J := J)] at sound e₂
  generalize J.account n i ⟨v, [(first g n, (forger U g n i sign).say i)], some (ownEntry U n v i ())⟩ = S' at inner e₂ sound
  have wires : (flat C S' .word).wires (H .word) (Groups.part (G := (J.accounting C).toChecks) S' [] H .word) = (flat C (J.account n i r) .word).wires (H .word) (Groups.part (G := (J.accounting C).toChecks) (J.account n i r) [] H .word) := by
    have a : Groups.part (G := (J.accounting C).toChecks) S' [] H .word = Groups.part (G := (J.accounting C).toChecks) (J.account n i r) [] H .word := funext fun k => by
      simp only [Groups.part, Checks.Used, List.length_nil, if_true, inner]
    rw [Claim.wires, Claim.wires, a, inner]
  rw [Claim.Holds, e₂, wires] at sound
  rw [zero, show Groups.spread (G := (J.accounting C).toChecks) (J.account n i r) .word = flat C (J.account n i r) .word from rfl, e₁, List.zipIdx_append, List.map_append, List.sum_append,
    List.sum_eq_zero fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      rw [sound y (by rw [List.zipIdx_append]; exact List.mem_append_left _ hy), mul_zero]] at e
  have last := sound (q', A.length) (by rw [List.zipIdx_append]; simp)
  obtain ⟨r₀, d₀, x₀, c₀⟩ := coined _ (List.getElem_mem (n := 0) (by omega))
  have ω : IsUnit (omega (G := (J.accounting C).toChecks) (spoken g (ownParts U g i n r) n i r) .word A.length) := by
    rw [omega, List.getElem?_eq_getElem (by omega), Option.map_some, Option.getD_some, c₀]
    exact ((units r₀ d₀ x₀).1 _).mul ((units r₀ d₀ x₀).2 _)
  simp only [List.zipIdx_singleton, List.map_singleton, List.sum_singleton, e₃, last, map_add, map_one, zero_add, sub_add_cancel_left] at e
  exact (hu.mul (ω.mul isUnit_one.neg)).ne_zero e.symm
end Failing

end RobustTables.Witness.Knitted
