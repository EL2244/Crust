import Refine.MoulinHelpedSealed.Proof.ShortWire
/-! # Four rounds: the next message and its context -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped hiding inner gvOf toldOf
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here hashed)
open Refine.Helped.Short (ShortAt sentAs sizeAt placeAs picked Signer)
open Refine.Helped.Sign (chosen gvOf Asked pickAt muAt less Erased)
open Refine.MoulinHelpedSealed.Ev (tookLate)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
namespace Online
theorem flat_length {β : Type} (y : ℕ → Option β) (g : ℕ → β → Bytes) (n : ℕ) (h : ∀ τ c, (g τ c).length = n) (l : List ℕ) :
    (l.flatMap fun τ => (y τ).elim [] (g τ)).length = n * l.countP (y · ≠ none) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.countP_cons]
    cases y a <;> simp [h, Nat.mul_add, Nat.add_comm]
theorem size_one (h : Bool) (n : ℕ) (z : Vals) : (pack [(h, n)] z).length = (n * width h + 7) / 8 := by rw [Byte.pack_length]; simp [MoulinHelped.Form.size]
theorem facts_length (d ts w c) : (factsOf d ts w (.testValue c)).length = 5377 * (List.range 32).countP (c · ≠ none) + 15488 := by
  rw [factsOf, List.length_append, size_one, flat_length c _ 5377 fun τ c => by
    simp only [List.length_append, size_one, List.length_ofFn, MoulinHelped.le, List.length_map, List.length_range]; rfl]; rfl
theorem both_length (n : ℕ × ℕ) (z : Vals) : (pack [(false, n.1), (true, n.2)] z).length = (n.1 * 44 + 7) / 8 + (n.2 * 23 + 7) / 8 := by
  rw [Byte.pack_length]; simp [MoulinHelped.Form.size, width]
theorem gv_count {ts l : List ℕ} (ha : Asked ts) {P : ℕ → Bool} (e : l = ts.filter P) (z : Vals) :
    (List.range 32).countP (gvOf l z · ≠ none) = l.length ∧ (ts.filter (gvOf l z · ≠ none)).length = l.length := by
  have key (τ) : gvOf l z τ ≠ none ↔ τ ∈ l := by simp [gvOf, List.idxOf?_eq_none_iff]
  refine ⟨count_live (e ▸ ha.rises.filter _) (fun τ u => ha.low τ (List.mem_of_mem_filter (e ▸ u))) _ fun τ _ => key τ, ?_⟩
  rw [List.filter_congr (q := P) fun τ u => by rw [Bool.eq_iff_iff, decide_eq_true_eq, key, e]; simp [u], ← e]
theorem leaves_false (S : Finset (Party G)) (n i y) : leaves S n false i y = cut n y := by unfold leaves; simp
theorem shown_false (l n x st h y) : (Helped.Short.rowSent (G := G) l n x st (fun _ => False) h).shown y = cut (n.1 * l.length, n.2 * l.length) y := by
  simp [Helped.Short.rowSent]
variable {F : Fixed G V} {pub H0 keep o p ts mu w s H r k} {b : moulin_helped.deposit.Ready} {x : Cut G} {y : Bytes} {v : Dig}
/-- What the step after a sum sends, tests and hashes. -/
structure Row (F : Fixed G V) (H0 H H1 : Here G) (o : OutputShares) (p : ReadyBatch) (ts : List ℕ) (r : ℕ) (v : Dig) (W : Vals) (f : Outgoing G OutputShares) : Prop where
  (live : (sentAs F.X .live o H1 f).l.live = liveAt f.step) (some : liveAt f.step ≠ 0) (same : r ≠ 0 → liveAt f.step = H.l.live) (low : r < 3)
  (size : Sealed.OnBytes.sizeOf H0.l.task ts f.step = sizeAt H0 ts (liveAt f.step) (r + 1)) (echo : f.echo = ∅)
  shown : ∀ y, leaves H0.l.task.signers (Sealed.OnBytes.sizeOf H0.l.task ts f.step) (f.step matches .accept _) H0.l.party y = f.shown y
  last : (f.step matches .release _) = true ↔ r = 2
  holds : ∀ y, f.holds y ↔ (r = 2 → ∀ k, Owns H0.l.task.signers (sizeAt H0 ts H.l.live r) H0.l.party k → (W k).2 + (y k).2 = 0)
  context : List.ofFn (F.point (.hash (.context v (toldOf F.D H0.l.task ts (sizeAt H0 ts H.l.live r) f.step p.maskedKey W)))) = H1.contextAt F.X f.step
theorem next_row (hs : ShortAt F.X .live pub H0 keep o p ts mu r w s H k) (hb : Signer .live b H0 keep o p) (hv : H.context = List.ofFn v) (a)
    (hy : pack (Helped.Short.formOf (sizeAt H0 ts H.l.live r)) (H.landingAt F.X x y).r.sum = y)
    (hu : (H.landingAt F.X x y).r.sum = unpack (Helped.Short.formOf (sizeAt H0 ts H.l.live r)) y) {l f k'}
    (e : Helped.Short.answered F.X (k (H.landingAt F.X x y).r l) = .send f k') : Row F H0 H (H.afterAt F.X a x y) o p ts r v (H.landingAt F.X x y).r.sum f := by
  obtain ⟨ph, lv, fu⟩ := hs.phase.after (X := F.X) hb.past a x y
  obtain ⟨cx1, cx2, cx3⟩ := Helped.Short.context_after (X := F.X) (hs.phase.ne hb.past) a x y
  have h32 := hs.asked.le; have sg := hb.count.2
  have cm : pack [(false, (sizeAt H0 ts H.l.live r).1), (true, (sizeAt H0 ts H.l.live r).2)] (H.landingAt F.X x y).r.sum = y := (pack_both ..).trans hy
  have ly := (both_length _ _).symm.trans (congrArg List.length cm)
  generalize (H.landingAt F.X x y).r = R at *
  have ctx {st : Step} {z : Bytes} (ez : factsAt H0.l.task ts st p.maskedKey R.sum = z) (lz : z.length < 2 ^ 64) (l' : y.length < 2 ^ 64)
      (c : Sealed.OnBytes.liveOf ts st = Told.count ⟨0, z, y⟩) :
      List.ofFn (F.point (.hash (.context v (toldOf F.D H0.l.task ts (sizeAt H0 ts H.l.live r) st p.maskedKey R.sum)))) = hashed F.X "mask" [H.context, z, y] := by
    have : toldOf F.D H0.l.task ts (sizeAt H0 ts H.l.live r) st p.maskedKey R.sum = ⟨Sealed.OnBytes.liveOf ts st, z, y⟩ := by rw [toldOf, cm, ← ez]; rfl
    rw [this, Fixed.point_context lz l' c, hv]; rfl
  have hh := hs.stands
  cases hh with
  | one a1 a2 a3 a4 a5 =>
    change Helped.Short.onPicks _ _ _ _ _ _ = _ at e
    unfold Helped.Short.onPicks at e
    split at e <;> cases e
    rename_i ne
    set c := chosen (picked F.X H0 p ts mu R.sum)
    have cnt : (List.range 32).countP (c · ≠ none) = (ts.filter (c · ≠ none)).length :=
      count_live (hs.asked.rises.filter _) (fun τ u => hs.asked.low τ (List.mem_of_mem_filter u)) _ fun τ _ =>
        ⟨fun u => List.mem_filter.2 ⟨by_contra fun z => u (by simp [c, chosen, picked, pickAt, Helped.Short.digits, List.idxOf?_eq_none_iff.2 z]), decide_eq_true u⟩,
          fun u => of_decide_eq_true (List.mem_filter.1 u).2⟩
    have l32 : (ts.filter (c · ≠ none)).length ≤ 32 := (List.length_filter_le ..).trans h32
    have ask : ts.map (Fin.ofNat 256) = H.asked := by
      rw [← a4, List.map_map]; exact (List.map_congr_left fun z _ => Fin.ext (Nat.mod_eq_of_lt z.2)).trans (List.map_id _)
    refine ⟨rfl, cnt.trans_ne fun u => ne (List.length_eq_zero_iff.1 u), fun u => absurd rfl u, by decide, ?_, rfl, fun y => ?_, by simp [Helped.Short.second, Helped.Short.rowSent],
      fun y => iff_of_true trivial nofun, ?_⟩
    · show (_, _) = sizeAt H0 ts ((List.range 32).countP (c · ≠ none)) 1
      rw [cnt]; simp [sizeAt]
    · refine (leaves_false ..).trans (Eq.trans ?_ (shown_false ..).symm)
      rw [one_mul]; rfl
    · have fl := facts_length (ofP p.maskedKey) H.asked R.sum c
      simp only [sizeAt, List.getD_cons_zero] at ly
      refine (ctx (st := .testValue c) (z := factsOf (ofP p.maskedKey) H.asked R.sum (.testValue c)) (by rw [← ask]; rfl) (by omega) (by omega) ?_).trans (by rw [← a5]; exact (cx1 _).symm)
      rw [Told.count, if_pos (by dsimp only; omega)]
      show (ts.filter (c · ≠ none)).length = _
      dsimp only; omega
  | @two l a1 a2 =>
    cases e
    obtain ⟨c1, c2⟩ := gv_count hs.asked a1.eq R.sum
    have ne : l.length ≠ 0 := by simpa using a1.ne
    have l32 : l.length ≤ 32 := a1.count ▸ hs.phase.live
    refine ⟨(lv.trans a1.count).trans c1.symm, c1.trans_ne ne, fun _ => c1.trans a1.count.symm, by decide, ?_, rfl, fun y => ?_, by simp [Helped.Short.third, Helped.Short.rowSent],
      fun y => iff_of_true trivial nofun, ?_⟩
    · show (4 * _, 8 * _ * _) = sizeAt H0 ts ((List.range 32).countP (gvOf l R.sum · ≠ none)) 2
      rw [c1, c2]; rfl
    · show cut (4 * _, 8 * _ * _) (fun k => (_, if true = true ∧ Owns _ (4 * _, 8 * _ * _) _ k then _ else _)) = _
      rw [c2]; simp only [true_and]; rfl
    · simp only [sizeAt, a1.count, List.getD_cons_succ, List.getD_cons_zero, one_mul] at ly hu
      have cl : ((List.range l.length).flatMap fun i => (List.range 120).map fun j => if Admitted H0.l.task.row (R.sum i).1 j then (1 : Fin 256) else 0) =
          cellsOf H.l.task H.l.picks y := by
        rw [cellsOf, a2, hs.phase.t]
        refine List.flatMap_congr fun i hi => ?_
        have : (R.sum i).1 = (unpack [(false, l.length)] y i).1 := by
          have lt := List.mem_range.1 hi
          rw [hu, Helped.Short.formOf, if_neg ne, if_neg (by omega)]
          simp [MoulinHelped.unpack, cat, span, lt, MoulinHelped.Form.size]
        rw [this]
      have ln : (cellsOf H.l.task H.l.picks y).length = 120 * l.length := by rw [cellsOf, a2]; simp [List.length_flatMap, Nat.mul_comm]
      have lt : H.l.later R.sum y = pack [(false, l.length)] R.sum ++ cellsOf H.l.task H.l.picks y ++ pack [(true, 8 * l.length)] R.sum := by
        rw [Link.later, if_pos (by rw [hs.phase.n, hs.phase.start]), a2]
      have fl : (H.l.later R.sum y).length = (l.length * 44 + 7) / 8 + 120 * l.length + (8 * l.length * 23 + 7) / 8 := by
        rw [lt, List.length_append, List.length_append, size_one, size_one, ln]; rfl
      refine (ctx (st := .accept (gvOf l R.sum)) (z := H.l.later R.sum y) ?_ (by omega) (by omega) ?_).trans (cx2 _).symm
      · rw [lt, ← cl]; simp only [factsAt, Sealed.OnBytes.liveOf, c2]
      · rw [Told.count, if_neg (by dsimp only; omega), if_pos (by dsimp only; omega)]
        show (ts.filter (gvOf l R.sum · ≠ none)).length = _
        dsimp only; omega
  | @three l z a1 =>
    cases e
    obtain ⟨c1, c2⟩ := gv_count hs.asked a1.eq z
    have ne : l.length ≠ 0 := by simpa using a1.ne
    have l32 : l.length ≤ 32 := a1.count ▸ hs.phase.live
    refine ⟨(lv.trans a1.count).trans c1.symm, c1.trans_ne ne, fun _ => c1.trans a1.count.symm, by decide, ?_, rfl, fun y => ?_, by simp [Helped.Short.fourth, Helped.Short.rowSent],
      fun y => ?_, ?_⟩
    · show (1280 * _, 0) = sizeAt H0 ts ((List.range 32).countP (gvOf l z · ≠ none)) 3
      rw [c1, c2]; simp [sizeAt]
    · refine (leaves_false ..).trans (Eq.trans ?_ (shown_false ..).symm)
      show cut (1280 * _, 0) _ = _
      rw [c2, zero_mul]
    · rw [a1.count]; simp only [forall_true_left]; rfl
    · simp only [sizeAt, a1.count, List.getD_cons_succ, List.getD_cons_zero] at ly
      have lt : H.l.later R.sum y = pack [(false, 4 * l.length)] R.sum := by
        rw [Link.later, if_neg (by rw [hs.phase.n, hs.phase.start]; omega), a1.count, min_eq_left l32]
      have fl : (H.l.later R.sum y).length = (4 * l.length * 44 + 7) / 8 := by rw [lt, size_one]; rfl
      have : 8 * #H0.l.task.signers * l.length ≤ 8 * 128 * 32 := Nat.mul_le_mul (by omega) l32
      refine (ctx (st := .release (gvOf l z)) (z := H.l.later R.sum y) ?_ (by omega) (by omega) ?_).trans (cx3 _).symm
      · rw [lt]; simp only [factsAt, Sealed.OnBytes.liveOf, c2]
      · rw [Told.count, if_neg (by dsimp only; omega), if_neg (by dsimp only; omega)]
        show (ts.filter (gvOf l z · ≠ none)).length = _
        dsimp only; omega
end Online
end Refine.MoulinHelpedSealed
