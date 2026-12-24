import Cost.Proof.Nilas.Lattice
import Cost.Proof.Nilas.Reserved
import Cost.Proof.Short.SamplerCode
import Cost.Proof.Short.CodeHint
import Cost.Proof.Short.Near
import Cost.Proof.Quantum.Below
import Nilas.Proof.Steps.Rows
/-! # The counted claim, its numbers and its quantum reading -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Nilas
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)
open ShortLived (Row rows)
open Short (firstBy keySource sisSource lastKey lastSis first_made keySource_made sisSource_made lastKey_made lastSis_made Ranges)
variable {P : Params} {L g : ℕ}

theorem first_le (cap g : ℕ) : cap * 2 ^ 36 + 2 ^ 40 + 433000000 + 925000000000 + 8192 * (prices g).fix + 8192 * 390 * (prices g).slope ≤
    cap * 2 ^ 36 + 2 ^ 41 + 2 ^ 14 * toll g (2 ^ 11) := by
  have a := (prices g).slope_le 390
  have b : (prices g).fix = g * 61 := by simp only [Oracles.fix, prices]; norm_num
  change _ ≤ g * (390 / 1088 + 1) + 390 at a
  rw [toll_is, b]; generalize cap * 2 ^ 36 = x; omega
theorem factor_le {cap : ℕ} (h : cap ≤ 4640) : ((1 : ℝ) + 1 / 2 ^ 77) ^ (cap + 1) * 1.0036 ≤ 1.004 := by
  have : ((1 : ℝ) + 1 / 2 ^ 77) ^ (cap + 1) ≤ Real.exp (4641 / 2 ^ 77) := by
    refine (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp _)) _).trans ?_
    rw [← Real.exp_nat_mul]
    have : ((cap + 1 : ℕ) : ℝ) ≤ 4641 := by exact_mod_cast (by omega : cap + 1 ≤ 4641)
    exact Real.exp_le_exp.2 (by rw [mul_one_div]; gcongr)
  have e := Real.exp_bound_div_one_sub_of_interval (x := 4641 / 2 ^ 77) (by positivity) (by norm_num)
  have f : 1 / (1 - (4641 : ℝ) / 2 ^ 77) ≤ 1.0003 := by rw [div_le_iff₀ (by norm_num)]; norm_num
  linarith
theorem same_via {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} {p p' : Prog Q R β} (h : Ladder.Same p p') (f : (x : Q) → Prog Q' R' (R x)) :
    Ladder.Same (p.via f) (p'.via f) := fun σ k s => by rw [lawWith_via, lawWith_via]; exact h _ _ _
theorem unforgeable_of (hH : ∀ P [Ok P], HostCode P) (hC : ∀ P [Ok P], CoreCode P) : Unforgeable := fun r hr T hT L hL n hn U hU => by
  let P := rowParams r T
  have : Ok P := ok_row hr hT
  have fit : (signer P).Fit r.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) := (ShortLived.rowsFit r hr r.cap).1
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, hB, few⟩ := Short.row_sizes hr (le_refl r.cap)
  have rg : Ranges r.widths (signer P).B (signer P).cap := ⟨⟨fit.widths.2.1, z1, fit.widths.2.2.1, z2⟩, ⟨z3, z4, z5, z6⟩, ⟨z7, z8⟩, fit.widths.2.2.2.2.2, hB, few⟩
  have : Short.Few r.cap := ⟨few⟩
  have : Nonempty Reduction := ⟨⟨.id, .id, .id, .id⟩⟩
  choose! E sE hE using fun p (hp : p < n) => euf_program (hH P) hL hn hU hp
  obtain ⟨M, sM, hM⟩ := msis_program (hH P) hL hn hU
  choose! K sK hK using fun u (hu : u < U) => lattice_program (α' := Prop) (hC P) hL hn hU hu false
    (first := fun g => firstBy (prices g) (signer P).B (keySource (prices g) r.widths)) (last := fun g => lastKey (S := signer P) (prices g))
    (Sized.out.trans (Nat.add_le_add_right Sized.out _ |>.trans (by decide))) Sized.out
    (fun g i => ((first_made _ _ hB _).spec (prices g) _ _ ((keySource_made Short.keyCode rg).spec _) i).mono (fun _ _ => id) (first_le _ g))
    fun g => (lastKey_made _).spec (prices g) (signer P) rfl
  choose! S sS hS using fun u (hu : u < U) => lattice_program (α' := World.Target) (hC P) hL hn hU hu true
    (first := fun g => firstBy (prices g) (signer P).B (sisSource (prices g) r.widths)) (last := fun g => lastSis (S := signer P) (prices g))
    (Sized.out.trans (Nat.add_le_add_right Sized.out _ |>.trans (by decide))) Sized.out
    (fun g i => ((first_made _ _ hB _).spec (prices g) _ _ ((sisSource_made (W := r.widths) Short.hintCode few).spec _) i).mono (fun _ _ => id) (first_le _ g))
    fun g => lastSis_made.spec (prices g) (signer P)
  refine ⟨⟨E, M, K, S⟩, sE, sM, fun u hu => ⟨sK u hu, sS u hu⟩, fun g qS c m w o A => ?_⟩
  intro _ x hA
  refine ⟨⟨fun p hp => (hE p hp g qS c m w o A hA).1, (hM g qS c m w o A hA).1, fun u hu => ⟨(hK u hu g qS c m w o A hA).1, (hS u hu g qS c m w o A hA).1⟩⟩, fun v hv => ?_⟩
  intro k
  have giv : Plan.Given P (stock L) qS U m (2 * L + 4) (rival A) := ⟨_root_.Nilas.Rows.stock_bounded L, moves_rival hA⟩
  obtain ⟨top, top0⟩ := _root_.Nilas.Steps.toCores P (stock L) n qS U m _ (rival A) v giv (bounds_rival hv)
  have out : _root_.Nilas.outside P (stock L) n m (rival A) ≤ outside ⟨E, M, K, S⟩ g A x :=
    add_le_add (sum_le_sum fun p hp => (hE p (mem_range.1 hp) g qS c m w o A hA).2) (by
      split_ifs; exacts [(hM g qS c m w o A hA).2.le, le_rfl])
  have core (u) (hu : u ∈ range U) : ShortLived.chance (signer P) (toCore P (stock L) n U u (rival A)) ≤
      (v.under (max · 2) k).set 1 (4 * r.cap + 8 * m + 4) r.cap (r.cap * (16 / 2 ^ 1000)) + 1.004 * (lattice ⟨E, M, K, S⟩ g A u + 1 / 2 ^ 199) := by
    have rules := _root_.Nilas.Steps.coreRules P (stock L) n qS U m _ (rival A) v giv (bounds_rival hv) u
    have b := Short.bound Short.hintsNear Short.keyNear fit rg _ m _ rules.2 rules.1 (factor_le (Short.rows_small r hr).2.2.2.1)
    choose Y y₁ y₂ using (hK u (mem_range.1 hu) g qS c m w o A hA).2
    choose Z z₁ z₂ using (hS u (mem_range.1 hu) g qS c m w o A hA).2
    have side := Common.Ladder.sideOracles _ _ (Priv.law (IK := (stock L).PK) (b := P.b))
    have e₁ : World.rom.mlwe65 (Short.keyProg r.widths (toCore P (stock L) n U u (rival A))) = (World.romWith Priv.law).mlwe65 fun a t =>
        (around (Private L P.b) g (K u) Instance Prop).run A (a, t) := by
      refine .trans ?_ ((side.2.1 _ _).symm.trans (mlwe_same (W := .romWith Priv.law) (D := fun a t => Y (a, t)) fun a t => y₁ (a, t)))
      refine (mlwe_same (W := .rom) fun a t => ?_).symm
      refine (Ladder.Same.of_eq (y₂ (a, t))).trans (.trans ?_ (.of_eq (alone_hash (g := g) _)))
      exact same_via (Short.first_same _ (a, t) _ _ fun x => by
        rw [keySource, bind_map_left, Short.keptBy_eq]
        exact .right _ fun y => Short.served false _ (a, t) x (t + Common.image a.2 y.1, y.2) fun o s hs => by
          rw [Short.lastKey_eq (Short.spread x.2) y.2, hs]; rfl) _
    have e₂ : World.rom.stmsis65 (Short.sisOn (Short.hintLaw r.widths) (toCore P (stock L) n U u (rival A))) = (World.romWith Priv.law).stmsis65 fun a t =>
        (around (Private L P.b) g (S u) Instance _).run A (a, t) := by
      refine .trans ?_ ((side.2.2.2.1 _ _ _).symm.trans (stmsis_same (W := .romWith Priv.law) (B := fun a t => Z (a, t)) fun a t => z₁ (a, t)))
      refine (stmsis_same (W := .rom) fun a t => ?_).symm
      refine (Ladder.Same.of_eq (z₂ (a, t))).trans (.trans ?_ (.of_eq (alone_hash (g := g) _)))
      exact same_via (Short.first_same _ (a, t) _ _ fun x => by
        rw [sisSource, bind_map_left, Short.keptBy_eq]
        exact .right _ fun y => Short.served true _ (a, t) x (t, y) fun o s hs => by rw [Short.lastSis_eq (Short.spread x.2) y, hs]; rfl) _
    rwa [e₁, e₂] at b
  exact top.trans (add_le_add (add_le_add (add_le_add out le_rfl) le_rfl) (_root_.Nilas.Plan.root_mono (add_le_add (add_le_add (add_le_add (sum_le_sum core) le_rfl) le_rfl) le_rfl) top0))
theorem steps_claim : Steps := fun r hr => by
  have c := (Short.rows_small r hr).2.2.2.1
  have t (g j : ℕ) : (prices g).toll j = g * (j / 1088 + 61) := toll_is g j
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩ <;> simp only [steps, t, room, cellBits] <;> norm_num <;> omega
theorem blocks (k ℓ m : ℕ) : ∃ a c d f, (ℓ + 900) / 1088 = a ∧ (512 + k * m + 1087) / 1088 = c ∧ (ℓ + 1040) / 1088 = d ∧ (k * m + 1087) / 1088 = f ∧
    1 ≤ c ∧ f ≤ c ∧ k * m + 512 ≤ 1088 * c ∧ d ≤ a + 1 ∧ ℓ ≤ 1088 * a + 187 ∧ (ℓ ≤ 7 → a = 0 ∧ d = 0) :=
  ⟨_, _, _, _, rfl, rfl, rfl, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩
theorem factor_claim : Factor := by
  refine ⟨fun ℓ m => ⟨?_, fun r hr => ?_⟩, fun n r h => by simp only [lookUnits, perms]; omega, fun p h => by omega⟩
  · obtain ⟨a, c, d, f, e₁, e₂, e₃, -, _, -, _, _, _, h⟩ := blocks 24 ℓ m
    obtain ⟨f', e₄, _, _⟩ : ∃ f', (25 * m + 1087) / 1088 = f' ∧ f' ≤ 2 * c ∧ (c = 1 → f' ≤ 1) := ⟨_, rfl, by omega, by omega⟩
    simp only [cellUnits, e₁, e₂, e₃, e₄]; clear e₁ e₂ e₃ e₄
    exact ⟨by omega, fun u => by have := h u; omega⟩
  · have : r.b ∈ [9, 10, 11, 12, 13] := (by decide +kernel : ∀ r ∈ rows, r.b ∈ [9, 10, 11, 12, 13]) r hr
    obtain ⟨a, c, d, f, e₁, e₂, e₃, e₄, _, _, _, _, _, h⟩ := blocks r.b ℓ m
    simp only [cellUnits, Nat.add_zero, e₁, e₂, e₃, e₄]; clear e₁ e₂ e₃ e₄
    generalize r.b = b at *
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, fun u => by have := h u; omega⟩
open Circuit Shape in
theorem shapes_claim : Shapes := fun P L g => by
  have dig (x : Dig) : (bits 513).Holds (code x) := Nat.le_of_succ_le_succ (dig_size x)
  have pad (b : ℕ) (x : Pad b) : (entries 1536 (.bits b)).Holds (code x) := by
    have := entries_holds (t := .bits b) (fun y : ZMod (2 ^ b) => bits_holds (Nat.size_le.2 (ZMod.val_lt y))) (List.ofFn x)
    rwa [List.length_ofFn] at this
  refine ⟨⟨fun t u e x hx r _ => ?_, fun j t u e => by cases e⟩, ⟨fun t u e x hx r _ => ?_, fun j t u e => by cases e⟩,
    fun ℓ => ⟨fun x e => ((Ladder.shapes (prices 0)).2.1 x ℓ e :), fun h i op hi => ?_⟩⟩
  · have l := Shape.sides (p := (code x).fst) (q := (code x).snd) (by cases x <;> exact hx)
    have kind {j : ℕ} (e₁ : t.left = known (num 1)) (e₂ : t.right.left = known (num j)) : ∃ z, x = .inr z ∧ (code z).fst = num j := by
      rw [e₁] at l
      obtain y | z := x
      · exact absurd (num.inj l.1) (by decide)
      · have := (Shape.sides (p := (code z).fst) (q := (code z).snd) (by cases z <;> exact l.2)).1
        rw [e₂] at this; exact ⟨z, rfl, this⟩
    simp only [cellLent] at e
    split at e <;> cases e <;> obtain ⟨z, rfl, ez⟩ := kind ‹_› ‹_› <;> cases z <;> have := num.inj ez <;> first | omega | skip
    exacts [Entries.holds (X := Vec 6 Fq) r, pad _ r, dig r, dig r]
  · have l := (Shape.sides (p := (code x).fst) (q := (code x).snd) (by cases x <;> exact hx)).1
    simp only [hashLent] at e
    split at e <;> cases e
    rw [‹t.left = _›] at l
    obtain x | x := x
    exacts [Nat.le_of_succ_le_succ (out_size r).le, absurd (num.inj l) (by decide)]
  · have b : (bits 385).Holds (code op) := Nat.le_of_succ_le_succ (Small.out op)
    exact ⟨⟨rfl, rfl, dig h, hi, b⟩, rfl, rfl, dig h, hi, b⟩
theorem codes_claim : Codes := fun r hr T L => by
  have hb : (rowParams r T).b ≤ 16 := (Short.rows_small r hr).1
  refine ⟨Faithful.inj, fun _ => Faithful.inj, fun ⟨_, ⟨_, _, _, _, _, _⟩, _, _, _, _⟩ ⟨_, ⟨_, _, _, _, _, _⟩, _, _, _, _⟩ e => ?_, Faithful.inj, ?_, ?_, size_seed,
    (points L hb 0).reply_fits, (privates L hb 0).reply_fits, fun sk m => Gyre.sign_short _ L sk.1 sk.2 m⟩
  · have h := code_inj (α := Committee (stock L).PK × (List ℕ × Rho × Mat × Vec 6 (Fin 1024) × Terms × List (stock L).Sig) × ℕ × Bytes × Bytes × List Sig) e
    simp only [Prod.mk.injEq] at h; simp [h]
  · rintro ((x | x) | x) <;> exact fun _ _ e => code_inj e
  · rintro (x | x) <;> exact fun _ _ e => code_inj e
theorem forgers_claim : Forgers := fun b L B => by
  let P : Params := { rowParams (rows[0]'(by decide)) 0 with b }
  refine .trans (congrArg _ (funext fun pk => ?_)) (euf_aside (P := P) (L := L) _).symm
  refine (Common.via_self _).symm.trans (.trans (congrArg (Prog.via · _) (funext ?_)) (Common.via_via ..).symm)
  rintro ((y | z) | m) <;> rfl
open Superposed in
theorem lifts_claim : Lifts := fun P L Q' I' α' R' _ _ _ _ _ M A x o k ok g j q d h i hg hi hA hM => by
  have wide : Law.Pointwise Move.isOracle (Sum.elim o fun _ => true) k (around (L := L) (P := P) R' g M I' α').host := fun y s hy =>
    let ⟨f, p, e⟩ := hM.2 y s hy; ⟨f, plain_wider (by rintro (z | z) u; exacts [u, rfl]) p, e⟩
  have toll (z : Q' ⊕ ℕ × Val) : g ≤ (prices g).library.toll (z.map code id) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have along {β : Type} : ∀ {p : Cost.Low R' β} {k m}, Law.Plain (Sum.elim o fun _ => false) p k →
      Along (prices g).library (2 ^ 16) (fun z => !Sum.elim o (fun _ => false) z) p m fun _ j => j = m := fun {p} => by
    induction p with
    | ret => exact fun _ => rfl
    | draw => exact fun u => u.elim
    | ask z f ih => exact fun u r _ => by beta_reduce; rw [u.1]; exact ih r (u.2.2 r)
  have within (s : Val) : Within Seen R' (prices g).library (2 ^ 16) (Sum.elim o fun _ => false) M Move.isOracle s := fun y hy => by
    obtain ⟨f, p, e⟩ := hM.2 y s hy
    have e' : (·, s) <$> (keeps Seen R' (prices g).library M).ans s y = (·, s) <$> f :=
      Eq.trans (bind_bind (link (prices g).library M.ans (.pair (code y) s)) (fun r => .ret (decode r.1)) fun a => .ret (a, s)) ((if_pos hy).symm.trans e)
    exact along (k := k) (plain_unmap (f := (·, s)) (e' ▸ plain_map _ p))
  exact ⟨Superposed.lifted hA wide, lives hA wide hM.1 hi hg fun z _ => toll z, usual _ _ _ I' Q' α' Seen R' _ M _ _ k i A j q d h _ _ _ hA (Superposed.lifted hA wide)
    ((lives (c := Sum.elim o fun _ => false) hA wide hM.1 hi hg fun z _ => toll z).imp fun s _ => within s)⟩
end Cost.Nilas
