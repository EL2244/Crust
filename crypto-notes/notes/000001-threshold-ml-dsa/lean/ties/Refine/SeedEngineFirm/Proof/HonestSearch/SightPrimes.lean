import Refine.SeedEngineFirm.Proof.HonestSearch.SightExact
/-! # Residues, their check rings, and bundles -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T}
open Refine.SeedEngineFirm.Honest.Rows (Lane Flat Point)
open Honest.Rows (laneK laneQ laneS laneF laneP laneL fieldE inE_mem getD_mem)
variable {P : Plan} {ring : Ring} {S : Type} [CommRing S]

theorem long_words {setup key : Bytes} {s : Site} (h : s.kind = .Long) : unpackQ s.count (spotValue setup key s) =
    some ((List.range s.count).map fun i => padValue key (padInput setup s.round s.view .Long s.set) .Long (s.first + i * s.step)) := by
  have := spot_words (setup := setup) (key := key) (s := s) (by simp [h]) (by simp [h])
  rw [show valueBits s = 23 by simp [valueBits, h, classNo], h] at this
  rw [unpackQ, this, Option.filter_some, if_pos]
  simpa using fun a _ => padValue_long _ _ _
theorem short_words {setup key : Bytes} {s : Site} (h : s.kind = .Short) : unpackS s.count (spotValue setup key s) =
    some ((List.range s.count).map fun i => padValue key (padInput setup s.round s.view .Short s.set) .Short (s.first + i * s.step)) := by
  have := spot_words (setup := setup) (key := key) (s := s) (by simp [h]) (by simp [h])
  rw [show valueBits s = 10 by simp [valueBits, h, classNo], h] at this
  rw [unpackS, this, Option.filter_some, if_pos]
  simpa using fun a _ => SeedEngineFirm.Proof.Message.short_lt _ _ _
theorem one_long {setup key : Bytes} {s : Site} (h : s.kind = .Long) (c : s.count = 1) : valueAt' deadF .Residue setup key s =
    inF (padValue key (padInput setup s.round s.view .Long s.set) .Long s.first : ℕ) := by
  rw [valueAt', keyValue, if_pos (show classOf .Residue = 1 from rfl), long_words h, ← toF_eq, map_natCast]
  all_goals simp [small, deadF, c]
theorem one_short {setup key : Bytes} {s : Site} (h : s.kind = .Short) (c : s.count = 1) : valueAt' deadP .Short setup key s =
    inP (padValue key (padInput setup s.round s.view .Short s.set) .Short s.first : ℕ) := by
  rw [valueAt', keyValue, if_neg (show ¬ classOf .Short = 1 by decide), short_words h, inP_nat]
  all_goals simp [small, deadP, c]
def toP' : Fs →+* P26 := AdjoinRoot.of _
def exactQ (A : Algebra deadF P) : Exact deadF P .Residue Fq :=
  { A := laneQ, ψ := toF, J := ⊤, flat := id, zero := ⟨A.zero.1, A.coords⟩, plain := nofun
    lane := fun v i => (lane_small id v i).trans (map_get _ inF_zero ..), mul := fun _ _ => rfl, dot := nofun
    small := fun _ s _ => ⟨[s.val], rfl, fun _ m => List.mem_singleton.1 m ▸ s.val_lt, by
      simp only [deadF, List.getElem!_cons_zero, ← map_natCast toF, ZMod.natCast_zmod_val]⟩
    typed := fun _ _ _ _ _ _ _ _ _ => trivial, weight := fun _ _ _ => ⟨rfl, trivial⟩, first := first_plain _ (by simp) (by simp)
    add := fun _ _ _ _ => rfl, cut := fun _ _ => ⟨(flat_plain (by simp) (by simp) _).symm, trivial⟩
    pad := fun setup key rid g r B c s i e _ np _ hi => ⟨by
      rw [one_long (by simp [spotAt, e, classAt, classOf]) (by simp [spotAt, offsets, e, np])]
      refine congrArg inF ?_
      simp [Lane.get, laneQ, padOf, residuesOf, Vec.qs, ← List.map_eq_flatMap, hi, spotAt, offsets, e, np, classOf, classAt], trivial⟩ }
def exactS (A : Algebra deadP P) : Exact deadP P .Short Fs :=
  { A := laneS, ψ := toP', J := ⊤, flat := id, zero := ⟨A.zero.1, A.coords⟩, plain := nofun
    lane := fun v i => (lane_small id v i).trans (map_get _ (map_zero toP') ..), mul := fun _ _ => rfl, dot := fun _ _ _ _ => rfl
    small := fun _ s _ => ⟨[s.val], rfl, fun _ m => List.mem_singleton.1 m ▸ s.val_lt, by
      simp only [deadP, List.getElem!_cons_zero, ← inP_nat, ZMod.natCast_zmod_val]; rfl⟩
    typed := fun _ _ _ _ _ _ _ _ _ => trivial, weight := fun _ _ _ => ⟨rfl, trivial⟩, first := first_plain _ (by simp) (by simp)
    add := fun _ _ _ _ => rfl, cut := fun _ _ => ⟨(flat_plain (by simp) (by simp) _).symm, trivial⟩
    pad := fun setup key rid g r B c s i e _ np _ hi => ⟨by
      rw [one_short (by simp [spotAt, e, classAt, classOf]) (by simp [spotAt, offsets, e, np])]
      refine congrArg inP ((map_get _ Nat.cast_zero ..).trans (congrArg _ ((range_get _ hi).trans ?_)))
      simp [spotAt, offsets, e, np, classOf, classAt], trivial⟩ }
def exactF (A : Algebra deadF P) : Exact deadF P .F F :=
  { A := laneF, ψ := .id _, J := ⊤, flat := id, zero := ⟨A.zero.1, A.coords⟩, plain := nofun
    lane := lane_whole trivial, mul := fun _ _ => rfl, dot := nofun, small := fun h => (h trivial).elim
    typed := fun _ _ _ _ _ _ _ _ _ => trivial, weight := fun _ _ _ => ⟨rfl, trivial⟩, first := first_plain _ (by simp) (by simp)
    add := fun _ _ _ _ => rfl, cut := fun _ _ => ⟨(flat_plain (by simp) (by simp) _).symm, trivial⟩
    pad := fun setup key rid g r B c s i e _ np _ hi => ⟨by
      have w := long_words (setup := setup) (key := key) (s := spotAt P rid g r c i B) (by simp [spotAt, e, classAt, classOf])
      refine (range_get _ hi).trans ?_
      rw [valueAt', keyValue, if_pos (show classOf .F = 1 from rfl), w]
      any_goals simp only [reduceCtorEq, imp_self, implies_true]
      simp only [spotAt, offsets, e, np, false_and, if_false, classOf, one_ne_zero, mul_one, chunk _ hi, classAt]
      simp [deadF, mul_comm, add_assoc], trivial⟩ }
def exactP (A : Algebra deadP P) : Exact deadP P .P26 P26 :=
  { A := laneP, ψ := .id _, J := ⊤, flat := id, zero := ⟨A.zero.1, A.coords⟩, plain := nofun
    lane := lane_whole trivial, mul := fun _ _ => rfl, dot := nofun, small := fun h => (h trivial).elim
    typed := fun _ _ _ _ _ _ _ _ _ => trivial, weight := fun _ _ _ => ⟨rfl, trivial⟩, first := first_plain _ (by simp) (by simp)
    add := fun _ _ _ _ => rfl, cut := fun _ _ => ⟨(flat_plain (by simp) (by simp) _).symm, trivial⟩
    pad := fun setup key rid g r B c s i e _ np _ hi => ⟨by
      have w := short_words (setup := setup) (key := key) (s := spotAt P rid g r c i B) (by simp [spotAt, e, classAt, classOf])
      refine (range_get _ hi).trans ?_
      rw [valueAt', keyValue, if_neg (show ¬ classOf .P26 = 1 by decide), w]
      any_goals simp only [reduceCtorEq, imp_self, implies_true]
      simp only [spotAt, offsets, e, np, false_and, if_false, classOf, OfNat.ofNat_ne_zero, mul_one, chunk _ hi, classAt]
      simp [deadP, mul_comm, add_assoc], trivial⟩ }
theorem wide_words {setup key : Bytes} {s : Site} (h : s.kind = .Wide) : unpack 16 s.count (spotValue setup key s) =
    some ((List.range s.count).map fun i => padValue key (padInput setup s.round s.view .Wide s.set) .Wide (s.first + i * s.step)) := by
  have := spot_words (setup := setup) (key := key) (s := s) (by simp [h]) (by simp [h])
  rwa [show valueBits s = 16 by simp [valueBits, h, classNo], h] at this
theorem bang_range (f : ℕ → ℕ) {n i : ℕ} (h : i < n) : ((List.range n).map f)[i]! = f i := by simp [h]
theorem down_same {k : ℕ} (e : k = 22) (le : 22 ≤ k) (w : (n : ℕ) → Lam n) : SeedEngine.Proof.down le (w k) = w 22 := by
  subst e; rw [down_eq, readAt_self]
def exactL (A : Algebra (deadL (deg P)) P) {n : Usize} (e : n.val = 22) : Exact (deadL (deg P)) P (.L n) (Lam n.val) :=
  { A := laneL n (.inr rfl), ψ := SeedEngine.Proof.down e.ge, J := ⊤, flat := id, zero := ⟨A.zero.1, A.coords⟩, plain := nofun
    lane := fun v i => by
      have : v.ls 22 = (v.ls n.val).map (SeedEngine.Proof.down e.ge) := by
        rcases v with _ | _ | _ | _ | ⟨_, _⟩ | _ | _ | _ | _ | _ | _ | _ <;> simp [Vec.ls, down_readAt]
      rw [lane_whole (ring := .L n) trivial, show (deadL (deg P)).values v = _ from this]
      exact map_get _ (map_zero _) ..
    mul := fun _ _ => by simp [laneL, Vec.mul, map_readAt_self], dot := nofun, small := fun h => (h trivial).elim
    typed := fun _ _ _ _ _ _ _ _ _ => trivial, weight := fun U j s => ⟨down_same e _ (weightsAt P.terms U j s).l, trivial⟩
    first := first_plain _ (by simp) (by simp), add := fun _ _ _ _ => rfl, cut := fun _ _ => ⟨(flat_plain (by simp) (by simp) _).symm, trivial⟩
    pad := fun setup key rid g r B c s i er _ np _ hi => mem_image.2 ⟨by
      have w := wide_words (setup := setup) (key := key) (s := spotAt P rid g r c i B) (by simp [spotAt, er, classAt, classOf])
      have u : units n.val = 2 := by rw [e]; rfl
      have := Nat.mul_le_mul_left 256 (show i + 1 ≤ _ from hi)
      simp only [valueAt', keyValue, w, Option.map_some, Option.getD_some]
      simp only [Lane.get, laneL, padOf, Vec.ls_two, wholeL, range_get _ hi, along_map, down_gen]
      rw [show ∀ l, (deadL (deg P)).join l = along (genL 22) l.length (l[·]!) from fun _ => rfl, List.length_map, List.length_range]
      refine along_congr _ fun a ha => congrArg Nat.cast ?_
      have o : offsets P c i B = (padAt c.loads c.i B + i * 512, 512, 1) := by simp [offsets, er, np, u, classOf]
      have k : classAt (.L n) = .Wide := rfl
      rw [bang_range _ (show 256 * i + a < _ by omega), bang_range _ ha]
      simp only [spotAt, o, er, k, e, SeedEngineFirm.wideAt, show 16 < 22 by omega, if_true]
      rw [bang_range _ (show 2 * a < _ by omega), bang_range _ (show 2 * a + 1 < _ by omega), mul_comm _ (2 ^ 16)]
      exact congrArg₂ (· + ·) (congrArg _ (by omega)) (congrArg _ (congrArg _ (by omega))), trivial⟩ }

/-! ## Bundles -/
def Exact.bundled (E : Exact C P ring S) (F : Point (deg P) ring S) (lanes : F.toLane = E.A) (J : F.S = E.J) (pick : ∀ w, E.ψ (E.A.ρ w) = C.pick w)
    (planes : F.planes = if ring = .Bit ∨ ∃ n, ring = .Z n then deg P else 1) (root : ∀ b < F.planes, E.ψ (F.z ^ b) = C.z ^ b)
    (cover : ∀ setup key rid g r B (c : Carrier) i, c.load.ring = ring → c.load.Packed → 0 < c.load.count →
      (F.planes = 1 → c.first + i < c.load.count) → (E.A.get (coverRow P c.load (coverAt (deg P) c.loads c.i)
        (padValue key (padInput setup r g (classAt ring) B) (classAt ring))) ((c.first + i) % c.load.count),
        valueAt' C ring setup key (spotAt P rid g r c i B)) ∈ image E.ψ E.J) : Bundled C P ring S :=
  { E.sight with
    F, lanes, planes, cover, root := fun b h => ⟨root b h, J ▸ pow_mem F.root b⟩, within := fun h => J ▸ h.2
    zeros := fun σ U j => ⟨pick _, by have := zeros_in F (t := P.terms) rfl σ none U ((F.sites _ rfl).1 j); rwa [lanes, J] at this⟩
    indicator := fun σ j s _ _ => ⟨pick _, by have := indicator_in F (t := P.terms) rfl σ j s; rwa [lanes, J] at this⟩ }
variable (hP : Valid P.terms)
def bundledBit (A : Algebra (deadK (deg P)) P) : Bundled (deadK (deg P)) P .Bit K :=
  (exactBit hP A).bundled (Honest.Rows.onK (degree_of hP).1) rfl rfl (fun _ => rfl) (if_pos (.inl rfl)).symm (fun _ _ => rfl)
    fun setup key rid g r B c i e pk h0 _ => by
      have hm : Degree (deg P) := (degree_of hP).1
      have l : (exactBit hP A).A.get (coverRow P c.load (coverAt (deg P) c.loads c.i) (padValue key (padInput setup r g (classAt .Bit) B) (classAt .Bit)))
          ((c.first + i) % c.load.count) = ∑ b ∈ range (deg P), bitK ((padValue key (padInput setup r g (classAt .Bit) B) (classAt .Bit)
            ((b * c.load.count + (c.first + i) % c.load.count) / 8)).testBit ((b * c.load.count + (c.first + i) % c.load.count) % 8)) * zeta (deg P) ^ b := by
        simp only [coverRow, e]; exact range_get _ (Nat.mod_lt _ h0)
      refine mem_image.2 ⟨?_, by rw [l]; exact Lies.sum fun i _ => (Lies.bit hm _).mul hm ((Lies.zeta hm).pow hm i)⟩
      rw [bit_value (by simp [spotAt, e, classAt, classOf])]
      refine l.trans ?_
      simp only [spotAt, offsets, e, pk, classOf, and_self, if_true, add_comm ((c.first + i) % c.load.count)]
      rfl
def bundledQ (A : Algebra deadF P) : Bundled deadF P .Residue Fq :=
  (exactQ A).bundled (Honest.Rows.onQ (degree_of hP).1) rfl rfl (fun _ => rfl) (if_neg (by simp)).symm
    (fun b h => by rw [show b = 0 from Nat.lt_one_iff.1 h, pow_zero, pow_zero, map_one]) fun setup key rid g r B c i e pk h0 h => ⟨by
      rw [one_long (by simp [spotAt, e, classAt, classOf]) (by simp [spotAt, offsets, e, classOf]), Nat.mod_eq_of_lt (h rfl)]
      simp only [coverRow, e]
      refine congrArg inF ((range_get _ (h rfl)).trans ?_)
      simp [spotAt, offsets, e, pk, classOf, classAt], trivial⟩
def bundledS (A : Algebra deadP P) : Bundled deadP P .Short Fs :=
  (exactS A).bundled (Honest.Rows.onS (degree_of hP).1) rfl rfl (fun _ => rfl) (if_neg (by simp)).symm
    (fun b h => by rw [show b = 0 from Nat.lt_one_iff.1 h, pow_zero, pow_zero, map_one]) fun setup key rid g r B c i e pk h0 h => ⟨by
      rw [one_short (by simp [spotAt, e, classAt, classOf]) (by simp [spotAt, offsets, e, classOf]), Nat.mod_eq_of_lt (h rfl)]
      simp only [coverRow, e]
      refine congrArg inP ((range_get _ (h rfl)).trans ?_)
      simp [spotAt, offsets, e, pk, classOf, classAt], trivial⟩

end Refine.SeedEngineFirm.Dispute
