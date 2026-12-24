import Refine.GraupelReshare.Witness.GameStatement
import Refine.GraupelReshare.Witness.Setting
/-! # A deployment of the game for each circuit that returns -/
noncomputable section
namespace Refine.GraupelReshare.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.Graupel
  Refine.GraupelFhe Finset Function
open Refine.Graupel.Witness (ext ext_spec reading hashOf hashOf_standard evaluatorOf loadOf engine_exists)

def withTable (W : Tables) : graupel_reshare.Ext := { Hash.own calls with toExt := ext reading W.signing }
def callsAt (W : Tables) : graupel_reshare.Ext :=
  { withTable W with hash_reshare_weights := (Hash.tables (withTable W) W).choose }
theorem prf_base : (fun k x => Hash.exists_prf.choose k (.base x)) = Refine.Graupel.Hash.standardPrf :=
  funext fun k => funext fun x => Hash.exists_prf.choose_spec k (.base x)
variable {C B A : Type} (K : graupel.assembled.Circuit C B A) (c : Table → C) (R : Returns K c reading)
abbrev signingOf := Refine.Graupel.Witness.deploymentOf K c reading R 2 3 (by decide)
set_option maxRecDepth 20000 in
def deploymentOf : Deployment where
  E := evaluatorOf K c reading
  L := line
  sizes _ := by simp [line]
  short := by simp [line]
  M := kem
  valid _ := trivial
  σ := reading
  F := ⟨Sum.elim (hashOf K c reading) runHash, Hash.exists_prf.choose⟩
  X := callsAt
  oracles W := (signingOf K c R).oracles W.signing
  hashes W := (signingOf K c R).hashes W.signing
  prfs W := by
    show Refine.Graupel.Prfs _ (fun k x => Hash.exists_prf.choose k (.base x))
    rw [prf_base]; exact (signingOf K c R).prfs W.signing
  R := (signingOf K c R).R
  reports W := (signingOf K c R).reports W.signing
  kems W := let h := setting.kems; ⟨h.1, h.2, h.3, h.4⟩
  runHashes W := let h := setting.hashes; ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩
  weighs W := (Hash.tables (withTable W) W).choose_spec
  runPrfs W := let h := setting.prfs; ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩
  I := graupel.assembled.Assembled.Insts.GraupelEngineEngine K
  load t := { loadOf K c reading R t with zero_rows := .from (List.ofFn fun z => cipher (zeroRow t z)) (by simp) }
  law t := by
    have l : Law (graupel.assembled.Assembled.Insts.GraupelEngineEngine K) (loadOf K c reading R t).engine
      (evaluatorOf K c reading) reading (hashOf K c reading) t := (engine_exists K c reading R t).choose_spec.2.some
    exact l
  ring t := (signingOf K c R).ring t
  signing t := (signingOf K c R).signing t
  zero t z := ⟨cipher (zeroRow t z), by fin_cases z <;> simp, (slots_of _).choose_spec, (slots_of _).choose_spec⟩
  key_id W t g x h1 h2 h3 := by
    show (ext reading W.signing).hash_key_id x ⦃ _ ⦄
    rw [(ext_spec (hashOf_standard K c reading) reading W.signing).2.2.2.1]
    exact Hash.group_id _ _ runHash_standard g x _ h1 (by rw [h2]; exact fixed_arr 64#usize _) h3
  file d _ t := 255 :: List.ofFn ((signingOf K c R).R (le 8 0 ++ List.ofFn d ++
    groupBytes (Refine.Graupel.Witness.group t.toPublished 2 3) ++ bytes (arr 64#usize 0).val))
  store d p := { Refine.Graupel.Witness.store { p with keys := update p.keys p.id 0 } with
    committee := arr 64#usize d, coin_key := ⟨arr 32#usize (p.keys p.id)⟩ }
  registered d p := ⟨fixed_arr 64#usize _, rfl, rfl, fixed_arr 64#usize _, rfl, fun hi => by
    show bytes (((Refine.Graupel.Witness.store { p with keys := update p.keys p.id 0 }).pair_keys.val.val.drop _).take 32) = _
    rw [bytes_take, bytes_drop, Refine.Graupel.Witness.store, Refine.Graupel.Witness.bytes_vec]
    refine row_piece _ _ _ ?_
    simp [hi]⟩
  stored d r W p hT hN hi hA hh := by
    obtain ⟨⟨a, b, c, e, g, -, -⟩, i⟩ := (signingOf K c R).stored W.signing { p with keys := update p.keys p.id 0 } hT hN hi hA hh
    refine ⟨⟨a, b, c, e, fun j hj hne => (update_of_ne hne 0 p.keys) ▸ g j hj hne, bytes_arr 32#usize _, ?_⟩, i⟩
    have hT : p.T = 2 := hT
    have hN : p.N = 3 := hN
    simp only [Refine.Graupel.Witness.store, if_true, reportBytes, hT, hN, bytes_arr]
    rfl
theorem names_agree (pub : Published) (T N : ℕ) (hT : T < 256) (hN : N < 256) :
    hashOf K c reading (.sharing pub T N) = runHash (.group pub T N 0) := by
  have e (n : ℕ) : byte (unbyte (Fin.ofNat 256 n)) = Fin.ofNat 256 n := by simp
  have z : bytes (arr 64#usize (0 : Digest)).val = List.ofFn (0 : Digest) := bytes_arr 64#usize _
  have k : bytes (Refine.Graupel.Witness.group pub T N).public_key.val = Hash.keyBytes pub :=
    (bytes_arr 1952#usize _).trans (ofFn_fix _ _ (Refine.Graupel.Witness.keyBytes_length pub))
  have g : groupBytes (Refine.Graupel.Witness.group pub T N) =
      List.ofFn (0 : Digest) ++ [.ofNat 256 T, .ofNat 256 N] ++ Hash.keyBytes pub ++ List.ofFn (0 : Digest) := by
    rw [groupBytes, k, ← e T, ← e N, ← z]; rfl
  rw [runHash_standard (.group pub T N 0) _ (if_pos ⟨hT, hN⟩), Pi.zero_apply, ← g]
  rfl
theorem standard : (deploymentOf K c R).Standard :=
  ⟨hashOf_standard K c reading, Hash.exists_prf.choose_spec,
    ⟨0, runHash_standard, fun _ => fixed_arr 64#usize _, names_agree K c⟩, fun _ h => if_pos h⟩
end Refine.GraupelReshare.Witness
