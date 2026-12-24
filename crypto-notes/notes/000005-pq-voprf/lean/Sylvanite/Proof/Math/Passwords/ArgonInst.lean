import Sylvanite.Proof.Math.Passwords.TwinNum
import Sylvanite.Proof.Math.Passwords.ArgonMain
import Sylvanite.Proof.Math.Passwords.InstNum
import Sylvanite.Proof.Math.Passwords.InstCore
import Sylvanite.Proof.Math.Passwords.InstRaid
import Sylvanite.Proof.Math.Quantum.KdfSuites
/-! The claim with Argon2id as a random oracle, from a classical simulation theorem. -/
open ENNReal
namespace Sylvanite.Pw.Raid.Argon
open Harden Final Final.Model Final.Uc Sylvanite.Comp
variable [Channel]

variable {Leak G α : Type} {RG : G → Type} {M : Model Bytes H}

theorem withArgon_cost {K St SK β} {a : Price} {P : β → Prop} {c : Hon K St SK β} {n} (h : Sp a P c n) (t) :
    Sp a (fun o => P o.1) (c.sim withArgon t) n := by
  refine (SP.sim (fun _ => True) (fun q s _ => ?_) h trivial).mono fun _ e => e.1
  rcases q with _ | _ | _ | _
  case hard => exact (SP.coin _).mono (fun _ _ => ⟨trivial, trivial⟩) (Nat.zero_le _)
  all_goals exact (SP.ask _).map (fun _ e => ⟨e, trivial⟩) le_rfl

noncomputable def Covered.stretched {g : Game G RG α} {w U} (C : Covered g w U) : Covered g.stretched w.stretched U where
  v a := Sum.elim (C.v a) fun _ => 0
  u := Sum.elim C.u fun _ => 0
  costed a := have D := C.costed a
    { I := fun m s => D.I m s.1
      init := withArgon_cost D.init _
      step := by
        rintro (q | q) m s h
        · exact (withArgon_cost (D.step q m _ h) _).map (fun _ e => e) le_rfl
        · exact SP.map (SP.coin _) (fun _ _ => D.tick _ _ _ (by simpa using h)) le_rfl
      tick := fun _ _ _ h => h }
  u_le := by rintro (q | q); exacts [C.u_le q, le_rfl]
  none := by rintro (q | q); exacts [C.none q, rfl]
  gen := by rintro (q | q); exacts [C.gen q, le_rfl]
  eval := by rintro (q | q); exacts [C.eval q, Nat.zero_le _]
  load := by rintro (q | q); exacts [C.load q, Nat.zero_le _]
  start := by rintro (q | q); exacts [C.start q, Nat.zero_le _]
  fin := by rintro (q | q); exacts [C.fin q, Nat.zero_le _]
  corrupt := by rintro (q | q); exacts [C.corrupt q, Nat.zero_le _]
  block := by rintro (q | q); exacts [C.block q, Nat.zero_le _]

theorem plain_encD : Plain (Effect.rom Digest) encD := by
  refine ⟨encD_injective, ?_, inferInstanceAs (IsEmpty Empty)⟩
  rw [← Sylvanite.Final.map_digest_unif, PMF.map_comp, ← map_first (n := num(digestBytes)) (by decide)]
  rfl

theorem small_le {t q T : ℕ} (h : t + 2 ≤ T) (hq : 4 * q + 1 ≤ t) :
    2 * small Loss.rom (fun T => (T + 2) ^ 2 * (1 / 2 ^ num(digestBits))) t q + q / 2 ^ num(digestBits) ≤ argErr q T := by
  have e1 (T : ℝ≥0∞) : T / 2 ^ num(digestBits - 5) = 32 * (T / 2 ^ num(digestBits)) := by rw [halves T 5 num(digestBits - 5)]; norm_num
  have e2 (T : ℝ≥0∞) : T / 2 ^ 254 = 4 * (T / 2 ^ 256) := by rw [halves T 2 254]; norm_num
  have a : (t : ℝ≥0∞) + 2 ≤ T := by exact_mod_cast h
  have a₀ : (t : ℝ≥0∞) ≤ T := le_self_add.trans a
  have b : ((4 * q : ℕ) : ℝ≥0∞) + 1 ≤ T := by exact_mod_cast (by omega : 4 * q + 1 ≤ T)
  have d : (q : ℝ≥0∞) ^ 2 ≤ (q + 1) * T := by
    rw [sq]; gcongr; exacts [le_self_add, by exact_mod_cast (by omega)]
  have f : (t : ℝ≥0∞) + 1 ≤ T ^ 2 := by exact_mod_cast (by nlinarith : t + 1 ≤ T ^ 2)
  have k : (q : ℝ≥0∞) ≤ T ^ 2 := by exact_mod_cast (by nlinarith : q ≤ T ^ 2)
  rw [argErr, e1, e2]
  calc _ ≤ 2 * (2 * (T * (T * (1 / 2 ^ num(digestBits))) + T ^ 2 * (1 / 2 ^ num(digestBits))) + T ^ 2 / 2 ^ num(digestBits) +
        (T ^ 2 / 2 ^ num(digestBits) + T ^ 2 * (1 / 2 ^ num(digestBits)) + T ^ 2 * (1 / 2 ^ num(digestBits))) + (q + 1) * T / (2 ^ 256 : ℝ≥0∞)) + T ^ 2 / 2 ^ num(digestBits) := by
        gcongr 2 * ?_ + ?_
        · simp only [small, Raid.hide, clash, Loss.rom]; gcongr
        · gcongr
    _ = 2 * ((q + 1) * T / 2 ^ 256) + 17 * (T ^ 2 / 2 ^ num(digestBits)) := by simp only [div_eq_mul_inv]; ring
    _ ≤ _ := by gcongr <;> norm_num

variable {shape} {Γ : Played M Leak} {S : Scheme Bytes H Leak} {hard : Stretch → Bytes → Bytes → Bytes} {a c : ℕ}
  {ver : Bool} {o : Oprf M Leak}

theorem abounded {A : Adv M Leak (Op ⊕ Arg) (SumR Op.Ans fun _ => Bytes) α} {b m}
    (h : Op.weights.stretched.Bounds A b) (hm : Stretching A m) : ABounded A (b.hash + m) b.calls :=
  ⟨(h.hash.add hm).mono_weight (by rintro (_ | (_ | _) | _) <;> simp),
    h.calls.mono_weight (by rintro (_ | (_ | _) | _) <;> simp [Weights.stretched, Op.weights])⟩

/-- **Argon2id**: the claim holds for a scheme with one output per request, given a classical simulator of
bounded steps under which the games as played are close to the ideal world. -/
theorem stretched_near [Raid.Ver shape ver] (h1 : S.nOut = 1) {X : Uc.Simulator M (Uc.World.rom Bytes H encD) Leak}
    (s : Steps X a c) (N : ∀ n k T, o.fits n k T → 0 < n.key → Close' Class.all Γ hard S (upSimRom X) ver o n k T) :
    Stretched Γ shape o (argWork a c) romTwin argErr := by
  have st : Setting (Effect.rom Digest) encD _ S (upSimRom X) Loss.rom a c := ⟨laws_rom _, reg_encD, h1, s.rom.flat⟩
  have ge : ∀ x q, 4 * q + 1 ≤ rtotal (2 * a + 2) (2 * c) x q := fun x q => by unfold rtotal; nlinarith
  have hP := collP_rom (blank := Classical.arbitrary Digest) reg_encD
  refine ⟨fun r g p A b m T hm ⟨hA, f⟩ => ?_, fun r g p A b m T hm ⟨hA, f⟩ => ?_, fun r g p A b m T hm ⟨hA, f⟩ => ?_⟩
  · refine one_le (N _ _ _ f hA.pos rfl rfl (stretched_linear (guessing_linear _ _ _ _ _))
      trivial (Covered.stretched (raid_covered ..)) hA) ((guessing_hybrid st hP plain_encD (abounded hA hm)).trans ?_)
    refine add_le_add (add_le_add le_rfl (twin_rom le_rfl)) (le_trans ?_ (small_le le_rfl (ge ..)))
    rw [two_mul (small ..)]; exact le_self_add.trans le_self_add
  · have k := fun b' b'' => sealed_le_hybrid (hard := hard) (ver := ver) (shape := shape) (rates := r) (off := true)
      (g := g) (p := p) st hP plain_encD (abounded hA hm) b' b''
    refine two_le (N _ _ _ f hA.pos rfl rfl (stretched_linear (sealed_linear _ _ _ _ _ _))
      trivial (Covered.stretched (raid_covered ..)) hA) (N _ _ _ f hA.pos rfl rfl (stretched_linear (sealed_linear _ _ _ _ _ _))
      trivial (Covered.stretched (raid_covered ..)) hA) ((sup_le (tsub_le_iff_left.2 (k ..)) (tsub_le_iff_left.2 (k ..))).trans ?_)
    exact add_le_add (add_le_add le_rfl (twin_rom le_rfl)) (le_self_add.trans (small_le le_rfl (ge ..)))
  · refine one_le (N _ _ _ f hA.pos rfl rfl (stretched_linear (forging_linear _ _ _ _ _))
      trivial (Covered.stretched (raid_covered ..)) hA) ((forging_hybrid st hP plain_encD (abounded hA hm)).trans ?_)
    rw [add_assoc]
    refine add_le_add (add_le_add le_rfl (twin_rom le_rfl)) (le_trans ?_ (small_le le_rfl (ge ..)))
    rw [two_mul (small ..)]; exact add_le_add le_self_add le_rfl

theorem stretched_rom [Raid.Ver shape ver] (h1 : S.nOut = 1) (h : RomSim hard Γ S a c ver o) :
    Stretched Γ shape o (argWork a c) romTwin argErr := have ⟨_, s, _, N⟩ := h; stretched_near h1 s N

end Sylvanite.Pw.Raid.Argon
