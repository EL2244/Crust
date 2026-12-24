import Sylvanite.Proof.Math.Passwords.LimitNoted
/-! A malicious service, where the OPRF's term is statistical, in the forms that the ledgers need. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc Nizk Harden Quantum Classical
variable {Leak : Type} {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {T : Final.Setting C (proofs C.hashes c k)}
  (hard : Stretch → Bytes → Bytes → Bytes) (shape : Bytes → Option Pw.Shape) (r : ℕ)

/-- What `Blinded` is made of. -/
def Harden.Unseen {M} (Γ : Played M Leak) (o : Oprf M Leak) (work : Budget → ℕ) (δ : ℕ → ℝ≥0∞) : Prop :=
  Oblivious Γ shape o work (fun _ => δ) ∧ Unveiled Γ shape o work δ ∧ Binding Γ shape work fun _ => δ

/-! ### Classical -/
section
variable {S : Scheme Bytes H Leak} {X a b fits} {φ : Count → ℕ × ℕ → Env Rom free Leak Bool → ℝ≥0∞} {ε : Count → ℕ → ℝ≥0∞}
  (z : ∀ n g Z, Calls Z Call.keyed 0 → φ n g Z = 0)
include z

theorem unseen_free (h : RomNear hard S a b false (oprfOf hard fits fun n g t Z => φ n g Z + ε n t) X) (h1 : S.nOut = 1)
    (hb : Binding (M := Rom) (fun g => g.play S hard) shape (rogueWork a b) fun _ T => 2 * (T ^ 2 / 2 ^ num(digestBits) : ℝ≥0∞)) :
    Unseen shape (fun g => g.play S hard) (plainly fits ε) (rogueWork a b) (romErr 0) := by
  let _ := Raid.Channel.closed
  obtain ⟨x, y, w⟩ := (h.hardening (off := false) nofun h1 h hb).1.2
  refine ⟨fun A b t c => ?_, fun d A b t hd c h0 => ?_, w⟩
  · simpa only [Oprf.at', oprfOf, Pw.plainly, z _ _ _ (oblivious_keyless hard shape _ A), zero_add] using x A b t c
  · have e := fun v => env_keyless hard (Obl.unveiled_costed shape d v _) (by rintro (_ | _ | _ | _ | _) <;> rfl) A
    simpa only [Oprf.at', oprfOf, Pw.plainly, z _ _ _ (e _), zero_add] using y d A b t hd c h0

theorem unseen_tried (h : RomNear hard S a b true ((oprfOf hard fits fun n g t Z => φ n g Z + ε n t).tried hard r) X)
    (h1 : S.nOut = 1)
    (hb : Binding (M := Rom) (fun g => g.play S hard) shape (rogueWork a b) fun _ T => 2 * (T ^ 2 / 2 ^ num(digestBits) : ℝ≥0∞)) :
    Unseen shape (fun g => g.play S hard) ((plainly fits ε).tried hard r) (rogueWork a b) (romErr 0) := by
  let _ := Raid.Channel.closed
  obtain ⟨x, y, w⟩ := (h.hardening (off := false) nofun h1 h hb).1.2
  refine ⟨fun A b t c => ?_, fun d A b t hd c h0 => ?_, w⟩
  · simpa only [Oprf.at', Oprf.tried, oprfOf, Pw.plainly, z _ _ _ (oblivious_keyless hard shape _ A), zero_add] using x A b t c
  · have e := fun v => env_keyless hard (Obl.unveiled_costed shape d v _) (by rintro (_ | _ | _ | _ | _) <;> rfl) A
    simpa only [Oprf.at', Oprf.tried, oprfOf, Pw.plainly, z _ _ _ (e _), zero_add] using y d A b t hd c h0

theorem rogue_tried (h : RomNear hard S a b true ((oprfOf hard fits fun n g t Z => φ n g Z + ε n t).tried hard r) X)
    (h1 : S.nOut = 1)
    (hb : Binding (M := Rom) (fun g => g.play S hard) shape (rogueWork a b) fun _ T => 2 * (T ^ 2 / 2 ^ num(digestBits) : ℝ≥0∞)) :
    Undeniable (fun g => g.play S hard) shape ((plainly fits ε).tried hard r) ∧
    Unseen shape (fun g => g.play S hard) ((plainly fits ε).tried hard r) (rogueWork a b) (romErr 0) :=
  ⟨(undeniable_of (h.worlds (off := false) nofun)).congr rfl fun A _ _ _ => by
    have e := fun n g => z n g (env hard (denying shape) A) (rogue_keyless hard shape _ A)
    simp only [Oprf.at', Oprf.tried, oprfOf, Pw.plainly, e, zero_add], unseen_tried hard shape r z h h1 hb⟩
end

section
variable [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] {setup} {κ : Numbers}

section
variable (s : Supplies T setup κ) (f : ℕ → Leak)
include s

private theorem forged_zero {Z : Env Rom free Leak Bool} (h : Calls Z Call.keyed 0) (l q m) : forged s f l q m Z = 0 :=
  forger_keyless _ _ _ _ _ _ (seen_keyless f _ h)

theorem unseen_plain (h₁ : P.nMain = 1) : Unseen shape (fun g => g.play (specOf T f) hard)
    (plainly (fun n g t => ucWork n g.1 n.finish ≤ t) (ucStat κ)) (rogueWork (2 ^ 31) (2 ^ 42)) (romErr 0) :=
  have h := omuSim_plain s f hard h₁
  unseen_free hard shape (fun _ _ _ z => forged_zero s f z ..) ⟨h.1, h.2.2⟩ h₁
    (binding_spec f hard s.std (by norm_num) (by norm_num) Pointwise.rom terms_rom collB_rom searchB_rom)

variable (hd : T.sch.DevCore T.sim T.model fun lim qH _ _ qF => lim / 2 ^ κ.e + 2 * (lim + qH + qF : ℕ) ^ 2 / 2 ^ num(digestBits))
include hd

private theorem omuAt {n : Count} {g : ℕ × ℕ} {t} (ok : ucWork n g.1 0 + n.finish ≤ t) :
    NearbyAt (specOf T f) ((lazySim T).mapLeak f) true n g fun R Z =>
      forged s f R (n.hash + g.1) 0 Z + (ucStat κ n t + R / 2 ^ κ.e) := fun R Z x w c _ => by
  obtain ⟨w, c⟩ := seen_within f (fun b e => (wider s.std b e).1) w c
  rw [ucAdv, real_seen' s f fun b e => (wider s.std b e).1, ideal_seen' f fun b e => (wider s.std b e).1]
  exact ((s.cores fun _ e => e).verifiable_omu w c _ (s.clients.devFull s.std.agrees hd _)
    ((Nat.add_le_add_left x _).trans ok)).trans_eq (add_assoc ..)

theorem rogue_tried_plain (h₁ : P.nMain = 1) :
    let o := (plainly (fun n g t => ucWork n g.1 0 + n.finish ≤ t) fun n t => ucStat κ n t + n.finish / 2 ^ κ.e).tried hard r
    Undeniable (fun g => g.play (specOf T f) hard) shape o ∧
    Unseen shape (fun g => g.play (specOf T f) hard) o (rogueWork (2 ^ 31) (2 ^ 42)) (romErr 0) :=
  rogue_tried hard shape r (φ := fun n g => forged s f n.finish (n.hash + g.1) 0) (fun _ _ _ z => forged_zero s f z ..)
    ⟨steps_rom s.std f, fun _ _ _ ok _ => (omuAt s f hd ok).close hard r fun _ => ideal_upRom ..⟩ h₁
    (binding_spec f hard s.std (by norm_num) (by norm_num) Pointwise.rom terms_rom collB_rom searchB_rom)

end

end

/-! ### Quantum -/
variable (s : Std T) {M : Reg Bytes} {κ : Numbers} {a b : ℕ} {c' : Uc.SimQ → ℕ}

/-- The environment makes no key. -/
private def NoKey {fr} {L} (E : Env (Qrom M) fr L Bool) : Prop := Calls E (fun q => ((Uc.Call.srvCalls q).map Srv.wKey).sum) 0

private theorem undeniable_q {L} {Γ S R blank X fits} {o : Oprf (Qrom M) L} {ε : Count → ℕ × ℕ → ℕ → ℝ≥0∞}
    {ok : Env (Qrom M) free L Bool → Prop}
    (h : QromSim hard Γ S a b true ((oprfOf hard fits fun n g t E => if ok E then ε n g t else ⊤).tried hard r) Class.all
      (R := R) (blank := blank) X)
    (z : ∀ (n : Count) g E, Within E Uc.Call.srvCalls Uc.Call.cliCalls { n with key := 0 } → Calls E Uc.Call.wHash g → ok E)
    (f : o.fits = fits) (e : ∀ {G RG α} (g : Game G RG α) A, o.err g A = ε) : Undeniable Γ shape (o.tried hard r) :=
  (undeniable_of h.worlds).congr f fun A n _ hA => by
    have C : Covered (denying shape) Rogue.weights n.keys := rogue_covered ..
    simp only [Oprf.at', Oprf.tried, oprfOf, e, if_pos (z _ _ _ (C.keyless hard (fun _ => rfl) hA) (C.within hA).2)]

section
variable (f : ℕ → Leak) {X : Uc.QSim H Digest M ℕ} (hX : X.Costs a c') (hc : ∀ q, c' q ≤ callPrice b q)
  (h : QForeignLit (free := outside C) (α := Bool) (T.sch.lower T.β.lower) κ (fun _ => X) true)

variable (M κ) in
private noncomputable def stat : Count → ℕ × ℕ → ℕ → ℝ≥0∞ :=
  (qfreeOprf (Leak := Unit) M κ true).err (binding fun _ => none) (pure ())

include h in
private theorem foreignAt {n : Count} {g : ℕ × ℕ} {t} (ok : qfits n g t) :
    NearbyAt (specOf T f) (shown f (fun _ => X) n.key) true n g fun R Z =>
      if NoKey (seen f (wider s) Z) then stat M κ { n with finish := R } g t else ⊤ :=
  nearbyAt_shown s f (ε := fun R E => if NoKey E then stat M κ { n with finish := R } g t else ⊤) fun R E w c m => by
    split
    swap; · exact le_top
    rename_i z
    have := ok.1
    have := ok.2
    exact adv_of_amp (h R R E { n with key := 0 } (qlight n g) t ⟨{ w with key := z }, _, _, c, m,
      by simp only [qlight, qmixLight]; omega, by simp only [qmixWork, qucWork] at this ⊢; omega⟩ rfl fun _ => rfl)

include s hX hc h
theorem qundeniable_tried : Undeniable (M := Qrom M) (fun g => g.play (specOf T f) hard) shape
    ((qfreeOprf M κ true).tried hard r) :=
  undeniable_q hard shape r (a := a) (b := b) (X := shown f fun _ => X) (ok := fun Z => NoKey (seen f (wider s) Z))
    (ε := stat M κ) (fun _ _ _ ok _ => ⟨cost_mapLeak f (steps_qsim _ hX hc _),
      (foreignAt s f h ok).close hard r fun _ => ideal_up ..⟩) (fun _ _ _ w c => (seen_within f _ w c).1.key) rfl
    fun _ _ => rfl

end

end Sylvanite.Pw
