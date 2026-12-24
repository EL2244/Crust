import Refine.Yedoma.Proof.Code.View
import Refine.SeedEngine.Proof.Run.Gifts
import Refine.SeedEngine.Proof.After.Caller
/-! # The calls that give values -/
noncomputable section
namespace Refine.Yedoma.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Classical Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open _root_.seed_engine.program (Plan Wire Public Place)
variable {aes : Cipher} {x : Seen} {y : Party} {w : Wire} {z : Node} {u : Public} {v : Shown}

/-! ## The duties of the caller -/
theorem At.until (a : At y x) {r : ℕ} (h : x.Until r) : y.Until r := ⟨.inl ((a.is .ready).2 h.1), a.2.2.2.2 ▸ h.2⟩
theorem At.mayGive (a : At y x) (hz : x.net.node w = some z) (m : z.made = .given) (h : x.Until z.ready) : y.MayGive w.val z.ring z.count := by
  obtain ⟨wire, -, -, ready, -, comes⟩ := a.1.plan.1.nodes w z hz
  simp only [Comes, m] at comes
  exact ⟨wire, comes.1, ready ▸ a.until h⟩
theorem At.mayEnter (a : At y x) (hz : x.net.node w = some z) (k : x.Knows z)
    (h : z.made = .ofSet ∧ x.Until z.ready ∨ z.made = .input ∧ 1 ≤ z.ready ∧ x.Until (z.ready - 1)) : y.MayEnter w.val z.ring z.count := by
  obtain ⟨wire, -, -, ready, -, comes⟩ := a.1.plan.1.nodes w z hz
  rcases h with ⟨m, h⟩ | ⟨m, one, h⟩ <;> simp only [Comes, m] at comes
  · obtain ⟨⟨U, op⟩, known⟩ := comes
    exact ⟨wire, by rw [Knows, known, a.2.2.1]; exact k, by rw [op, ready]; exact a.until h⟩
  · exact ⟨wire, by rw [Knows, comes.2.1, a.2.2.1]; exact k, by rw [comes.1, ready]; exact ⟨one, a.until h⟩⟩
theorem At.mayShow (a : At y x) (hv : x.net.shown u = some v) (re : v.reply = false) (h : x.Until v.ready) :
    (v.ring = .Bit → y.MayShow u.val v.count) ∧ (v.ring = .Residue → y.MayPick u.val v.count) := by
  obtain ⟨lt, ring, count, -, ready, given, -⟩ := a.1.plan.1.shown u v hv
  rw [re] at given
  exact ⟨fun e => ⟨⟨lt, ring.trans e, count, not_picks (by simp [ring, e])⟩, given, ready ▸ a.until h⟩,
    fun e => ⟨lt, ⟨given, ring.trans e⟩, count, ready ▸ a.until h⟩⟩

/-! ## Words -/
theorem small_val {α : Type} {l : List α} (h : l.length < lanes) : (vec l).val = l := vec_val (h.le.trans lanes_le)
theorem words_val {l : List ℕ} (h : l.length < lanes) : (vec (l.map word32)).val = l.map word32 := small_val (by simpa using h)
theorem words_lt {l : List ℕ} {m : ℕ} (h : ∀ a ∈ l, a < m) (hm : m ≤ 2 ^ 32) : ∀ a ∈ l.map word32, a.val < m := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  exact (word32_val ((h b hb).trans_le hm)).symm ▸ h b hb
theorem modulus_le (r) : modulus r ≤ 2 ^ 32 := by unfold modulus; split <;> simp [Common.q]

/-! ## A gift keeps what the caller sees -/
variable [seed_engine.Ext] {f : seed_engine.run.Run → Result seed_engine.run.Run} {fits : Prop}
theorem kept (hf : fits)
    (batch : x.net.run = false → ∀ r y, At y x → Batch.Runs r y → f r ⦃ r' => ∃ y', Batch.Runs r' y' ∧ Gift y y' ⦄)
    (run : x.net.run = true → ∀ r (y : Online), At y.toParty x → Drives r y → f r ⦃ r' => ∃ y', Drives r' y' ∧ y.Gift y' ⦄) :
    (sight aes).Plays x (changes fits f) fun _ r => (sight aes).Runs r x := by
  intro r h
  rcases runs_cases h with ⟨b, y, h, R, a⟩ | ⟨b, y, h, R, a⟩
  · obtain ⟨r', e, y', R', g⟩ := changes_of hf (batch b r y a R)
    exact ⟨_, r', e, in_batch b (.gift y y' h g) R' (by cases g <;> exact a)⟩
  · obtain ⟨r', e, y', R', g⟩ := changes_of hf (run b r y a R)
    exact ⟨_, r', e, in_run b (.gift y y' h g) R' (by cases g <;> exact a)⟩
section
omit [seed_engine.Ext]
variable {P : Plan} {s : seed_engine.store.Store} {m : Mem} {i c : ℕ} {ring : Batch.Ring} {a : Vec}
theorem point_at (S : Stands P s { m with points := Function.update m.points i a }) (h : IsWire P i ring c) : ∃ d, IsVec (deg P) (deg P) ring c d a :=
  ⟨_, by simpa [h.2.1, h.2.2] using S.point h.1⟩
theorem value_at (S : Stands P s { m with values := Function.update m.values i a }) (h : IsWire P i ring c) : ∃ d, IsVec (deg P) 1 ring c d a :=
  ⟨_, by simpa [h.2.1, h.2.2] using S.value h.1⟩
theorem public_at (S : Stands P s { m with publics := Function.update m.publics i a }) (h : IsShown P i ring c) : ∃ d, IsVec (deg P) 1 ring c d a :=
  ⟨_, by simpa [h.2.1, h.2.2.1] using S.publics.at h.1 h.2.2.2⟩
theorem handed_at (S : Stands P s { m with handed := Function.update m.handed i a }) (h : i < P.steps.val.length) :
    ∃ d, IsVec (deg P) 1 (step P i).ring (step P i).count.val d a := ⟨_, by simpa using S.hand h⟩
theorem give_batch {call : Result seed_engine.run.Run} (may : y.MayGive i ring c) (h : call ⦃ r' => Batch.Runs r' (y.give i a) ⦄)
    (t : a.There) (nz : ∀ h l, a ≠ .two h l) : call ⦃ r' => ∃ y', Batch.Runs r' y' ∧ Gift y y' ⦄ :=
  spec_mono h fun _ R => let ⟨d, is⟩ := point_at R.store may.1; ⟨_, R, .give i ring c d a may is t fun h l e => absurd e (nz h l)⟩
theorem give_run {y : Online} {call : Result seed_engine.run.Run} (may : y.MayGive i ring c) (h : call ⦃ r' => Drives r' (y.give i a) ⦄)
    (t : a.There) (nz : ∀ h l, a ≠ .two h l) : call ⦃ r' => ∃ y', Drives r' y' ∧ y.Gift y' ⦄ :=
  spec_mono h fun _ R => let ⟨d, is⟩ := point_at R.store may.1; ⟨_, R, .give i ring c d a may is t fun h l e => absurd e (nz h l)⟩
end

/-! ## The laws -/
open Play
variable (W : Words64)
include W
theorem gives (hz : x.net.node w = some z) (hc : z.count < lanes) :
    (∀ l, z.ring = .Bit → z.made = .given → x.Until z.ready → l.length = degreeOf x.net.terms * ((z.count + 63) / 64) → l.length < lanes →
      (sight aes).Plays x (giveBits w l) fun _ r => (sight aes).Runs r x) ∧
    (∀ l, z.ring = .Residue ∨ z.ring = .Short → z.made = .given → x.Until z.ready → l.length = z.count → (∀ a ∈ l, a < modulus z.ring) →
      (sight aes).Plays x (giveResidues w l) fun _ r => (sight aes).Runs r x) ∧
    ∀ l, z.ring = .Bit → x.Knows z → z.made = .ofSet ∧ x.Until z.ready ∨ z.made = .input ∧ 1 ≤ z.ready ∧ x.Until (z.ready - 1) →
      l.length = (z.count + 63) / 64 → (sight aes).Plays x (enterBits w l) fun _ r => (sight aes).Runs r x := by
  refine ⟨fun l ring m u len small => ?_, fun l ring m u len lt => ?_, fun l ring k c len => ?_⟩
  · have len' {y : Party} (a : At y x) : (vec l).val.length = deg y.plan * ((z.count + 63) / 64) := by
      rw [small_val small, deg, a.1.plan.1.fixed.1, len]
    refine kept small (fun b r y a R => ?_) fun b r y a R => ?_ <;> have may := ring ▸ a.mayGive hz m u
    · exact give_batch may (((takesGifts_holds W r y (a.1.batch b).1 R w z.count).1 _).1 may (len' a)) nofun nofun
    · exact give_run may ((((After.servesCaller_holds W r y R w).1 z.count).1 _).1 may (len' a)) nofun nofun
  · have small : l.length < lanes := len ▸ hc
    have len' : (vec (l.map word32)).val.length = z.count := by simpa [words_val small] using len
    have red := words_val small ▸ words_lt lt (modulus_le _)
    refine kept ⟨small, fun a ha => (lt a ha).trans_le (modulus_le _)⟩ (fun b r y a R => ?_) fun b r y a R => ?_ <;>
      have may := a.mayGive hz m u <;> rcases ring with ring | ring <;> rw [ring] at may red
    · exact give_batch may (((takesGifts_holds W r y (a.1.batch b).1 R w z.count).2.1 _ len' red).1 may) nofun nofun
    · exact give_batch may (((takesGifts_holds W r y (a.1.batch b).1 R w z.count).2.2.1 _ len').1 may red) nofun nofun
    · exact give_run may (((After.servesCaller_holds W r y R w).1 z.count).2.1 _ len' red may) nofun nofun
    · exact give_run may ((((After.servesCaller_holds W r y R w).1 z.count).2.2.1 _ len').1 may red) nofun nofun
  · have small : l.length < lanes := len ▸ part hc
    refine kept small (fun b r y a R => ?_) fun b r y a R => ?_
    · have may := ring ▸ a.mayEnter hz k c
      refine spec_mono ((((takesGifts_holds W r y (a.1.batch b).1 R w z.count).1 _).2.1 (by rw [small_val small, len])).2 may) fun _ R => ?_
      exact let ⟨d, is⟩ := value_at R.store may.1; ⟨_, R, .enter _ _ _ d _ may is nofun⟩
    · have := ((a.1.run b).2.2.2.2 w z hz).2
      rcases c with c | c <;> simp [c.1] at this
theorem shows (hv : x.net.shown u = some v) (re : v.reply = false) (hc : v.count < lanes) (h : x.Until v.ready) :
    (∀ l, v.ring = .Bit → l.length = (v.count + 63) / 64 → (sight aes).Plays x (givePublic u l) fun _ r => (sight aes).Runs r x) ∧
    ∀ l, v.ring = .Residue → l.length = v.count → Fit32 l → (sight aes).Plays x (givePicks u l) fun _ r => (sight aes).Runs r x := by
  refine ⟨fun l ring len => ?_, fun l ring len fit => ?_⟩
  · have small : l.length < lanes := len ▸ part hc
    have len' : (vec l).val.length = (v.count + 63) / 64 := by rw [small_val small, len]
    refine kept small (fun b r y a R => ?_) fun b r y a R => ?_ <;> have may := (a.mayShow hv re h).1 ring
    · refine spec_mono ((((takesGifts_holds W r y (a.1.batch b).1 R u v.count).1 _).2.1 len').1 may) fun _ R => ?_
      exact let ⟨d, is⟩ := public_at R.store may.1; ⟨_, R, .show _ _ d _ may is nofun⟩
    · refine spec_mono ((((After.servesCaller_holds W r y R u).1 v.count).1 _).2 len' may) fun _ R => ?_
      exact let ⟨d, is⟩ := public_at R.store may.1; ⟨_, R, .show _ _ d _ may is nofun⟩
  · have len' : (vec (l.map word32)).val.length = v.count := by simpa [words_val fit.1] using len
    refine kept fit (fun b r y a R => ?_) fun b r y a R => ?_ <;> have may := (a.mayShow hv re h).2 ring
    · exact spec_mono (((takesGifts_holds W r y (a.1.batch b).1 R u v.count).2.2.1 _ len').2 may) fun _ R => ⟨_, R, .picks _ _ (len' ▸ may)⟩
    · exact spec_mono ((((After.servesCaller_holds W r y R u).1 v.count).2.2.1 _ len').2 may) fun _ R => ⟨_, R, .picks _ _ (len' ▸ may)⟩
theorem hands {p : Place} {c k : ℕ} {l : List ℕ} (hp : x.net.sum p = some (c, k)) (hc : c < lanes) (h : x.Until (k - 1)) (len : l.length = c)
    (lt : ∀ a ∈ l, a < Common.q) : (sight aes).Plays x (handResidues p l) fun _ r => (sight aes).Runs r x := by
  have small : l.length < lanes := len ▸ hc
  refine kept ⟨small, fun a ha => (lt a ha).trans (by decide)⟩ (fun b r y a R => ?_) fun b r y a R => ?_
  · obtain ⟨⟨lt', kind, ring, count⟩, round⟩ := a.1.plan.1.sums p _ hp
    have may : y.MayHand p.val .Residue c := ⟨lt', ring, count, round ▸ a.until h, by rw [kind]; trivial⟩
    refine spec_mono (((takesGifts_holds W r y (a.1.batch b).1 R p c).2.1 _ (by simpa [words_val small] using len)
      ((words_val small).symm ▸ words_lt lt (by decide))).2.2 may) fun _ R => ?_
    obtain ⟨d, is⟩ := handed_at (P := y.plan) R.store lt'
    rw [ring, count] at is
    exact ⟨_, R, .hand _ _ _ d _ may is nofun⟩
  · rw [(a.1.run b).2.2.2.1 p] at hp; cases hp

end Refine.Yedoma.Joined
