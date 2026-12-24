import Sylvanite.Proof.HeadlinePasswordsPorterOffline
import Sylvanite.Proof.HeadlinePasswordsPorterSealedOffline
import Sylvanite.Proof.Math.Passwords.Sure.YardLedger
import Sylvanite.Proof.Impl.Pw.YardLive
import Sylvanite.Proof.Impl.Pw.LimitPlay
import Sylvanite.Spec.Code.Pw.YardKept
/-! Guessing, forging and data keys behind honest failure counts: on the open channel the term for verifiability counts the
units that the ledgers can lose, not the logins. -/
open Aeneas Aeneas.Std sylvanite_pw ENNReal

namespace Sylvanite.Pw.Yard
open Final Limit Sylvanite.Comp
variable [Raid.Channel] {α : Type} (shape : Bytes → Option Shape) (rates : Rate × Rate) (tenant : Bytes) {r : Rate} {u t₀ t₁ : ℕ}
  (W : Window (r, r) t₀ t₁)

noncomputable def yardOff_sparing (win : ∀ {K St SK}, α → State K St SK → Prop) :
    ((yardOff shape rates tenant win).through (keeper r u t₀ t₁)).Sparing (units 1 r u t₀ t₁) :=
  sparing shape rates tenant W _ (fun _ => rfl) fun _ _ => ⟨_, Prod.snd, (id_map _).symm⟩

/-- Stand-ins change no number of the ledger. -/
theorem veiled_shape (tested real) (q : Op) (s : State ℕ ℕ ℕ × Veil) :
    ∃ (pre : Hon ℕ ℕ ℕ Bytes) (f : Bytes → q.Ans × State ℕ ℕ ℕ → q.Ans × State ℕ ℕ ℕ × Veil),
      (veiled shape rates tenant tested real q s = pre >>= fun x => f x <$> State.step shape rates tenant q s.1) ∧
      Deaf (fun _ => True) pre ∧ ∀ x o, q.written (f x o).1 = q.written o.1 := by
  obtain ⟨s, v⟩ := s
  cases q
  case enrol => exact ⟨Comp.ask (R := Call.Ans) (.rand 32), _, rfl, ⟨fun _ => rfl, fun _ => trivial⟩, fun _ _ => rfl⟩
  case answer => exact ⟨.pure [], fun _ => _, (pure_bind ..).symm, trivial, by rintro _ ⟨⟨_, _ | _⟩, _⟩ <;> rfl⟩
  case renew => exact ⟨.pure [], fun _ => _, (pure_bind ..).symm, trivial, fun _ _ => rfl⟩
  all_goals exact ⟨.pure [], fun _ o => (o.1, o.2, v), rfl, trivial, fun _ _ => rfl⟩

noncomputable def keptOff_sparing (tested real) (win : ∀ {K St SK}, α → State K St SK → Prop) :
    ((keptOff shape rates tenant tested real win).through (keeper r u t₀ t₁)).Sparing (units 1 r u t₀ t₁) where
  J m s := rooms r t₀ t₁ 1 (books s.1) ≤ m
  init := rooms_zero.le
  tick _ _ _ e := e
  step := by
    rintro ⟨q, l, now⟩ m ⟨L, s⟩ e
    obtain ⟨pre, f, z, d, w⟩ := veiled_shape shape rates tenant tested real (q.desk (holding r now (L l)))
      ((keptOff shape rates tenant tested real win).tick (q.desk (holding r now (L l))).toll s)
    have key : ((keptOff shape rates tenant tested real win).step (q.desk (holding r now (L l))) s).Spends missed (fun o m' =>
        rooms r t₀ t₁ 1 (books (Function.update L l (((q.desk (holding r now (L l))).written o.1).getLastD (L l)))) ≤ m') m := by
      refine (z.symm ▸ (d.spends m).bind ?_ : (veiled shape rates tenant tested real _ _).Spends missed _ m)
      rintro x _ ⟨rfl, -⟩
      refine (step_fate shape rates tenant q _ _ (fee_room W e)).map fun o m' y => ?_
      have a := y.1.room_le W
      have b := y.2
      rw [Impl.Pw.written_cast] at a
      rw [w]
      exact Nat.le_of_add_le_add_right (a.trans (e.trans b))
    simp only [Game.through, keeper]
    rw [sim_map, sim_ask, Functor.map_map]
    exact key.map fun o m' y => by dsimp only; rw [Impl.Pw.written_cast]; exact y

end Sylvanite.Pw.Yard

namespace Sylvanite.Impl.Pw.YardPlay
open Sylvanite.Pw Sylvanite.Pw.Yard Final Final.Model Code
variable [Pw.Raid.Channel] (X : Setting) {M : Model Bytes H} (N : M.Slices) (o : Oprf M (Option Bool)) (work : Budget → ℕ)
  (μ δ : ℕ → ℕ → ℝ≥0∞) (r : Rate) (u t₀ t₁ : ℕ)

theorem yardOff_kept {α} (rates) {tenant : Bytes} (ht : tenant.length < 2 ^ 20)
    (win : ∀ {K St SK}, α → Raid.Site K St SK → Option (Raid.Site K St SK) → Prop)
    (hg : (yardOff X.shapes (ratesV rates) tenant fun a s => win a s.book s.first).Linear) :
    X.Behind N (fun O => (onYardOff X rates tenant win O).kept r u t₀ t₁)
      (yardOff X.shapes (ratesV rates) tenant fun a s => win a s.book s.first) (keeper r u t₀ t₁) :=
  X.behind N hg (fun O => ⟨_, Follows.kept
    ((@yard_follows _ O (X.hs O) _ _ _ _ _ (X.spec O) _ ht (X.tame O) rates _ win).charged _
      fun _ _ _ h => have z := h.site
        { h with eq := by rw [h.eq]; rfl, site := ⟨rfl, z.secrets, z.keys, z.pw, z.cache, z.jobs, z.opened, z.made⟩ })
    (@small_holding _ (X.hs O).toHasher _ _ _ _ (X.host O) ((X.coins O).ans X.hard) rates tenant Unit (fun _ _ _ => false) r)
    fun q _ => @step_fit _ (X.hs O).toHasher _ _ _ _ _ _ rates tenant q _⟩)
    fun _ _ => by constructor <;> simp only [CodeGame.kept, onYardOff, CodeGame.charged, onYard, yard]

omit X N o work μ δ r u t₀ t₁ in
theorem veiled_fit [sylvanite_core.Hasher] {η K St SK : Type} (I : host.Host η K St SK) (ans : ∀ q : Call K St SK, η → q.Ans × η)
    (rates tenant tested real) (q : Op) (s : State K St SK × Veil) :
    ∀ y ∈ (veiled I ans rates tenant tested real q s).support, Gives (fun o => ∀ x ∈ q.written o.1, x < 2 ^ 64) y := by
  intro y hy
  have k := step_fit I ans rates tenant q s.1
  cases q <;> obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  case enrol => exact (Gives.any _).bind fun _ _ => (k z hz).bind fun _ e => .pure e
  case answer => exact (k z hz).map (by rintro ⟨⟨_, _ | _⟩, _⟩ e <;> exact e)
  all_goals exact (k z hz).map fun _ e => e

theorem keptOff_kept {α} (rates) {tenant : Bytes} (ht : tenant.length < 2 ^ 20) (tested real)
    (win : ∀ {K St SK}, α → Raid.Site K St SK → Option (Raid.Site K St SK) → Prop)
    (hg : (keptOff X.shapes (ratesV rates) tenant tested real fun a s => win a s.book s.first).Linear) :
    X.Behind N (fun O => (onKeptOff X rates tenant tested real win O).kept r u t₀ t₁)
      (keptOff X.shapes (ratesV rates) tenant tested real fun a s => win a s.book s.first) (keeper r u t₀ t₁) :=
  X.behind N hg (fun O => ⟨_, Follows.kept
    ((@kept_follows _ O (X.hs O) _ _ _ _ _ (X.spec O) _ ht (X.tame O) rates _ tested real win).charged _
      fun _ _ _ ⟨h, e⟩ => have z := h.site
        ⟨{ h with eq := by rw [h.eq]; rfl, site := ⟨rfl, z.secrets, z.keys, z.pw, z.cache, z.jobs, z.opened, z.made⟩ }, e⟩)
    (@small_holding _ (X.hs O).toHasher _ _ _ _ (X.host O) ((X.coins O).ans X.hard) rates tenant Unit (fun _ _ _ => false) r)
    fun q _ => @veiled_fit _ (X.hs O).toHasher _ _ _ _ _ _ rates tenant tested real q _⟩)
    fun _ _ => by constructor <;> simp only [CodeGame.kept, onKeptOff, CodeGame.charged, onKept, kept, yard]

variable {o work μ δ r u t₀ t₁} in
theorem keptOnCode {o' : Oprf M (Option Bool)} (W : Window (r, r) t₀ t₁) (k : o'.Caps X.hard o (units 1 r u t₀ t₁))
    (a : RaidedOff X.shapes X.played o' work μ δ) (c : SealedOff X.shapes X.played o' work μ δ) :
    KeptOnCode X N o work μ δ r u t₀ t₁ where
  guessing rates t off g p ht :=
    have s := yardOff_kept X N r u t₀ t₁ rates ht
      (fun x b f => b.pw.map Prod.snd = some x ∧ b.Fair off g (g + 1) p ∧ f = none) (guessingOff_linear _ _ t off g p)
    ⟨s, fun A b T O h => ((s A).1 O true).trans_le ((a.guessing _ t off g p _ b T
      (k.covers keeper_light (covers_of (CodeGame.clip_cost _) h))).trans_eq (by
        erw [k.at' (yardOff_sparing _ _ _ W _)]; rfl))⟩
  forging rates t off g p ht :=
    have s := yardOff_kept X N r u t₀ t₁ rates ht (fun _ _ f => ∃ b ∈ f, b.Fair off g g p) (forgingOff_linear _ _ t off g p)
    ⟨s, fun A b T O h => ((s A).1 O true).trans_le ((a.forging _ t off g p _ b T
      (k.covers keeper_light (covers_of (CodeGame.clip_cost _) h))).trans_eq (by
        erw [k.at' (yardOff_sparing _ _ _ W _)]; rfl))⟩
  sealed rates t tested off g p ht := by
    intro G _
    have s x := keptOff_kept X N r u t₀ t₁ rates ht tested x (fun (x : Bool) b f => x ∧ b.Fair off g g p ∧ f = none)
      (sealedOff_linear _ _ _ _ off g p x)
    refine ⟨s, fun A b T O h => ?_⟩
    have e : (G true O).clip (M := M) (Leak := Option Bool) A = (G false O).clip A :=
      clip_congr (by simp only [G, CodeGame.kept, onSealedOff, onKeptOff, CodeGame.charged, onKept, kept])
        (by simp only [G, CodeGame.kept, onSealedOff, onKeptOff, CodeGame.charged, onKept, kept]) A
    refine (gap_of ((s false A).1 O true) ((s true A).1 O true) (by beta_reduce; erw [e]; rfl)).trans_le
      ((c (ratesV rates) t tested off g p _ b T (k.covers keeper_light (covers_of (CodeGame.clip_cost _) h))).trans_eq ?_)
    erw [k.at' (keptOff_sparing _ _ _ W _ false _), k.at' (keptOff_sparing _ _ _ W _ true _)]
    rfl

end Sylvanite.Impl.Pw.YardPlay

namespace Sylvanite.Headline
open Final Final.Uc Suites Pw Impl Impl.Pw Nizk sylvanite_core
set_option maxRecDepth 8000

section
variable {Leak : Type} (f : ℕ → Leak) (hard : Stretch → Final.Bytes → Final.Bytes → Final.Bytes)
  (shape : Final.Bytes → Option Shape) (hs : ∀ k, ∀ s ∈ shape k, s.resp < 2 ^ 20) (R : ℕ)

protected theorem _root_.Sylvanite.SuiteId.aidL (s : SuiteId) (ht : s.tagged) (hv : s.verifiable) :
    RomAid hard (s.D.played f hard) (s.D.spec.mapLeak f) (2 ^ 31) (2 ^ 42) true (s.D.limOprf f hard R s.plain) (s.D.ucSim.mapLeak f) :=
  RomSimBy.data s.std f (setup := (s.setup ·)) (s.oneInput ht)
    (data_limited f hard R s.std (setup := (s.setup ·)) (s.simulatesVerifiable hv f))

include hs in
protected theorem _root_.Sylvanite.SuiteId.web_limited (s : SuiteId) (ht : s.tagged) (hv : s.verifiable) : let _ := Raid.Channel.opened
    Yard.RaidedOff shape (s.D.played f hard) (s.D.limOprf f hard R s.plain) (Raid.raidWork (2 ^ 31) (2 ^ 42)) romTwin romErr ∧
    Yard.SealedOff shape (s.D.played f hard) (s.D.limOprf f hard R s.plain) (Raid.raidWork (2 ^ 31) (2 ^ 42)) romTwin romErr :=
  let _ := Raid.Channel.opened
  ⟨Yard.raidedOff (s.aidL f hard R ht hv) (shadow _ _ _ _ (s.oneInput ht)) hs,
    Yard.sealedOff_le (s.aidL f hard R ht hv) (shadow _ _ _ _ (s.oneInput ht)) hs⟩
end

/-- On the open channel, behind honest failure counts, the term is capped. -/
protected theorem _root_.Sylvanite.SuiteId.web_open_capped_code (g : Given) (s : SuiteId) (ht : s.tagged) (hv : s.verifiable)
    {r : Rate} (u : ℕ) {t₀ t₁ : ℕ} (W : Window (r, r) t₀ t₁) : let _ := Raid.Channel.opened
    YardPlay.KeptOnCode (g.on s) .rom ((s.D.verOprf Code.noAttempt g.hard s.plain).cap (units 1 r u t₀ t₁))
      (Raid.raidWork (2 ^ 31) (2 ^ 42)) romTwin romErr r u t₀ t₁ :=
  let _ := Raid.Channel.opened
  have a := s.web_limited Code.noAttempt g.hard (g.on s).shapes (YardPlay.shapes_resp _) (units 1 r u t₀ t₁) ht hv
  YardPlay.keptOnCode (g.on s) _ (o' := s.D.limOprf Code.noAttempt g.hard (units 1 r u t₀ t₁) s.plain) W
    (caps_rom Code.noAttempt g.hard _ s.D s.plain) a.1 a.2

end Sylvanite.Headline
