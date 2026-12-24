import ExactSeeds.Joined.Witness.KeySignsUnder
import ExactSeeds.Joined.Witness.MadeDefs
import ExactSeeds.Joined.Witness.PartCounts
import SeedEngine.Keyed.Proof.Top
import ExactSeeds.Joined.Proof.CountsPlay
import ExactSeeds.Joined.Statement.PartPlayed
/-! # The session after key generation -/
noncomputable section
namespace ExactSeeds.Joined.Witness.Signing
open Classical Finset Function Common Suite
open Shares (Engine)
open Proof hiding size
open Proof.Keys Proof.Keys.One
open Setup (Session)
open SeedEngine.Setting (real)
open Keygen (Gave fails)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (H : Bytes → Out) (C : Finset G.H) (x : (A : Mat) → (S.J A).Session) (lead : G.H)
  (F : Follow C)
/-- The session under the key `a.1`, with the points `a.2` of the corrupt holders, after the ask that names streams. -/
def rest (a : S.Kid × (G.H → G.Wires)) : a.1.J.Caller (Option Sig) :=
  opening C { x _ with key := a.2 } (fun _ => Classical.arbitrary _) >>= closing C a.1.pk { x _ with key := a.2 } lead F
theorem rest_plain (a) : Only (Plain C fun _ => True) (rest C x lead F a) :=
  (plain_opening ..).bind fun _ => plain_closing C _ _ lead F _ trivial
variable (κ : (kid : S.Kid) → kid.J.E.Table × G.Streams) (k : S.Kid × (G.H → G.Wires) → G.H → G.Wires)
/-- The second phase, with the known streams `κ`. -/
def second (a : S.Kid × (G.H → G.Wires)) : S.Forger := (fun o => (a.1, (x (S.K.expandA a.1.2.1)).msg, o.getD ⟨[], 0, 0⟩)) <$>
  (Prog.ask (R := a.1.J.Answers) (.inr (.fix (fun _ => (κ a.1).1) (κ a.1).2 (k a))) fun _ => rest C x lead F a).via (below a.1)
theorem second_retold (κ') : ∀ a, (second C x lead F κ k a).via (retell κ') = second C x lead F κ' (fun _ => 0) a := fun a => by
  unfold second
  rw [via_map]
  refine congrArg _ (congrArg (Prog.ask (R := S.Answers) (.inr (.under a.1 (.inr (.fix (fun _ => (κ' a.1).1) (κ' a.1).2 0)))))
    (funext fun _ => ?_))
  show ((rest C x lead F a).via (below a.1)).via (retell κ') = (rest C x lead F a).via (below a.1)
  refine via_only (ok := fun c => ∃ y, Plain C (fun _ => True) y ∧ c = .inr (.under a.1 y))
    ((rest_plain C x lead F a).via fun y h => (Only.call ⟨y, h, rfl⟩).map _) ?_
  rintro _ ⟨_ | y, h, rfl⟩
  · rfl
  · cases y <;> first | rfl | exact h.elim

theorem mean_law {α : Type} (B : S.Caller α) (F : α × S.Memory × S.Worlds → ℝ≥0∞) :
    mean ((real S.X).law (B.serve (host call C (apart H C)) (⟨0, fun _ => [], fun _ _ => none⟩, fun _ => none))) F =
      mean (real S.X).start fun e => mean (lawWith (Keygen.parties H C) B ((⟨0, fun _ => [], fun _ _ => none⟩, fun _ => none), e))
        fun r => F (r.1, r.2.1) := by
  rw [Env.mean_law]
  exact congrArg _ (funext fun e => mean_lawWith_serve _ _ _ _ _ fun r => F r.1)
/-- If the second phase fails a test with chance at most `δ` after each good first phase, both fail it with the sum of the chances. -/
theorem chance_ge {α : Type} (B : S.Caller (S.Kid × (G.H → G.Wires))) (K : _ → S.Caller α) (φ : S.Test α) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hδ : 0 ≤ δ) (first : fails H C B ≤ .ofReal ε) (next : ∀ a m w e, Gave C a m w →
      mean (lawWith (Keygen.parties H C) (K a) ((m, w), e))
        (fun r => ind ¬ φ r.1 r.2.1.1 fun kid => (r.2.1.2 kid).elim (.start _) (·.1.1)) ≤ .ofReal δ) :
    1 - (ε + δ) ≤ keysChance H C (B >>= K) φ := by
  let L := (real S.X).law ((B >>= K).serve (host call C (apart H C)) (⟨0, fun _ => [], fun _ _ => none⟩, fun _ => none))
  let E (r : α × S.Memory × S.Worlds) := φ r.1 r.2.1 fun kid => (r.2.2 kid).elim (.start _) (·.1.1)
  have is : keysChance H C (B >>= K) φ = (mean L fun r => ind (E r)).toReal := by
    rw [keysChance, Env.Pr, ← mean_ind_true, Env.mean_law, Env.mean_law]
    exact congrArg _ (congrArg _ (funext fun e => (mean_lawWith_seq ..).trans (congrArg _ (funext fun _ => mean_pure ..))))
  have bad : (mean L fun r => ind ¬ E r) ≤ .ofReal (ε + δ) := by
    rw [mean_law, ENNReal.ofReal_add hε hδ]
    refine le_trans ?_ (add_le_add first le_rfl)
    rw [fails, mean_law, ← mean_add_const]
    refine mean_mono _ fun e _ => (mean_lawWith_seq ..).trans_le ?_
    rw [← mean_add_const]
    refine mean_mono _ fun r _ => ?_
    by_cases g : Gave C r.1 r.2.1.1 r.2.1.2
    · exact (next _ _ _ _ g).trans le_add_self
    · exact (mean_ind_le_one _ _).trans (le_add_right (ind_pos g).ge)
  have sum := congrArg ENNReal.toReal (mean_ind_add_not L E)
  rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), ENNReal.toReal_one] at sum
  have := ENNReal.toReal_le_of_le_ofReal (add_nonneg hε hδ) bad
  linarith

variable {H C x lead F κ k} {a : S.Kid × (G.H → G.Wires)} {m : S.Memory} {w : S.Worlds} (g : Gave C a m w) (one : ∃ i, i ∉ C)
include g one
theorem stored_stays (e) : mean (lawWith (Keygen.parties H C) (second C x lead F κ k a) ((m, w), e))
    (fun r => ind ¬ Stored C r.1 r.2.1.1 fun kid => (r.2.1.2 kid).elim (.start _) (·.1.1)) ≤ .ofReal 0 := by
  obtain ⟨⟨rid, rho, t⟩, y⟩ := a
  obtain ⟨rfl, s, named, h₁, h₂, et, keys, -⟩ := g
  obtain rfl : t = image (S.K.expandA rho) s := et
  let kid : S.Kid := (rid, rho, image (S.K.expandA rho) s)
  refine (mean_lawWith_map ..).trans_le (le_trans ?_ ((below_le H C (w := fun _ => none) (e := e) keys one rfl
    (rest_plain C x lead F (kid, y)) (fun _ => (κ kid).1) (κ kid).2 (k (kid, y)) (fun _ _ => True) (fun _ _ => True)
    fun _ _ _ _ => trivial).trans ?_))
  · refine mean_ind_mono _ fun r _ n c => n ?_
    rw [Stored, c.1]
    exact ⟨s, named, h₁, h₂, rfl, keys⟩
  · simp [ind]
omit g one in
/-- An event of the outcome under the ideal key fails seldom in the session after the ask that names streams. -/
theorem play_le {rid rho y named} {s : Pair} {E : Completes.Outcome → Prop} {c : ℝ}
    (same : ∀ j ∈ C, ∀ kid, κ kid = ((x (S.K.expandA kid.2.1)).table, (x (S.K.expandA kid.2.1)).streams))
    (points : ∀ j ∈ C, y j = named j) (kid : S.Kid) (e : kid = (rid, rho, image (S.K.expandA rho) s))
    (r : c ≤ ((Setup.outcome H C kid.pk.1 s (signWith C kid.pk { x _ with table := (κ kid).1, streams := (κ kid).2, key := named } lead
      (fun _ => Classical.arbitrary _) F)).toOuterMeasure {o | E o}).toReal) :
    mean ((real kid.J.X).law (Setup.play H C kid.pk.1 s (.ask (.inr (.fix (fun _ => (κ kid).1) (κ kid).2 named)) fun _ =>
      rest C x lead F (kid, y)))) (fun r => ind ¬ E (r.1, {z | r.2.Given H C kid.pk.1 s z.1 z.2}, {z | r.2.Signed C z})) ≤ .ofReal (1 - c) := by
  have eq : (Prog.ask (.inr (.fix (fun _ => (κ kid).1) (κ kid).2 named)) fun _ => rest C x lead F (kid, y)) =
      signWith C kid.pk { x _ with table := (κ kid).1, streams := (κ kid).2, key := named } lead (fun _ => Classical.arbitrary _) F := by
    rw [sign_eq]
    refine congrArg (Prog.ask (R := kid.J.Answers) _) (funext fun _ => congrArg₂ bind rfl (funext fun z => Eq.symm ?_))
    exact closing_eq C kid.pk { x _ with key := y } lead F (fun j c => by rw [same j c kid]; exact ⟨rfl, rfl, (points j c).symm⟩) z
  rw [Setup.outcome, ← mean_ind, mean_map] at r
  have sum := congrArg ENNReal.toReal (mean_ind_add_not ((real kid.J.X).law (Setup.play H C kid.pk.1 s (signWith C kid.pk
      { x _ with table := (κ kid).1, streams := (κ kid).2, key := named } lead (fun _ => Classical.arbitrary _) F))) fun r =>
      E (r.1, {z | r.2.Given H C kid.pk.1 s z.1 z.2}, {z | r.2.Signed C z}))
  rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), ENNReal.toReal_one] at sum
  rw [eq, ← ENNReal.ofReal_toReal (mean_ind_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal ((eq_sub_of_add_eq' sum).trans_le (sub_le_sub_left r _))
variable {c : ℝ} {msg : Bytes} (tells : ∀ A, (x A).msg = msg)
  (same : ∀ j ∈ C, ∀ kid, κ kid = ((x (S.K.expandA kid.2.1)).table, (x (S.K.expandA kid.2.1)).streams))
include tells same
theorem issued_often (rate : ∀ rid rho (s : Pair) t u y, size s.1 ≤ 4 → size s.2 ≤ 4 →
      ¬ Odd (S := S) H (rid, rho, image (S.K.expandA rho) s) msg → c ≤ rated H C { x (S.K.expandA rho) with table := t, streams := u, key := y }
      lead (fun _ => Classical.arbitrary _) F (rho, S.K.expandA rho) s) (e) :
    mean (lawWith (Keygen.parties H C) (second C x lead F κ k a) ((m, w), e))
      (fun r => ind ¬ Answered H C msg r.1 r.2.1.1 fun kid => (r.2.1.2 kid).elim (.start _) (·.1.1)) ≤ .ofReal (1 - c) := by
  by_cases odd : Odd H a.1 msg
  · refine (mean_lawWith_map ..).trans_le (le_trans (mean_mono _ fun r _ => ind_mono fun n st => n ⟨tells _, .inr ⟨st, odd⟩⟩)
      (((mean_lawWith_map ..).symm.trans_le (stored_stays (H := H) (x := x) (lead := lead) (F := F) (κ := κ) (k := k) g one e)).trans (by simp)))
  obtain ⟨⟨rid, rho, t⟩, y⟩ := a
  obtain ⟨rfl, s, named, h₁, h₂, et, keys, points⟩ := g
  obtain rfl : t = image (S.K.expandA rho) s := et
  let kid : S.Kid := (rid, rho, image (S.K.expandA rho) s)
  let φ (o : Option Sig) (st : kid.J.State) := Delivered H kid.pk.1 s (x (S.K.expandA rho)).msg
    (o, {z | st.Given H C kid.pk.1 s z.1 z.2}, {z | st.Signed C z})
  refine (mean_lawWith_map ..).trans_le (le_trans ?_
    ((below_le H C (w := fun _ => none) (e := e) keys one rfl (rest_plain C x lead F (kid, y))
      (fun _ => (κ kid).1) (κ kid).2 (k (kid, y)) φ (fun o st => ∃ σ, o = some σ ∧ st.Signed C (x (S.K.expandA rho)).msg ∧
      st.GivenOn H C kid.pk (fun i => (m.keys i kid).getD 0) (x (S.K.expandA rho)).msg σ ∧
      accepts (LowerBounds.Exact.fixedHash H) 55 (.of kid.pk.1 kid.pk.2) (x (S.K.expandA rho)).msg σ = pure True)
      fun _ _ ⟨σ, e, given, ⟨r, q⟩, ok⟩ pass => ⟨σ, e, ⟨r, q⟩, pass _ _ given, ok⟩).trans ?_))
  · refine mean_ind_mono _ fun r _ n ⟨same, σ, eo, signed, given, ok⟩ => n ⟨tells _, .inl ?_⟩
    rw [Issued, Stored, eo, same]
    exact ⟨⟨s, named, h₁, h₂, rfl, keys⟩, signed, given, ok⟩
  · exact play_le (E := Delivered H kid.pk.1 s (x (S.K.expandA rho)).msg) same (fun j c => (points j c).1) kid rfl
      (rate rid rho s (κ kid).1 (κ kid).2 named h₁ h₂ odd)
theorem begun_often (rate : ∀ rho (s : Pair) t u y, size s.1 ≤ 4 → size s.2 ≤ 4 → c ≤ ((Setup.outcome H C (rho, S.K.expandA rho) s
      (signWith C ((rho, S.K.expandA rho), image (S.K.expandA rho) s) { x (S.K.expandA rho) with table := t, streams := u, key := y } lead
        (fun _ => Classical.arbitrary _) F)).toOuterMeasure {o | msg ∈ o.2.2}).toReal) (e) :
    mean (lawWith (Keygen.parties H C) (second C x lead F κ k a) ((m, w), e))
      (fun r => ind ¬ Begun C msg r.1 r.2.1.1 fun kid => (r.2.1.2 kid).elim (.start _) (·.1.1)) ≤ .ofReal (1 - c) := by
  obtain ⟨⟨rid, rho, t⟩, y⟩ := a
  obtain ⟨rfl, s, named, h₁, h₂, et, keys, points⟩ := g
  obtain rfl : t = image (S.K.expandA rho) s := et
  let kid : S.Kid := (rid, rho, image (S.K.expandA rho) s)
  refine (mean_lawWith_map ..).trans_le (le_trans ?_
    ((below_le H C (w := fun _ => none) (e := e) keys one rfl (rest_plain C x lead F (kid, y))
      (fun _ => (κ kid).1) (κ kid).2 (k (kid, y)) (fun _ st => st.Signed C msg) (fun _ st => st.Signed C msg)
      fun _ _ ⟨r, q⟩ _ => ⟨r, q⟩).trans ?_))
  · refine mean_ind_mono _ fun r _ n ⟨same, signed⟩ => n ⟨tells _, ?_, signed⟩
    rw [Stored, same]
    exact ⟨s, named, h₁, h₂, rfl, keys⟩
  · exact play_le (E := fun o => msg ∈ o.2.2) same (fun j c => (points j c).1) kid rfl (rate rho s (κ kid).1 (κ kid).2 named h₁ h₂)
omit g one tells same
theorem served_of {msg a m st} (h : Answered (S := S) H C msg a m st) : Served H C msg a m st := ⟨h.1, h.2.imp_right And.right⟩
theorem first_le {B} (first : fails H C B ≤ 1 / 2 ^ 68) : fails (S := S) H C B ≤ .ofReal (1 / 2 ^ 68) := first.trans_eq (by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat])
/-- After any first phase that seldom fails, the key stays stored and a signature comes out often. -/
theorem after_first (out : lead ∉ C) {B} (first : fails H C B ≤ 1 / 2 ^ 68) {msg : Bytes} {c : ℝ} (hc : c ≤ 1)
    (tells : ∀ A, (x A).msg = msg)
    (same : ∀ j ∈ C, ∀ kid, κ kid = ((x (S.K.expandA kid.2.1)).table, (x (S.K.expandA kid.2.1)).streams))
    (rate : ∀ rid rho (s : Pair) t u y, size s.1 ≤ 4 → size s.2 ≤ 4 →
      ¬ Odd (S := S) H (rid, rho, image (S.K.expandA rho) s) msg → c ≤ rated H C { x (S.K.expandA rho) with table := t, streams := u, key := y }
      lead (fun _ => Classical.arbitrary _) F (rho, S.K.expandA rho) s) :
    1 - 1 / 2 ^ 60 ≤ keysChance H C (B >>= second C x lead F κ k) (Stored C) ∧
      c - 1 / 2 ^ 60 ≤ keysChance H C (B >>= second C x lead F κ k) (Served H C msg) :=
  ⟨le_trans (by norm_num) (chance_ge H C B _ _ (by positivity) le_rfl (first_le first) fun a m w e g => stored_stays g ⟨lead, out⟩ e),
    le_trans (by linarith [show (1 : ℝ) / 2 ^ 68 ≤ 1 / 2 ^ 60 by norm_num]) (chance_ge H C B _ _ (by positivity) (sub_nonneg.2 hc)
      (first_le first) fun a m w e g => le_trans (mean_ind_mono _ fun _ _ => mt served_of)
        (issued_often g ⟨lead, out⟩ tells same rate e))⟩
/-- A first phase with no call under a key, on the known streams `κ₀` and `κ'`. -/
theorem onKnown_eq {B : S.Caller (S.Kid × (G.H → G.Wires))} {o : S.Calls → Bool} (none : B.Calls o 0)
    (ho : ∀ kid y, o (.inr (.under kid y)) = true) (κ₀ κ') : onKnown κ₀ κ' (B >>= second C x lead F κ k) =
    (call (R := S.Answers) (.inr (.fix fun _ => κ₀)) >>= fun _ => B) >>= second C x lead F κ' fun _ => 0 := by
  have plain : B.via (retell κ') = B := by
    induction B with
    | ret a => rfl
    | draw l f ih => exact congrArg (Prog.draw l) (funext fun b => ih b (none b))
    | ask c f ih =>
      have e : retell κ' c = call c := by
        rcases c with _ | c
        · rfl
        · cases c <;> first | rfl | exact absurd none.1 (by simp [ho])
      show retell κ' c >>= _ = _
      rw [e]
      exact congrArg (Prog.ask c) (funext fun z => ih z ((none.2 z).mono (Nat.sub_le ..)))
  rw [onKnown, via_bind, plain, LawfulMonad.bind_assoc, funext (second_retold C x lead F κ k κ')]

/-- The counts of both phases. -/
theorem both_keep {B : S.Caller (S.Kid × (G.H → G.Wires))} {b n : ℕ} (first : Suite.Keeps B ⟨b, b, b, b, 1⟩ ⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0⟩)
    {o : S.Calls → Bool} (none : B.Calls o 0) (ho : ∀ kid y, o (.inr (.under kid y)) = true)
    (calls : ∀ a, (rest C x lead F a).Calls (fun _ => true) n) :
    Suite.Keeps (B >>= second C x lead F κ k) ⟨b, b, b, b, 1⟩ ⟨⟨n + 1, n + 1, n + 1, n + 1, 1⟩, n + 1, n + 1, n + 1, n + 1⟩ := by
  have up {o : S.Calls → Bool} (h : B.Calls o b) (e : ∀ kid y, o (.inr (.under kid y)) = false) :
      (B >>= second C x lead F κ k).Calls o b :=
    h.bind (b := 0) fun a => .map (.via (o := fun _ => false) (k := 0) (m := 0) (fun _ => .map (.call_zero (e ..) _)) (.none _ 0))
  have down {o : S.Calls → Bool} (h : B.Calls o 0) : (B >>= second C x lead F κ k).Calls o (n + 1) :=
    .bind_le (b := 1 * (1 + n)) h (fun a => .map (.via (o := fun _ => true) (fun _ => .map (.call_one _))
      ((Prog.Calls.call_one _).bind fun _ => calls a))) (by omega)
  refine ⟨up first.1 fun _ _ => rfl, up first.2 fun _ _ => rfl, up first.3 fun _ _ => rfl, up first.4 fun _ _ => rfl, ?_,
    down first.6, down first.7, down first.8, down first.9, ?_, down first.11, down first.12, down first.13, down first.14⟩
  · have after (a T) (h : #T ≤ 1) : SeedEngine.Setting.Few taken 1 (second C x lead F κ k a) T :=
      few_after (ok := fun c => ∃ y, c = .inr (.under a.1 y)) ((Only.all (ok := fun _ => True) (fun _ => trivial) _).via
        fun y _ => (Only.call ⟨y, rfl⟩).map _) (by rintro _ _ ⟨_, rfl⟩; rfl) fun _ => h
    have all {B : S.Caller (S.Kid × (G.H → G.Wires))} {T} (h : SeedEngine.Setting.Few taken 1 B T) :
        SeedEngine.Setting.Few taken 1 (B >>= second C x lead F κ k) T := by
      induction B generalizing T with
      | ret a => exact after a T h
      | draw l f ih => exact fun z => ih z (h z)
      | ask c f ih => exact fun z => ih z (h z)
    exact all first.5
  · refine .bind (o := o) (fun c r h => ?_) none fun a => ?_
    · rcases c with _ | c
      · cases h
      · cases c <;> first | exact ho .. | cases h
    refine few_map (SeedEngine.Keyed.Proof.few_via
      (f := fun c r => (⟨a.1, ·⟩) <$> a.1.J.taken c r) (fun c => .inr ⟨_, _, rfl, fun r => ?_⟩) fun _ => ?_)
    · cases r with
      | some _ => rfl
      | none => rcases c with (_ | _) | c <;> first | rfl | (cases c <;> rfl)
    refine few_after (plain_opening (v := fun _ => False) ..) (fun c r h => ?_) fun z =>
      few_one (v := ⟨a.1, z.1⟩) (plain_closing (v := (· = z.1)) C _ _ lead F z rfl) (fun c r h u hu => ?_) (empty_subset _)
    · rcases c with (_ | _) | c <;> first | rfl | (cases c <;> first | rfl | exact h.2.elim)
    · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hu
      rcases c with (_ | _) | c
      · cases hv
      · cases hv
      · cases c <;> first | cases hv | (cases r <;> first | cases hv | skip)
        exact congrArg _ h.2
end ExactSeeds.Joined.Witness.Signing
