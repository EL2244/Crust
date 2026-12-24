import Adaptive.SeedModel
import Adaptive.SeedCoins
import Adaptive.SeedSim
import Model.AC.Top
import Model.AC.Main
/-! From refinement to security when a corruption reveals the coins of make. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX E2E.AC E2E.AG E2E.AN Fields MM Spec Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {Z : Size} {ν : Nat} {γ : Rat} {C : Clock}

def okS (code : Entry → Lang.Proc) (o : Forgery) (s : State Lang.Store Unit) : Prop :=
  ¬ s.2.1.NoGood s.1 ∧ s.2.1.Born (codeMachine code) o.1.nat ∧ ¬ s.2.1.Signed s.1 o.1.nat o.2.1.nat
theorem judge_fst {S T : Type} (flag : S → Bool) (ok : Forgery → S → Prop) (y) :
    judge (fun s : S × T => flag s.1) (fun o s => ok o s.1) y = fun o s => judge flag ok y o s.1 := rfl
/-- From the verifier on the code to the strict one over Pt. -/
theorem to_strict {D τ : Type} (hR : Refines code room Rep) (G : Over D Lang.Store τ) (hG : G.Makes) (t : τ) {A : AdvA D Forgery}
    (h : Within G.cmd W A Z ν γ) (ok : Forgery → State Lang.Store τ → Prop) {y : Rat}
    (k : (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gamePS G code W t E pad A (judge (·.2.1.flag) ok Orc.strict)) ind) ≤ y) :
    chance (shown G.cmd fun x => G.adaptive (step ((codeMachine code).fix x))) ((W, start _, t), fun _ => [])
      (fun o s => judge (·.2.1.flag) ok Fips.verify o s.1) A ≤ 21 / 20 * y + 1 / 2 ^ 278 + ((Z.q + 2 ^ 31 * Z.n + 57 : Nat) : Rat) / 2 ^ 528 := by
  obtain ⟨hW, -, hq, hn, h0, h1, -⟩ := h
  have l : Z.q + 2 ^ 31 * Z.n + 2 ^ 10 ≤ 2 ^ 256 := by omega
  obtain ⟨s1, s2⟩ := strict_leA _ ((W, start _, t), fun _ => []) A (fun s => s.1.2.1.flag) (fun o s => ok o s.1) (shown_budget G A hR.cost_le h0 h1 _)
  rw [judge_fst (fun s : State Lang.Store τ => s.2.1.flag), judge_fst (fun s : State Lang.Store τ => s.2.1.flag)] at s1
  rw [judge_fst (fun s : State Lang.Store τ => s.2.1.flag)] at s2
  exact arT s1 (to_ptS G t A hG (fun d => (hW d).1) _ s2) (times_le l k)
attribute [local irreducible] endA playA onto in
theorem typedS (hR : Refines code room Rep) (hB : Blind Rep) {A : AdvA (Cmd XQ) Forgery} (h : Within some W A Z ν γ) :
    (envLaw.E fun E => Orc.goodPads.E fun pad =>
      runP (gamePS (over1 fun _ _ _ _ => ()) code W () E pad A (judge (·.2.1.flag) (okS code) Orc.strict)) ind) ≤
      rplayA (setupOf W) Z.cap Z.n false BorneA (advD code room W A) rforgedA (boxRA mlkemS codec Z.k Z.r) +
        ((Z.q + 2 ^ 32 * Z.n + 2 ^ 15 * (2 * Z.n) : Nat) : Rat) ^ 2 / 2 ^ 512 := by
  have b := padS_within (room := room) hR.cost h
  obtain ⟨hW, -, -, -, -, h1, h2, h3, h4, h5⟩ := h
  have fit := fun d => (hW d).1
  have z := fun n => Nat.le_of_eq (Nat.zero_add n)
  refine pads_leS _ BorneA BorneA onlyH_forgedA borne_tW forged_tW (padS code room W A) (fun pad E => (b pad E).2.1) (fun pad E => (b pad E).2.2.1) _
    fun E pad Ω hE hp => ?_
  rw [patch_eq Ω hR, unS_padS, gamePA, endA_bind, under_bind, under_bind, setupOf_eq fit]
  refine sim_runA hR hE hp hB beside_true (fun r => (under Ω (onto (askE E pad) (judge (·.2.1.flag) (okS code) Orc.strict r.1 r.2))).E ind)
    (fun r => (under Ω (endA Z E BorneA rforgedA (.ret (forgery r.1.1.1 r.1.1.2.s)) r.1.2 r.2)).E fun r => ind r.1 + ind (decide (Coll r.2.1.ro))) 0
    (fun o w t x h0 y b gs fs u v r _ _ _ _ => ?_) (patch Ω A) _ () { W := W, W0 := W } fit _ _ _ _ _ _
    (relA_init fit) trivial _ _ _ _ _ (patch_budget Ω h1) (patch_budget Ω h2) (patch_budget Ω h3) (patch_budget Ω h4) (patch_budget Ω h5)
    (z _) (z _) (z _) (z _) (z _)
  dsimp only
  rw [endA, playA_ret, Prog.bind]
  exact forged_le hE hp r o fun a c => borneA (r.borne c a)
theorem timedS_coin (A : AdvA (Timed XQ) Forgery) : timedA C.model (advTD code room C W A) =
    fun E => .coin Orc.padLaw fun pad => tR seedsK (timedA C.model (padTS code room C W A pad) E) := by
  funext E
  simp only [timedA, tR_clk]
  rfl
attribute [local irreducible] playTA AX.up Orc.under redTA stepP in
theorem timedS (hR : Refines code room Rep) (hB : Blind Rep) {A : AdvA (Timed XQ) Forgery} (h : Within Timed.cmd W A Z ν γ) :
    (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gamePS (overT C) code W {} E pad A (judge (·.2.1.flag) (okT code C) Orc.strict)) ind) ≤
      rplayA (setupOf W) Z.cap Z.n false (fun _ _ => True) (timedA C.model (advTD code room C W A)) (calmOrA C.model rforgedA)
        (boxRA mlkemS codec Z.k Z.r) + ((Z.q + 2 ^ 32 * Z.n + 2 ^ 15 * (2 * Z.n) : Nat) : Rat) ^ 2 / 2 ^ 512 := by
  have b := fun pad => (hopTimed K C.model _ _ _ _ _ _ (padTS_within (room := room) (C := C) hR.cost h pad)).1
  obtain ⟨hW, -, -, -, -, h1, h2, h3, h4, h5⟩ := h
  have fit := fun d => (hW d).1
  have z := fun n => Nat.le_of_eq (Nat.zero_add n)
  rw [timedS_coin]
  refine pads_leS _ (fun _ _ => True) _ (onlyH_calm C.model onlyH_forgedA) (fun _ _ => Iff.rfl) (calm_tW C.model)
    (fun pad => timedA C.model (padTS code room C W A pad)) (fun pad E => (b pad E).2.1) (fun pad E => (b pad E).2.2.1) _ fun E pad Ω hE hp => ?_
  rw [patch_eq Ω hR, unS_padTS, gamePA, timedA, padTA, endA_time, under_bind, under_bind, setupOf_eq fit]
  exact sim_timeA hR hE hp clocked_overT beside_true hB _ _ (fun o w s x c h0 z b gs fs u v r y _ => endT_le hE hp r y o) (patch Ω A) _ {}
    { W := W, W0 := W } {} [] fit _ _ _ _ _ _ (relA_init fit) syncA_init trivial _ _ _ _ _ (patch_budget Ω h1) (patch_budget Ω h2)
    (patch_budget Ω h3) (patch_budget Ω h4) (patch_budget Ω h5) (z _) (z _) (z _) (z _) (z _)
theorem wonS_eq : (fun o (s : State Lang.Store Unit × (Id → Bytes)) => won (codeMachine code) s.1.1 s.1.2.1 Fips.verify o) =
    fun o s => judge (·.2.1.flag) (okS code) Fips.verify o s.1 := by
  funext o s; unfold won judge okS; congr
theorem wonTS_eq : (fun o (s : State Lang.Store Time × (Id → Bytes)) => wonT (codeMachine code) s.1.1 C Fips.verify o s.1.2) =
    fun o s => judge (·.2.1.flag) (okT code C) Fips.verify o s.1 := by
  funext o s; unfold wonT judge okT; congr
attribute [local irreducible] judge rplayA gamePS chance envLaw Orc.goodPads shown tR in
theorem secureS_of (hR : Refines code room Rep) (hB : Blind Rep) : SecureS code (reduceD code room) := fun W A z ν γ h => by
  have b := fun pad => within_tR (Z := seedsK) (padS_within (room := room) hR.cost h pad)
  have J : WithinA (advD code room W A) _ _ _ _ := fun E =>
    ⟨fun pad _ => (b pad E).1, fun pad _ => (b pad E).2.1, fun pad _ => (b pad E).2.2.1, fun pad _ => (b pad E).2.2.2⟩
  have hn := h.2.2.2.1
  have k := to_strict hR (over1 fun _ _ _ _ => ()) (makes_over1 _) () h _ (typedS hR hB h)
  simp only [stepA_eq, wonS_eq]
  exact boundsS_of h.1 h.2.1 h.2.2.1 hn J k (by unfold Size.all; omega) (by unfold Size.all; omega) fun δ G =>
    ((hopsA mlkemS).store codec (setupOf W) z.cap ⟨z.n, z.k, z.r⟩ false _ _ _ _ _ _ J).1 δ γ _ G (by dsimp only; omega) onlyH_forgedS
attribute [local irreducible] judge rplayA gamePS chance envLaw Orc.goodPads shown tT calmOrA timedA in
theorem secureTS_of (hR : Refines code room Rep) (hB : Blind Rep) : SecureTS code (reduceTD code room) := fun W C A z ν γ hC h => by
  have b := fun pad => within_tT (Z := seedsK) (padTS_within (room := room) (C := C) hR.cost h pad)
  have J : CWithinA (advTD code room C W A) _ _ _ _ := fun E =>
    ⟨fun pad _ => (b pad E).1, fun pad _ => (b pad E).2.1, fun pad _ => (b pad E).2.2.1, fun pad _ => (b pad E).2.2.2⟩
  have hn := h.2.2.2.1
  have k := to_strict hR (overT C) (makes_overT _) {} h _ (timedS hR hB h)
  simp only [stepTA_eq, wonTS_eq]
  exact boundsS_of h.1 h.2.1 h.2.2.1 hn (hopTimed mlkemS C.model _ _ _ _ _ _ J).2 k (by unfold Size.all; omega) (by unfold Size.all; omega) fun δ G =>
    AC.storeT (hopsU mlkemS) (AC.hopCalm mlkemS) codec (setupOf W) z.cap ⟨z.n, z.k, z.r⟩ false C.model _ _ _ _ _ _ δ γ _ hC J G
      (by dsimp only; omega) onlyH_forgedS
end Threshold.Moulin
