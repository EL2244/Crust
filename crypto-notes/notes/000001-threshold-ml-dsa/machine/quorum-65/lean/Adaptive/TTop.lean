import Adaptive.TSim
import Adaptive.TBud
import Adaptive.JTop
import Adaptive.Model
import Model.AC.Cuts
/-! From refinement to security with a clock, under adaptive corruption. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX E2E.AC E2E.AG Fields MM Spec Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {Z : Size} {ν : Nat} {γ : Rat} {C : Clock}

def okT (code : Entry → Lang.Proc) (C : Clock) (o : Forgery) (s : State Lang.Store Time) : Prop :=
  (Calm s.1 C s.2.2 ∨ ¬ s.2.1.NoGood s.1) ∧ s.2.1.Born (codeMachine code) o.1.nat ∧ ¬ s.2.1.Signed s.1 o.1.nat o.2.1.nat
theorem wonT_eq : (fun o (s : State Lang.Store Time) => wonT (codeMachine code) s.1 C Fips.verify o s.2) =
    judge (·.2.1.flag) (okT code C) Fips.verify := by
  funext o s; unfold wonT judge okT; congr
theorem onlyH_forgedA : OnlyHA (rforgedA (K := K)) := fun E o U s => SK.onlyH_forged (RSigned U) E o s
theorem endA_time {α β : Type} (E : Env) (fin : EndA K (β × CS)) (S : CCA α) (f : α → β) (c z b) :
    endA Z E (fun _ _ => True) fin ((S.map f).via (clkA C.model) c) z b = (playTA Z E C S c z b).bind fun r =>
      (AX.up (fin E (f r.1.1.1, r.1.1.2) r.1.2.U r.1.2.s)).via (boxPA codec Z.k Z.r) r.2 := by
  unfold endA playTA Prog.map
  rw [Moulin.via_bind, playA_bind, bind_bind]
  simp only [via, playA_ret, Prog.bind, if_true]
theorem syncA_init : SyncA { W := W, W0 := W } {} ({}, []) :=
  ⟨⟨⟨rfl, Nat.two_pow_pos 64⟩, ⟨rfl, rfl, rfl⟩, fun _ _ e => (nomatch e), fun _ e => (nomatch e), fun _ e => nomatch e⟩,
    ⟨fun _ e => (nomatch e), fun _ e => nomatch e⟩, fun _ _ e => nomatch e⟩
theorem endT_le {E pad Ω w T x c h0 z b gs fs u v} (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) (r : RelA code Rep E pad Ω w x h0 z b gs fs u v)
    (y : SyncA x T c) (o : Forgery) : (under Ω (onto (askE E pad) (judge (·.2.1.flag) (okT code C) Orc.strict o (x.W, w, T)))).E ind ≤
      (under Ω ((AX.up (calmOrA C.model rforgedA E (forgery o x.s, c) z.U z.s)).via (boxPA codec Z.k Z.r) b)).E
        fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  rw [calmOrA, apply_ite AX.up]
  exact forged_le hE hp r o (c := Calm x.W C T ∨ ¬ w.NoGood x.W) fun a n => a.imp (calm_late r y.sync) fun k => borneA (r.borne n k)
theorem timedA_coin {α β : Type} (A : AdvA (Timed XQ) α) (f : α → Shade → β) : timedA C.model (advLT code room C W A f) =
    fun E => .coin Orc.padLaw fun pad => timedA C.model (padTA code room C W A f pad) E := rfl
attribute [local irreducible] playTA AX.up Orc.under redTA stepP in
/-- **The join with a clock, for each record and end.** -/
theorem to_timed (hR : Refines code room Rep) (hB : Blind Rep) (hN : StmtCountA K) {α β θ τ : Type} {G : Over (Timed XQ) Lang.Store θ}
    {tm : θ → Time} {rc : θ → τ} {f} (hG : Clocked C G tm rc f) {s₀ : θ} (h0 : tm s₀ = {}) {I : Env → Orc.Pad → (Pt → Big) → _}
    (hI : ∀ E pad Ω, envLaw.Supp E → Orc.goodPads.Supp pad → Beside code room Rep E pad Ω Z.lim f (I E pad Ω) ∧ I E pad Ω W (start _) (rc s₀) .init {})
    {A : AdvA (Timed XQ) α} (h : Within Timed.cmd W A Z ν γ) (fin : α → State Lang.Store θ → Orc Bool) (out : α → Shade → β)
    {fin' : EndA K (β × CS)} (hf : OnlyHA fin')
    (he : ∀ E pad Ω o w s x c h0 z b gs fs u v, envLaw.Supp E → Orc.goodPads.Supp pad → RelA code Rep E pad Ω w x h0 z b gs fs u v →
      SyncA x (tm s) c → I E pad Ω x.W0 w (rc s) x.s z.s → (under Ω (onto (askE E pad) (fin o (x.W, w, s)))).E ind ≤
        (under Ω ((AX.up (fin' E (out o x, c) z.U z.s)).via (boxPA codec Z.k Z.r) b)).E fun r => ind r.1 + ind (decide (Coll r.2.1.ro))) :
    (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gamePA G code W s₀ E pad A fin) ind) ≤
      rplayA (setupOf W) Z.cap Z.n false (fun _ _ => True) (timedA C.model (advLT code room C W A out)) fin' (boxRA K codec Z.k Z.r) +
        ((Z.q + 2 ^ 32 * Z.n + 2 ^ 15 * (2 * Z.n) : Nat) : Rat) ^ 2 / 2 ^ 512 := by
  have b := fun pad => (hopTimed K C.model _ _ _ _ _ _ (padTA_within (room := room) (C := C) hR.cost h out pad)).1
  rw [← hG.cmd] at h
  obtain ⟨hW, -, -, -, -, h1, h2, h3, h4, h5⟩ := h
  have fit := fun d => (hW d).1
  have z := fun n => Nat.le_of_eq (Nat.zero_add n)
  rw [timedA_coin]
  refine pads_le hN _ _ hf (fun pad => timedA C.model (padTA code room C W A out pad))
    (fun pad E => (b pad E).2.1) (fun pad E => (b pad E).2.2.1) _ fun E pad Ω hE hp => ?_
  rw [gamePA, timedA, padTA, endA_time, under_bind, under_bind, setupOf_eq fit, ← h0]
  exact sim_timeA hR hE hp hG (hI E pad Ω hE hp).1 hB _ _ (fun o w s x c h0 z b gs fs u v => he E pad Ω o w s x c h0 z b gs fs u v hE hp) A _ s₀
    { W := W, W0 := W } {} [] fit _ _ _ _ _ _ (relA_init fit) (h0 ▸ syncA_init) (hI E pad Ω hE hp).2 _ _ _ _ _ h1 h2 h3 h4 h5
    (z _) (z _) (z _) (z _) (z _)
theorem arT {x a y b c F : Rat} (h1 : x ≤ a + c) (h2 : a ≤ F + b) (h3 : F ≤ y) : x ≤ y + b + c := by grind
attribute [local irreducible] judge calmOrA timedA rplayA gamePA chance envLaw Orc.goodPads AX.up Orc.under in
theorem joinT_le (hR : Refines code room Rep) (hB : Blind Rep) (hN : StmtCountA K) {A : AdvA (Timed XQ) Forgery} (h : Within Timed.cmd W A Z ν γ) :
    chance (stepTA (codeMachine code) C) (W, start _, {}) (fun o s => wonT (codeMachine code) s.1 C Fips.verify o s.2) A ≤
      21 / 20 * (rplayA (setupOf W) Z.cap Z.n false (fun _ _ => True) (timedA C.model (advTA code room C W A)) (calmOrA C.model rforgedA)
        (boxRA K codec Z.k Z.r) + ((Z.q + 2 ^ 32 * Z.n + 2 ^ 15 * (2 * Z.n) : Nat) : Rat) ^ 2 / 2 ^ 512) + 1 / 2 ^ 278 +
        ((Z.q + 2 ^ 31 * Z.n + 31 : Nat) : Rat) / 2 ^ 400 := by
  have k := to_timed (C := C) hR hB hN clocked_overT (s₀ := {}) rfl (fun _ _ _ _ _ => ⟨beside_true, trivial⟩) h
    (judge (·.2.1.flag) (okT code C) Orc.strict) (fun o x => forgery o x.s) (onlyH_calm C.model onlyH_forgedA)
    fun _ _ _ o _ _ _ _ _ _ _ _ _ _ _ hE hp r y _ => endT_le hE hp r y o
  obtain ⟨hW, -, hq, hn, h0, h1, -⟩ := h
  have l : Z.q + 2 ^ 31 * Z.n + 2 ^ 10 ≤ 2 ^ 256 := by omega
  obtain ⟨s1, s2⟩ := strict_leA _ (W, start _, ({} : Time)) A (·.2.1.flag) (okT code C) (late_budget (overT C) code _ A hR.cost_le h0 h1 _)
  rw [wonT_eq, stepTA_eq, advTA]
  exact arT s1 (to_ptA (overT C) code W {} A (fun d => (hW d).1) _ s2) (times_le l k)
theorem boundsT_of {simR sim S} (hR : Refines code room Rep) (hB : Blind Rep) (H : HopsA K simR S sim) (hN : StmtCountA K) (hS : StmtStoreT K) :
    SecureTA code fun W C A z => redOf simR sim W z (clockedA C.model (advTA code room C W A)) := fun W C A z ν γ hC h =>
  have b : CWithinA (advTA code room C W A) _ _ _ _ := advLT_within hR.cost h _
  have J : z.Holds 0 (clockedA C.model (advTA code room C W A)) := (hopTimed K C.model _ _ _ _ _ _ b).2
  have hn := h.2.2.2.1
  bounds_gen h.2.2.1 hn (parts_of H h.1 hn J End.one_ok) (by unfold Size.all; omega) (le_of_eq' (Rat.add_zero _).symm) fun _ k =>
    below_gen H.store h.2.1 J (arJ (joinT_le hR hB hN h) (Rat.add_nonneg (by decide +kernel)
        (div_nonneg' Rat.natCast_nonneg (Rat.pow_nonneg (by decide)))) (byteLoss_le (by unfold Size.all; omega) (by unfold Size.all; omega)))
      (fun δ G => hS codec (setupOf W) z.cap ⟨z.n, z.k, z.r⟩ false C.model _ _ _ _ _ _ δ γ _ hC b G (by dsimp only; omega) onlyH_forgedA)
      (forged_one ▸ k)
end Threshold.Moulin
