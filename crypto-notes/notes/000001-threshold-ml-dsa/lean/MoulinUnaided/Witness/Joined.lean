import MoulinUnaided.Proof.Joined.Members
import MoulinUnaided.Proof.Engine
import MoulinUnaided.Proof.EngineWitness.Honest
import MoulinUnaided.Proof.EngineWitness.Past
import MoulinUnaided.Proof.EngineWitness.TextLive
/-! # The premises of the join can be met, and an honest key generation passes through both halves

The chances below are shown to be positive and no more. `JoinedPath` goes on to a signature. -/
noncomputable section
namespace MoulinUnaided.Joined.Witness
open Common Common.Threshold Moulin Finset Classical Function
open MoulinUnaided.Layout (kindOf placing)
open MoulinUnaided.Engine.Witness Moulin.Engine

/-- Two committees of three parties at `T = 2`, which share the parties 1 and 2. -/
def two : Members := ⟨6, ![0, 0, 0, 1, 1, 1], ![0, 1, 2, 1, 2, 3], fun _ => 2⟩
/-- **The committees are fit** with `T - 1` corrupt parties in each committee. -/
def Fits : Prop := two.Ok {1}
/-- **Each task has a consistent account**, so the claim on the programs speaks of each kind of session. -/
def Accounts : Prop := ∀ (Z : Members) C R (t : Job Z C R), Z.Ok C → t.Ok → ∃ coins a u out, a.t = t ∧ Engine.Consistent layout coins a u out
/-- **An honest key generation on the engine hands each party its part.** A coordinator that relays all messages makes the
session pass, and each party of the committee may then fetch what the engine gave it. -/
def Hands : Prop := ∀ (Q : Caps) (Z : Members) C R n ρ (v : Entry), Z.Ok C → 0 < R → Z.n ≤ n → let t : Job Z C R := ⟨.make ρ⟩
  t.Ok → Disjoint (Z.com ρ).parties C →
  0 < Engine.chance 0 (rules n) (after Q Z C R).upper (fun _ _ => relays t (layout t) 21 v) fun _ w => let b := w.1.1.1.shared.1.1
    (b.drawn v.sid).isSome ∧ ∀ i ∈ (Z.com ρ).parties, (b.may (· ∈ C) i v.sid (.keygen (Z.com ρ)) false).isSome

theorem fits : Fits := by
  refine ⟨by decide, fun ρ => ?_⟩
  rcases ρ with _ | _ | ρ
  · exact .inl (by unfold Fit; simp only [Members.com, two]; refine ⟨le_rfl, by decide, by decide, ?_⟩; convert (by decide : #(({0, 1, 2} : Finset ℕ).filter (· ∈ ({1} : Finset ℕ))) < 2) using 3; decide)
  · exact .inl (by unfold Fit; simp only [Members.com, two]; refine ⟨le_rfl, by decide, by decide, ?_⟩; convert (by decide : #(({1, 2, 3} : Finset ℕ).filter (· ∈ ({1} : Finset ℕ))) < 2) using 3; decide)
  · refine .inr ⟨image_eq_empty.2 (filter_eq_empty_iff.2 fun j _ => ?_), le_rfl, by show 2 ≤ 128; omega⟩
    fin_cases j <;> simp [two]
variable {Z : Members} {C : Finset ℕ} {R : ℕ}
theorem programs {t : Job Z C R} (ht : t.Ok) : Plain t (layout t) ((kindOf t).last - 3) ∧ Engine.Witness.Lives t (layout t) :=
  Moulin.Proof.Wit.programs _ _ t _ ht (Proof.Placing.placingOk _ (by
    obtain ⟨_ | ⟨S, ρ, no, K⟩ | _⟩ := t
    · trivial
    · have := ht.2
      exact ⟨by omega, by omega⟩
    · trivial))
attribute [local irreducible] layout handed
theorem accounts : Accounts := fun Z C R t ok ht => by
  obtain ⟨a, u, out, e, h1, h2, h3, h4, h5, -⟩ := past_of reaches 0 (setup_ok ok) ht (rules_ok 0 t ht) (programs ht).1 (programs ht).2
  subst e
  generalize hp : a.points u = p
  refine ⟨a.t.to.toList.map (·, p, a.last.g), a, u, out, rfl, h1, h2, h3, h4, h5, fun ρ hρ => ?_⟩
  rw [hp]
  exact ⟨p, List.mem_map.2 ⟨ρ, Option.mem_toList.2 hρ, rfl⟩, rfl, fun _ _ => rfl⟩
/-- A relayed session reaches each event that holds after the outputs enter. -/
theorem relayed {G : Engine.Setup} {F : Face G} {U : Upper F} {base coins takes} {ρ : Rules G} {t : Engine.Task G} {n} (v : F.W)
    (hG : G.Ok) (ht : t.Ok) (hn : G.n ≤ ρ.nb) (hd : Disjoint (t.old ∪ t.new) G.C) (hU : IdealRules 0 U base coins takes ρ.lay)
    (hF : (ρ.lay t).Fits t) (hP : Engine.Witness.Plain t (ρ.lay t) n) (hL : Engine.Witness.Lives t (ρ.lay t)) (hR : 0 < G.R)
    {E : U.σ → Prop} (keep : ∀ w c, E w → E (coins w c)) {y} (hy : y ∈ (distM 0 U.init).support)
    (hE : ∀ e : Outputs G, e.t = t → ∀ r ∈ (distM 0 (U.enter v e y.2)).support, E r.2) :
    0 < Engine.chance 0 ρ U (fun _ _ => relays t (ρ.lay t) (n + 7) v) fun _ w => E w := by
  obtain ⟨z, hz⟩ := hL
  obtain ⟨s, hs, τ', c, hD, hτ, hf, hg⟩ := reaches G t (ρ.lay t) n 0 z hG ht hF hP
  obtain ⟨out, ho⟩ := Option.ne_none_iff_exists'.1 (hz _ 0 (fun j => (τ' j).x) hD rfl rfl hf)
  obtain ⟨a, hk, -, -, -, ha⟩ := calm_holds ownR sums_hold G _ ⟨τ', c, 0⟩ hD (fun j _ => rangedOf G j _ (hτ j)) out ho hg
  obtain ⟨e, he, go⟩ := enters G F 0 U base coins takes ρ s t n 0 (fun j => if j ∈ t.old ∪ t.new then some (a j) else none) a out
    hG ht hR hn hd hU hF hP (by
      rw [lifts, PMF.mem_support_bind_iff]
      refine ⟨τ', by rw [lawD_eq]; exact (mem_support_family _).2 fun j => lawD_eq false (taped j) ▸ hτ j, ?_⟩
      rw [PMF.mem_support_bind_iff]
      exact ⟨c, PMF.mem_support_uniformOfFintype c, (congrArg (_ ∈ PMF.support ·) hk).mpr ((PMF.mem_support_pure_iff _ _).2 rfl)⟩)
    (fun j hj => if_pos hj) fun j hj => (ha j hj).1
  obtain ⟨r, hr⟩ := (distM 0 (U.enter v e y.2)).support_nonempty
  obtain ⟨x, l, hx⟩ := go v y.2 r.1 r.2 (by rw [hU.init y hy]; exact hR) hr
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [← PMF.mem_support_iff, lawM_bind, PMF.mem_support_bind_iff]
  refine ⟨s, (congrArg (s ∈ PMF.support ·) (lawM_string (G := G) 0)).mpr hs, ?_⟩
  rw [lawM_bind, PMF.mem_support_bind_iff]
  refine ⟨((r.1, x), coins r.2 l), ?_, by simp [distM, keep _ l (hE e he.1 r hr)]⟩
  rw [Upper.play, lawM_bind, PMF.mem_support_bind_iff]
  exact ⟨y, hy, hx⟩
variable (Q : Caps) (C) (c : Committee τ) (sid : ℕ)
def Ready (b : Prep) : Prop := (b.drawn sid).isSome ∧ ∀ i ∈ c.parties, (b.may (· ∈ C) i sid (.keygen c) false).isSome
variable {Q C c sid}
theorem ready (fit : Fit (· ∈ C) c) (hd : Disjoint c.parties C) (N) : Takes Q C .empty sid (.keygen c) ∧
    ∀ f : ℕ → Fetched, Ready C c sid { Prep.empty.name Q (· ∈ C) sid (.keygen c) N with drawn := update Prep.empty.drawn sid f } := by
  have tk (N) : Prep.empty.name Q (· ∈ C) sid (.keygen c) N =
      { Prep.empty with named := update Prep.empty.named sid (some (.keygen c, N)), count := (1, 0, 0) } :=
    if_pos ⟨rfl, fit, le_rfl, Nat.zero_le _, Nat.zero_le _⟩
  refine ⟨⟨rfl, by rw [tk]; simp⟩, fun f => ⟨by simp, fun i hi => ?_⟩⟩
  simp only [Prep.may, tk, update_self, Option.bind_some]
  rw [if_pos ⟨trivial, disjoint_left.1 hd hi, Set.notMem_empty _, hi⟩]; rfl
/-- The functionality meets the engine's rules, with the list of tosses beside the state. -/
theorem ruled {G : Engine.Setup} {α : Type} (K : Engine.Rest G α) (lay) : IdealRules 0 (K.after lay).upper (·.1.2)
    (fun w c => ((w.1.1, c), w.2)) (fun t w => K.takes t w.1.1) lay := by
  have st {β : Type} := K.law_step (β := β) lay
  refine ⟨fun w c => ⟨rfl, fun _ => rfl, rfl, fun _ => .rfl⟩, fun r hr => K.law_init _ r (st _ _ ▸ hr), ?_,
    fun v e w c => (st _ _).trans ((K.law_coins (K.handOver_coins v e w.1 c) _).trans (congrArg _ (st _ _)).symm),
    fun v e w => ⟨fun h => (st _ _).trans (K.law_no w.1 w.2 v e h), fun h r hr => K.law_some w.1 w.2 v e h r (st _ _ ▸ hr)⟩,
    fun ρ v w => (K.law_call lay (.inr (none, .toss ρ v)) w.1 w.2).trans (K.law_coin lay w.1 w.2 ρ v),
    fun v a u out w h1 h2 h3 h4 h5 h6 => (K.law_call lay (.inr (some v, .final a u out)) w.1 w.2).trans
      ((K.law_gate lay w.1 w.2 v a u out ⟨h1, h2, h3, h4, h5, h6⟩).trans
        (congrArg _ (funext fun u' => (st (K.handOver v (a.entry u' out) w.1) w.2).symm))),
    fun v a u out w h => (K.law_call lay (.inr (some v, .final a u out)) w.1 w.2).trans (K.law_refused lay w.1 w.2 v a u out h),
    fun v w e e' h1 h2 h3 h4 => congrArg ((K.after lay).step · w.2) (K.handOver_congr w.1 v h1 (Engine.honestPart_congr h1 h2 h3 h4))⟩
  rintro (x | x) w c h
  · exact (st _ _).trans ((K.law_coins (K.outer_coins lay w.1 x c) _).trans (congrArg _ (st _ _)).symm)
  · exact absurd h (by simp)
theorem hands : Hands := by
  intro Q Z C R n ρ v ok hR hn t ht hd
  let K := rest Q Z C R
  have fit : Fit (· ∈ C) (Z.com ρ) := (ok.2 ρ).resolve_right fun h =>
    absurd (h.2.1.trans ((ht.1 ρ rfl).trans_eq (card_eq_zero.2 (image_eq_empty.1 h.1)))) (by omega)
  refine relayed (U := (K.after layout).upper) (ρ := rules n) (n := 14) v (setup_ok ok) ht hn (disjoint_left.2 fun j hj c =>
      disjoint_left.1 hd (mem_image_of_mem _ (by simpa [t, Engine.Task.old, Engine.Task.new, Engine.Task.to, Engine.Setup.on] using hj))
        (mem_filter.1 c).2) (ruled K layout) (rules_ok n t ht) (programs ht).1 (programs ht).2 hR (E := fun w => Ready C (Z.com ρ) v.sid w.1.1.1.shared.1.1)
    (fun _ _ => id)
    (((K.law_step layout _ _).trans (K.law_pure _ _)).symm ▸ (PMF.mem_support_pure_iff ..).2 rfl) fun e he r hr => ?_
  have et : taskOf v.key (Engine.honestPart e).t = .keygen (Z.com ρ) := congrArg (taskOf v.key) he
  have rd := ready (Q := Q) (sid := v.sid) fit hd ⟨0, 0, 0, 0, 0, 0, 0⟩
  rw [← et] at rd
  have h1 := (K.law_step layout (K.handOver v e _) _).symm.trans (rfl : _ = distM 0 ((K.after layout).upper.enter v e _)) ▸ hr
  have h2 (w : K.St) (h : Takes Q C w.1.1.shared.1.1 v.sid (taskOf v.key e.t)) : K.handOver v e w =
      sample (handed v (Engine.honestPart e)) >>= fun f => pure (some (), ({ w.1.1 with shared := (({ w.1.1.shared.1.1.name Q (· ∈ C) v.sid
        (taskOf v.key e.t) ⟨0, 0, 0, 0, 0, 0, 0⟩ with drawn := update w.1.1.shared.1.1.drawn v.sid f }, 0), w.1.1.shared.2) },
          update w.1.2 v.sid (Live e.t (Layout.unlisted e.told))), w.2) :=
    (if_pos trivial).trans (congrArg _ (if_pos h))
  rw [h2 _ rd.1] at h1
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
  obtain ⟨f, -, hf⟩ := (PMF.mem_support_bind_iff ..).1 hy
  cases (PMF.mem_support_pure_iff ..).1 hf
  exact rd.2 f
end MoulinUnaided.Joined.Witness
