import RobustTables.Witness.Signs.Most
import MoulinTables.Proof.Honest.Often
import MoulinTables.Proof.Honest.Point

/-! # The zero key with zero noise

Honest Commits give the sum `-μ` and a small commitment. All candidates are zero, and the signature of the true values is valid. -/
noncomputable section
namespace RobustTables.Witness.Signs
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Silent
open MoulinTables.Honest
open MoulinCores (Chal commitment Valid signature)
open Moulin (Digits phase bucket offsetBy column)
variable {p : Profile} {X : Firm p} {key : Key}

/-! ## The Commits of honest code -/
/-- The Commits of all members come from the true mask, zero noise and one pad for each pair. -/
def Calm (X : Firm p) (C' : Finset p.Party) (key : Key) (V : Vault p) (a : Name) (m : p.Party → Sent) : Prop :=
  ∃ (n : Named X.R) (π : Sym2 p.Party → Vec 5 Fq × Vec 6 Fq), m = fun j => X.cut (X.commitTerms key.1.2 a j (n.atZero C' (V.nonces a).mask j) 0 fun l => π s(j, l))
/-- A Commit reads the pads toward the other members alone. -/
theorem terms_congr {ε : ℝ} (ok : X.Ok ε) (A a j μ y) {π π' : p.Party → Vec 5 Fq × Vec 6 Fq} (h : ∀ l ∈ (members a).erase j, π l = π' l) :
    X.commitTerms A a j μ y π = X.commitTerms A a j μ y π' := by
  have e {O : Finset p.Party} (sub : O ⊆ members a) : ∑ l ∈ O.erase j, signed j l (π l) = ∑ l ∈ O.erase j, signed j l (π' l) :=
    sum_congr rfl fun l hl => by rw [h l (erase_subset_erase j sub hl)]
  simp only [commitTerms, Label.gather, (ok.panels a).1, (ok.panels a).2.1, e (O := p.wide a 0) subset_union_left, e (O := p.narrow a 0) subset_union_right]
/-- Under functions whose noise is zero, honest code forms calm Commits. -/
theorem calm_honestly {ε : ℝ} (ok : X.Ok ε) (C' : Finset p.Party) (F : X.Front) (V : Vault p) (g : (z : X.Ahead) → z.Val)
    (hg : ∀ z, g z ∈ (Ahead.law (fun _ => pure 0) z).support) (l : List Name) :
    Holds (By g) (fun m => ∀ a ∈ l, Calm X C' key V a (m a)) (honestly C' key F V l) := by
  have one (a : Name) : Holds (By g) (Calm X C' key V a) (each p.N fun j => (do remake early key.1.2 a j (← truth C' F V a j) : X.Whole Sent)) := by
    refine (holds_each fun j => ?_).mono fun m e => ⟨F.at' (some (.attempt a)), fun e => g (.inl (.pad a e (g (.inr a) (.inr e)))), e⟩
    refine Holds.bind (P := (· = claimed C' (F.at' (some (.attempt a))) a (V.nonces a).x (V.nonces a).mask (g (.inr a)) j)) (fun k hk => by rw [show k = _ from hk]; exact rfl) ?_
    rintro _ rfl
    refine Holds.bind (P := (· = (0 : Pair))) (fun y hy => (show y = _ from hy).trans ((PMF.mem_support_pure_iff ..).1 (hg (.inl (.noise ..))))) ?_
    rintro _ rfl
    refine (holds_each (v := fun l => if l ∈ (members a).erase j then g (.inl (.pad a s(j, l) (g (.inr a) (.inr s(j, l))))) else 0) fun l => ?_).bind ?_
    · split_ifs with h
      · exact fun _ e => (show _ = _ from e).trans (congrArg (fun k => (g (.inl (.pad a s(j, l) k)) : Vec 5 Fq × Vec 6 Fq)) (if_pos h))
      · exact rfl
    · rintro _ rfl
      exact congrArg X.cut (terms_congr ok _ _ _ _ _ fun l hl => if_pos hl)
  suffices s : ∀ (D : Set Name) (m₀ : Name → p.Party → Sent), (∀ a ∈ D, Calm X C' key V a (m₀ a)) → Holds (By g) (fun m => ∀ a, a ∈ D ∨ a ∈ l → Calm X C' key V a (m a))
      (l.foldlM (fun g a => update g a <$> each p.N fun j => (do remake early key.1.2 a j (← truth C' F V a j) : X.Whole Sent)) m₀) from
    (s ∅ 0 nofun).mono fun m h a ha => h a (.inr ha)
  induction l with
  | nil => exact fun D m₀ h a ha => h a (ha.resolve_right List.not_mem_nil)
  | cons b l ih =>
    intro D m₀ h
    rw [List.foldlM_cons]
    refine Holds.bind (P := fun m => ∀ a ∈ insert b D, Calm X C' key V a (m a)) (Holds.map ((one b).mono fun v hv a ha => ?_)) fun m hm =>
      (ih _ m hm).mono fun m h a ha => h a (by simp only [List.mem_cons, Set.mem_insert_iff] at ha ⊢; tauto)
    by_cases c : a = b
    · rw [c, update_self]; exact hv
    · rw [update_of_ne c]; exact h a (ha.resolve_left c)
/-- At each end of a run with the sampler that gives zero, the Commits of honest code are calm. -/
theorem ends_calm {ε : ℝ} (ok : X.Ok ε) (C C' : Finset p.Party) (Z : X.Cheats) (Q H next n) :
    ∀ r ∈ (ends C Z C' Q H (fun _ => pure 0) key next n).support, ∀ y ∈ r.1.1.given, Calm X C' key r.2.1.2.2 y.attempt (r.2.2 y.attempt) := by
  unfold ends closed
  refine Holds.fixed _ (Holds.aside _ (Holds.aside _ (holds_aside _ fun g hg => Holds.seq _ fun ⟨r, s⟩ => ?_)))
  exact (calm_honestly ok C' s.1 s.2.2 g hg _).bind fun m hm y hy => hm _ (List.mem_map_of_mem hy)

/-! ## A calm position -/
/-- The position holds the sum and the commitment of a calm attempt. -/
def Small (key : Key) (V : Vault p) (x : Position) (e : Vec 5 Fq) : Prop := e = -(V.nonces x.attempt).mask ∧
  ∃ r d, 11 ≤ r ∧ d.length ≤ 25 ∧ d.sum = 0 ∧ x.commit = committed r key.1.2 e d
/-- The zero matrix maps all to zero. -/
theorem zero_app (v : Vec 5 Fq) : Mat.app 0 v = 0 := by funext c; simp [Mat.app, ringMul]
/-- An attempt in stock that is formed from calm Commits under the zero matrix is small. -/
theorem small_of_calm (hC : CleanForms) {ε : ℝ} (ok : X.Ok ε) {C' : Finset p.Party} (card : #C' = p.f) (hr : 11 ≤ X.digits) (hT : p.T₂ ≤ 25) (hA : key.1.2 = 0)
    {V : Vault p} {x : Position} {e m} (calm : Calm X C' key V x.attempt m) (h : (⟨x.attempt, e, x.commit⟩ : Stock) = X.stocked key.1.2 x.attempt m) : Small key V x e := by
  obtain ⟨n, π, rfl⟩ := calm
  obtain ⟨a, d, len, sum, w⟩ := hC p X ε C' key.1.2 x.attempt n (V.nonces x.attempt).mask (fun _ => 0) π ok card
  rw [← h] at a w
  exact ⟨by simpa [modq_zero] using a, _, d, hr, len ▸ hT, by simpa [modq_zero, hA, zero_app] using sum, w⟩
variable {H : Bytes → Out} {V : Vault p} {l : Listing p} {x : Position} {e : Vec 5 Fq}
/-- All candidates at a small position are zero. -/
theorem Small.candidate (h : Small key V x e) (hA : key.1.2 = 0) (y j) : p.candidate key.1.2 x.commit y j = 0 := by
  obtain ⟨-, r, d, hr, hT, sum, w⟩ := h
  funext i
  obtain ⟨ε, hε, a⟩ := digits_near r i d
  have := digits_small hr hT
  have col (j : Fin 5) (g : ZMod 512) : rot g (column 0 j) = 0 := scale_zero _
  obtain ⟨m, b, c⟩ : ∃ m : ℤ, |m| ≤ 104 ∧ offsetBy key.1.2 (x.commit + phase (key.1.2.app (modq y.int))) (p.chosen key.1.2 x.commit y j) i = m := by
    rw [offsetBy, w, committed]
    refine four_small _ _ _ _ i (ε := ε) ?_ (hε.trans (by omega))
    simp only [Pi.add_apply, hA, zero_app, col, Pi.zero_apply, add_zero, a, sum, zero_add]
  exact (small_digit b c).1
/-- So all its challenges are the one at zero. -/
theorem Small.chal (h : Small key V x e) (hA : key.1.2 = 0) (y j) : chalAt H key l x y j = sampleInBall (H (commitment H key.pub.pk l.msg 0)) := by
  rw [chalAt, hashAt, h.candidate hA]
/-- The stock verifier accepts the signature of the true values. -/
theorem Small.valid (h : Small key V x e) (hA : key.1.2 = 0) (hs : key.2 = 0) (y j) : Valid H key.pub.pk l.msg (sigAt H key V l x y j (e, 0)) := by
  have w := h.candidate hA y j
  obtain ⟨rfl, r, d, hr, hT, sum, hw⟩ := h
  refine completes p H key V l x y j _ r d sum hw ?_
  set c := chalAt H key l x y j
  have t : key.pub.2 = 0 := by simp [Key.pub, Common.image, hA, hs, zero_app, modq_zero]
  have high0 : highBits 0 = 0 := funext fun i => (by decide +kernel : useHint false 0 = 0)
  have z : (sigAt H key V l x y j (-(V.nonces x.attempt).mask, 0)).z = modq y.int + offset (p.chosen key.1.2 x.commit y j) := by
    simp only [sigAt, Profile.assemble, signature, hs, Prod.fst_zero, scale_zero, modq_zero, add_zero, add_neg_cancel, zero_add]; rfl
  refine ⟨?_, ?_, ?_⟩
  · have : size y.int ≤ 4 := size_le_iff.2 fun i => by have := (y i).2; simp only [Plus.int]; omega
    rw [z]
    exact ((size_add ..).trans (add_le_add ((size_centred_modq _).trans this) (Rate.size_offset _))).trans_lt (by norm_num)
  · have := digits_small hr hT
    have low0 : Common.low 0 = 0 := funext fun i => by simp [Common.low_form, modpm]
    simp only [t, hs, hA, low0, zero_app, Prod.snd_zero, scale_zero, sub_zero, modq_zero, centred_zero, size_zero, digitError]; omega
  · have up0 : scaleUp (high 0) = 0 := funext fun i => by simp [scaleUp, high_form, modpm]
    have : (sigAt H key V l x y j (-(V.nonces x.attempt).mask, 0)).h = fun _ => false := funext fun i => by
      have a : key.pub.1.2 = 0 := hA
      rw [hA] at w
      simp only [sigAt, Profile.assemble, signature, t, a, w, up0, zero_app, scale_zero, sub_zero, high0, ne_eq, not_true, decide_false]
    rw [this]; simp [weight]

end RobustTables.Witness.Signs
