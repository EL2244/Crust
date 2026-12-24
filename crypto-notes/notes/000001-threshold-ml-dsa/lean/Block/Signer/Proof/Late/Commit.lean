import Block.Signer.Proof.Late.Link
/-! # The link at a commitment -/
noncomputable section
set_option linter.unusedSectionVars false
namespace BlockSigner.Late
open Moulin Moulin.IdealSigner
open Common Classical Function
open Common.Hop (fixed_bind fixed_map fixed_pure)
open Chain (ePoint)
open Moulin.Proof.Chain (swapped)
open Shared.Gauss.Core (support_fixed)
open scoped ENNReal
open Moulin.IdealSigner.Released (draws mean_draws_cons draws_update)
variable [S : Setting]
attribute [local irreducible] ranked moved firstPassing pick digest

/-- The draws of the first simulator at a commitment: the 16 values, the response and w. -/
def after (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (ν : PMF Pair) : PMF ((Fin 16 → Out) × Pair × Vec 6 Fq) :=
  (unif (Fin 16 → Out)).bind fun o => ν.bind fun z =>
    ((firstPassing (balls H o)).elim (unif _) fun l => .pure (image A z - scale (balls H o l) t)).map (o, z, ·)
theorem mean_after (g : Fixed) (no j m r p σ T pk t τ mu) (Φ) : mean (fixed g (afterMu no j m r p σ T pk t τ mu)) Φ =
    mean (after (seenH g T) pk.A t (around no.2 τ)) fun u => Φ (some u.2.2,
      opened σ no j { τ with y := (modq u.2.1.1, modq u.2.1.2) } m mu (picked S.D (seenH g T) (spots (σ.files no) pk.A u.2.2 r p) u.1),
      written T (spots (σ.files no) pk.A u.2.2 r p) mu u.1) := by
  simp only [afterMu, after, fixed_bind, fixed_sample, fixed_ball (read_at g T), PMF.pure_bind, mean_bind, mean_map, fixed_pure, mean_pure]
  refine congrArg _ (funext fun o => congrArg _ (funext fun z => ?_))
  unfold picked
  cases firstPassing (balls (seenH g T) o) <;> simp only [Option.elim, fixed_sample, fixed_pure] <;> rfl
theorem one_le_swapped : 1 ≤ ENNReal.ofReal swapped := ENNReal.one_le_ofReal.2 Proof.Chain.Dither.one_le_swapped
theorem after_le {A : Mat} (G : Chain.Good A) (H t) (τ : Attempt) {k} (hk : k ∈ S.D.sets) (ψ : Vec 6 Fq → (Fin 16 → Out) → ℝ≥0∞) :
    mean (after H A t (around k τ)) (fun u => ψ u.2.2 u.1) ≤ .ofReal swapped * mean (unif _) fun w => mean (unif _) (ψ w) := by
  simp only [after, mean_bind, mean_map]
  rw [mean_comm (unif (Vec 6 Fq)), ← mean_mul]
  refine mean_mono _ fun o _ => ?_
  cases firstPassing (balls H o)
  · simp only [Option.elim, mean_const]; exact le_mul_of_one_le_left' one_le_swapped
  · simp only [Option.elim, mean_pure]; exact around_le G τ hk _ (ψ · o)
theorem draws_off {A X : Type} [DecidableEq A] {x₀ : X} {law : A → PMF X} {l : List A} {a : A} (h : a ∉ l) :
    ∀ V ∈ (draws x₀ law l).support, V a = x₀ := by
  induction l with
  | nil => intro V hV; rw [(PMF.mem_support_pure_iff ..).1 hV]
  | cons b l ih =>
    intro V hV
    obtain ⟨x, -, hV⟩ := (PMF.mem_support_bind_iff ..).1 hV
    obtain ⟨W, hW, rfl⟩ := (PMF.mem_support_map_iff ..).1 hV
    exact (update_of_ne (fun e : a = b => h (e ▸ List.mem_cons_self)) ..).trans (ih (fun c => h (List.mem_cons_of_mem _ c)) W hW)

/-! ## The owners of the new points -/
def owning (own : Owner) (pts : Fin 16 → Bytes) (a : Spot) : Owner := fun y => if ∃ k, pts k = y then some a else own y
section
variable {own : Owner} {pts : Fin 16 → Bytes} {a : Spot} {V : Verdicts} {T : Table} {x : Fp × Bool} (new : ∀ y, own y ≠ some a)
include new
omit new in
theorem armed_on (k) : Armed (owning own pts a) (update V a x) (pts k) ↔ x.2 = true := by
  unfold Armed owning; rw [if_pos ⟨k, rfl⟩]; simp
theorem armed_off {y} (h : ¬ ∃ k, pts k = y) : Armed (owning own pts a) (update V a x) y ↔ Armed own V y := by
  unfold Armed owning; rw [if_neg h]
  exact exists_congr fun b => and_congr_right fun hb => by rw [update_of_ne fun e : b = a => new y (e ▸ hb)]
theorem layers_same : upper own (update V a x) T = upper own V T ∧ lowerT own (update V a x) T = lowerT own V T := by
  have e (y) : Armed own (update V a x) y ↔ Armed own V y :=
    exists_congr fun b => and_congr_right fun hb => by rw [update_of_ne fun e : b = a => new y (e ▸ hb)]
  constructor <;> funext y <;> simp only [upper, lowerT, e]
variable (inj : Injective pts) (free : ∀ k, T (pts k) = none) (o : Fin 16 → Out)
include inj free
theorem layers_owning : upper (owning own pts a) (update V a x) (T.write pts o) =
      (if x.2 then (upper own V T).write pts o else upper own V T) ∧
    lowerT (owning own pts a) (update V a x) (T.write pts o) = if x.2 then lowerT own V T else (lowerT own V T).write pts o := by
  constructor <;> funext y <;> by_cases h : ∃ k, pts k = y
  · obtain ⟨k, rfl⟩ := h
    simp only [upper, armed_on]
    cases x.2 <;> simp [write_at inj, upper, free]
  · have off : ∀ k, pts k ≠ y := not_exists.1 h
    simp only [upper, armed_off new h]
    cases x.2 <;> simp [write_off off, upper]
  · obtain ⟨k, rfl⟩ := h
    simp only [lowerT, armed_on]
    cases x.2 <;> simp [write_at inj, lowerT, free]
  · have off : ∀ k, pts k ≠ y := not_exists.1 h
    simp only [lowerT, armed_off new h]
    cases x.2 <;> simp [write_off off, lowerT]
end

variable (G : Both)
theorem steps_commit (no k m r p) : Steps G (.commit no k m r p) := fun F F' one H j I => by
  rcases h : opening j.σ no k with _ | ⟨pk, t, τ⟩
  · have := H none j I
    have z (V) : mid true G (.commit no k m r p) (j.at V) = .pure (none, j.at V) :=
      mid_refused true G (show opening (zero V j.σ) no k = none by rw [zero_opening, h]; rfl) ..
    rw [mean_right] at this
    rw [mean_book, old_commit, h, mean_right]
    simp only [z, Option.elim, fixed_pure, mean_pure]
    exact this
  obtain ⟨hk, ha, hs, hn⟩ := opening_some h
  have adm : no.2 ∈ S.D.sets := I.admitted.of ha
  have fine : Chain.Good pk.A := by cases I.sound.key _ hk; exact I.fine
  have out : (no, k) ∉ j.l := fun c => by
    obtain ⟨x, hx, f⟩ := I.inside _ c
    rw [Option.some.inj (hx.symm.trans ha), hs] at f; exact f
  have new (y) : j.own y ≠ some (no, k) := fun e => out (I.owned y _ e).1
  set H₀ := seenH (drop G) j.T with hH
  set mu := muAt H₀ pk m with hmu
  let sp (w) := spots (j.σ.files no) pk.A w r p
  let pts (w) := point (sp w) mu
  let ν := after H₀ pk.A t (around no.2 τ)
  let j' (u : (Fin 16 → Out) × Pair × Vec 6 Fq) : Ghost :=
    ⟨j.i, opened j.σ no k { τ with y := (modq u.2.1.1, modq u.2.1.2) } m mu (picked S.D H₀ (sp u.2.2) u.1),
      written j.T (sp u.2.2) mu u.1, { j.B with opened := update j.B.opened (no, k) (some (m, mu)) }, (no, k) :: j.l,
      update j.law (no, k) (joint no.2), if Repeats S.D (sp u.2.2) then j.own else owning j.own (pts u.2.2) (no, k)⟩
  let yes (V : Verdicts) (x) (u : (Fin 16 → Out) × Pair × Vec 6 Fq) := F' (some u.2.2, (j.i, (opened (zero V j.σ) no k
    { blank V (no, k) τ with y := (modq u.2.1.1, modq u.2.1.2) } m mu (picked S.D H₀ (sp u.2.2) u.1),
    written (upper j.own V j.T) (sp u.2.2) mu u.1), update V (no, k) x), j.σ.log.length + 1, lowerT j.own V j.T)
  let nay (V : Verdicts) (x) (w o) :=
    let T₁ := written (lowerT j.own V j.T) (sp w) mu o; let H₁ := seenH (laid (drop G) T₁) (upper j.own V j.T)
    F' (some w, (j.i, (opened (zero V j.σ) no k (blank V (no, k) τ) m mu (picked S.D H₁ (sp w) fun l => H₁ (pts w l)),
      upper j.own V j.T), update V (no, k) x), j.σ.log.length + 1, T₁)
  have left : mean (fixed (drop G) (bookHost (.commit no k m r p) j.left)) F = mean ν fun u => F (some u.2.2, (j' u).left) := by
    rw [mean_book]
    simp only [old_commit, h, Option.elim, fixed_bind, fixed_mu' (read_at _ _), PMF.pure_bind, mean_after]; rfl
  have right (V) : mean (mid true G (.commit no k m r p) (j.at V)) F' = mean (joint no.2) fun x =>
      if x.2 then mean ν (yes V x) else mean (unif _) fun w => mean (unif _) (nay V x w) := by
    have z : opening (zero V j.σ) no k = some (pk, t, blank V (no, k) τ) := by rw [zero_opening, h]; rfl
    simp only [Ghost.at, mean_mid_commit true G z hn, old_commit, z, Option.elim, fixed_bind, fixed_mu' (read_at _ _), PMF.pure_bind,
      mean_after, seen_layers, around_blank, if_true, show (zero V j.σ).files = j.σ.files from rfl]; rfl
  have each (u) (hu : u ∈ ν.support) : F (some u.2.2, (j' u).left) ≤ ind (∃ l, j.T (pts u.2.2 l) ≠ none) +
      (factor (j.σ.log.length + 1) * mean (joint no.2) (fun x => mean (draws (0, false) j.law j.l) fun V =>
        if x.2 then yes V x u else nay V x u.2.2 u.1) + slack (j.σ.log.length + 1)) := by
    by_cases c : ∃ l, j.T (pts u.2.2 l) ≠ none
    · rw [ind_pos c]; exact (one _).trans le_self_add
    have free : ∀ l, j.T (pts u.2.2 l) = none := by simpa using c
    have inj (h : ¬ Repeats S.D (sp u.2.2)) : Injective (pts u.2.2) := points_inj fine h _
    have wne {y} (h : written j.T (sp u.2.2) mu u.1 y ≠ none) : j.T y ≠ none ∨ ∃ l, pts u.2.2 l = y := by
      unfold written at h; split_ifs at h; exacts [.inl h, write_ne (T := j.T) (x := pts u.2.2) (o := u.1) h]
    have len : mu.length = 64 := by rw [hmu, mu_eq]; exact Shared.Gauss.Core.length_muOf ..
    have I' : (j' u).Inv := by
      refine ⟨I.fine, I.admitted.set .., ⟨I.sound.key, fun y hy => ?_, ?_, hn⟩, List.nodup_cons.2 ⟨out, I.nodup⟩, fun a ha' => ?_, fun a ha' x hx => ?_, fun y a e => ?_⟩
      · rcases wne hy with e | ⟨l, rfl⟩
        · obtain ⟨n, hn, e⟩ := I.sound.written y e; exact ⟨n, List.mem_cons_of_mem _ hn, e⟩
        · exact ⟨mu, List.mem_cons_self, len, _, rfl⟩
      · refine (Set.encard_le_encard (t := {x | j.T x ≠ none} ∪ Set.range (pts u.2.2)) fun x hx => wne hx).trans
          ((Set.encard_union_le ..).trans ?_)
        have : (Set.range (pts u.2.2)).encard ≤ 16 := by rw [← Set.image_univ]; exact (Set.encard_image_le ..).trans (by simp)
        refine (add_le_add I.sound.few this).trans (le_of_eq ?_)
        simp only [j', opened, List.length_cons]; push_cast; ring
      · by_cases e : a = (no, k)
        · subst e
          refine ⟨?_, (attempt_set ..).trans (by rw [ha, Option.map_some, if_pos rfl]), ?_⟩
          exact show update j.law (no, k) (joint no.2) (no, k) = joint no.2 from update_self ..
        · obtain ⟨x, hx, f⟩ := I.inside a ((List.mem_cons.1 ha').resolve_left e)
          refine ⟨x, (attempt_set ..).trans (by rw [hx, Option.map_some, if_neg e]), ?_⟩
          simp only [j', update_of_ne e]
          revert f; cases x.stage <;> try exact id
          exact fun ⟨z, b, f⟩ => ⟨z, b, by simpa only [update_of_ne e] using f⟩
      · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 ((attempt_set ..).symm.trans hx)
        rw [if_neg fun e : a = (no, k) => ha' (e ▸ List.mem_cons_self)]
        exact I.outside a (fun e => ha' (List.mem_cons_of_mem _ e)) z hz
      · have old (e : j.own y = some a) : a ∈ (j' u).l ∧ ∃ m mu r, (j' u).B.opened a = some (m, mu) ∧ mu.length = 64 ∧ y = mu ++ r := by
          obtain ⟨b, d⟩ := I.owned y a e
          exact ⟨List.mem_cons_of_mem _ b, by simp only [j']; rwa [update_of_ne fun z : a = (no, k) => out (z ▸ b)]⟩
        simp only [j'] at e
        split_ifs at e
        · exact old e
        simp only [owning] at e
        split_ifs at e with d
        · obtain ⟨l, rfl⟩ := d; cases e
          exact ⟨List.mem_cons_self, m, mu, _, update_self .., len, rfl⟩
        · exact old e
    refine le_add_left ((H _ _ I').trans_eq (congrArg (fun z => factor (j.σ.log.length + 1) * z + slack (j.σ.log.length + 1)) ?_))
    rw [mean_right, mean_draws_cons, show (j' u).law = update j.law (no, k) (joint no.2) from rfl, update_self, draws_update _ out]
    refine congrArg _ (funext fun x => mean_congr _ fun V hV => ?_)
    have st : zero (update V (no, k) x) (j' u).σ = opened (zero V j.σ) no k (blank (update V (no, k) x) (no, k)
        { τ with y := (modq u.2.1.1, modq u.2.1.2) }) m mu (picked S.D H₀ (sp u.2.2) u.1) :=
      congrArg (fun σ : State => { σ with log := (m, mu) :: j.σ.log }) ((zero_set x).trans (congrArg _ (blank_stage ..)))
    have off : V (no, k) = (0, false) := draws_off out V hV
    simp only [Ghost.at, st]
    by_cases rep : Repeats S.D (sp u.2.2)
    · obtain ⟨a, b⟩ := layers_same (V := V) (x := x) (T := j.T) new
      simp only [j', written, picked, if_pos rep, a, b, blank, update_self, off, yes, nay]
      obtain ⟨v, _ | _⟩ := x <;> simp only [Bool.false_eq_true, if_true, if_false] <;> rfl
    obtain ⟨a, b⟩ := layers_owning (V := V) (x := x) new (inj rep) free u.1
    have wr (T) : written T (sp u.2.2) mu u.1 = T.write (pts u.2.2) u.1 := if_neg rep
    simp only [j', wr, if_neg rep, a, b, blank, update_self, off, yes, nay]
    obtain ⟨v, _ | _⟩ := x <;> simp only [Bool.false_eq_true, if_true, if_false]
    · have e : picked S.D (seenH (laid (drop G) ((lowerT j.own V j.T).write (pts u.2.2) u.1)) (upper j.own V j.T)) (sp u.2.2)
          (fun l => seenH (laid (drop G) ((lowerT j.own V j.T).write (pts u.2.2) u.1)) (upper j.own V j.T) (pts u.2.2 l)) =
          picked S.D H₀ (sp u.2.2) u.1 := by
        have hit (l) : seenH (laid (drop G) ((lowerT j.own V j.T).write (pts u.2.2) u.1)) (upper j.own V j.T) (pts u.2.2 l) = u.1 l := by
          simp [seenH, laid, upper, free, write_at (inj rep)]
        have ball : balls (seenH (laid (drop G) ((lowerT j.own V j.T).write (pts u.2.2) u.1)) (upper j.own V j.T)) u.1 = balls H₀ u.1 := by
          funext l
          rw [balls, balls, hH, ← seen_layers (drop G) j.own V j.T]
          simp only [seenH, laid]
          rw [write_off (x := pts u.2.2) fun i => point_ne _ mu i _]
        simp only [hit, picked, ball]
      rw [e]; rfl
    · rfl
  rw [left, mean_right, funext right]
  refine (mean_mono _ each).trans ?_
  have a : mean ν (fun u => ind (∃ l, j.T (pts u.2.2 l) ≠ none)) ≤ .ofReal swapped * ((16 * S.C.attempts : ℕ) * .ofReal ePoint) := by
    refine (after_le fine _ _ _ adm fun w _ => ind (∃ l, j.T (pts w l) ≠ none)).trans (mul_le_mul_right ?_ _)
    simp only [mean_const]
    exact points_rare _ _ _ _ _ _ _ (I.sound.few.trans (by exact_mod_cast Nat.mul_le_mul_left 16 hn.le))
  have b : mean ν (fun u => mean (joint no.2) fun x => mean (draws (0, false) j.law j.l) fun V =>
      if x.2 then yes V x u else nay V x u.2.2 u.1) ≤ .ofReal swapped * mean (draws (0, false) j.law j.l) fun V => mean (joint no.2) fun x =>
      if x.2 then mean ν (yes V x) else mean (unif _) fun w => mean (unif _) (nay V x w) := by
    rw [mean_comm ν, mean_comm (draws ..), ← mean_mul]
    refine mean_mono _ fun x _ => ?_
    rw [mean_comm ν, ← mean_mul]
    refine mean_mono _ fun V _ => ?_
    split_ifs
    exacts [le_mul_of_one_le_left' one_le_swapped, after_le fine _ _ _ adm (nay V x)]
  rw [mean_add, mean_add_const, mean_mul, add_left_comm]
  refine add_le_add ((mul_le_mul_right b _).trans_eq ?_) ((add_le_add a le_rfl).trans_eq ?_)
  · rw [← mul_assoc, factor, factor, mul_assoc _ _ (ENNReal.ofReal swapped), ← pow_succ,
      show S.C.attempts - (j.σ.log.length + 1) + 1 = S.C.attempts - j.σ.log.length by omega]
  · rw [slack, slack, show S.C.attempts - j.σ.log.length = S.C.attempts - (j.σ.log.length + 1) + 1 by omega]; push_cast; ring
theorem steps (x : Call) : Steps G x := by
  cases x
  case commit => exact steps_commit G _ _ _ _ _
  case test => exact steps_test G _ _ _
  case release => exact steps_release G _ _
  all_goals exact steps_other G ⟨nofun, nofun, nofun⟩
end BlockSigner.Late
