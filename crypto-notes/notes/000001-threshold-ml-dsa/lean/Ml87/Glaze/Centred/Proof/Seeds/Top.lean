import Ml87.Glaze.Centred.Proof.Seeds.Tables
import Ml87.Glaze.Centred.Proof.Service.Calls
-- A copy of `Glaze.Centred.Proof.Seeds.Top` at the constants of ML-DSA-87.
/-! # Values from one secret act as fresh values -/
noncomputable section
namespace Glaze.Game.Generated.Secret
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Serves
open Finset hiding image
open Gyre.Links (closed Nil dist)
open scoped ENNReal
variable {Γ : Setting} {π : Coined} {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop} (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr R R₀ : ℕ)
  (A : Adversary (scheme₀ π D test) (Claimed π.toPrimitives Γ))

theorem pr_val {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V Prop) : (Env.random ν).Pr p = (val ν p fun _ => none).toReal :=
  (Env.pr_eq_mean ..).trans (congrArg _ (mean_pure ..))
def keysOf (c : Coins Γ) : Listed Γ π.toPrimitives := fun l => ((π.idKey (c l).1).1, (π.kemKey (c l).2).1)
def secretsOf (c : Coins Γ) (l : Party Γ.ρ) : π.sig.SK × π.kem.DK := ((π.idKey (c l).1).2, (π.kemKey (c l).2).2)
def opening (keys : Listed Γ π.toPrimitives) : View π D test := ⟨⟨(), C.toList.map .corrupt⟩, fun _ => (fun _ => (none, {}), {}, fun _ => none), { keys }⟩
def told (s : Party Γ.ρ → Dig) := A ((), fun l => if l ∈ C then some (s l, fun _ => (0, none, {}), {}, fun _ => none) else none)
/-- The two games after their set-up. -/
def realPlay (s : Party Γ.ρ → Dig) (keys : Listed Γ π.toPrimitives) (ω : Hid Γ) :=
  (told C A s).serve (model₀ π D test R₀ n.Qa n.Qs Qr).answer ((opening C keys).real ω) >>= fun r => forged₀ R r.1 r.2
def freshPlay (s : Party Γ.ρ → Dig) (g : Config (scheme₅ π.toPrimitives D test)) := (told C A s).serve (answer₅ R₀ n.Qa n.Qs Qr) g >>= fun r =>
  onOracles (forgedOn (ora := call) (use := byKeys) (list := fun _ k => k) (fun _ vk m s => pure (π.checks vk m s)) R r.1 r.2)
def enrol (s : Party Γ.ρ → Dig) (l : Party Γ.ρ) : Prog (Move (scheme₀ π D test)) Move.Reply (Option Unit) :=
  let ora (z : Ora₀ Γ.ρ) := call (Q := Move (scheme₀ π D test)) (R := Move.Reply) (.oracle (.inr z))
  do call (Q := Move (scheme₀ π D test)) (.ideal (some l) (.enrol (π.idKey (← ora (.identity (s l)))).1 (π.kemKey (← ora (.kem (s l)))).1))
theorem unseeded_eq (x) : unseeded₀ C A x = sample (Common.unif (Party Γ.ρ → Dig)) >>= fun s =>
    Prod.fst <$> (forMembers C none (enrol s) >>= fun _ => told C A s).serve privately fun _ => none := rfl

section Counts
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool} {p : Prog Q R α} {k m : ℕ}
theorem law_after {f : α → Prog Q R β} (hp : p.Calls o k) (hf : ∀ a, Law.Calls o (f a) m) : Law.Calls o (p >>= f) (k + m) := by
  induction p generalizing k with
  | ret a => exact calls_mono (hf a) le_add_self
  | draw l g ih => exact fun b _ => ih b (hp b)
  | ask x g ih => have := hp.1; exact ⟨by omega, fun r => calls_mono (ih r (hp.2 r)) (by omega)⟩
theorem law_map (f : α → β) (hp : Law.Calls o p m) : Law.Calls o (f <$> p) m := by
  induction p generalizing m with
  | ret a => trivial
  | draw l g ih => exact fun b e => ih b (hp b e)
  | ask x g ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem law_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, (h x s).Calls o' (o x).toNat) (hp : Law.Calls o p m) (s : σ) :
    Law.Calls o' (p.serve h s) m := by
  induction p generalizing m s with
  | ret a => trivial
  | draw l g ih => exact fun b e => ih b (hp b e) s
  | ask x g ih => have := hp.1; exact calls_mono (law_after (hh x s) fun r => ih r.1 (hp.2 _) r.2) (by omega)
end Counts
theorem counted (h : Counted₀ n A) : Counted₅ n (unseeded₀ C A) := fun x => by
  have all {o : Move (scheme₀ π D test) → Bool} {o' : Move (scheme₅ π.toPrimitives D test) → Bool} {m} (h : ∀ x, Law.Calls o (A x) m)
      (pass : ∀ y T, (privately y T).Calls o' (o y && !(y matches .oracle (.inr _))).toNat) (e : ∀ c vk ek, o (.ideal c (.enrol vk ek)) = false) :
      Law.Calls o' (unseeded₀ C A x) m := fun s _ => law_map _ <| by
    rw [serve_seq, ← Nat.zero_add m]
    refine law_after (serve₁ (each₀ fun l => ?_) pass _) fun r => law_serve (fun y T => (pass y T).mono ?_) (h _) _
    · refine .ite (bind₀ (.call_zero ?_ _) fun _ => bind₀ (.call_zero ?_ _) fun _ => .call_zero ?_ _) (.pure _ _) <;> simp [e]
    · cases o y <;> simp [Bool.toNat_le]
  have own {o'} (z) (T : Own Γ) {k} : (privately (D := D) (test := test) (π := π) (.oracle (.inr z)) T).Calls o' k := elim₀ (Prog.Calls.sample _ _).map fun _ => trivial
  refine ⟨all (fun x => (h x).1) (fun y T => ?_) fun _ _ _ => rfl, all (fun x => (h x).2) (fun y T => ?_) fun _ _ _ => rfl⟩
  all_goals rcases y with (_ | _) | _ | _ | ⟨_, _ | _ | _⟩ <;> first | exact own .. | exact (Prog.Calls.call _).map | trivial
theorem real_eq : generated₀ C n Qr R R₀ A = (mean (Common.unif _) fun s : Party Γ.ρ → Dig => val laws₀ ((each _ fun l => do
    pure ((π.idKey (← call (R := Hashes₀ π Γ) (.inr (.identity (s l))))).1, (π.kemKey (← call (R := Hashes₀ π Γ) (.inr (.kem (s l))))).1)) >>= fun keys =>
    realPlay C n Qr R R₀ A s keys (s, fun _ => 0)) fun _ => none).toReal := by
  simp only [generated₀, pr_val, Model.game, Model.play, bind_assoc, pure_bind, val_sample]; rfl
theorem fresh_eq : generated C n Qr R R₀ (unseeded₀ C A) = (mean (Common.unif _) fun s : Party Γ.ρ → Dig => mean (Common.unif _) fun c : Coins Γ =>
    val laws₀ ((forMembers C none (enrol s)).serve (answer₅ R₀ n.Qa n.Qs Qr) ((opening C (keysOf c)).fresh (secretsOf c)) >>= fun r =>
    freshPlay C n Qr R R₀ A s r.2) fun _ => none).toReal := by
  have none' : join (π := π) (Γ := Γ) (fun _ => none) (fun _ => none) = fun _ => none := funext fun | .inl _ => rfl | .inr _ => rfl
  rw [mean_comm, ← mean_unif_congr (Equiv.arrowProdEquivProdArrow _ _ _).symm, mean_unif_prod]
  simp only [generated, pr_val, Model.game, Model.play, bind_assoc, pure_bind, unseeded_eq]
  rw [val_same (keys_same π.id_eq _), val_sample]
  refine congrArg _ (congrArg _ (funext fun a => ?_))
  rw [val_same (keys_same π.kem_eq _), val_sample]
  refine congrArg _ (funext fun b => ?_)
  rw [serve_seq, serve_sample, bind_map_left, bind_assoc, val_sample]
  simp only [serve_map, bind_map_left]
  refine congrArg _ (funext fun s => (val_private R₀ n.Qa n.Qs Qr (forgedOn (fun _ vk m s => pure (π.checks vk m s)) R) ..).trans ?_)
  simp only [none', serve_seq, bind_assoc, View.fresh, opening, log₅, List.map_map]; rfl
theorem val_enrol {s : Party Γ.ρ → Dig} (inj : Set.InjOn s C) (c : Coins Γ) (sk) (k : Config (scheme₅ π.toPrimitives D test) → Prog (Hash₀ π Γ) (Hashes₀ π Γ) Prop)
    {N : ℕ} (e : Fin N → Party Γ.ρ) (keys : Listed Γ π.toPrimitives) :
    val laws₀ ((each N fun j => if e j ∈ C then enrol s (e j) else pure none).serve (answer₅ R₀ n.Qa n.Qs Qr) ((opening C keys).fresh sk) >>= fun r => k r.2)
      (filled C s c) = val laws₀ (k ((opening C fun l => if l ∈ C ∧ ∃ j, e j = l then keysOf c l else keys l).fresh sk)) (filled C s c) := by
  induction N generalizing keys with
  | zero => simp only [each_zero, serve_pure, pure_bind, IsEmpty.exists_iff, and_false, if_false]
  | succ N ih =>
    simp only [each_succ, serve_seq, serve_pure, bind_assoc, pure_bind]
    split
    next m =>
      have bad : ∀ i ∈ some (e 0), ((opening (D := D) (test := test) C keys).fresh sk).log.Corrupt i := by
        rintro _ ⟨⟩; simpa [View.fresh, log₅, opening, Log.Corrupt] using m
      rw [enrol]
      simp only [serve_seq, serve_call, answer₅, Model.answer, bind_assoc, bind_map_left, if_pos bad]
      rw [val_old (v := (c (e 0)).1) (by simp only [filled, any_at inj m, Option.map_some]), val_old (v := (c (e 0)).2) (by simp only [filled, any_at inj m, Option.map_some])]
      refine .trans (congrArg (val _ · _) ?_) ((ih (fun j => e j.succ) (update keys (e 0) (keysOf c (e 0)))).trans (congrArg (fun y => val _ (k ((opening C y).fresh sk)) _) ?_))
      · simp only [onOracles, register, View.fresh, opening, map_pure, via_pure, pure_bind, Option.elim]; erw [if_neg id]; rfl
      · funext l; by_cases q : e 0 = l
        · subst q; simp [m]
        · simp [Fin.exists_fin_succ, q, Ne.symm q]
    next m =>
      refine (ih (fun j => e j.succ) keys).trans (congrArg (fun y => val _ (k ((opening C y).fresh sk)) _) (funext fun l => ?_))
      by_cases q : e 0 = l
      · subst q; simp [m]
      · simp [Fin.exists_fin_succ, q]
/-- The seeds differ, and none is zero. -/
def Sound (s : Party Γ.ρ → Dig) : Prop := Injective s ∧ ∀ l, s l ≠ 0
theorem unsound : mean (Common.unif (Party Γ.ρ → Dig)) (fun s => ind (¬ Sound s)) ≤ (Γ.ρ.N * Γ.ρ.N + Γ.ρ.N : ℕ) * eps := by
  refine (mean_mono _ fun s _ => ind_mono (p' := (∃ p ∈ (univ : Finset (Party Γ.ρ)).offDiag, s p.1 = s p.2) ∨ ∃ l ∈ univ, s l = 0) fun h => by_contra fun q =>
    h ⟨fun x y e => by_contra fun u => q (.inl ⟨(x, y), by simpa using u, e⟩), fun l e => q (.inr ⟨l, mem_univ _, e⟩)⟩).trans ((mean_ind_or_le ..).trans ?_)
  rw [Nat.cast_add, add_mul]
  refine add_le_add ((mean_ind_exists_le ..).trans ?_) ((mean_ind_exists_le ..).trans ?_)
  · rw [sum_congr rfl fun p m => guess p.1 (· p.2) fun v u => update_of_ne (mem_offDiag.1 m).2.2.symm .., sum_const, nsmul_eq_mul, offDiag_card]
    gcongr; simp
  · rw [sum_congr rfl fun l _ => guess l (fun _ => 0) fun _ _ => rfl]; simp
theorem plays (h : Counted₀ n A) {s : Party Γ.ρ → Dig} (inj : Set.InjOn s C) (c : Coins Γ) {sk} (hsk : ∀ i ∉ C, sk i = secretsOf c i) :
    mean (Common.unif _) (fun t => if Sound (C.piecewise s t) then val laws₀ (realPlay C n Qr R R₀ A s (keysOf c) (C.piecewise s t, fun _ => 0))
      (filled univ (C.piecewise s t) c) else 0) ≤ val laws₀ (freshPlay C n Qr R R₀ A s ((opening C (keysOf c)).fresh sk)) (filled C s c) +
      (n.q + 3 * n.qM : ℕ) * (((n.q + 3 * n.qM + Γ.ρ.N : ℕ) + 1) * eps) := by
  have near : Close π (n.q + 3 * n.qM + Γ.ρ.N) (c · |>.1) (c · |>.2) ∅ (n.q + 3 * n.qM) (realPlay C n Qr R R₀ A s (keysOf c))
      (freshPlay C n Qr R R₀ A s ((opening C (keysOf c)).fresh sk)) := by
    refine play_near R₀ n.Qa n.Qs Qr hsk (h _).1 (h _).2 (opening C (keysOf c)) ⟨by simp [opening, Log.Corrupt], fun _ _ _ => Nat.zero_le _⟩ fun r v U => ?_
    let p : Prog (Hash₀ π Γ) (Hashes₀ π Γ) Prop :=
      onOracles (forgedOn (ora := call) (use := byKeys) (list := fun _ k => k) (fun _ vk m s => pure (π.checks vk m s)) R r (v.fresh sk))
    exact .of_eq (d := fun _ => p >>= pure) (fun _ => (bind_pure p).symm) (bind_pure p).symm (both (via₀ (fun _ => Prog.Calls.call_zero rfl _) _) fun _ => .pure _)
  have := near ((Common.unif _).map fun t => if Sound (C.piecewise s t) then some ((C.piecewise s t, fun _ => 0), Finset.image t Cᶜ,
    filled univ (C.piecewise s t) c) else none) (filled C s c) (fun x => ?_) fun w m => ?_
  · refine le_trans (le_of_eq ?_) this
    rw [mean_map]; refine congrArg _ (funext fun t => ?_); split <;> rfl
  · rw [mean_map, Nat.cast_add _ Γ.ρ.N, add_mul, add_comm]
    refine add_le_add_right ((mean_mono _ fun t _ => ?_).trans ((mean_ind_exists_le univ _ fun l t => t l = x).trans ?_)) _
    · split
      exacts [ind_mono fun q => let ⟨l, _, e⟩ := mem_image.1 q; ⟨l, mem_univ _, e⟩, zero_le]
    · rw [sum_congr rfl fun l _ => guess l (fun _ => x) fun _ _ => rfl]; simp
  · obtain ⟨t, -, e⟩ := (PMF.mem_support_map_iff ..).1 m
    split at e <;> cases e
    next ok =>
    have at' (l) := any_at (P := univ) ok.1.injOn (mem_univ l)
    refine ⟨⟨fun l => ⟨ok.2 l, by simp only [filled, at', Option.map_some], by simp only [filled, at', Option.map_some]⟩, nofun, nofun⟩,
      fun z hz => filled_eq ok.1.injOn inj z fun x hx => ?_, Finset.image (C.piecewise s t) univ, ?_, fun x q => ?_, fun z q x hx => ?_⟩
    · by_cases q : ∃ l ∈ C, s l = x
      · obtain ⟨l, m, e⟩ := q; exact .inr ⟨l, mem_univ _, m, by simpa [m] using e, e, rfl⟩
      · refine .inl ⟨fun l _ e => ?_, by simpa using q⟩
        by_cases m : l ∈ C
        exacts [q ⟨l, m, by simpa [m] using e⟩, hz x hx (mem_image.2 ⟨l, mem_compl.2 m, by simpa [m] using e⟩)]
    · have := card_image_le (s := univ) (f := C.piecewise s t); simp at this; omega
    · obtain ⟨l, m, e⟩ := mem_image.1 q; exact mem_image.2 ⟨l, mem_univ _, by simpa [mem_compl.1 m] using e⟩
    · refine by_contra fun u => q ?_
      have : ∀ l ∈ (univ : Finset (Party Γ.ρ)), C.piecewise s t l ≠ x := fun l m e => u (mem_image.2 ⟨l, m, e⟩)
      rcases z with _ | (y | y | _ | _ | _ | _ | _ | _ | _ | _) <;> first | rfl | (cases hx; simp only [filled, any_none this, Option.map_none])

theorem oneSecret : OneSecret := fun Γ π D test C n Qr R R₀ A h => by
  refine ⟨?_, counted C n A h⟩
  let x : ℝ≥0∞ := (n.q + 3 * n.qM : ℕ) * (((n.q + 3 * n.qM + Γ.ρ.N : ℕ) + 1) * eps) + (Γ.ρ.N * Γ.ρ.N + Γ.ρ.N : ℕ) * eps
  let G (s t : Party Γ.ρ → Dig) (c : Coins Γ) := if Sound (C.piecewise s t) then val laws₀ (realPlay C n Qr R R₀ A s (keysOf c) (C.piecewise s t, fun _ => 0))
    (filled univ (C.piecewise s t) c) else 0
  rw [real_eq, fresh_eq]
  refine toReal_le_add_ofReal (mean_ne_top _ fun _ => mean_le_one _ fun _ => val_le_one ..) (by unfold secretLoss; positivity) (le_trans (b := _ + x) ?_ (add_le_add_right ?_ _))
  · refine (mean_le_add_bad _ (g' := fun s => mean (Common.unif _) (G s s)) (B := (¬ Sound ·)) (fun _ => val_le_one ..) fun s _ ok => le_of_eq ?_).trans ?_
    · rw [not_not] at ok
      rw [early (P := univ) ok.1.injOn]
      refine congrArg _ (funext fun c => ?_)
      have at' (l) := any_at (P := univ) ok.1.injOn (mem_univ l)
      simp only [G, piecewise_same, if_pos ok]
      refine val_each (v := keysOf c) (fun l k => ?_) _
      simp only [bind_assoc, pure_bind]
      rw [val_old (v := (c l).1) (by simp only [filled, at', Option.map_some]), val_old (v := (c l).2) (by simp only [filled, at', Option.map_some])]; rfl
    rw [← add_assoc, mean_mix C]
    refine add_le_add ((mean_mono _ fun s _ => ?_).trans (mean_add_const ..).le) unsound
    have e (t) : G (C.piecewise s t) (C.piecewise s t) = G s t := funext fun c => by
      simp only [G, piecewise_same, realPlay, told]
      congr 7; funext l; by_cases m : l ∈ C <;> simp [m]
    simp only [e]
    by_cases inj : Set.InjOn s C
    · rw [mean_comm, mean_mix C, mean_comm, ← mean_add_const]
      refine mean_mono _ fun c' _ => ?_
      rw [early inj, ← mean_add_const]
      refine mean_mono _ fun c _ => (plays C n Qr R R₀ A h inj _ (sk := secretsOf c') fun i m => by simp [secretsOf, m]).trans (add_le_add_left (le_of_eq ?_) _)
      rw [forMembers, val_enrol C n Qr R₀ inj c _ _ fun l => l]
      refine congrArg₂ (fun y => val _ (freshPlay C n Qr R R₀ A s ((opening C y).fresh _))) (funext fun l => ?_)
        (funext fun z => filled_eq inj inj z fun y _ => ?_)
      · by_cases m : l ∈ C <;> simp [keysOf, m]
      · by_cases q : ∃ l ∈ C, s l = y
        · obtain ⟨l, m, e⟩ := q; exact .inr ⟨l, m, m, e, e, by simp [m]⟩
        · exact .inl ⟨by simpa using q, by simpa using q⟩
    · refine (mean_le _ fun t _ => mean_le _ fun c _ => (if_neg fun ok => inj fun l m l' m' e => ok.1 ?_).le).trans zero_le
      simpa [mem_coe.1 m, mem_coe.1 m'] using e
  · rw [secretLoss, ENNReal.ofReal_div_of_pos (by positivity), ← Nat.cast_one (R := ℝ), ← Nat.cast_ofNat (R := ℝ) (n := 3), ← Nat.cast_mul, ← Nat.cast_add,
      ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_pow, ENNReal.ofReal_natCast, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, div_eq_mul_inv]
    simp only [x, ← mul_assoc, ← add_mul, eps]
    gcongr
    norm_cast; nlinarith

end Glaze.Game.Generated.Secret
