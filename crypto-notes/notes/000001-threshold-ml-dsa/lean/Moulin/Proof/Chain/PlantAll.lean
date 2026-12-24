import Common.Hops.Proof.ToolsHold
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.PlantLaw
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Core.Whole
import Moulin.Proof.Gauss.Top.RowKey
open Common Common.Hop Shared.Gauss
noncomputable section
namespace Moulin.Proof.Chain.Wide
open Classical Function Shared.Games Common Moulin.Proof.Box
open Shared.Gauss (Key)
open Common (Layer Game onBelow)
open Common.Hop (tools lasts)
open Common.ExpandA (Spot Full)
open Moulin.Proof.ExpandA (Patch)
open Shared.Gauss.Wide.Swap (chance_same)
variable {Q α β : Type} {R : Q → Type}
attribute [local irreducible] rhoOf

theorem mlwe_same (C : Caps) {D D' : Inner} (h : ∀ i, Quantum.Same (D i) (D' i)) : mlwe ((toKey C).run D) = mlwe ((toKey C).run D') := by
  have e (k) : (plain C k).chance D = (plain C k).chance D' := chance_same tools _ h
  have a := e fun A => keyLaw.map (image A); have b := e fun _ => unif _
  rw [plain_eq, plain_eq] at a b
  simp only [mlwe, Core.odds_real, Core.odds_unif, toKey_law, a, b]
theorem sis_same (C : Caps) {D D' : Inner} (h : ∀ i, Quantum.Same (D i) (D' i)) :
    selfTarget ((toSis C).run D) = selfTarget ((toSis C).run D') := by
  let last (i : Mat × Vec 6 Fq) (o : Claim) (s : State) : Common.P Bool :=
    (fun b : Prop => decide b) <$> (lastSis o s >>= Core.checkSis i.1 i.2)
  have e (D : Inner) (i) : (fun b : Prop => decide b) <$> ((toSis C).run D i >>= Core.checkSis i.1 i.2) =
      play (pure (i.1, State.start i.1 i.2)) (reply (simulate C)) (last i) D := by
    rw [toSis_run, run, LawfulMonad.bind_assoc, _root_.map_bind]; rfl
  rw [Core.sis_eq, Core.sis_eq]
  refine congrArg ENNReal.toReal ((bind_true ..).trans (Eq.trans (congrArg _ (funext fun i => ?_)) (bind_true ..).symm))
  have := chance_same tools (.on (fun _ : Bytes => unif Out) (pure (i.1, State.start i.1 i.2)) (reply (simulate C)) (last i)) h
  rw [chance_on, chance_on, ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ← e, ← e] at this
  exact this
theorem byLaw : ByLaw := fun C L a v M B D h => Finset.sum_congr rfl fun κ _ => by
  simp only [coreBound, mlwe_same C (h κ), sis_same C (h κ)]

theorem calls_serve {Q' Y σ : Type} {R' : Q' → Type} {RY : Y → Type} {o : Q' → Bool} {c : Y → Bool} {k n : ℕ}
    {h : (x : Q') → σ → Prog Y RY (R' x × σ)} (hh : ∀ x s, Law.Calls c (h x s) (k * (o x).toNat)) {p : Prog Q' R' β}
    (hp : Law.Calls o p n) (s) : Law.Calls c (p.serve h s) (k * n) := by
  induction p generalizing n s with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (hp b hb) s
  | ask x f ih =>
    refine calls_le (p := h x s) (hh x s) (fun r => ih r.1 (hp.2 r.1) r.2) ?_
    rw [← Nat.mul_add, Nat.add_sub_cancel' hp.1]
theorem calls_right {Y Z Z₀ : Type} {RY : Y → Type} {V : Z → Type} {V₀ : Z₀ → Type} {c : Y ⊕ Z₀ ⊕ Z → Bool} {n : ℕ}
    {p : Prog (Y ⊕ Z) (Two RY V) β} (h : Law.Calls (fun y => c (y.map id .inr)) p n) : Law.Calls c (right (V₀ := V₀) p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => rcases x with y | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem spends_calls {c : Q → Bool} {p : Prog Q R β} {n : ℕ} {P : β → ℕ → Prop} (h : Law.Spends c p n P) : Law.Calls c p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem sends_comp {Q' Q'' α' α'' I I' I'' : Type} {R' : Q' → Type} {R'' : Q'' → Type} {L : Layer I R α I' R' α'}
    {L' : Layer I' R' α' I'' R'' α''} {o : Q → Bool} {o' : Q' → Bool} {o'' : Q'' → Bool} {m m' : ℕ} (h : L.Steps o (onBelow (!o' ·)) (fun _ => True) m)
    (h' : L'.Steps o' (onBelow (!o'' ·)) (fun _ => True) m') (q : ∀ x s, o' x → Law.Calls (onBelow (!o'' ·)) (L'.host x s) 0) :
    (L.comp L').Steps o (onBelow (!o'' ·)) (fun _ => True) (m' * (m + 1)) := by
  have inner (y t) : Law.Calls (onBelow (!o'' ·)) (L'.inner L.V y t) (m' * (onBelow (!o' ·) y).toNat) := by
    rcases y with y | z
    · refine calls_right (Top.calls_mark (fun | .inl _, e => e | .inr _, e => e) (c := onBelow (!o'' ·)) ?_)
      by_cases e : o' y = true
      · exact Law.calls_mono (q y t e) (Nat.zero_le _)
      · simpa [e] using spends_calls (h'.host y t e trivial)
    · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  have down {γ : Type} {p : Prog (Q'' ⊕ L'.Z) (Two R'' L'.V) γ} (u : Law.Calls (onBelow (!o'' ·)) p m') :
      Law.Calls (onBelow (!o'' ·)) (right (V₀ := L.V) p) m' := calls_right (Top.calls_mark (fun | .inl _, e => e | .inr _, e => e) u)
  refine ⟨fun i => spends_any (calls_le (down (spends_calls (h'.first i))) (fun y => Core.calls_map _
      (calls_serve inner (spends_calls (h.first y.1)) _)) (by ring_nf; omega)),
    fun x s e _ => spends_any (Core.calls_map _ (Law.calls_mono (calls_serve inner (spends_calls (h.host x s.1 e trivial)) _)
      (Nat.mul_le_mul_left _ (Nat.le_succ _)))),
    fun a s _ => calls_le (calls_serve inner (h.last a s.1 trivial) _) (fun r => down (h'.last _ _ trivial)) (by ring_nf; omega)⟩
variable {I : Type} {C : Caps} {U : Layer I R α Unit Box.Call.Reply Output} {o : Q → Bool} {ok : Q → Prop}
theorem planted_steps {c : Chain.Ask ⊕ Spot ⊕ Own U → Bool} {c' : Box.Call ⊕ U.Z → Bool} {c'' : Chain.Ask ⊕ Own U → Bool} {k j w : ℕ}
    (h : U.Steps o c' (fun _ => True) w) (inner : ∀ y t, Law.Calls c'' ((toCore C).inner U.V y t) (1 * (c' y).toNat))
    (st : ∀ ρ y, Law.Calls c (streamed U ρ y) (k * (c'' y).toNat)) (pa : ∀ p, (c (.inr (.inl p))).toNat ≤ j) :
    (planted C U ok).Steps (ExpandA.Ask.isOra o) c (fun _ => True) (30 * j + k * w) := by
  have one {γ : Type} {p : Prog (Box.Call ⊕ U.Z) (Two Box.Call.Reply U.V) γ} (u : Law.Calls c' p w) (t) :
      Law.Calls c'' (p.serve ((toCore C).inner U.V) t) w := one_mul w ▸ calls_serve inner u t
  refine ⟨fun A => spends_any fun ω _ => calls_add (n := 30 * j) ?_ fun P => Core.calls_map _ (calls_via
      (Core.calls_map _ (one (spends_calls (h.first ())) _)) (st _)), fun x s e _ => spends_any ?_,
    fun a s _ => Law.calls_mono (calls_via (calls_add (m := 0) (one (h.last a s.1.1 trivial) _) fun _ => trivial) (st _)) (Nat.le_add_left ..)⟩
  · rw [patch, Core.via_each']
    refine Law.calls_mono (calls_each (n := 5 * j) fun _ => ?_) (by omega)
    rw [Core.via_each']; exact calls_each fun _ => ⟨pa _, fun _ => trivial⟩
  · cases x with
    | x p => exact (e rfl).elim
    | send x _ => exact Core.calls_map _ (Law.calls_mono (calls_via (Core.calls_map _
        (one (spends_calls (h.host x s.1.1 e trivial)) _)) (st _)) (by omega))
theorem core_ora {c : Chain.Ask ⊕ Box.Ora → Bool} {n : ℕ} (a : ∀ y, (c (.inl (.f y))).toNat ≤ n) (b : ∀ z, (c (.inr z)).toNat ≤ n) (y t)
    (e : y.isOra = true) : Law.Calls c ((toCore C).host y t) n := by
  rcases y with (x | rho | ⟨rid, ω⟩) | _ | _
  · exact ⟨a _, fun _ => trivial⟩
  · simp only [toCore]; split_ifs; exacts [trivial, ⟨b _, fun _ => trivial⟩]
  · exact ⟨b _, fun _ => trivial⟩
  all_goals cases e
theorem inner_all (y t) : Law.Calls (Sum.elim Ask.isOra fun _ => true) ((toCore C).inner U.V y t)
    (1 * (Sum.elim Box.Call.isOra (fun _ => true) y).toNat) := by
  rcases y with y | z
  · refine calls_right ?_
    by_cases e : y.isOra = true
    · exact Law.calls_mono (core_ora (n := 1) (fun _ => le_rfl) (fun _ => le_rfl) y t e) (by simp [e])
    · exact Law.calls_mono (calls_core (n := 0) C y t e fun x h => by show x.isOra.toNat ≤ 0; simp [h]) (Nat.zero_le _)
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem quiet_core (y t) (e : y.isOra = true) : Law.Calls (onBelow (!Ask.isOra ·)) ((toCore C).host y t) 0 :=
  core_ora (fun _ => le_rfl) (fun _ => le_rfl) y t e
theorem inner_below (y t) : Law.Calls (onBelow (!Ask.isOra ·)) ((toCore C).inner U.V y t) (1 * (onBelow (!Box.Call.isOra ·) y).toNat) := by
  rcases y with y | z
  · refine calls_right (Top.calls_mark (fun | .inl _, e => e | .inr _, e => e) (c := onBelow (!Ask.isOra ·)) ?_)
    by_cases e : y.isOra = true
    · exact Law.calls_mono (quiet_core y t e) (Nat.zero_le _)
    · exact calls_core C y t e fun x _ => (Bool.toNat_le _).trans (by simp [onBelow, e])
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
theorem streamed_calls {c : Chain.Ask ⊕ Spot ⊕ Own U → Bool} {c'' : Chain.Ask ⊕ Own U → Bool} {k j : ℕ}
    (a : ∀ y, (c (y.map id .inr)).toNat ≤ k * (c'' y).toNat) (pa : ∀ p, (c (.inr (.inl p))).toNat ≤ j)
    (b : ∀ rho, 30 * j ≤ k * (c'' (.inr (.inr (.a rho)))).toNat) (ρ y) : Law.Calls c (streamed U ρ y) (k * (c'' y).toNat) := by
  rcases y with y | z | x | rho | ⟨rid, ω⟩
  · exact ⟨a (.inl y), fun _ => trivial⟩
  · exact ⟨a (.inr (.inl z)), fun _ => trivial⟩
  · exact ⟨a (.inr (.inr (.h x))), fun _ => trivial⟩
  on_goal 2 => exact ⟨a (.inr (.inr (.tie rid ω))), fun _ => trivial⟩
  rw [streamed]; split_ifs
  · exact ⟨a (.inr (.inr (.a rho))), fun _ => trivial⟩
  · exact Law.calls_mono (calls_each (n := 5 * j) fun _ => calls_each fun _ => ⟨pa _, fun _ => trivial⟩) (le_trans (by omega) (b rho))
end Moulin.Proof.Chain.Wide
