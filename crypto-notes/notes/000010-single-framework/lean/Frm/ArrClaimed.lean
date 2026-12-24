import Frm.ArrMasked
import Frm.ArrIdle
namespace Frm.Arr
open Skel Skel.Prog Skel.Dist Comp Lean.Grind Classical
variable {K P : Type} [Field K]

/-- Two sums, a claimed step, and conditional steps. -/
def claimThird : Nat → Sum.Kind := fun n => if n ≤ 2 then .sum else if n = 3 then .silent else .gated
/-- On a key k and a slot with a value x, an accept bit b and a mask μ, open y = x + m k, then μ + y k, then b and, if b = 1, μ.
Only slot 0 has a set. -/
noncomputable def fourStep (a : Arr) (P : Type) : Prg (Fin a.N) (P ⊕ List (Fin a.N)) K Nat ((K × K) × K) K Unit Unit where
  once := a.cls.once
  G s := [0, s + 1]
  W s p := if s = 0 then p[1]?.bind Sum.getRight? else none
  next s _ m vs := .ret (match vs with
    | [] => some fun v => (v (s + 1)).1.1 + m * (v 0).1.1
    | [y] => some fun v => (v (s + 1)).2 + y * (v 0).1.1
    | [_, _] => some fun v => (v (s + 1)).1.2
    | [_, _, b] => if b = 1 then some fun v => (v (s + 1)).2 else none
    | _ => none)
  o0 := 0
theorem fourStep_fits {a : Arr} (hd : a.cls.depthOne = false) : Fits a K (Lin K) (fourStep (K := K) a P) := by
  refine ⟨rfl, fun h => absurd (hd.symm.trans h) nofun, fun s p m vs φ e => ?_, rfl⟩
  match vs, e with
  | [], e =>
    cases e
    refine ⟨fun u v r => ?_, fun u v e => by rw [e 0 (by simp [fourStep]), e (s + 1) (by simp [fourStep])]⟩
    show (u (s + 1)).1.1 + r * (v (s + 1)).1.1 + m * ((u 0).1.1 + r * (v 0).1.1) =
      (u (s + 1)).1.1 + m * (u 0).1.1 + r * ((v (s + 1)).1.1 + m * (v 0).1.1)
    grind
  | [y], e =>
    cases e
    refine ⟨fun u v r => ?_, fun u v e => by rw [e 0 (by simp [fourStep]), e (s + 1) (by simp [fourStep])]⟩
    show (u (s + 1)).2 + r * (v (s + 1)).2 + y * ((u 0).1.1 + r * (v 0).1.1) =
      (u (s + 1)).2 + y * (u 0).1.1 + r * ((v (s + 1)).2 + y * (v 0).1.1)
    grind
  | [_, _], e => cases e; exact ⟨fun u v r => rfl, fun u v e => by rw [e (s + 1) (by simp [fourStep])]⟩
  | [_, _, b], e =>
    dsimp only at e; split at e <;> cases e
    exact ⟨fun u v r => rfl, fun u v e => by rw [e (s + 1) (by simp [fourStep])]⟩
/-- The second step is masked. -/
noncomputable def fourStep_masked (a : Arr) {u : List K} (hu : Lists u) :
    Sum.Masked (fourStep (K := K) a P) claimThird (Sum.each (unif u) 0 2) Sum.beside ((0, 0), 0) (unif u) where
  add := (· + ·)
  sh s n δ μ := if s = 0 ∧ n = 2 then setAt μ 1 (μ 1 + δ) else μ
  mass := mass_unif (List.ne_nil_of_mem (hu.2 0))
  hide y G := by
    rw [Dl.unif_shift (K := K) hu.1 hu.2 y G]; exact E_congr _ fun δ => congrArg G (Semiring.add_comm y δ)
  pres s n δ G := by
    split
    · exact Sum.each_pres (f := (· + δ)) (mass_unif (List.ne_nil_of_mem (hu.2 0))) 0 (by decide)
        (fun G => (Dl.unif_shift (K := K) hu.1 hu.2 δ G).symm) G
    · rfl
  own s p m vs φ h1 h2 h3 c μ δ h4 h5 := by
    obtain rfl : s = 0 := Classical.byContradiction fun n => by simp [fourStep, n] at h5
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (pubs_some ((Sum.pubs_lift ..).symm.trans h4) 1 (by simp [fourStep]))
    match vs, h1, h2, h3 with
    | [y], _, _, h3 =>
      cases h3
      cases e : c 0 <;> simp [Cache.val, Sum.lift, Sum.beside, hz, e] <;> grind
    | [_, _], _, h2, _ => simp [claimThird] at h2
    | _ :: _ :: _ :: _, _, h2, _ => simp [claimThird] at h2
  keep s n δ s' p m vs φ h1 h2 c μ := by
    split
    · next k =>
      obtain ⟨rfl, rfl⟩ := k
      have a : ∀ g, ((Sum.lift Sum.beside (setAt μ 1 (μ 1 + δ)) c).val ((0, 0), 0) g).1 = ((Sum.lift Sum.beside μ c).val ((0, 0), 0) g).1 :=
        fun g => by cases e : c g <;> simp [Cache.val, Sum.lift, Sum.beside, e]
      have b : s' ≠ 0 → (Sum.lift Sum.beside (setAt μ 1 (μ 1 + δ)) c).val ((0, 0), 0) (s' + 1) =
          (Sum.lift Sum.beside μ c).val ((0, 0), 0) (s' + 1) :=
        fun n => by simp [Cache.val, Sum.lift, Sum.beside, setAt_ne _ _ (show s' + 1 ≠ 1 by omega)]
      match vs, h1, h2 with
      | [], _, h2 => cases h2; simp only [a]
      | [_], h1, h2 => cases h2; simp only [a, b (h1.resolve_right (by simp))]
      | [_, _], h1, h2 => cases h2; simp only [a]
      | [_, _, z], h1, h2 =>
        by_cases e : z = 1
        · simp only [fourStep, if_pos e] at h2; cases h2; simp only [b (h1.resolve_right (by simp))]
        · simp only [fourStep, if_neg e] at h2; cases h2
      | _ :: _ :: _ :: _ :: _, _, h2 => cases h2
    · rfl
/-- **The hypotheses for claimed steps hold together.** Over each finite field with more than N elements, each valid configuration
with conditional release, not of depth 1, has a world with f corrupt members of a session, a setting and masks such that, for all
distributions of keys and slots, the system on the dealer realizes the ideal execution of fourStep with error 0 and does not stop,
and a network that claims the accept bit to be 1 obtains the four values at least as often as the bit is 1. -/
theorem witness_claimed {a : Arr} (hv : a.valid = true) (hg : a.form = .gated) (hd : a.cls.depthOne = false) {u : List K} (hu : Lists u)
    (hN : a.N < u.length) :
    ∃ (w : World a) (E : Env a K ((K × K) × K) K) (G : a.form = .gated → Gate a K K Nat ((K × K) × K) K E.pad) (uX : _) (uM : _)
      (W : List (Fin a.N)), w.bad.Nodup ∧ w.bad.length = a.f ∧ w.bad ⊆ W ∧ (∀ e, (G e).kind = claimThird) ∧
      ∀ (gen : Dist (K × K)) (pub : K × K → P) (D : K × K → Dist (K × K)) (m : K), gen.mass = 1 → (∀ k, gen.Supp k → (D k).mass = 1) →
        let M := Sum.each (unif u) 0 2
        let S := Sum.withMask (Std.stdSrc gen (fun k => .inl (pub k)) D .inr 1) M Sum.beside
        let p := fullDealt a w E (fourStep a P) [()] S (Dl.maskBorn _ (Dl.stdBorn _ _ _ _ _) _ _) uX G uM
        p.Ok 0 (ideal (fourStep a P) (target a w) ((0, 0), 0) [()] S) ∧ (∀ n, Live p.R any anyA any p.cost n) ∧ ∀ F, Test F →
          (M.E fun μ => gen.E fun k => (D k).E fun x =>
            if x.2 = 1 then F [x.1 + m * k.1, μ 1 + (x.1 + m * k.1) * k.1, 1, μ 1] else 0) ≤
          ((p.net.absorb (session w (prepare .inr 0 W (honest (cor a w) W)) 0 W W m 4 fun _ => 1)).out p.R.sys).E F := by
  obtain ⟨w, H, W, V, hs, n, l, s⟩ := sets_full hv
  obtain ⟨rfl, rfl⟩ : H = W ∧ V = W := by have := hs.2; simpa only [hg] using this
  have he : a.eng = .covers := by have := (Arr.secure hv).2; rw [hg] at this; exact this.1
  obtain ⟨u2, h2⟩ := lists_prod hu.2 hu.2
  obtain ⟨uX, hX⟩ := lists_prod h2.2 hu.2
  obtain ⟨E, tot, -, -, pad, -, ind⟩ := env_exists (O := K) a hu hN hX hu 0 0
  obtain ⟨⟨uC, hC⟩, uM, hM⟩ := gate_lists hu.2 hX.2 2 3
  have ser := finGate_serves (In := K) (kind := claimThird) (pad := E.pad) hC (fun _ => V) (Γ := fourStep a P) (j := 4)
    fun s p m vs φ y g => by
      match vs, y, g with
      | [_, _, _], _, _ => rfl
      | _ :: _ :: _ :: _ :: _, y, _ => cases y
  refine ⟨w, E, fun _ => finGate a claimThird E.pad hC fun _ => V, uX, fun _ => uM, V, n, l, s, fun _ => rfl,
    fun gen pub D m hk hD => ⟨?_, fun n => live_dealt hv _ hX.2 (fun _ => hM.2) tot (List.cons_ne_nil _ _)
      (Sum.withMask_live (Dl.std_total hk hD _ _ _) (Sum.each_mass (mass_unif (List.ne_nil_of_mem (hu.2 0))) 0 2) _)
      fun q e => by simp [cap, he] at e, fun F hF => Rat.le_trans (le_of_eq' ?_)
      ((trace_masked (G := fun _ => finGate a claimThird E.pad hC fun _ => V) hv (fourStep_fits hd) (List.cons_ne_nil _ _) hs m
        (by decide) _ (fun q e => by simp [cap, he] at e) tot
        (fun _ => ser.1) hX.2 (fun _ => hM.2) hk hD (Sum.each_mass (mass_unif (List.ne_nil_of_mem (hu.2 0))) 0 2) Nat.one_pos rfl
        (fun _ _ => rfl) fun k _ _ => ser.2 _ (by simp [fourStep]) (Nat.lt_succ_self _) (Nat.le_refl _) rfl).2 F hF)⟩⟩
  · have := secure_dealt (w := w) (uY := [()]) (G := fun _ => finGate a claimThird E.pad hC fun _ => V) hv (Dl.maskBorn _ (Dl.stdBorn gen
      (fun k => Sum.inl (pub k)) D .inr 1) (Sum.each (unif u) 0 2) Sum.beside) (fourStep_fits hd) hX.1 hX.2 (fun lam _ _ => ind lam)
      (fun _ _ => .inr ⟨_, _, _, _, _, rfl, ⟨show Sum.Masked _ claimThird _ _ ((0, 0), 0) E.pad by rw [pad]; exact fourStep_masked a hu⟩⟩)
      fun _ => hM
    rwa [show err a E 0 = 0 by simp only [err, he]] at this
  · have kept : ∀ (y z b : K) (t : List K), Kept (fun _ : a.form = .gated => finGate (In := K) (X := (K × K) × K) a claimThird E.pad hC fun _ => V)
        (fun _ => 1) (y :: z :: b :: t) ↔ b = 1 := fun y z b t =>
      ⟨fun h => h hg 2 b rfl rfl, fun h _ j v e c => by
        change claimThird _ = _ at c
        obtain rfl : j = 2 := by unfold claimThird at c; grind
        exact (Option.some.inj e).symm.trans h⟩
    simp only [values, E_bind, E_map]
    refine E_congr _ fun μ => E_congr _ fun k => E_congr _ fun x => ?_
    by_cases e : x.2 = 1 <;>
      simp [Std.trace, fourStep, Std.hbind, HP.prog, Std.two, Sum.beside, E_ret, e, kept]

end Frm.Arr
