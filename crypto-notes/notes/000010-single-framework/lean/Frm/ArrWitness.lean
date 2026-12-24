import Frm.ArrTrace
namespace Frm.Arr
open Skel Lean.Grind
variable {K P : Type} [Field K]

/-- On a key (x₁, x₂) and a slot (k₁, k₂), open y = k₁ + m x₁ and, unless the depth is 1, k₂ + y x₂. The public data of the slot
name the holders. -/
def twoStep (a : Arr) (P : Type) : Prg (Fin a.N) (P ⊕ List (Fin a.N)) K Nat (K × K) K Unit Unit where
  once := a.cls.once
  G s := [0, s + 1]
  W _ p := p[1]?.bind Sum.getRight?
  next s _ m vs := .ret (match vs with
    | [] => some fun v => (v (s + 1)).1 + m * (v 0).1
    | [y] => if a.cls.depthOne then none else some fun v => (v (s + 1)).2 + y * (v 0).2
    | _ => none)
  o0 := 0
theorem twoStep_fits (a : Arr) : Fits a K (Lin K) (twoStep (K := K) a P) := by
  refine ⟨rfl, fun h s p m v vs => ?_, fun s p m vs φ e => ?_, rfl⟩
  · cases vs <;> simp only [twoStep, h, if_true] <;> rfl
  · match vs, e with
    | [], e =>
      cases e
      refine ⟨fun u v r => ?_, fun u v e => by rw [e 0 (by simp [twoStep]), e (s + 1) (by simp [twoStep])]⟩
      show (u (s + 1)).1 + r * (v (s + 1)).1 + m * ((u 0).1 + r * (v 0).1) =
        (u (s + 1)).1 + m * (u 0).1 + r * ((v (s + 1)).1 + m * (v 0).1)
      grind
    | [y], e =>
      dsimp only at e; split at e <;> cases e
      refine ⟨fun u v r => ?_, fun u v e => by rw [e 0 (by simp [twoStep]), e (s + 1) (by simp [twoStep])]⟩
      show (u (s + 1)).2 + r * (v (s + 1)).2 + y * ((u 0).2 + r * (v 0).2) =
        (u (s + 1)).2 + y * (u 0).2 + r * ((v (s + 1)).2 + y * (v 0).2)
      grind
/-- **The hypotheses hold together.** Over each finite field with more than N elements, each valid configuration whose cap allows
3 N deliveries has a world with f corrupt parties, all among the members of a session, a setting and masks such that, for all
distributions of keys and slots, the system on the dealer realizes the ideal execution of twoStep, with error 0 or q |K|^-λ, and
opens its values with probability 1. -/
theorem witness {a : Arr} (hv : a.valid = true) {u : List K} (hu : Lists u) (hN : a.N < u.length) (hc : Within (cap a) (a.N * 3)) :
    ∃ (w : World a) (E : Env a K (K × K) K) (G : a.form = .gated → Gate a K K Nat (K × K) K E.pad) (uX : _) (uM : _)
      (H W V : List (Fin a.N)), w.bad.Nodup ∧ w.bad.length = a.f ∧ w.bad ⊆ V ∧ (∀ l, E.eps l = ((u.length : Rat)⁻¹) ^ l) ∧
      ∀ (gen : Dist (K × K)) (pub : K × K → P) (D : K × K → Dist (K × K)) (m : K), gen.mass = 1 →
        (∀ k, gen.Supp k → (D k).mass = 1) →
        let S := Std.stdSrc gen (fun k => .inl (pub k)) D .inr 1
        let p := fullDealt a w E (twoStep a P) [()] S (Dl.stdBorn _ _ _ _ _) uX G uM
        p.Ok (err a E 0) (ideal (twoStep a P) (target a w) (0, 0) [()] S) ∧
        Obtains p (session w (prepare .inr 0 H (honest (cor a w) V)) 0 W V m 2 fun _ => 0)
          (values (twoStep a P) [()] (gen.bind fun k => (D k).map fun x => ([.inl (pub k), .inr H], Std.two k x)) 0 m 2) := by
  obtain ⟨w, H, W, V, hs, n, l, s⟩ := sets_full hv
  obtain ⟨uX, hX⟩ := lists_prod hu.2 hu.2
  obtain ⟨E, tot, -, -, -, eps, ind⟩ := env_exists (O := K) a hu hN hX hu 0 0
  obtain ⟨⟨uC, hC⟩, uM, hM⟩ := gate_lists hu.2 hX.2 2 1
  have ser := finGate_serves (In := K) (kind := Sum.first) (pad := E.pad) hC (fun _ => W) (Γ := twoStep a P) (j := 2)
    fun s p m vs φ y g => by
      match vs, y, g with
      | [_], _, _ => rfl
      | _ :: _ :: _, y, _ => cases y
  refine ⟨w, E, fun _ => finGate a Sum.first E.pad hC fun _ => W, uX, fun _ => uM, H, W, V, n, l, s, eps, fun gen pub D m hg hD => ⟨?_,
    (trace_dealt hv (twoStep_fits a) (List.cons_ne_nil _ _) hs m (by decide) _
      (fun q e => Nat.le_trans (Nat.mul_le_mul_right _ ?_) (hc q e)) tot (fun _ => ser.1) hg hX.2 (fun _ => hM.2) hD Nat.one_pos rfl
      (fun _ _ => rfl) fun k _ _ => ser.2 _ (by simp [twoStep]) (Nat.lt_succ_self _) (Nat.le_refl _) rfl).all
        fun vs _ => kept_of (fun _ k z => ?_) vs⟩⟩
  · exact secure_dealt hv _ (twoStep_fits a) hX.1 hX.2 (fun lam _ _ => ind lam)
      (fun _ _ => .inl fun k h => by show Sum.first k ≠ _; unfold Sum.first; rw [if_neg (by omega)]; nofun) fun _ => hM
  · have nd : V.Nodup := by
      obtain ⟨b, h⟩ := hs
      split at h
      · exact h.2 ▸ b.1
      · exact h.2.1
      · exact h.2 ▸ b.1
    simpa [honest] using count_in (p := fun j => !cor a w j) nd fun i _ => List.mem_finRange i
  · change Sum.first _ = _ at z; unfold Sum.first at z; split at z <;> cases z

end Frm.Arr
