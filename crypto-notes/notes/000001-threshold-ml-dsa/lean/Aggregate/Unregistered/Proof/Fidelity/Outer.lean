import Aggregate.Circuit.Proof.Fidelity.Gadget
import Aggregate.Circuit.Proof.Fidelity.OuterPart
import Aggregate.Unregistered.Statement.Fidelity.Outer

namespace Aggregate.Iop.Fidelity.Any

variable {K R : Type} [Field K] [Field R] [Algebra K R] {X : Model K R} {σ : ℕ → K} {α β : Type}

theorem spec_hashTable (ts : List ℕ) (dom : ℕ) (m : List (Option (Lc R))) :
    Spec X σ (hashIn X.O (tableSalt X.O ts) dom m) fun r =>
    (List.Forall₂ (fun x a => ∀ v, x = some v → a = v) m r.1 ∧ ∀ i < 7, ev σ (r.2 i) =
      algebraMap K R (hashK X (fun i => X.wd (ts.getD i 0)) dom (r.1.map (vk σ)) i)) ∧
    List.Forall₂ (fun x a => x = none → ∃ v, a = var X.O v) m r.1 := by
  refine ((spec_calls _ _ m _ (by omega)).both (spec_calls_free _ _ m _)).bind fun r => .pure fun h1 ⟨h, hf⟩ =>
    ⟨⟨h.1, fun i hi => ?_⟩, hf⟩
  rw [ev_var, h.2.2 _ (by omega) (by omega), hashK, List.length_map, ← h.1.length_eq]
  congr 2
  funext l
  unfold firstCap tableSalt
  split_ifs <;> exact vk_eq (ev_const h1 _)

def Turn (X : Model K R) (σ : ℕ → K) (ts : List ℕ) (D : Dims)
    (Φ : ℕ → (own digest com : List (Lc R)) → Lc R → Left R β → Prop) (j : ℕ) (l : InnerRows R β) : Prop :=
  l.digest.length = 7 ∧ l.own.length = 7 ∧ ∃ com : List K, com.length = D.coms ∧
    Hold σ l.hashed (D.pre.map X.wd ++ com) ∧ Φ j l.own l.digest (l.hashed.drop D.pre.length) l.count l.left ∧
    ∀ i < 7, ev σ (l.root i) = algebraMap K R (hashK X (fun i => X.wd (ts.getD i 0)) 0x1d (D.pre.map X.wd ++ com) i)

theorem spec_inner9 (ts : List ℕ) (D : Dims) (verify : ℕ → (own digest com : List (Lc R)) → Lc R → M R (Left R β))
    (Φ : ℕ → (own digest com : List (Lc R)) → Lc R → Left R β → Prop) (j : ℕ)
    (hv : ∀ own dg cm s, Spec X σ (verify j own dg cm s) (Φ j own dg cm s)) :
    Spec X σ (innerRows X.O ts D verify j) (Turn X σ ts D Φ j) := by
  refine (spec_hashTable _ _ _).bind fun h => (spec_seq _ _ _ fun _ _ => spec_hintK).bind fun own =>
    spec_hintK.bind fun s => (spec_seq _ _ _ fun _ _ => spec_hintK).bind fun dg => (hv own dg _ s).bind fun o =>
    .pure fun h1 ho hdg _ hown ⟨hh, hf⟩ => ?_
  have hlen : h.1.length = D.pre.length + D.coms := by simpa using hh.1.length_eq.symm
  have hpre : h.1.take D.pre.length = D.pre.map (const X.O) := by
    have t := List.forall₂_take D.pre.length hh.1
    rw [List.take_left' (by simp), List.forall₂_map_left_iff] at t
    generalize List.take D.pre.length h.1 = w at t ⊢
    generalize D.pre = q at t ⊢
    induction t with
    | nil => rfl
    | cons a _ ih => rw [List.map_cons, ih, a _ rfl]
  have hcom : ∀ a ∈ h.1.drop D.pre.length, ∃ v, a = var X.O v := by
    have t := List.forall₂_drop D.pre.length hf
    rw [List.drop_left' (by simp)] at t
    generalize List.drop D.pre.length h.1 = w at t ⊢
    generalize D.coms = n at t
    induction n generalizing w with
    | zero => cases t; simp
    | succ n ih =>
      rw [List.replicate_succ] at t
      cases t with
      | cons a t => simpa using ⟨a rfl, ih _ t⟩
  have hv' : (h.1.take D.pre.length).map (vk σ) = D.pre.map X.wd := by
    rw [hpre, List.map_map]; exact List.map_congr_left fun x _ => vk_eq (ev_const h1 _)
  refine ⟨by simpa using hdg.length_eq.symm, by simpa using hown.length_eq.symm, (h.1.drop D.pre.length).map (vk σ),
    by simp [hlen], ?_, ho, fun i hi => ?_⟩
  · have t := hold_vars (X := X) (σ := σ) hcom
    unfold Hold at t ⊢
    conv_lhs => rw [← List.take_append_drop D.pre.length h.1]
    rw [List.map_append, List.map_append, t, hpre, List.map_map]
    congr 1
    rw [List.map_map]
    exact List.map_congr_left fun x _ => ev_const (X := X) h1 x
  · rw [← hv', ← List.map_append, List.take_append_drop]
    exact hh.2 i hi

theorem outer9_sound : Outer9Stmt := by
  intro K R _ _ _ X σ α β ts D verify fold Φ Ψ hv hf g
  refine (Spec.bind (spec_eqK _ _) (fun _ =>
    (spec_each _ _ _ fun j _ => spec_inner9 ts D verify Φ j (hv j)).bind fun outs =>
    (spec_each _ _ _ fun l _ => spec_seq _ _ _ fun i _ => spec_eqK _ _).bind fun _ =>
    (spec_each _ _ _ fun x _ => spec_eqK _ _).bind fun _ =>
    (spec_each _ _ _ fun x _ => spec_assertEq _ _).bind fun _ =>
    (hf _ _ _).bind fun a => spec_flush.bind fun _ => .pure
      (Φ := fun r : List (InnerRows R β) × α => _ → _ → _ → _ → _ → _ → _ →
        σ (stmt 1) = X.wd 65535 ∧ r.1.length = D.k ∧ (∀ c l, r.1[c]? = some l → Inner9Ok X σ ts D Φ c l) ∧
        ∃ level key, Hold σ [level] [X.wd 65535] ∧ Hold σ key (said σ 2 7) ∧ Ψ level key (foldClaims r.1) r.2)
      fun h1 _ ha hp hs hr ho e1 => ?_) {} g).2
  have inj := (algebraMap K R).injective
  have hk : outs.length = D.k := by simpa using ho.length_eq.symm
  have turn : ∀ c l, outs[c]? = some l → c < D.k ∧ Turn X σ ts D Φ c l := fun c l hl => by
    obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.1 hl
    exact ⟨hk ▸ hc, by simpa using (List.forall₂_iff_get.1 ho).2 c (by simpa [← hk] using hc) hc⟩
  have tie : ∀ c l, outs[c]? = some l → ∀ i < 15,
      ev σ (l.shown.getD i []) = algebraMap K R (σ (stmt (D.payload + 23 * c + i))) := by
    intro c l hl i hi
    have hc := (turn c l hl).1
    have t := forall_of hs (15 * c + i) (by simp only [List.mem_range]; omega)
    rw [show (15 * c + i) / 15 = c by omega, show (15 * c + i) % 15 = i by omega, ev_var] at t
    rw [t, List.getD_eq_getElem?_getD (l := outs.map _), List.getElem?_map, hl]; rfl
  have pub : ∀ c l, outs[c]? = some l → ∀ i < 2,
      ev σ (l.claimed.getD i []) = stated X σ (D.payload + 23 * c + 15 + 4 * i) := by
    intro c l hl i hi
    have hc := (turn c l hl).1
    have t := forall_of hp (2 * c + i) (by simp only [List.mem_range]; omega)
    rw [show (2 * c + i) / 2 = c by omega, show (2 * c + i) % 2 = i by omega] at t
    rw [stated, t, List.getD_eq_getElem?_getD (l := outs.map _), List.getElem?_map, hl]; rfl
  refine ⟨inj (by rw [← ev_const (X := X) h1, ← e1, ev_var]), hk, fun c l hl => ?_, _, _, by simp [Hold, ev_const h1],
    by simp [Hold, foldKey, said, Function.comp_def], ha⟩
  obtain ⟨-, d7, o7, com, c1, c2, c3, c4⟩ := turn c l hl
  have t := tie c l hl
  simp only [InnerRows.shown] at t
  refine ⟨com, c1, c2, congrArg (· :: []) (t 0 (by omega)), hold_said d7 fun i hi => ?_, hold_said o7 fun i hi => ?_, c3,
    fun i hi => inj ?_, pub c l hl 0 (by omega), pub c l hl 1 (by omega)⟩
  · have := t (i + 1) (by omega)
    rwa [List.cons_append, List.getD_cons_succ, List.getD_append _ _ _ _ (by omega),
      show D.payload + 23 * c + (i + 1) = D.payload + 23 * c + 1 + i by omega] at this
  · have := t (i + 7 + 1) (by omega)
    rwa [List.cons_append, List.getD_cons_succ, List.getD_append_right _ _ _ _ (by omega), d7, Nat.add_sub_cancel,
      show D.payload + 23 * c + (i + 7 + 1) = D.payload + 23 * c + 8 + i by omega] at this
  · obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.1 hl
    have := forall_of ((List.forall₂_iff_get.1 hr).2 c hc (by rw [← hr.length_eq]; exact hc)) i
      (by simpa using hi)
    rw [ev_var] at this
    exact (c4 i hi).symm.trans this.symm

end Aggregate.Iop.Fidelity.Any
