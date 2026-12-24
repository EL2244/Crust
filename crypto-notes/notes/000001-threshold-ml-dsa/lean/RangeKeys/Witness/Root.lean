import RangeKeys.Witness.RootStatement
import RangeKeys.Proof.ListsRoot
import RangeKeys.Witness.Steady
import RangeKeys.Witness.Lists
/-! # Proof of the control under a root -/
set_option maxRecDepth 4000
noncomputable section
namespace RangeKeys.ListsRoot.Control
open Common ShortLived Classical Finset Function NilasRoot RangeKeys.ListsRoot RangeKeys.Lists
open RangeKeys.Witness (At)
variable {G : Setting} {Y : Pool G} {X : Full.Dealing G} {α : Type}

abbrev lax (Y : Pool G) (X : Full.Dealing G) : Policy Y X := fun _ _ _ => True
theorem fix1 (g : (z : (J (lax Y X)).all.Z) → (J (lax Y X)).all.V z) (p : P α) (s) :
    fixed g ((aH (lax Y X) p).serve (J (lax Y X)).game.answer s) = (fixed (fun x => g (.inl x)) p).bind fun x => .pure (x, s) := by
  induction p with
  | ret x => exact (PMF.pure_bind x fun x => .pure (x, s)).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask z k ih => exact ih _
theorem fix2 (g : (z : (J (lax Y X)).all.Z) → (J (lax Y X)).all.V z) (p : P α) (s) :
    fixed g ((((FullRoot.onH p : (FullRoot.Open G X).Code α).via fun z => call (R := NilasRoot.Below (J (lax Y X))) (Sum.inl z))).serve both s) =
      (fixed (fun x => g (.inl x)) p).bind fun x => .pure (x, s) := by
  induction p with
  | ret x => exact (PMF.pure_bind x fun x => .pure (x, s)).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask z k ih => exact ih _
theorem fix3 (g : (z : (J (lax Y X)).all.Z) → (J (lax Y X)).all.V z) (p : P α) :
    fixed g (onLeaf (Y := J (lax Y X)) (FullRoot.onH p)) = fixed (fun x => g (.inl x)) p := by
  induction p with
  | ret x => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask z k ih => exact ih _
theorem approve_step (g : (z : (J (lax Y X)).all.Z) → (J (lax Y X)).all.V z) (c : Card Y) (s : (J (lax Y X)).game.σ)
    (h : fixed (fun x => g (.inl x)) (testCard c) = .pure (some c.fields)) :
    fixed g ((J (lax Y X)).game.answer (.inr (.approve (formatted Root.rangeContext c.fields.bytes) c)) s) =
      .pure (some (), ⟨s.1.input, ⟨formatted Root.rangeContext c.fields.bytes, c, c.fields⟩ :: s.1.passes⟩,
        formatted Root.rangeContext c.fields.bytes :: s.2.1, s.2.2) := by
  simp only [Challenger.answer, desk, approves, if_true, Option.elim, Common.via_bind, serve_seq, Hop.fixed_map,
    Witness.fixed_bind]
  rw [fix2, h]
  simp only [PMF.pure_bind]
  simp [Prog.via, Prog.serve, Functor.map, Prog.bind, fixed, call, both, onRoot, pure, PMF.pure_map]
theorem lax_misled {E w} (hY : Y.Fit E w) (k : G.Γ.PK × G.Γ.SK) (σ₀ who) (well : ∀ H, SignsUnder G H)
    (hk : ∀ H, k ∈ (fixed H G.Γ.keygen).support) :
    misled (Y := Y) (X := X) (Z₀ := none₀) (root := ideal) (outsider (lax Y X) k σ₀ who) = 1 := by
  rw [misled, Challenger.adv, pr_lazy, win_lazy]
  refine Lists.Control.sure_of_at _ fun g => ?_
  let H (x : Bytes) : Out := g (.inl x)
  refine At.bind (P := fun y => y.1.2.1 = y.2.2.2.1.1 ∧ y.2.2.2.2.1 = .empty) (RangeKeys.fixed_leaves g ?_) ?_
  · refine RangeKeys.leaves_any _ fun r0 => RangeKeys.leaves_bind
      (P := fun b : (leaf Y X).I × Held Y X => b.1.1 = b.2.1.1 ∧ b.2.2.1 = Lists.State.empty) (RangeKeys.leaves_via ?_ _) fun b hb => hb
    exact RangeKeys.leaves_any _ fun a => RangeKeys.leaves_any _ fun _ => ⟨rfl, rfl⟩
  rintro ⟨⟨i0, a, pub⟩, d, rs, ⟨a', ks⟩, st, T⟩ ⟨e1, e2⟩
  dsimp only at e1 e2
  subst e1 e2
  let L : Listing Y := (fun _ => none, [], [])
  let ct := take 48 (H (take 64 (H (take 64 (H (PK.encode ⟨a.1, a.2, 0⟩)) ++ [])) ++ w1Encode 0))
  refine At.bind (P := fun r => ∃ σ, let c : Card Y := ⟨L, fun _ => k.1, a.1, 0, who, fun _ => σ⟩
      let m := formatted Root.rangeContext c.fields.bytes
      r = ((⟨(), m, (), ⟨a.2, [], [⟨ct, 0, 0⟩]⟩⟩, c), ⟨d.input, ⟨m, c, c.fields⟩ :: d.passes⟩, m :: rs, (a, ks), .empty, T))
    (fun r hr => ?_) ?_
  · rw [outsider, serve_seq, Witness.fixed_bind, fix1, PMF.bind_bind] at hr
    obtain ⟨o, ho, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨σ, rfl, hσ⟩ := well H k (hk H) _ o ho
    refine ⟨σ, ?_⟩
    have test : fixed H (testCard (⟨L, fun _ => k.1, a.1, 0, who, fun _ => σ⟩ : Card Y)) =
        .pure (some (Card.fields ⟨L, fun _ => k.1, a.1, 0, who, fun _ => σ⟩)) := by
      refine (Witness.fixed_then (Witness.fixed_each (v := fun _ => True) fun _ => hσ) _).trans ?_
      rw [if_pos fun _ => trivial]; rfl
    rw [PMF.pure_bind, serve_seq, Witness.fixed_bind, fix1, Witness.fixed_digest, PMF.pure_bind, PMF.pure_bind, serve_seq,
      Witness.fixed_bind, fix1] at hr
    have e := approve_step g _ (d, rs, (a, ks), .empty, T) test
    simp only [fixed, call, PMF.pure_bind, Prog.serve, Bind.bind, Prog.bind] at hr
    rw [show ∀ (p : (J (lax Y X)).all.Code _) f, p.bind f = p >>= f from fun _ _ => rfl, Witness.fixed_bind] at hr
    erw [e] at hr
    rw [PMF.pure_bind] at hr
    exact (PMF.mem_support_pure_iff _ _).1 hr
  · rintro _ ⟨σ, rfl⟩
    let c : Card Y := ⟨L, fun _ => k.1, a.1, 0, who, fun _ => σ⟩
    have rd : (J (lax Y X)).read (formatted Root.rangeContext c.fields.bytes) = some c.fields := by
      have h : ∃ f : Fields Y, formatted Root.rangeContext c.fields.bytes = formatted Root.rangeContext f.bytes := ⟨_, rfl⟩
      refine (dif_pos h).trans (congrArg some (bytes_injective hY ?_))
      simpa [formatted] using h.choose_spec.symm
    show At g id (((J (lax Y X)).read (formatted Root.rangeContext c.fields.bytes)).elim _ _)
    rw [rd]
    refine At.bind (P := id) (At.pure List.mem_cons_self) fun v hv => At.bind (P := id) (fun x hx => ?_) fun b hb =>
      At.pure ⟨hv, hb, .inr ⟨_, List.mem_cons_self, rfl, rfl, ?_⟩⟩
    · replace hx : x ∈ (fixed g (onLeaf (Y := J (lax Y X)) (FullRoot.onH (Root.testSigned a c.fields.plain ⟨a.2, [], [⟨ct, 0, 0⟩]⟩)))).support := hx
      rw [fix3] at hx
      have key : c.fields.plain.key a ⟨a.2, [], [⟨ct, 0, 0⟩]⟩ = ⟨a.1, a.2, 0⟩ := by
        simp [Root.Fields.key, Fields.plain, Card.fields, c]
      rw [Root.testSigned, key] at hx
      refine At.of_eq (g := H) (P := id) (a := _) rfl ?_ x hx
      refine ⟨List.nodup_singleton _, fun b hb => ?_⟩
      rw [List.mem_singleton.1 hb]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [size_lt_iff (by norm_num)]; intro i; simp [centred]
      · exact congrArg (fun w => take 48 (H (_ ++ w1Encode w))) (Witness.w1At_zero a ct (H ct)).symm
      · simp [weight]
    · exact (Lists.Control.wins_of_empty (Lists.Control.held_empty rfl)).mpr (List.cons_ne_nil _ _)
theorem aH_leaves (hl : Policy Y X) (p : P α) (s) : Leaves (·.2 = s) ((aH hl p).serve (J hl).game.answer s) := by
  induction p with
  | ret x => rfl
  | draw l k ih => exact ih
  | ask z k ih => exact ih
theorem own_safe {E w} (hY : Y.Fit E w) (k : G.Γ.PK × G.Γ.SK) (σ₀ who) (hl : Policy Y X) (own : OwnLists hl) :
    misled (Y := Y) (X := X) (Z₀ := none₀) (root := ideal) (outsider hl k σ₀ who) = 0 := by
  have unsound : ¬ Listing.Sound (Y := Y) (fun _ => none, [], []) := fun h => by
    have h1 := h.1; have h2 := hY.base.size.1
    rw [Listing.bad, filter_true_of_mem fun _ _ => rfl, card_univ, Fintype.card_fin] at h1
    unfold Setting.f at h1; omega
  have run (i) (s : (J hl).game.σ) (e : s.2.1 = []) :
      Leaves (fun r : _ × (J hl).game.σ => r.2.2.1 = []) ((outsider hl k σ₀ who i).serve (J hl).game.answer s) := by
    rw [outsider, serve_seq]
    refine RangeKeys.leaves_bind (aH_leaves hl _ s) fun r e1 => ?_
    rw [serve_seq, e1]
    refine RangeKeys.leaves_bind (aH_leaves hl _ s) fun r e2 => ?_
    rw [serve_seq, e2]
    refine RangeKeys.leaves_bind (aH_leaves hl _ s) fun r e3 => ?_
    rw [serve_seq, e3, serve_call]
    refine RangeKeys.leaves_bind (P := fun r : _ × (J hl).game.σ => r.2.2.1 = []) ?_ fun r e4 => e4
    simp only [Challenger.answer, desk, approves, Option.elim]
    rw [if_neg fun h => unsound (own _ _ _ h).1]
    exact e
  have key : Leaves (¬ ·) ((J hl).game.first >>= fun y => (outsider hl k σ₀ who y.1).serve (J hl).game.answer y.2 >>= fun r =>
      NilasRoot.accepted (fun o' s => ¬ Certified o' s ∨ ∃ u ∈ s.1.passes, u.cert = r.1.2 ∧ u.For o' ∧ Faulty r.1.2 u.fields o'.signed s.2.2)
        r.1.1 r.2) := by
    refine RangeKeys.leaves_bind (P := fun y : _ × (J hl).game.σ => y.2.2.1 = [])
      (RangeKeys.leaves_bind (P := fun a : Unit × List Bytes => a.2 = []) rfl fun _ e => RangeKeys.leaves_any _ fun _ => e) fun y e =>
      RangeKeys.leaves_bind (run y.1 y.2 e) fun r e' => ?_
    unfold NilasRoot.accepted
    cases (J hl).read r.1.1.m with
    | none => exact id
    | some f =>
      exact RangeKeys.leaves_bind (P := (¬ ·)) (show ¬ (r.1.1.m ∈ r.2.2.1) by rw [e']; exact List.not_mem_nil)
        fun a na => RangeKeys.leaves_any _ fun b h => na h.1
  rw [misled, Challenger.adv, pr_lazy, win_lazy]
  refine (congrArg ENNReal.toReal ?_).trans ENNReal.toReal_zero
  by_contra ne
  obtain ⟨g, -, h⟩ := Witness.exists_fixed _ _ _ ((PMF.mem_support_iff _ _).2 ne)
  exact RangeKeys.fixed_leaves g key True h trivial
theorem policyNeeded : PolicyNeeded := fun _ _ _ _ _ hY k σ₀ who => ⟨lax_misled hY k σ₀ who, own_safe hY k σ₀ who⟩
end RangeKeys.ListsRoot.Control
