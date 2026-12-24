import RangeKeys.Witness.HashedRootStatement
import RangeKeys.Proof.HashedRoot
import RangeKeys.Proof.HashedPlain
import RangeKeys.Witness.Steady
import RangeKeys.Witness.Lists
/-! # Proofs of the witness and the controls under a root, with digests as names -/
set_option maxRecDepth 4000
set_option exponentiation.threshold 600
noncomputable section
namespace RangeKeys.HashedRoot.Control
open Common ShortLived Classical Finset Function NilasRoot RangeKeys.HashedRoot RangeKeys.Hashed
open RangeKeys.Lists (SignsUnder)
open RangeKeys.ListsRoot.Control (none₀ ideal)
open RangeKeys.Witness (At)
variable {G : Setting} {B : Book G} {X : Full.Dealing G} {α : Type} {holds : Policy B X}

def lidAt (g : (z : (J holds).all.Z) → (J holds).all.V z) (x : Members B ⊕ Bytes) : Dig := g (.inr (.inr (.inr (Name.list x))))
theorem fix1 (g : (z : (J holds).all.Z) → (J holds).all.V z) (p : P α) (s) :
    fixed g ((aH holds p).serve (J holds).game.answer s) = (fixed (fun x => g (.inl x)) p).bind fun x => .pure (x, s) := by
  induction p with
  | ret x => exact (PMF.pure_bind x fun x => .pure (x, s)).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask z k ih => exact ih _
def gl (g : (z : (J holds).all.Z) → (J holds).all.V z) : (z : (Opens B X).Z) → (Opens B X).V z
  | .inl x => g (.inl x) | .inr x => g (.inr (.inr x))
theorem fix2 (g : (z : (J holds).all.Z) → (J holds).all.V z) (p : (Opens B X).Code α) (s) :
    fixed g (((p.via fun z => call (R := NilasRoot.Below (J holds)) (Sum.inl z))).serve both s) =
      (fixed (gl g) p).bind fun x => .pure (x, s) := by
  induction p with
  | ret x => exact (PMF.pure_bind x fun x => .pure (x, s)).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask z k ih => cases z <;> exact ih _
theorem fix3 (g : (z : (J holds).all.Z) → (J holds).all.V z) (p : P α) :
    fixed g (onLeaf (Y := J holds) (HashedRoot.onH p)) = fixed (fun x => g (.inl x)) p := by
  induction p with
  | ret x => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask z k ih => exact ih _
theorem fix4 (g : (z : (J holds).all.Z) → (J holds).all.V z) (p : P α) :
    fixed (gl g) (HashedRoot.onH p : (Opens B X).Code α) = fixed (fun x => g (.inl x)) p := by
  induction p with
  | ret x => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask z k ih => exact ih _
theorem approve_step (g : (z : (J holds).all.Z) → (J holds).all.V z) (c : Card B) (f : HashedRoot.Fields) (s : (J holds).game.σ)
    (hh : holds s.1.input (formatted Root.rangeContext (f.bytes)) c)
    (h : fixed (gl g) (testCard (X := X) c) = .pure (some f)) :
    fixed g ((J holds).game.answer (.inr (.approve (formatted Root.rangeContext (f.bytes)) c)) s) =
      .pure (some (), ⟨s.1.input, ⟨formatted Root.rangeContext (f.bytes), c, f⟩ :: s.1.passes⟩,
        formatted Root.rangeContext (f.bytes) :: s.2.1, s.2.2) := by
  simp only [Challenger.answer, desk, approves, if_pos hh, Option.elim, Common.via_bind, serve_seq, Hop.fixed_map,
    Witness.fixed_bind]
  rw [fix2, h]
  simp only [PMF.pure_bind]
  simp [Prog.via, Prog.serve, Functor.map, Prog.bind, fixed, call, both, onRoot, pure, PMF.pure_map]
/-- The end of the run: one pass on the named card certifies the string, and the state of the game is empty. -/
def Ended (x : Members B ⊕ Bytes) (msg : Bytes) (o : Output (J holds) × Card B) (s : (J holds).game.σ) : Prop :=
  o.2.list = x ∧ o.1.signed.msg = msg ∧ o.1.signed.sigs ≠ [] ∧ s.2.2.2.1 = .empty ∧ Certified o.1 s ∧
    ∃ u ∈ s.1.passes, u.cert = o.2 ∧ u.For o.1
theorem run_at (x : Members B ⊕ Bytes) (msg : Bytes) (hx : ∀ i m (c : Card B), c.list = x → holds i m c)
    (k : G.Γ.PK × G.Γ.SK) (σ₀ : G.Γ.Sig) (who : Fin G.D ↪ Party G)
    (hk : ∀ H, k ∈ (fixed H G.Γ.keygen).support) (well : ∀ H, SignsUnder G H)
    (Ev : Output (J holds) × Card B → Output (J holds) → (J holds).game.σ → Prop) (Pp : Prop → Prop)
    (hE : ∀ o s, Ended x msg o s → Pp (Ev o o.1 s)) (hP : ∀ a b c : Prop, a → b → Pp c → Pp (a ∧ b ∧ c))
    (g : (z : (J holds).all.Z) → (J holds).all.V z) :
    At g Pp ((J holds).game.first >>= fun y => (outsider holds x msg k σ₀ who y.1).serve (J holds).game.answer y.2 >>= fun r =>
      accepted (Ev r.1) r.1.1 r.2) := by
  let H (x : Bytes) : Out := g (.inl x)
  refine At.bind (P := fun y => y.1.2.1 = y.2.2.2.1.1 ∧ y.2.2.2.2.1 = .empty) (RangeKeys.fixed_leaves g ?_) ?_
  · refine RangeKeys.leaves_any _ fun r0 => RangeKeys.leaves_bind
      (P := fun b : (leaf B X).I × HashedRoot.Held B X => b.1.1 = b.2.1.1 ∧ b.2.2.1 = Hashed.State.empty) (RangeKeys.leaves_via ?_ _) fun b hb => hb
    exact RangeKeys.leaves_any _ fun a => RangeKeys.leaves_any _ fun _ => ⟨rfl, rfl⟩
  rintro ⟨⟨i0, a, pub⟩, d, rs, ⟨a', ks⟩, st, T⟩ ⟨e1, e2⟩
  dsimp only at e1 e2
  subst e1 e2
  let dg := lidAt g x
  let f : HashedRoot.Fields := ⟨dg, a.1, 0, []⟩
  let ct := take 48 (H (take 64 (H (take 64 (H (PK.encode ⟨a.1, a.2, 0⟩)) ++ msg)) ++ w1Encode 0))
  refine At.bind (P := fun r => ∃ σ, let c : Card B := ⟨x, fun _ => k.1, a.1, 0, [], who, fun _ => σ⟩
      let m := formatted Root.rangeContext (f.bytes)
      r = ((⟨(), m, (), ⟨a.2, msg, [⟨ct, 0, 0⟩]⟩⟩, c), ⟨d.input, ⟨m, c, f⟩ :: d.passes⟩, m :: rs, (a, ks), .empty, T))
    (fun r hr => ?_) ?_
  · rw [outsider, serve_seq, Witness.fixed_bind] at hr
    rw [show fixed g ((call (R := Two (J holds).all.V (J holds).game.R) (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Name.list x)))))).serve
      (J holds).game.answer (d, rs, (a, ks), .empty, T)) = .pure (dg, (d, rs, (a, ks), .empty, T)) from rfl, PMF.pure_bind,
      serve_seq, Witness.fixed_bind, fix1, PMF.bind_bind] at hr
    obtain ⟨o, ho, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨σ, rfl, hσ⟩ := well H k (hk H) _ o ho
    refine ⟨σ, ?_⟩
    have test : fixed (gl g) (testCard (X := X) (⟨x, fun _ => k.1, a.1, 0, [], who, fun _ => σ⟩ : Card B)) = .pure (some f) := by
      rw [testCard]
      refine (Witness.fixed_then (x := dg) rfl _).trans ?_
      refine (Witness.fixed_then ((fix4 g _).trans (Witness.fixed_each (v := fun _ => True) fun _ => hσ)) _).trans ?_
      rw [if_pos fun _ => trivial]; rfl
    rw [PMF.pure_bind, serve_seq, Witness.fixed_bind, fix1, Witness.fixed_digest, PMF.pure_bind, PMF.pure_bind, serve_seq,
      Witness.fixed_bind, fix1] at hr
    have e := approve_step g _ f (d, rs, (a, ks), .empty, T) (hx _ _ _ rfl) test
    simp only [fixed, call, PMF.pure_bind, Prog.serve, Bind.bind, Prog.bind] at hr
    rw [show ∀ (p : (J holds).all.Code _) f, p.bind f = p >>= f from fun _ _ => rfl, Witness.fixed_bind] at hr
    erw [e] at hr
    rw [PMF.pure_bind] at hr
    exact (PMF.mem_support_pure_iff _ _).1 hr
  · rintro _ ⟨σ, rfl⟩
    have rd : (J holds).read (formatted Root.rangeContext (f.bytes)) = some f := by
      have h : ∃ f' : HashedRoot.Fields, formatted Root.rangeContext (f.bytes) = formatted Root.rangeContext (f'.bytes) := ⟨_, rfl⟩
      refine (dif_pos h).trans (congrArg some (bytes_injective ?_))
      simpa [formatted] using h.choose_spec.symm
    show At g Pp (((J holds).read (formatted Root.rangeContext (f.bytes))).elim _ _)
    rw [rd]
    refine At.bind (P := id) (At.pure List.mem_cons_self) fun v hv => At.bind (P := id) (fun y hy => ?_) fun b hb =>
      At.pure (hP _ _ _ hv hb (hE _ _ ⟨rfl, rfl, List.cons_ne_nil _ _, rfl, ?_, _, List.mem_cons_self, rfl, rfl⟩))
    · replace hy : y ∈ (fixed g (onLeaf (Y := J holds) (HashedRoot.onH (Root.testSigned a f.plain ⟨a.2, msg, [⟨ct, 0, 0⟩]⟩)))).support := hy
      rw [fix3] at hy
      have key : f.plain.key a ⟨a.2, msg, [⟨ct, 0, 0⟩]⟩ = ⟨a.1, a.2, 0⟩ := by
        simp [Root.Fields.key, HashedRoot.Fields.plain, f]
      rw [Root.testSigned, key] at hy
      refine At.of_eq (g := H) (P := id) (a := _) rfl ?_ y hy
      refine ⟨List.nodup_singleton _, fun b hb => ?_⟩
      rw [List.mem_singleton.1 hb]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [size_lt_iff (by norm_num)]; intro i; simp [centred]
      · exact congrArg (fun w => take 48 (H (_ ++ w1Encode w))) (Witness.w1At_zero a ct (H ct)).symm
      · simp [weight]
    · simp [Certified, Root.asked]
theorem never_of_at {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog Z V Prop} (h : ∀ g, At g Not p) :
    (lazy ν p (fun _ => none) True).toReal = 0 := by
  have : lazy ν p (fun _ => none) True = 0 := by
    by_contra hne
    obtain ⟨g, -, h2⟩ := Witness.exists_fixed _ _ _ ((PMF.mem_support_iff _ _).2 hne)
    exact h g _ h2 trivial
  rw [this]; rfl
theorem foreignPasses : ForeignPasses := fun G B X => by
  refine ⟨?_, fun b msg k σ₀ who well hk => ⟨?_, ?_⟩⟩
  · rintro i x c (⟨b, hb⟩ | h) ⟨L, hL⟩
    · rw [hb] at hL; cases hL
    · exact h
  · rw [Challenger.adv, pr_lazy, win_lazy]
    exact Lists.Control.sure_of_at _ fun g => run_at (.inr b) msg (fun _ _ _ h => .inl ⟨_, h⟩) k σ₀ who hk well
      (fun _ o' s => o'.signed.msg = msg ∧ o'.signed.sigs ≠ [] ∧ s.2.2.2.1 = .empty) id
      (fun o s h => ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩) (fun _ _ _ a b c => ⟨a, b, c⟩) g
  · rw [misled, Challenger.adv, pr_lazy, win_lazy]
    refine never_of_at _ fun g => run_at (.inr b) msg (fun _ _ _ h => .inl ⟨_, h⟩) k σ₀ who hk well
      (fun o o' s => ¬ Certified o' s ∨ ∃ u ∈ s.1.passes, u.cert = o.2 ∧ u.For o' ∧ Faulty o.2 o'.signed s.2.2) Not
      (fun o s h => ?_) (fun _ _ _ _ _ c h => c h.2.2) g
    rintro (n | ⟨u, -, -, -, L, hL, -⟩)
    · exact n h.2.2.2.2.1
    · rw [h.1] at hL; cases hL
theorem lax_misled (msg) (k : G.Γ.PK × G.Γ.SK) (σ₀ who) (well : ∀ H, SignsUnder G H) (hk : ∀ H, k ∈ (fixed H G.Γ.keygen).support) :
    misled (B := B) (X := X) (Z₀ := none₀) (root := ideal) (outsider (fun _ _ _ => True) (.inl default) msg k σ₀ who) = 1 := by
  rw [misled, Challenger.adv, pr_lazy, win_lazy]
  refine Lists.Control.sure_of_at _ fun g => run_at (.inl default) msg (fun _ _ _ _ => trivial) k σ₀ who hk well
      (fun o o' s => ¬ Certified o' s ∨ ∃ u ∈ s.1.passes, u.cert = o.2 ∧ u.For o' ∧ Faulty o.2 o'.signed s.2.2) id
      (fun o s h => ?_) (fun _ _ _ a b c => ⟨a, b, c⟩) g
  obtain ⟨h1, -, h3, h4, -, u, hu, hc, hf⟩ := h
  refine .inr ⟨u, hu, hc, hf, default, h1, ?_⟩
  rw [h4]
  have : (Hashed.State.empty : Hashed.State B).held s.2.2.1.1 (output s.2.2.1.1 o.2 default o.1.signed) = ∅ := by
    simp [Hashed.State.held, Hashed.State.empty]
  rw [this]
  exact List.length_pos_iff.2 h3
theorem aH_leaves (hl : Policy B X) (p : P α) (s) : Leaves (·.2 = s) ((aH hl p).serve (J hl).game.answer s) := by
  induction p with
  | ret x => rfl
  | draw l k ih => exact ih
  | ask z k ih => exact ih
theorem own_safe {E w} (hB : B.Fit E w) (msg) (k : G.Γ.PK × G.Γ.SK) (σ₀ who) (hl : Policy B X) (own : OwnLists hl) :
    misled (B := B) (X := X) (Z₀ := none₀) (root := ideal) (outsider hl (.inl default) msg k σ₀ who) = 0 := by
  have unsound : ¬ Members.Sound (B := B) default := fun h => by
    have h1 := h.1; have h2 := hB.base.size.1
    rw [show Members.bad (B := B) default = univ from filter_true_of_mem fun _ _ => rfl, card_univ, Fintype.card_fin] at h1
    unfold Setting.f at h1; omega
  have run (i) (s : (J hl).game.σ) (e : s.2.1 = []) :
      Leaves (fun r : _ × (J hl).game.σ => r.2.2.1 = []) ((outsider hl (.inl default) msg k σ₀ who i).serve (J hl).game.answer s) := by
    rw [outsider, serve_seq]
    refine RangeKeys.leaves_bind (P := fun r : Dig × (J hl).game.σ => r.2 = s) (fun _ => (rfl : s = s)) fun r e0 => ?_
    rw [serve_seq, e0]
    refine RangeKeys.leaves_bind (aH_leaves hl _ s) fun r e1 => ?_
    rw [serve_seq, e1]
    refine RangeKeys.leaves_bind (aH_leaves hl _ s) fun r e2 => ?_
    rw [serve_seq, e2]
    refine RangeKeys.leaves_bind (aH_leaves hl _ s) fun r e3 => ?_
    rw [serve_seq, e3, serve_call]
    refine RangeKeys.leaves_bind (P := fun r : _ × (J hl).game.σ => r.2.2.1 = []) ?_ fun r e4 => e4
    simp only [Challenger.answer, desk, approves, Option.elim]
    rw [if_neg fun h => by
      obtain ⟨L, hL, sd, -⟩ := own _ _ _ h ⟨_, rfl⟩
      exact unsound (Sum.inl.inj hL ▸ sd)]
    exact e
  have key : Leaves (¬ ·) ((J hl).game.first >>= fun y => (outsider hl (.inl default) msg k σ₀ who y.1).serve (J hl).game.answer y.2 >>= fun r =>
      NilasRoot.accepted (fun o' s => ¬ Certified o' s ∨ ∃ u ∈ s.1.passes, u.cert = r.1.2 ∧ u.For o' ∧ Faulty r.1.2 o'.signed s.2.2)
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
  exact never_of_at _ fun g => RangeKeys.fixed_leaves g key
theorem lax_broken {E w} (hB : B.Fit E w) (msg) (k : G.Γ.PK × G.Γ.SK) (σ₀ who)
    (well : ∀ H, SignsUnder G H) (hk : ∀ H, k ∈ (fixed H G.Γ.keygen).support) :
    (J (B := B) (X := X) fun _ _ _ => True).broken (outsider (fun _ _ _ => True) (.inl default) msg k σ₀ who) = 0 := by
  have unsound : ¬ Members.Sound (B := B) default := fun h => by
    have h1 := h.1; have h2 := hB.base.size.1
    rw [show Members.bad (B := B) default = univ from filter_true_of_mem fun _ _ => rfl, card_univ, Fintype.card_fin] at h1
    unfold Setting.f at h1; omega
  rw [Join.broken, Challenger.adv, pr_lazy, win_lazy]
  refine never_of_at _ fun g => run_at (holds := fun _ _ _ => True) (.inl default) msg (fun _ _ _ _ => trivial) k σ₀ who hk well
    (fun o o' s => ¬ Certified o' s ∨ Forged (Y := J (B := B) (X := X) fun _ _ _ => True) o.2 o' s) Not (fun o s h => ?_)
    (fun _ _ _ _ _ c h => c h.2.2) g
  rintro (n | ⟨u, -, -, -, ⟨L, hL, sd, -⟩, -⟩)
  · exact n h.2.2.2.2.1
  · rw [h.1] at hL; exact unsound (Sum.inl.inj hL ▸ sd)
theorem policyNeeded : PolicyNeeded := fun _ _ _ _ _ hB msg k σ₀ who =>
  ⟨fun well hk => ⟨lax_misled msg k σ₀ who well hk, lax_broken hB msg k σ₀ who well hk⟩, own_safe hB msg k σ₀ who⟩
theorem met : Met := by
  intro pre row G B X
  have sized : Plain.Sized G 2002 := Plain.met.2.1 G (by decide) le_rfl rfl
  have onRow : G.OnRow row := ⟨by simp [rows, row], rfl, rfl, rfl, rfl, rfl, le_rfl⟩
  obtain ⟨fit, rest⟩ := Plain.met.1 G 2002 sized
  refine ⟨sized, fit .., (rest row onRow).2 8, stockMeets _ B pre rfl,
    fun pk m s => Root.stockMeets.1 false Stock.key 1000 55 pk m s, fun _ _ _ h _ => h, (rest row onRow).1, ?_⟩
  simp only [Book.more, Book.added, Setting.extra, Lists.sent, Setting.D, Setting.f, B, Plain.book, G, Witness.committee]; norm_num
end RangeKeys.HashedRoot.Control
