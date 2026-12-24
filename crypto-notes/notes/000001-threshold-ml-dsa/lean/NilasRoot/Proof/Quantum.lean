import NilasRoot.Statement.Quantum
import NilasRoot.Proof.Count
import NilasRoot.Proof.Leaf
import Common.Hops.Main
import Common.Hops.Reduction
/-! # Gains pass through both reductions -/
noncomputable section
namespace NilasRoot
open Classical Function Common
variable {Y : Join} {β : Type} (out : β → Output Y) (pick : β → Desk Y × Y.root.σ → Y.leaf.Cert)

theorem spends {Q α : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R α} {n P} (h : Ends false c p n P) :
    Law.Spends c p n fun a _ => P a := within_iff.2 h
theorem profile_root : (toRoot Y out).Profile Sum.isLeft Sum.isLeft (max · 1) := by
  rintro ((z | z | z) | x) s h
  · exact ⟨.ask (.inl (.inl (.inl z))) .ret, rfl, fun k => ⟨rfl, le_max_left .., fun _ => trivial⟩⟩
  · exact ⟨.ask (.inl (.inl (.inr z))) .ret, rfl, fun k => ⟨rfl, le_max_left .., fun _ => trivial⟩⟩
  · exact ⟨.ask (.inr z) .ret, rfl, fun k => ⟨le_max_right .., fun _ => trivial⟩⟩
  · exact nomatch h
theorem profile_leaf : (toLeaf Y out pick).Profile Sum.isLeft Sum.isLeft (max · 1) := by
  rintro ((z | z | z) | x) s h
  · exact ⟨.ask (.inl (.inl (.inl z))) .ret, rfl, fun k => ⟨rfl, le_max_left .., fun _ => trivial⟩⟩
  · exact ⟨.ask (.inr z) .ret, rfl, fun k => ⟨le_max_right .., fun _ => trivial⟩⟩
  · exact ⟨.ask (.inl (.inl (.inr z))) .ret, rfl, fun k => ⟨rfl, le_max_left .., fun _ => trivial⟩⟩
  · exact nomatch h
theorem Challenger.start {O : Oracles} (G : Challenger O) : Nonempty (G.I × G.σ) :=
  let ⟨b, _⟩ := (lazy O.ν G.first fun _ => none).support_nonempty; ⟨b⟩
section
variable {w₀ w₁ w : ℕ} {own : Bool} (ha : ∀ i x c m, Ends false (fun _ => true) (approves (Y := Y) i x c m) w fun _ => True)
include ha
theorem steps_root {J : Y.leaf.σ → Prop} (f : Ends false (own || ·.isLeft) Y.leaf.first w₁ (J ·.2))
    (h : ∀ x s, J s → Ends false (own || ·.isLeft) (Y.leaf.host x s) w₁ (J ·.2)) :
    (toRoot Y out).Steps Sum.isLeft (Sum.elim Sum.isLeft fun _ => own) (J ·.2) (w₁ + w) := by
  refine ⟨fun _ => spends ?_, ?_, fun _ _ _ => trivial⟩
  · refine Ends.mono (Ends.map (P := (J ·.2)) ?_ fun _ h => h) (Nat.le_add_right ..)
    exact ends_above (fun _ => by simp) (fun _ => by simp) f
  · rintro (z | x) s n j
    · exact absurd rfl n
    · exact spends (root_calls out ha h x s j)
theorem steps_leaf {J : Y.root.σ → Prop} (f : Ends false (own || ·.isLeft) Y.root.first w₀ (J ·.2))
    (h : ∀ x s, J s → Ends false (own || ·.isLeft) (Y.root.host x s) w₀ (J ·.2)) :
    (toLeaf Y out pick).Steps Sum.isLeft (Sum.elim Sum.isLeft fun _ => own) (J ·.2) (w₀ + w) := by
  refine ⟨fun _ => spends ?_, ?_, fun _ _ _ => trivial⟩
  · refine Ends.mono (Ends.map (P := (J ·.2)) ?_ fun _ h => h) (Nat.le_add_right ..)
    exact ends_above (fun _ => by simp) (fun _ => by simp) f
  · rintro (z | x) s n j
    · exact absurd rfl n
    · exact spends (leaf_calls out pick ha h x s j)
end
theorem passes : Passes := by
  intro Y β out pick A w₀ w₁ w N costs hN
  simp only [Join.Costs, Challenger.Works, within_iff] at costs
  obtain ⟨⟨J₀, f₀, h₀⟩, ⟨J₁, f₁, h₁⟩, ha⟩ := costs
  have a := (Hop.Pass.owns _ _ _ _ _ _ _ _ _ _ _ A N hN).1 _ _ (steps_root out (own := false) ha f₁ h₁)
  have b := (Hop.Pass.owns _ _ _ _ _ _ _ _ _ _ _ A N hN).1 _ _ (steps_leaf out pick (own := false) ha f₀ h₀)
  obtain ⟨i, s⟩ := Y.leaf.start
  obtain ⟨j, t⟩ := Y.root.start
  exact ⟨fun v hv => ⟨Hop.Pass.bounds_layer (L := toRoot Y out) (⟨(j, i), []⟩, s) (profile_root out) a hv,
      Hop.Pass.bounds_layer (L := toLeaf Y out pick) (⟨(j, i), []⟩, t) (profile_leaf out pick) b hv⟩,
    fun v hv => ⟨Hop.rulesPass _ _ _ _ _ _ _ _ _ _ _ _ (profile_root out) ⟨(⟨(j, i), []⟩, s)⟩ A v _ a hv,
      Hop.rulesPass _ _ _ _ _ _ _ _ _ _ _ _ (profile_leaf out pick) ⟨(⟨(j, i), []⟩, t)⟩ A v _ b hv⟩⟩
theorem reductions : Reductions := by
  intro Y β ⟨b⟩ out pick w₀ w₁ w kinds u costs
  simp only [Join.Costs, Challenger.Works, within_iff] at costs
  obtain ⟨⟨J₀, f₀, h₀⟩, ⟨J₁, f₁, h₁⟩, ha⟩ := costs
  obtain ⟨M, small⟩ := Hop.Widen.small_of_uniform u
  have above : Hop.Small Sum.isLeft (Two Y.all.V Y.game.R) := ⟨M, fun | .inl z, _ => small z rfl | .inr _, h => nomatch h⟩
  have root : Nonempty (Y.root.Key × Bytes × Y.root.Witness) := ⟨(out b).key, (out b).m, (out b).w⟩
  refine ⟨fun s => Hop.reduces _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (max · 1) _ _ _ ⟨?_, ?_⟩ (steps_root out (own := true) ha f₁ h₁)
      (fun _ _ => trivial) ⟨fun z => u.1 (.inr (.inr z)), fun z => u.2 (.inr (.inr z))⟩ above ⟨M, ?_⟩ (.inr (.inr ⟨?_, le_rfl⟩)),
    fun s => have : Nonempty (Y.leaf.Cert × Y.leaf.Signed) := ⟨pick b s, (out b).signed⟩
      Hop.reduces _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (max · 1) _ _ _ ⟨?_, ?_⟩ (steps_leaf out pick (own := true) ha f₀ h₀)
      (fun _ _ => trivial) ⟨fun z => u.1 (.inr (.inl z)), fun z => u.2 (.inr (.inl z))⟩ above ⟨M, ?_⟩ (.inr (.inr ⟨?_, le_rfl⟩))⟩
  · rintro _ ((z | z | z) | x) h <;> first | rfl | exact nomatch h
  · rintro _ ((z | z | z) | x) k h
    iterate 2 exact ⟨rfl, le_max_left .., fun _ => trivial⟩
    · exact ⟨le_max_right .., fun _ => trivial⟩
    · exact nomatch h
  · rintro ((z | z) | x) h
    exacts [small (.inl z) rfl, small (.inr (.inl z)) rfl, nomatch h]
  · rintro ((z | z | z) | x) t h
    exacts [.inr ⟨.inl (.inl (.inl z)), rfl, rfl, rfl⟩, .inr ⟨.inl (.inl (.inr z)), rfl, rfl, rfl⟩, .inr ⟨.inr z, rfl, rfl, rfl⟩, nomatch h]
  · rintro _ ((z | z | z) | x) h <;> first | rfl | exact nomatch h
  · rintro _ ((z | z | z) | x) k h
    · exact ⟨rfl, le_max_left .., fun _ => trivial⟩
    · exact ⟨le_max_right .., fun _ => trivial⟩
    · exact ⟨rfl, le_max_left .., fun _ => trivial⟩
    · exact nomatch h
  · rintro ((z | z) | x) h
    exacts [small (.inl z) rfl, small (.inr (.inr z)) rfl, nomatch h]
  · rintro ((z | z | z) | x) t h
    exacts [.inr ⟨.inl (.inl (.inl z)), rfl, rfl, rfl⟩, .inr ⟨.inr z, rfl, rfl, rfl⟩, .inr ⟨.inl (.inl (.inr z)), rfl, rfl, rfl⟩, nomatch h]
theorem lifts : Lifts := fun Y ok _ _ _ costs _ _ b₀ b₁ A q d h N caps hN =>
  have g := (passes Y _ Prod.fst (fun o _ => o.2) A.shadow _ _ _ N costs hN).2 _ ((Hop.rulesMeet _ _ _ _ _).2 A q d h caps)
  (composes Y ok _).trans (add_le_add (b₀ _ _ g.1) (b₁ _ _ g.2))

/-! ## Calls under other names -/
section
variable {I Q Q' α γ : Type} {R : Q → Type} {R' : Q' → Type} (e : Q → Q') (m : (x : Q) → R' (e x) → R x) (f : α → γ)
abbrev relabel : Layer I R α I R' γ where
  σ := Unit
  Z := Empty
  V _ := Unit
  ν _ := .pure ()
  first i := pure (i, ())
  host x s := .ask (.inl (e x)) fun r => .ret (m x r, s)
  last a _ := pure (f a)
theorem run_relabel (B : I → Prog Q R α) : (relabel e m f).run B = fun i => f <$> (B i).via fun x => m x <$> call (e x) := by
  funext i
  show Prod.fst <$> ((B i).serve (relabel (I := I) e m f).host () >>= fun r => pure (f r.1)).serve _ _ = _
  induction B i with
  | ret a => rfl
  | draw μ k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (e x)) (funext fun r => ih _)
/-- Renaming calls, with oracle calls to oracle calls and moves to moves, keeps the gains. -/
theorem bounds_renamed {o : Q → Bool} {o' : Q' → Bool} (h : ∀ x, o' (e x) = o x) (B : I → Prog Q R α) :
    (∀ v : Gains, v.Bounds o B → v.Bounds o' fun i => f <$> (B i).via fun x => m x <$> call (e x)) ∧
    ∀ v : Rules, v.Bounds o B → v.Bounds o' fun i => f <$> (B i).via fun x => m x <$> call (e x) := by
  have p : (relabel (I := I) e m f).Profile o o' id := fun x s hx =>
    ⟨.ask (.inl (e x)) fun r => .ret (m x r), rfl, fun k => ⟨(h x).trans hx, le_rfl, fun _ => trivial⟩⟩
  have u : (relabel e m f).Own o (onBelow o') B 0 := fun i => by
    show (relabel e m f).Mine o _ (B i) () 0
    induction B i with
    | ret a => trivial
    | draw μ k ih => exact fun b _ => ih b
    | ask x k ih =>
      unfold Layer.Mine; split_ifs with hx
      · exact ih
      · exact ⟨by simp [h, hx], fun r => by simpa [Law.Spends] using ih _⟩
  rw [← run_relabel]
  exact ⟨fun v hv => Hop.Pass.bounds_layer () p u hv, fun v hv => Hop.rulesPass _ _ _ _ _ _ _ _ _ _ _ _ p ⟨()⟩ B v 0 u hv⟩
end
theorem thresholdGains : ThresholdGains := by
  intro O τ S M C enc level B
  let e : O.Z ⊕ (Root.threshold M C enc level).Q → Threshold.Move S := fun | .inl z => .oracle z | .inr x => x.1
  let m : (x : O.Z ⊕ (Root.threshold M C enc level).Q) → (e x).Reply → Two O.V (Root.threshold M C enc level).R x :=
    fun | .inl _ => id | .inr _ => id
  rw [show asThreshold B = fun i => (·.2.2) <$> (B i).via fun x => m x <$> call (e x) from
    funext fun i => congrArg (fun g => _ <$> (B i).via g) (funext fun | .inl _ => rfl | .inr _ => rfl)]
  exact bounds_renamed e m _ (fun | .inl _ => rfl | .inr x => by simpa using x.2) B
end NilasRoot
