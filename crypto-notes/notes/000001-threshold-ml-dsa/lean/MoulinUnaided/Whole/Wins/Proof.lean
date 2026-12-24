import MoulinUnaided.Whole.Wins.Statement
import MoulinUnaided.Proof.Whole.Flat.OnePathAll
import MoulinUnaided.Proof.Whole.Top
/-! # The flag of the store stays unset, and the verdict accepts a preimage or a share -/
open Common Common.ExpandA Common.Hop MoulinUnaided.Box MoulinUnaided.Layout MoulinUnaided.Whole.Lines MoulinUnaided.Whole.ProtocolView
open MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.DigestLayer.Handed MoulinUnaided.Whole.DigestLayer.Seeded MoulinUnaided.Whole.Pairwise.KemCode MoulinUnaided.Whole.Parts
noncomputable section
namespace MoulinUnaided.Whole.Real.Path
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.Pairwise.OnHosts (Up)
open MoulinUnaided.Whole.Pairwise.OnHosts.KemCode (closed)
open MoulinUnaided.Whole.DigestLayer.Handed.Rows (Steady)
open MoulinUnaided.Whole.Committees.Solvers (yields_inner)
open MoulinUnaided.Whole.Setting.Answers (keyed_keeps yields_right)
open MoulinUnaided.Whole.Parts.Layouts.Wide (yields_via)
open MoulinUnaided.Whole.Parts.Sizes.Path (settled under walk_right Fixed matrix chosen chosen_h chosen_a stream few_of)
open MoulinUnaided.Box.More (Unfixed)
open MoulinUnaided.Whole.Lines.Wit.Play (stored_bare)
open Quantum (yields_map yields_bind yields_all)
open MoulinUnaided.Whole.Real.Answers
variable {G : Box.Setup} {α : Type} {l : Places} {k : Kit G} {last : α → State G → Moulin.Proof.Box.X Bool}
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing

/-! ## The flag stays unset -/
def Calm (x : Fin 1) (z : (sole l k last).σ x) : Prop := z.1.2.2.2.1 = none ∧ z.1.2.2.2.2.2 = false
theorem keeps_calm {F : Face (eng G)} (V : SeedLayer.Taking F α) (ρ n) :
    Rows.Keeps (textT ∅ V ρ n) fun _ _ v => v.2.2.1 = none ∧ v.2.2.2.2 = false := by
  refine ⟨fun p _ _ => p, fun x t a b hx p => ?_, fun m t a p => ?_⟩
  · have step (s y) : Quantum.Yields (Rows.stepG ∅ V ρ s y t) fun r => r.2.2.2.1 = none ∧ r.2.2.2.2.2 = false := yields_map.2 (yields_all _ fun _ => p)
    rcases x with _ | ⟨_, _, _ | _⟩ | _ | _ | _ | _ | (_ | _) | _
    · exact step _ _
    · exact yields_bind.2 (yields_all _ fun _ => step _ _)
    · exact yields_bind.2 (yields_all _ fun _ => yields_bind.2 (yields_all _ fun _ => step _ _))
    all_goals first | exact yields_map.2 (yields_all _ fun _ => p) | exact p | exact absurd rfl hx
  · obtain ⟨u, v, _ | s, T⟩ := t
    exacts [p, nomatch p.1]
theorem calm_host (x) (z : (code l k last).σ) (h : Steady Calm z.2.lines) :
    Quantum.Yields ((closed (code l k last)).host x z) (Steady Calm ·.2.2.lines) := by
  have line (x y) (z : (sole l k last).σ x) (h : Calm x z) : Quantum.Yields ((sole l k last).host x y z) (Calm x ·.2) :=
    yields_map.2 (Layouts.Wide.yields_fst (P := fun r : _ × (Any.layered true DigestLayer.sidOf (fun no => (recOf no).run)
      Marking.Whole (Lines.Early l G) (ProtocolLayer.bound true last) (Parts.rules G k.nb) 0 fun _ : Unit => pure none).σ =>
        Calm (l := l) (k := k) (last := last) x (r.2, ()))
      ((Rows.Flat.host_eq _ _ _ _ _ _ _ _ _ y z.1.1 z.1.2).symm ▸ yields_map.2
        (Rows.Flat.holds_layer (keeps_calm _ (Parts.rules G k.nb) 0) y h)) _ _)
  have host : Quantum.Yields ((digests l k last).host x z) (Steady Calm ·.2.2.lines) :=
    yields_map.2 (Rows.yields_host (Λ := sole l k last) line z.1 x h)
  refine yields_via (p := (code l k last).host x z) ?_ _
  by_cases ok : Plain l k last x
  · rw [code_of l k last ok z rfl]
    exact yields_via (yields_via host _) _
  · exact (congrArg (Quantum.Yields · _) (if_neg ok)).mpr h
theorem calm_refit (x t j π r) (z : (code l k last).σ) (h : Steady Calm z.2.lines) :
    Steady Calm ((seen l k last).refit x t j π (r, z)).2.2.lines := by
  refine (Rows.sight_keeps (φ := fun _ _ => 0) (family l k last).S (fun p x y t j π r z h => ?_) x t j π r z h).1
  rcases j with _ | j
  · exact ⟨h, le_rfl⟩
  · simp only [DigestLayer.Seeded.sight]
    split <;> exact ⟨h, le_rfl⟩
theorem calm_step (y) (t : (game l k last).σ) (hs : Steady Calm t.2.2.2.2.1.2.lines) :
    Quantum.Yields ((game l k last).host y t) (Steady Calm ·.2.2.2.2.2.1.2.lines) := by
  by_cases hy : mark l k last y
  swap
  · exact yields_map.2 (yields_inner (L := linked l k last) (Inv := fun u => Steady Calm u.2.2.2.1.2.lines)
      (fun x t hx h => keyed_keeps (Λ := code l k last) (S := seen l k last) (Inv := fun z => Steady Calm z.2.lines) calm_host calm_refit x t hx h)
      (taking_quiet l k last y t.1 hy) hs)
  obtain ⟨a, b, c, d, e, f, g, h, -⟩ := tables.1 G l k α last t
  rcases tables.2 G l k α last y hy with ⟨z | z, rfl⟩ | ⟨z | z | ⟨_, _⟩, rfl⟩ | ⟨p, rfl⟩ | ⟨x, rfl⟩ | ⟨x, n, rfl⟩
  · rw [b]; exact Quantum.yields_ask.2 fun _ => hs
  · rw [a]; exact Quantum.yields_ask.2 fun _ => hs
  · rw [c]; exact Quantum.yields_ask.2 fun _ => hs
  · rw [g]; exact hs
  · rw [d]; exact Quantum.yields_ask.2 fun _ => hs
  · rw [e]; exact Quantum.yields_ask.2 fun _ => hs
  · rw [f]; cases values t.2.2.2.2.1 x
    exacts [Quantum.yields_ask.2 fun _ => hs, hs]
  · rw [h x n]; exact hs
theorem of_yields {Z β : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {p : Prog (Empty ⊕ Z) (Two Nothing V) β} {P : β → Prop}
    (h : Quantum.Yields p P) {T r} (m : r ∈ (lazyT ν (raise p) T).support) : P r.1 := by
  induction p generalizing T with
  | ret b => obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; exact h
  | draw q f ih => obtain ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m; exact ih b (h b hb) m
  | ask x f ih =>
    rcases x with e | z
    · exact e.elim
    · obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 ((lazyT_bind (call z) _ _) ▸ m)
      exact ih b.1 (h.2 _) m
theorem unvoided : Unvoided := fun G α l k last i z z' a p => by
  have h₁ : Steady Calm z.1.2.2.2.2.1.2.lines := of_yields (P := fun r => Steady Calm r.2.2.2.2.2.1.2.lines)
    (yields_bind.2 (yields_right (yields_bind.2 (yields_all _ fun _ _ => ⟨rfl, rfl⟩)))) a
  have : Steady Calm z'.1.2.2.2.2.1.2.lines := by
    induction p with
    | refl => exact h₁
    | tail _ m ih => obtain ⟨_, _, m⟩ := m; exact of_yields (calm_step _ _ ih) m
  exact fun v => Bool.false_ne_true ((this 0).2.symm.trans v)

/-! ## The verdict -/
variable {t : Pairwise.KemCode.Table} {Ω : Fixed (old l k last t)}
theorem last_walk (hΩ : Tabled Ω) {z : (game l k last).σ} (open' : z.2.2.2.2.1.2.ended = ∅) (calm : ¬ Voided l k last z) {a}
    (w : Walk (fun y => Ω (.inr (Wit.oracle y))) (last a (Wit.inner (plainly t z))) true) : Walk (raised Ω) ((game l k last).last a z) true := by
  have line : Walk (lowest Ω) ((sole l k last).last 0 a (z.2.2.2.2.1.2.lines 0).2) true := by
    show Walk _ (Prog.serve _ ((· && !_) <$> Prog.via _ (last a (Wit.inner (plainly t z)))) _ >>= _) _
    refine Walk.bind (a := (true, ())) ?_ (.ret _)
    refine (congrArg (Walk _ · _) (Common.serve_map ..)).mpr ?_
    refine walk_map.2 ⟨(true, ()), ?_, by simp [Bool.eq_false_iff.2 calm]; rfl⟩
    clear calm
    generalize last a (Wit.inner (plainly t z)) = p at w
    generalize true = v at w
    induction w with
    | ret => exact .ret _
    | draw b hb _ ih => exact .draw b hb ih
    | ask _ ih => exact .ask ih
  have dig : Walk (lowest Ω) ((digests l k last).last a z.2.2.2.2.1) true := by
    refine walk_map.2 ⟨true, ?_, rfl⟩
    rw [open']
    exact line.bind (.ret _)
  refine walk_right.2 (walk_map.2 ⟨true, (Pairwise.OnHosts.Carry.walk_inside (Λ := closed (code l k last)) (Ω := high Ω)).2 ?_, rfl⟩)
  refine ProtocolView.Path.of_raise ((congrArg (Walk _ · true) (Common.Hop.raise_lower _)).mpr (Walk.via ?_ (to_raise dig)))
  rintro ((y | rho | ⟨a, b⟩) | z)
  · exact walk_call.2 rfl
  · exact (congrArg (Walk _ _) (hΩ.a rho)).mpr (Walk.each fun _ => Walk.each fun _ => Walk.map _ (.ask (.ret _)))
  · exact walk_call.2 rfl
  · exact walk_call.2 rfl
theorem fixed_matrices (O : (y : Moulin.Proof.Box.Ora) → y.Ans) (L : List (Box.Party G × StoredShare)) {β : Type}
    (f : List (StoredShare × Mat) → Moulin.Proof.Box.X β) : Common.fixed O ((L.mapM fun x => (x.2, ·) <$>
      call (Moulin.Proof.Box.Ora.a x.2.rho)) >>= f) = Common.fixed O (f (L.map fun x => (x.2, O (.a x.2.rho)))) := by
  induction L generalizing f with
  | nil => rfl
  | cons x L ih =>
    rw [List.mapM_cons, LawfulMonad.bind_assoc]
    show Common.fixed O (_ >>= _) = _
    simp only [LawfulMonad.bind_assoc, pure_bind]
    exact ih _
theorem fixed_last {I Q β : Type} {R : Q → Type} (Γ : Game I R β) (a : β) (A) :
    Game.chance { Γ with last := fun _ : Unit => Γ.last a } A = Γ.chance fun i => (fun _ => a) <$> A i := by
  rw [Hop.chance_eq, Hop.chance_eq]
  simp only [Game.play, Hop.play, Common.serve_map, bind_map_left]
theorem also {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {p : Prog (Empty ⊕ Z) (Two Nothing V) Bool} {T T'} {c : Prop} (u : c)
    (h : (true, T') ∈ (lazyT ν (raise p) T).support) : (true, T') ∈ (lazyT ν (raise ((· && decide c) <$> p)) T).support := by
  have : (fun x : Bool => x && decide c) = id := funext fun x => by simp [u]
  rwa [this, id_map]
theorem likely' {d b ρ} {z z' : Spot l k last} (o : Opens d b ρ z) (p : Follows z z') (u : Unflagged z'.1) {a T}
    (h : (true, T) ∈ (lazyT (game l k last).ν (raise ((game l k last).last a z'.1)) z'.2).support) :
    ∃ A, 0 < (unflagged l k last).chance A :=
  let ⟨A, hA⟩ := likely G α l k last d b ρ z z' ((unflagged l k last).last a) T o p (also u h)
  ⟨_, fixed_last (unflagged l k last) a A ▸ hA⟩
theorem reach [Unfixed] (last : α → State G → Moulin.Proof.Box.X Bool) {w v b r} (ok : k.Ok)
    (h : Committees.Play.Honest (settled k chosen) (Pairwise.OnHosts.Drawn.of (k.K.at chosen) w v) b r) (h0 : 0 ∈ lines l)
    (win : ∀ (s : State G) (key : StoredShare) O, key.run ∈ s.fair → Many G key → (∀ j ∈ G.on key.home \ G.C, (j, key) ∈ s.stored ∧ (j, key) ∈ s.reports) →
      (G.on key.home \ G.C).Nonempty → Common.fixed O (brokenAt () s) = PMF.pure false → ∃ a, Walk O (last a s) true) :
    ∃ A, 0 < (unflagged l k last).chance A := by
  obtain ⟨z, key, x, md, br⟩ := stored_bare G α l (settled k chosen) last w v b r h h0
  obtain ⟨g, so⟩ := ground ok (few_of h) br
  obtain ⟨-, z', ⟨⟨z₀, o, p⟩, u, -⟩, n⟩ := made_up g md so
  obtain ⟨-, ⟨-, s1, s2, s3, -, A, hA, s5⟩, -⟩ := md
  have two : 2 ≤ G.t key.home := (h.1.1.1.2 key.home).2.1
  obtain ⟨a, wa⟩ := win _ key (fun y => ending z.2 (.inr (Wit.oracle y))) s1 s2 s3 (card_pos.1 (by unfold Many at s2; omega))
    (s5 _ (so.1 _ _ hA)).1
  obtain ⟨-, y, e, -, -, ended, -⟩ := n.1
  have ended' : z'.1.2.2.2.2.1.2.ended = ∅ := by rw [e]; exact ended
  obtain ⟨T, hT, -⟩ := (to_raise (last_walk g.tabled ended' (let ⟨_, _, a, _, m⟩ := o; unvoided G α l k last _ _ _ a (.head ⟨_, _, m⟩ p)) (n.1.plainly.symm ▸ wa))).tabled
    (raised_mem g.mem) _ n.2
  exact likely' o p u hT
theorem wins : Wins := ⟨stream, fun H => letI : Unfixed := ⟨H⟩; ⟨chosen, ⟨chosen_h, chosen_a⟩, fun G l k w v b r ok h h0 => ⟨fun New => reach _ ok h h0 fun s key O fair many st ⟨j, hj⟩ fine => by
    obtain ⟨no, hno⟩ := List.mem_iff_getElem?.1 (st j hj).1
    have whole : s.Whole (O (.a key.rho)) key (s.keyAt key) := by
      by_contra bad
      rw [brokenAt, fixed_matrices] at fine
      have e := (PMF.mem_support_pure_iff _ _).1 (fine ▸ (PMF.mem_support_pure_iff _ _).2 rfl :)
      exact of_decide_eq_false e.symm (.inl ⟨_, List.mem_map.2 ⟨_, (st j hj).2, rfl⟩, fair, .inr ⟨many, bad⟩⟩)
    refine ⟨.found no (s.keyAt key), ?_⟩
    simp only [Box.verdict, hno, Option.elim]
    exact walk_map.2 ⟨_, .call _, (decide_eq_true ⟨whole.2.1, whole.2.2.2.1⟩).symm⟩,
  reach _ ok h h0 fun s key O _ _ st ⟨j, hj⟩ _ => by
    obtain ⟨no, hno⟩ := List.mem_iff_getElem?.1 (st j hj).1
    exact ⟨.modQ no (s.sq key j), walk_pure.2 (decide_eq_true ⟨_, hno, hj, rfl⟩).symm⟩⟩⟩⟩
end MoulinUnaided.Whole.Real.Path
