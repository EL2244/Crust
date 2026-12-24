import RangeKeys.Proof.HashedRoot
import RangeKeys.Proof.FullRootQuantum
import RangeKeys.Proof.HashedLazy
/-! # The reductions under a root, with digests as names, as quantum programs -/
noncomputable section
namespace RangeKeys.HashedRoot
open Common Common.Hop NilasRoot RangeKeys.Lists RangeKeys.Hashed Classical Finset Function
variable {G : Setting} {B : Hashed.Book G} {X : Full.Dealing G} {Q I' α' T : Type} {R : Q → Type} {E : Fin G.f ↪ Party G} {w : ℕ}

/-- The routine of `translate`. -/
def tAns (_ : Unit) (x : (Opens B X).Z ⊕ (leaf B X).Q) : Prog (Hashed.Move B X ⊕ Empty) (Two Hashed.Move.Reply Nothing)
    (Two (Opens B X).V (leaf B X).R x) := .ask (.inl (moveOf x)) fun r => .ret (replyOf x r)
theorem translate_relays : Compose.Relays (translate B X) Sum.isLeft Hashed.Move.isHash (fun _ => ()) tAns [] (fun _ => True) 0 1 where
  reads := ⟨fun _ _ _ => rfl, fun _ x k hx => ⟨(congrFun hash_moveOf x).trans hx, le_max_left .., fun _ => trivial⟩⟩
  calls := ⟨fun _ => trivial, fun x _ hx _ => ⟨by
      have : (moveOf x).isHash = false := (congrFun hash_moveOf x).trans (by simpa using hx)
      show Bool.toNat (Hashed.Move.isHash (moveOf x)) ≤ 0
      rw [this]; rfl, fun _ => trivial⟩, fun _ _ _ => trivial⟩
  sends := ⟨fun _ => trivial, fun x _ _ _ => ⟨Bool.toNat_le _, fun _ => trivial⟩, fun _ _ _ => trivial⟩
  uniform := ⟨fun e => e.elim, fun e => e.elim⟩
  passing := by
    rintro _ ((x | (z | z) | z) | x) hx
    iterate 4 exact .inr ⟨.inl _, rfl, rfl, rfl⟩
    exact nomatch hx
  covers y hy := by
    cases y with
    | hash x => exact ⟨.inl (.inl x), rfl, rfl⟩
    | commit e op => exact ⟨.inl (.inr (.inl (.inl (e, op)))), rfl, rfl⟩
    | draw e σ => exact ⟨.inl (.inr (.inl (.inr (e, σ)))), rfl, rfl⟩
    | name x => exact ⟨.inl (.inr (.inr x)), rfl, rfl⟩
    | _ => cases hy
theorem small_join {Z₀ root holds} {kinds₀ : List Type} (u : Uniform Z₀.ν kinds₀) :
    Hop.Small Sum.isLeft (Two (under B X Z₀ root holds).all.V (under B X Z₀ root holds).game.R) := by
  obtain ⟨M₀, s₀⟩ := Widen.small_of_uniform u
  refine ⟨Fintype.card Out + Fintype.card (Dig × Cover (bare G)) + Fintype.card (X.Bits × Op) + Fintype.card Dig + M₀, ?_⟩
  rintro ((z | z | (z | z) | z) | x) hx
  · exact FullRoot.small_fin (β := Out) (by omega)
  · obtain ⟨e⟩ := s₀ z rfl
    exact ⟨e.trans (Fin.castLEEmb (by omega))⟩
  · exact FullRoot.small_fin (β := Dig × Cover (bare G)) (by omega)
  · exact FullRoot.small_fin (β := X.Bits × Op) (by omega)
  · exact FullRoot.small_fin (β := Dig) (by omega)
  · exact nomatch hx
theorem runs_of [Nonempty α'] (hB : B.Fit E w) {Z₀ root holds} {kinds₀ : List Type} {w₀ : ℕ} (u : Uniform Z₀.ν kinds₀)
    (hr : root.toChallenger.Works false (fun z => true || z.isLeft) w₀) {o' : Q → Bool}
    (L : Layer _ (Hashed.Move.Reply (B := B) (X := X)) (Hashed.Forgery B) I' R α') {S : Hashed.Adversary B X → I' → Prog Q R α'}
    {data : L.σ → T} {fits ans kinds k n s} (e : ∀ ℬ, S ℬ = L.run ℬ)
    (h : Compose.Ready L Hashed.Move.isHash o' data fits ans kinds k n s) :
    Runs Z₀ root holds o' S fits ans (kinds₀ ++ kinds) k ((w₀ + G.D * w + 1) * k + 4 * n) s := by
  obtain ⟨J, f, hh⟩ := hr
  simp only [within_iff] at f hh
  let Y := under B X Z₀ root holds
  have ha (i x c m) : Ends false (fun _ => true) (approves (Y := Y) i x c m) (G.D * w + 1) fun _ => True := by
    unfold approves; split_ifs
    · refine Ends.bind (b := 0) (ends_of_all ?_ (NilasRoot.leaves_true _)).weak ?_
      · exact Prog.Calls.bind_le (a := 1) (b := G.D * w) (Prog.Calls.call_one _) (fun _ =>
          .bind (b := 0) (calls_onH' (.each fun _ => hB.base.calls.2.2 ..)) fun _ => .pure _ 0) (by omega)
      · rintro (_ | f) - <;> trivial
    · trivial
  have r := ((FullRoot.toLeaf_relays (Y := Y) (fun o _ => o.2) u ha f hh).comp (translate_relays.comp h)).mono
    (w' := (w₀ + G.D * w + 1) * k + 4 * n) (le_of_eq (by ring))
  refine ⟨_, _, _, _, _, _, _, fun t : (toLeaf Y Prod.fst fun o _ => o.2).σ × Unit × T => t.2.2, _, ?_, Eq.subst (motive := fun S => Hop.Reduction _ _ _ S _ _ _ _ _ _ _)
    (funext fun A => (Hop.composes ..).trans ((Hop.composes ..).trans ((congrArg _ (translate_run _)).trans (e _).symm)))
    (r.reduction (small_join u))⟩
  have twice {β : Type} (p : Prog (Q ⊕ L.Z) (Two R L.V) β) :
      (right (V₀ := Z₀.V) ((right (V₀ := Nothing) p).bind .ret)).bind .ret = right (right p) :=
    (bind_pure (m := Prog _ _) _).trans (congrArg _ (bind_pure (m := Prog _ _) _))
  rintro t (z | z | (z | z) | z)
  exacts [twice _, rfl, twice _, twice _, twice _]
theorem after_of (c : Cut G) {Z' : Type} {V : Z' → Type} [Nonempty α'] (hB : B.Fit E w) {Z₀ root holds} {kinds₀ : List Type} {w₀ : ℕ}
    (u : Uniform Z₀.ν kinds₀) (hr : root.toChallenger.Works false (fun z => true || z.isLeft) w₀)
    {S : RangeKeys.Adversary (bare (bare G)) → I' → Prog Bytes (fun _ => Out) α'} {fits : T → Prop}
    {ans : T → (x : RangeKeys.Move (bare (bare G))) → Prog (Bytes ⊕ Z') (Two (fun _ => Out) V) x.Reply} {k n s}
    (p : Solver.Prepared (fun _ => true) S fits ans k n s) (hk : k ≤ 2) :
    RunsAfter (B := B) (X := X) c E Z₀ root holds kinds₀ w w₀ S fits ans k n := by
  obtain ⟨σ, ν, first, host, last, data, rfl, p⟩ := p
  have r := (Full.relays (G := bare (bare G)) (X := bareDealing (bareDealing X)) E).comp p
  rw [show 0 * k + (1 + 1) * n = 2 * n by omega] at r
  exact runs_of hB u hr _ (Lazy.run_after c _) (Lazy.ready_under (j := 3) (Lazy.layer_reads c E) (by omega) (by decide)
    (Lazy.layer_calls c hB) (Lazy.layer_sends c hB) (Lazy.layer_uniform c E) r)
theorem solvers : Solvers := by
  intro G B X c E w Z₀ root holds kinds₀ w₀ h u hr W σ0 U m G'
  have b := bare_fit (pool_fit h fun _ => ∅).base
  refine ⟨fun _ j => ?_, after_of c h u hr (Solver.prepared_msis b m) one_le_two,
    fun j => ⟨after_of c h u hr (rank_key b W m j) le_rfl, after_of c h u hr (rank_sis b W m j) le_rfl,
      after_of c h u hr (Tight.many_key b W σ0 U m j) le_rfl⟩,
    after_of c h u hr (Tight.many_sis b W U m) le_rfl⟩
  have := runs_of (holds := holds) h u hr _ (fun ℬ => (toEuf_wrap ℬ j).trans (Solver.inward_run _ _ ℬ).symm) (Hashed.ready_euf h j)
  rwa [mul_one] at this
theorem rootForger : RootForger := by
  intro G B X E w Z₀ root holds kinds₀ w₀ fit enc nd u hw J L _
  obtain ⟨-, costs, -⟩ := underRoot G B X E w Z₀ root holds fit enc nd
  refine (NilasRoot.reductions J _ Prod.fst (fun o _ => o.2) w₀ _ _ _ ⟨?_, ?_⟩ (costs false true w₀ hw)).1
  · rintro (z | z | (z | z) | z)
    exacts [⟨inferInstanceAs (Fintype Out), inferInstanceAs (Nonempty Out), rfl⟩, u.1 z,
      ⟨inferInstanceAs (Fintype (Dig × Cover (bare G))), inferInstanceAs (Nonempty (Dig × Cover (bare G))), rfl⟩,
      ⟨inferInstanceAs (Fintype (X.Bits × Op)), inferInstanceAs (Nonempty (X.Bits × Op)), rfl⟩,
      ⟨inferInstanceAs (Fintype Dig), inferInstanceAs (Nonempty Dig), rfl⟩]
  · rintro (z | z | (z | z) | z)
    exacts [List.mem_cons_self, .tail _ (.tail _ (.tail _ (.tail _ (u.2 z)))), .tail _ List.mem_cons_self,
      .tail _ (.tail _ List.mem_cons_self), .tail _ (.tail _ (.tail _ List.mem_cons_self))]
end RangeKeys.HashedRoot
