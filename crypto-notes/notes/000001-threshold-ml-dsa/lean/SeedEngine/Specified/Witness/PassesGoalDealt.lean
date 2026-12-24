import SeedEngine.Specified.Witness.PassesGoal
import SeedEngine.Specified.Witness.PassesDealt
import SeedEngine.Specified.Proof.DealerIdeal
/-! # The batch on dealt keys passes in the ideal world of the whole engine -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Common Finset Function Classical Streaming Dealing
open SeedEngine.Setting (Has inTurn)
open Setup.Setting (Serves Look idealWith setName Hidden Quiet front)
open Setup.Proof (Stored.Draws Stored.seen)
open Setup.Proof.Feed (value peer_mk)
open Setup.Proof.Stored (low empty kept_iff)
open Setup.Proof.Promise (next)
open Specified.Proof (Deals.values)
open Proof.Deals (St Lot waited Ready after shownOf Taken joins posts_deal posts_take serve_joins joins_eq)
open SeedEngine.Proof.Honest (inTurn_support)
open scoped ENNReal
variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} (T : Serves E S.short P) {X : E.Profile}
  {I : Intake E} (F : P.Dg → S.short.Fn) {p : E.Plan} {wrap : E.H → ℕ → E.Msg → E.Str} (D : Dealing P) {τ : P.Terms} {run : P.H → P.Id}

section Steps
variable (u : Stored.Draws P) {s : St P} {t : (z : D.Hash) → Option (Hash.Ans D z)} {f : P.Func}

theorem low_wait (m i τ) : low Post.opens (dealtSimulator D) u (.inl (.wait m i τ)) ((s, t), f) =
    .pure ((), (waited m i τ s, t), next (.inl (.start m i τ)) f) := PMF.pure_map ..

theorem low_deal (h : Ready τ run s) : low Post.opens (dealtSimulator D) u (.inl (.deal τ run)) ((s, t), f) =
    (unif (Lot P)).map fun a => (shownOf τ a, (after τ run a s, t), joins run a.1 (P.holders τ \ P.corrupt).toList f) := by
  simp only [Setup.Proof.Stored.low, front, Post.opens, dealtSimulator, posts_deal D _ _ h, serve_map, serve_sample, Functor.map_map,
    bind_map_left, pure_bind, via_bind, via_sample, serve_seq, reports, shownOf, serve_joins, via_pure, serve_pure, _root_.map_bind, map_pure,
    LawfulMonad.bind_assoc]
  exact (PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.pure_map ..))

theorem low_take {m h k} (e : s.2 m = .sent h k) (n : ¬ Taken s h) : low Post.opens (dealtSimulator D) u (.inl (.take m)) ((s, t), f) =
    .pure (True, ((s.1, update s.2 m (.stored h k)), t), next (.inr (.store m (Deals.values D h.name k).1 (Deals.values D h.name k).2)) f) := by
  simp only [Setup.Proof.Stored.low, front, Post.opens, dealtSimulator, posts_take D _ _ e n, serve_pure, pure_bind, reports, update_self, if_true]
  exact PMF.pure_map ..

theorem dealOut_kept (inj : Set.InjOn run ↑(P.holders τ \ P.corrupt)) :
    ∀ r ∈ (lawWith (low Post.opens (dealtSimulator D) u) ((dealOut D τ run).via fun c => .ask (.inl c) .ret)
      (((0, fun _ => .unused), fun _ => none), empty P)).support,
      ∃ a, r.1 = shownOf τ a ∧ ∀ j ∈ P.holders τ \ P.corrupt, r.2.2.kept (run j) = some (⟨j, τ, a.1⟩, Deals.values D a.1 a.2) := by
  intro r hr
  rw [lawWith_via] at hr
  simp only [Setup.Proof.Stored.lawWith_one] at hr
  have frame {γ : Type} {j l} (hj : j ∈ P.holders τ \ P.corrupt) (hl : l ∈ P.holders τ \ P.corrupt) (ne : l ≠ j) (s : P.Id → γ) (v) :
      update s (run j) v (run l) = s (run l) := update_of_ne (fun e => ne (inj hl hj e)) ..
  obtain ⟨⟨_, ⟨s₁, t₁⟩, f₁⟩, h₁, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨⟨i₁, n₁, v₁⟩, b₁⟩ := inTurn_support _
    (fun x : (dealtSimulator D).σ × P.Func => (∀ m h k, x.1.1.2 m ≠ .stored h k) ∧ (∀ m, x.2.name m = none) ∧ ∀ n, x.2.named n = none)
    (fun j x => j ∈ P.holders τ \ P.corrupt → x.1.1.2 (run j) = .unused ∧ x.2.opened (run j) = none)
    (fun j _ x => j ∈ P.holders τ \ P.corrupt → x.1.1.2 (run j) = .waiting j τ ∧ x.2.opened (run j) = some (j, τ))
    (fun j ⟨⟨s, t⟩, f⟩ i a r hr => by
      split_ifs at hr with c
      · rw [lawWith_call, low_wait, PMF.mem_support_pure_iff, waited, if_pos ⟨(a c).1, (mem_sdiff.1 c).2, (mem_sdiff.1 c).1⟩, next,
          if_pos ⟨(a c).2, (mem_sdiff.1 c).2, (mem_sdiff.1 c).1⟩] at hr
        subst hr
        refine ⟨⟨fun m h k => ?_, i.2⟩, fun _ => ⟨update_self _ _ s.2, update_self _ _ f.opened⟩, fun l ne =>
          ⟨fun e hl => ⟨(frame c hl ne ..).trans (e hl).1, (frame c hl ne ..).trans (e hl).2⟩,
            fun _ e hl => ⟨(frame c hl ne ..).trans (e hl).1, (frame c hl ne ..).trans (e hl).2⟩⟩⟩
        by_cases e : m = run j
        · simp [e]
        · simpa [update_of_ne e] using i.1 m h k
      · obtain rfl := mem_lawWith_pure.1 hr
        exact ⟨i, fun k => absurd k c, fun _ _ => ⟨id, fun _ => id⟩⟩)
    ⟨fun _ _ _ e => (by cases e), fun _ => rfl, fun _ => rfl⟩ (fun _ _ => ⟨rfl, rfl⟩) _ h₁
  dsimp only at i₁ n₁ v₁ b₁ hr
  obtain ⟨r₂, h₂, hr⟩ := mem_lawWith_seq.1 hr
  rw [lawWith_call, low_deal D u fun j hj => (b₁ j hj).1] at h₂
  obtain ⟨⟨n, k⟩, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h₂
  rw [joins_eq (τ := τ) (nodup_toList _) (fun j hj => ⟨(b₁ j (mem_toList.1 hj)).2, n₁ _⟩) fun m c => absurd ((n₁ m).symm.trans c) nofun] at hr
  obtain ⟨r₃, h₃, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  obtain ⟨⟨-, o₃, -⟩, b₃⟩ := inTurn_support _
    (fun x : (dealtSimulator D).σ × P.Func => (∀ m h k, x.1.1.2 m = .stored h k → m = run h.party) ∧
      (∀ j ∈ P.holders τ \ P.corrupt, x.2.opened (run j) = some (j, τ) ∧ x.2.name (run j) = some n) ∧
      (x.2.named n).getD (Deals.values D n k) = Deals.values D n k)
    (fun j x => j ∈ P.holders τ \ P.corrupt → x.1.1.2 (run j) = .sent ⟨j, τ, n⟩ k)
    (fun j _ x => j ∈ P.holders τ \ P.corrupt → x.2.stored (run j) ∧ x.2.named n = some (Deals.values D n k))
    (fun j ⟨⟨s, t⟩, f⟩ i a r hr => by
      split_ifs at hr with c
      · have no : ¬ Taken s ⟨j, τ, n⟩ := fun ⟨m', h', k', e, e', _⟩ => by
          have := a c
          rw [i.1 _ _ _ e, e'] at e
          cases e.symm.trans this
        obtain ⟨o, g⟩ := i.2.1 j c
        rw [lawWith_call, low_take D u (a c) no, PMF.mem_support_pure_iff] at hr
        dsimp only at o g
        simp only [next, o, g, if_pos (show ∀ l ∈ P.holders τ, l ∉ P.corrupt → ∃ m', f.opened m' = some (l, τ) ∧ f.name m' = some n from
          fun l a b => ⟨run l, i.2.1 l (mem_sdiff.2 ⟨a, b⟩)⟩)] at hr
        subst hr
        have v : update f.named n (some ((f.named n).getD (Deals.values D n k))) n = some (Deals.values D n k) :=
          (update_self ..).trans (congrArg some i.2.2)
        refine ⟨⟨fun m h k' => ?_, i.2.1, congrArg (Option.getD · _) v⟩, fun _ => ⟨(update_self _ True f.stored).ge trivial, v⟩, fun l ne =>
          ⟨fun e hl => (frame c hl ne ..).trans (e hl), fun _ e hl => ⟨(frame c hl ne f.stored True).ge (e hl).1, v⟩⟩⟩
        by_cases e : m = run j
        · subst e
          intro e
          obtain ⟨rfl, -⟩ := Taker.stored.inj ((update_self _ _ s.2).symm.trans e)
          rfl
        · simpa [update_of_ne e] using i.1 m h k'
      · obtain rfl := mem_lawWith_pure.1 hr
        exact ⟨i, fun k => absurd k c, fun _ _ => ⟨id, fun _ => id⟩⟩)
    ⟨fun m h k e => by
      dsimp only [after] at e
      split_ifs at e
      exact absurd e (i₁ _ _ _), fun j hj => ⟨(b₁ j hj).2, if_pos ⟨j, mem_toList.2 hj, rfl⟩⟩, congrArg (Option.getD · _) (v₁ n)⟩
    (fun j hj => by
      have : ∃ l ∈ P.holders τ \ P.corrupt, run l = run j := ⟨j, hj, rfl⟩
      simp only [after, dif_pos this, inj this.choose_spec.1 hj this.choose_spec.2]) _ h₃
  exact ⟨(n, k), rfl, fun j hj => kept_iff.2 ⟨(o₃ j hj).1, (o₃ j hj).2, (b₃ j hj).2, (b₃ j hj).1⟩⟩
end Steps

/-- Under the simulator of the dealer all honest holders store, and corrupt holders read what the deal shows. -/
theorem dealt_settles (fit : T.fits τ) (inj : Set.InjOn run ↑(P.holders τ \ P.corrupt)) :
    Settles T F Post.opens (dealtSimulator D) (shownAnswers T F D) (fun j => run (T.same j)) (dealOut D τ run) := fun s hs u r hr => by
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hs
  obtain ⟨⟨n, k⟩, e, st⟩ := dealOut_kept D u inj r hr
  have mem (j) : T.same j ∈ P.holders τ := T.all τ fit ▸ mem_map_of_mem _ (mem_univ j)
  have st' (j) (hj : j ∉ E.corrupt) := st _ (mem_sdiff.2 ⟨mem j, fun c => hj ((T.corrupt j).1 c)⟩)
  have set (j U) (hj : Has j (setName U)) : T.same j ∈ P.members τ (T.set U) := by
    rw [T.has τ fit]; exact mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, hj⟩)
  refine ⟨n, τ, _, fit, st', fun u i hi j hj w a b => ?_⟩
  have bad := (T.corrupt i).2 hi
  have open' (U) (a : Has i (setName U)) : ¬ Hidden τ (T.set U) := fun c => c _ (set i U a) bad
  rw [e]
  unfold shownAnswers dealtAnswers value shownOf
  generalize hk : S.short.keyOf (.inl w) = c
  rw [show w.key = c from hk] at a b
  rcases c with U | c | U
  · simp only [Option.elim, hk, if_pos (show Shown τ (.inr _) from open' (.inl U) a), Option.getD_some, Stored.seen, st' j hj,
      Option.map_some, if_pos (set j (.inl U) b), if_neg (open' (.inl U) a), Deals.values]
  · have ne : j ≠ i := fun e => hj (e ▸ hi)
    obtain rfl : c = s(j, i) := (Sym2.mem_and_mem_iff ne).1 ⟨b.1, a.1⟩
    have : Shown τ (.inl s(T.same j, T.same i)) := ⟨fun c => ne (T.same.injective (Sym2.mk_isDiag_iff.1 c)), fun l hl => by
      rcases Sym2.mem_iff.1 hl with rfl | rfl <;> exact mem _, fun c => c _ (Sym2.mem_mk_right ..) bad⟩
    simp only [Option.elim, hk, Sym2.map_mk, Option.getD_some, peer_mk, Stored.seen, st' j hj, Option.bind_some,
      if_pos (mem_erase.2 ⟨T.same.injective.ne ne.symm, mem i⟩), if_pos bad, Option.map_some, Deals.values]
    exact congrArg (fun κ => T.answer (.inl w) (D.F (Option.getD κ 0) ((n, s(T.same j, T.same i)), T.label (.inl w)))) (if_pos this)
  · simp only [Option.elim, hk, dif_pos a.2, if_pos (show Shown τ (.inr _) from open' (.inr ⟨U, a.2⟩) a), Option.getD_some, Stored.seen,
      st' j hj, Option.map_some, if_pos (set j (.inr ⟨U, a.2⟩) b), if_neg (open' (.inr ⟨U, a.2⟩) a), Deals.values]

/-- **The batch on dealt keys passes in the ideal world of the whole engine.** Take the premises of the claims and any functions under the keys.
Corrupt targets run honest code on the keys that the deal shows. The run passes on the ideal step with the simulator of the dealer but for `δ`, and with the
functionality of the engine in place of the parties but for `δ` and the price. -/
theorem dealt_goal {M : E.Program → E.Matching} {C} {s : Sizes} (h : Premises S X M C s) (hC : ∀ U ∈ C, E.corrupt ⊆ U.1) (fits : p.Fits X)
    (no : ∀ t a, ¬ p.Refused t a) (hw : Wraps p wrap I) (fit : T.fits τ) (inj : Set.InjOn run ↑(P.holders τ \ P.corrupt)) (z) {δ : ℝ}
    (pos : 0 ≤ δ) (small : p.calls * (p.prog.nodeChance + .ofReal s.η) ≤ .ofReal δ) :
    let A := Done p <$> dealtRun T X F p wrap D τ run z
    1 - δ ≤ (idealWith Post.opens (dealtSimulator D)).Pr (above T X I F A) ∧
    ∀ N n m, Counted A N n m → 1 - δ - price Y X s N n m ≤ goal T X I F Post.opens (dealtSimulator D) C M A :=
  ⟨step_passes h.setting (h.profile.good _ _ (fits.parse p.salt fun _ _ => rfl)).1 fits no hw h.suffices' (dealt_settles T F D fit inj) pos small,
    fun _ _ _ => goal_ge h hC fits no hw (dealt_settles T F D fit inj) pos small⟩

end SeedEngine.Specified.Witness
