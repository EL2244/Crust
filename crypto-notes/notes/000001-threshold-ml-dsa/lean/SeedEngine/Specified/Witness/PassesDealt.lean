import SeedEngine.Specified.Witness.PassesAbove
/-! # An honest batch passes on keys from a dealer -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Common Finset Function Classical Streaming Dealing
open SeedEngine.Setting (Has inTurn)
open Setup.Setting (Serves Look peer setName Hidden Quiet)
open Setup.Proof.Feed (value)
open SeedEngine.Proof.Honest (inTurn_support)
open scoped ENNReal
variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} (T : Serves E S.short P) {X : E.Profile}
  {I : Intake E} (F : P.Dg → S.short.Fn) {p : E.Plan} {wrap : E.H → ℕ → E.Msg → E.Str} (D : Dealing P) (τ : P.Terms) (run : P.H → P.Id)

/-- All honest holders wait on the terms, the dealer deals, and all honest holders take their keys. -/
def dealOut : Prog D.Post Post.Ans (Option (P.Dg × (Dealt P → Option P.K))) := do
  let _ ← inTurn fun j => if j ∈ P.holders τ \ P.corrupt then call (R := Post.Ans) (.wait (run j) j τ) else pure ()
  let a ← call (R := Post.Ans) (.deal τ run)
  let _ ← inTurn fun j => if j ∈ P.holders τ \ P.corrupt then call (R := Post.Ans) (.take (run j)) else pure True
  pure a

/-- The answers under the dealt keys `k` of the name `n`. -/
def dealtAnswers (n : P.Dg) (k : Dealt P → P.K) : S.short.Streams := fun l =>
  match S.short.keyOf l with
  | .inl U => F n (T.key (k (.inr (T.set (.inl U))))) l
  | .inr (.inr U) => if h : U ∈ E.family then F n (T.key (k (.inr (T.set (.inr ⟨U, h⟩))))) l else Classical.arbitrary _
  | .inr (.inl a) => T.answer l (D.F (k (.inl (a.map T.same))) ((n, a.map T.same), T.label l))

/-- What the corrupt holders read: the answers under the keys that the deal shows. -/
def shownAnswers (a : Option (P.Dg × (Dealt P → Option P.K))) : S.short.Streams :=
  a.elim (Classical.arbitrary _) fun a => dealtAnswers T F D a.1 fun y => (a.2 y).getD 0

variable (X p wrap) in
/-- The whole run: the deal, the admissions and the honest batch. -/
def dealtRun (z : E.H → P.Dg → Y.Beside) : Joint S P D.Post Post.Ans (Outcome E) :=
  jointRun X p wrap (dealOut D τ run) (shownAnswers T F D) (fun j => run (T.same j)) z

section Host
variable {Q σ : Type} {R : Q → Type} (h : (c : Q) → σ → PMF (R c × σ)) (make : ℕ → P.Terms → Prog Q R (P.Dg × (Dealt P → P.K)))
  (hash : (z : D.Hash) → Prog Q R (Hash.Ans D z))

/-- The dealer and the holders over a host for their calls. -/
def dealer : (c : D.Post ⊕ P.Look) → (ℕ × (P.Id → Taker P)) × σ → PMF (Two Post.Ans Look.Ans c × (ℕ × (P.Id → Taker P)) × σ) :=
  under h fun
    | .inl c, s => posts D make hash c s
    | .inr c, s => pure (shows D s.2 c, s)

variable {τ run}
theorem dealOut_stores (inj : Set.InjOn run ↑(P.holders τ \ P.corrupt)) (u : σ) :
    ∀ r ∈ (lawWith (dealer D h make hash) ((dealOut D τ run).via fun c => .ask (.inl c) .ret) ((0, fun _ => .unused), u)).support,
      ∃ n k, r.1 = some (n, fun y => if Shown τ y then some (k y) else none) ∧
        ∀ j ∈ P.holders τ \ P.corrupt, r.2.1.2 (run j) = .stored ⟨j, τ, n⟩ k := by
  intro r hr
  rw [lawWith_via] at hr
  simp only [Setup.Proof.Stored.lawWith_one] at hr
  have frame {j l} (hj : j ∈ P.holders τ \ P.corrupt) (hl : l ∈ P.holders τ \ P.corrupt) (ne : l ≠ j) (s : P.Id → Taker P) (v) :
      update s (run j) v (run l) = s (run l) := update_of_ne (fun e => ne (inj hl hj e)) ..
  obtain ⟨r₁, h₁, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨i₁, b₁⟩ := inTurn_support _ (fun s : (ℕ × (P.Id → Taker P)) × σ => ∀ m h k, s.1.2 m ≠ .stored h k)
    (fun j s => j ∈ P.holders τ \ P.corrupt → s.1.2 (run j) = .unused) (fun j _ s => j ∈ P.holders τ \ P.corrupt → s.1.2 (run j) = .waiting j τ)
    (fun j s i a r hr => by
      split_ifs at hr with c
      · rw [lawWith_call] at hr
        simp only [dealer, under, posts, if_pos (⟨a c, (mem_sdiff.1 c).2, (mem_sdiff.1 c).1⟩ : _ ∧ _ ∧ _), lawWith_pure, PMF.pure_map,
          PMF.mem_support_pure_iff] at hr
        subst hr
        refine ⟨fun m h k => ?_, fun _ => update_self _ _ s.1.2, fun l ne => ⟨fun e hl => (frame c hl ne ..).trans (e hl),
          fun _ e hl => (frame c hl ne ..).trans (e hl)⟩⟩
        by_cases e : m = run j
        · simp [e]
        · simpa [update_of_ne e] using i m h k
      · obtain rfl := mem_lawWith_pure.1 hr
        exact ⟨i, fun k => absurd k c, fun _ _ => ⟨id, fun _ => id⟩⟩) (fun _ _ _ e => by cases e) (fun _ _ => rfl) r₁ h₁
  obtain ⟨r₂, h₂, hr⟩ := mem_lawWith_seq.1 hr
  rw [lawWith_call] at h₂
  simp only [dealer, under, posts, if_pos b₁, lawWith_map, PMF.map_comp, PMF.mem_support_map_iff] at h₂
  obtain ⟨⟨⟨n, k⟩, u'⟩, -, rfl⟩ := h₂
  obtain ⟨r₃, h₃, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  refine ⟨n, k, rfl, ?_⟩
  refine (inTurn_support _
    (fun s : (ℕ × (P.Id → Taker P)) × σ => ∀ m h k, s.1.2 m = .stored h k → m = run h.party)
    (fun j s => j ∈ P.holders τ \ P.corrupt → s.1.2 (run j) = .sent ⟨j, τ, n⟩ k)
    (fun j _ s => j ∈ P.holders τ \ P.corrupt → s.1.2 (run j) = .stored ⟨j, τ, n⟩ k)
    (fun j s i a r hr => ?_) (fun m h k e => ?_) (fun j hj => ?_) r₃ h₃).2
  · split_ifs at hr with c
    · rw [lawWith_call] at hr
      have no : ¬ ∃ m' h' k', s.1.2 m' = .stored h' k' ∧ h'.party = j ∧ h'.name = n := fun ⟨m', h', k', e, e', _⟩ => by
        rw [i _ _ _ e, e', a c] at e; cases e
      simp only [dealer, under, posts, a c, if_neg no, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hr
      subst hr
      refine ⟨fun m h k' => ?_, fun _ => update_self _ _ s.1.2, fun l ne => ⟨fun e hl => (frame c hl ne ..).trans (e hl),
        fun _ e hl => (frame c hl ne ..).trans (e hl)⟩⟩
      by_cases e : m = run j
      · subst e
        intro e
        obtain ⟨rfl, -⟩ := Taker.stored.inj ((update_self _ _ s.1.2).symm.trans e)
        rfl
      · simpa [update_of_ne e] using i m h k'
    · obtain rfl := mem_lawWith_pure.1 hr
      exact ⟨i, fun k => absurd k c, fun _ _ => ⟨id, fun _ => id⟩⟩
  · simp only [comp] at e
    split_ifs at e
    exact absurd e (i₁ _ _ _)
  · have : ∃ l ∈ P.holders τ \ P.corrupt, run l = run j := ⟨j, hj, rfl⟩
    simp only [comp, dif_pos this, inj this.choose_spec.1 hj this.choose_spec.2]

theorem dealt_stored (fit : T.fits τ) (inj : Set.InjOn run ↑(P.holders τ \ P.corrupt)) (u : σ) :
    ∀ r ∈ (lawWith (dealer D h make hash) ((dealOut D τ run).via fun c => .ask (.inl c) .ret) ((0, fun _ => .unused), u)).support,
      Stored T F (shownAnswers T F D) (fun j => run (T.same j)) (dealer D h make hash) r.1 r.2 := fun r hr => by
  obtain ⟨n, k, e, st⟩ := dealOut_stores D h make hash inj u r hr
  have mem (j) : T.same j ∈ P.holders τ := T.all τ fit ▸ mem_map_of_mem _ (mem_univ j)
  have st' (j) (hj : j ∉ E.corrupt) := st _ (mem_sdiff.2 ⟨mem j, fun c => hj ((T.corrupt j).1 c)⟩)
  have set (j U) (hj : Has j (setName U)) : T.same j ∈ P.members τ (T.set U) := by
    rw [T.has τ fit]; exact mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, hj⟩)
  refine ⟨shows D r.2.1.2, n, dealtAnswers T F D n k, fun c => PMF.pure_map .., fun j hj => ⟨_, by simp only [shows, st' j hj]; rfl, rfl, fit, rfl⟩,
    fun j hj w has => ?_, fun j hj w has => ?_⟩
  · unfold value dealtAnswers
    generalize hk : S.short.keyOf (.inl w) = a
    rw [show w.key = a from hk] at has
    rcases a with U | a | U
    · simp only [shows, st' j hj, Option.elim, if_pos (set j (.inl U) has), Option.getD_some]
    · obtain ⟨l, rfl⟩ := Sym2.mem_iff_exists.1 has.1
      have ne : l ≠ j := fun e => has.2 (by simp [e])
      dsimp only
      rw [Setup.Proof.Feed.peer_mk]
      simp only [shows, st' j hj, if_pos (mem_erase.2 ⟨T.same.injective.ne ne, mem l⟩), Option.map_some,
        Option.getD_some, Sym2.map_mk]
    · simp only [dif_pos has.2, shows, st' j hj, Option.elim, if_pos (set j (.inr ⟨U, has.2⟩) has), Option.getD_some]
  · have bad := (T.corrupt j).2 hj
    rw [e]
    unfold shownAnswers dealtAnswers
    generalize hk : S.short.keyOf (.inl w) = a
    rw [show w.key = a from hk] at has
    rcases a with U | a | U
    · simp only [Option.elim, hk, if_pos (show Shown τ (.inr _) from fun c => c _ (set j (.inl U) has) bad), Option.getD_some]
    · have : Shown τ (.inl (a.map T.same)) := ⟨fun c => has.2 ((Sym2.isDiag_map T.same.injective).1 c), fun l hl => by
        obtain ⟨l, -, rfl⟩ := Sym2.mem_map.1 hl; exact mem l, fun c => c _ (Sym2.mem_map.2 ⟨j, has.1, rfl⟩) bad⟩
      simp only [Option.elim, hk, if_pos this, Option.getD_some]
    · simp only [Option.elim, hk, dif_pos has.2, if_pos (show Shown τ (.inr _) from fun c => c _ (set j (.inr ⟨U, has.2⟩) has) bad),
        Option.getD_some]
end Host

variable {τ run} in
/-- **An honest batch passes in the specified engine on keys from a dealer.** Take any functions under the keys. The dealer hashes fresh bytes, all
honest holders take their keys and admit their runs, and corrupt targets run honest code on the keys that the deal shows. -/
theorem dealt_passes {N : E.Matching} (ok : E.Ok) (good : p.prog.Good N X) (fits : p.Fits X) (no : ∀ t a, ¬ p.Refused t a)
    (hw : Wraps p wrap I) {η : ℝ} (hη : Suffices X η) (fit : T.fits τ) (inj : Set.InjOn run ↑(P.holders τ \ P.corrupt)) (z) {δ : ℝ}
    (pos : 0 ≤ δ) (small : p.calls * (p.prog.nodeChance + .ofReal η) ≤ .ofReal δ) :
    1 - δ ≤ dealtFresh D (above T X I F (Done p <$> dealtRun T X F p wrap D τ run z)) := by
  rw [dealtFresh, ← sub_sub_cancel 1 (Env.Pr _ _), ← Env.pr_not]
  refine sub_le_sub_left (Env.pr_le_ofReal _ pos (le_trans ?_ small)) _
  rw [Env.law_true]
  refine (mean_pure ..).trans_le ?_
  show mean (lawWith (ro (Hash.law D)) _ fun _ => none) (fun r : Prop × Tab (Hash.Ans D) => ind r.1) ≤ _
  rw [mean_lawWith_map, dealing, mean_lawWith_map, mean_lawWith_serve, above_map, mean_lawWith_map]
  exact above_passes T F ok good fits no hw hη (dealt_stored T F D _ _ _ fit inj _)

omit [E.Chosen] in
theorem dealOut_calls {o : D.Post → Bool} {n : ℕ} (h₁ : ∀ m i τ, o (.wait m i τ) = false) (h₂ : ∀ m, o (.take m) = false)
    (h₃ : (o (.deal τ run)).toNat ≤ n) : (dealOut D τ run).Calls o n :=
  .bind_le (a := 0) (.map (.mono (.each (a := 0) fun _ => .ite (.call_zero (h₁ ..) _) trivial) (mul_zero _).le)) (fun _ =>
    .bind (b := 0) ((Prog.Calls.call _).mono h₃) fun _ => .bind (a := 0) (b := 0)
      (.map (.mono (.each (a := 0) fun _ => .ite (.call_zero (h₂ _) _) trivial) (mul_zero _).le)) fun _ => trivial) (by omega)

/-- The run makes one deal and does not call the hashes of the dealer. -/
theorem dealtRun_calls (hP : p.prog.Shape X) (z) :
    (dealtRun T X F p wrap D τ run z).Calls (fun | .inl (.inl c) => c.deals | _ => false) 1 ∧
    (dealtRun T X F p wrap D τ run z).Calls (fun | .inl (.inl c) => c.hashes | _ => false) 0 := by
  have one {o : D.Post → Bool} {n} (h : (dealOut D τ run).Calls o n) :
      (dealtRun T X F p wrap D τ run z).Calls (fun | .inl (.inl c) => o c | _ => false) n :=
    (jointRun_count (a₀ := 1 * n) (a := 0) (b := 0) (m := 0) hP (.via (fun c => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) h)
      (fun _ _ => rfl) (fun _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (.inl rfl)).mono (by simp)
  exact ⟨one (dealOut_calls D τ run (fun _ _ _ => rfl) (fun _ => rfl) le_rfl), one (dealOut_calls D τ run (fun _ _ _ => rfl) (fun _ => rfl) le_rfl)⟩

end SeedEngine.Specified.Witness
