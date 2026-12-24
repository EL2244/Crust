import Common.Threshold.Statement.Schnorr
import Common.Threshold.Proof.Excuse
import Common.Threshold.Proof.Serve
import Common.Tools.Law
/-! # Proofs that Schnorr signatures lose under faults of machines -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function Common

section Play
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S)

/-- A program each of whose results is true has chance 1 in every environment. -/
theorem pr_one (E : Env O RO) (p : Prog O RO Prop) (h : Leaves (fun v => v) p) : E.Pr p = 1 := by
  have : E.law p True = 1 := by
    rw [PMF.apply_eq_one_iff]
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨?_, fun v hv => ?_⟩
    · obtain ⟨v, hv⟩ := (E.law p).support_nonempty
      have hv' := hv
      simp only [Env.law, PMF.mem_support_bind_iff, PMF.support_map] at hv
      obtain ⟨s, _, r, hr, e⟩ := hv
      rwa [← e, eq_true (lawWith_leaves h s r hr)] at hv'
    · simp only [Env.law, PMF.mem_support_bind_iff, PMF.support_map] at hv
      obtain ⟨s, _, r, hr, e⟩ := hv
      rw [← e]; exact eq_true (lawWith_leaves h s r hr)
  simp [Env.Pr, this]

/-- What makes a forgery count: it verifies, its key was born with a committee within the bound, no key began to move,
and no party was asked to sign its message. -/
def Counts (r : Forgery τ × Config S) : Prop :=
  Leaves (fun v => v) (S.verify r.2.log.pub r.1.origin.key r.1.msg r.1.sig) ∧ r.2.log.Born r.1.origin ∧
  M.Fit r.2.log r.1.origin ∧ (∀ i run h new aux, ¬ r.2.log.Started i run (.reshare h new aux)) ∧
  ∀ i run q, r.2.log.Started i run (.sign q) → q.msg ≠ r.1.msg

theorem breaks_of (hM : ∀ c B, M.tolerates c B → #B < c.T) (E : Env O RO) (C : Finset τ.Id) (A : Adversary S (Forgery τ))
    (h : Leaves (Counts M) (M.play C A)) : Breaks M E C A := by
  have win : ∀ (level : Fin 5) (did : Log S → τ.Card → Request τ → Prop) (x : Bool), (∀ w c r, did w c r → w.Approved c r) →
      M.adv E C (M.forged level fun w => M.New w (did w) x level) A = 1 := by
    intro level did x hd
    refine pr_one E _ (leaves_bind _ _ (leaves_mono _ h fun ⟨f, g⟩ ⟨hv, hb, hfit, hw, hs⟩ => ?_))
    have hA := fun s => not_agreed_of_fit M g.log hM hfit (fun i run new aux => hw i run _ new aux) s
    refine leaves_bind _ _ (leaves_bind _ _ (leaves_mono _ hv fun v hv => ?_))
    exact ⟨⟨hv, protects_of M _ hb hfit (hA _)⟩, new_of M _ hM hfit (hA _)
      (fun c r _ hm d => by obtain ⟨i, -, run, hr⟩ := hd _ c r d; exact hs i run r hr hm) x⟩
  exact fun level => ⟨win level (fun w => w.Approved) false fun _ _ _ d => d,
    win level (fun w => w.Answered) true fun w _ _ d => Log.Answered.approved w d⟩

theorem static_below (f : Committee τ → ℕ) (c : Committee τ) (B : Finset τ.Card) (h : (Model.static (S := S) f).tolerates c B) :
    #B < c.T := h.1
theorem adaptive_below (f : Committee τ → ℕ) (c : Committee τ) (B : Finset τ.Card)
    (h : (Model.adaptive (S := S) f).tolerates c B) : #B < c.T := h.1
/-- If no machine is corrupt and each card belongs to a machine, a committee of positive threshold is within the bound. -/
theorem fit_of_clean (f : Committee τ → ℕ) (w : Log S) (h : Holding τ) (hT : 0 < h.com.T)
    (carried : ∀ c, ∃ i, S.card w.pub i = c) (clean : ∀ i, ¬ w.Corrupt i) : (Model.static (S := S) f).Fit w h := by
  show #(Finset.filter _ _) < _ ∧ #(Finset.filter _ _) ≤ _
  rw [Finset.filter_false_of_mem fun c _ => not_not_intro
    (show (Model.static (S := S) f).Honest w h c from ⟨(carried c).imp fun _ e => ⟨e, trivial⟩, fun ⟨i, _, d, _⟩ => clean i d⟩)]
  simpa using hT
/-- With a set-up that draws one value and calls nothing, the game meets what it meets from each first configuration. -/
theorem leaves_play {P : α × Config S → Prop} {β : Type} (A : Adversary S α) (d : PMF β)
    (j : β → τ.Pub × (τ.Id → S.State) × S.Shared) (hs : S.setup = j <$> sample d)
    (h : ∀ k, Leaves P ((A ((j k).1, fun _ => none)).serve M.answer ⟨⟨(j k).1, []⟩, (j k).2.1, (j k).2.2⟩)) :
    Leaves P (M.play ∅ A) := by
  unfold Model.play
  rw [hs]
  intro k
  have := h k
  simp only [Finset.toList_empty, List.map_nil, Finset.notMem_empty, if_false]
  exact this

theorem upd_self {β : Type} (st : τ.Id → β) (i : τ.Id) (v : β) : update st i v i = v := update_self _ _ _
theorem upd_ne {β : Type} (st : τ.Id → β) {i j : τ.Id} (h : j ≠ i) (v : β) : update st i v j = st j := update_of_ne h _ _
/-- After a step that the game lets run and whose result its coins fix, the game goes on from the new configuration. -/
theorem leaves_step {P : α × Config S → Prop} (pub : τ.Pub) (ev : List (Event S)) (st : τ.Id → S.State) (z : S.Shared)
    (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S.In) (k : Option (S.Out × List (Note τ)) → Prog (Move S) Move.Reply α)
    (hi : .corrupt i ∉ ev) (ha : M.allows ⟨pub, ev⟩ i run x) (hx : x.isLeft → ∀ t o n, .step i run (.inl t) o n ∉ ev)
    (s : S.State) (hst : st i = s) (o : S.Coins → S.Out) (n : List (Note τ) ⊕ (S.Coins → List (Note τ)))
    (s' : S.Coins → S.State) (z' : S.Coins → S.Shared)
    (hs : ∀ c bad, ¬ bad i → (S.step i run x c s).serve (S.link bad i) z = .ret (((o c, n.elim id (· c)), s' c), z' c))
    (hk : ∀ c, Leaves P ((k (some (o c, n.elim id (· c)))).serve M.answer
      ⟨⟨pub, .step i run x (o c) (n.elim id (· c)) :: ev⟩, update st i (s' c), z' c⟩)) :
    Leaves P ((call (R := Move.Reply) (Move.step (S := S) i run x) >>= k).serve M.answer ⟨⟨pub, ev⟩, st, z⟩) := by
  rw [Pg.serve_bind, Pg.serve_call, Model.answer, if_pos ⟨hi, ha, fun a t ⟨o, n, h⟩ => hx a t o n h⟩]
  refine leaves_bind _ _ fun c => ?_
  show Leaves _ ((S.step i run x c (st i)).serve (S.link (Log.Corrupt ⟨pub, ev⟩) i) z >>= _)
  rw [hst, hs c _ hi]
  exact hk c

/-- After a corruption that the game lets happen, the adversary goes on with the machine's state. -/
theorem leaves_corrupt {P : α × Config S → Prop} (pub : τ.Pub) (ev : List (Event S)) (st : τ.Id → S.State) (z : S.Shared)
    (i : τ.Id) (k : Option S.State → Prog (Move S) Move.Reply α) (ha : M.corruptible ⟨pub, ev⟩ i) (hi : .corrupt i ∉ ev)
    (s : S.State) (hst : st i = s) (hk : Leaves P ((k (some s)).serve M.answer ⟨⟨pub, .corrupt i :: ev⟩, st, z⟩)) :
    Leaves P ((call (R := Move.Reply) (Move.corrupt (S := S) i) >>= k).serve M.answer ⟨⟨pub, ev⟩, st, z⟩) := by
  rw [Pg.serve_bind, Pg.serve_call, Model.answer, if_pos ⟨ha, hi⟩]
  subst hst
  exact hk

variable {bad : τ.Id → Prop} {i : τ.Id} {run : ℕ} {t : Command τ} {c : S.Coins} {o : S.Out} {n : List (Note τ)}
  {s' : S.State} {z : S.Shared}
/-- With coins that repeat, a start with no pointer takes fresh coins, and the environment keeps them. -/
theorem repeating_fresh (hT : S.Tossed) (hi : ¬ bad i) (s : S.State) (h : τ.Id → List S.Coins)
    (e : S.step i run (.inl t) c s = pure ((o, n), s')) :
    ((S.repeating hT).step i run (.inl t) c (s, none)).serve ((S.repeating hT).link bad i) (z, h) =
      .ret (((some o, n), s', none), z, update h i (c :: h i)) := by
  show Prog.serve _ (S.lift (S.step i run (.inl t) c s) >>= _) _ = _
  rw [e]
  show Prog.ret (_, z, (Store.serve false bad (some i) (.put c) h).2) = _
  simp only [Store.serve, if_neg hi]
  rfl
/-- A start with a pointer takes the coins of the step of machine `j` that is `m` places before its last. -/
theorem repeating_again (hT : S.Tossed) (hi : ¬ bad i) (s : S.State) (h : τ.Id → List S.Coins) (j : τ.Id) (m : ℕ)
    (c' : S.Coins) (hc : (h j)[m]? = some c') (e : S.step i run (.inl t) c' s = pure ((o, n), s')) :
    ((S.repeating hT).step i run (.inl t) c (s, some (j, m))).serve ((S.repeating hT).link bad i) (z, h) =
      .ret (((some o, n), s', none), z, update h i (c' :: h i)) := by
  have get : Store.serve false bad (some i) (.get j m) h = (some c', h) := by simp [Store.serve, hi, hc]
  show Prog.serve ((S.repeating hT).link bad i) (S.lift (S.step i run (.inl t)
    ((Store.serve false bad (some i) (.get j m) h).1.getD c) s) >>= fun r =>
      call (R := Two RO (Two S.Ans Store.Ans)) (.inr (.inr (.put ((Store.serve false bad (some i) (.get j m) h).1.getD c)))) >>=
        fun _ => pure ((some r.1.1, r.1.2), r.2, none)) (z, (Store.serve false bad (some i) (.get j m) h).2) = _
  rw [get, Option.getD_some, e]
  show Prog.ret (_, z, (Store.serve false bad (some i) (.put c') h).2) = _
  simp only [Store.serve, if_neg hi]
  rfl
/-- With restores, a machine starts an inner run of which its present state has no record. -/
theorem restoring_start (f : S.State → S.State) (keeps : S.State → ℕ → Bool) (hi : ¬ bad i) (s : S.State × (ℕ → Option ℕ))
    (h : τ.Id → List (S.State × (ℕ → Option ℕ))) (fresh : s.2 run.unpair.1 = none)
    (e : S.step i run.unpair.1 (.inl t) c s.1 = pure ((o, n), s')) :
    ((S.restoring f keeps).step i run (.inl t) c s).serve ((S.restoring f keeps).link bad i) (z, h) =
      .ret (((some o, n), s', update s.2 run.unpair.1 (some run)), z, update h i (s :: h i)) := by
  simp only [Scheme.restoring, e, fresh, Option.isSome_none, Bool.false_eq_true, if_false]
  show Prog.ret (_, z, (Store.serve true bad (some i) (.put s) h).2) = _
  simp only [Store.serve, if_neg hi]
/-- The network puts back the state of `m + 1` steps ago. -/
theorem restoring_back (f : S.State → S.State) (keeps : S.State → ℕ → Bool) (hi : ¬ bad i) (s : S.State × (ℕ → Option ℕ))
    (h : τ.Id → List (S.State × (ℕ → Option ℕ))) (m : ℕ) (p : S.State × (ℕ → Option ℕ)) (hp : (h i)[m]? = some p) :
    ((S.restoring f keeps).step i run (.inr (.inr (m + 1))) c s).serve ((S.restoring f keeps).link bad i) (z, h) =
      .ret (((none, []), f p.1, fun k => if keeps (f p.1) k then p.2 k else none), z, h) := by
  have get : Store.serve true bad (some i) (.get i m) h = (some p, h) := by simp [Store.serve, hi, hp]
  show Prog.ret (((none, []), ((Store.serve true bad (some i) (.get i m) h).1.map fun p =>
    (f p.1, fun k => if keeps (f p.1) k then p.2 k else none)).getD s), z, (Store.serve true bad (some i) (.get i m) h).2) = _
  rw [get]
  rfl
end Play

variable {F G O : Type} [Field F] [AddCommGroup G] [Module F G] {RO : O → Type} (b : G) (e : G → ℕ → F)

theorem accepts_signWith (k n : F) (m : ℕ) : Accepts b e (k • b) m (signWith b e k n m) := by
  simp [Accepts, signWith, add_smul, mul_smul]
theorem extract_signWith (he : ∀ R, e R 0 ≠ e R 1) (k n : F) : extract e (signWith b e k n 0) (signWith b e k n 1) = k := by
  have := sub_ne_zero.mpr (he (n • b))
  simp only [extract, signWith]
  field_simp
  ring

theorem leak_breaks : LeakBreaks := by
  intro F G O _ _ _ RO b e keys C coins nonce m E
  refine breaks_of _ (static_below _) E ∅ _ (leaves_play _ _ keys (fun k => (k • b, fun _ => k, ())) rfl fun k => ?_)
  unfold peek
  refine leaves_step _ _ _ _ _ _ _ _ _ List.not_mem_nil trivial nofun k rfl (fun _ => .inr k) (.inl []) (fun _ => k) (fun _ => ())
    (fun _ _ _ => rfl) fun _ => ?_
  refine ⟨accepts_signWith b e k 0 m, Or.inl rfl, fit_of_clean _ _ _ Nat.one_pos (fun _ => ⟨false, rfl⟩) ?_, ?_, ?_⟩
  · intro i h; cases List.mem_singleton.mp h
  · intro i run h new aux ⟨o, n, hs⟩; cases List.mem_singleton.mp hs
  · intro i run q ⟨o, n, hs⟩; cases List.mem_singleton.mp hs

theorem keeping_breaks : KeepingBreaks := by
  intro F G O _ _ _ RO b e keys C coins nonce m E
  refine breaks_of _ (fun c B (h : _ ∧ _) => h.1) E ∅ _ (leaves_play _ _ keys (fun k => (k • b, fun _ => (k, []), ())) rfl fun k => ?_)
  unfold dig
  refine leaves_step _ _ _ _ _ _ _ _ _ List.not_mem_nil trivial (fun _ _ _ _ => List.not_mem_nil) (k, []) rfl (fun _ => none)
    (.inl [.erased ⟨k • b, alone⟩]) (fun c => (0, [(k, c, [])])) (fun _ => ()) (fun _ _ _ => rfl) fun c => ?_
  refine leaves_corrupt _ _ _ _ _ _ _ trivial (by simp) _ (upd_self _ _ _) ?_
  refine ⟨accepts_signWith b e k 0 m, Or.inl rfl, ?_, ?_, ?_⟩
  · show #(Finset.filter _ _) < _ ∧ #(Finset.filter _ _) ≤ _
    rw [Finset.filter_false_of_mem]
    · exact ⟨Nat.one_pos, le_rfl⟩
    · refine fun x _ => not_not_intro ⟨⟨false, rfl, trivial⟩, ?_⟩
      rintro ⟨i, -, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩, ne⟩
      exact ne ⟨trivial, 0, _, _, _, List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩
  · rintro i run h new aux ⟨o, n, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩
  · rintro i run q ⟨o, n, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩

theorem backup_breaks : BackupBreaks := by
  intro F G O _ _ _ RO b e keys C coins nonce keeps m E
  refine breaks_of _ (fun c B (h : _ ∧ _) => h.1) E ∅ _ (leaves_play _ _ keys
    (fun k => (k • b, fun _ => (k, fun _ => none), (), fun _ => [])) rfl fun k => ?_)
  unfold revive
  refine leaves_step _ _ _ _ _ _ _ _ _ List.not_mem_nil trivial (fun _ _ _ _ => List.not_mem_nil) (k, fun _ => none) rfl
    (fun _ => some none) (.inl [.erased ⟨k • b, alone⟩]) _ _ (fun c _ hi => restoring_start
      (S := erasing (O := O) (RO := RO) b e keys coins nonce) (z := ()) id keeps hi (k, fun _ => none) _ rfl rfl) fun _ => ?_
  refine leaves_step _ _ _ _ _ _ _ _ _ (by simp) trivial nofun _ (upd_self _ _ _) (fun _ => none) (.inl []) _ _
    (fun _ _ hi => restoring_back (S := erasing (O := O) (RO := RO) b e keys coins nonce) (z := ()) id keeps hi _ _ 0
      (k, fun _ => none) (by rw [upd_self]; rfl)) fun _ => ?_
  refine leaves_corrupt _ _ _ _ _ _ _ trivial (by simp) _ (upd_self _ _ _) ?_
  refine ⟨accepts_signWith b e k 0 m, Or.inl rfl, ?_, ?_, ?_⟩
  · show #(Finset.filter _ _) < _ ∧ #(Finset.filter _ _) ≤ _
    rw [Finset.filter_false_of_mem]
    · exact ⟨Nat.one_pos, le_rfl⟩
    · refine fun x _ => not_not_intro ⟨⟨false, rfl, trivial⟩, ?_⟩
      rintro ⟨i, -, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩, ne⟩
      exact ne ⟨trivial, 0, _, _, _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), List.mem_cons_self⟩
  · rintro i run h new aux ⟨o, n, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩
  · rintro i run q ⟨o, n, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩

theorem seizure_breaks : SeizureBreaks := by
  intro F G O _ _ _ RO b e keys m E
  refine breaks_of _ (adaptive_below _) E ∅ _ ?_
  unfold Model.play
  simp only [Finset.toList_empty, List.map_nil, Finset.notMem_empty, if_false]
  show Leaves _ (Prog.serve _ (seize b e keys m (b, fun _ => none))
    (⟨⟨b, []⟩, fun _ => 0, ()⟩ : Config (lone (O := O) (RO := RO) b e keys)))
  unfold seize
  refine leaves_step _ _ _ _ _ _ _ _ _ List.not_mem_nil trivial (fun _ _ _ _ => List.not_mem_nil) 0 rfl (fun _ => ())
    (.inr fun c => [.key (c • b)]) (fun c => c) (fun _ => ()) (fun _ _ _ => rfl) fun k => ?_
  rw [Pg.serve_bind, Pg.serve_call, Model.answer, if_pos ⟨trivial, by simp [Log.Corrupt]⟩]
  simp only [Pg.pure_eq, Pg.ret_bind, update_self, Option.getD_some, Sum.elim_inr]
  refine ⟨accepts_signWith b e k 0 m, Or.inr ⟨false, mem_univ _, false, rfl, 0, (), ⟨(), _, List.mem_cons_of_mem _ List.mem_cons_self⟩,
    _, (), _, List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩, ?_, ?_, ?_⟩
  · have : ({c ∈ (both (F := F) (G := G)).parties | ¬ (Model.adaptive (S := lone (O := O) (RO := RO) b e keys) fun c => c.T - 1).Honest
        (Log.add ⟨b, [.step false 0 (.inl (.keygen both ())) () [.key (k • b)]]⟩ (.corrupt false)) ⟨k • b, both⟩ c} : Finset Bool) ⊆ {false} := by
      intro c hc
      cases c with
      | false => simp
      | true => exact absurd ⟨⟨true, rfl, trivial⟩, fun ⟨i, hi, d, _⟩ => by cases hi; simp [Log.Corrupt, Log.add] at d⟩ (mem_filter.mp hc).2
    have := card_le_card this
    exact ⟨lt_of_le_of_lt this (by simp [both]), le_trans this (by simp [both])⟩
  · intro i run h new aux ⟨o, n, hs⟩; simp [Log.add] at hs
  · intro i run q ⟨o, n, hs⟩; simp [Log.add] at hs

theorem repeat_breaks : RepeatBreaks := by
  intro F G O _ _ _ RO b e keys coins E he
  refine breaks_of _ (static_below _) E ∅ _ (leaves_play _ _ keys
    (fun k => (k • b, fun _ => (k, none), (), fun _ => [])) rfl fun k => ?_)
  unfold cloned
  refine leaves_step _ _ _ _ _ _ _ _ _ List.not_mem_nil trivial (fun _ _ _ _ => List.not_mem_nil) (k, none) rfl
    (fun c => some (some (signWith b e k c 0))) (.inl [.release ()]) _ _
    (fun c _ hi => repeating_fresh (S := schnorr (O := O) (RO := RO) b e keys coins fun _ _ _ c => c) (z := ()) _ hi k _ (if_pos ⟨rfl, rfl⟩)) fun (c : F) => ?_
  refine leaves_step _ _ _ _ _ _ _ _ _ (by simp) trivial nofun (k, none)
    (upd_ne (τ := SchnorrTypes F G Unit) _ (i := false) (j := true) nofun _) (fun _ => none) (.inl [])
    (fun _ => (k, some (false, 0))) _ (fun _ _ _ => rfl) fun _ => ?_
  refine leaves_step _ _ _ _ _ _ _ _ _ (by simp) trivial (fun _ t o n h => by rcases h with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩)
    (k, some (false, 0)) (upd_self _ _ _) (fun _ => some (some (signWith b e k c 1))) (.inl [.release ()]) _ _
    (fun _ _ hi => repeating_again (S := schnorr (O := O) (RO := RO) b e keys coins fun _ _ _ c => c) (z := ()) _ hi k _ false 0 c (by rw [upd_self]; rfl) (if_pos ⟨rfl, rfl⟩)) fun _ => ?_
  refine ⟨?_, Or.inl rfl, fit_of_clean _ _ _ Nat.one_pos (fun _ => ⟨false, rfl⟩) ?_, ?_, ?_⟩
  · show Accepts b e (k • b) 2 (signWith b e (extract e (signWith b e k c 0) (signWith b e k c 1)) 0 2)
    rw [extract_signWith b e he]; exact accepts_signWith b e k 0 2
  · rintro i (_ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩)
  · rintro i run h new aux ⟨o, n, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩
  · rintro i run q ⟨o, n, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩ <;> simp [forge]

theorem restore_breaks : RestoreBreaks := by
  intro F G O _ _ _ RO b e keys prf keeps E he
  refine breaks_of _ (static_below _) E ∅ _ (leaves_play _ _ keys
    (fun k => (k • b, fun _ => (k, fun _ => none), (), fun _ => [])) rfl fun k => ?_)
  unfold replay
  have u0 : (Nat.unpair 0).1 = 0 := congrArg Prod.fst (Nat.unpair_pair 0 0)
  have u1 : (Nat.unpair 1).1 = 0 := congrArg Prod.fst (Nat.unpair_pair 0 1)
  rw [show Nat.pair 0 0 = 0 from rfl, show Nat.pair 0 1 = 1 from rfl]
  refine leaves_step _ _ _ _ _ _ _ _ _ List.not_mem_nil trivial (fun _ _ _ _ => List.not_mem_nil) (k, fun _ => none) rfl
    (fun _ => some (some (signWith b e k (prf k false 0) 0))) (.inl [.release ()]) _ _
    (fun c _ hi => restoring_start (S := schnorr (O := O) (RO := RO) b e keys (.pure ()) fun i k run _ => prf k i run) (z := ()) id keeps hi (k, fun _ => none) _ rfl (by rw [u0]; exact if_pos ⟨rfl, rfl⟩)) fun _ => ?_
  refine leaves_step _ _ _ _ _ _ _ _ _ (by simp) trivial nofun _ (upd_self _ _ _) (fun _ => none) (.inl []) _ _
    (fun _ _ hi => restoring_back (S := schnorr (O := O) (RO := RO) b e keys (.pure ()) fun i k run _ => prf k i run) (z := ()) id keeps hi _ _ 0 (k, fun _ => none) (by rw [upd_self]; rfl)) fun _ => ?_
  refine leaves_step _ _ _ _ _ _ _ _ _ (by simp) trivial (fun _ t o n h => by rcases h with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩) _
    (upd_self _ _ _) (fun _ => some (some (signWith b e k (prf k false 0) 1))) (.inl [.release ()]) _ _
    (fun c _ hi => restoring_start (S := schnorr (O := O) (RO := RO) b e keys (.pure ()) fun i k run _ => prf k i run) (z := ()) id keeps hi _ _ (by simp) (by rw [u1]; exact if_pos ⟨rfl, rfl⟩)) fun _ => ?_
  refine ⟨?_, Or.inl rfl, fit_of_clean _ _ _ Nat.one_pos (fun _ => ⟨false, rfl⟩) ?_, ?_, ?_⟩
  · show Accepts b e (k • b) 2 (signWith b e (extract e (signWith b e k (prf k false 0) 0) (signWith b e k (prf k false 0) 1)) 0 2)
    rw [extract_signWith b e he]; exact accepts_signWith b e k 0 2
  · rintro i (_ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩)
  · rintro i run h new aux ⟨o, n, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩
  · rintro i run q ⟨o, n, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩ <;> simp [forge]
end Common.Threshold.Witness
