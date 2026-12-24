import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Stored
import MoulinMajority.Adaptive.OnBytes.Quantum.Circuits.Proof.Twin
/-! # The stored relay has the distribution of the relay

The table of the relay's private oracles is the memo over the table of the uniform oracles. An early call of a private oracle changes no
distribution, and each step leaves every statement with its streams. -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Code.Twin
open Classical Function Shared.Games Common Moulin.Proof
open Common.Hop (leaves_bind leaves_map leaves_true)
open MoulinMajority.UniformRelay.Early (kept low kept_hit kept_miss read_early low_bind low_map Tw Tw.assoc mem_of_lookup)
open Circuits (UniformCell streams Given join_given join_new join_pub join_own map_then)
open OnBytes.Stored (Memo Filled keep trimmed)
variable {G : Setup} {M α β : Type} {RM : M → Type} (k : Kit G)

/-! ## A step only adds statements, and only a fall takes a host down -/
theorem leaves_fold {ι σ : Type} {P : σ → Prop} {f : σ → ι → Sh σ} (h : ∀ s x, P s → Leaves P (f s x)) :
    ∀ (l : List ι) s, P s → Leaves P (l.foldlM f s)
  | [], _, p => p
  | x :: l, s, p => by rw [List.foldlM_cons]; exact leaves_bind (h s x p) (leaves_fold h l)
/-- The hosts that are down after the call. -/
def downAfter (D : List (Party G)) : SecretCall G → List (Party G) | .fall h .. => D ++ [h] | _ => D
theorem answer_adds (s : HiddenStore G) (x : SecretCall G) :
    Leaves (fun r => s.fixed <+: r.2.fixed ∧ r.2.down = downAfter s.down x) (s.answer k x) := by
  have same : s.fixed <+: s.fixed ∧ s.down = s.down := ⟨List.prefix_rfl, rfl⟩
  have more {l} : s.fixed <+: s.fixed ++ l ∧ s.down = s.down := ⟨List.prefix_append .., rfl⟩
  have note {γ : Type} {b : γ} {t : HiddenStore G} {n x} (h : s.fixed <+: t.fixed ∧ t.down = s.down) :
      s.fixed <+: (b, t.note n x).2.fixed ∧ (b, t.note n x).2.down = s.down := by
    unfold HiddenStore.note; split_ifs <;> exact h
  have draws (x h) : Leaves (fun r => s.fixed <+: r.2.fixed ∧ r.2.down = s.down) (s.draws x h) := by
    unfold HiddenStore.draws; split
    · exact same
    · split_ifs
      exacts [leaves_map _ fun _ => same, leaves_map _ fun _ => more]
  cases x with
  | hedge | source => exact same
  | ask | hash | outside | tag | commitHash => exact leaves_map _ fun _ => same
  | nonce => exact leaves_map _ fun _ => note same
  | seed => exact note (b := s.names.length) (t := { s with names := _, namesOf := _ }) same
  | enc h =>
    rcases h with h | h
    · simp only [HiddenStore.answer]
      cases s.owner with
      | none => exact same
      | some o =>
        refine leaves_map _ fun _ => note ?_
        split_ifs <;> exact same
    · exact leaves_map _ fun _ => note same
  | pair =>
    simp only [HiddenStore.answer]; split
    · simp only [_root_.map_bind, map_pure]
      exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => same
    · split_ifs
      exacts [same, by rw [Functor.map_map]; exact leaves_map _ fun _ => same]
  | run =>
    simp only [HiddenStore.answer]; split
    · exact by rw [Functor.map_map]; exact leaves_map _ fun _ => same
    · split_ifs
      exacts [by rw [Functor.map_map]; exact leaves_map _ fun _ => same, same]
  | check =>
    simp only [HiddenStore.answer]; split_ifs
    exacts [same, leaves_map _ fun _ => same]
  | onlinePad n =>
    simp only [HiddenStore.answer]; cases s.pairs.getD n (.inr [])
    exacts [draws _ _, leaves_map _ fun _ => same]
  | draws n x =>
    simp only [HiddenStore.answer]; cases x.input
    · exact same
    · cases s.names.getD n (.inr [])
      exacts [draws _ _, leaves_map _ fun _ => same]
  | dither | wide =>
    simp only [HiddenStore.answer]; split_ifs
    exacts [leaves_map _ fun _ => more, leaves_map _ fun _ => same]
  | disclose =>
    simp only [HiddenStore.answer]; split
    exacts [same, leaves_map _ fun _ => more]
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · simp only [HiddenStore.answer]; cases x.input
      exacts [same, leaves_map _ fun _ => same]
    · exact leaves_map _ fun _ => same
  | fall h set pads =>
    let P (t : HiddenStore G) := s.fixed <+: t.fixed ∧ t.down = s.down ++ [h]
    have add {t l} (p : P t) : s.fixed <+: t.fixed ++ l ∧ t.down = s.down ++ [h] := ⟨p.1.trans (List.prefix_append ..), p.2⟩
    refine leaves_bind (leaves_fold (P := P) (fun t e p => ?_) _ _ ⟨List.prefix_append .., rfl⟩) fun t p =>
      leaves_bind (leaves_fold (P := P) (fun t c p => ?_) _ _ p) fun t p =>
      leaves_bind (leaves_fold (P := P) (fun t x p => leaves_map _ fun _ => add p) _ _ (add p)) fun _ p => p
    · split_ifs
      exacts [p, leaves_map _ fun _ => add p]
    · unfold HiddenStore.name; split_ifs
      exacts [p, leaves_map _ fun _ => p]

/-! ## The two tables -/
def join (m : Memo) (U : Tab UniformCell.Ans) : Tab Cell.Ans :=
  Circuits.join m.drawn fun | .pub f => U (.pub f) | .own x => (m.raw x).or (U (.own x))
abbrev Twins (m : Memo) (P : Prog (M ⊕ Cell) (Two RM Cell.Ans) α) (P' : Prog (M ⊕ UniformCell) (Two RM UniformCell.Ans) α) :=
  Tw Cell.law UniformCell.law join m P P'
theorem tw_pub {m f} {F : f.Ans → Prog (M ⊕ Cell) (Two RM Cell.Ans) α} {F'} (h : ∀ v, Twins m (F v) (F' v)) :
    Twins m (.ask (.inr (.pub f)) F) (.ask (.inr (.pub f)) F') := fun U => by
  cases e : U (.pub f) with
  | some v => rw [kept_hit e, kept_hit (T := join m U) (z := Cell.pub f) e]; exact h v U
  | none =>
    rw [kept_miss e, kept_miss (T := join m U) (z := Cell.pub f) e]
    refine .draw _ fun v _ => ?_
    convert h v (update U (.pub f) (some v)) using 2
    refine (join_pub ..).trans (congrArg _ (funext fun c => ?_))
    rcases c with g | x
    · by_cases q : g = f
      · subst q; simp
      · simp [q]
    · simp
theorem tw_own {m : Memo} {x} {F : Stream → Prog (M ⊕ Cell) (Two RM Cell.Ans) α} {F'}
    (h : ∀ v U, join m U (.own x) = some v → Quantum.Same (kept Cell.law (F v) (join m U)) (kept UniformCell.law (F' v) U)) :
    Twins m (.ask (.inr (.own x)) F) ((low ((m.raw x).elim (call (UniformCell.own x)) pure)).bind F') := fun U => by
  have j (U) : join m U (.own x) = (m.raw x).or (U (.own x)) := rfl
  cases e : m.raw x with
  | some v => rw [e] at j; rw [kept_hit (j U)]; exact h v U (j U)
  | none =>
    simp only [e, Option.none_or] at j
    change Quantum.Same _ (kept _ (.ask (.inr (.own x)) F') U)
    cases e' : U (.own x) with
    | some v => rw [kept_hit e', kept_hit ((j U).trans e')]; exact h v U ((j U).trans e')
    | none =>
      rw [kept_miss e', kept_miss ((j U).trans e')]
      refine .draw _ fun v _ => ?_
      convert h v (update U (.own x) (some v)) ((j _).trans (update_self ..)) using 2
      refine (join_own ..).trans (congrArg _ (funext fun c => ?_))
      rcases c with g | y
      · simp
      · by_cases q : y = x
        · subst q; simp [e]
        · simp [q]
/-- The statement has its streams. -/
def Got (m : Memo) (e : Place × Stated × ℕ) : Prop := match e.2.1 with
  | .draws .. => m.raw e.1 ≠ none | .dither y r d => m.drawn.dlookup (.dither y r d) ≠ none | .wide c v => m.drawn.dlookup (.wide c v) ≠ none
  | .head _ => True
def Grows (m m' : Memo) : Prop := ∀ e, Got m e → Got m' e
theorem tw_streams {c : Cell} (g : Given c) (m : Memo) {F : c.Ans → Prog (M ⊕ Cell) (Two RM Cell.Ans) α} {F'}
    (h : ∀ v H, H.dlookup c ≠ none → Grows m { m with drawn := H } → Twins { m with drawn := H } (F v) (F' (v, H))) :
    Twins m (.ask (.inr c) F) ((low (streams c m.drawn)).bind F') := fun U => by
  cases e : m.drawn.dlookup c with
  | some v =>
    rw [kept_hit (T := join m U) ((join_given g ..).trans e), streams, e]
    exact h v _ (by simp [e]) (fun _ => id) U
  | none =>
    rw [kept_miss (T := join m U) ((join_given g ..).trans e), streams, e]
    refine .draw _ fun v _ => ?_
    rw [join, join_new _ g]
    have old (y) (u : m.drawn.dlookup y ≠ none) : List.dlookup y (⟨c, v⟩ :: m.drawn) ≠ none := by
      rwa [List.dlookup_cons_ne _ ⟨c, v⟩ fun q => u (by cases q; exact e)]
    refine h v _ (by simp) (fun ⟨_, y, _⟩ => ?_) U
    cases y
    exacts [id, old _, old _, id]
theorem tw_served {P : β → Prop} {F : β → Prog (M ⊕ Cell) (Two RM Cell.Ans) α} {F'} (q : Sh β) : Leaves P q → ∀ m,
    (∀ b m', P b → Grows m m' → Twins m' (F b) (F' (b, m'))) → Twins m ((low q).bind F) ((low (q.serve Stored.cell m)).bind F') := by
  induction q with
  | ret b => exact fun p m h => h b m p fun _ => id
  | draw p f ih => exact fun l m h U => .draw p fun b _ => ih b (l b) m h U
  | ask c f ih =>
    intro l m h
    have drawn (v H) (g : Grows m { m with drawn := H }) := ih v (l v) _ fun b m' p g' => h b m' p fun e u => g' e (g e u)
    rw [Prog.serve, low_bind]
    cases c with
    | pub f => exact tw_pub fun v => ih v (l v) m h
    | own x => rw [Stored.cell, low_map]; exact tw_own fun v U _ => ih v (l v) m h U
    | dither y r d => rw [Stored.cell, low_map]; exacts [tw_streams (c := .dither y r d) trivial m fun v H _ => drawn v H, nofun, nofun]
    | wide n w => rw [Stored.cell, low_map]; exacts [tw_streams (c := .wide n w) trivial m fun v H _ => drawn v H, nofun, nofun]
theorem tw_keep {P : Prog (M ⊕ Cell) (Two RM Cell.Ans) α} {F'} (m : Memo) (e : Place × Stated × ℕ)
    (h : ∀ m', Got m' e → Grows m m' → Twins m' P (F' m')) : Twins m P ((low (keep m e)).bind F') := fun U => by
  obtain ⟨x, y, j⟩ := e
  cases y with
  | draws n w =>
    refine (read_early (Cell.own x) P _).trans ?_
    rw [keep, low_map, Stored.cell, low_map]
    refine tw_own (fun v U e => ?_) U
    convert h { m with raw := update m.raw x (some v) } (by simp [Got]) (fun ⟨z, y, _⟩ => ?_) U using 2
    · refine congrArg (Circuits.join m.drawn) (funext fun c => ?_)
      rcases c with g | y
      · rfl
      · by_cases q : y = x
        · subst q; simpa [join, Circuits.join] using e
        · simp [q]
    · cases y
      exacts [fun u => by by_cases q : z = x <;> simp_all [Got], id, id, id]
  | dither y r d =>
    refine (read_early (Cell.dither y r d) P _).trans ?_
    rw [keep, low_map, Stored.cell, low_map]
    exacts [tw_streams (c := .dither y r d) trivial m (fun _ H a b => h { m with drawn := H } a b) U, nofun, nofun]
  | wide n w =>
    refine (read_early (Cell.wide n w) P _).trans ?_
    rw [keep, low_map, Stored.cell, low_map]
    exacts [tw_streams (c := .wide n w) trivial m (fun _ H a b => h { m with drawn := H } a b) U, nofun, nofun]
  | head b => exact h m trivial (fun _ => id) U
theorem tw_fill {P : Prog (M ⊕ Cell) (Two RM Cell.Ans) α} {F'} : ∀ (l : List (Place × Stated × ℕ)) (m : Memo),
    (∀ m', (∀ e ∈ l, Got m' e) → Grows m m' → Twins m' P (F' m')) → Twins m P ((low (l.foldlM keep m)).bind F')
  | [], m, h => h m nofun fun _ => id
  | e :: l, m, h => by
    rw [List.foldlM_cons, show ∀ p f, (p >>= f : Circuits.OnCells Memo) = p.bind f from fun _ _ => rfl, low_bind]
    exact tw_keep m e fun m' a b => tw_fill l m' fun m'' a' b' =>
      h m'' (List.forall_mem_cons.2 ⟨b' e a, a'⟩) fun y u => b' y (b y u)

/-! ## Queries, steps and runs -/
theorem tw_at {s : HiddenStore G} {m} (h : Filled s m) (x) {F : Stream → Prog (M ⊕ Cell) (Two RM Cell.Ans) α} {F'}
    (u : ∀ v, Twins m (F v) (F' v)) : Twins m ((low (s.own x)).bind F) ((low (Stored.own s m x)).bind F') := by
  have raw (f : Stream → Stream) : Twins m ((low (f <$> call (Cell.own x))).bind F)
      ((low (f <$> (m.raw x).elim (call (UniformCell.own x)) pure)).bind F') := by
    rw [low_map, low_map]; exact tw_own fun v U _ => u _ U
  have drawn {c} (g : Given c) (d) (f : c.Ans → Stream) (e : m.drawn.dlookup c ≠ none) :
      Twins m ((low (f <$> call c)).bind F) (F' (f ((m.drawn.dlookup c).getD d))) := fun U => by
    obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 e
    rw [e]
    exact (Quantum.Same.of_eq (kept_hit (T := join m U) ((join_given g ..).trans e) _)).trans (u _ U)
  unfold HiddenStore.own Stored.own Stored.known
  rcases e : s.fixed.lookup x with _ | ⟨⟨n, v⟩ | ⟨y, r, d⟩ | ⟨c, v⟩ | b, j⟩
  · have := raw id
    cases r : m.raw x <;> rw [r] at this <;> exact this
  · have := raw (·.fill n v)
    obtain ⟨w, r⟩ := Option.ne_none_iff_exists'.1 (h _ (mem_of_lookup e))
    rw [r] at this ⊢; exact this
  · exact drawn (c := .dither y r d) trivial 0 _ (h _ (mem_of_lookup e))
  · exact drawn (c := .wide c v) trivial 0 _ (h _ (mem_of_lookup e))
  · have := raw (headed · b)
    cases r : m.raw x <;> rw [r] at this <;> exact this
theorem tw_ask {s : HiddenStore G} {m} (h : Filled s m) (f : Fun) {F : f.Ans → Prog (M ⊕ Cell) (Two RM Cell.Ans) α} {F'}
    (u : ∀ v, Twins m (F v) (F' v)) : Twins m ((low (s.ask f)).bind F) ((low (Stored.ask s m f)).bind F') := by
  cases f with
  | hash y => exact tw_pub u
  | g w y =>
    dsimp only [HiddenStore.ask, Stored.ask, Stored.target]
    cases s.opened.find? _
    · cases s.disclosed.find? _
      exacts [tw_pub u, tw_at h _ u]
    · exact tw_at h _ u
  | prf key w y =>
    dsimp only [HiddenStore.ask, Stored.ask, Stored.target]
    cases (if w = label "pair" then _ else _ : Option (Fin 4 × ℕ))
    exacts [tw_pub u, tw_at h _ u]
theorem trimmed_eq {s : HiddenStore G} {m} (h : Filled s m) : trimmed s m = s := by
  rw [trimmed, List.filter_eq_self.2]
  rintro ⟨x, y, j⟩ e
  have := h _ e
  cases y <;> simp_all
theorem answer_eq {x : SecretCall G} (e : ¬ ∃ f, x = .ask f) (s m) : Stored.answer k x (s, m) =
    (((trimmed s m).answer k x).serve Stored.cell m).bind fun y =>
      ((y.1.2.fixed.drop (trimmed s m).fixed.length).foldlM keep y.2).bind fun m' => .ret (y.1.1, y.1.2, m') := by
  cases x <;> first | rfl | exact (e ⟨_, rfl⟩).elim
theorem tw_answer (x : SecretCall G) {s m} (h : Filled s m) (F : x.Reply × HiddenStore G → Prog (M ⊕ Cell) (Two RM Cell.Ans) α) (F')
    (u : ∀ r s m, Filled s m → Twins m (F (r, s)) (F' (r, s, m))) :
    Twins m ((low (s.answer k x)).bind F) ((low (Stored.answer k x (s, m))).bind F') := by
  by_cases e : ∃ f, x = .ask f
  · obtain ⟨f, rfl⟩ := e
    rw [Stored.answer, HiddenStore.answer, low_map, low_map]
    exact tw_ask h f fun r => u r s m h
  · rw [answer_eq k e, trimmed_eq h, low_bind]
    refine tw_served _ (answer_adds k s x) m fun r m' ⟨⟨l, p⟩, _⟩ g => ?_
    rw [low_bind]
    refine tw_fill _ _ fun m'' a g' => u _ _ m'' fun y q => ?_
    rw [← p, List.drop_left] at a
    exact (List.mem_append.1 (p ▸ q)).elim (fun q => g' y (g y (h y q))) (a y)
theorem tw_up {m} (q : Prog M RM β) {F : β → Prog (M ⊕ Cell) (Two RM Cell.Ans) α} {F'} (h : ∀ b, Twins m (F b) (F' b)) :
    Twins m ((q.via fun y => .ask (.inl y) .ret).bind F) ((q.via fun y => .ask (.inl y) .ret).bind F') := by
  induction q with
  | ret b => exact h b
  | draw p f ih => exact fun U => .draw p fun b _ => ih b U
  | ask y f ih => exact fun U => .ask y fun r => ih r U
theorem tw_run (p : Prog (StepCall G ⊕ SecretCall G) (Beneath G) α) : ∀ s m o, Filled s m →
    Twins m ((p.serve (relay k α).host (s, o)).bind fun r => .ret r.1)
      ((p.serve (Stored.relay k α).host ((s, m), o)).bind fun r => .ret r.1) := by
  induction p with
  | ret a => exact fun s m o _ U => .refl _
  | draw q f ih => exact fun s m o h U => .draw q fun b _ => ih b s m o h U
  | ask x f ih =>
    intro s m o h
    refine Tw.assoc ?_
    rcases x with x | x <;> dsimp only [relay, Stored.relay] <;> rw [map_then, map_then]
    · exact tw_up _ fun r => ih r.1 s m r.2 h
    · exact tw_answer k x h _ _ fun r s m h => ih r s m o h
theorem _root_.MoulinMajority.Adaptive.OnBytes.Code.relayLaw : Stored.RelayLaw k := fun α B => by
  have e : join {} (fun _ => none) = fun _ => none := funext fun c => by cases c <;> rfl
  refine .draw _ fun x _ => ?_
  have := tw_run k (B fun h => (k.K.gen (x h)).1) { seeds := x } {} ([], []) nofun fun _ => none
  rw [e] at this
  exact this
end MoulinMajority.Adaptive.OnBytes.Code.Twin
