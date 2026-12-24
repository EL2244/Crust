import Common.Threshold.Proof.Rounds.RetryAttempt
/-! # A life of the coordinator that tries again is the start of a life of the inner coordinator -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
open scoped ENNReal
variable {τ : Types} {O α β : Type} {RO : O → Type} {S : Scheme τ O RO}
variable {g : (x : O) → RO x} {K : Coordinator S} {M : Model S} {B : Cheaters S} {need : Need τ} {R : ℕ}

/-- The records of tasks other than signing. -/
def keyed (l : List (Record S)) : List (Record S) := l.filter (!·.task.isSign)
/-- The most attempts that may follow the first. -/
def Task.spare (need : Need τ) (R : ℕ) : Task τ → ℕ
  | .sign h P _ => if need.old h.com + R ≤ #P then 0 else #P - need.old h.com
  | _ => 0
/-- An attempt with the pool `P'` on the task to sign `m`, whose frames lie in the rounds `rs` of the outer session. -/
def Tried (h : Holding τ) (m : τ.Msg) (rs : List (List (Frame S))) (lR : List (Record S)) (P' : Finset τ.Card) (r : Record S)
    (l : List (Record S)) : Prop := r.task = .sign h P' m ∧ (∀ f ∈ r.frames, f ∈ rs.flatten) ∧ keyed l = keyed lR
/-- Each party that left the pool was named in an attempt that asked it. -/
def Chain (h : Holding τ) (P : Finset τ.Card) (m : τ.Msg) (rs : List (List (Frame S))) (lR lK : List (Record S))
    (P' : Finset τ.Card) : Prop := P' ⊆ P ∧ ∀ c ∈ P, c ∉ P' → ∃ r l P'', r :: l <:+ lK ∧ P'' ⊆ P ∧ Tried h m rs lR P'' r l ∧
      c ∈ P'' ∧ c ∈ r.verdict.named
variable (g need R) in
/-- How the records of the two lives stand at the end of an outer session. -/
structure LivesEnd (pub : τ.Pub) (lR lK : List (Record S)) : Prop where
  frames : ∀ f ∈ lK.flatMap (·.frames), f ∈ lR.flatMap (·.frames)
  keys : keyed lK = keyed lR
  last : ∀ r l h P m, lR = r :: l → r.task = .sign h P m → ∃ r' l' P', lK = r' :: l' ∧ Tried h m r.rounds l P' r' l' ∧
    r'.verdict = r.verdict ∧ fixed g (again S need R pub r'.verdict r'.task) = .pure none ∧ Chain h P m r.rounds l lK P'

theorem again_pure (det : ∀ pub k m σ, NoDraw (S.verify pub k m σ)) (pub v t) : ∃ a, fixed g (again S need R pub v t) = .pure a := by
  cases t with
  | sign h P m =>
    obtain ⟨b, e⟩ : ∃ b, fixed g (v.sig.elim (pure False) (S.verify pub h.key m)) = .pure b := by
      cases v.sig with
      | none => exact ⟨_, rfl⟩
      | some σ => exact fixed_noDraw g _ (det ..)
    exact ⟨_, by rw [again, fixed_map, e, PMF.pure_map]⟩
  | _ => exact ⟨none, rfl⟩
theorem again_some {pub v t t'} (e : fixed g (again S need R pub v t) = .pure (some t')) : ∃ h P m, t = .sign h P m ∧
    t' = .sign h (P \ v.named) m ∧ ¬ Disjoint P v.named ∧ need.old h.com ≤ #(P \ v.named) ∧
      #P < need.old h.com + R := by
  have : some t' ∈ (fixed g (again S need R pub v t)).support := by simp [e]
  cases t with
  | sign h P m =>
    rw [again, fixed_map, PMF.mem_support_map_iff] at this
    obtain ⟨b, -, q⟩ := this
    split_ifs at q with c
    cases q
    exact ⟨h, P, m, rfl, rfl, fun d => c (.inr (.inl d)), not_lt.1 fun d => c (.inr (.inr (.inl d))), not_le.1 fun d => c (.inr (.inr (.inr d)))⟩
  | _ => simp [again] at this
theorem blank_parties (t : Task τ) : t.blank.parties = ∅ := by cases t <;> simp [Task.blank, Task.parties, Task.old, Task.new]

variable {n L : ℕ} {φR φK : List (Record S) → Config S → ℝ≥0∞}
/-- Blank tasks leave the log as it is. -/
theorem pad_le (pad : ∀ l l' (c c' : Config S), l <:+ l' → c'.log = c.log → φK l c ≤ φK l' c') (N : ℕ) {m} {z : Outer B} {u l}
    {c : Config S} (left : z.left = 0) (ne : l ≠ []) (now : ∀ y ∈ z.now, ∀ r ∈ l.head?, fixed g (again S need R z.pub r.verdict r.task) = .pure none) :
    φK l c ≤ rest g K M (K.inner B need R n) φK N m z u l c := by
  induction N generalizing m z u l c with
  | zero => exact (rest_zero ..).ge
  | succ N ih =>
    obtain ⟨r, l, rfl⟩ := List.exists_cons_of_ne_nil ne
    have e : ∀ φ, mean (guarded g K B.name M ((r :: l).flatMap (·.frames)) ((K.inner B need R n).pick (r :: l) z) u c) φ =
        φ (((r.task.blank, { z with now := none }), u), c) := fun φ => by
      dsimp only [Coordinator.inner]
      rw [mean_guarded_bind]
      cases q : z.now with
      | none => exact (mean_guarded_pure ..).trans (by simp only [left]; exact mean_guarded_pure ..)
      | some y =>
        refine (mean_guarded_code ..).trans ?_
        rw [now y q r rfl, mean_pure]
        simp only [left]; exact mean_guarded_pure ..
    rw [rest_succ, e]
    refine le_expect ((runs_inv (B := K.inner B need R n) (I := fun z p => z.left = 0 ∧ z.now = none ∧ p.2.2.log = c.log) (fun z p ask h y hy => ?_)
      (fun _ _ _ h _ _ _ => h) _ { z with now := none } _ ⟨left, rfl, rfl⟩).mono fun x z p h => ?_)
    · dsimp only [Coordinator.inner] at hy
      rw [h.2.1, guarded_pure] at hy
      subst hy; exact h
    · exact (pad _ _ _ _ (List.suffix_cons _ _) h.2.2).trans (ih h.1 (List.cons_ne_nil _ _) (by simp [h.2.1]))

variable (g B need R) in
/-- How the two lives stand between outer sessions, with `k` tasks left. -/
structure LivesBetween (pub : τ.Pub) (k : ℕ) (past : List (Frame S)) (b : B.σ) (uR : Mail S) (lR : List (Record S)) (z : Outer B)
    (uK : Mail S) (lK : List (Record S)) : Prop where
  state : z.b = b ∧ z.pub = pub ∧ z.left = k ∧ z.mail = uR
  closes : (z.now = none ∧ lK = [] ∧ lR = [] ∧ z.past = []) ∨ ∃ t rs r l, z.now = some (t, rs) ∧ lK = r :: l ∧
    lR = (if t.isSign then ⟨t, rs, r.verdict⟩ else r) :: z.past ∧ fixed g (again S need R pub r.verdict r.task) = .pure none
  mail : Below (fun _ => False) uR uK
  hasK : ∀ c x, Has past c x ↔ Has (lK.flatMap (·.frames)) c x
  hasR : ∀ c x, Has (lR.flatMap (·.frames)) c x → Has past c x
  hasM : ∀ c x, uR c = some x → Has past c x.1
  ends : LivesEnd g need R pub lR lK
variable (g K M B need n R L φR φK) in
/-- The claim for lives with `k` tasks left. -/
def LifeLe (k : ℕ) : Prop := ∀ m past b uR lR z uK lK (c : Config S) N, LivesBetween g B need R c.log.pub k past b uR lR z uK lK → k * R ≤ N →
  lK.length + N ≤ L →
  rest g (K.retry need R) M B φR k (m, past) b uR lR c ≤ rest g K M (K.inner B need R n) φK N m z uK lK c

theorem tries_le (rep : K.Repeatable) {k : ℕ} (ih : LifeLe g K M B need R n L φR φK k) {t : Task τ}
    {lR : List (Record S)} (j : ℕ) {t' m past b uR rsR z uK lK} {c : Config S} {N : ℕ}
    (rel : Rel B t t' lR lK past rsR k c.log.pub [] b (uR, rsR, c) z (uK, [], c))
    (frames : ∀ f ∈ lK.flatMap (·.frames), f ∈ rsR.flatten ++ lR.flatMap (·.frames)) (keys : keyed lK = keyed lR)
    (first : (t' = t ∧ rsR = []) ∨ ∃ h P m, t = .sign h P m)
    (chain : ∀ h P m, t = .sign h P m → ∃ P', t' = .sign h P' m ∧ Chain h P m rsR lR lK P')
    (fuel : t'.spare need R < j) (room : k * R + t'.spare need R ≤ N) (len : lK.length + 1 + N ≤ L) :
    expect g K M B t lR (K.tries need R c.log.pub B.name j t' (m, past)) b (uR, rsR, c)
      (fun x b z => rest g (K.retry need R) M B φR k x.2 b z.1 (closing t lR x.1 z) z.2.2) ≤
    expect g K M (K.inner B need R n) t' lK (K.lead c.log.pub B.name t' m) z (uK, [], c)
      fun x b z => rest g K M (K.inner B need R n) φK N x.2 b z.1 (closing t' lK x.1 z) z.2.2 := by
  induction j generalizing t' m past b uR rsR z uK lK c N with
  | zero => cases fuel
  | succ j next =>
    have sub : Sub t' t := by
      rcases first with ⟨rfl, -⟩ | ⟨h, P, m, rfl⟩
      · exact ⟨subset_rfl, fun _ => id⟩
      · obtain ⟨P', rfl, ch⟩ := chain h P m rfl
        refine ⟨by simpa [Task.parties, Task.old, Task.new] using ch.1, fun y => ?_⟩
        cases y <;> simp only [Task.Covers, imp_self]
    rw [Coordinator.tries]
    refine (expect_bind ..).le.trans (attempt_le need R n sub _ (fun q => ?_) rel ?_)
    · cases t <;> cases q
      obtain ⟨P', rfl, -⟩ := chain _ _ _ rfl
      exact rep.quiet ..
    rintro ⟨v, m'⟩ mine b' ⟨uR', rsR', c'⟩ z' ⟨uK', rsK', c''⟩ rel'
    obtain rfl : c'' = c' := rel'.game
    have pe : c''.log.pub = c.log.pub := rel'.pub_eq
    obtain ⟨a, ea⟩ := again_pure (g := g) (need := need) (R := R) rep.verify c.log.pub v t'
    obtain ⟨rs, st, -, ex⟩ := rel'.state
    dsimp only
    rw [expect_bind, expect_code, ea, mean_pure]
    have frames' : ∀ f ∈ (closing t' lK v (uK', rsK', c'')).flatMap (·.frames), f ∈ rsR'.flatten ++ lR.flatMap (·.frames) := by
      intro f hf
      rcases List.mem_append.1 (frames_closing v _ ▸ hf) with hf | hf
      · exact List.mem_append_left _ (rel'.sub f hf)
      · exact (List.mem_append.1 (frames f hf)).elim (fun q => List.mem_append_left _ (rel'.grow f q)) (List.mem_append_right _)
    have chain' : ∀ h P m P', t' = .sign h P' m → Chain h P m rsR lR lK P' →
        Tried h m rsR' lR P' ⟨t', rsK', v⟩ lK ∧ Chain h P m rsR' lR (closing t' lK v (uK', rsK', c'')) P' := fun h P m P' e ch =>
      ⟨⟨e, rel'.sub, keys⟩, ch.1, fun d p q => by
        obtain ⟨r, l, P'', a₁, a₂, a₃, a₄⟩ := ch.2 d p q
        exact ⟨r, l, P'', a₁.trans (List.suffix_cons _ _), a₂, ⟨a₃.1, fun f hf => rel'.grow f (a₃.2.1 f hf), a₃.2.2⟩, a₄⟩⟩
    cases a with
    | none =>
      rw [show (pure (v, m', mine ++ past) : Prog (Act S) Act.Reply _) = .ret _ from rfl, expect_ret]
      refine ih _ _ _ _ _ _ _ _ _ _ ⟨by rw [st]; exact ⟨rfl, rfl, rfl, rfl⟩,
        .inr ⟨t, rs, ⟨t', rsK', v⟩, lK, by rw [st], rfl, ?_, pe ▸ ea⟩, ⟨rel'.mail.1, nofun⟩,
        rel'.hasK, rel'.hasR, rel'.hasM, frames', ?_, ?_⟩ (le_of_add_le_left room) len
      · rw [st]
        split_ifs with q
        · rw [ex q]
        · rcases first with ⟨rfl, e⟩ | ⟨h, P, m, rfl⟩
          · rw [show rsK' = rsR' from rel'.same rfl e]
          · exact absurd rfl q
      · rcases first with ⟨rfl, e⟩ | ⟨h, P, m, rfl⟩
        · have : rsK' = rsR' := rel'.same rfl e
          subst this
          simp only [keyed, List.filter_cons] at keys ⊢
          rw [keys]
        · obtain ⟨P', rfl, -⟩ := chain h P m rfl
          exact keys
      · rintro r l h P m₀ ⟨⟩ e
        obtain ⟨P', e', ch⟩ := chain h P m₀ e
        exact ⟨_, _, P', rfl, (chain' h P m₀ P' e' ch).1, rfl, pe ▸ ea, (chain' h P m₀ P' e' ch).2⟩
    | some t'' =>
      obtain ⟨h, P', m₀, rfl, rfl, hit, big, few⟩ := again_some ea
      have lt : #(P' \ v.named) < #P' := card_lt_card ⟨sdiff_subset, fun q => hit (disjoint_left.2 fun a p => (mem_sdiff.1 (q p)).2)⟩
      obtain ⟨P, rfl, ch⟩ : ∃ P, t = .sign h P m₀ ∧ Chain h P m₀ rsR lR lK P' := by
        rcases first with ⟨rfl, -⟩ | ⟨h', P, m', rfl⟩
        · obtain ⟨P'', e, ch⟩ := chain _ _ _ rfl
          cases e; exact ⟨_, rfl, ch⟩
        · obtain ⟨P'', e, ch⟩ := chain _ _ _ rfl
          cases e; exact ⟨_, rfl, ch⟩
      simp only [Task.spare, if_neg (not_le.2 few)] at fuel room
      have few' : ¬ need.old h.com + R ≤ #(P' \ v.named) := by omega
      obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      have e : ∀ φ, mean (guarded g K B.name M ((closing (.sign h P' m₀) lK v (uK', rsK', c'')).flatMap (·.frames))
          ((K.inner B need R n).pick (closing (.sign h P' m₀) lK v (uK', rsK', c'')) z') uK' c'') φ =
          φ (((.sign h (P' \ v.named) m₀, z'), uK'), c'') := fun φ => by
        dsimp only [Coordinator.inner]
        rw [mean_guarded_bind, st]
        refine (mean_guarded_code ..).trans ?_
        dsimp only
        rw [pe, ea, mean_pure]
        exact mean_guarded_pure ..
      rw [rest_succ, e, ← pe]
      obtain ⟨tried, ch'⟩ := chain' h P m₀ P' rfl ch
      refine next ⟨rfl, rel'.state, ⟨rel'.mail.1, fun _ ⟨_, q, _⟩ => absurd q List.not_mem_nil⟩, fun _ => .rfl, fun _ ⟨_, q, _⟩ => absurd q List.not_mem_nil,
        rel'.hasK, rel'.hasR, rel'.hasM, nofun, fun _ => id, fun _ e => e.symm, rfl⟩ frames' keys (.inr ⟨_, _, _, rfl⟩)
        (fun _ _ _ e => ?_) (by simp only [Task.spare, if_neg few']; omega) (by simp only [Task.spare, if_neg few']; omega)
        (by simp only [List.length_cons]; omega)
      cases e
      refine ⟨_, rfl, sdiff_subset.trans ch.1, fun d p q => ?_⟩
      by_cases i : d ∈ P'
      · exact ⟨_, _, P', List.suffix_rfl, ch.1, tried, i, not_not.1 fun o => q (mem_sdiff.2 ⟨i, o⟩)⟩
      · exact ch'.2 d p i

theorem leaves_guarded {s past} {P : α → Prop} {p : Prog (Move S) Move.Reply α} (h : Leaves P p) (u : Mail S) (c : Config S) :
    ∀ y ∈ (guarded g K s M past p u c).support, P y.1.1 := by
  induction p generalizing u c with
  | ret a => intro y hy; rw [(guarded_pure a u c).1 hy]; exact h
  | draw q k ih =>
    intro y hy
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    exact ih b (h b) u c y hb
  | ask x k ih =>
    intro y hy
    rw [guarded_ask, PMF.mem_support_bind_iff] at hy
    obtain ⟨z, -, hy⟩ := hy
    exact ih _ (h _) _ _ y hy

theorem life_le (rep : K.Repeatable) (pos : 0 < R) (none : ∀ c, φR [] c = 0)
    (fin : ∀ lR lK (c : Config S), LivesEnd g need R c.log.pub lR lK → lK.length ≤ L → φR lR c ≤ φK lK c)
    (pad : ∀ l l' (c c' : Config S), l <:+ l' → c'.log = c.log → φK l c ≤ φK l' c') (k : ℕ) : LifeLe g K M B need R n L φR φK k := by
  induction k with
  | zero =>
    intro m past b uR lR z uK lK c N h _ len
    rw [rest_zero]
    rcases h.closes with ⟨-, -, rfl, -⟩ | ⟨t, rs, r, l, e, rfl, -, a⟩
    · rw [none]; exact zero_le
    · refine (fin _ _ c h.ends (le_of_add_le_left len)).trans (pad_le pad N h.state.2.2.1 (List.cons_ne_nil _ _) ?_)
      rintro y - r' ⟨⟩; rw [h.state.2.1]; exact a
  | succ k ih =>
    intro m past b uR lR z uK lK c N h room len
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by rw [Nat.succ_mul] at room; omega⟩
    obtain ⟨rfl, pe, left, rfl⟩ := h.state
    have e : ∀ φ, mean (guarded g K B.name M (lK.flatMap (·.frames)) ((K.inner B need R n).pick lK z) uK c) φ =
        mean (guarded g K B.name M (lK.flatMap (·.frames))
          ((B.pick lR z.b).serve (K.guard B.name c.log.pub (lR.flatMap (·.frames))) z.mail) uK c) fun y =>
          φ (((y.1.1.1.1, ⟨y.1.1.1.2, c.log.pub, k, y.1.1.2, lR, some (y.1.1.1.1, [])⟩), y.1.2), y.2) := fun φ => by
      dsimp only [Coordinator.inner]
      rw [mean_guarded_bind]
      rcases h.closes with ⟨e, rfl, rfl, e'⟩ | ⟨t, rs, r, l, e, rfl, rfl, a⟩
      · rw [e]
        refine (mean_guarded_pure ..).trans ?_
        simp only [left, pe, e', Option.bind_none, Option.elim_none]
        exact mean_guarded_map ..
      · rw [e]
        refine (mean_guarded_code ..).trans ?_
        dsimp only
        rw [pe, a, mean_pure]
        simp only [left]
        exact mean_guarded_map ..
    rw [rest_succ, rest_succ, e]
    refine mean_nested (fun f hf => (h.hasK _ _).1 (h.hasR _ _ ⟨f, hf, rfl, rfl⟩)) _ _ _ _ h.mail fun y v v' c' pl bl => ?_
    obtain ⟨t, b'⟩ := y
    have few : t.spare need R < R := by
      cases t <;> simp only [Task.spare, pos]
      split_ifs <;> omega
    have pe' : c'.log.pub = c.log.pub := pl.pub
    rw [← pe']
    refine tries_le rep ih _ ⟨rfl, ⟨_, rfl, rfl, fun _ => rfl⟩, ⟨bl.1, fun _ ⟨_, q, _⟩ => absurd q List.not_mem_nil⟩, fun _ => .rfl, fun _ => id, h.hasK, h.hasR,
      fun d x q => ?_, nofun, nofun, fun _ _ => rfl, rfl⟩ h.ends.frames h.ends.keys (.inl ⟨rfl, rfl⟩)
      (fun _ P _ e => ⟨P, e, subset_rfl, fun _ p q => absurd p q⟩) ?_ ?_ (by omega)
    · rcases pl.mail d with r | ⟨x', y, r, r'⟩
      · exact h.hasM d x (r.symm.trans q)
      · have := r'.symm.trans q; cases this; exact h.hasM d (x', .none) r
    · exact few
    · rw [Nat.succ_mul] at room
      show k * R + t.spare need R ≤ N
      omega
end Common.Threshold.Rounds
