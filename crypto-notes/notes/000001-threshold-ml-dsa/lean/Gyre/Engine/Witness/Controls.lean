import Gyre.Engine.Witness.Armed
import Gyre.Engine.Proof.Invariant
/-! # Controls: three rules of the engine, each dropped in turn

Each control adds one kind of step to the moves of the game, and reaches a state that gives the key away. Its twin shows that the
game itself does not reach such a state. -/
noncomputable section
namespace Gyre.Engine.Witness
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p}

/-- Four parties with threshold 3 and one corrupt, five with the same threshold, and 17 of 25 with eight corrupt. -/
abbrev four : Setup := ⟨4, 3, 1, 70011, 6, {3}, fun _ _ => 70011⟩
abbrev five : Setup := ⟨5, 3, 1, 46674, 8, {4}, fun _ _ => 46674⟩
abbrev large : Setup := ⟨25, 17, 8, 15558, 34, {17, 18, 19, 20, 21, 22, 23, 24}, fun _ _ => 15558⟩
theorem roomy_four : Roomy four := by
  have : #(honest four) = 3 := by decide
  exact ⟨by unfold Setup.Ok; decide, this.ge, by rw [this]; decide, by rw [this], fun _ => by rw [this]; simp,
    fun _ => by rw [this]; simp⟩
theorem roomy_five : Roomy five := by
  have : #(honest five) = 4 := by decide
  exact ⟨by unfold Setup.Ok; decide, by rw [this]; decide, by rw [this]; decide, by rw [this],
    fun _ => by rw [this]; simp, fun _ => by rw [this]; simp⟩
theorem roomy_large : Roomy large := by
  have : #(honest large) = 17 := by decide
  exact ⟨by unfold Setup.Ok; decide, this.ge, by rw [this]; decide, by rw [this], fun _ => by rw [this]; simp,
    fun _ => by rw [this]; simp⟩

/-- Two members of one batch have passed the echo on different messages at one place, so one attempt meets two challenges. -/
def Split (s : State p) : Prop := ∃ sid V m m' j j', m ≠ m' ∧ (∃ x ∈ s.member sid j, x.view = V ++ [.message m] ++ [.echoed]) ∧
  ∃ x ∈ s.member sid j', x.view = V ++ [.message m'] ++ [.echoed]
/-- A batch has opened a value after its lock, and one of its members has disclosed its coins. -/
def UsedAndShown (s : State p) : Prop := ∃ sid V k j, (sid, V, k) ∈ s.first ∧ (j, sid) ∈ s.disclosed
theorem At.member {b : Bat p} {s J U j} (a : At b.M s J (b.proc U)) (hj : j ∈ J) : b.proc U j ∈ s.member b.sid j := by
  obtain ⟨n, e, hn, -⟩ := a j hj
  simp [State.member, e, hn, Bat.proc]
theorem At.sub {M : Members p} {s J J' a} (h : At M s J a) (hJ : J' ⊆ J) : At M s J' a := fun j hj => h j (hJ hj)

/-- Twin: with the cap `T + f` and true statements, the game never splits a batch. -/
theorem never_split (hp : p.Ok) {s} (h : Reached gyre H E ω s) : ¬ Split s := by
  rintro ⟨sid, V, m, m', j, j', ne, ⟨x, hx, e⟩, x', hx', e'⟩
  have I := (reaches p gyre gyreGood H E ω hp).2 s h
  have c := I.echoed sid j x _ hx ⟨[], by rw [e, List.append_nil]⟩
  have c' := I.echoed sid j' x' _ hx' ⟨[], by rw [e', List.append_nil]⟩
  obtain ⟨i, hi, hi'⟩ := quorum hp (I.listed hx).1 c c'
  obtain ⟨y, hy, a, -⟩ := I.said i sid _ hi
  obtain ⟨y', hy', a', -⟩ := I.said i sid _ hi'
  obtain rfl : y = y' := Option.some.inj (hy.symm.trans hy')
  exact ne (by simpa using (List.prefix_of_prefix_length_le a a' (by simp)).eq_of_length (by simp))
/-- Twin: a batch that was used is never disclosed. -/
theorem never_shown (hp : p.Ok) {s} (h : Reached gyre H E ω s) : ¬ UsedAndShown s := by
  rintro ⟨sid, V, k, i, h₀, hi⟩
  have B := (reaches p gyre gyreGood H E ω hp).2 s h
  obtain ⟨hl, -, j, v, hs⟩ := B.first.2 sid V k h₀
  obtain ⟨x, hx, hV, hk, -⟩ := B.said j sid _ hs
  obtain ⟨D, hd, W, rfl⟩ := ne_nil_of_kind (sid := sid) (V := V) (by intro h; rw [h] at hk; simp at hk)
  rw [skeleton_dealt] at hk hl
  obtain ⟨U, hU, hUl⟩ := echo_before (pre_bare (Γ := gyre) (H := H) (E := E) sid D) (V := W)
    (by rcases hk with h | h <;> simp_all)
  have lU : (skeleton gyre H E sid (.dealt D hd :: U)).2 = true := by rw [skeleton_dealt, hUl, hl]
  obtain ⟨b, hb, hb'⟩ := quorum hp (B.listed hx).1
    (B.echoed sid j x (.dealt D hd :: U) hx ((List.cons_prefix_cons.2 ⟨rfl, hU⟩).trans hV)) (B.disclosed i sid hi)
  obtain ⟨y, hy, h₁, -⟩ := B.said b sid _ hb
  obtain ⟨y', hy', -, h₂⟩ := B.said b sid _ hb'
  obtain rfl : y = y' := Option.some.inj (hy.symm.trans hy')
  rw [skeleton_mono h₁ lU] at h₂
  cases h₂

variable (H E)
/-- Control: if a list may hold `T + f + 1` members, two honest pairs pass different messages beside the corrupt party. -/
theorem no_cap : ∃ (ω : Coins five) (s : State five),
    Relation.ReflTransGen (fun s s' => Next gyre H E ω s s' ∨ Deals ω s s') ⟨[], [], [], [], []⟩ s ∧ Split s := by
  obtain ⟨ω, h⟩ := armed H E roomy_five {4} []
  obtain ⟨s, name, U, r, s1, os, σ, l, A⟩ := h (fun s s' => Next gyre H E ω s s' ∨ Deals ω s s') (fun _ _ => Or.inl) (.inr fun _ _ => Or.inr)
  have side (J : Finset (Party five)) (hJ : J ⊆ honest five) (c : #J = 2) :
      five.T ≤ #((whole ω (.sign name 0 1) (listing #(honest five) {4})).side J) := by
    refine le_trans (show five.T ≤ #(insert 4 J) by rw [card_insert_of_notMem fun x => absurd (hJ x) (by decide), c])
      (card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, ?_⟩)
    rcases mem_insert.1 hi with rfl | hi
    · exact ⟨by simp [whole, listing, show (4 : Party five) ∉ honest five by decide], .inl (by decide)⟩
    · exact ⟨by simp [whole, listing, hJ hi], .inr hi⟩
  have s1 : ({0, 1} : Finset (Party five)) ⊆ honest five := by decide
  have s2 : ({2, 3} : Finset (Party five)) ⊆ honest five := by decide
  obtain ⟨a, la, ma, fa, ta, -⟩ := A.echo s1 (.refl _) (A.here.sub s1) (side _ s1 (by decide)) []
  have t2 := (A.here.sub s2).frame (A.here.sub s1) (by decide) fa
  obtain ⟨b, lb, -, fb, tb, -⟩ := A.echo s2 ma t2 (side _ s2 (by decide)) [0]
  exact ⟨ω, b, l.trans (.mono (fun _ _ => Or.inl) _ _ (la.trans lb)), _, _ :: U, [], [0], 0, 2, by simp,
    ⟨_, (ta.frame t2 (by decide) fb).member (by decide), rfl⟩, _, tb.member (by decide), rfl⟩
/-- A step in which a member votes, locked or not. -/
def Votes (s s' : State p) : Prop := ∃ n x M, Acts s n x M ∧ s' = (s.halt n x).say x.party (x.task, M) .vote
/-- Control: if locked members may vote, a batch that signed is disclosed. -/
theorem no_lock : ∃ (ω : Coins four) (s : State four),
    Relation.ReflTransGen (fun s s' => Next gyre H E ω s s' ∨ Votes s s') ⟨[], [], [], [], []⟩ s ∧ UsedAndShown s := by
  obtain ⟨ω, h⟩ := armed H E roomy_four ∅ []
  obtain ⟨s, name, U, r, s1, os, σ, l, A⟩ := h _ (fun _ _ x => x) (.inl (listing_le roomy_four _))
  obtain ⟨o₁, o₂, o₃, rfl⟩ := List.length_eq_three.1 A.three
  obtain ⟨P, -, -, -, a, la, -, -, ta, q⟩ := A.full roomy_four
  set b := whole ω (.sign name 0 1) (listing #(honest four) ∅)
  obtain ⟨c, lc, mc, -, tc, qc⟩ := each_member (Nx := fun s s' => Next gyre H E ω s s' ∨ Votes s s') (Γ := gyre) (H := H) (E := E)
    (ω := ω) (Q := fun j s => (j, b.sid, Statement.vote) ∈ s.said) (b := fun j => { b.proc _ j with halted := true }) (fun _ => rfl)
    (fun _ _ _ m h => m.said h) (fun s' j _ n _ _ _ hn => ⟨_, .single (.inr ⟨n, _, b.M, ⟨hn, rfl⟩, rfl⟩),
      mono_of (List.subset_cons_self ..) rfl (fun _ h => h) rfl, List.mem_cons_self .., rfl⟩) ta
  have h0 : (0 : Party four) ∈ honest four := by decide
  obtain ⟨n, -, hn, -⟩ := tc 0 h0
  obtain ⟨k, hk⟩ := (q 0 h0).2
  refine ⟨ω, _, ((Relation.ReflTransGen.mono (fun _ _ => Or.inl) _ _ (l.trans la)).trans lc).tail (.inl (next_disclose ⟨hn, rfl⟩
    (qc 0 h0) (roomy_four.quorum.trans (card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, ?_, .inr (qc i hi)⟩)))),
    b.sid, _, k, 0, mc.first hk, List.mem_cons_self ..⟩
  obtain ⟨n, e, -⟩ := tc i hi
  exact Option.isSome_iff_exists.2 ⟨n, e⟩
/-- A step in which a statement counts from members that did not make it, as with a tag that is reflected or forged. -/
def Forges (s s' : State p) : Prop := ∃ l, s' = { s with said := l ++ s.said }
theorem Armed.forged (hp : Roomy p) {X m s name U r s1 os σ} (h : Armed H E ω X m s name U r s1 os σ) {j} (hj : j ∈ honest p) {s'}
    (mono : Mono gyre H E ω s s') (a : At (listing #(honest p) X) s' {j} ((whole ω (.sign name 0 1) (listing #(honest p) X)).proc U))
    (m' : Bytes) : ∃ s'', Relation.ReflTransGen (fun s s' => Next gyre H E ω s s' ∨ Forges s s') s' s'' ∧ Mono gyre H E ω s' s'' ∧
      Frame (listing #(honest p) X) {j} s' s'' ∧ At (listing #(honest p) X) s'' {j}
        ((whole ω (.sign name 0 1) (listing #(honest p) X)).proc (U ++ [.message m'] ++ [.echoed])) := by
  set b := whole ω (.sign name 0 1) (listing #(honest p) X)
  let V : View p := .dealt b.D b.h :: (U ++ [.message m'])
  let s₀ : State p := { s' with said := (honest p).toList.map (·, b.sid, .vouch V) ++ s'.said }
  have m₀ : Mono gyre H E ω s' s₀ := mono_of (List.subset_append_right ..) rfl (fun _ h => h) rfl
  have said {i} (hi : i ∈ honest p) : (i, b.sid, Statement.vouch V) ∈ s₀.said :=
    List.mem_append_left _ (List.mem_map.2 ⟨i, mem_toList.2 hi, rfl⟩)
  have k : Keyed gyre H E ω b.task {j} s₀ := fun _ _ _ e => ⟨(h.keyed _ _ _ e).1, fun i hi =>
    (mono.trans m₀).stored ((h.keyed _ _ _ e).2 i (mem_singleton.1 hi ▸ hj))⟩
  have h1 : (sharing gyre H E ω b.sid (.dealt b.D b.h :: U)).1.map (eval 0) = _ := h.node.trans (spend_none _ _ _ _ _ _ 1 (by simp))
  have h2 := (clear_append (H := H) (E := E) (ω := ω) b U [.message m']).1
  rw [h1] at h2
  generalize hc : (sharing gyre H E ω b.sid (.dealt b.D b.h :: U)).1 = c at h1
  generalize hd : (sharing gyre H E ω b.sid (.dealt b.D b.h :: (U ++ [.message m']))).1 = d at h2
  obtain ⟨c, rfl⟩ : ∃ c', c = .ask c' := by cases c <;> first | exact ⟨_, rfl⟩ | cases h1
  obtain ⟨d, rfl⟩ : ∃ d', d = .echo d' := by cases d <;> first | exact ⟨_, rfl⟩ | cases h2
  obtain ⟨s₁, l₁, m₁, f₁, t₁, -⟩ := (all_next b k (s := s₀) a (.message m') fun s' _ k' j hj n A =>
    next_message A rfl _ (node_is b gyreGood k' hj hc)).then fun s₁ m₁ a₁ => all_next b (k.mono m₁) a₁ .echoed
      fun s' m₂ k' i hi n A => next_pass A rfl (node_is b gyreGood k' hi hd)
        ((m₁.trans m₂).said (said (mem_singleton.1 hi ▸ hj))) (hp.quorum.trans (card_le_card fun x hx =>
          mem_filter.2 ⟨mem_univ _, by simp [b, whole, listing, hx], .inr ((m₁.trans m₂).said (said hx))⟩))
  exact ⟨s₁, .head (.inr ⟨_, rfl⟩) (.mono (fun _ _ => Or.inl) _ _ l₁), m₀.trans m₁, f₁, t₁⟩
/-- Control: if a statement may count from a member that did not make it, two honest members pass different messages. -/
theorem no_sender : ∃ (ω : Coins four) (s : State four),
    Relation.ReflTransGen (fun s s' => Next gyre H E ω s s' ∨ Forges s s') ⟨[], [], [], [], []⟩ s ∧ Split s := by
  obtain ⟨ω, h⟩ := armed H E roomy_four ∅ []
  obtain ⟨s, name, U, r, s1, os, σ, l, A⟩ := h _ (fun _ _ x => x) (.inl (listing_le roomy_four _))
  have s1 : ({0} : Finset (Party four)) ⊆ honest four := by decide
  have s2 : ({1} : Finset (Party four)) ⊆ honest four := by decide
  obtain ⟨a, la, ma, fa, ta⟩ := A.forged H E roomy_four (j := 0) (by decide) (.refl _) (A.here.sub s1) []
  have t2 := (A.here.sub s2).frame (A.here.sub s1) (by decide) fa
  obtain ⟨b, lb, -, fb, tb⟩ := A.forged H E roomy_four (j := 1) (by decide) ma t2 [0]
  exact ⟨ω, b, (Relation.ReflTransGen.mono (fun _ _ => Or.inl) _ _ l).trans (la.trans lb), _, _ :: U, [], [0], 0, 1, by simp,
    ⟨_, At.member (b := whole ω _ _) (ta.frame t2 (by decide) fb) (by decide), rfl⟩, _, At.member (b := whole ω _ _) tb (by decide), rfl⟩
end Gyre.Engine.Witness
