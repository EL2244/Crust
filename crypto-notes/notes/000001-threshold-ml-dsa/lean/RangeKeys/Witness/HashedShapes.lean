import RangeKeys.Witness.HashedShapesStatement
import RangeKeys.Witness.HashedRun
import RangeKeys.Witness.Shapes
/-! # Proofs of the witnesses and the control for digests and shapes -/
set_option exponentiation.threshold 600
noncomputable section
namespace RangeKeys.HashedShapes.Play
open Common ShortLived RangeKeys.Hashed Classical Finset Function Witness Progress
open RangeKeys.Lists (bare bareDealing SignsUnder)
open Shapes (Shape Kinds)
open Hashed.Play hiding Last lastOf odds Wins stranger Unbound Served Reaches RunAtRows Actor Still turn turns after sem_turn sem_turns
  sem_vouch sem_open at_last unbound reaches runAtRows fit_on sem_stranger jobAt deskMove network Done Signs Lives sem_plays ends network_signs lives
variable {G : Setting} {B : Book G} {Z : Kinds} {α : Type} {g : Functions B (Z.dealing G)} {a : Rho × Mat} {sk : Fin B.n → G.Γ.SK}
  {κ : Fin G.U} {S : Finset (Party G)} {T : Shape (bare G)}

abbrev Actor (B : Book G) (Z : Kinds) := Prog (Move B Z) Move.Reply
theorem at_last {𝒜 : Adversary B Z} {P : Last B → Prop}
    (h : ∀ k : Fin B.n → G.Γ.PK × G.Γ.SK, (∀ j, k j ∈ (fixed (hashAt g) G.Γ.keygen).support) →
      ∀ r ∈ (Hashed.Play.sem g (host a) (fun j => (k j).2) (𝒜 (a, fun j => (k j).1)) .empty).support,
      ∀ ok ∈ (fixed (hashAt g) (Hashed.passes a (fun j => (k j).1) r.1 (listAt g (.inl r.1.L)))).support, P ⟨r.1, ok, r.2⟩) :
    At g P (lastOf a 𝒜) := at_end (mk := Last.mk) h
theorem agrees (𝒜 : Adversary B Z) : odds Wins 𝒜 = chance 𝒜 := by
  simp only [odds, chance, game, lastOf, _root_.map_bind, map_pure]; rfl
theorem sem_stranger (L : Members B) (who σ pub s) :
    Hashed.Play.sem g (host a) sk (stranger L who σ (a, pub)) s = .pure (strange (hashAt g) a L who fun _ => σ, s) := rfl
theorem unbound : Unbound := by
  refine fun G B Z => ⟨agrees, fun L who σ => ?_⟩
  intro 𝒜
  refine ⟨⟨fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, fun _ _ _ _ => le_rfl⟩,
    fun _ => ⟨(by decide : 1 ≤ 3), fun _ => ⟨(by decide : 1 ≤ 2), fun _ => ⟨(le_rfl : 1 ≤ 1), fun _ => trivial⟩⟩⟩,
    fun hL all => ?_, fun bad => ?_⟩ <;> rw [← agrees]
  · refine rate_one (p := (lastOf · 𝒜)) fun g a => at_last fun k _ r hr ok hok => ?_
    rw [sem_stranger] at hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    obtain ⟨ok', h, rfl⟩ := passes_cases hok
    refine .inl ⟨⟨hL, strange_passes (fun _ _ _ => by rw [all]; rfl) ok' h⟩, ?_⟩
    exact (card_eq_zero.2 (filter_eq_empty_iff.2 fun _ _ z => z.1)).trans_lt Nat.one_pos
  · refine rate_zero (p := (lastOf · 𝒜)) fun g a => at_last fun k _ r hr ok hok => ?_
    rw [sem_stranger] at hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact fun z => z.elim (fun z => passes_fails bad (fun _ => rfl) ok hok z.1) id

/-! ## The run -/
theorem fixed_seen (p : O (small B κ S T) α) : fixed (lotsAt g) ((p.via Full.route).via
    (Shapes.common (Y := marked B S) (sh := fun _ => T) κ)) = fixed (seen g κ S T) p := by
  rw [Common.via_via]
  exact fixed_via (lotsAt g) (fun z => by cases z <;> rfl) p
def turn (κ : Fin G.U) (S) (T : Shape (bare G)) (l : Party G) (x : Ask (small B κ S T)) : Actor B Z (Option (Option x.Value)) :=
  call (Move.turn κ S T (.ask l x))
/-- Sends the requests of a schedule in turn. -/
def turns (κ : Fin G.U) (S) (T : Shape (bare G)) : List (Witness.Turn (small B κ S T)) → Actor B Z Unit
  | [] => pure ()
  | t :: ts => turn κ S T t.1 t.2.1 >>= fun _ => turns κ S T ts
theorem sem_turn {s : State B} (o : s.form κ = some T ∧ (s.opened κ).map (·.1.bad) = some S) {l : Party G} {x : Ask (small B κ S T)}
    (hl : l ∉ (small B κ S T).C) {r st} (h : Gives (seen g κ S T) ((act (s.steps κ S T).1 κ l a x).via (real a.2)) (r, st)) :
    Hashed.Play.sem g (host a) sk (turn κ S T l x) s = .pure (some r, s.after (Z := Z) κ S T (.ask l x) (st, (s.steps κ S T).2)) := by
  have e : ((RangeKeys.host (G := small B κ S T) a (.ask κ l x) (s.steps κ S T).1).via (RangeKeys.below a.2 fun _ => ())) =
      (act (s.steps κ S T).1 κ l a x).via (real a.2) := by
    rw [RangeKeys.host, if_neg hl, Common.via_via]
    exact congrArg (Prog.via · _) (funext fun y => Common.via_call ..)
  rw [Hashed.Play.sem, turn, serve_call, host, if_pos o, Common.via_map, Hop.fixed_map, fixed_lots, Full.host, Common.via_map, Hop.fixed_map,
    fixed_seen, e, h, PMF.pure_map, PMF.pure_map]
theorem sem_turns {ts st st'} (r : Witness.Runs (seen g κ S T) a κ ts st st') {s : State B}
    (o : s.form κ = some T ∧ (s.opened κ).map (·.1.bad) = some S) (e : (s.steps κ S T).1 = st) :
    ∃ s', (∀ sk, Hashed.Play.sem g (host a) sk (turns (Z := Z) κ S T ts) s = .pure ((), s')) ∧ (s'.steps κ S T).1 = st' ∧
      s'.form = s.form ∧ s'.opened = s.opened ∧ s'.clash = s.clash ∧ s.passed ⊆ s'.passed ∧
      (∀ t ∈ ts, ∀ v, t.2.1 = .open v → (κ, v) ∈ s'.passed) ∧
      ∀ y ∈ s'.passed, y ∈ s.passed ∨ y.1 = κ ∧ ∃ t ∈ ts, released t.2.1 = some y.2 := by
  induction r generalizing s with
  | nil st => exact ⟨s, fun _ => rfl, e, rfl, rfl, rfl, subset_rfl, fun _ h => (by cases h), fun _ => .inl⟩
  | @cons l x y rest s₀ s₁ s₂ hl h1 _ ih =>
    subst e
    obtain ⟨s', a1, a2, b1, a3, a4, a5, a6, a7⟩ := ih (s := s.after (Z := Z) κ S T (.ask l x) (s₁, (s.steps κ S T).2)) o
      (by simp only [State.after, update_self])
    refine ⟨s', fun sk => (Hashed.Play.sem_then (sem_turn o hl h1) _).trans (a1 sk), a2, b1, a3, a4, Set.subset_union_left.trans a5,
      fun t ht v c => ?_, fun z hz => ?_⟩
    · rcases List.mem_cons.1 ht with rfl | ht
      · obtain rfl : x = .open v := c
        exact a5 (.inr ⟨rfl, rfl, hl, Lists.Run.open_holds h1⟩)
      · exact a6 t ht v c
    · rcases a7 z hz with (u | u) | ⟨u, t, ht, e⟩
      exacts [.inl u, .inr ⟨u.1, _, List.mem_cons_self, released_of u.2⟩, .inr ⟨u, t, List.mem_cons_of_mem _ ht, e⟩]
/-- All but the notes of signed vouches stay. -/
def Still (s s' : State B) : Prop :=
  s'.opened = s.opened ∧ s'.form = s.form ∧ s'.steps = s.steps ∧ s'.passed = s.passed ∧ s'.clash = s.clash
theorem sem_vouch {s : State B} {x : Start B} {i j pk} (o : s.opened κ = some x) (hj : x.1.1 i = some j) (fo : s.form κ = some T)
    (hv : (i, pk.encode ++ B.code (B.inner κ x.1.bad)) ∈ (s.steps κ x.1.bad T).1.vouched) :
    ∀ r ∈ (Hashed.Play.sem g (host a) sk (call (Move.vouch κ i pk)) s).support,
      r.1 ∈ (fixed (hashAt g) (G.Γ.sign (sk j) (B.str (listAt g (.inl x.1)) pk x.2.1))).support ∧ Still s r.2 ∧
        r.2.signed = ⟨j, .inl x.1, listAt g (.inl x.1), pk, x.2.1, some (κ, i)⟩ :: s.signed := by
  intro r hr
  have : ∃ T' ∈ s.form κ, (i, pk.encode ++ B.code (B.inner κ x.1.bad)) ∈ (s.steps κ x.1.bad T').1.vouched := ⟨T, fo, hv⟩
  rw [Hashed.Play.sem, serve_call] at hr
  simp only [host, o, Option.bind_some, hj, Option.map_some, this, if_true] at hr
  obtain ⟨v, u, rfl⟩ := fixed_signs _ j _ _ _ _ _ r hr
  exact ⟨u, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
theorem fit_on (h1 : 1 ≤ G.N) (h2 : G.N ≤ 128) (hS : #S ≤ G.f) (κ T) : ∃ E, (small B κ S T).Fit E 0 :=
  let ⟨E, h⟩ := Hashed.Play.fit_on (B := B) h1 h2 hS κ; ⟨E, h.1, h.2, h.3, h.4⟩
attribute [local irreducible] sampleInBall PK.encode in
theorem reaches : Reaches := by
  intro G B Z x T h1 h2 hx hm hT g a κ g' π v msg mu ct c well hk hn hon hsum hv hB s y W z h hmu hc n1 n2 n3
  have bad : (small B κ x.1.bad T).C = x.1.bad := bad_mark (B := B) κ _
  obtain ⟨E, hG⟩ := fit_on (B := B) h1 h2 hx.1 κ T
  obtain ⟨dealt, spare, ko, s₁, r₁, -, -, ready, -, fresh⟩ := makesKey _ E 0 hG g' a κ π [] hk
    (fun i hi hb => hon i hi (bad ▸ hb)) hsum
  obtain ⟨o, rfl⟩ := challenge_ball hc
  obtain ⟨no, zs, s₂, r₂, -, -, ready', last⟩ := Progress.answers _ E 0 hG g' a κ π s₁ v msg mu ct _ hn ready hv hmu hc fun l hl =>
    ⟨congrFun (fresh l hl).2.1 v, congrFun (fresh l hl).2.2 v, fun j =>
      (load_le (v := v) (o := o) (congrArg (update · v _) (fresh l hl).2.2) le_rfl j).trans (room_of hB)⟩
  obtain ⟨σ₀⟩ := Lists.Run.sig_some well
  obtain ⟨K, hK, ht⟩ := exists_subset_card_eq (s := (small B κ x.1.bad T).Cᶜ) (n := G.D)
    (le_trans (by unfold Setting.D; show G.f + 1 ≤ 2 * G.f + 1; omega) (many_honest hG))
  let who : Fin G.D ↪ Party G := (K.orderEmbOfFin ht).toEmbedding
  have honest (i) : who i ∉ (small B κ x.1.bad T).C := mem_compl.1 (hK (orderEmbOfFin_mem _ ht i))
  choose id hid using fun i => Option.ne_none_iff_exists'.1 fun c : x.1.1 (who i) = none =>
    honest i (by rw [bad]; exact mem_filter.2 ⟨mem_univ _, c⟩)
  let pk := PK.of a (image a.2 s)
  obtain ⟨s₀, first, o₀, f₀, e₀, c₀, p₀⟩ : ∃ s₀ : State B, (∀ sk, Hashed.Play.sem g (host a) sk
      ((call (Move.open x) : Actor B Z _) >>= fun _ => call (Move.shape κ T)) .empty = .pure ((), s₀)) ∧ s₀.opened κ = some x ∧
      s₀.form κ = some T ∧ (s₀.steps κ x.1.bad T).1 = .empty ∧ ¬ s₀.clash ∧ s₀.passed = ∅ := by
    refine ⟨_, fun _ => rfl, (congrFun (begin_none hx hm _) _).trans (update_self ..), ?_, rfl, by simp [State.empty], rfl⟩
    show Forms.set (fun _ => none) κ T κ = _
    rw [Forms.set, if_pos ⟨rfl, hT⟩]; exact update_self ..
  obtain ⟨ts, s₃, run, e₃, o₃, f₃, c₃, opened, only⟩ : ∃ ts s₃,
      (∀ sk, Hashed.Play.sem g (host a) sk (turns (Z := Z) κ x.1.bad T ts) s₀ = .pure ((), s₃)) ∧ (s₃.steps κ x.1.bad T).1 = s₂ ∧
      s₃.opened κ = some x ∧ s₃.form κ = some T ∧ ¬ s₃.clash ∧ (κ, v) ∈ s₃.passed ∧ ∀ y ∈ s₃.passed, y = (κ, v) := by
    obtain ⟨s₃, b1, b2, b0, b3, b4, -, b6, b7⟩ := sem_turns (Z := Z) (r₁.append r₂) (s := s₀) ⟨f₀, by rw [o₀]; rfl⟩ e₀
    refine ⟨_, s₃, b1, b2, b3 ▸ o₀, b0 ▸ f₀, b4 ▸ c₀, b6 ⟨who 0, .open v, no (who 0)⟩ ?_ v rfl, fun y hy => ?_⟩
    · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.2 ⟨who 0, mem_hs.2 (honest 0), rfl⟩)))
    · obtain ⟨u, t, ht, e⟩ := (b7 y hy).resolve_left (by rw [p₀]; exact fun c => c)
      refine Prod.ext u ?_
      simp only [List.mem_append, List.mem_map] at ht
      rcases ht with ((((((⟨l, -, rfl⟩ | ⟨l, -, rfl⟩) | ⟨l, -, rfl⟩) | ⟨l, -, rfl⟩) | ⟨l, -, rfl⟩) | ⟨l, -, rfl⟩) | ⟨l, -, rfl⟩) |
        (⟨l, -, rfl⟩ | ⟨l, -, rfl⟩) | ⟨l, -, rfl⟩
      case inl.inl.inl.inl.inl.inl.inr => unfold Progress.taking at e; split at e <;> cases e
      all_goals first | exact (Option.some.inj e).symm | cases e
  have grow := (runs_le r₂).vouched
  have sig : fixed (hashAt g) (accepts call 55 pk msg ⟨ct, z, h⟩ : P Prop) = .pure True :=
    (fixed_via g' (h := hash) (u := hashAt g) (fun _ => rfl) (accepts call 55 pk msg ⟨ct, z, h⟩)).symm.trans
      ((Progress.signs _ g' a κ π v msg mu ct _).2 hmu hc n1 n2 n3)
  clear r₁ r₂ n1 n2 n3 hc hmu
  clear_value h z W
  refine ⟨fun _ => (call (Move.open x) >>= fun _ => call (Move.shape κ T)) >>= fun _ => turns κ x.1.bad T ts >>= fun _ =>
    (each G.D fun i => call (Move.vouch κ (who i) pk)) >>= fun o =>
      pure ⟨x.1, x.2.1, pk, who, fun i => (o i).getD σ₀, msg, [⟨ct, z, h⟩]⟩, at_last fun k keys r hr ok hok => ?_⟩
  rw [Hashed.Play.sem_then (first _), Hashed.Play.sem_then (run _), Hashed.Play.sem_bind] at hr
  obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨e1, e2⟩ := Hashed.Play.sem_each (I := Still s₃) (P := fun i o => o ∈ (fixed (hashAt g)
      (G.Γ.sign (k (id i)).2 (B.str (listAt g (.inl x.1)) pk x.2.1))).support) (fun i s hs r hr => by
    obtain ⟨p, q, -⟩ := sem_vouch (hs.1 ▸ o₃) (hid i) (hs.2.1 ▸ f₃) (by rw [hs.2.2.1, e₃]; exact grow _ (fresh _ (honest i)).1) r hr
    exact ⟨⟨q.1.trans hs.1, q.2.1.trans hs.2.1, q.2.2.1.trans hs.2.2.1, q.2.2.2.1.trans hs.2.2.2.1, q.2.2.2.2.trans hs.2.2.2.2⟩, p⟩)
    ⟨rfl, rfl, rfl, rfl, rfl⟩ u hu
  obtain ⟨-, noted⟩ := Hashed.Play.sem_each_notes (I := Still s₃) (fun s : State B => s.signed)
      (N := fun i r => r.origin = some (κ, who i) ∧ r.pk = pk) (fun i s hs r hr => by
    obtain ⟨-, q, n⟩ := sem_vouch (hs.1 ▸ o₃) (hid i) (hs.2.1 ▸ f₃) (by rw [hs.2.2.1, e₃]; exact grow _ (fresh _ (honest i)).1) r hr
    exact ⟨⟨q.1.trans hs.1, q.2.1.trans hs.2.1, q.2.2.1.trans hs.2.2.1, q.2.2.2.1.trans hs.2.2.2.1, q.2.2.2.2.trans hs.2.2.2.2⟩,
      n ▸ List.subset_cons_self .., _, n ▸ List.mem_cons_self, rfl, rfl⟩) ⟨rfl, rfl, rfl, rfl, rfl⟩ u hu
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  have held : (κ, v) ∈ u.2.held a ⟨x.1, x.2.1, pk, who, fun i => (u.1 i).getD σ₀, msg, [⟨ct, z, h⟩]⟩ := by
    have lt : v < T.L := hv.trans_le (min_le_left _ _)
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_range.2 (lt.trans_le T.nonces)⟩, e1.2.2.2.1 ▸ opened, ⟨x.2.2, e1.1 ▸ o₃⟩,
      T, e1.2.1 ▸ f₃, ?_⟩
    show (κ, v) ∈ (u.2.steps κ x.1.bad T).1.heldOn a pk msg
    rw [e1.2.2.1, e₃]
    have all : ∀ j ∉ (small B κ x.1.bad T).C, (s₂.proc κ j).plan = some π ∧ (s₂.proc κ j).req v = some ⟨msg, mu, _⟩ := fun j hj =>
      ⟨(ready' j hj).1, by rw [last j hj]; exact update_self ..⟩
    have hl := honest 0
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_range.2 lt⟩, who 0, π, _, _,
      ⟨(all _ hl).1, (all _ hl).2, quorum_all fun j hj => ⟨(all j hj).1, _, (all j hj).2, rfl, rfl⟩⟩, rfl, (ready' _ hl).2, rfl⟩
  have fin : ok := by
    obtain ⟨ok', t, rfl⟩ := passes_cases hok
    refine ⟨hx, trusting_one (f := ⟨x.1, x.2.1, pk, who, fun i => (u.1 i).getD σ₀, msg, [⟨ct, z, h⟩]⟩) (σ := ⟨ct, z, h⟩) rfl rfl
      (fun i j c => ?_) sig ok' t⟩
    obtain rfl : id i = j := Option.some.inj ((hid i).symm.trans c)
    obtain ⟨σ, e3, e4⟩ := well _ (keys _) _ _ (e2 i)
    dsimp only
    rw [e3]; exact e4
  refine ⟨fin, rfl, rfl, fun i => bad ▸ honest i, rfl, rfl, rfl, e1.1 ▸ o₃, e1.2.1 ▸ f₃,
    eq_singleton_iff_unique_mem.2 ⟨held, fun y hy => only y (e1.2.2.2.1 ▸ (mem_filter.1 hy).2.1)⟩,
    fun f => f.elim (fun f => ?_) fun f => c₃ (e1.2.2.2.2 ▸ f), noted, fun l hl => ?_⟩
  · have few : #(u.2.held a ⟨x.1, x.2.1, pk, who, fun i => (u.1 i).getD σ₀, msg, [⟨ct, z, h⟩]⟩) < 1 := f.2
    exact few.not_ge (card_pos.2 ⟨_, held⟩)
  · show ((u.2.steps κ x.1.bad T).1.proc κ l).known v ≠ none
    rw [e1.2.2.1, e₃, last l (show l ∉ (small B κ x.1.bad T).C by rw [bad]; exact hl)]
    simp

/-! ## Positive chance at the rows, and the premises -/
theorem sem_plays {p : Drive.Line (small B κ S T) α} {st x st' R} (h : Drive.Plays (seen g κ S T) a κ p st x st' R) {s : State B}
    (o : s.form κ = some T ∧ (s.opened κ).map (·.1.bad) = some S) (e : (s.steps κ S T).1 = st) :
    ∃ s', (∀ sk, Hashed.Play.sem g (host a) sk (p.via (deskMove (Z := Z) κ S T)) s = .pure (x, s')) ∧ (s'.steps κ S T).1 = st' ∧
      s'.form = s.form ∧ s'.opened = s.opened ∧ s'.clash = s.clash ∧ s'.passed = s.passed ∪ {y | y.1 = κ ∧ y.2 ∈ R} := by
  induction h generalizing s with
  | ret x st => exact ⟨s, fun _ => rfl, e, rfl, rfl, rfl, by simp⟩
  | @hash y k _ _ _ _ _ ih =>
    obtain ⟨s', a1, a2⟩ := ih o e
    exact ⟨s', fun sk => (Hashed.Play.sem_then (p := call (Move.hash y)) (x := g (.inl (.h y))) (s' := s) rfl _).trans (a1 sk), a2⟩
  | @commit l op k _ _ _ _ _ ih =>
    obtain ⟨s', a1, a2⟩ := ih o e
    exact ⟨s', fun sk => (Hashed.Play.sem_then (p := call (Move.commit (κ, l.1, T.number l.2) op))
      (x := g (.inl (.g (κ, l.1, T.number l.2) op))) (s' := s) rfl _).trans (a1 sk), a2⟩
  | @ask l y r k _ s₁ _ _ R hl h1 _ ih =>
    subst e
    obtain ⟨s', a1, a2, a0, a3, a4, a5⟩ := ih (s := s.after (Z := Z) κ S T (.ask l y) (s₁, (s.steps κ S T).2)) o
      (by simp only [State.after, update_self])
    refine ⟨s', fun sk => (Hashed.Play.sem_then (p := turn κ S T l y) (sem_turn o hl h1) _).trans (a1 sk), a2, a0, a3, a4,
      a5.trans (Set.ext fun z => ?_)⟩
    simp only [State.after, Set.mem_union, Set.mem_ofPred_eq, Drive.passes_iff hl h1]
    tauto
/-- The last part of the network: the vouches and the output. -/
theorem ends {x : Start B} (hx : x.1.Sound) (well : SignsUnder G (hashAt g)) {who : Fin G.D ↪ Party G} (honest : ∀ i, who i ∉ x.1.bad)
    {pk msg σ σ₀ v} {s : State B} (o : s.opened κ = some x) (fo : s.form κ = some T) (vouched : ∀ l ∉ (small B κ x.1.bad T).C,
      (l, pk.encode ++ B.code (B.inner κ x.1.bad)) ∈ (s.steps κ x.1.bad T).1.vouched) (hA : pk.A = a.2)
    (sig : fixed (hashAt g) (accepts call 55 pk msg σ : P Prop) = .pure True)
    (held : (κ, v) ∈ (s.steps κ x.1.bad T).1.heldOn a pk msg) (only : s.passed = ∅ ∪ {y | y.1 = κ ∧ y.2 ∈ ({v} : Set ℕ)})
    {k : Fin B.n → G.Γ.PK × G.Γ.SK} (keys : ∀ j, k j ∈ (fixed (hashAt g) G.Γ.keygen).support) :
    ∀ r ∈ (Hashed.Play.sem g (host a) (fun j => (k j).2) (do
      let o : Fin G.D → Option G.Γ.Sig ← each G.D fun k => call (Move.vouch κ (who k) pk)
      pure ⟨x.1, x.2.1, pk, who, fun k => (o k).getD σ₀, msg, [σ]⟩ : Actor B Z (Hashed.Forgery B)) s).support,
      (∀ ok ∈ (fixed (hashAt g) (Hashed.passes a (fun j => (k j).1) r.1 (listAt g (.inl r.1.L)))).support, ok) ∧ Still s r.2 ∧
        (∃ o, r.1 = ⟨x.1, x.2.1, pk, who, o, msg, [σ]⟩) ∧ r.2.held a r.1 = {(κ, v)} ∧
        ∀ i, ∃ n ∈ r.2.signed, n.origin = some (κ, who i) ∧ n.pk = pk := by
  have bad : (small B κ x.1.bad T).C = x.1.bad := bad_mark (B := B) κ _
  choose id hid using fun i => Option.ne_none_iff_exists'.1 fun c : x.1.1 (who i) = none => honest i (mem_filter.2 ⟨mem_univ _, c⟩)
  have step (i) (s' : State B) (hs : Still s s') := sem_vouch (g := g) (a := a) (sk := fun j => (k j).2) (pk := pk) (hs.1 ▸ o) (hid i)
    (hs.2.1 ▸ fo) (by rw [hs.2.2.1]; exact vouched _ (by rw [bad]; exact honest i))
  intro r hr
  rw [Hashed.Play.sem_bind] at hr
  obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨e1, e2⟩ := Hashed.Play.sem_each (I := Still s) (P := fun i o => o ∈ (fixed (hashAt g)
      (G.Γ.sign (k (id i)).2 (B.str (listAt g (.inl x.1)) pk x.2.1))).support) (fun i s hs r hr => by
    obtain ⟨p, q, -⟩ := step i s hs r hr
    exact ⟨⟨q.1.trans hs.1, q.2.1.trans hs.2.1, q.2.2.1.trans hs.2.2.1, q.2.2.2.1.trans hs.2.2.2.1, q.2.2.2.2.trans hs.2.2.2.2⟩, p⟩)
    ⟨rfl, rfl, rfl, rfl, rfl⟩ u hu
  obtain ⟨-, noted⟩ := Hashed.Play.sem_each_notes (I := Still s) (fun s : State B => s.signed)
      (N := fun i r => r.origin = some (κ, who i) ∧ r.pk = pk) (fun i s hs r hr => by
    obtain ⟨-, q, n⟩ := step i s hs r hr
    exact ⟨⟨q.1.trans hs.1, q.2.1.trans hs.2.1, q.2.2.1.trans hs.2.2.1, q.2.2.2.1.trans hs.2.2.2.1, q.2.2.2.2.trans hs.2.2.2.2⟩,
      n ▸ List.subset_cons_self .., _, n ▸ List.mem_cons_self, rfl, rfl⟩) ⟨rfl, rfl, rfl, rfl, rfl⟩ u hu
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  refine ⟨fun ok hok => ?_, e1, ⟨_, rfl⟩, eq_singleton_iff_unique_mem.2 ⟨?_, fun y hy => ?_⟩, noted⟩
  · obtain ⟨ok', t, rfl⟩ := passes_cases hok
    refine ⟨hx, trusting_one (f := ⟨x.1, x.2.1, pk, who, fun i => (u.1 i).getD σ₀, msg, [σ]⟩) (σ := σ) rfl hA (fun i j c => ?_) sig ok' t⟩
    obtain rfl : id i = j := Option.some.inj ((hid i).symm.trans c)
    obtain ⟨σ, e3, e4⟩ := well _ (keys _) _ _ (e2 i)
    dsimp only
    rw [e3]; exact e4
  · have lt : v < T.L := mem_range.1 (mem_product.1 (mem_filter.1 held).1).2
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_range.2 (lt.trans_le T.nonces)⟩, e1.2.2.2.1 ▸ only ▸ .inr ⟨rfl, rfl⟩,
      ⟨x.2.2, e1.1 ▸ o⟩, T, e1.2.1 ▸ fo, e1.2.2.1 ▸ held⟩
  · have := (only ▸ e1.2.2.2.1 ▸ (mem_filter.1 hy).2.1 :).resolve_left fun c => c
    exact Prod.ext this.1 this.2
attribute [local irreducible] sampleInBall PK.encode Drive.drive Drive.Job.sig in
theorem network_signs : Signs := by
  intro G B Z x T h1 h2 hx hm hT g a j σ₀ κ ok well quiet
  have bad : (small B κ x.1.bad T).C = x.1.bad := bad_mark (B := B) κ _
  obtain ⟨E, hG⟩ := fit_on (B := B) h1 h2 hx.1 κ T
  obtain ⟨s₂, run, held, charged, vouched⟩ := Drive.drive_passes (g := seen g κ x.1.bad T) (a := a) (κ := κ) hG _ ok
  obtain ⟨s₀, first, o₀, f₀, e₀, c₀, p₀⟩ : ∃ s₀ : State B, (∀ sk, Hashed.Play.sem g (host a) sk (do
      call (Move.open x)
      let d : Dig ← call (Move.name (.list (.inl x.1))); let n : Dig ← call (Move.name (.session (d, x.2)))
      call (Move.shape (B.index n) T); pure (B.index n) : Actor B Z _) .empty = .pure (κ, s₀)) ∧ s₀.opened κ = some x ∧
      s₀.form κ = some T ∧ (s₀.steps κ x.1.bad T).1 = .empty ∧ ¬ s₀.clash ∧ s₀.passed = ∅ := by
    refine ⟨_, fun _ => rfl, (congrFun (begin_none hx hm _) _).trans (update_self ..), ?_, rfl, by simp [State.empty], rfl⟩
    show Forms.set (fun _ => none) κ T κ = _
    rw [Forms.set, if_pos ⟨rfl, hT⟩]; exact update_self ..
  obtain ⟨s₃, run', e₃, f₃, o₃, c₃, only⟩ := sem_plays (Z := Z) run (s := s₀) ⟨f₀, by rw [o₀]; rfl⟩ e₀
  subst e₃
  have honest (i) : j.K i ∉ x.1.bad := bad ▸ ok.honest i
  refine at_last fun k keys r hr ok' hok => ?_
  have go : Hashed.Play.sem g (host a) (fun j => (k j).2) (network x T j σ₀ (a, fun j => (k j).1) : Actor B Z _) .empty = _ :=
    (Hashed.Play.sem_then (first _) _).trans (Hashed.Play.sem_then (run' _) _)
  rw [go, Option.elim_some] at hr
  have sig := Drive.sig_passes _ quiet
  obtain ⟨b1, b2, ⟨o, b3⟩, b4, b5⟩ := ends (Z := Z) (σ₀ := σ₀) (g := g) hx well honest (o₃ ▸ o₀) (f₃ ▸ f₀) vouched rfl sig held
    (p₀ ▸ only) keys r hr
  obtain ⟨f, s⟩ := r
  obtain rfl : f = _ := b3
  have ch := b2.2.2.1 ▸ charged
  refine ⟨b1 _ hok, rfl, rfl, honest, rfl, rfl, rfl, b2.2.1 ▸ f₃ ▸ f₀, b4, ⟨b5, fun l hl => ?_⟩, ch,
    fun f => f.elim (fun f => ?_) fun f => c₀ (c₃ ▸ b2.2.2.2.2 ▸ f)⟩
  · rw [ch l (by rw [bad]; exact hl)]; simp
  · have few := f.2
    rw [b4] at few; exact absurd few (by simp)
attribute [local irreducible] sampleInBall PK.encode Drive.drive Drive.Job.sig network Done Drive.Job.Quiet Drive.Job.Calm in
theorem lives {x : Start B} (h1 : 1 ≤ G.N) (h2 : G.N ≤ 128) (hx : x.1.Sound) (hm : 0 < B.most) (hT : T.ks = G.ks)
    (sk : ∀ y : Pair, size y.1 ≤ 1 → size y.2 ≤ 1 → ∃ u, Z.key u = y) (sn : ∀ y : Pair, size y.1 ≤ 1 → size y.2 ≤ 1 → ∃ u, Z.nonce u = y)
    (hB : 2402 ≤ G.B) (hb : 9 ≤ G.b) (hR : G.R ≤ 250000) (well : ∀ H, SignsUnder G H) (msg : Bytes) : Lives B Z x T msg := by
  obtain ⟨K, hK⟩ := Drive.some_honest h1 hx.1
  have live := T.live
  obtain ⟨d, hd⟩ := Shapes.Witnessed.deal_ok (marked B x.1.bad) (fun _ => T) (B.index 0) h1 live.2.1 (by omega) live.2.2.2
  refine ⟨⟨d.key, d.kept, G.f, K, K, 0, msg⟩, rfl, fun a g₀ s σ₀ s1 s2 => ?_⟩
  have small' (e : Party G × Lot G) : ∃ u, (if e.2.val < G.ks then Z.key else Z.nonce) u = Drive.aim (K 0) s e := by
    have := Drive.aim_small (K 0) s1 s2 e
    split; exacts [sk _ this.1 this.2, sn _ this.1 this.2]
  choose bits hbits using small'
  let g : Functions B (Z.dealing G) := fun | .inl (.draw e σ) => (bits e.2, (g₀ (.inl (.draw e σ))).2) | z => g₀ z
  let κ := nameAt g x
  obtain ⟨ok, calm⟩ := Drive.job_calm (G := small B κ x.1.bad T) (K := K) hd.2
    (fun i => by rw [show (small B κ x.1.bad T).C = x.1.bad from bad_mark (B := B) κ _]; exact hK i) live.1 live.2.2.1 hB msg
  obtain ⟨e, c⟩ := calm (seen g κ x.1.bad T) κ s s1 s2 fun e => by
    have := hbits (e.1, T.number e.2)
    simp only [Drive.aim, ← hT] at this
    exact this
  have sure := network_signs G B Z x T h1 h2 hx hm hT g a ⟨d.key, d.kept, G.f, K, K, 0, msg⟩ σ₀ ok (well _)
    (Drive.calmIsQuiet (small B κ x.1.bad T) _ a κ _ hb hR c)
  exact ⟨g, fun z hz => by
      rcases z with z | z
      · cases z <;> first | rfl | exact absurd rfl (hz _ _)
      · rfl,
    e, sure, rate_pos (p := (lastOf · _)) g a fun e he => ⟨rfl, sure e he⟩⟩
theorem kinds_dealing (G : Setting) (r : Row) (n : ℕ) :
    (⟨n, Sampler.Blocks, Sampler.shapeOf r.s1 r.s2, Sampler.shapeOf r.y1 r.y2⟩ : Kinds).dealing G = Sampler.dealing G r n := by
  simp only [Sampler.dealing, Kinds.dealing]; congr 1; funext a b; split <;> rfl
theorem runAtRows : RunAtRows := by
  intro N U L C pre w hw h1 h2 hC hL1 hL G n most reps index code hm inj B Z
  obtain ⟨⟨E, hE⟩, -⟩ := steady_met U L pre w h1 h2 hC.le
  have row : G.OnRow w := ⟨hw, rfl, rfl, rfl, rfl, rfl, hL⟩
  have ny : 1 ≤ G.ny := Nat.div_pos (by have : 1 ≤ L * ((N - 1) / 3 + 1) := Nat.mul_pos hL1 (Nat.succ_pos _); omega) h1
  obtain ⟨a1, a2, hB, hb, hR⟩ := rows_first w hw
  refine ⟨row, ?_, ⟨E, hE, hC, plain_names pre, inj⟩, ?_, fun T hT x hx msg => ?_⟩
  · rw [kinds_dealing]; exact Sampler.fits G w row reps
  · obtain ⟨T, -, -, e, -⟩ := Shapes.fits.2.1 (bare G) hL1 (by decide : 1 ≤ 16) ny (Nat.le_add_right _ 48)
    exact ⟨T, e⟩
  · exact lives (G := G) (B := B) (Z := Z) (T := T) h1 h2 hx hm hT (shape_small a1.1 a1.2) (shape_small a2.1 a2.2) hB hb hR
      (steadySigns G rfl).2 msg
theorem met : Met := by
  intro C hC row G
  have hrow : row ∈ rows := by simp [rows, row]
  obtain ⟨⟨E, hE⟩, -⟩ := Witness.met 128 (2 ^ 512) 553 C [] row hrow (by norm_num) le_rfl (by simpa using hC.le)
  have hG : G.Fit E 2002 := ⟨hE.1, hE.2, hE.3, hE.4⟩
  obtain ⟨⟨index, code, hB⟩, c, -⟩ := Hashed.met G E 2002 hG (by show #C = (128 - 1) / 3; omega) rfl 1024 (2 ^ 40) []
  obtain ⟨Z, hZ⟩ := Shapes.fits.2.2 row 8
  have onRow : G.OnRow row := ⟨hrow, rfl, rfl, rfl, rfl, rfl, le_rfl⟩
  let T : Shape (bare G) := ⟨423, 207, 16, 143, (by decide : 423 ≤ 553), le_rfl, (by decide : 143 ≤ 186), by decide,
    (by decide : 16 + (207 - 16) + (186 - 143) ≤ 1225), by decide⟩
  let T' : Shape (bare G) := ⟨553, 1225, 16, 186, le_rfl, le_rfl, (by decide : 186 ≤ 186), by decide,
    (by decide : 16 + (1225 - 16) + (186 - 186) ≤ 1225), by decide⟩
  refine ⟨_, Z, E, hB, ?_, onRow, ⟨c⟩, rfl, rfl, some_sound (by decide : 128 - (128 - 1) / 3 ≤ 1024), ?_, ?_, ?_, T, T', rfl, rfl, rfl, rfl,
    fun κ => ⟨?_, ?_⟩⟩
  · rw [hZ]; exact Sampler.fits G row onRow 8
  · simp only [Book.more, Book.added, Setting.extra, Lists.sent, G, Witness.committee]; norm_num
  · simp only [Book.more, Book.added, Setting.extra, Lists.sent, G, Witness.committee]; norm_num
  · simp only [Book.more, Book.added, Setting.extra, Lists.sent, G, Witness.committee]; norm_num
  · rw [Forms.set, if_pos ⟨rfl, rfl⟩]; exact update_self ..
  · rw [Forms.set, if_pos ⟨rfl, rfl⟩]; exact update_self ..
end RangeKeys.HashedShapes.Play
