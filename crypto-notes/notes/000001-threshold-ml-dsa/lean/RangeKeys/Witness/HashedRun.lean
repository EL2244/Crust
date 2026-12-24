import RangeKeys.Witness.Hashed
import RangeKeys.Witness.Steady
import RangeKeys.Proof.HashedTop
/-! # A run under a name that is a digest, and its positive chance at the rows -/
set_option exponentiation.threshold 600
noncomputable section
namespace RangeKeys.Hashed.Play
open Common ShortLived RangeKeys.Lists Classical Finset Function Witness Progress
variable {G : Setting} {B : Book G} {X : Full.Dealing G} {α : Type} {g : Functions B X} {a : Rho × Mat} {sk : Fin B.n → G.Γ.SK}
  {κ : Fin G.U} {S : Finset (Party G)}

/-- The functions that the steps read. -/
abbrev lotsAt (g : Functions B X) : Lists.Fixed (bare G) (bareDealing X) := fun z => g (.inl z)
theorem fixed_lots (p : Full.Code (bare G) (bareDealing X) α) : fixed g ((lots p : Upper B X α).via (below sk)) = fixed (lotsAt g) p := by
  rw [lots, Common.via_via]; exact fixed_via g (fun _ => rfl) p
def turn (κ : Fin G.U) (S : Finset (Party G)) (l : Party G) (x : Ask (B.inner κ S).on) : Actor B X (Option (Option x.Value)) :=
  call (Move.turn κ S (.ask l x))
/-- Sends the requests of a schedule in turn. -/
def turns (κ : Fin G.U) (S : Finset (Party G)) : List (Witness.Turn (B.inner κ S).on) → Actor B X Unit
  | [] => pure ()
  | t :: ts => turn κ S t.1 t.2.1 >>= fun _ => turns κ S ts
/-- The state after a request. -/
def after (X : Full.Dealing G) (s : State B) (κ : Fin G.U) (S : Finset (Party G)) (l : Party G) (x : Ask (B.inner κ S).on) (u : Full.State (B.inner κ S).on) : State B :=
  { s with steps := update s.steps (B.inner κ S) u, passed := s.passed ∪
      {y | y.1 = κ ∧ (Lists.Turn.ask l x : Steps B X κ S).Passes (s.steps (B.inner κ S)).1 κ y.2} }
theorem sem_turn {s : State B} (o : (s.opened κ).map (·.1.bad) = some S) {l : Party G} {x : Ask (B.inner κ S).on}
    (hl : l ∉ (B.inner κ S).bad) {r st}
    (h : Gives (seen (lotsAt g) (B.inner κ S)) ((act (s.steps (B.inner κ S)).1 κ l a x).via (real a.2)) (r, st)) :
    sem g (host a) sk (turn κ S l x) s = .pure (some r, after X s κ S l x (st, (s.steps (B.inner κ S)).2)) := by
  have e : ((RangeKeys.host (G := (B.inner κ S).on) a (.ask κ l x) (s.steps (B.inner κ S)).1).via (RangeKeys.below a.2 fun _ => ())) =
      (act (s.steps (B.inner κ S)).1 κ l a x).via (real a.2) := by
    rw [RangeKeys.host, if_neg hl, Common.via_via]
    exact congrArg (Prog.via · _) (funext fun y => Common.via_call ..)
  rw [sem, turn, serve_call, host, if_pos o, Common.via_map, Hop.fixed_map, fixed_lots, Full.host, Common.via_map, Hop.fixed_map,
    Run.fixed_seen, e, h, PMF.pure_map, PMF.pure_map]
  rfl
/-- The index that a request opens or answers. -/
def released {G : Setting} : Ask G → Option ℕ | .open v | .answer v _ => some v | _ => none
theorem released_of {G : Setting} {X : Full.Dealing G} {s κ l v} {x : Ask G} (h : (Lists.Turn.ask l x : Lists.Turn G X).Passes s κ v) :
    released x = some v := by
  cases x <;> first | exact h.elim | exact congrArg some h.1
theorem sem_turns {ts st st'} (r : Witness.Runs (seen (lotsAt g) (B.inner κ S)) a κ ts st st') {s : State B}
    (o : (s.opened κ).map (·.1.bad) = some S) (e : (s.steps (B.inner κ S)).1 = st) :
    ∃ s', (∀ sk, sem g (host a) sk (turns (X := X) κ S ts) s = .pure ((), s')) ∧ (s'.steps (B.inner κ S)).1 = st' ∧
      s'.opened = s.opened ∧ s'.clash = s.clash ∧ s.passed ⊆ s'.passed ∧
      (∀ t ∈ ts, ∀ v, t.2.1 = .open v → (κ, v) ∈ s'.passed) ∧
      ∀ y ∈ s'.passed, y ∈ s.passed ∨ y.1 = κ ∧ ∃ t ∈ ts, released t.2.1 = some y.2 := by
  induction r generalizing s with
  | nil st => exact ⟨s, fun _ => rfl, e, rfl, rfl, subset_rfl, fun _ h => (by cases h), fun _ => .inl⟩
  | @cons l x y rest s₀ s₁ s₂ hl h1 _ ih =>
    subst e
    obtain ⟨s', a1, a2, a3, a4, a5, a6, a7⟩ := ih (s := after X s κ S l x (s₁, (s.steps (B.inner κ S)).2)) o
      (by simp only [after, update_self])
    refine ⟨s', fun sk => (sem_then (sem_turn o hl h1) _).trans (a1 sk), a2, a3, a4, Set.subset_union_left.trans a5,
      fun t ht v c => ?_, fun z hz => ?_⟩
    · rcases List.mem_cons.1 ht with rfl | ht
      · obtain rfl : x = .open v := c
        exact a5 (.inr ⟨rfl, rfl, hl, Run.open_holds h1⟩)
      · exact a6 t ht v c
    · rcases a7 z hz with (u | u) | ⟨u, t, ht, e⟩
      exacts [.inl u, .inr ⟨u.1, _, List.mem_cons_self, released_of u.2⟩, .inr ⟨u, t, List.mem_cons_of_mem _ ht, e⟩]
theorem turns_calls (p : Start B → Prop) (ts) : (turns (X := X) κ S ts).Calls (opens p) 0 := by
  induction ts with
  | nil => trivial
  | cons t ts ih => exact ⟨le_rfl, fun _ => ih⟩
/-- A place whose step has vouched gets its identity's signature on the digest, the key and the session's terms. -/
theorem sem_vouch {s : State B} {x : Start B} {i j pk} (o : s.opened κ = some x) (hj : x.1.1 i = some j)
    (hv : (i, pk.encode ++ B.code (B.inner κ x.1.bad)) ∈ (s.steps (B.inner κ x.1.bad)).1.vouched) :
    ∀ r ∈ (sem g (host a) sk (call (Move.vouch κ i pk)) s).support,
      r.1 ∈ (fixed (hashAt g) (G.Γ.sign (sk j) (B.str (listAt g (.inl x.1)) pk x.2.1))).support ∧ Still s r.2 ∧
        r.2.signed = ⟨j, .inl x.1, listAt g (.inl x.1), pk, x.2.1, some (κ, i)⟩ :: s.signed := by
  intro r hr
  rw [sem, serve_call] at hr
  simp only [host, o, Option.bind_some, hj, Option.map_some, hv, if_true] at hr
  obtain ⟨v, u, rfl⟩ := fixed_signs _ j _ _ _ _ _ r hr
  exact ⟨u, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
theorem fit_on (h1 : 1 ≤ G.N) (h2 : G.N ≤ 128) (hS : #S ≤ G.f) (κ) : ∃ E, (B.inner κ S).on.Fit E 0 := by
  obtain ⟨T, hT, hc⟩ := exists_superset_card_eq hS (by rw [Fintype.card_fin]; unfold Setting.f; omega)
  refine ⟨(T.orderEmbOfFin hc).toEmbedding, ⟨h1, h2⟩, fun j hj => ?_, fun pk _ pk' _ e =>
    (List.append_inj e (by rw [PK.length_encode, PK.length_encode])).1, trivial, fun _ _ => trivial, fun _ _ _ => trivial⟩
  have : j ∈ Set.range (T.orderEmbOfFin hc) := by rw [range_orderEmbOfFin]; exact hT (bad_mark (B := B) κ S ▸ hj)
  exact this
attribute [local irreducible] sampleInBall PK.encode in
theorem reaches : Reaches := by
  intro G B X x h1 h2 hx hm g a κ L g' π v msg mu ct c well hk hn hon hsum hv hB s y W z h hmu hc n1 n2 n3
  have bad : L.bad = x.1.bad := bad_mark κ _
  obtain ⟨E, hG⟩ := fit_on (B := B) h1 h2 hx.1 κ
  obtain ⟨dealt, spare, ko, s₁, r₁, -, -, ready, -, fresh⟩ := makesKey L.on E 0 hG g' a κ π [] hk
    (fun i hi hb => hon i hi (bad ▸ hb)) hsum
  obtain ⟨o, rfl⟩ := challenge_ball hc
  obtain ⟨no, zs, s₂, r₂, -, -, ready', last⟩ := answers L.on E 0 hG g' a κ π s₁ v msg mu ct _ hn ready hv hmu hc fun l hl =>
    ⟨congrFun (fresh l hl).2.1 v, congrFun (fresh l hl).2.2 v, fun j =>
      (load_le (v := v) (o := o) (congrArg (update · v _) (fresh l hl).2.2) le_rfl j).trans (room_of hB)⟩
  obtain ⟨σ₀⟩ := Run.sig_some well
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq (s := L.badᶜ) (n := G.D)
    (le_trans (by unfold Setting.D; show G.f + 1 ≤ 2 * G.f + 1; omega) (many_honest hG))
  let who : Fin G.D ↪ Party G := (T.orderEmbOfFin ht).toEmbedding
  have honest (i) : who i ∉ L.bad := mem_compl.1 (hT (orderEmbOfFin_mem _ ht i))
  choose id hid using fun i => Option.ne_none_iff_exists'.1 fun c : x.1.1 (who i) = none =>
    honest i (bad ▸ mem_filter.2 ⟨mem_univ _, c⟩)
  let pk := PK.of a (image a.2 s)
  obtain ⟨s₀, first, o₀, e₀, c₀, p₀⟩ : ∃ s₀ : State B, (∀ sk, sem g (host a) sk (call (Move.open x) : Actor B X _) .empty = .pure ((), s₀)) ∧
      s₀.opened κ = some x ∧ (s₀.steps L).1 = .empty ∧ ¬ s₀.clash ∧ s₀.passed = ∅ :=
    ⟨_, fun _ => sem_open .., (congrFun (begin_empty hx hm _) _).trans (update_self ..), rfl, by simp [State.empty], rfl⟩
  obtain ⟨ts, s₃, run, e₃, o₃, c₃, opened, only⟩ : ∃ ts s₃, (∀ sk, sem g (host a) sk (turns (X := X) κ x.1.bad ts) s₀ = .pure ((), s₃)) ∧
      (s₃.steps L).1 = s₂ ∧ s₃.opened κ = some x ∧ ¬ s₃.clash ∧ (κ, v) ∈ s₃.passed ∧ ∀ y ∈ s₃.passed, y = (κ, v) := by
    obtain ⟨s₃, b1, b2, b3, b4, -, b6, b7⟩ := sem_turns (X := X) (r₁.append r₂) (s := s₀) (by rw [o₀]; rfl) e₀
    refine ⟨_, s₃, b1, b2, b3 ▸ o₀, b4 ▸ c₀, b6 ⟨who 0, .open v, no (who 0)⟩ ?_ v rfl, fun y hy => ?_⟩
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
      ((Progress.signs L.on g' a κ π v msg mu ct _).2 hmu hc n1 n2 n3)
  clear r₁ r₂ n1 n2 n3 hc hmu
  clear_value h z W
  refine ⟨fun _ => call (Move.open x) >>= fun _ => turns κ x.1.bad ts >>= fun _ =>
    (each G.D fun i => call (Move.vouch κ (who i) pk)) >>= fun o =>
      pure ⟨x.1, x.2.1, pk, who, fun i => (o i).getD σ₀, msg, [⟨ct, z, h⟩]⟩, fun _ => ?_, at_last fun k keys r hr ok hok => ?_⟩
  · exact Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.call_zero (by simp [opens]) 0) fun _ =>
      Prog.Calls.bind (a := 0) (b := 0) (turns_calls _ ts) fun _ => Prog.Calls.bind (a := 0) (b := 0)
        (Prog.Calls.each (a := 0) fun _ => Prog.Calls.call_zero rfl 0) fun _ => trivial
  rw [sem_then (first _), sem_then (run _), sem_bind] at hr
  obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨e1, e2⟩ := sem_each (I := Still s₃) (P := fun i o => o ∈ (fixed (hashAt g)
      (G.Γ.sign (k (id i)).2 (B.str (listAt g (.inl x.1)) pk x.2.1))).support) (fun i s hs r hr => by
    obtain ⟨p, q, -⟩ := sem_vouch (hs.1 ▸ o₃) (hid i) (by rw [hs.2.1, e₃]; exact grow _ (fresh _ (honest i)).1) r hr
    exact ⟨⟨q.1.trans hs.1, q.2.1.trans hs.2.1, q.2.2.1.trans hs.2.2.1, q.2.2.2.trans hs.2.2.2⟩, p⟩) ⟨rfl, rfl, rfl, rfl⟩ u hu
  obtain ⟨-, noted⟩ := sem_each_notes (I := Still s₃) (fun s : State B => s.signed)
      (N := fun i r => r.origin = some (κ, who i) ∧ r.pk = pk) (fun i s hs r hr => by
    obtain ⟨-, q, n⟩ := sem_vouch (hs.1 ▸ o₃) (hid i) (by rw [hs.2.1, e₃]; exact grow _ (fresh _ (honest i)).1) r hr
    exact ⟨⟨q.1.trans hs.1, q.2.1.trans hs.2.1, q.2.2.1.trans hs.2.2.1, q.2.2.2.trans hs.2.2.2⟩,
      n ▸ List.subset_cons_self .., _, n ▸ List.mem_cons_self, rfl, rfl⟩) ⟨rfl, rfl, rfl, rfl⟩ u hu
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  have held : (κ, v) ∈ u.2.held a ⟨x.1, x.2.1, pk, who, fun i => (u.1 i).getD σ₀, msg, [⟨ct, z, h⟩]⟩ := by
    have lt : (κ, v) ∈ univ ×ˢ range G.L := mem_product.2 ⟨mem_univ _, mem_range.2 (hv.trans_le (min_le_left _ _))⟩
    refine mem_filter.2 ⟨lt, e1.2.2.1 ▸ opened, κ, x.2.2, e1.1 ▸ o₃, ?_⟩
    show (κ, v) ∈ (u.2.steps L).1.heldOn a pk msg
    rw [e1.2.1, e₃]
    have all : ∀ j ∉ L.bad, (s₂.proc κ j).plan = some π ∧ (s₂.proc κ j).req v = some ⟨msg, mu, _⟩ := fun j hj =>
      ⟨(ready' j hj).1, by rw [last j hj]; exact update_self ..⟩
    have hl := honest 0
    exact mem_filter.2 ⟨lt, who 0, π, _, _,
      ⟨(all _ hl).1, (all _ hl).2, quorum_all fun j hj => ⟨(all j hj).1, _, (all j hj).2, rfl, rfl⟩⟩, rfl, (ready' _ hl).2, rfl⟩
  have fin : ok := by
    obtain ⟨ok', t, rfl⟩ := passes_cases hok
    refine ⟨hx, trusting_one (f := ⟨x.1, x.2.1, pk, who, fun i => (u.1 i).getD σ₀, msg, [⟨ct, z, h⟩]⟩) (σ := ⟨ct, z, h⟩) rfl rfl (fun i j c => ?_) sig ok' t⟩
    obtain rfl : id i = j := Option.some.inj ((hid i).symm.trans c)
    obtain ⟨σ, e3, e4⟩ := well _ (keys _) _ _ (e2 i)
    dsimp only
    rw [e3]; exact e4
  refine ⟨fin, rfl, rfl, fun i => bad ▸ honest i, rfl, rfl, rfl,
    eq_singleton_iff_unique_mem.2 ⟨held, fun y hy => only y (e1.2.2.1 ▸ (mem_filter.1 hy).2.1)⟩, fun f => f.elim (fun f => ?_) fun f => c₃ (e1.2.2.2 ▸ f),
    noted, fun l hl => ?_⟩
  · have few : #(u.2.held a ⟨x.1, x.2.1, pk, who, fun i => (u.1 i).getD σ₀, msg, [⟨ct, z, h⟩]⟩) < 1 := f.2
    exact few.not_ge (card_pos.2 ⟨_, held⟩)
  · show ((u.2.steps L).1.proc κ l).known v ≠ none
    rw [e1.2.1, e₃, last l (show l ∉ L.bad by rw [bad]; exact hl)]
    simp

/-! ## Positive chance -/
theorem sem_plays {p : Drive.Line (B.inner κ S).on α} {st x st' R}
    (h : Drive.Plays (seen (lotsAt g) (B.inner κ S)) a κ p st x st' R) {s : State B} (o : (s.opened κ).map (·.1.bad) = some S)
    (e : (s.steps (B.inner κ S)).1 = st) : ∃ s', (∀ sk, sem g (host a) sk (p.via (deskMove (X := X) κ S)) s = .pure (x, s')) ∧
      (s'.steps (B.inner κ S)).1 = st' ∧ s'.opened = s.opened ∧ s'.clash = s.clash ∧ s'.passed = s.passed ∪ {y | y.1 = κ ∧ y.2 ∈ R} := by
  induction h generalizing s with
  | ret x st => exact ⟨s, fun _ => rfl, e, rfl, rfl, by simp⟩
  | @hash y k _ _ _ _ _ ih =>
    obtain ⟨s', a1, a2⟩ := ih o e
    exact ⟨s', fun sk => (sem_then (p := call (Move.hash y)) (x := g (.inl (.h y))) (s' := s) rfl _).trans (a1 sk), a2⟩
  | @commit l op k _ _ _ _ _ ih =>
    obtain ⟨s', a1, a2⟩ := ih o e
    exact ⟨s', fun sk => (sem_then (p := call (Move.commit (κ, l) op)) (x := g (.inl (.g (κ, l) op))) (s' := s) rfl _).trans (a1 sk), a2⟩
  | @ask l y r k _ s₁ _ _ R hl h1 _ ih =>
    subst e
    obtain ⟨s', a1, a2, a3, a4, a5⟩ := ih (s := after X s κ S l y (s₁, (s.steps (B.inner κ S)).2)) o (by simp only [after, update_self])
    refine ⟨s', fun sk => (sem_then (p := turn κ S l y) (sem_turn o hl h1) _).trans (a1 sk), a2, a3, a4, a5.trans (Set.ext fun z => ?_)⟩
    simp only [after, Set.mem_union, Set.mem_ofPred_eq, Drive.passes_iff hl h1]
    tauto
/-- The last part of the network: the vouches and the output. -/
theorem ends {x : Start B} (hx : x.1.Sound) (well : SignsUnder G (hashAt g)) {who : Fin G.D ↪ Party G} (honest : ∀ i, who i ∉ x.1.bad)
    {pk msg σ σ₀ v} {s : State B} (o : s.opened κ = some x) (vouched : ∀ l ∉ (B.inner κ x.1.bad).bad,
      (l, pk.encode ++ B.code (B.inner κ x.1.bad)) ∈ (s.steps (B.inner κ x.1.bad)).1.vouched) (hA : pk.A = a.2)
    (sig : fixed (hashAt g) (accepts call 55 pk msg σ : P Prop) = .pure True)
    (held : (κ, v) ∈ (s.steps (B.inner κ x.1.bad)).1.heldOn a pk msg) (only : s.passed = ∅ ∪ {y | y.1 = κ ∧ y.2 ∈ ({v} : Set ℕ)})
    {k : Fin B.n → G.Γ.PK × G.Γ.SK} (keys : ∀ j, k j ∈ (fixed (hashAt g) G.Γ.keygen).support) :
    ∀ r ∈ (sem g (host a) (fun j => (k j).2) (do
      let o : Fin G.D → Option G.Γ.Sig ← each G.D fun k => call (Move.vouch κ (who k) pk)
      pure ⟨x.1, x.2.1, pk, who, fun k => (o k).getD σ₀, msg, [σ]⟩ : Actor B X (Forgery B)) s).support,
      (∀ ok ∈ (fixed (hashAt g) (passes a (fun j => (k j).1) r.1 (listAt g (.inl r.1.L)))).support, ok) ∧ Still s r.2 ∧
        (∃ o, r.1 = ⟨x.1, x.2.1, pk, who, o, msg, [σ]⟩) ∧ r.2.held a r.1 = {(κ, v)} ∧
        ∀ i, ∃ n ∈ r.2.signed, n.origin = some (κ, who i) ∧ n.pk = pk := by
  choose id hid using fun i => Option.ne_none_iff_exists'.1 fun c : x.1.1 (who i) = none => honest i (mem_filter.2 ⟨mem_univ _, c⟩)
  have step (i) (s' : State B) (hs : Still s s') := sem_vouch (g := g) (a := a) (sk := fun j => (k j).2) (pk := pk) (hs.1 ▸ o) (hid i)
    (by rw [hs.2.1]; exact vouched _ (by rw [bad_mark]; exact honest i))
  intro r hr
  rw [sem_bind] at hr
  obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨e1, e2⟩ := sem_each (I := Still s) (P := fun i o => o ∈ (fixed (hashAt g)
      (G.Γ.sign (k (id i)).2 (B.str (listAt g (.inl x.1)) pk x.2.1))).support) (fun i s hs r hr => by
    obtain ⟨p, q, -⟩ := step i s hs r hr
    exact ⟨⟨q.1.trans hs.1, q.2.1.trans hs.2.1, q.2.2.1.trans hs.2.2.1, q.2.2.2.trans hs.2.2.2⟩, p⟩) ⟨rfl, rfl, rfl, rfl⟩ u hu
  obtain ⟨-, noted⟩ := sem_each_notes (I := Still s) (fun s : State B => s.signed)
      (N := fun i r => r.origin = some (κ, who i) ∧ r.pk = pk) (fun i s hs r hr => by
    obtain ⟨-, q, n⟩ := step i s hs r hr
    exact ⟨⟨q.1.trans hs.1, q.2.1.trans hs.2.1, q.2.2.1.trans hs.2.2.1, q.2.2.2.trans hs.2.2.2⟩,
      n ▸ List.subset_cons_self .., _, n ▸ List.mem_cons_self, rfl, rfl⟩) ⟨rfl, rfl, rfl, rfl⟩ u hu
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  refine ⟨fun ok hok => ?_, e1, ⟨_, rfl⟩, eq_singleton_iff_unique_mem.2 ⟨?_, fun y hy => ?_⟩, noted⟩
  · obtain ⟨ok', t, rfl⟩ := passes_cases hok
    refine ⟨hx, trusting_one (f := ⟨x.1, x.2.1, pk, who, fun i => (u.1 i).getD σ₀, msg, [σ]⟩) (σ := σ) rfl hA (fun i j c => ?_) sig ok' t⟩
    obtain rfl : id i = j := Option.some.inj ((hid i).symm.trans c)
    obtain ⟨σ, e3, e4⟩ := well _ (keys _) _ _ (e2 i)
    dsimp only
    rw [e3]; exact e4
  · exact mem_filter.2 ⟨(mem_filter.1 held).1, e1.2.2.1 ▸ only ▸ .inr ⟨rfl, rfl⟩, κ, x.2.2, e1.1 ▸ o, e1.2.1 ▸ held⟩
  · have := (only ▸ e1.2.2.1 ▸ (mem_filter.1 hy).2.1 :).resolve_left fun c => c
    exact Prod.ext this.1 this.2
attribute [local irreducible] sampleInBall PK.encode Drive.drive Drive.Job.sig in
theorem network_signs : Signs := by
  intro G B X x h1 h2 hx hm g a j σ₀ κ ok well quiet
  obtain ⟨E, hG⟩ := fit_on (B := B) h1 h2 hx.1 κ
  obtain ⟨s₂, run, held, charged, vouched⟩ := Drive.drive_passes (g := seen (lotsAt g) (B.inner κ x.1.bad)) (a := a) (κ := κ) hG _ ok
  obtain ⟨s₀, first, o₀, e₀, c₀, p₀⟩ : ∃ s₀ : State B, (∀ sk, sem g (host a) sk
      (call (Move.open x) >>= fun _ => nameOf x : Actor B X _) .empty = .pure (κ, s₀)) ∧
      s₀.opened κ = some x ∧ (s₀.steps (B.inner κ x.1.bad)).1 = .empty ∧ ¬ s₀.clash ∧ s₀.passed = ∅ :=
    ⟨_, fun _ => (sem_then (sem_open ..) _).trans rfl, (congrFun (begin_empty hx hm _) _).trans (update_self ..), rfl,
      by simp [State.empty], rfl⟩
  obtain ⟨s₃, run', e₃, o₃, c₃, only⟩ := sem_plays (X := X) run (s := s₀) (by rw [o₀]; rfl) e₀
  subst e₃
  have honest (i) : j.K i ∉ x.1.bad := bad_mark (B := B) κ x.1.bad ▸ ok.honest i
  refine at_last fun k keys r hr ok' hok => ?_
  have go : sem g (host a) (fun j => (k j).2) (network x j σ₀ (a, fun j => (k j).1) : Actor B X _) .empty = _ :=
    (sem_then (first _) _).trans (sem_then (run' _) _)
  rw [go, Option.elim_some] at hr
  have sig := Drive.sig_passes _ quiet
  obtain ⟨b1, b2, ⟨o, b3⟩, b4, b5⟩ := ends (X := X) (σ₀ := σ₀) (g := g) hx well honest (o₃ ▸ o₀) vouched rfl sig held
    (p₀ ▸ only) keys r hr
  obtain ⟨f, s⟩ := r
  obtain rfl : f = _ := b3
  have ch := b2.2.1 ▸ charged
  refine ⟨b1 _ hok, rfl, rfl, honest, rfl, rfl, rfl, b4, ⟨b5, fun l hl => ?_⟩, ch, fun f => f.elim (fun f => ?_) fun f => c₀ (c₃ ▸ b2.2.2.2 ▸ f)⟩
  · rw [ch l (by rw [show (B.inner κ x.1.bad).on.C = x.1.bad from bad_mark κ _]; exact hl)]; simp
  · have few := f.2
    rw [b4] at few; exact absurd few (by simp)
attribute [local irreducible] sampleInBall PK.encode Drive.drive Drive.Job.sig network Done Drive.Job.Quiet Drive.Job.Calm in
theorem lives {x : Start B} (h1 : 1 ≤ G.N) (h2 : G.N ≤ 128) (hx : x.1.Sound) (hm : 0 < B.most)
    (small : ∀ b (y : Pair), size y.1 ≤ 1 → size y.2 ≤ 1 → ∃ u, X.shape b u = y) (hL : 0 < G.L) (hy : 0 < G.ny) (hB : 2402 ≤ G.B)
    (hb : 9 ≤ G.b) (hR : G.R ≤ 250000) {d : Deal G} (hd : d.Ok) (well : ∀ H, SignsUnder G H) (msg : Bytes) : Lives B X x msg := by
  obtain ⟨K, hK⟩ := Drive.some_honest h1 hx.1
  refine ⟨⟨d.key, d.kept, G.f, K, K, 0, msg⟩, rfl, fun a g₀ s σ₀ s1 s2 => ?_⟩
  choose bits hbits using fun e : Party G × Lot G => small e.2 _ (Drive.aim_small (K 0) s1 s2 e).1 (Drive.aim_small (K 0) s1 s2 e).2
  let g : Functions B X := fun | .inl (.draw e σ) => (bits e.2, (g₀ (.inl (.draw e σ))).2) | z => g₀ z
  let κ := nameAt g x
  obtain ⟨ok, calm⟩ := Drive.job_calm (G := (B.inner κ x.1.bad).on) (K := K) hd.2
    (fun i => by rw [show (B.inner κ x.1.bad).on.C = x.1.bad from bad_mark κ _]; exact hK i) hL hy hB msg
  obtain ⟨e, c⟩ := calm (seen (lotsAt g) (B.inner κ x.1.bad)) κ s s1 s2 fun e => hbits e
  have sure := network_signs G B X x h1 h2 hx hm g a ⟨d.key, d.kept, G.f, K, K, 0, msg⟩ σ₀ ok (well _)
    (Drive.calmIsQuiet (B.inner κ x.1.bad).on _ a κ _ hb hR c)
  exact ⟨g, fun z hz => by
      rcases z with z | z
      · cases z <;> first | rfl | exact absurd rfl (hz _ _)
      · rfl,
    e, sure,
    rate_pos (p := (lastOf passes · _)) g a fun e he => ⟨rfl, sure e he⟩⟩
theorem network_opens {x : Start B} {p : Start B → Prop} (hp : ¬ p x) (j : Drive.Job G) (σ₀ i) :
    (network (X := X) x j σ₀ i).Calls (opens p) 0 := by
  have desk (κ S y) : (deskMove (B := B) (X := X) κ S y).Calls (opens p) (0 * (false : Bool).toNat) := by
    cases y with
    | ask l y => exact (Prog.Calls.call_zero rfl _).map
    | _ => exact Prog.Calls.call_zero rfl _
  refine Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.call_zero (by simp [opens, hp]) 0) fun _ =>
    Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.call_zero rfl 0) fun _ => (Prog.Calls.call_zero rfl 0).map) fun κ =>
    Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.via (desk κ _) (Prog.Calls.none _ 0)) fun o => ?_
  cases o with
  | none => trivial
  | some y => exact Prog.Calls.bind (a := G.D * 0) (b := 0) (Prog.Calls.each fun _ => Prog.Calls.call_zero rfl 0) fun _ => trivial
attribute [local irreducible] network Drive.Job.sig in
theorem terms_won {x : Start B} {msg} (h : Lives B X x msg) (drop : ∀ d pk terms terms', B.str d pk terms = B.str d pk terms') :
    ∃ j, j.msg = msg ∧ ∀ σ₀, ∀ terms ≠ x.2.1, let 𝒜 : Adversary B X := network x j σ₀
      (∀ i, (𝒜 i).Calls (opens (·.2.1 = terms)) 0) ∧
      0 < odds passes (fun a e => e.ok ∧ e.f.sigs.length = 1 ∧ ¬ Wins a e ∧ ∃ κ v, Served κ v e) 𝒜 ∧
      chance (retermed terms 𝒜) = odds passes (fun _ e => (e.ok ∧ e.f.sigs ≠ []) ∨ e.s.clash) 𝒜 ∧ 0 < chance (retermed terms 𝒜) := by
  obtain ⟨j, hj, all⟩ := h
  refine ⟨j, hj, fun σ₀ terms ne => ?_⟩
  intro 𝒜
  obtain ⟨g, -, -, sure, -⟩ := all 0 (fun z => (Point.law z).support_nonempty.some) 0 σ₀ (by simp [size]) (by simp [size])
  have only (i) : (𝒜 i).Calls (opens (·.2.1 = terms)) 0 := network_opens ne.symm j σ₀ i
  have same := termsNeeded G B X drop terms 𝒜 only
  refine ⟨only, rate_pos (p := (lastOf passes · 𝒜)) g 0 fun e he => ?_, same,
    same ▸ rate_pos (p := (lastOf passes · 𝒜)) g 0 fun e he => ?_⟩ <;> obtain ⟨b1, -, -, -, -, -, b7, -, b9, -, b11⟩ := sure e he
  exacts [⟨b1, by rw [b7]; rfl, b11, _, _, b9⟩, .inl ⟨b1, by rw [b7]; exact List.cons_ne_nil _ _⟩]
theorem some_sound (h : G.N - G.f ≤ B.n) : ∃ l : Members B, l.Sound := by
  refine ⟨(fun i => if h : i.val < B.n then some ⟨i.val, h⟩ else none, []), ?_, fun i j x hi hj => ?_⟩
  · have : #{i : Party G | ¬ i.val < B.n} ≤ G.f := by
      have a := card_filter_add_card_filter_not (s := (univ : Finset (Party G))) fun i => i.val < B.n
      rw [Fin.card_filter_val_lt, card_univ, Fintype.card_fin] at a; omega
    refine le_trans (card_le_card fun i hi => ?_) this
    exact mem_filter.2 ⟨mem_univ _, by simpa [Members.bad] using hi⟩
  · dsimp only at hi hj
    split at hi <;> split at hj <;> simp only [Option.some.injEq, reduceCtorEq] at hi hj
    exact Fin.ext (congrArg Fin.val (hi.trans hj.symm) :)
theorem plain_names (pre : Bytes) (d : Dig) (pk : PK) (terms : Bytes) (d' : Dig) (pk' : PK) (terms' : Bytes)
    (e : pre ++ List.ofFn d ++ pk.encode ++ terms = pre ++ List.ofFn d' ++ pk'.encode ++ terms') :
    d = d' ∧ pk.encode = pk'.encode ∧ terms = terms' := by
  simp only [List.append_assoc, List.append_cancel_left_eq] at e
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
  obtain ⟨e2, e3⟩ := List.append_inj e2 (by rw [PK.length_encode, PK.length_encode])
  exact ⟨List.ofFn_injective e1, e2, e3⟩
theorem runAtRows : RunAtRows := by
  intro N U L C pre w hw h1 h2 hC hL1 hL G n most reps index code hm inj B X
  obtain ⟨⟨E, hE⟩, d, hd⟩ := steady_met U L pre w h1 h2 hC.le
  have row : G.OnRow w := ⟨hw, rfl, rfl, rfl, rfl, rfl, hL⟩
  refine ⟨row, Sampler.fits G w row reps, ⟨E, hE, hC, plain_names pre, inj⟩, some_sound (B := B), fun x hx msg =>
    lives h1 h2 hx hm (dealing_small G hw reps) hL1 ?_ (rows_first w hw).2.2.1 (rows_first w hw).2.2.2.1 (rows_first w hw).2.2.2.2 hd
      (steadySigns G rfl).2 msg⟩
  exact Nat.div_pos (by have : 1 ≤ L * ((N - 1) / 3 + 1) := Nat.mul_pos hL1 (Nat.succ_pos _); omega) h1
theorem plainRun : PlainRun := by
  intro N L C pre w hw h1 h2 hC hL1 hL G n most reps hm B X
  obtain ⟨⟨E, hE⟩, d, hd⟩ := steady_met 1 L pre w h1 h2 hC.le
  have hy : 0 < (L * ((N - 1) / 3 + 1) + N - 1) / N :=
    Nat.div_pos (by have : 1 ≤ L * ((N - 1) / 3 + 1) := Nat.mul_pos hL1 (Nat.succ_pos _); omega) h1
  have hB : 2402 ≤ w.B := (by decide : ∀ w ∈ rows, 2402 ≤ w.B) w hw
  have run (B : Book (Plain.setting G)) (x : Start B) (hx : x.1.Sound) (hm : 0 < B.most) (msg) : Lives B X x msg :=
    lives (G := Plain.setting G) (d := ⟨d.counted, d.cm, d.key, d.kept⟩) h1 h2 hx hm (dealing_small _ hw reps) hL1 hy hB
      (rows_first w hw).2.2.2.1 (rows_first w hw).2.2.2.2 hd (steadySigns (Plain.setting G) rfl).2 msg
  exact ⟨⟨hE.size, hE.calls⟩, ⟨hw, rfl, rfl, rfl, rfl, rfl, hL⟩, fun x hx msg => ⟨run B x hx hm msg,
    terms_won (run { B with str := fun d pk _ => Plain.vouch pre d pk [] } x hx hm msg) fun _ _ _ _ => rfl⟩⟩
theorem steadyMeets : SteadyMeets := by
  rintro ⟨N, U, L, B, Λ, ks, ny, b, R, C, sh, no, Γ, str⟩ rfl
  exact ⟨steady_under, tooLong, tooLong_fails⟩
theorem sized : Sized := by
  intro N L C pre w hw h1 h2 hC hL G
  obtain ⟨E, hE⟩ := (Witness.met N (2 ^ 512) L C pre w hw h1 h2 hC.le).1
  obtain ⟨⟨index, code, hB⟩, c, -⟩ := Hashed.met G E 2002 hE hC rfl (2 ^ 20) (2 ^ 40) pre
  refine ⟨_, E, hB, ⟨hw, rfl, rfl, rfl, rfl, rfl, hL⟩, ⟨c⟩, rfl, rfl, some_sound (by show N - _ ≤ 2 ^ 20; omega), ?_, ?_⟩
  · have hΛ : G.Λ ≤ 2 ^ 13 := by
      have cap := hL.trans (Rows.cap_le w hw)
      have : (L * ((N - 1) / 3 + 1) + N - 1) / N ≤ 4641 := Nat.div_le_of_le_mul (by
        have : L * ((N - 1) / 3 + 1) ≤ 4640 * N := Nat.mul_le_mul cap (by omega)
        omega)
      show 16 + _ + 48 ≤ _; omega
    have hN : G.N ≤ 128 := h2
    simp only [Book.more, Book.added, Setting.extra, Lists.sent]
    generalize G.N = N' at hN
    generalize G.Λ = Λ at hΛ
    calc _ ≤ 2 * 2 ^ 128 + (2 * ((2 ^ 20 + 1) * 2002 * (2 ^ 64 + 2) + ((128 + 4) * 2 ^ 13 + 3 * 128 + 4) * (2 ^ 64 + 4)) +
        (2 * 128 * 2 ^ 13 + 128 * 0 + 10 * 2 + 8) * ((128 + 2) * (2 ^ 64 + 2 + 2) + 2)) := by gcongr
      _ ≤ _ := by norm_num
  · calc _ ≤ ((2 : ℝ) ^ 130) ^ 2 * 2 ^ 128 / 2 ^ 511 := by gcongr; norm_num
      _ ≤ _ := by norm_num
end RangeKeys.Hashed.Play
