import Graupel.Moves.Proof.RareKeyGhost
/-! # The bet that a guess wins, and the number of bets -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare
open Classical Finset Common Common.Hop
open Function hiding eval
variable {L : Line} {kem : Kem} {κ : Pairs L kem} {Q M : ℕ} {ρ : Room L} {s : St L kem} {γ : Ghost L kem}
  {t : List (Note L kem)} {a : Note L kem} {τ x : PrfIn kem.CT} {h : Label L kem.CT} {k : Key} {l : List (Mark L kem.CT)}
namespace Won

/-! ## The names of an input -/
theorem owners_cons : owners τ (a :: t) = owners τ t ∨ ∃ y, claim a.1 = some y ∧ tagOf y.2.2 = τ ∧ New y.1 (owners τ t) ∧
    owners τ (a :: t) = (y.1, y.2.1, a.2) :: owners τ t := by
  rw [owners]
  rcases claim a.1 with _ | y; · exact .inl rfl
  dsimp only [Option.elim_some]
  split; exacts [.inr ⟨y, rfl, ‹_ ∧ _›.1, ‹_ ∧ _›.2, rfl⟩, .inl rfl]
theorem owners_sound {o} (m : o ∈ owners τ t) : ∃ x t', (.event (.used o.1 o.2.1 x true), o.2.2) :: t' <:+ t ∧ tagOf x = τ ∧
    ¬ Sealed o.1 ∧ ¬ Coined x := by
  induction t with
  | nil => cases m
  | cons a t ih =>
    have old (m : o ∈ owners τ t) := (ih m).imp fun _ => Exists.imp fun _ => And.imp_left (·.trans (List.suffix_cons a t))
    rcases owners_cons (τ := τ) (a := a) (t := t) with e | ⟨y, c, i, -, e⟩ <;> rw [e] at m
    · exact old m
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨y.2.2, t, (claim_some.1 c).1 ▸ List.suffix_refl _, i, (claim_some.1 c).2⟩
    · exact old m
theorem owners_claimed {o} (m : o ∈ owners τ t) : ∃ x, tagOf x = τ ∧ Claimed (t.map (·.1)) o.1 o.2.1 x :=
  let ⟨x, _, i, j, _⟩ := owners_sound m; ⟨x, j, _, List.mem_map.2 ⟨_, i.subset List.mem_cons_self, rfl⟩, rfl, rfl, rfl⟩
theorem owners_apart : (owners τ t).Pairwise (·.1 ≠ ·.1) := by
  induction t with
  | nil => exact .nil
  | cons a t ih =>
    rcases owners_cons (τ := τ) (a := a) (t := t) with e | ⟨y, -, -, n, e⟩ <;> rw [e]
    exacts [ih, .cons (fun b m => (n.1 b m).symm) ih]
/-- A further name that is no clash has room. -/
theorem new_of {e : Mark L kem.CT} (u : e.Claims h k x) (c : ¬ Clash (t.map (·.1)) e) (n : ∀ b ∈ owners (tagOf x) t, b.1 ≠ h) :
    New h (owners (tagOf x) t) := by
  refine ⟨n, not_le.1 fun i => c (.inr ⟨h, k, x, .inl u, ?_⟩)⟩
  have p := owners_apart (τ := tagOf x) (t := t)
  have q {o} (m : o ∈ owners (tagOf x) t) := owners_claimed m
  rcases e' : owners (tagOf x) t with _ | ⟨o, _ | ⟨o', r⟩⟩ <;> rw [e'] at i p n q <;> try simp at i
  obtain ⟨y, j, b, m, z⟩ := q List.mem_cons_self
  obtain ⟨y', j', b', m', z'⟩ := q (List.mem_cons_of_mem _ List.mem_cons_self)
  by_cases w : Twofold x
  · obtain rfl := w.single.eq j; obtain rfl := w.single.eq j'
    exact .inr (.inl ⟨w, o.1, n _ List.mem_cons_self, o'.1, n _ (List.mem_cons_of_mem _ List.mem_cons_self),
      (List.pairwise_cons.1 p).1 _ List.mem_cons_self, ⟨_, b, m, z⟩, _, b', m', z'⟩)
  · exact .inl ⟨w, o.1, n _ List.mem_cons_self, _, y, j, b, m, .inl z⟩
theorem owners_complete (c : Still (t.map (·.1))) (m : .event (.used h k x true) ∈ t.map (·.1)) (i : ¬ Sealed h) (j : ¬ Coined x) :
    ∃ o ∈ owners (tagOf x) t, o.1 = h ∧ o.2.1 = k := by
  suffices ∃ o ∈ owners (tagOf x) t, o.1 = h by
    obtain ⟨o, u, rfl⟩ := this
    obtain ⟨_, -, v⟩ := owners_claimed u
    exact ⟨o, u, rfl, c.one_key v ⟨_, m, rfl, rfl, rfl⟩⟩
  induction t with
  | nil => cases m
  | cons a t ih =>
    have up {o} (u : o ∈ owners (tagOf x) t) : o ∈ owners (tagOf x) (a :: t) := by
      rcases owners_cons (τ := tagOf x) (a := a) (t := t) with e | ⟨y, -, -, -, e⟩ <;> rw [e]
      exacts [u, List.mem_cons_of_mem _ u]
    by_cases o : ∃ o ∈ owners (tagOf x) t, o.1 = h
    · exact o.imp fun _ => And.imp_left up
    rcases List.mem_cons.1 m with e | m
    · have n := new_of (e := a.1) (h := h) (k := k) (x := x) (by rw [← show _ = a.1 from e]; exact ⟨rfl, rfl, rfl⟩) (fun z => c.head (.inr z)) fun b u v => o ⟨b, u, v⟩
      have e' : claim a.1 = some (h, k, x) := claim_some.2 ⟨e.symm, i, j⟩
      exact ⟨(h, k, a.2), by rw [owners, e', Option.elim_some, if_pos ⟨rfl, n⟩]; exact List.mem_cons_self, rfl⟩
    · exact absurd (ih c.tail m) o

/-! ## Still ledgers -/
/-- A hidden key was not asked on an input that goes with one of its own. -/
theorem unasked {x'} (c : Still l) (u : Claimed l h k x) (m : .event (.asked k x') ∈ l) (i : tagOf x' = tagOf x) (o : Shut l h)
    (n : ¬ Paired x) : False := by
  obtain ⟨e, m', u⟩ := u
  obtain ⟨t, j, ⟨p, q⟩ | ⟨p, q⟩⟩ := c.apart m' m fun z => by subst z; exact u
  · exact q (.guess (.inr ⟨h, k, x, x', n, u, i, p⟩))
  · exact q (.guess (.inl ⟨k, x', h, x, n, rfl, i.symm, ⟨mt (@j _) o.1, mt (@j _) o.2⟩, e, p, u⟩))
theorem used_of {e : Mark L kem.CT} (u : e.Claims h k x) (j : ¬ Coined x) : e = .event (.used h k x true) := by
  unfold Mark.Claims at u
  split at u
  · rw [u.1, u.2.1, u.2.2]
  · exact absurd (u.2.2 ▸ trivial) j
  · exact u.elim
theorem live {z l'} (a : Sane κ Q ρ s) (i : l <:+ s.2) (o : .odd ∉ l) (u : Shut l h) (n : Names z h) (m : Aimed l' z) (j : l' ⊆ l) :
    Live l z := by
  have e : .fell (ends z).1 ∉ l ∧ .fell (ends z).2 ∉ l := by
    rcases n.ends with e | e <;> rw [Shut, e] at u; exacts [u, u.symm]
  refine ⟨o, e.1, e.2, ⟨h, n⟩, fun ⟨c, b, b', p, q, tid, lo, hi, e, s', r', me, k, d, v, y, w, y', w', f, f'⟩ => ?_⟩
  obtain ⟨r, m⟩ := m _ _ _ _ _ _ _ _ e
  obtain ⟨g, -, g' | g'⟩ := a.seated i o (j m) v
  · cases g'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at w w'
    rcases w with rfl | rfl <;> rcases w' with rfl | rfl <;> first | exact f' rfl | exact g f | exact g f.symm
  · exact f' (g'.2 rfl y' w' y w f.symm).symm
end Won
open Won

/-- If the first rare event is a guess of this class, some bet is won. -/
theorem Tied.won (a : Sane κ Q ρ s) (b : Tied M ρ s γ) (e : Leads s.2 KeyGuess) : ∃ z, (z, 0) ∈ wagers γ.2 := by
  obtain ⟨e, l, i, ⟨c, p⟩, o⟩ := e
  have nz : e ≠ .zero := by
    rintro rfl
    rcases p with (⟨_, _, _, _, _, z, _⟩ | ⟨_, _, _, _, _, z, _⟩) | ⟨_, _, _, _, z, _⟩ <;> cases z
  have j₀ : e :: l <:+ γ.2.map (·.1) := by
    have := i.filter (· ≠ .zero)
    rwa [← b.marks, List.filter_eq_self.2 fun m u => decide_eq_true ?_] at this
    rintro rfl
    exact (List.mem_cons.1 u).elim (fun z => nz z.symm) o.nonzero
  obtain ⟨t₀, j₁, z⟩ := List.suffix_map_iff.1 j₀
  obtain ⟨n, t, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 z.symm
  have j : n :: t <:+ γ.2 := j₁
  have il := (List.suffix_cons _ _).trans i
  have win {z} (m : (z, 0) ∈ raw n t) (v : Live (t.map (·.1)) z) : ∃ z, (z, 0) ∈ wagers γ.2 :=
    ⟨z, wagers_suffix (t := n :: t) j (List.mem_append_left _ (List.mem_filter.2 ⟨m, decide_eq_true v⟩))⟩
  have own {τ} {w : Owner L kem} (m : w ∈ owners τ t) : (∀ z ∈ w.2.2, Names z w.1) ∧ ∃ z t', w.2.2.head? = some z ∧ Aimed t' z ∧ t' ⊆ t.map (·.1) := by
    obtain ⟨x, t', u, -, v⟩ := owners_sound m
    have s' : t'.map (·.1) ⊆ t.map (·.1) := List.map_subset _ ((List.suffix_cons _ _).trans u).subset
    obtain ⟨f, z, f'⟩ := b.notes _ t' (u.trans ((List.suffix_cons _ _).trans j)) (fun y => o.even (s' y)) (w.1, w.2.1, x)
      (claim_some.2 ⟨rfl, v⟩)
    exact ⟨f, z, _, f'.1, f'.2, s'⟩
  have mine {h k x} (u : n.1.Claims h k x) (v : ¬ Sealed h) (w : ¬ Coined x) : claim n.1 = some (h, k, x) ∧
      ∃ z, n.2.head? = some z ∧ Names z h ∧ Live (t.map (·.1)) z := by
    have q : claim n.1 = some (h, k, x) := claim_some.2 ⟨used_of u w, v, w⟩
    obtain ⟨f, z, f', f''⟩ := b.notes n t j o.even _ q
    have y := f z (List.mem_of_mem_head? f')
    exact ⟨q, z, f', y, live a il o.even ((a.past _ _ i).shut _ _ _ u) y f'' (List.Subset.refl _)⟩
  have key {h k x τ} {w : Owner L kem} (u : n.1.Claims h k x) (m : w ∈ owners τ t) (v : w.1 = h) :
      ∃ y, tagOf y = τ ∧ Claimed (t.map (·.1)) h k y := by
    obtain ⟨y, q, e', m', f⟩ := owners_claimed m
    refine ⟨y, q, e', m', ?_⟩
    by_contra f'
    exact c (.inr ⟨h, k, x, .inl u, .inr (.inr (.inl ⟨w.2.1, fun z => f' (v ▸ z ▸ f), y, e', m', .inl (v ▸ f)⟩))⟩)
  rcases p with (⟨k, x, h, x', v, q, u, w, e', m, f⟩ | ⟨h, k, x, x', v, u, w, m⟩) | ⟨h, h', k, x, u, v, e', m, f⟩
  · obtain ⟨y, m', rfl, rfl⟩ := owners_complete o (used_of f v.2 ▸ m) v.1 v.2
    obtain ⟨g, z, t', g', g'', g₃⟩ := own m'
    refine win (z := z) (List.mem_append_left _ ?_) (live a il o.even w (g z (List.mem_of_mem_head? g')) g'' g₃)
    rw [(query_some (y := (y.2.1, x))).2 q]
    exact List.mem_flatMap.2 ⟨y, u ▸ m', mem_bet.2 ⟨g', (xor_self _).symm⟩⟩
  · obtain ⟨q, z, g, -, g'⟩ := mine u v.1 v.2
    have nw := new_of u c fun y m' f => by
      obtain ⟨y', f', f''⟩ := key u m' f
      exact unasked o f'' m (w.trans f'.symm) ((a.past _ _ i).shut _ _ _ u) fun p =>
        v.1 (((a.past _ _ i).shape _ _ _ (.inl u)).1.2 (paired_tag f' p))
    refine win (z := z) (List.mem_append_right _ ?_) g'
    rw [q, Option.elim_some, if_pos nw]
    obtain ⟨y, m', f⟩ := List.mem_map.1 m
    refine List.mem_append_left _ (List.mem_flatMap.2 ⟨k, List.mem_filterMap.2 ⟨y, m', ?_⟩, mem_bet.2 ⟨g, (xor_self _).symm⟩⟩)
    rw [(query_some (y := (k, x'))).2 f]; exact if_pos w
  · have tw : Twofold x := not_not.1 fun w => c (.inr ⟨h, k, x, .inl u, .inl ⟨w, h', v, k, x, rfl, e', m, .inl f⟩⟩)
    have nc : ¬ Coined x := by cases x <;> first | exact id | exact tw.elim
    obtain ⟨p, t', rfl'⟩ := List.append_of_mem m
    have i' : e' :: t' <:+ s.2 := (rfl' ▸ List.suffix_append p _).trans il
    have s' : t' ⊆ t.map (·.1) := fun _ y => by simp [rfl', y]
    have sh := ((a.past _ _ i).shape _ _ _ (.inl u)).1.trans ((a.past _ _ i').shape _ _ _ (.inl f)).1.symm
    have ns : ¬ Sealed h := fun w => by
      have w' := sh.1 w
      cases h <;> try exact w
      cases h' <;> try exact w'
      obtain ⟨⟨_, y⟩, z⟩ := (a.past _ _ i).sealed _ _ _ _ _ (.inl u)
      obtain ⟨⟨_, y'⟩, z'⟩ := (a.past _ _ i').sealed _ _ _ _ _ (.inl f)
      obtain rfl := Option.some.inj ((z o.even).symm.trans (z' fun g => o.even (s' g)))
      have := o.two y (s' y') (fun _ g => .inl (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, rfl, .inl g⟩))))
        fun _ g => .inl (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, rfl, .inl g⟩)))
      cases this; exact v rfl
    obtain ⟨q, z, g, g₁, g'⟩ := mine u ns nc
    obtain ⟨y, m', rfl, rfl⟩ := owners_complete o (used_of f nc ▸ m) (mt sh.2 ns) nc
    have nw := new_of u c fun y' m'' f' => by
      obtain ⟨x', f₁, f₂⟩ := key u m'' f'
      exact v (o.one_owner ⟨e', m, f⟩ f₂ f₁)
    refine win (z := z) (List.mem_append_right _ ?_) g'
    rw [q, Option.elim_some, if_pos nw]
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨y, m', ?_⟩)
    rw [if_pos fun z' r r' => ?_]
    · exact mem_bet.2 ⟨g, (xor_self _).symm⟩
    obtain rfl : z = z' := Option.some.inj (g.symm.trans r)
    rcases g₁.unique ((own m').1 z r') with r | ⟨d, r₁, r₂, rfl, r⟩
    · exact v r.symm
    · exact v (r.trans (by rw [b.coins _ d r₁ r₂ _ _ _ _ (used_of u nc ▸ i) o (r ▸ used_of f nc ▸ m)]))
theorem Tied.count (a : Sane κ Q ρ s) (b : Tied M ρ s γ) : (wagers γ.2).length ≤ 2 * Q + M := by
  have e (l : List (Mark L kem.CT)) : (l.filter (· ≠ .zero)).countP (fun e => (query e).isSome) = (events l).countP isAsked := by
    induction l with
    | nil => rfl
    | cons e l ih => rcases e with ⟨_ | _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp_all [events, query, isAsked, List.countP_cons]
  have i : γ.2.countP (fun a => (query a.1).isSome) = s.1.log.countP isAsked := by
    rw [← a.log, ← e, ← b.marks, List.countP_map]; rfl
  have := wagers_length (N := γ.2); have := met_le (N := γ.2) (t := γ.2); have := a.asked; have := b.claims
  omega
end Graupel.Reshare.Moves.Rare
