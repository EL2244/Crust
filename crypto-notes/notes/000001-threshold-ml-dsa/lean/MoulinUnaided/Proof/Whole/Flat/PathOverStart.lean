import MoulinUnaided.Proof.Whole.Flat.PathOverMove
open Common Common.Coin MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Lines.Even
open Classical Finset MoulinUnaided.Whole.Pairwise MoulinUnaided.Engine.Witness.Walk
open Common (ofCoins Two)
open Common (Nothing)
variable {G : Moulin.Engine.Setup} {It Pad Share Long σ₀ Q α β β' γ γ' ι : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad]
  [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long]

section
variable {I : Type} {Λ : Game I R α} {B : Stack G It Pad Share Long Λ.σ R} (A : Codes G It Pad Share Long) (nb : ℕ)
  (O : (y : Empty ⊕ Λ.Z) → Two Nothing Λ.V y) {N : Pairwise.Hosts G} (K : Kem) (pk : Moulin.Engine.Party G → Bytes) (j : Moulin.Engine.Party G) (t : Moulin.Engine.Task G) (name : Naming)
  (e : Given G) (u u₁ : Pairwise.Notes N (chained G It Pad Share Long)) (z z₂ : Book G It × Λ.σ)
structure Began : Prop where
  walk : ∃ r z₁ o, Walk O ((DigestLayer.game A nb Λ B).host .book z) (r, z₁) ∧
    Walk O ((DigestLayer.game A nb Λ B).host (.pass (.start j t name) 0) z₁) ((o, .started), z₂)
  room : z.1.runs.length < nb ∧ z.1.runs.length ∉ u.out ∧ j ∈ t.old ∪ t.new
  keys : ∀ i, Keyed t j i → if i ∈ G.C then K.key (e.pk i) else K.key (pk i) ∧ (u.slot j i).isSome
  record : ∀ no ∈ (DigestLayer.net (I := I) A B).record t, j ∈ t.old → (u.rings (.inr no, j)).isSome
  runs : ∃ M, z₂.1.runs = z.1.runs ++ [⟨j, t, named B t name, M⟩]
  notes : u₁.rid = u.rid ∧ u₁.rings = u.rings ∧ u₁.out = u.out ∧ u₁.own = Function.update u.own z.1.runs.length fun i =>
    if ¬ Keyed t j i then none else if i ∈ G.C then some (.inr (K.enc (e.pk i) (e.seed i))) else (u.slot j i).map .inl
variable {A nb O K pk j t name e u u₁ z z₂}
theorem of_book {r} (w : Walk O ((DigestLayer.game A nb Λ B).host .book z) (r, z₂)) :
    r.1 = z.1 ∧ z₂.1 = z.1 ∧ Under O Λ.host (ofCoins B.look) z.2 r.2 z₂.2 := by
  obtain ⟨v, h, e⟩ := under_cmap.1 (Carry.walk_game.1 w)
  exact ⟨congrArg (·.1.1) e, congrArg (·.2) e, (congrArg (·.1.2) e :) ▸ h⟩
theorem of_start {E : Λ.σ → Λ.σ → Prop} (trans : ∀ a b c, E a b → E b c → E a c)
    (look : ∀ s v s₁, Under O Λ.host (ofCoins B.look) s v s₁ → E s s₁)
    (idle : ∀ s₀ v s o s' v' s'', Under O Λ.host (ofCoins B.look) s₀ v s → Under O Λ.host (ofCoins (B.act (.start j t))) s o s' →
      Under O Λ.host (ofCoins B.look) s' v' s'' → ¬ v.runs.length < v'.runs.length → E s s') {f dr v y s₁}
    (w : Pairwise.Path.Run (Λ := DigestLayer.game A nb Λ B) O (DigestLayer.sight (I := I) A B) K f dr
      (Pairwise.layer K nb true pk (dr.table · |>.1) (.go (Turn.start j t name) e) u) ((), z, v) (y, u₁) s₁) :
    s₁.2.2 = v ∧ (u₁ = u ∧ s₁.2.1.1 = z.1 ∧ E z.2 s₁.2.1.2 ∨ Began (B := B) A nb O K pk j t name e u u₁ z s₁.2.1) := by
  obtain ⟨a, s₂, w₁, w₂⟩ := under_cbind.1 w
  obtain ⟨r, h1, e₁⟩ := walk_map.1 (under_ccall.1 w₁)
  cases e₁
  obtain ⟨b, h2, e₂⟩ := under_cmap.1 (show Under _ _ _ _ r.1 r.2 from Carry.of_inside h1)
  have h3 := under_ccall.1 h2
  obtain ⟨b1, b2, b3⟩ := of_book h3
  rw [e₂, Book.aim, b1] at w₂
  dsimp only at w₂
  have stay {o} (w : Pairwise.Path.Run (Λ := DigestLayer.game A nb Λ B) O (DigestLayer.sight (I := I) A B) K f dr (pure (o, u)) ((), r.2, v) (y, u₁) s₁) :
      s₁.2.2 = v ∧ (u₁ = u ∧ s₁.2.1.1 = z.1 ∧ E z.2 s₁.2.1.2 ∨ Began (B := B) A nb O K pk j t name e u u₁ z s₁.2.1) := by
    obtain ⟨e, rfl⟩ := under_cpure.1 w
    exact ⟨rfl, .inl ⟨congrArg Prod.snd e, b2, look _ _ _ b3⟩⟩
  split at w₂
  · exact stay w₂
  rename_i live
  simp only [Pairwise.moves] at w₂
  split at w₂
  swap
  · exact stay w₂
  rename_i ok
  obtain ⟨a, s₃, w₃, w₄⟩ := under_cbind.1 w₂
  obtain ⟨q, h4, e₃⟩ := walk_map.1 (under_ccall.1 w₃)
  cases e₃
  obtain ⟨⟨o, done⟩, h5, e₄⟩ := under_cmap.1 (show Under _ _ _ _ q.1 q.2 from Carry.of_inside h4)
  have h6 := under_ccall.1 h5
  rw [e₄] at w₄
  have none (hd : done = .nothing) : s₁.2.2 = v ∧ u₁ = u ∧ s₁.2.1 = q.2 := by
    subst hd
    rcases hr : u.rid z.1.runs.length with _ | _ <;> simp only [Pairwise.adds, hr] at w₄ <;> obtain ⟨e, rfl⟩ := under_cpure.1 w₄ <;>
      exact ⟨rfl, congrArg Prod.snd e, rfl⟩
  obtain ⟨v₁, s, l₁, ⟨hd, e⟩ | ⟨x, o', s', v', M, hx, act, l₂, e⟩⟩ := of_pass h6
  · obtain ⟨a1, a2, a3⟩ := none hd
    exact ⟨a1, .inl ⟨a2, by rw [a3, e, b2], by rw [a3, e]; exact trans _ _ _ (look _ _ _ b3) (look _ _ _ l₁)⟩⟩
  obtain ⟨pass, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 hx
  rw [Book.note] at e
  split at e
  swap
  · obtain ⟨a1, a2, a3⟩ := none (congrArg Prod.fst e)
    exact ⟨a1, .inl ⟨a2, by rw [a3, ← b2]; exact congrArg Prod.snd e, a3 ▸ trans _ _ _ (trans _ _ _ (look _ _ _ b3) (look _ _ _ l₁))
      (trans _ _ _ (idle _ _ _ _ _ _ _ l₁ act l₂ ‹_›) (look _ _ _ l₂))⟩⟩
  obtain rfl : done = .started := congrArg Prod.fst e
  simp only [Pairwise.adds] at w₄
  obtain ⟨e', rfl⟩ := under_cpure.1 w₄
  obtain rfl := congrArg Prod.snd e'
  exact ⟨rfl, .inr ⟨⟨_, _, _, h3, h6⟩, ⟨not_le.1 (not_or.1 live).1, (not_or.1 live).2, (mem_sdiff.1 pass.2.1).1⟩, ok.1, ok.2,
    ⟨M, b2 ▸ congrArg (·.2.runs) e⟩, rfl, rfl, rfl, rfl⟩⟩
theorem pass_name {name' r} (h : named B t name' = named B t name) (h' : name'.1 = name.1)
    (w : Walk O ((DigestLayer.game A nb Λ B).host (.pass (.start j t name) 0) z) (r, z₂)) :
    Walk O ((DigestLayer.game A nb Λ B).host (.pass (.start j t name') 0) z) (r, z₂) := by
  have w := Carry.walk_game.1 w
  refine Carry.walk_game.2 ?_
  simp only [layer, Book.deed, Book.note, h, h'] at w ⊢
  exact w
end
variable {B : Stack G It Pad Share Long σ₀ R} (π : Site B α n) (L : List (Started G)) (H : Moulin.Engine.Party G → Host π.N) (P : Finset (Moulin.Engine.Party G))
  (ρ : ℕ)
structure Fits : Prop where
  apart : Disjoint P G.C
  host : ∀ i ∈ P, π.h i = some (H i) ∧ π.d.pk (H i) = π.dr.pk (π.N₀.host i) ∧ π.d.sk (H i) = π.dr.sk (π.N₀.host i)
  inj : ∀ i ∈ P, ∀ i' ∈ P, H i = H i' → i = i'
  small : #P ≤ 256
  tasks : ∀ y ∈ L, y.task.old ∪ y.task.new ⊆ P ∧ (∀ ρ', y.task.kind = .make ρ' → ρ' = ρ) ∧
    ∀ name, named π.one y.task name = y.named → named π.one y.task (name.1, name.2.1, 0, 0) = y.named
  route : π.route 0 ρ = some π.l
  table : ∀ c y, L[c]? = some y → ∀ s : Pairwise.Slot π.N₀, s.sender = y.seat → Keyed y.task y.seat s.receiver →
    ∃ m : Fin π.N.cap, m.val = sent L c s.receiver ∧ π.d.table (H s.receiver, m) = π.dr.table s
abbrev Site.old := Pairwise.keyed π.N₀ π.K π.nb (π.F π.d.pk) π.Γ π.see₀
abbrev Site.new := OnHosts.keyed π.N π.K ((n + 1) * π.nb) π.F π.Δ π.see
abbrev Site.low := Pairwise.Path.high (Λ := π.Γ) π.T π.N₀ π.O
abbrev Site.high := OnHosts.Path.high (N := π.N) (Λ := π.Δ) π.T π.O
def Level (s : π.old.σ) (s' : π.new.σ) : Prop := ∃ born u', born.idxOf ρ = 0 ∧ s.1 = π.dr ∧ s' = (π.d, u', π.up born s.2.2) ∧
  Alike π L H P s.2.2.2.1.1.runs.length s.2.1 u'
variable {π L H P ρ} (F : Fits π L H P ρ) {s s₁ : π.old.σ} {s' : π.new.σ} {born : List ℕ}
theorem wide_le {c} : (n + 1) * π.nb ≤ wide π.l c ↔ π.nb ≤ c := by
  have := π.l.2
  rw [wide, mul_comm c, ← not_lt, ← not_lt, not_iff_not]
  refine ⟨fun h => Nat.lt_of_mul_lt_mul_left (a := n + 1) (by omega), fun h => ?_⟩
  have := Nat.mul_le_mul_left (n + 1) h
  rw [Nat.mul_succ] at this
  omega
theorem aim_up {x z r z₁ v} (w : Walk π.O (π.Γ.host .book z) (r, z₁)) : π.Run (Coin.call (OnHosts.Low.aim (B := π.net) (π.l, x)))
    (π.up born ((), z, v)) ((r.1.aim (π.A π.d.pk) π.one r.2 x).map fun a => ⟨wide π.l a.run, a.seat, apart π.l a.task, a.step⟩)
    (π.up born ((), z₁, v)) := by
  rw [aim_on]
  exact Under.call ((OnHosts.Path.walk_inside (Λ := π.Δ) (Under.cmap _ (Under.call (book_up w).2.2))).map _)
include F
theorem go_up {x e y} (hx : ¬ Begins x) (w : Walk π.low (π.old.host (.go x e) s) (y, s₁)) (hL : s.2.2.2.1.1.runs <+: L)
    (l : Level π L H P ρ s s') : ∃ s₁', Walk π.high (π.new.host (.go (π.l, x) e) s') (y, s₁') ∧ Level π L H P ρ s₁ s₁' := by
  obtain ⟨_, u, ⟨⟩, z, v⟩ := s
  obtain ⟨born, u', hb, rfl, rfl, h⟩ := l
  obtain ⟨e₀, w⟩ := Carry.of_keyed w
  obtain ⟨a, s₂, w₁, w₂⟩ := under_cbind.1 w
  obtain ⟨r, h1, e₁⟩ := walk_map.1 (under_ccall.1 w₁)
  cases e₁
  obtain ⟨b, h2, e₂⟩ := under_cmap.1 (show Under _ _ _ _ r.1 r.2 from Carry.of_inside h1)
  have h3 := under_ccall.1 h2
  obtain ⟨b1, b2, -⟩ := book_up (π := π) (born := born) h3
  have first := aim_up (π := π) (born := born) (x := x) (v := v) h3
  rw [← e₂] at first
  have fin {p p'} (q : Sim π born p p' (Ends π L H P z.1.runs.length)) (w : π.Run₀ p ((), r.2, v) (y, s₁.2.1) s₁.2.2)
      (c : ∀ (a : Option ((Option B.Out × Book G It) × Shown G) × _) t, π.Run p' (π.up born ((), r.2, v)) a t → π.Run (OnHosts.layer π.K ((n + 1) * π.nb) true π.d.pk (π.d.table · |>.1)
        (.go (B := π.net) (π.l, x) e) u') (π.up born ((), z, v)) a t) :
      ∃ s₁', Walk π.high (π.new.host (.go (π.l, x) e) (π.d, u', π.up born ((), z, v))) (y, s₁') ∧ Level π L H P ρ s₁ s₁' := by
    obtain ⟨len, ⟨y', u₁⟩, p, rfl, A⟩ := q _ _ _ w
    exact ⟨_, OnHosts.Path.walk_keyed (c _ _ p), born, u₁, hb, e₀, rfl, by rw [len, b2]; exact A⟩
  rcases ha : r.1 with _ | ⟨c, j, t, st⟩ <;> rw [ha] at first w₂
  · refine fin (p' := (fun r : _ × Done π.T => (some (r.1, {}), u')) <$> Coin.call (OnHosts.Low.go (B := π.net) (π.l, x) 0))
      (Sim.bind (sim_go (π := π) hx 0) ?_) w₂ fun _ _ p => first.bind p
    rintro _ _ ⟨rfl, -⟩
    exact .pure ⟨rfl, h⟩
  obtain ⟨hs, y₀, hy, e1, e2⟩ := aim_run hx (e₂.symm.trans ha)
  replace hy : L[c]? = some y₀ := prefix_get hL (b1 ▸ hy)
  have few : ¬ 256 < #((apart π.l t).old ∪ (apart π.l t).new) := by
    rw [apart_old, apart_new, not_lt]
    exact (card_le_card ((show y₀.task = t from e2) ▸ (F.tasks y₀ (List.mem_of_getElem? hy)).1)).trans F.small
  refine fin (.ite (.pure (a' := (none, u')) ⟨rfl, h⟩) (sim_moves h hx hs e ⟨y₀, hy, e1, e2⟩)) w₂ fun _ _ p => first.bind ?_
  simp only [Option.map_some, wide_le, h.out, few, or_false]
  exact p
theorem start_up {j t name e y} (w : Walk π.low (π.old.host (.go (Turn.start j t name) e) s) (y, s₁)) (hL : s₁.2.2.2.1.1.runs <+: L)
    (more : s₁.2.2.2.1.1.runs ≠ s.2.2.2.1.1.runs) (l : Level π L H P ρ s s') : t.old ∪ t.new ⊆ P ∧ ∃ y' s₁',
      Walk π.high (π.new.host (.go (π.l, .start j t (name.1, name.2.1, 0, 0)) e) s') (y', s₁') ∧ Level π L H P ρ s₁ s₁' := by
  obtain ⟨_, u, ⟨⟩, z, v⟩ := s
  obtain ⟨born, u', hb, rfl, rfl, h⟩ := l
  obtain ⟨e₀, w⟩ := Carry.of_keyed w
  obtain ⟨_, u₁, ⟨⟩, z₂, v₂⟩ := s₁
  obtain ⟨rfl, ⟨-, e, -⟩ | ⟨⟨r, z₁, o, w₁, w₂⟩, ⟨r1, r2, hj⟩, keys, record, ⟨M, runs⟩, n1, n2, n3, n4⟩⟩ :=
    of_start (E := fun _ _ => True) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ => trivial) w
  · exact (more (congrArg Book.runs e)).elim
  dsimp only at hL more h runs r1 r2 n1 n2 n3 n4 e₀
  obtain ⟨c, hc⟩ : ∃ c, c = z.1.runs.length := ⟨_, rfl⟩
  rw [← hc] at h r1 r2 n4
  have hy : L[c]? = some ⟨j, t, named π.one t name, M⟩ := prefix_get hL (by rw [runs, hc]; exact List.getElem?_concat_length)
  obtain ⟨sub, home, plain⟩ := F.tasks _ (List.mem_of_getElem? hy)
  dsimp only at sub home plain
  have free {i} (hi : i ∈ t.old ∪ t.new) : i ∉ G.C := disjoint_left.1 F.apart (sub hi)
  have one {i i'} (hi : i ∈ P) (p : i' ∈ peers (apart π.l t) j) (q : u'.host i' = some (H i)) : i' = i := by
    have : i' ∈ P := sub (by simpa only [apart_old, apart_new] using (mem_sdiff.1 (mem_filter.1 p).1).1)
    exact F.inj _ this _ hi (Option.some.inj ((F.host _ this).1.symm.trans (h.host ▸ q)))
  have slot (i) (k : Keyed t j i) : ∃ s U, u.slot j i = some s ∧ u'.slot (apart π.l t) j i = some U ∧ U.slot.1 = H i ∧ Match π s U := by
    have hi := sub k.2.1
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 ((if_neg (free k.2.1)).mp (keys i k)).2
    obtain ⟨a, b⟩ : s.sender = j ∧ s.receiver = i := by
      unfold Pairwise.Notes.slot at hs
      split at hs <;> cases hs
      exact ⟨rfl, rfl⟩
    obtain ⟨m, hm, tab⟩ := F.table c _ hy s a (b ▸ k)
    rw [b] at hm tab
    have none : #{i' ∈ peers (apart π.l t) j | i' < i ∧ u'.host i' = some (H i)} = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun i' p ⟨l, q⟩ => l.ne (one hi p q))
    refine ⟨s, ⟨(H i, m), j, i, free hj, free k.2.1, k.1.symm⟩, hs, ?_, rfl, ⟨a.symm, b.symm⟩, tab, b ▸ (F.host i hi).1,
      H j, a ▸ (F.host j (sub hj)).1, a ▸ (F.host j (sub hj)).2.2⟩
    have e : u'.host i = some (H i) := h.host ▸ (F.host i hi).1
    simp only [OnHosts.Notes.slot, e, Option.bind_some, none, add_zero, h.used i hi, ← hm]
    exact dif_pos ⟨⟨free hj, free k.2.1, k.1.symm⟩, m.2⟩
  obtain ⟨b1, b2, -⟩ := book_up (π := π) (born := born) w₁
  have first := aim_up (π := π) (born := born) (x := .start j t (name.1, name.2.1, 0, 0)) (v := v₂) w₁
  rw [Book.aim, b1, ← hc] at first
  have p := pass_up (π := π) (born := born) (z := z₁) (x := .start j t (name.1, name.2.1, 0, 0)) (r := (o, .started))
    (pass_name (Λ := π.Λ.at π.l) (plain name rfl) rfl w₂) (by
    obtain ⟨_ | _ | _⟩ := t
    · cases home _ rfl; exact hb ▸ F.route
    all_goals
      intro x ne
      simp only [Site.rows, Function.update_of_ne ne]
      rintro ⟨_, ⟨⟩, -⟩)
  let own (i : Moulin.Engine.Party G) : Option (Use π.N ⊕ Bytes × Block) := if ¬ Keyed (apart π.l t) j i then none else
    if i ∈ G.C then some (.inr (π.K.enc (e.pk i) (e.seed i))) else (u'.slot (apart π.l t) j i).map .inl
  refine ⟨sub, some (o, { ct := fun i => (own i).elim [] (·.elim (π.d.table ·.slot |>.1) (·.1)) }), _,
    OnHosts.Path.walk_keyed (first.bind ?_), Stay.births B born (.start j t (name.1, name.2.1, 0, 0)) (.started (T := π.T)),
    { u' with
      own := Function.update u'.own (wide π.l c) own
      used := fun b => u'.used b + #{i ∈ peers (apart π.l t) j | u'.host i = some b} }, ?_, e₀, rfl, ?_⟩
  · simp only [Option.map_some, wide_le, h.out, r1.not_ge, r2, apart_old, apart_new, ((card_le_card sub).trans F.small).not_gt, or_false,
      if_false, OnHosts.moves]
    rw [if_pos]
    · refine OnHosts.Path.Run.bind (Under.call ((OnHosts.Path.walk_inside (Λ := π.Δ) (Under.cmap (·, π.d.pk) (Under.call p))).map _)) ?_
      simp only [OnHosts.adds, widen]
      exact .pure _
    refine ⟨by rw [h.host, (F.host j (sub hj)).1]; rfl, fun i k => ?_, fun no hno ho => ?_⟩
    · rw [keyed_apart] at k
      obtain ⟨s, U, -, a, b, -⟩ := slot i k
      rw [if_neg (free k.2.1)]
      exact ⟨U, a, by rw [b, (F.host i (sub k.2.1)).2.1]; exact ((if_neg (free k.2.1)).mp (keys i k)).1⟩
    · rw [record_apart] at hno
      obtain ⟨no, a, rfl⟩ := Option.map_eq_some_iff.1 hno
      exact h.record _ _ ▸ record no a ho
  · obtain ⟨_ | _ | _⟩ := t
    · cases home _ rfl
      simp only [Stay.births]
      split
      · exact hb
      · rw [List.eq_nil_of_length_eq_zero ((List.idxOf_eq_length ‹_›).symm.trans hb)]; simp
    all_goals exact hb
  refine ⟨h.host, fun i hi => ?_, fun r i => ?_, n1 ▸ h.rid, n2 ▸ h.run, n2 ▸ h.record, n3 ▸ h.out⟩
  · rw [runs, List.length_append, ← hc, List.length_singleton, sent, List.take_add_one, hy, List.countP_append, ← sent, ← h.used i hi]
    refine congrArg (u'.used (H i) + ·) ?_
    by_cases k : Keyed t j i
    · rw [show {i' ∈ peers (apart π.l t) j | u'.host i' = some (H i)} = {i} from
        eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨by
        rw [apart_old, apart_new]; exact mem_sdiff.2 ⟨k.2.1, free k.2.1⟩, (keyed_apart π.l).symm ▸ k⟩, h.host ▸ (F.host i hi).1⟩,
        fun i' q => one hi (mem_filter.1 q).1 (mem_filter.1 q).2⟩]
      simp [k]
    · rw [show {i' ∈ peers (apart π.l t) j | u'.host i' = some (H i)} = ∅ from filter_eq_empty_iff.2 fun i' p q => k (by
        cases one hi p q; exact keyed_apart (t := t) π.l ▸ (mem_filter.1 p).2)]
      simp [k]
  · rw [n4]
    by_cases e : r = c
    · subst e
      simp only [Function.update_self, own, keyed_apart]
      by_cases k : Keyed t j i
      · obtain ⟨s, U, a, b, -, M⟩ := slot i k
        exact .inr ⟨_, hy, k, s, U, by simp [k, free k.2.1, a], by simp [k, free k.2.1, b], M⟩
      · exact .inl ⟨if_pos k, if_pos k⟩
    · simp only [Function.update_of_ne e, Function.update_of_ne (mt wide_eq.1 e)]
      exact h.own r i
end MoulinUnaided.Whole.DigestLayer.Lines.Even
