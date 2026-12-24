import RobustTables.Proof.Luck.TestingValues
import RobustTables.Proof.Luck.Flat
import RobustTables.Proof.Sound.Paths

/-! # The tests of (A2): moves and orders under fixed functions -/
noncomputable section
namespace RobustTables.Luck.Tests
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
variable {p : Profile} {X : Firm p} {α : Type} (C C' : Finset p.Party) (Q : ℕ) (key : Key) (g : X.Fixed) (Z : X.Cheats)

/-- One order under fixed functions. -/
def Ord (x : Bytes ⊕ X.Order) (u : Both' Z) (r : Two (fun _ => Out) Order.Reply x) (u' : Both' Z) : Prop :=
  Plays C C' Q key g (network C Z x u.1) u.2 (r, u'.1) u'.2
abbrev Goes (A : X.Office α) (u : Both' Z) (a : α) (u' : Both' Z) : Prop := Path (Ord C C' Q key g Z) A u a u'
/-- The attempt has these named points and this nonce. -/
structure Stands (a : Name) (m : Named X.R) (n : p.Party → X.Keys) (x : Nonce p.seeds) (s : X.State) : Prop where
  sane : Sane C key s
  names : s.1.names (some (.attempt a)) = some m
  points : s.1.points a = n
  nonce : s.2.2.nonces a = x
variable {C C' Q key g Z} {a : Name} {m : Named X.R} {n : p.Party → X.Keys} {x : Nonce p.seeds} {s t : X.State} {u u' : Both' Z} {ε : ℝ}
theorem Stands.at' (h : Stands C key a m n x s) : s.1.at' (some (.attempt a)) = m := by simp [Front.at', h.names]
theorem Stands.plays (hk : Sound.Keeps) (fine : X.Fine C C' ε) {A : X.Player α} {r : α} (h : Plays C C' Q key g A s r t) (i : Stands C key a m n x s) :
    Stands C key a m n x t :=
  (Path.keeps (I := Stands C key a m n x) (L := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) (fun y s r t hm i => by
    obtain ⟨sn, l⟩ := (hk p X C C' Q ε key g fine).2 y s r t hm i.sane
    have nm : s.1.names (some (.attempt a)) ≠ none := by simp [i.names]
    exact ⟨⟨sn, l.names _ _ i.names, (l.points a nm).trans i.points, (l.nonces a (i.sane.named _ nm)).trans i.nonce⟩, trivial⟩) h i).1
theorem Stands.goes (hk : Sound.Keeps) (fine : X.Fine C C' ε) {A : X.Office α} {r : α} (h : Goes C C' Q key g Z A u r u') (i : Stands C key a m n x u.2) :
    Stands C key a m n x u'.2 :=
  (Path.keeps (I := fun u : Both' Z => Stands C key a m n x u.2) (L := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ hm i => ⟨i.plays hk fine hm, trivial⟩) h i).1

/-! ## Moves -/
theorem plays_play {y : X.Move} {r} : Plays C C' Q key g (play y) s r t ↔ (r, t) ∈ (fixed g (move C C' Q key y s)).support := path_call
theorem mem_keys {b : Name} {k} : k ∈ (fixed g (keysOf b)).support ↔ k = g.keys b := mem_fixed_own
theorem mem_early {z : X.Early} {y} : y ∈ (fixed g (early z)).support ↔ y = g.early z := mem_fixed_own
theorem mem_trueSums {F : X.Front} {V : Vault p} {b K r j y} : y ∈ (fixed g (trueSums C' F V b K r j)).support ↔
    y = sums C' (F.at' (some (.attempt b))) (F.points b) b (V.nonces b).x (V.nonces b).mask (g.keys b) (g.early (.blend b K r)) j := by
  simp only [trueSums, mem_fixed_bind, mem_keys, mem_fixed_pure, exists_eq_left]
  exact ⟨fun ⟨_, h, e⟩ => by rw [e, mem_early.1 h], fun e => ⟨_, mem_early.2 rfl, e⟩⟩
theorem plays_sums {j b r y} (h : Plays C C' Q key g (play (.sums j b r)) s y t) : t.1.chosen = s.1.chosen ∧ ∀ z ∈ y, s.1.Audits j b ∧
    z = sums C' (s.1.at' (some (.attempt b))) (s.1.points b) b (s.2.2.nonces b).x (s.2.2.nonces b).mask (g.keys b)
      (g.early (.blend b ((s.1.chosen (X.batch (.attempt b))).getD ∅) r)) j := by
  obtain ⟨F, W, V⟩ := s
  rw [plays_play] at h
  simp only [Firm.move] at h
  split_ifs at h with c
  · obtain ⟨z, hz, e⟩ := mem_fixed_map.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨rfl, fun z' e => by obtain rfl := Option.some.inj e; exact ⟨c.1, mem_trueSums.1 hz⟩⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_fixed_pure.1 h)
    exact ⟨rfl, fun _ e => nomatch e⟩
theorem plays_single {j b y} (h : Plays C C' Q key g (play (.single j b)) s y t) : ∀ z ∈ y, z = keyPoints C' (s.1.points b) b (g.keys b) j := by
  obtain ⟨F, W, V⟩ := s
  rw [plays_play] at h
  simp only [Firm.move] at h
  split_ifs at h with c
  · obtain ⟨k, hk, e⟩ := mem_fixed_map.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    intro z e; obtain rfl := Option.some.inj e; rw [mem_keys.1 hk]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_fixed_pure.1 h)
    exact fun _ e => nomatch e
theorem plays_judge {j c} {y : Prop} (h : Plays C C' Q key g (play (.judge j c)) s y t) :
    t = s ∧ (y → ∃ z ∈ (fixed g (c.holds C' s.1 s.2.2 j)).support, z) := by
  obtain ⟨F, W, V⟩ := s
  rw [plays_play] at h
  simp only [Firm.move] at h
  obtain ⟨z, hz, e⟩ := mem_fixed_map.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact ⟨rfl, fun y => ⟨z, hz, y.1⟩⟩
theorem joined_eq {β : Type} {d v : β} {l : List (Name × Option β)} {y : Name → β} (h : joined d l = some y) (ha : ∃ e ∈ l, e.1 = a)
    (hv : ∀ e ∈ l, e.1 = a → ∀ z ∈ e.2, z = v) : y a = v := by
  unfold joined at h
  split_ifs at h with c
  obtain rfl := Option.some.inj h
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun e : Name × Option β => decide (e.1 = a)) (xs := l)).2 (by simpa using ha))
  have m := List.mem_of_find?_eq_some he
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (c e m)
  simp only [he, Option.bind_some, hz, Option.getD_some]
  exact hv e m (by simpa using List.find?_some he) z hz
theorem pair_left {β γ : Type} {P : β → γ → Prop} {l : List β} {l' : List γ} (h : List.Forall₂ P l l') {b : β} (hb : b ∈ l) : ∃ c ∈ l', P b c := by
  induction h with
  | nil => exact nomatch hb
  | cons h _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨c, hc, e⟩ := ih hb; exact ⟨c, List.mem_cons_of_mem _ hc, e⟩
theorem pair_right {β γ : Type} {P : β → γ → Prop} {l : List β} {l' : List γ} (h : List.Forall₂ P l l') {c : γ} (hc : c ∈ l') : ∃ b, P b c := by
  induction h with
  | nil => exact nomatch hc
  | cons h _ ih =>
    rcases List.mem_cons.1 hc with rfl | hc
    exacts [⟨_, h⟩, ih hc]
/-- An honest answer in the round of sums holds the true points. -/
theorem honest_sums (hk : Sound.Keeps) (fine : X.Fine C C' ε) {K : Finset Name} {r j y} (hK : a ∈ K)
    (h : Plays C C' Q key g (Round.honest j (.sums K r)) s y t) (i : Stands C key a m n x s ∧ ∀ K' ∈ s.1.chosen (X.batch (.attempt a)), K' = K) :
    (Stands C key a m n x t ∧ ∀ K' ∈ t.1.chosen (X.batch (.attempt a)), K' = K) ∧
      ∀ z ∈ y, z a = sums C' m n a x.x x.mask (g.keys a) (g.early (.blend a K r)) j := by
  obtain ⟨l, hl, rfl⟩ := path_map.1 h
  obtain ⟨i', f⟩ := path_mapM (I := fun _ s => Stands C key a m n x s ∧ ∀ K' ∈ s.1.chosen (X.batch (.attempt a)), K' = K)
    (P := fun b (e : Name × Option X.Sums) => e.1 = b ∧ (b = a → ∀ z ∈ e.2, z = sums C' m n a x.x x.mask (g.keys a) (g.early (.blend a K r)) j))
    (fun b _ s e t i h => by
      obtain ⟨y, h', rfl⟩ := path_map.1 h
      obtain ⟨c, v⟩ := plays_sums h'
      refine ⟨⟨i.1.plays hk fine h', c ▸ i.2⟩, rfl, ?_⟩
      rintro rfl z hz
      obtain ⟨⟨-, K', hK', -⟩, rfl⟩ := v z hz
      have e : s.1.chosen (X.batch (.attempt b)) = some K := by rw [← i.2 K' hK']; exact hK'
      rw [i.1.at', i.1.points, i.1.nonce, e, Option.getD_some]) hl i
  refine ⟨i', fun z hz => joined_eq hz ?_ fun e he ea => ?_⟩
  · obtain ⟨e, he, pe⟩ := pair_left f (mem_toList.2 hK)
    exact ⟨e, he, pe.1⟩
  · obtain ⟨b, pe⟩ := pair_right f he
    exact pe.2 (pe.1.symm.trans ea)

/-! ## Orders -/
theorem ord_early {z : X.Early} {r} (h : Ord C C' Q key g Z (.inr (.early z)) u r u') : u' = u ∧ r = g.early z := by
  obtain ⟨y, h', e⟩ := path_map.1 h
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  obtain ⟨z, hz, e'⟩ := mem_fixed_map.1 (plays_play.1 h')
  obtain ⟨e₃, e₄⟩ := Prod.mk.inj e'
  exact ⟨Prod.ext e₂ e₄, e₁.trans (e₃.trans (mem_early.1 hz))⟩
/-- In a round, the answers of honest parties are those of their code. -/
theorem ord_round {S : Finset p.Party} {r : X.Round} {y : p.Party → Option r.Answer} {I : X.State → Prop} {P : p.Party → Option r.Answer → Prop}
    (hh : ∀ j s z t, I s → Plays C C' Q key g (r.honest j) s z t → I t ∧ P j z) (h : Ord C C' Q key g Z (.inr (.round S r)) u y u') (i : I u.2) :
    ∀ j ∈ S \ C, P j (y j) := by
  obtain ⟨v, t, h1, h2⟩ := path_bind.1 h
  obtain ⟨⟨c, N⟩, t', -, h3⟩ := path_bind.1 h2
  have e := (Prod.mk.inj (path_pure.1 h3).1).1
  have := (path_each (I := fun _ => I) (P := fun j z => j ∈ S \ C → P j z) (fun j s z t i h => by
    rcases path_ite.1 h with ⟨-, h⟩ | ⟨c, h⟩
    · exact ⟨(hh j s z t i h).1, fun _ => (hh j s z t i h).2⟩
    · exact ⟨(path_pure.1 h).2 ▸ i, fun c' => absurd c' c⟩) h1 i).2
  intro j hj
  rw [e]; simp only [if_neg (mem_sdiff.1 hj).2]
  exact this j hj
theorem path_raise {σ : Type} {step : (x : Bytes ⊕ X.Order) → σ → Two (fun _ => Out) Order.Reply x → σ → Prop} {e : Event p} {s t : σ}
    (h : Path step (raise (X := X) e).run s (.ok ()) t) : e.named = ∅ ∧ e.late = ∅ ∧ t = s := by
  unfold raise at h
  rcases path_run_ite.1 h with ⟨-, h⟩ | ⟨c, h⟩
  · exact nomatch (path_run_throw.1 h).1
  · rw [not_nonempty_iff_eq_empty, Event.all, union_eq_empty] at c
    exact ⟨c.1, c.2, (path_run_pure.1 h).2⟩
theorem path_ok_bind {σ β : Type} {step : (x : Bytes ⊕ X.Order) → σ → Two (fun _ => Out) Order.Reply x → σ → Prop} {c : X.Work α} {f : α → X.Work β} {s t : σ} {b : β}
    (h : Path step (c >>= f).run s (.ok b) t) : ∃ a v, Path step c.run s (.ok a) v ∧ Path step (f a).run v (.ok b) t :=
  (path_run_bind.1 h).resolve_left fun ⟨_, _, e⟩ => nomatch e
theorem goes_orders {o : X.Order} {r} (h : Goes C C' Q key g Z (orders o).run u (.ok r) u') : Ord C C' Q key g Z (.inr o) u r u' := by
  obtain ⟨a, h', e⟩ := path_run_lift.1 h
  exact Except.ok.inj e ▸ path_call.1 h'
theorem goes_round {S : Finset p.Party} {r : X.Round} {y} (h : Goes C C' Q key g Z (round S r).run u (.ok y) u') :
    ∃ z, Ord C C' Q key g Z (.inr (.round S r)) u z u' ∧ ∀ j ∈ S, z j = some (y j) := by
  obtain ⟨z, v, h1, h3⟩ := path_ok_bind h
  obtain ⟨_, v', h2, h4⟩ := path_ok_bind h3
  obtain ⟨-, l, rfl⟩ := path_raise h2
  obtain ⟨e, rfl⟩ := path_run_pure.1 h4
  obtain rfl := Except.ok.inj e
  refine ⟨z, goes_orders h1, fun j hj => ?_⟩
  have : z j ≠ none := fun c => notMem_empty j (l ▸ mem_filter.2 ⟨hj, c⟩)
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 this
  simp [hw]
/-- Accounts that end with no event hold on the true points of each prover. -/
theorem goes_accounts (hk : Sound.Keeps) (fine : X.Fine C C' ε) {S : Finset p.Party} {c : p.Party → X.Fore}
    (h : Goes C C' Q key g Z (accounts S fun j => .inl (c j)).run u (.ok ()) u') (i : Stands C key a m n x u.2) :
    ∀ j ∈ S, ∃ t, Stands C key a m n x t ∧ ∃ z ∈ (fixed g ((c j).holds C' t.1 t.2.2 j)).support, z := by
  obtain ⟨e, v, h1, h2⟩ := path_ok_bind h
  obtain ⟨nm, l, rfl⟩ := path_raise h2
  obtain ⟨e', h5, e''⟩ := path_run_lift.1 h1
  obtain rfl := Except.ok.inj e''
  obtain ⟨r, h6, rfl⟩ := path_map.1 h5
  obtain ⟨seen, s, h0, h8⟩ := path_bind.1 (path_call.1 h6)
  obtain ⟨⟨w, N⟩, t, h3, h7⟩ := path_bind.1 h8
  obtain ⟨r', h4, e⟩ := path_map.1 h7
  obtain rfl := (Prod.mk.inj e).1
  let T (j : p.Party) (y : Option Prop) := ∀ z ∈ y, z → ∃ t, Stands C key a m n x t ∧ ∃ z ∈ (fixed g ((c j).holds C' t.1 t.2.2 j)).support, z
  have first := (path_each_still (P := T) (fun j y t' h => by
    rcases path_ite.1 h with ⟨-, h'⟩ | ⟨-, h'⟩
    · obtain ⟨z, h'', rfl⟩ := path_map.1 h'
      exact ⟨(plays_judge h'').1, fun z' e' _ => ⟨_, i, (plays_judge h'').2 (by by_contra c; simp [c] at e')⟩⟩
    · obtain ⟨e, e'⟩ := path_pure.1 h'
      exact ⟨e', fun _ e'' => nomatch e.symm.trans e''⟩) h0).2
  have it := (i.plays hk fine h0).plays hk fine h3
  intro j hj
  have := (path_each_still (P := T) (fun j y t' h => by
    rcases path_ite.1 h with ⟨-, h'⟩ | ⟨-, h'⟩
    · cases e : w j with
      | none => rw [e] at h'; exact ⟨h'.2, fun _ e'' => nomatch h'.1.symm.trans e''⟩
      | some b =>
        rw [e] at h'
        rcases path_ite.1 h' with ⟨-, h'⟩ | ⟨-, h'⟩
        · obtain ⟨z, h'', e⟩ := path_map.1 h'
          exact ⟨(plays_judge h'').1, fun z' e' k => by obtain rfl := Option.some.inj (e.symm.trans e'); exact ⟨_, it, (plays_judge h'').2 k⟩⟩
        · exact ⟨h'.2, fun z' e' k => (Option.some.inj (h'.1.symm.trans e') ▸ k).elim⟩
    · exact ⟨h'.2, h'.1 ▸ first j⟩) h4).2 j
  have ne : r j ≠ none := fun c => notMem_empty j (l ▸ mem_filter.2 ⟨hj, c⟩)
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 ne
  exact this z hz (by_contra fun c => notMem_empty j (nm ▸ mem_filter.2 ⟨hj, z, hz, c⟩))

end RobustTables.Luck.Tests
