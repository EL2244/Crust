import OutsideTables.Proof.Wire.Ends.Keeps.Step
import Common.Ladder.Proof.Each

/-! # Each move keeps the invariant, and each post is allowed -/
noncomputable section
namespace OutsideTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Position Fp Split)
variable {p : Profile} {R : Rings p} {C : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ} {key : Key} {H : Bytes → Out}
  {s t : State R} {B : Board R} {B' : Book p} {V' : Vault p} {b : Name} {x : Order p}

theorem inv_first : Inv C Cs cap key ({} : State R) {} :=
  ⟨⟨nofun, .first, ⟨Set.finite_empty, (Set.ncard_empty _).symm, Nat.zero_le _⟩, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩, nofun, nofun, nofun, by simp,
    fun _ _ e => e.elim (fun e => (e rfl).elim) fun ⟨_, e, _⟩ => e.elim⟩,
    rfl, rfl, rfl, fun _ => ⟨by simp, nofun⟩, by simp, by simp, by simp, ⟨by simp, nofun⟩, by simp⟩
theorem inv_core {B₂ : Board R} (i : Inv C Cs cap key s B) (e : core B₂ = core B) : Inv C Cs cap key s B₂ := by
  simp only [core, Prod.mk.injEq] at e
  obtain ⟨a, b, c, d, f, g⟩ := e
  exact ⟨i.1, a ▸ i.2.stored, c ▸ i.2.handed, d ▸ i.2.given, b ▸ i.2.jobs, by rw [f, b]; exact i.2.count, g ▸ i.2.lists, g ▸ i.2.masks, g ▸ i.2.opens,
    g ▸ i.2.answers⟩
theorem no_jobs (i : Inv C Cs cap key s B) (e : s.desk.book.key = none) :
    (∀ b, ∀ ν ∈ s.desk.named b, False) ∧ (∀ b, ∀ J ∈ B.jobs b, False) ∧ B.key = none := by
  have nn (b ν) (h : ν ∈ s.desk.named b) : False := (i.1.named b ν h).1 e
  have nh (a b) (h : (a, b) ∈ s.desk.handed) : False := (Option.ne_none_iff_exists'.1 (i.1.handed a b h).2.1).elim (nn b)
  exact ⟨nn, fun b J h => (by rw [(i.2.jobs b).1.2 fun a => nh a b] at h; cases h), by rw [i.2.stored, e]; rfl⟩
theorem inv_stored (named) (i : Inv C Cs cap key s B) (e : s.desk.book.key = none) : let D : Book p := { s.desk.book with key := some key.pub, keyed := True }
    Inv C Cs cap key { s.after D s.vault with desk := { (s.after D s.vault).desk with key := named } } { B with key := some (keyed key named) } :=
  have ⟨nn, nj, _⟩ := no_jobs i e
  ⟨⟨fun _ h => (Option.some.inj h).symm, (i.1.loc.next (Q := cap) (G := fun _ => True) (.key e)).2, i.1.counted, i.1.off, i.1.committed,
    fun b ν h => (nn b ν h).elim, i.1.handed, i.1.given, i.1.took⟩, rfl, i.2.handed, i.2.given, fun b => ⟨(i.2.jobs b).1, fun J h => (nj b J h).elim⟩,
    i.2.count, i.2.lists, i.2.masks, i.2.opens, i.2.answers⟩
theorem inv_unstored (i : Inv C Cs cap key s B) (e : s.desk.book.key = none) :
    Inv C Cs cap key (s.after { s.desk.book with key := none, keyed := True } s.vault) B :=
  have ⟨nn, nj, st⟩ := no_jobs i e
  ⟨⟨nofun, (i.1.loc.next (Q := cap) (G := fun _ => True) (.key e)).2, i.1.counted, i.1.off, i.1.committed, fun b ν h => (nn b ν h).elim, i.1.handed,
    i.1.given, i.1.took⟩, st, i.2.handed, i.2.given, fun b => ⟨(i.2.jobs b).1, fun J h => (nj b J h).elim⟩, i.2.count, i.2.lists, i.2.masks,
    i.2.opens, i.2.answers⟩
theorem goes_key {ans gate r} {D : Book p} {V} (g : Goes H key C Cs cap ans gate D V .key r B' V') : V' = V ∧ ((r = none ∨ D.key ≠ none) ∧ B' = D ∨
    D.key = none ∧ (r = some key.pub ∧ B' = { D with key := some key.pub, keyed := True } ∨ r = none ∧ B' = { D with key := none, keyed := True })) := by
  cases g with
  | refused => exact ⟨rfl, .inl ⟨.inl rfl, rfl⟩⟩
  | known e => exact ⟨rfl, .inl ⟨.inr (by simp [e]), rfl⟩⟩
  | key e => refine ⟨rfl, .inr ⟨e, ?_⟩⟩; split_ifs; exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩]
  | failed _ _ h => rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h

/-! ## Commit and the hand-off -/
theorem each_support {α : Type} {n : ℕ} {f : Fin n → PMF α} {y} (h : y ∈ (each n f).support) (i) : y i ∈ (f i).support := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨v, hv, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    exact Fin.cases ha (ih hv) i
/-- The noises vanish off the honest makers. -/
theorem noises_off {u : Split p.helpers} {n z y} (h : y ∈ (noises C u n z).support) (a) :
    (a ∉ p.wide n \ C → (y a).1 = 0) ∧ (a ∉ p.narrow n \ C → (y a).2 = 0) := by
  have e := each_support h a
  split_ifs at e with c
  · rw [(PMF.mem_support_pure_iff ..).1 e]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  · obtain ⟨v, hv, e⟩ := (PMF.mem_support_bind_iff ..).1 e
    obtain ⟨w, hw, e⟩ := (PMF.mem_support_bind_iff ..).1 e
    rw [(PMF.mem_support_pure_iff ..).1 e]
    refine ⟨fun m => funext fun i => ?_, fun m => funext fun i => ?_⟩
    · have := each_support hv i; rw [if_neg fun k => m (mem_sdiff.2 ⟨k, c⟩)] at this; exact (PMF.mem_support_pure_iff ..).1 this
    · have := each_support hw i; rw [if_neg fun k => m (mem_sdiff.2 ⟨k, c⟩)] at this; exact (PMF.mem_support_pure_iff ..).1 this
theorem has_attempt {n} : x.Has b (.attempt n) ↔ ∃ i < x.attempts, nameOf b i = n :=
  ⟨fun h => ⟨_, h.2, by rw [← h.1]; exact Nat.pair_unpair _⟩, fun ⟨_, a, e⟩ => by subst e; simpa [Order.Has, batch, named] using a⟩
theorem mid_commit {i u r} (m : Mid C cap s b x t) (hi : i < x.attempts)
    (g : Goes H key C Cs cap (half key) True t.desk.book t.vault (.commit (nameOf b i) u) r B' V') : V' = t.vault ∧ (r = none → B' = t.desk.book) ∧
      (r ≠ none → nameOf b i ∉ t.desk.book.committed ∧ B'.committed = insert (nameOf b i) t.desk.book.committed ∧
        ∀ z, ∀ y ∈ (noises C u (nameOf b i) z).support, Mid C cap s b x { t.after B' V' with noise := update t.noise (nameOf b i) y }) := by
  cases g with
  | refused => exact ⟨rfl, fun _ => rfl, fun h => (h rfl).elim⟩
  | failed _ _ h => rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  | commit _ _ c lt _ e =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 e)
    obtain ⟨fin, tr, -⟩ := m.counted
    refine ⟨rfl, nofun, fun _ => ⟨c, rfl, fun z y hy => ⟨?_, m.vault, m.given, ⟨fin.insert _, ?_, lt⟩, fun n a => ?_, fun n h => ?_, fun n h => ?_⟩⟩⟩
    · simp only [State.after]; rw [m.desk]
    · exact (congrArg (· + 1) tr).trans (Set.ncard_insert_of_notMem c fin).symm
    · by_cases k : n = nameOf b i
      · subst k; simpa only [update_self] using noises_off hy a
      · simpa only [update_of_ne k] using m.off n a
    · exact ⟨.inr (m.old n h).1, (update_of_ne (by rintro rfl; exact c (m.old _ h).1) ..).trans (m.old n h).2⟩
    · exact h.elim (fun h => .inr (has_attempt.2 ⟨i, hi, h.symm⟩)) (m.new n)
theorem naming_key (W : Desk R) (b ν a) : ((W.naming b ν).points a).toKeyPart = W.key a := rfl
theorem naming_some {W : Desk R} {ν} (h : W.named b = some ν) (k : ∀ a, (ν.points a).toKeyPart = W.key a) (ν₀) : W.naming b ν₀ = ν := by
  simp only [Desk.naming, h, Option.getD_some, ← k]
theorem inv_named {a} (ν₀) (i : Inv C Cs cap key s B) (hx : s.desk.book.orders b = some x) (rd : s.desk.Ready C a b x) (m : Mid C cap s b x t) :
    Inv C Cs cap key (t.naming b (s.desk.naming b ν₀)) B := by
  obtain ⟨W, V, y, γ⟩ := t
  obtain ⟨d, rfl, rfl, ct, off, old, new⟩ := m
  dsimp only at d ct off old new
  generalize W.book.committed = c, W.book.tries = n at d ct old new
  subst d
  have kp := i.1
  have nm {c} (h : s.desk.named c ≠ none) : update s.desk.named b (some (s.desk.naming b ν₀)) c = s.desk.named c := by
    by_cases e : c = b
    · subst e
      obtain ⟨ν, h⟩ := Option.ne_none_iff_exists'.1 h
      rw [update_self, naming_some h (kp.named _ ν h).2, h]
    · exact update_of_ne e ..
  have loc := kp.loc
  refine ⟨⟨kp.pub, loc.of_stays (.of_marks rfl rfl rfl rfl rfl rfl (fun _ _ => id) fun _ _ => id) rfl rfl rfl loc.newest loc.live, ct, off,
    fun k h => (new k h).elim (fun h => ?_) fun h => ?_, fun k ν h => ⟨rd.2.1, ?_⟩, fun a k h => ?_, kp.given, kp.took⟩,
    i.2.stored, i.2.handed, i.2.given, fun k => ⟨(i.2.jobs k).1, fun J h => ?_⟩, i.2.count.trans (congrArg _ (Set.ext fun k => ?_)), i.2.lists, i.2.masks,
    i.2.opens, i.2.answers⟩
  · obtain ⟨u, v, w⟩ := kp.committed k h
    exact ⟨u, (nm v).trans_ne v, w⟩
  · have e : k.unpair.1 = b := h.1
    exact ⟨rd.2.2.2.2 _ h nofun, by simp [State.naming, e], x, e ▸ hx, e ▸ h⟩
  · by_cases e : k = b
    · subst e; obtain rfl : s.desk.naming k ν₀ = ν := by simpa [State.naming] using h
      exact fun _ => rfl
    · exact (kp.named k ν ((update_of_ne e ..).symm.trans h)).2
  · obtain ⟨u, v, z, hz, f, g, w⟩ := kp.handed a k h
    exact ⟨u, (nm v).trans_ne v, z, hz, f, fun n e => (old n (g n e)).1, w⟩
  · obtain ⟨z, hz, rfl⟩ := (i.2.jobs k).2 J h
    obtain ⟨a, ha⟩ : ∃ a, (a, k) ∈ s.desk.handed := by
      by_contra u; rw [(i.2.jobs k).1.2 (by simpa using u)] at h; cases h
    obtain ⟨-, v, z', hz', -, g, -⟩ := kp.handed a k ha
    obtain rfl : z' = z := Option.some.inj (hz'.symm.trans hz)
    refine ⟨z', hz, ?_⟩
    have e (W : Desk R) (a : W.named k = s.desk.named k) (b : W.key = s.desk.key) : W.naming k = s.desk.naming k := by simp only [Desk.naming, a, b]
    refine Eq.trans ?_ (congrArg (jobOf key _ k z') (e _ ?_ ?_)).symm
    · refine (jobOf_congr (fun n e => ⟨?_, ?_⟩) fun _ _ => ?_).symm
      exacts [(old n (g n e)).2, rfl, rfl]
    exacts [nm v, rfl]
  · refine and_congr_left fun h => ⟨fun e => (old k e).1, fun e => (new k e).elim id fun e => ?_⟩
    obtain ⟨a, ha⟩ : ∃ a, (a, k.unpair.1) ∈ s.desk.handed := by
      by_contra u; exact h ((i.2.jobs _).1.2 (by simpa using u))
    obtain ⟨-, -, z, hz, -, g, -⟩ := kp.handed a _ ha
    obtain rfl : k.unpair.1 = b := e.1
    obtain rfl : z = x := Option.some.inj (hz.symm.trans hx)
    exact g k e
theorem inv_gave {a} (i : Inv C Cs cap key t B) (hx : t.desk.book.orders b = some x) (rd : t.desk.Ready C a b x) (nm : t.desk.named b ≠ none)
    (all : ∀ i < x.attempts, nameOf b i ∈ t.desk.book.committed) : let J := jobOf key t b x (t.desk.naming b)
    B.Allows C Cs cap (.hand a b J) ∧ ∀ c, Inv C Cs cap key (t.gave a b (some c)) (gave B a b J c) := by
  intro J
  have kp := i.1
  have has (n) (h : x.Has b (.attempt n)) : n ∈ t.desk.book.committed := by obtain ⟨k, u, rfl⟩ := has_attempt.1 h; exact all k u
  have old (h : B.jobs b ≠ none) : B.jobs b = some J := by
    obtain ⟨J', h⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨z, hz, rfl⟩ := (i.2.jobs b).2 J' h
    obtain rfl : z = x := Option.some.inj (hz.symm.trans hx)
    exact h
  have more (h : B.jobs b = none) : B.count + x.attempts = {n ∈ t.desk.book.committed | update B.jobs b (some J) n.unpair.1 ≠ none}.ncard := by
    have e : {n ∈ t.desk.book.committed | update B.jobs b (some J) n.unpair.1 ≠ none} =
        {n ∈ t.desk.book.committed | B.jobs n.unpair.1 ≠ none} ∪ nameOf b '' Set.Iio x.attempts := Set.ext fun n => by
      by_cases u : n.unpair.1 = b
      · simp only [Set.mem_setOf, Set.mem_union, u, update_self, h, ne_eq, not_true, and_false, false_or, reduceCtorEq, not_false_eq_true, and_true]
        refine ⟨fun c => ?_, fun ⟨k, c, d⟩ => d ▸ all k c⟩
        obtain ⟨-, -, z, hz, f⟩ := kp.committed n c
        rw [u] at hz f
        obtain rfl : z = x := Option.some.inj (hz.symm.trans hx)
        exact has_attempt.1 f
      · simp only [Set.mem_setOf, Set.mem_union, update_of_ne u]
        exact (or_iff_left fun ⟨k, _, d⟩ => u (by simp [← d])).symm
    have dj : Disjoint {n ∈ t.desk.book.committed | B.jobs n.unpair.1 ≠ none} (nameOf b '' Set.Iio x.attempts) :=
      Set.disjoint_left.2 fun n c ⟨k, _, d⟩ => c.2 (by simpa [← d] using h)
    rw [e, Set.ncard_union_eq dj (kp.counted.1.subset (Set.sep_subset ..)) ((Set.finite_Iio _).image _),
      Set.ncard_image_of_injective _ (f := nameOf b) fun _ _ c => (Nat.pair_eq_pair.1 c).2, ← i.2.count]
    simp
  have ng : t.given b a = none := by by_contra u; exact rd.2.2.2.1 ((kp.given a b).1 u)
  refine ⟨⟨rd.1, ?_, rd.2.2.1, i.2.handed ▸ rd.2.2.2.1, ⟨fun n j => ?_, fun n l => ?_⟩, ?_⟩, fun c => ⟨⟨kp.pub, kp.loc, kp.counted, kp.off, kp.committed, kp.named,
    fun l k h => ?_, fun l k => ?_, fun j y h z hz l hl => ?_⟩, ?_⟩⟩
  · rw [i.2.stored]; simpa using rd.2.1
  · simp only [J, jobOf, truth]; split_ifs <;> simp; tauto
  · simp only [J, jobOf]; split_ifs
    exacts [kp.off n l, ⟨fun _ => rfl, fun _ => rfl⟩]
  · by_cases h : B.jobs b = none
    · exact .inr ⟨h, (more h).trans_le ((Set.ncard_le_ncard (fun _ c => c.1) kp.counted.1).trans (kp.counted.2.1 ▸ kp.counted.2.2))⟩
    · exact .inl (old h)
  · rcases h with h | h
    · cases h; exact ⟨rd.1, nm, x, hx, rd.2.2.1, has, fun n e => rd.2.2.2.2 _ e nofun⟩
    · exact kp.handed l k h
  · have := kp.given l k
    simp only [State.gave, Set.mem_insert_iff, Prod.mk.injEq, update_apply]; grind
  · have := kp.took j y h z hz l hl
    simp only [State.gave, update_apply]; grind
  · have jb : (gave B a b J c).jobs = update B.jobs b (some J) := by
      simp only [gave, Board.withJob]; split_ifs with h
      exacts [rfl, by rw [← old h, update_eq_self]]
    have same : (gave B a b J c).key = B.key ∧ (gave B a b J c).who = B.who := by simp only [gave, Board.withJob]; split_ifs <;> exact ⟨rfl, rfl⟩
    refine ⟨same.1.trans i.2.stored, congrArg (insert (a, b)) i.2.handed, by simp only [gave, State.gave, i.2.given], fun k => ?_, ?_, same.2 ▸ i.2.lists,
      same.2 ▸ i.2.masks, same.2 ▸ i.2.opens, same.2 ▸ i.2.answers⟩
    · rw [jb]
      by_cases e : k = b
      · subst e; rw [update_self]
        exact ⟨iff_of_false nofun fun h => h a (.inl rfl), fun _ h => ⟨x, hx, (Option.some.inj h).symm⟩⟩
      · rw [update_of_ne e]
        exact ⟨(i.2.jobs k).1.trans (by simp [State.gave, e]), (i.2.jobs k).2⟩
    · rw [jb]
      simp only [gave, Board.withJob]; split_ifs with h
      exacts [more h, by rw [← old h, update_eq_self]; exact i.2.count]

theorem partKeeps : PartKeeps := fun p R C C' Cs cap ε ε' key H fine =>
  have hC : ∃ a, a ∉ C := by
    have := fine.ok.base.overlap
    have : #C < #(univ : Finset p.Helper) := by
      have := fine.card ▸ card_le_card fine.sub
      simp only [card_univ, Fintype.card_fin] at *; omega
    simpa using exists_mem_notMem_of_card_lt_card this
  { first := inv_first
    core := fun _ _ _ => inv_core
    step := fun _ _ _ _ _ _ _ e i => inv_step hC e i
    keys := fun s B r B' V' named i g => by
      obtain ⟨rfl, ⟨e, rfl⟩ | ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ := goes_key g
      · refine ⟨rfl, ?_⟩; split
        exacts [by simp_all, i]
      · refine ⟨rfl, ?_⟩; split
        · next h => cases h; exact ⟨rfl, (no_jobs i e).2.2, inv_stored named i e⟩
        · next h => exact (h _ e rfl).elim
      · refine ⟨rfl, ?_⟩; split
        exacts [by simp_all, inv_unstored i e]
    mid := fun _ _ _ _ i => ⟨rfl, rfl, rfl, i.1.counted, i.1.off, fun _ h => ⟨h, rfl⟩, fun _ => .inl⟩
    commit := fun _ _ _ _ _ _ _ _ _ => mid_commit
    hand := fun s t B a b x ν i hx rd m => by
      have j := inv_named ν i hx rd m
      have e : (t.naming b (s.desk.naming b ν)).desk.naming b = s.desk.naming b ν :=
        naming_some (update_self ..) (fun _ => by rw [State.naming, m.desk]; rfl) _
      refine ⟨j, e, fun all => ?_⟩
      have := inv_gave (a := a) j (by rw [State.naming, m.desk]; exact hx) (by rw [State.naming, m.desk]; exact rd) (by simp [State.naming]) all
      rwa [e] at this
    seeds := fun _ _ j n o _ i ho => ⟨(i.1.loc.opened j n o ho).coin, (i.2.lists ..).2 (i.1.loc.opened j n o ho).called⟩
    shows := fun s B j n o m b κ c i ho ha hc => by
      have a := i.1.loc.opened j n o ho
      obtain rfl : _ = c := by simpa [Desk.shown, ho] using hc
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 (a.answered m ha).1
      have lp := a.told m (by simp [hu])
      obtain ⟨e, he⟩ := (i.2.answers ..).2 ((a.answers ..).2 ⟨ha, List.getElem?_eq_getElem lp, hu⟩)
      refine ⟨rfl, ⟨_, u, e, he⟩, fun t h => ?_⟩
      obtain ⟨x, has, f⟩ := i.sealed (.inr ⟨_, a.called, .inr (Listing.at_attempt (lp.trans_le a.length)).mem⟩) h
      have g : nameOf (batch (.attempt (o.list.at m).attempt)) (o.list.at m).attempt.unpair.2 = (o.list.at m).attempt := Nat.pair_unpair _
      erw [f]
      simp only [own, g, show (o.list.at m).attempt.unpair.2 < x.attempts from has.2, true_and, if_true]; rfl }

end OutsideTables.Wire.Ends
