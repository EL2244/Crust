import Refine.Yedoma.Statement.Holds
import Refine.Yedoma.Proof.Party.Signs
namespace Refine.Yedoma.PartyProof
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
open _root_.seed_engine (keys.Keys name.Salt name.Request Abort)
open Refine.SeedEngine (Matches Words64 Either orElse orOrder)
variable [X : Engine]

/-! ## Sets -/
omit X in
theorem within {a b : U32} (h : a &&& ~~~b = 0#u32) {j : ℕ} (hj : a.val.testBit j) : b.val.testBit j := by
  have lt : j < 32 := by
    by_contra n
    rw [Nat.testBit_lt_two_pow (a.hBounds.trans_le (Nat.pow_le_pow_right (by decide) (by simpa using n)))] at hj
    cases hj
  have e : (a.bv &&& ~~~b.bv).getLsbD j = false := by
    have : a.bv &&& ~~~b.bv = 0#32 := congrArg UScalar.bv h
    rw [this]; simp
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not] at e
  have ha : a.bv.getLsbD j = true := hj
  show b.bv.getLsbD j = true
  simpa [ha, lt] using e
omit X in
theorem small_of_within {a b : U32} {n : ℕ} (h : a &&& ~~~b = 0#u32) (hb : b.val < 2 ^ n) : a.val < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ fun j hj => Bool.eq_false_iff.2 fun e => by
    have := within h e
    rw [Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) hj))] at this
    cases this
omit X in
theorem mem_among {N : ℕ} {U : U32} {j : Fin N} : j ∈ among N U ↔ U.val.testBit j.val := by simp [among]
omit X in
theorem card_among {N : ℕ} {U : U32} (hN : N ≤ 32) (h : U.val < 2 ^ N) : (among N U).card = card U := by
  rw [card, ← List.toFinset_card_of_nodup (show (listed U).Nodup from List.nodup_range.filter _), ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext j
  simp only [Finset.mem_map, mem_among, Fin.valEmbedding_apply, List.mem_toFinset, listed, List.mem_filter, List.mem_range]
  refine ⟨fun ⟨i, hi, e⟩ => ⟨by omega, e ▸ hi⟩, fun ⟨_, hj⟩ => ⟨⟨j, ?_⟩, hj, rfl⟩⟩
  by_contra n
  rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))] at hj
  cases hj
omit X in
theorem mem_at {α : Type} {L : List α} {places : List ℕ} {x} (h : x ∈ places.filterMap (L[·]?)) : x ∈ L := by
  obtain ⟨i, -, e⟩ := List.mem_filterMap.1 h
  exact List.mem_of_getElem? e
omit X in
theorem at_ne_nil {α : Type} {L : List α} {places : List ℕ} (pos : 0 < places.length) (h : ∀ i ∈ places, i < L.length) :
    places.filterMap (L[·]?) ≠ [] := by
  obtain _ | ⟨i, l⟩ := places
  · cases pos
  · simp [List.getElem?_eq_getElem (h i (by simp))]
omit X in
theorem at_nodup {α β : Type} {L : List α} {f : α → β} {places : List ℕ} (hL : (L.map f).Nodup) (h : places.Nodup) :
    ((places.filterMap (L[·]?)).map f).Nodup := by
  rw [List.map_filterMap]
  refine h.filterMap fun i j y hi hj => ?_
  rw [← List.getElem?_map] at hi hj
  obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨lj, ej⟩ := List.getElem?_eq_some_iff.1 hj
  exact (List.Nodup.getElem_inj_iff hL).1 (ei.trans ej.symm)

omit X in
/-- The online set and the approvers of a Start that passes lie among the holders. -/
theorem sets_small {p me P approved b r places locks} (S : Pool.Sound P p) (h : readStart p me P approved b = .ok (r, places, locks)) :
    r.online.val < 2 ^ p.n ∧ r.approvers.val < 2 ^ p.n := by
  obtain ⟨sets, l0, -, -, -, -, -, ll, -, -, T, -⟩ := readStart_ok h
  obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ (at_ne_nil l0 ll)
  have := T g.item.origin (List.mem_append_right _ (List.mem_map_of_mem hg))
  have on := small_of_within this.2.1 (S.gates g (mem_at hg)).1.1.2.1
  exact ⟨on, small_of_within sets.2.2.1 on⟩

omit X in
theorem startsAsModel : StartsAsModel := by
  intro p τ st i ν b n P msg kid tr a approved bytes r places locks valid S idle free R fa fg app tok h ap
  obtain ⟨on, sa⟩ := sets_small S h
  obtain ⟨sets, l0, l1, -, np, nl, lp, ll, ea, eg, T, kept⟩ := readStart_ok h
  have sz := valid.sizes
  have cO : (among p.n r.online).card = p.t := by rw [card_among (by omega) on, sets.1]
  refine ⟨mem_among.2 sets.2.2.2, cO, fun j hj => mem_among.2 (within sets.2.2.1 (mem_among.1 hj)),
    (card_among (by omega) sa).trans sets.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [ea] using at_ne_nil (l0.trans_le l1) lp
  · exact List.Nodup.map ν.apart.2 (ea ▸ at_nodup S.names.2.2 np)
  · simpa [eg] using at_ne_nil l0 ll
  · exact List.Nodup.map (ν.apart.1 _) (eg ▸ at_nodup S.names.2.1 nl)
  · intro y hy
    simp only [ea, List.mem_map] at hy
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hy
    exact (R.ready _).2 ⟨x, mem_at hx, idle x (mem_at hx), rfl⟩
  · intro y hy
    simp only [eg, List.mem_map] at hy
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hy
    rw [R.gates x (mem_at hx), free x (mem_at hx)]
    rfl
  · obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ (at_ne_nil l0 ll)
    have mg := List.mem_append_right ((places.filterMap (P.attempts[·]?)).map (·.low.origin)) (List.mem_map_of_mem (f := (·.item.origin)) hg)
    obtain ⟨y₀, hy₀⟩ : ∃ y, ((places.filterMap (P.attempts[·]?)).map (·.low.origin) ++
        (locks.filterMap (P.gates[·]?)).map (·.item.origin)).head? = some y :=
      Option.isSome_iff_exists.1 (List.isSome_head?.2 (List.ne_nil_of_mem mg))
    have one (x : Origin) (y) (hx : x ∈ (places.filterMap (P.attempts[·]?)).map (·.low.origin) ++
        (locks.filterMap (P.gates[·]?)).map (·.item.origin)) (fit : x.Fits p) (F : x.From p st y) :
        st.From y (among p.n y₀.preparers) (if p.fixed then some (among p.n r.online) else none) := by
      obtain ⟨same, inside, named⟩ := T x hx
      rw [← same y₀ hy₀]
      have e : p.fixed → among p.n (if p.t < p.m then x.online else x.preparers) = among p.n r.online := fun f => by
        split
        · next lt => rw [named.resolve_left (F.2 f lt)]
        · next ge =>
          refine (Finset.eq_of_subset_of_card_le (fun j hj => mem_among.2 (within inside (mem_among.1 hj))) ?_).symm
          rw [cO, card_among (by omega) fit.2.1, fit.2.2.1]
          omega
      have F1 := F.1
      unfold Origin.Made at F1
      by_cases f : p.fixed
      · rw [if_pos f] at F1 ⊢; rwa [e f] at F1
      · rw [if_neg f] at F1 ⊢; exact F1
    refine ⟨among p.n y₀.preparers, fun j hj => mem_among.2 ?_, fun y hy => ?_⟩
    · rw [← (T _ mg).1 y₀ hy₀]
      exact within (T _ mg).2.1 (mem_among.1 hj)
    · rcases List.mem_append.1 hy with hy | hy
      · simp only [ea, List.mem_map] at hy
        obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hy
        exact one _ _ (List.mem_append_left _ (List.mem_map_of_mem hx)) (S.attempts x (mem_at hx)).1.1 (fa x (mem_at hx))
      · simp only [eg, List.mem_map] at hy
        obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hy
        exact one _ _ (List.mem_append_right _ (List.mem_map_of_mem hx)) (S.gates x (mem_at hx)).1.1 (fg x (mem_at hx))
  · intro hi
    rcases ap with ⟨y, hy, k, -, m1, m2⟩ | no
    · rw [← m1, ← m2]; exact app y hy k
    · rw [mem_among.1 hi] at no; cases no
  · intro again
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 again
    obtain ⟨y, hy, -, o1, o2, o3, o4⟩ := kept g hg
    rw [← o1, ← o2, ← o3, ← o4]
    exact tok y hy

/-! ## What a step leaves -/
/-- The share, the keys, the guards and the last salt stay, and no approval is new. -/
def Stays (h h' : Holder) : Prop := h'.share = h.share ∧ (h'.keys, h'.guards, h'.last) = (h.keys, h.guards, h.last) ∧ ∀ y ∈ h'.approved, h.approved = some y
theorem stays_refl (h : Holder) : Stays h h := ⟨rfl, rfl, fun _ e => e⟩
theorem mend_stays (h : Holder) : Stays h h.mend := by unfold Holder.mend; split <;> exact stays_refl h

theorem send_stays {h : Holder} {f a} (e : h.send f = some a) : Stays h a.2 := by
  unfold Holder.send at e
  dsimp only at e
  split at e
  · cases e; exact stays_refl h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨⟨P, r⟩, -, ⟨_ | m, r'⟩, -, e⟩ := e <;> cases e
    · exact stays_refl h
    · dsimp only
      split
      · exact ⟨rfl, rfl, nofun⟩
      · exact stays_refl h

theorem start_stays {h : Holder} {c b a} (e : h.start c b = some a) : Stays h a.2 := by
  unfold Holder.start at e
  split at e
  · cases e; exact stays_refl h
  · split at e
    · cases e; exact stays_refl h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨_ | f, -, e⟩ := e
      · cases e; exact stays_refl h
      · dsimp only at e
        split at e
        · cases (given_some.1 e).2; exact stays_refl h
        · exact (send_stays e :)

/-- The same, but for the approval that the sum of the MACs gives. -/
def Gains (h : Holder) (tail : Common.Bytes) (h' : Holder) : Prop := h'.share = h.share ∧ (h'.keys, h'.guards, h'.last) = (h.keys, h.guards, h.last) ∧ ∀ y ∈ h'.approved,
  h.approved = some y ∨ ∃ f ∈ h.flight, f.asks ∧ y = (f.name, f.request) ∧ tail = macsTo h.keys f.name f.request.approvers
theorem Stays.gains {h h' : Holder} (s : Stays h h') (tail) : Gains h tail h' := ⟨s.1, s.2.1, fun y e => .inl (s.2.2 y e)⟩

theorem reply_gains {h : Holder} {c m a} (e : h.reply c m = some a) : Gains h (bytes m.val).tail a.2 := by
  unfold Holder.reply at e
  split at e
  · cases e; exact (stays_refl h).gains _
  · next f hf =>
    dsimp only at e
    split at e
    · cases e; exact (stays_refl h).gains _
    · split at e
      · next asks =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
        obtain ⟨_, -, e⟩ := e
        split at e
        · cases e; exact (stays_refl h).gains _
        · split at e
          · cases e; exact (stays_refl h).gains _
          · next fine =>
            have s := send_stays e
            exact ⟨s.1, s.2.1, fun y hy => .inr ⟨f, hf, asks, (Option.some.inj (s.2.2 y hy)).symm, not_not.1 fine⟩⟩
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
        obtain ⟨_ | g, -, e⟩ := e
        · cases e; exact (stays_refl h).gains _
        · exact Stays.gains (h := h) (send_stays (h := { h with flight := none }) e :) _

theorem draw_cases (h : Holder) (fresh b) : (∃ e, (h.draw fresh b).1 = .error e ∧ Stays h (h.draw fresh b).2) ∨ ∃ s k,
    h.nextSalt fresh = .ok (s, k) ∧ (h.draw fresh b).1 = .ok (bytes s.bytes.val) ∧
      Stays { h with keys := k, last := some s.bytes } (h.draw fresh b).2 := by
  unfold Holder.draw
  split
  · exact .inl ⟨_, rfl, stays_refl h⟩
  split
  · exact .inl ⟨_, rfl, stays_refl h⟩
  have m : Stays h _ := mend_stays { h with pool := h.pool.dropAll b }
  dsimp only
  split
  · exact .inl ⟨_, rfl, m⟩
  · next s k e => exact .inr ⟨s, k, e, rfl, m.1, congrArg (k, ·, some s.bytes) (Prod.mk.inj (Prod.mk.inj m.2.1).2).1, m.2.2⟩
theorem nextSalt_keeps {h : Holder} {fresh s k} (e : h.nextSalt fresh = .ok (s, k)) : (Either h.keys → Either k) ∧
    SeedEngine.Seal.delta k = SeedEngine.Seal.delta h.keys ∧ k.me = h.keys.me ∧ k.terms = h.keys.terms ∧ k.name = h.keys.name ∧
      k.«seal».isSome = h.keys.«seal».isSome := by
  unfold Holder.nextSalt at e
  split at e
  · exact sealedSalt_keeps e
  · split at e <;> cases e
    exact ⟨id, rfl, rfl, rfl, rfl, rfl⟩
theorem fixed_salt {h : Holder} {fresh s k} (F : h.Fixed) (e : h.nextSalt fresh = .ok (s, k)) : Holder.Fixed { h with keys := k } := by
  obtain ⟨a, b, c, d, -, f⟩ := nextSalt_keeps e
  obtain ⟨F1, F2, ⟨m1, m2, m3, m4⟩, F3⟩ := F
  exact ⟨F1, a F2, ⟨d ▸ m1, d ▸ m2, c ▸ m3, by unfold Profile.Kind; rw [f]; exact m4⟩, b ▸ F3⟩

theorem move_gains {h : Holder} {x : Ask} {a} (e : x.move h = some a) : (∃ fresh b, x = .salt fresh b) ∨ (∃ l, x = .admits l) ∨ Stays h a.2 ∨
    ∃ c m, x = .sign c m ∧ kindOf (bytes m.val) = .ok 1 ∧ Gains h (bytes m.val).tail a.2 := by
  refine or_iff_not_imp_left.2 fun x1 => or_iff_not_imp_left.2 fun x2 => ?_
  cases x with
  | salt fresh dropped => exact absurd ⟨_, _, rfl⟩ x1
  | admits l => exact absurd ⟨_, rfl⟩ x2
  | join b =>
    left
    unfold Ask.move Holder.join at e
    dsimp only at e
    split at e
    · split at e
      · cases e; exact stays_refl h
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
        obtain ⟨_ | y, -, e⟩ := e
        · cases e; exact stays_refl h
        · cases (given_some.1 e).2; exact mend_stays { h with salt := none, pool := _ }
    · cases e; exact stays_refl h
  | step b =>
    left
    unfold Ask.move Holder.step at e
    dsimp only at e
    split at e
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨y, -, e⟩ := e
      cases e
      dsimp only
      split <;> exact stays_refl h
    · cases e; exact stays_refl h
  | verdict b =>
    left
    unfold Ask.move Holder.verdict at e
    dsimp only at e
    split at e
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨_ | y, -, e⟩ := e
      · cases e; exact stays_refl h
      · dsimp only at e
        split at e
        · cases e; exact stays_refl h
        · cases (given_some.1 e).2; exact stays_refl h
    · cases e; exact stays_refl h
  | abandon => cases e; exact .inl (stays_refl h)
  | withdraw => cases e; exact .inl ⟨rfl, rfl, nofun⟩
  | discard => cases e; exact .inl ⟨rfl, rfl, nofun⟩
  | sign c m =>
    obtain ⟨⟨o, h1⟩, run, e'⟩ := Option.map_eq_some_iff.1 e
    clear e
    subst e'
    have ends (p : Holder → Prop) (k : p h1) (k' : p h1.close) : p (if o.isOk then h1 else h1.close) := by split <;> assumption
    split at run
    · cases run; exact .inl (ends _ (stays_refl h) (stays_refl h))
    · next k => exact .inr ⟨c, m, rfl, k, ends _ (reply_gains run) (reply_gains run)⟩
    · cases run; exact .inl (ends _ (stays_refl h) (stays_refl h))
    · exact .inl (ends (Stays h) (start_stays run) (start_stays run))

omit X in
theorem approvesOnMacs : ApprovesOnMacs := by
  intro X h x a e y hy
  rcases move_gains e with ⟨fresh, b, rfl⟩ | ⟨l, rfl⟩ | s | ⟨c, m, rfl, k, g⟩
  · cases e
    obtain ⟨_, -, s⟩ | ⟨_, _, -, -, s⟩ := draw_cases h fresh (bytes b.val) <;> exact .inl (s.2.2 y hy)
  · cases e; exact .inl hy
  · exact .inl (s.2.2 y hy)
  · refine (g.2.2 y hy).imp_right fun ⟨f, hf, asks, ey, t⟩ => ⟨f, hf, asks, ey, c, m, rfl, ?_⟩
    rw [← t]
    generalize bytes m.val = l at k
    obtain _ | ⟨z, l⟩ := l
    · cases k
    · simp only [kindOf] at k
      split at k
      · cases k
      · obtain rfl : z = 1 := Fin.ext (Except.ok.inj k)
        rfl

/-- No step changes the share, and a salt changes the count of the keys alone. -/
theorem move_fixed {h : Holder} {x : Ask} {a} (F : h.Fixed) (e : x.move h = some a) : a.2.Fixed := by
  have same {h h' : Holder} (F : h.Fixed) (s : h'.share = h.share) {a b : List U32 × Option Tag} (k : (h'.keys, a) = (h.keys, b)) : h'.Fixed := by
    unfold Holder.Fixed
    rwa [s, (Prod.mk.inj k).1]
  rcases move_gains e with ⟨fresh, b, rfl⟩ | ⟨l, rfl⟩ | s | ⟨_, _, -, -, s⟩
  · cases e
    obtain ⟨_, -, s⟩ | ⟨_, _, n, -, s⟩ := draw_cases h fresh (bytes b.val)
    exacts [same F s.1 s.2.1, same (fixed_salt F n) s.1 s.2.1]
  · cases e; exact F
  all_goals exact same F s.1 s.2.1

omit X in
theorem freshSalts : FreshSalts := by
  intro X h x a e
  have last {h h' : Holder} (s : (h'.keys, h'.guards, h'.last) = (h.keys, h.guards, h.last)) : h'.last = h.last := (Prod.mk.inj (Prod.mk.inj s).2).2
  by_cases x1 : ∃ fresh b, x = .salt fresh b
  · obtain ⟨fresh, b, rfl⟩ := x1
    cases e
    obtain ⟨w, eo, s⟩ | ⟨s, k, n, eo, st⟩ := draw_cases h fresh (bytes b.val)
    · rw [eo]; exact last s.2.1
    · rw [eo, last st.2.1]
      refine ⟨rfl, fun plain same => ?_⟩
      unfold Holder.nextSalt at n
      rw [if_neg (by simp [plain])] at n
      split at n <;> cases n
      exact ‹¬ _› same.symm
  have s : a.2.last = h.last := by
    rcases (move_gains e).resolve_left x1 with ⟨l, rfl⟩ | s | ⟨_, _, -, -, s⟩
    · cases e; rfl
    all_goals exact last s.2.1
  cases x with
  | salt fresh b => exact absurd ⟨_, _, rfl⟩ x1
  | _ => exact s

/-! ## The size of a pool -/
omit X in
theorem sum_le {α : Type} (l : List α) (f : α → ℕ) (c : ℕ) (h : ∀ x ∈ l, f x ≤ c) : (l.map f).sum ≤ l.length * c := by
  simpa using List.sum_le_card_nsmul (l.map f) c (by simpa using h)
omit X in
theorem degree_le (p : Profile) : p.degree ≤ 8 := by unfold Profile.degree SeedEngine.degree; split_ifs <;> omega
omit X in
theorem leaders_le (p : Profile) : p.leaders ≤ 3 := by
  unfold Profile.leaders Profile.codeOf Code.of
  split
  · simp only [Option.getD_some, Code.leadersOf]; omega
  · split <;> simp [Code.leadersOf]
omit X in
theorem near_le {p k} {x : Near} (h : x.Fits p k) : Pool.nearBits x ≤ 2 ^ 16 := by
  obtain ⟨-, a, b, z, l, u, v⟩ := h
  have := degree_le p
  unfold Profile.Planes at l u v
  unfold Pool.nearBits
  rw [a.1, b.1, z.1, l, u, v]
  cases k <;> simp only [shape, upTo] <;> omega
omit X in
theorem part_le {p} {x : Part} (h : x.Fits p) : Pool.partBits x ≤ 2 ^ 18 := by
  obtain ⟨-, -, -, -, y, s, -, o, n⟩ := h
  have := near_le n
  have l := leaders_le p
  have pl : (shape x.kind).places ≤ 1536 := by cases x.kind <;> simp [shape]
  have : x.own.length ≤ 1536 := by rw [o.1]; split <;> omega
  have : x.y.length * (1 + x.summands.length) ≤ 1536 * 4 := Nat.mul_le_mul (by rw [y.1]; exact pl) (by omega)
  unfold Pool.partBits
  omega
omit X in
theorem low_le {p : Profile} (v : p.Valid) {x : Low} (h : x.Fits p) : Pool.nearBits x.near + (x.w1.map (64 * ·.length)).sum ≤ 2 ^ 20 := by
  obtain ⟨-, len, w, n⟩ := h
  have := near_le n
  have : p.slots ≤ 13 := by have := v.sizes; have := v.packs; omega
  have : (x.w1.map (64 * ·.length)).sum ≤ x.w1.length * (64 * 768) := sum_le _ _ _ fun l hl => by
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hl
    have e := w s (len ▸ hs)
    rw [getElem!_pos x.w1 s hs] at e
    have top : (p.top s).2 ≤ 1536 := by
      unfold Profile.top
      dsimp only
      split
      · next le => exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos s)).trans le
      · omega
    have : p.degree * upTo (4 * (p.top s).2) 64 ≤ 8 * 96 := Nat.mul_le_mul (degree_le p) (by unfold upTo; omega)
    rw [e]
    omega
  omega

theorem held_bytes_spec (B : Below) {c h} (H : IsHolder c h) (F : h.Fixed) (S : h.pool.Sound h.p) (size : h.pool.size < 2 ^ 41) :
    party.Party.held_bytes c ⦃ n => n.val = h.pool.bits / 8 ⦄ := by
  unfold party.Party.held_bytes
  have := ((B.reads B.words).2.2.2 c.pool).2.2.2.1
  rw [H.run.1] at this
  refine this ?_ fun a ha => ?_
  · have a := sum_le h.pool.parts (Pool.partBits ·.item) _ fun x hx => part_le (S.parts x hx).1
    have b := sum_le h.pool.gates (23 * ·.item.m.length) (2 ^ 16) fun x hx => by have := (S.gates x hx).1.2.1; omega
    have c := sum_le h.pool.attempts (fun a => Pool.partBits a.fresh + (Pool.nearBits a.low.near + (a.low.w1.map (64 * ·.length)).sum)) (2 ^ 21)
      fun x hx => by have := part_le (S.attempts x hx).2.1; have := low_le F.1.1.1 (S.attempts x hx).1; omega
    unfold Pool.size at size
    unfold Pool.bits
    omega
  · have fit : a.Fits h.p := by
      rcases List.mem_append.1 ha with ha | ha <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      · exact (S.parts x hx).1
      · exact (S.attempts x hx).2.1
    have := leaders_le h.p
    rw [fit.2.2.2.2.2.1]
    unfold lanes
    omega

end Refine.Yedoma.PartyProof
