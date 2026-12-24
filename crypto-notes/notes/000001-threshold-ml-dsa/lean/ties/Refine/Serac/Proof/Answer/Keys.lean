import Refine.Serac.Proof.Answer.Locks
import Refine.Serac.Proof.Answer.Statistic
/-! # The reply to Open, and the keys that the coordinator finds in Answer -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof
open Refine.NunatakCores (deg keyBytes Ident)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
set_option linter.unusedSectionVars false
variable [X : serac.Ext]

theorem strings_take (all : List (alloc.vec.Vec U8)) (f : ℕ → Bytes → Bytes) {i : ℕ} (h : i < all.length) :
    ((strings all).mapIdx f).take (i + 1) = ((strings all).mapIdx f).take i ++ [f i (bytes all[i].val)] := by
  rw [List.take_succ_eq_append_getElem (by simpa [strings] using h)]
  simp [strings]
theorem mapIdx_const {α β : Type} (f : α → β) (l : List α) : l.mapIdx (fun _ m => f m) = l.map f :=
  List.ext_getElem (by simp) fun _ _ _ => by simp
/-- The end of a sum under a flag. -/
theorem Summed.result {y n l x good} (h : Summed y n l x good) :
    Matches (fun x z => Sized x n ∧ both x = z) (if good = true then .Ok x else .Err .Malformed) (orElse .Malformed (y.sum n l)) := by
  obtain ⟨h1, h2⟩ := h
  cases e : y.sum n l with
  | none => rw [e] at h2; simp [h2, orElse, Matches]
  | some z => rw [e] at h2; simp [h2.1, h2.2, h1, orElse, Matches]

theorem opened_spec (W : Words64) {k c n} (w : answer.Statistic) (D : U64) (pool kit nonce : deposits.Both) (all : Slice (alloc.vec.Vec U8))
    (hw : IsStatistic w k c) (hD : D.val < wideP) (h1 : Sized pool (129, 1)) (h2 : Sized kit (1 + n, 63 + n)) (h3 : Sized nonce (256, 0)) :
    answer.opened w D pool kit nonce all ⦃ r =>
      Matches Sent r (orElse .Malformed (openReply k c D.val (both pool) (both kit) (both nonce) (strings all.val))) ⦄ := by
  unfold answer.opened
  refine spec_bind (zeros_spec _ _) fun x ⟨⟨lp, lk, _⟩, _⟩ => spec_bind open_spec fun i _ => ?_
  refine spec_bind (weigh_spec W w D pool kit nonce hw hD h1 h2 h3) fun ⟨s, u⟩ ⟨rs, es⟩ => ?_
  have lp : x.p.val.length = 1 := lp
  have lk : x.k.val.length = 1 := lk
  dsimp only at rs ⊢
  step as ⟨_, b1, _, e1⟩
  step as ⟨_, b2, _, e2⟩
  have p1 : (b1 s).val = [s] := by
    obtain ⟨a, ea⟩ := List.length_eq_one_iff.1 lp
    simp [e1, ea]
  have p2 : (b2 u).val = [u] := by
    obtain ⟨a, ea⟩ := List.length_eq_one_iff.1 lk
    simp [e2, ea]
  have hx : Sized ⟨b1 s, b2 u⟩ (1, 1) := ⟨by simp [p1], by simp [p2], by simpa [RedSix, p1] using rs⟩
  have ex : both ⟨b1 s, b2 u⟩ = ⟨[(twin (s, u)).1], [(twin (s, u)).2]⟩ := by simp [both, p1, p2, elsSix, elsK, twin]
  unfold answer.opened_loop
  refine spec_bind (index_loop _ (fun j (s' : deposits.Both × Bool) => Summed (both ⟨b1 s, b2 u⟩) (1, 1)
    (((strings all.val).mapIdx fun _ m => m).take j) s'.1 s'.2) (fun s' => Summed (both ⟨b1 s, b2 u⟩) (1, 1) (strings all.val) s'.1 s'.2)
    _ _ _ (by simp) (Summed.start hx) ?_ ?_) ?_
  · rintro j it it' ⟨y, g⟩ hj e h
    have hj : j.val < all.val.length := by simpa using hj
    simp only [answer.opened_loop.body, e, bind_tc_ok]
    step as ⟨v, ev⟩
    refine spec_bind (addBoth_spec W y _ h.1 (by simp) (by simp)) fun ⟨r, y'⟩ hr => ?_
    refine spec_bind (h.step hr) fun b hb => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [strings_take _ _ hj, ← ev]
    simpa using hb
  · rintro it it' ⟨y, g⟩ e h
    simp only [answer.opened_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp [strings]), mapIdx_const, List.map_id'] at h
  rintro ⟨y, g⟩ h
  have := h.result
  rw [ex, es] at this
  dsimp only at this
  simp only [uncurry_apply_pair, openReply]
  rcases Take.cases this with ⟨a, b⟩ | ⟨x', z, a, b, c1, c2⟩
  · rw [if_neg (by intro g'; simp [g'] at a)]
    exact (spec_ok _).2 (Take.refuse (by simp [b]))
  · have g' : g = true := by by_contra g'; simp [g'] at a
    obtain rfl : y = x' := by simpa [g'] using a
    rw [if_pos g']
    refine spec_bind (encodeBoth_spec W y _ c1 (by simp) (by simp) (by simp [alloc.vec.Vec.with_capacity])) fun o ho => ?_
    exact (spec_ok _).2 (Take.accept (b := z.write) (by simp [b]) (by simpa [alloc.vec.Vec.with_capacity, c2, bytes, Sent] using ho))

/-- The part over P of a message of the right length, and else a string that is refused. -/
def keyPart (t : ℕ) (m : Bytes) : Bytes :=
  if m.length = answerBytes t then m.take (bothBytes (t, 0)) else .replicate (bothBytes (t, 0) + 1) 0
theorem sum_keyPart (y : Both) (t : ℕ) (all : List Bytes) : y.sum (t, 0) (all.mapIdx fun _ => keyPart t) =
    (y.sum (t, 0) (all.map (·.take (bothBytes (t, 0))))).filter fun _ => ∀ m ∈ all, m.length = answerBytes t := by
  rw [mapIdx_const (keyPart t)]
  by_cases h : ∀ m ∈ all, m.length = answerBytes t
  · rw [List.map_congr_left fun m hm => show keyPart t m = m.take _ from if_pos (h m hm)]
    cases y.sum (t, 0) (all.map (·.take (bothBytes (t, 0)))) with
    | none => rfl
    | some z => rw [Option.filter_some, if_pos (decide_eq_true h)]
  · push Not at h
    obtain ⟨m, hm, hne⟩ := h
    have : ¬ ∀ m ∈ all, m.length = answerBytes t := fun h => hne (h m hm)
    rw [Both.sum, Take.mapM_none _ _ (List.mem_map_of_mem hm) (by simp [keyPart, hne, Both.parse])]
    cases y.sum (t, 0) (all.map (·.take (bothBytes (t, 0)))) with
    | none => rfl
    | some z => rw [Option.filter_some, if_neg (by simpa using this)]; rfl

theorem add_keys_spec (W : Words64) (x : deposits.Both) (t : Usize) (m : Slice U8) (ht : t.val ≤ 32) (hx : Sized x (t.val, 0)) :
    answer.add_keys x t m ⦃ r y => Sized y (t.val, 0) ∧ match Both.parse (t.val, 0) (keyPart t.val (bytes m.val)) with
      | some z => r = .Ok () ∧ both y = (both x).add z
      | none => r = .Err .Malformed ∧ y = x ⦄ := by
  have big := usize_big
  unfold answer.add_keys
  refine spec_bind (answer_bytes_spec W t ht) fun i hi => ?_
  split
  · rename_i c
    have c : ¬ (bytes m.val).length = answerBytes t.val := by
      intro c'; simp only [bytes, List.length_map] at c'; simp only [bne_iff_ne, ne_eq] at c; exact c (by scalar_tac)
    have : Both.parse (t.val, 0) (keyPart t.val (bytes m.val)) = none := by rw [keyPart, if_neg c]; simp [Both.parse]
    rw [this]
    exact (spec_ok _).2 ⟨hx, rfl, rfl⟩
  · rename_i c
    have c : m.val.length = answerBytes t.val := by
      simp only [bne_iff_ne, ne_eq, not_not] at c; rw [← hi, ← c]; simp
    step as ⟨a, ea⟩
    refine spec_bind (bytes49_spec W a (by omega)) fun n en => ?_
    have en : n.val = bothBytes (t.val, 0) := by simp [bothBytes, en, ea]
    have le : n.val ≤ m.val.length := by rw [c, en]; simp [answerBytes, bothBytes]; omega
    step as ⟨s, es⟩
    have : keyPart t.val (bytes m.val) = bytes s.val := by
      rw [keyPart, if_pos (by simpa [bytes] using c), es, ← en]; simp [bytes]
    rw [this]
    exact addBoth_spec W x s hx (by simp; omega) (by simp)

theorem first_keys_spec (W : Words64) (t : Usize) (kit : deposits.Both) (all : Slice (alloc.vec.Vec U8)) (ht : t.val ≤ 32)
    (hk : Sized kit (1 + t.val, 63 + t.val)) (hl : all.val.length = t.val) :
    answer.first_keys t kit all ⦃ r => Matches (fun x z => Sized x (t.val, 0) ∧ both x = z) r (orElse .Malformed
      ((Both.sum ⟨(both kit).p.drop 1, []⟩ (t.val, 0) ((strings all.val).map (·.take (bothBytes (t.val, 0))))).filter
        fun _ => ∀ m ∈ strings all.val, m.length = answerBytes t.val)) ⦄ := by
  obtain ⟨k1, k2, k3⟩ := hk
  dsimp only at k1 k2
  rw [← sum_keyPart]
  unfold answer.first_keys
  refine spec_bind (zeros_spec _ _) fun x ⟨⟨lp, lk, _⟩, _⟩ => ?_
  dsimp only at lp lk
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  step as ⟨s, es⟩
  have ls : x.p.slice.length = s.length := by
    change x.p.val.length = s.val.length
    rw [es, List.length_drop]; omega
  step as ⟨s2, e2⟩
  subst e2
  clear ls
  have k0 : x.k.val = [] := List.length_eq_zero_iff.1 lk
  have hx : Sized ⟨⟨s2⟩, x.k⟩ (t.val, 0) :=
    ⟨by simp [es, k1], by simp [k0], fun a ha => k3 a (List.mem_of_mem_drop (es ▸ ha : a ∈ kit.p.val.drop 1))⟩
  have ex : both ⟨⟨s2⟩, x.k⟩ = ⟨(both kit).p.drop 1, []⟩ := by simp [both, es, k0, elsSix, elsK]
  rw [← ex]
  unfold answer.first_keys_loop
  refine spec_bind (index_loop _ (fun j (s' : deposits.Both × Bool) => Summed (both ⟨⟨s2⟩, x.k⟩) (t.val, 0)
    (((strings all.val).mapIdx fun _ => keyPart t.val).take j) s'.1 s'.2) (fun s' => Summed (both ⟨⟨s2⟩, x.k⟩) (t.val, 0)
    ((strings all.val).mapIdx fun _ => keyPart t.val) s'.1 s'.2) _ _ _ (by simp) (Summed.start hx) ?_ ?_) ?_
  · rintro j it it' ⟨y, g⟩ hj e h
    simp only [answer.first_keys_loop.body, e, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec all j (by change j.val < all.val.length; omega)) fun v ev => ?_
    refine spec_bind (add_keys_spec W y t _ ht h.1) fun ⟨r, y'⟩ hr => ?_
    refine spec_bind (h.step hr) fun b hb => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [strings_take _ _ (by omega), ← ev]
    simpa using hb
  · rintro it it' ⟨y, g⟩ e h
    simp only [answer.first_keys_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp [strings, hl])] at h
  rintro ⟨y, g⟩ h
  have := h.result
  simp only [uncurry_apply_pair]
  dsimp only at this
  cases g <;> exact (spec_ok _).2 this

theorem second_keys_spec (W : Words64) (L : view.Limits) (vw : Array U8 64#usize) (signers : Slice Usize) (kit keys : deposits.Both)
    (all : Slice (alloc.vec.Vec U8)) {t : ℕ} (ht : t ≤ 32) (hs : signers.val.length = t) (hk : Sized kit (1 + t, 63 + t))
    (hx : Sized keys (t, 0)) (hl : all.val.length = t) (hm : ∀ m ∈ strings all.val, m.length = answerBytes t) :
    answer.second_keys L vw signers kit keys all ⦃ r => Matches (fun x z => Sized x (0, t) ∧ both x = z) r (orElse .Malformed
      (Both.sum ⟨[], (both kit).k.drop 63⟩ (0, t) ((strings all.val).mapIdx fun j m =>
        wrapped (bytes vw.val) (nats signers.val)[j]! (both keys).p[j]! ((m.drop (bothBytes (t, 0))).take (32 * t))))) ⦄ := by
  have big := usize_big
  obtain ⟨k1, k2, k3⟩ := hk
  dsimp only at k1 k2
  have et : signers.len.val = t := by simpa using hs
  unfold answer.second_keys
  step as ⟨a, ea⟩
  refine spec_bind (bytes49_spec W a (by omega)) fun n en => ?_
  have en : n.val = bothBytes (t, 0) := by simp [bothBytes, en, ea, hs]
  refine spec_bind (zeros_spec _ _) fun x ⟨⟨lp, lk, _⟩, _⟩ => ?_
  dsimp only at lp lk
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  step as ⟨s, es⟩
  have ls : x.k.slice.length = s.length := by
    change x.k.val.length = s.val.length
    rw [es, List.length_drop]; omega
  step as ⟨s2, e2⟩
  subst e2
  clear ls
  have p0 : x.p.val = [] := List.length_eq_zero_iff.1 lp
  have hy : Sized ⟨x.p, ⟨s2⟩⟩ (0, t) := ⟨by simp [p0], by simp [es, k2], by simp [RedSix, p0]⟩
  have ex : both ⟨x.p, ⟨s2⟩⟩ = ⟨[], (both kit).k.drop 63⟩ := by simp [both, es, p0, elsSix, elsK]
  rw [← ex]
  unfold answer.second_keys_loop
  generalize ef : (fun (j : ℕ) (m : Bytes) =>
    wrapped (bytes vw.val) (nats signers.val)[j]! (both keys).p[j]! ((m.drop (bothBytes (t, 0))).take (32 * t))) = F
  refine spec_bind (index_loop _ (fun j (s' : deposits.Both × Bool) => Summed (both ⟨x.p, ⟨s2⟩⟩) (0, t)
    (((strings all.val).mapIdx F).take j) s'.1 s'.2) (fun s' => Summed (both ⟨x.p, ⟨s2⟩⟩) (0, t) ((strings all.val).mapIdx F) s'.1 s'.2)
    _ _ _ (by simp) (Summed.start hy) ?_ ?_) ?_
  · rintro j it it' ⟨y, g⟩ hj e h
    have hj : j.val < t := by omega
    clear hy ex es p0 lp lk k1 k2 k3
    simp only [answer.second_keys_loop.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (Slice.index_usize_spec all j (by change j.val < all.val.length; omega)) fun v ev => ?_
    have lv : v.val.length = answerBytes t := by
      simpa [bytes] using hm (bytes v.val) (List.mem_map.2 ⟨v, ev ▸ List.getElem_mem _, rfl⟩)
    have b1 : answerBytes t = bothBytes (t, 0) + 32 * t + 3680 := by simp [answerBytes, bothBytes]
    have b2 : bothBytes (t, 0) < 2 ^ 20 := by simp [bothBytes]; omega
    step as ⟨i, ei⟩
    step as ⟨i1, ei1⟩
    step as ⟨part, ep⟩
    refine spec_bind (to_vec_spec part) fun last el => ?_
    refine spec_bind (Residue.slice_at_spec signers j (by omega)) fun l e1 => ?_
    step as ⟨ξ, eξ⟩
    have hξ : IsSix ξ (both keys).p[j.val]! := by
      have := hx.atP (i := j.val) hj
      rwa [getElem!_pos keys.p.val j.val (by have := hx.1; omega), ← eξ] at this
    refine spec_bind (answerWrap_spec W L vw l ξ _ hξ.1) fun w hw => ?_
    refine spec_bind (addBoth_spec W y _ h.1 (by simp) (by simp; omega)) fun ⟨r, y'⟩ hr => ?_
    refine spec_bind (h.step hr) fun b hb => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [strings_take _ _ (by omega), ← ev]
    have : F j.val (bytes v.val) = bytes w.val := by
      rw [hw, ← ef, hξ.2, e1, ← Residue.nats_get]
      refine congrArg (wrapped _ _ _) ?_
      change _ = bytes last.val
      rw [el, ep]
      simp [bytes, List.slice, ei1, ei, en, hs]
    simpa [this] using hb
  · rintro it it' ⟨y, g⟩ e h
    simp only [answer.second_keys_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp [strings, hl, hs])] at h
  rintro ⟨y, g⟩ h
  have := h.result
  simp only [uncurry_apply_pair]
  dsimp only at this
  cases g <;> exact (spec_ok _).2 this

end Refine.Serac.Proof
