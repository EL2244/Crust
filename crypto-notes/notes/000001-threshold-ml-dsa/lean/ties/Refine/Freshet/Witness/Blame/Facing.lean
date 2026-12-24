import Refine.Freshet.Witness.Blame.Start
import Refine.Freshet.Proof.Prepare.Dealings.Take
/-! # What party and coordinator hold until the count -/
noncomputable section
namespace Refine.Freshet.Prepare.Blame
open Common Rust Spec Classical Honest
open Refine.RangeKeys.Code (Lengths)
open Refine.RangeKeys.Spec (cut zeros)
open Check (set_get)
variable {O : Oracles} {g : Group} {y : Drawn} {out : Deal} {c z : Checking} {x : Dealt}

structure Inv (O : Oracles) (g : Group) (y : Drawn) (out : Deal) (c : Checking) (x : Dealt) : Prop where
  (seat : Seat O g y c) (ok : c.Ok g) (front : Front O g y out)
  (session : x.session = y.joined.session) (seeds : x.seeds = y.joined.seeds) (keys : x.keys = y.joined.keys)
  lives : x.lives = (sealedState O g y).lives
  sizes : x.verdicts.length = g.s.n ∧ x.complaints.length = g.s.n ∧ x.held.low.length = g.s.n ∧ x.held.high.length = g.s.n ∧
    x.held.headers.length = g.s.n ∧ x.held.sieves.length = g.s.n
  low : ∀ i ∈ g.s.parties, x.verdicts[i - 1]! = 0 → x.held.low[i - 1]!.length = c.shape.low g
  own : x.verdicts[me y - 1]! = 0 ∧ x.held.high[me y - 1]! = y.dealing.highAt g (me y) (me y) ∧
    x.held.sieves[me y - 1]! = sieve O c.sid (me y) (me y) y.keys.secrets[me y - 1]! ∧
    x.held.headers[me y - 1]! = headerDig O c.sid (me y) (y.header O g)
  mine : c.fronts[me y - 1]! ≠ [] → c.fronts[me y - 1]! = out.front ∧ c.backs[me y - 1]! = out.back
  sealed : ∀ i ∈ g.s.parties, c.fronts[i - 1]! ≠ [] → c.Joined i ∧ Sealed O g c.sid i (cut c.lives (64 * (i - 1)) 64) c.fronts[i - 1]!
  blamed : ∀ i ∈ g.s.parties, x.verdicts[i - 1]! = (2 : Fin 256) → x.complaints[i - 1]!.length = c.shape.parcelLen g i (me y) ∧
    (c.fronts[i - 1]! ≠ [] → c.Convicts O g i (me y) x.seeds[i - 1]! x.complaints[i - 1]!)
  empty : ∀ i ∈ g.s.parties, x.verdicts[i - 1]! ≠ 0 → x.held.low[i - 1]! = []
  holds : ∀ i ∈ g.s.parties, i ≠ me y → x.verdicts[i - 1]! = 0 → x.held.high[i - 1]!.length = c.shape.high g ∧
    x.held.sieves[i - 1]!.take 66 = pair c.sid i (me y) ∧ (c.fronts[i - 1]! ≠ [] →
      root O (leaves O g c.shape x.held.sieves[i - 1]! x.held.high[i - 1]!) = cut c.fronts[i - 1]! (g.rootsAt + 48 * (me y - 1)) 48 ∧
      x.held.headers[i - 1]! = headerDig O c.sid i (c.fronts[i - 1]!.take g.headerLen))
  shut : ∀ i ∈ g.s.parties, i ≠ me y → x.verdicts[i - 1]! ≠ 1 → Shut c (i - 1)

theorem Inv.mem (h : Inv O g y out c x) : me y ∈ g.s.parties := h.seat.drew.2.1
theorem Inv.on (h : Inv O g y out c x) : x.session.on g = .ok () := if_pos (h.session ▸ h.front.group)
theorem Inv.thin (h : Inv O g y out c x) (t : Thins c z) (ok : z.Ok g) (s : ∀ k < g.s.n, Shut c k → Shut z k) : Inv O g y out z x := by
  have ne {k : ℕ} (n : z.fronts[k]! ≠ []) : c.fronts[k]! ≠ [] := (t.fronts k n).1 ▸ n
  refine ⟨h.seat.moves t.shape t.sid t.lives t.keys, ok, h.front, h.session, h.seeds, h.keys, h.lives, h.sizes, t.shape ▸ h.low,
    t.sid ▸ h.own,
    fun n => ?_, fun i hi n => ?_, fun i hi v => ⟨t.shape ▸ (h.blamed i hi v).1, fun n => ?_⟩, h.empty, fun i hi m v => ?_,
    fun i hi m v => s _ (by have := mem_parties.1 hi; omega) (h.shut i hi m v)⟩
  · rw [(t.fronts _ n).1, (t.fronts _ n).2]; exact h.mine (ne n)
  · rw [(t.fronts _ n).1, t.sid, t.lives, Checking.Joined, t.keys]; exact h.sealed i hi (ne n)
  · exact (t.convicts (t.fronts _ n).1).2 ((h.blamed i hi v).2 (ne n))
  · obtain ⟨a, b, d⟩ := h.holds i hi m v
    rw [t.shape, t.sid]
    exact ⟨a, b, fun n => by rw [(t.fronts _ n).1]; exact d (ne n)⟩
theorem sieve_take {sid : Bytes} (h : sid.length = 64) (i l : ℕ) (k : Bytes) : (sieve O sid i l k).take 66 = pair sid i l := by
  rw [sieve, List.take_left' (by simp only [pair, List.length_append, le_length, h])]
theorem own_at {α : Type} [Inhabited α] (a b : α) {l i : ℕ} (hl : l ∈ g.s.parties) (hi : i ∈ g.s.parties) :
    ((List.replicate g.s.n a).set (l - 1) b)[i - 1]! = if i = l then b else a := by
  have := mem_parties.1 hl; have := mem_parties.1 hi
  rw [set_get _ _ _ (by rw [List.length_replicate]; omega), getElem!_pos _ (i - 1) (by rw [List.length_replicate]; omega),
    List.getElem_replicate]
  exact if_congr (by omega) rfl rfl
theorem set_at {α : Type} [Inhabited α] {L : List α} (hL : L.length = g.s.n) (a : α) {i j : ℕ} (hi : i ∈ g.s.parties)
    (hj : j ∈ g.s.parties) : (L.set (i - 1) a)[j - 1]! = if j = i then a else L[j - 1]! := by
  have := mem_parties.1 hi; have := mem_parties.1 hj
  rw [set_get _ _ _ (by omega)]
  exact if_congr (by omega) rfl rfl
theorem root_take (front : Bytes) {l : ℕ} (hl : l ∈ g.s.parties) :
    cut (front.take g.headerLen) (g.rootsAt + 48 * (l - 1)) 48 = cut front (g.rootsAt + 48 * (l - 1)) 48 := by
  have := mem_parties.1 hl
  rw [cut, cut, List.drop_take, List.take_take, min_eq_left (by unfold Group.headerLen Group.scoresAt; omega)]

theorem inv_start (hL : Lengths O.toRange) (s : Seat O g y c) (ok : c.Ok g) (nil : ∀ k : ℕ, c.fronts[k]! = [])
    (e : y.«seal» O g = .ok (x, out)) : Inv O g y out c x := by
  obtain ⟨rfl, F⟩ := front_of hL (lots_of s.drew).ok e
  have m : me y ∈ g.s.parties := s.drew.2.1
  have v {i} (hi : i ∈ g.s.parties) : (sealedState O g y).verdicts[i - 1]! = if i = me y then 0 else 1 := own_at _ _ m hi
  refine ⟨s, ok, F, rfl, rfl, rfl, rfl, by simp [sealedState], fun i hi e => ?_, ⟨(v m).trans (if_pos rfl), (own_at _ _ m m).trans (if_pos rfl),
    s.sid ▸ (own_at _ _ m m).trans (if_pos rfl), s.sid ▸ (own_at _ _ m m).trans (if_pos rfl)⟩, fun n => absurd (nil _) n,
    fun _ _ n => absurd (nil _) n, fun i hi e => ?_, fun i hi e => ?_, fun i hi n e => ?_,
    fun i hi n e => absurd ((v hi).trans (if_neg n)) e⟩
  · have n : i = me y := by_contra fun n => by rw [v hi, if_neg n] at e; exact absurd e (by decide)
    rw [show (sealedState O g y).held.low[i - 1]! = _ from own_at _ _ m hi, if_pos n, s.shape, (points_length (lots_of s.drew).ok ..).1]
  · rw [v hi] at e
    split at e <;> exact absurd e (by decide)
  · exact (own_at _ _ m hi).trans (if_neg fun n => e ((v hi).trans (if_pos n)))
  · rw [v hi, if_neg n] at e
    exact absurd e (by decide)
theorem inv_keeps (h : Inv O g y out c x) {i : ℕ} {front back : Bytes}
    (k : i = me y → front = out.front ∧ back = out.back) : Inv O g y out (c.take O g i front back).2 x := by
  unfold Checking.take
  split
  swap
  · exact h
  obtain ⟨hi, j, ⟨none, free⟩, l1, l2, -, sl⟩ := ‹_ ∧ _›
  have fr {p} (hp : p ∈ g.s.parties) := set_at h.ok.2.2.2.2.1 front hi hp
  have other {p} (n : p ≠ me y ∨ x.verdicts[p - 1]! ≠ 0) (v : x.verdicts[p - 1]! ≠ 1) : p ≠ i := by
    rintro rfl
    by_cases a : p = me y
    · exact n.elim (· a) (· (a ▸ h.own.1))
    · exact (h.shut p hi a v).elim (· none) fun o => Bool.false_ne_true (free.symm.trans o)
  refine ⟨h.seat.moves rfl rfl rfl rfl, Check.put_ok h.ok (by have := mem_parties.1 hi; omega) fun _ => ⟨l1, l2⟩, h.front, h.session,
    h.seeds, h.keys, h.lives, h.sizes, h.low, h.own, fun n => ?_, fun k hk n => ?_, fun k hk v => ⟨(h.blamed k hk v).1, fun n => ?_⟩, h.empty,
    fun k hk m v => ?_, fun k hk m v => (h.shut k hk m v).imp_left ((fr hk).trans (if_neg (other (.inl m) v))).trans_ne⟩
  · dsimp only at n ⊢
    rw [fr h.mem] at n ⊢
    rw [set_at h.ok.2.2.2.2.2.1.1 back hi h.mem]
    split
    · exact k (Eq.symm ‹_›)
    · exact h.mine (by rwa [if_neg ‹_›] at n)
  · dsimp only at n ⊢
    rw [fr hk] at n ⊢
    split
    · subst k; exact ⟨j, sl⟩
    · exact h.sealed k hk (by rwa [if_neg ‹_›] at n)
  · have e := (fr hk).trans (if_neg (other (.inr (by rw [v]; decide)) (by rw [v]; decide)))
    have := (h.blamed k hk v).2 (e.symm.trans_ne n)
    simpa only [Checking.Convicts, Checking.Fits, Checking.Joined, e] using this
  · dsimp only
    rw [(fr hk).trans (if_neg (other (.inl m) (by rw [v]; decide)))]
    exact h.holds k hk m v
/-- The tests before a parcel is read, at the party and at the coordinator. -/
theorem Inv.takes (h : Inv O g y out c x) {i : ℕ} (hi : i ∈ g.s.parties) {pc : Bytes} :
    Dealings.Takes O g x i c.fronts[i - 1]! pc ↔ x.verdicts[i - 1]! = 1 ∧ c.Fits O g i (me y) pc := by
  rw [Dealings.Takes, h.session, ← h.seat.shape, ← h.seat.sid, h.keys, ← h.seat.keys]
  refine and_congr_right fun v => ⟨fun ⟨a, b, d, _⟩ => ⟨hi, h.mem, fun e => absurd (h.own.1.symm.trans (e ▸ v)) (by decide),
    List.ne_nil_of_length_pos (by rw [a, Shape.frontLen]; omega), h.seat.joined, b, d⟩, fun ⟨_, _, n, ne, _, b, d⟩ =>
      ⟨(h.ok.2.2.2.2.2.2.2 _ ne).1, b, d, ?_⟩⟩
  obtain ⟨j, s⟩ := h.sealed i hi ne
  rwa [h.lives, show (sealedState O g y).lives[i - 1]! = _ from parties_at _ hi, if_pos (h.seat.present i hi n j).1, ← h.seat.lives]
theorem inv_takes (h : Inv O g y out c x) {i v : ℕ} {pc : Bytes} {x' : Dealt} (e : x.take O g i c.fronts[i - 1]! pc = .ok (v, x')) :
    Inv O g y out c x' := by
  have hi : i ∈ g.s.parties := by_contra fun n => by rw [Dealings.take_out h.on n] at e; cases e
  by_cases t : Dealings.Takes O g x i c.fronts[i - 1]! pc
  swap
  · rw [Dealings.take_stay h.on hi t] at e
    cases e; exact h
  obtain ⟨v1, fits⟩ := (h.takes hi).1 t
  have n : me y ≠ i := Ne.symm fits.2.2.1
  have shut (a : Fin 256) : ∀ k ∈ g.s.parties, k ≠ me y → (x.verdicts.set (i - 1) a)[k - 1]! ≠ 1 → Shut c (k - 1) := fun k hk m => by
    rw [set_at h.sizes.1 _ hi hk]
    split
    · exact fun _ => .inl (‹k = i› ▸ fits.2.2.2.1)
    · exact h.shut k hk m
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := h.sizes
  obtain ⟨o1, o2, o3, o4⟩ := h.own
  rcases hr : receive O g x.session.shape x.session.sid i x.session.me (c.fronts[i - 1]!.take g.headerLen) pc x.seeds[i - 1]! with _ | r
  · rw [Dealings.take_bad h.on hi t hr] at e
    cases e
    rw [h.session, ← h.seat.shape, ← h.seat.sid] at hr
    refine ⟨h.seat, h.ok, h.front, h.session, h.seeds, h.keys, h.lives, by simp [*], fun k hk => ?_, ⟨?_, o2, o3, o4⟩, h.mine,
      h.sealed, fun k hk => ?_, fun k hk => ?_, fun k hk m => ?_, shut _⟩ <;> dsimp only
    · rw [set_at s1 _ hi hk]
      split
      · exact fun e => absurd e (by decide)
      · exact h.low k hk
    · rw [set_at s1 _ hi h.mem, if_neg n, o1]
    · rw [set_at s1 _ hi hk, set_at s2 _ hi hk]
      split
      · subst k
        exact fun _ => ⟨fits.2.2.2.2.2.1, fun _ => ⟨by rw [h.seat.keys, h.seeds]; exact (h.seat.seeds i hi).2 n.symm, fits,
          by rw [hr]; exact Bool.false_ne_true⟩⟩
      · exact h.blamed k hk
    · rw [set_at s1 _ hi hk]
      split
      · exact fun _ => h.empty k hk (by rw [‹k = i›, v1]; decide)
      · exact h.empty k hk
    · rw [set_at s1 _ hi hk]
      split
      · exact fun e => absurd e (by decide)
      · exact h.holds k hk m
  · rw [Dealings.take_good h.on hi t hr] at e
    cases e
    rw [h.session, ← h.seat.shape, ← h.seat.sid] at hr
    obtain ⟨-, all, -, -, len, er, -, rt⟩ := received hr
    refine ⟨h.seat, h.ok, h.front, h.session, h.seeds, h.keys, h.lives, by simp [*], fun k hk => ?_, ?_, h.mine, h.sealed,
      fun k hk => ?_, fun k hk => ?_, fun k hk m => ?_, shut _⟩ <;> dsimp only
    · rw [set_at s1 _ hi hk, set_at s3 _ hi hk]
      split
      · exact fun _ => by rw [er, List.length_take, len]; omega
      · exact h.low k hk
    · rw [set_at s1 _ hi h.mem, set_at s4 _ hi h.mem, set_at s5 _ hi h.mem, set_at s6 _ hi h.mem]
      simp only [if_neg n]
      exact ⟨o1, o2, o3, o4⟩
    · rw [set_at s1 _ hi hk]
      split
      · exact fun e => absurd e (by decide)
      · exact h.blamed k hk
    · rw [set_at s1 _ hi hk, set_at s3 _ hi hk]
      split
      · exact fun e => absurd rfl e
      · exact h.empty k hk
    · rw [set_at s1 _ hi hk, set_at s4 _ hi hk, set_at s5 _ hi hk, set_at s6 _ hi hk]
      split
      · subst k
        exact fun _ => ⟨by rw [er, List.length_drop, len]; omega, by rw [er, sieve_take h.seat.long],
          fun _ => ⟨rt.trans (root_take _ h.mem), by rw [h.session, ← h.seat.sid]⟩⟩
      · exact h.holds k hk m
theorem inv (hs : g.s.Ok) (hL : Lengths O.toRange) (h : Facing O g y out c x) : Inv O g y out c x := by
  induction h with
  | starts a b d e f s => obtain ⟨p, q, r⟩ := starts hs hL a b d e f; exact inv_start hL p q r s
  | keeps _ _ _ _ k ih => exact inv_keeps ih k
  | takes _ _ _ e ih => exact inv_takes ih e
  | hears l v _ ih => exact ih.thin (judge_thins _ l v).1 ((judge_thins _ l v).2 ih.ok) fun _ => judge_shut ih.ok l v
  | drops i _ ih => exact ih.thin (thins_out _ _ i) (out_ok ih.ok ih.ok.2.2.2.2.2.2.1 i) fun _ => out_shut ih.ok _ i

/-! ## Take and judge -/

theorem took (hs : g.s.Ok) (hL : Lengths O.toRange) (x : Dealt) (i : ℕ) (front pc : Bytes) :
    Took O g x i front pc (x.take O g i front pc) := by
  rintro y out c f rfl fits v
  have h := inv hs hL f
  have t := (h.takes fits.1).2 ⟨v, fits⟩
  rw [h.seat.shape, h.seat.sid, me, ← h.session]
  rcases hr : receive O g x.session.shape x.session.sid i x.session.me (c.fronts[i - 1]!.take g.headerLen) pc x.seeds[i - 1]! with _ | r
  · exact ⟨_, _, Dealings.take_bad h.on fits.1 t hr, by rw [set_at h.sizes.1 _ fits.1 fits.1, if_pos rfl]; rfl, rfl⟩
  · exact ⟨_, _, Dealings.take_good h.on fits.1 t hr, by rw [set_at h.sizes.1 _ fits.1 fits.1, if_pos rfl]; rfl, rfl⟩
theorem check_reply (h : x.verdicts.length = g.s.n) : x.check.2 = reply g x.verdicts (x.seeds[· - 1]!) (x.complaints[· - 1]!) := by
  rw [Dealt.check, reply, h, Setting.parties, List.range'_eq_map_range, List.filter_map, List.flatMap_map]
  refine congrArg (x.verdicts ++ ·) ?_
  induction List.range g.s.n with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    simp only [Function.comp, Nat.add_sub_cancel_left, decide_eq_true_eq]
    split <;> rfl
theorem judged (hs : g.s.Ok) (hL : Lengths O.toRange) (l : ℕ) (b : Bytes) : Judged O g c l b (c.judge O g l b) := by
  have pos {v : Bytes} : ∀ j ∈ g.s.parties.filter (v[· - 1]! = (2 : Fin 256)), 1 ≤ j := fun j hj =>
    (mem_parties.1 (List.mem_of_mem_filter hj)).1
  refine ⟨?_, ?_, fun y out x f n fair => ?_, fun ok _ hi => judge_bars ok hi l b⟩
  · rintro y out x f rfl rfl
    have h := inv hs hL f
    have len : ∀ i ∈ g.s.parties, x.verdicts[i - 1]! = (2 : Fin 256) → x.seeds[i - 1]!.length = 64 ∧
        x.complaints[i - 1]!.length = c.shape.parcelLen g i (me y) := fun i hi v => ⟨h.seeds ▸ (h.seat.seeds i hi).1, (h.blamed i hi v).1⟩
    rw [check_reply h.sizes.1, judge_reply h.mem h.seat.joined h.sizes.1 len]
    obtain ⟨a, d⟩ := hear_true (x := c) (l := me y) (seed := (x.seeds[· - 1]!)) (pc := (x.complaints[· - 1]!)) pos
      ((rising_nodup (parties_rising _)).filter _) (fun j hj => len j (List.mem_of_mem_filter hj) (of_decide_eq_true (List.mem_filter.1 hj).2))
      fun j hj => (h.blamed j (List.mem_of_mem_filter hj) (of_decide_eq_true (List.mem_filter.1 hj).2)).2
    refine ⟨h.own.1, fun i hi => (a i (mem_parties.1 hi).1).trans (if_congr (by simp [hi]) rfl rfl), fun p => (d p).trans ?_⟩
    rw [List.mem_filter, decide_eq_true_iff, and_assoc]
  · rintro v seed pc rfl hl j hv len i hi v2 ne lie
    rw [judge_reply hl j hv fun i _ _ => len i]
    exact hear_lie pos (fun j _ => len j) (List.mem_filter.2 ⟨hi, decide_eq_true v2⟩) ne lie
  · have h := inv hs hL f
    obtain ⟨a, d⟩ := judge_keeps (O := O) (g := g) (c := c) (l := l) (b := b) (mem_parties.1 h.mem).1 fun seed pc s ⟨k, fits, bad⟩ => by
      obtain ⟨-, hl, -, ne, j, -, named⟩ := fits
      obtain ⟨pr, dg⟩ := h.seat.present l hl n j
      rw [(h.mine ne).1] at named bad
      obtain ⟨rfl, dec⟩ := fair seed pc s (k.symm.trans dg) (k ▸ named)
      obtain ⟨x₀, e⟩ : ∃ x₀, y.«seal» O g = .ok (x₀, out) := by
        clear * - f
        induction f with
        | starts _ _ _ _ _ s => exact ⟨_, s⟩
        | _ => assumption
      rw [h.seat.shape, h.seat.sid, (passes O g y x₀ out l seed hL h.seat.drew e pr dec).2.2.2] at bad
      exact bad rfl
    exact ⟨a, fun m => (d m).resolve_right (Ne.symm n)⟩

theorem complaints : Complaints := fun _ _ hs hL =>
  ⟨fails hs hL, took hs hL, fun _ h => ⟨judged hs hL, fun _ hi => dropped h hi⟩⟩

end Refine.Freshet.Prepare.Blame
