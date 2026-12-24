import Refine.Ogive.Proof.Agrees.Writes
import Refine.Ogive.Proof.Bytes.Wipe
/-! # Four honest parties of two pairs -/
noncomputable section
namespace Refine.Ogive.Chain
open Classical Common
open Rust (le)
open Fips204 (part)

theorem at4 {α : Type} [Inhabited α] (f : ℕ → α) {p : ℕ} (h : p < 4) : (upTo 4 f)[p]! = f p := upTo_get f h
theorem two_set (d : List Bytes) (h : 2 ≤ d.length) (a b : Bytes) :
    2 ≤ ((d.set 0 a).set 1 b).length ∧ ((d.set 0 a).set 1 b)[0]! = a ∧ ((d.set 0 a).set 1 b)[1]! = b := by
  match d, h with
  | _ :: _ :: _, _ => simp
theorem keeps_sublist {α : Type} (f : ℕ → Option α) : ∀ l : List ℕ,
    (l.filterMap fun k => ((f k).map (k, ·)).map (·.1)).Sublist l
  | [] => .slnil
  | a :: l => by
    rw [List.filterMap_cons]
    cases f a with
    | none => exact (keeps_sublist f l).cons a
    | some _ => exact (keeps_sublist f l).cons_cons a
theorem begins : Begins := by
  intro φ c G x l s tail ⟨pairs, hp⟩ h2 hd hc
  have coin (g : ℕ) (hg : g < 2) : part s.coin (16 * (2 * g)) 32 =
      xor (xor (xor (half φ (G g) s.d1 c.places[2 * g]!) (half φ (G g) s.d1 c.places[2 * g + 1]!))
        (across φ c.g.τ.form (linkKey φ c.places G (2 - 2 * g)) s.d1)) (across φ c.g.τ.form (linkKey φ c.places G (3 - 2 * g)) s.d1) := by
    rw [hc, coinOfHalves, Session.coinOf, if_neg pairs]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.sub_zero, Nat.reduceSub, Nat.reduceAdd]
    rw [at4 _ (by decide : 0 < 4), at4 _ (by decide : 1 < 4), at4 _ (by decide : 2 < 4), at4 _ (by decide : 3 < 4),
      (hp 0 (by decide)).2.2.1, (hp 1 (by decide)).2.2.1, (hp 2 (by decide)).2.2.1, (hp 3 (by decide)).2.2.1]
    have l1 (G d j) : (half φ G d j).length = 32 := link_len ..
    have l2 (f k d) : (across φ f k d).length = 32 := H_len ..
    simp only [List.take_left' (l1 ..), List.drop_left' (l1 ..), ← xor_assoc]
    interval_cases g
    · exact List.take_left' (by simp [l1, l2])
    · rw [Fips204.part, List.drop_left' (by simp [l1, l2]), List.take_of_length_le (by simp [l1, l2])]
  let d := withCoin φ c.g s.d1 s.coin
  let mate (p : ℕ) := (G (p / 2)).H φ "mate" [d, le 2 c.places[p]!] 32
  let start (p : ℕ) := chainStart φ c.g (linkKey φ c.places G p) d
  let ch (g : ℕ) := chainBegin φ c.g.τ.form d (single c.places[2 * g]! ||| single c.places[2 * g + 1]!)
    (mate (2 * g) ++ mate (2 * g + 1) ++ start (2 - 2 * g) ++ start (3 - 2 * g))
  refine ⟨fun p => ({ l p with
      coin := s.coin, opened := d
      chain := ⟨ch (p / 2), [linkKey φ c.places G (2 - 2 * (p / 2)), linkKey φ c.places G (3 - 2 * (p / 2))], (l p).chain.places⟩ },
    mate p ++ start p), fun p h4 => ⟨?_, by simp [mate, start, chainStart]⟩, ?_⟩
  · obtain ⟨e1, e2, e3, e4⟩ := hp p h4
    have := coin (p / 2) (by omega)
    unfold openChain
    simp only [e1, e2, e3, e4, hd p h4, List.getElem!_cons_zero, List.getElem!_cons_succ]
    interval_cases p <;> exact (congrArg (· >>= _) (need_pos this.symm _)).trans rfl
  · have head (p : ℕ) (h4 : p < 4) : ((upTo 4 fun p => mate p ++ start p ++ tail p)[p]!).take 32 = mate p ∧
        part (upTo 4 fun p => mate p ++ start p ++ tail p)[p]! 32 32 = start p := by
      rw [at4 _ h4, List.append_assoc]
      exact ⟨List.take_left' (link_len ..), by rw [Fips204.part, List.drop_left' (link_len ..)]; exact List.take_left' (H_len ..)⟩
    obtain ⟨k1, k2, k3⟩ := two_set s.digests h2 (ch 0) (ch 1)
    have e : (s.began φ c (upTo 4 fun p => mate p ++ start p ++ tail p)).digests = (s.digests.set 0 (ch 0)).set 1 (ch 1) := by
      simp only [Session.began, Session.far, (head 0 (by decide)).1, (head 1 (by decide)).1, (head 2 (by decide)).1, (head 3 (by decide)).1,
        (head 0 (by decide)).2, (head 1 (by decide)).2, (head 2 (by decide)).2, (head 3 (by decide)).2, Nat.mul_zero, Nat.mul_one,
        Nat.zero_add, Nat.sub_zero, Nat.reduceSub, Nat.reduceAdd]
      simp only [ch, d, List.append_assoc, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.sub_zero, Nat.reduceSub, Nat.reduceAdd]
    refine ⟨e ▸ k1, fun p h4 => ⟨?_, rfl, rfl⟩⟩
    rw [e]
    interval_cases p
    exacts [k2.symm, k2.symm, k3.symm, k3.symm]

section
variable {φ : Fns} {g : Group} {x : Pool} {link : Bytes} {l : Listing} {w : List (ℕ × Pick)} {z₀ : Walk}
theorem places_upto : ∀ t ≤ w.length, (upto φ g x link l w z₀ t).places.map (·.k) = z₀.places.map (·.k) ++ (w.take t).map (·.1)
  | 0, _ => by simp [upto]
  | t + 1, h => by
    rw [upto_succ _ _ _ _ _ _ h, List.take_add_one, List.getElem?_eq_getElem h, List.map_append, ← List.append_assoc,
      ← places_upto t (by omega), getElem!_pos w t h]
    simp [walk]
theorem places_prefix {t : ℕ} : ∀ u, t ≤ u → u ≤ w.length → (upto φ g x link l w z₀ t).places <+: (upto φ g x link l w z₀ u).places := by
  intro u h1 h2
  induction u, h1 using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ u h ih => rw [upto_succ _ _ _ _ _ _ h2]; exact (ih (by omega)).trans (List.prefix_append ..)
/-- The body of place t is the first with its number. -/
theorem found {t : ℕ} (ht : t < w.length) (old : ∀ b ∈ z₀.places, b.k < w[t]!.1) (up : (w.map (·.1)).Pairwise (· < ·)) :
    let z := upto φ g x link l w z₀ t
    (upto φ g x link l w z₀ w.length).places.find? (·.k = w[t]!.1) = some ⟨w[t]!.1, w[t]!.2,
      showing φ g.τ.form z.ch (farKeys φ g l w[t]!.1 1), flagAt g x l w[t]!.1 w[t]!.2.c, decide (l.slots = 0 ∨ z.used < l.slots)⟩ := by
  obtain ⟨more, e⟩ := places_prefix (φ := φ) (g := g) (x := x) (link := link) (l := l) (z₀ := z₀) (t := t + 1) w.length ht le_rfl
  have none : (upto φ g x link l w z₀ t).places.find? (·.k = w[t]!.1) = none := by
    refine List.find?_eq_none.2 fun b hb => ?_
    have : b.k ∈ z₀.places.map (·.k) ++ (w.take t).map (·.1) := places_upto t ht.le ▸ List.mem_map_of_mem hb
    rcases List.mem_append.1 this with k | k
    · obtain ⟨a, ha, e⟩ := List.mem_map.1 k
      have := old a ha; simp only [decide_eq_true_eq]; omega
    · obtain ⟨a, ha, e⟩ := List.mem_map.1 k
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      simp only [List.length_take] at hj
      have := List.pairwise_iff_getElem.1 up j t (by simp; omega) (by simpa using ht) (by omega)
      simp only [List.getElem_map, List.getElem_take] at this e
      simp only [decide_eq_true_eq, getElem!_pos w t ht]; omega
  dsimp only
  rw [← e, upto_succ _ _ _ _ _ _ ht]
  simp only [walk]
  rw [List.append_assoc, List.find?_append, none]
  simp
end

theorem follows : Follows := by
  intro φ c G x l s n head a ⟨pairs, hp⟩ ⟨h2, hc⟩ hs ha
  let key := linkKey φ c.places G
  let w : List (ℕ × Pick) := s.stage.map fun y => (y.k, y.pick)
  have lw : w.length = s.stage.length := List.length_map ..
  have get (t : ℕ) (ht : t < s.stage.length) : w[t]! = ((s.stage[t]!).k, (s.stage[t]!).pick) := by
    rw [getElem!_pos w t (by omega), getElem!_pos s.stage t ht, List.getElem_map]
  let len (p : ℕ) := (w.length + 7) / 8 + 32 * w.length + 1600 * (l p).slots
  let z₀ (p : ℕ) : Walk := ⟨if (l p).slots = 0 then zeros (len p) else (x p).links[0]!.H φ "fill" [(l p).opened, le 2 (x p).i, (x p).taken] (len p),
    0, (l p).chain.ch, (l p).chain.places⟩
  let z (p t : ℕ) := upto φ c.g (x p) (key p) (l p) w (z₀ p) t
  have room (p : ℕ) : Room (l p) w.length (z₀ p) := ⟨by dsimp only [z₀]; split_ifs <;> simp [len], Nat.zero_le _⟩
  have eb (p : ℕ) (h4 : p < 4) : bodies φ c.g (x p) (key p) (l p) n = ({ l p with
      done := (l p).done + n, chain := ⟨(z p w.length).ch, (l p).chain.far, (z p w.length).places⟩ }, trimBits (z p w.length).out w.length) := by
    unfold bodies
    simp only [hs.picks p h4, z, upto, List.take_of_length_le (List.length_zipIdx ..).le]; rfl
  have flag (p : ℕ) (h4 : p < 4) (t : ℕ) (ht : t < s.stage.length) :
      flagAt c.g (x p) (l p) w[t]!.1 w[t]!.2.c = groupFlag c x l s (p / 2) t := by
    rw [get t ht, groupFlag]
    interval_cases p
    exacts [rfl, hs.flags 0 (by decide) _ _, rfl, hs.flags 1 (by decide) _ _]
  have keys (p : ℕ) (h4 : p < 4) (k b : ℕ) : farKeys φ c.g (l p) k b =
      Session.far (fun q => chainKey φ c.g.τ.form (key q) (l 0).opened k b) (p / 2) := by
    rw [farKeys, (hc p h4).2.2, (hc p h4).2.1]; rfl
  intro y next
  -- The walk from place t on, where the first t places have left both chains open.
  have main (k : ℕ) : ∀ t d (u : ℕ → ℕ), t + k = s.stage.length → 2 ≤ d.length → (∀ p < 4, (z p t).ch = d[p / 2]!) → Apart c x l s t →
      (∀ g < 2, u g = passes c x l s g t) → (∀ p < 4, s.plan.slots = 0 ∨ (z p t).used = u (p / 2) ∧ u (p / 2) < s.plan.slots) →
      ∀ next, next = Session.walk φ c (upTo 4 fun p => head p ++ (y p).2) a (List.range' t k) { s with digests := d } u →
      (∃ m < s.stage.length, ∃ d, ∃ shown : ℕ → Bytes, Apart c x l s m ∧ groupFlag c x l s 0 m ∧ groupFlag c x l s 1 m ∧
        (∀ p < 4, Listing.Takes (y p).1 (s.stage[m]!).k (shown p)) ∧
        let out := upTo 4 fun p => s.id ++ le 1 (s.stage[m]!).k ++ shown p
        next = .ok (if s.plan.slots = 0 then (c, .call { s with digests := d, called := m, awaits := .call } out)
          else { s with digests := d, called := m }.finish c (upTo 4 (halfOf x l s m)) out)) ∨
      (∃ m ≤ s.stage.length, ∃ g < 2, Apart c x l s m ∧ 0 < s.plan.slots ∧ passes c x l s g m = s.plan.slots ∧ next = .ok (c, .spent s.id)) ∨
      ∃ d, Apart c x l s s.stage.length ∧ Chained φ c G (fun p => (y p).1) { s with digests := d } ∧
        next = { s with digests := d }.test φ c (List.replicate 4 []) := by
    induction k with
    | zero =>
      rintro t d u ht hd hch ap - - _ rfl
      obtain rfl : t = s.stage.length := ht
      refine .inr (.inr ⟨d, ap, ⟨hd, fun p h4 => ?_⟩, rfl⟩)
      simp only [y, show linkKey φ c.places G = key from rfl, eb p h4, eb 0 (by decide), lw]
      exact ⟨hch p h4, (hc p h4).2⟩
    | succ k ih =>
      rintro t d u ht hd hch ap hu live _ rfl
      have ht' : t < s.stage.length := by omega
      have sent (p : ℕ) (h4 : p < 4) : (l p).slots = 0 ∨ (z p t).used < (l p).slots := by
        rw [(hs.same p h4).1]; have := live p h4; omega
      have rd (p : ℕ) (h4 : p < 4) := reads φ c.g (x p) (key p) (room p) (lw ▸ ht') (sent p h4)
      have reply (p : ℕ) (h4 : p < 4) : (upTo 4 fun p => head p ++ (y p).2)[p]! = head p ++ trimBits (z p w.length).out w.length := by
        rw [at4 _ h4]; simp only [y, show linkKey φ c.places G = key from rfl, eb p h4]
      have pad (p : ℕ) (h4 : p < 4) : bodyPad φ c.g.τ.form d[p / 2]! c.places[p]! (Session.link { s with digests := d } p) =
          bodyPad φ c.g.τ.form (z p t).ch (x p).i (x p).taken := by rw [hch p h4, (hp p h4).2.2.1, (hs.same p h4).2.1]; rfl
      have rf (p : ℕ) (h4 : p < 4) : (bitAt (bodyPad φ c.g.τ.form d[p / 2]! c.places[p]! (Session.link { s with digests := d } p)) 0 ^^
          bitAt (upTo 4 fun p => head p ++ (y p).2)[p]! (8 * a + t)) = groupFlag c x l s (p / 2) t := by
        rw [pad p h4, reply p h4, ← ha p h4, bit_after_head, ← flag p h4 t ht']; exact (rd p h4).1
      have rk (p : ℕ) (h4 : p < 4) : xor ((bodyPad φ c.g.τ.form d[p / 2]! c.places[p]! (Session.link { s with digests := d } p)).drop 1)
          (part (upTo 4 fun p => head p ++ (y p).2)[p]! (a + (s.stage.length + 7) / 8 + 32 * t) 32) =
          chainKey φ c.g.τ.form (key p) (l 0).opened w[t]!.1 (groupFlag c x l s (p / 2) t).toNat := by
        rw [pad p h4, reply p h4, ← ha p h4, Nat.add_assoc, after_head, ← flag p h4 t ht', ← (hc p h4).2.1, ← lw]; exact (rd p h4).2.1
      have far (g : ℕ) (hg : g < 2) : Session.far (fun p => xor ((bodyPad φ c.g.τ.form d[p / 2]! c.places[p]!
            (Session.link { s with digests := d } p)).drop 1)
          (part (upTo 4 fun p => head p ++ (y p).2)[p]! (a + (s.stage.length + 7) / 8 + 32 * t) 32)) g =
          Session.far (fun q => chainKey φ c.g.τ.form (key q) (l 0).opened w[t]!.1 (groupFlag c x l s (1 - g) t).toNat) g := by
        unfold Session.far
        beta_reduce
        rw [rk (2 - 2 * g) (by omega), rk (3 - 2 * g) (by omega), show (2 - 2 * g) / 2 = 1 - g by omega, show (3 - 2 * g) / 2 = 1 - g by omega]
      rw [List.range'_succ, Session.walk]
      simp only [rf 0 (by decide), rf 1 (by decide), rf 2 (by decide), rf 3 (by decide), Nat.mul_zero, Nat.mul_one, far 0 (by decide),
        far 1 (by decide), Nat.reduceDiv, ne_eq, not_true_eq_false, or_self, if_false, Nat.sub_zero, Nat.sub_self]
      by_cases both : groupFlag c x l s 0 t = true ∧ groupFlag c x l s 1 t = true
      · rw [if_pos both]
        have on (g : ℕ) (hg : g < 2) : groupFlag c x l s g t = true := by interval_cases g; exacts [both.1, both.2]
        have shown (p : ℕ) (h4 : p < 4) : showing φ c.g.τ.form d[p / 2]! (Session.far (fun p => xor ((bodyPad φ c.g.τ.form d[p / 2]!
              c.places[p]! (Session.link { s with digests := d } p)).drop 1)
            (part (upTo 4 fun p => head p ++ (y p).2)[p]! (a + (s.stage.length + 7) / 8 + 32 * t) 32)) (p / 2)) =
            showing φ c.g.τ.form (z p t).ch (farKeys φ c.g (l p) w[t]!.1 1) := by
          rw [far _ (by omega), on _ (by omega), keys p h4, hch p h4]; rfl
        refine .inl ⟨t, ht', d, fun p => showing φ c.g.τ.form (z p t).ch (farKeys φ c.g (l p) w[t]!.1 1), ap, both.1, both.2,
          fun p h4 => ?_, ?_⟩
        · have low : (l p).done ≤ w[t]!.1 ∧ (w.map (·.1)).Pairwise (· < ·) := by
            have sub : (w.map (·.1)).Sublist (List.range' (l p).done n) := by
              rw [show w = _ from (hs.picks p h4).symm, List.map_filterMap]
              exact keeps_sublist _ _
            refine ⟨(List.mem_range'_1.1 (sub.subset (List.mem_map_of_mem (a := w[t]!) ?_))).1, (List.pairwise_lt_range' ..).sublist sub⟩
            rw [getElem!_pos w t (by omega)]; exact List.getElem_mem _
          have := found (φ := φ) (g := c.g) (x := x p) (link := key p) (l := l p) (z₀ := z₀ p) (lw ▸ ht')
            (fun b hb => ((hs.same p h4).2.2 b hb).trans_le low.1) low.2
          have fl := (flag p h4 t ht').trans (on _ (by omega))
          have ek : (s.stage[t]!).k = w[t]!.1 := by rw [get t ht']
          rw [Listing.Takes, ek]
          simp only [y, show linkKey φ c.places G = key from rfl, eb p h4]
          dsimp only at this
          rw [fl, decide_eq_true (sent p h4)] at this
          exact ⟨_, this, rfl, rfl, rfl⟩
        · have out : (upTo 4 fun p => s.id ++ le 1 (s.stage[t]!).k ++ showing φ c.g.τ.form d[p / 2]! (Session.far (fun p =>
              xor ((bodyPad φ c.g.τ.form d[p / 2]! c.places[p]! (Session.link { s with digests := d } p)).drop 1)
              (part (upTo 4 fun p => head p ++ (y p).2)[p]! (a + (s.stage.length + 7) / 8 + 32 * t) 32)) (p / 2))) =
              upTo 4 fun p => s.id ++ le 1 (s.stage[t]!).k ++ showing φ c.g.τ.form (z p t).ch (farKeys φ c.g (l p) w[t]!.1 1) :=
            List.map_congr_left fun p h4 => by rw [shown p (List.mem_range.1 h4)]
          unfold Session.passed
          dsimp only
          split
          next zero => exact congrArg (fun o => Except.ok (c, Next.call _ o)) out
          next pos =>
            have slot (p : ℕ) (h4 : p < 4) : must Why.nobody (unpack20 (xor (slotPad φ c.g.τ.form d[p / 2]! (showing φ c.g.τ.form d[p / 2]!
                (Session.far (fun p => xor ((bodyPad φ c.g.τ.form d[p / 2]! c.places[p]! (Session.link { s with digests := d } p)).drop 1)
                (part (upTo 4 fun p => head p ++ (y p).2)[p]! (a + (s.stage.length + 7) / 8 + 32 * t) 32)) (p / 2))) c.places[p]!
                (Session.link { s with digests := d, called := t } p)) (part (upTo 4 fun p => head p ++ (y p).2)[p]!
                (a + (s.stage.length + 7) / 8 + 32 * s.stage.length + 1600 * u (p / 2)) 1600))) = .ok (halfOf x l s t p) := by
              have := (rd p h4).2.2.2 (by rw [(hs.same p h4).1]; omega) ((flag p h4 t ht').trans (on _ (by omega)))
              have used : (z p t).used = u (p / 2) := by have := live p h4; omega
              rw [shown p h4, reply p h4, ← ha p h4, Nat.add_assoc, Nat.add_assoc, after_head, ← Nat.add_assoc, ← hch p h4, ← (hp p h4).2.2.1,
                show Session.link { s with digests := d, called := t } p = (x p).taken from (hs.same p h4).2.1.symm, ← lw, ← used, this,
                responsePart, (hp p h4).2.1, get t ht', unpack_pack (part_length _ (by rw [(respond_shape ..).1]; omega))
                  fun v hv => (respond_shape ..).2 v (List.mem_of_mem_drop (List.mem_of_mem_take hv))]
              rfl
            simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.mapM_cons, List.mapM_nil,
              slot 0 (by decide), slot 1 (by decide), slot 2 (by decide), slot 3 (by decide), step_ok, step_pure]
            exact congrArg (fun o => Except.ok (Session.finish c _ _ o)) out
      · rw [if_neg both]
        have ap' : Apart c x l s (t + 1) := fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (ap j) fun e => e ▸ both
        have more (g : ℕ) (hg : g < 2) : u g + (groupFlag c x l s g t).toNat = passes c x l s g (t + 1) := by
          rw [hu g hg, passes, passes, List.range_succ, List.filter_append, List.length_append, List.filter_singleton]
          cases groupFlag c x l s g t <;> rfl
        split
        next full =>
          refine .inr (.inl ?_)
          rcases full.2 with e | e
          exacts [⟨t + 1, ht', 0, by decide, ap', full.1, (more 0 (by decide)).symm.trans e, rfl⟩,
            ⟨t + 1, ht', 1, by decide, ap', full.1, (more 1 (by decide)).symm.trans e, rfl⟩]
        next left =>
          obtain ⟨k1, k2, k3⟩ := two_set d hd _ _
          refine ih (t + 1) _ _ (by omega) k1 (fun p h4 => ?_) ap' (fun g hg => ?_) (fun p h4 => ?_) _ rfl
          · have step : (z p (t + 1)).ch = chainNext φ c.g.τ.form d[p / 2]! (groupFlag c x l s (p / 2) t).toNat
                (if groupFlag c x l s (p / 2) t then Session.far (fun q => chainKey φ c.g.τ.form (key q) (l 0).opened w[t]!.1
                  (groupFlag c x l s (1 - p / 2) t).toNat) (p / 2) else zeros 64) := by
              simp only [z]
              rw [upto_succ _ _ _ _ _ _ (lw ▸ ht'), ← hch p h4]
              simp only [walk, flag p h4 t ht', keys p h4]
              split_ifs with f
              · have : groupFlag c x l s (1 - p / 2) t = false := by
                  rw [← Bool.not_eq_true]; intro f'
                  have : p / 2 = 0 ∨ p / 2 = 1 := by omega
                  rcases this with e | e <;> rw [e] at f f'
                  exacts [both ⟨f, f'⟩, both ⟨f', f⟩]
                rw [this]; rfl
              · rfl
            rw [step]
            interval_cases p
            exacts [k2.symm, k2.symm, k3.symm, k3.symm]
          · rw [← more g hg, rf (2 * g) (by omega), show (2 * g) / 2 = g by omega]
          · have := (rd p h4).2.2.1
            rw [flag p h4 t ht', (hs.same p h4).1] at this
            rw [rf (2 * (p / 2)) (by omega), show 2 * (p / 2) / 2 = p / 2 by omega]
            rcases live p h4 with zero | ⟨u1, u2⟩
            · exact .inl zero
            · rw [if_neg (by omega)] at this
              refine .inr ⟨this.trans (by rw [← u1]), ?_⟩
              have := Bool.toNat_le (groupFlag c x l s (p / 2) t)
              have : u (p / 2) + (groupFlag c x l s (p / 2) t).toNat ≠ s.plan.slots := fun e => left ⟨by omega, by
                have : p / 2 = 0 ∨ p / 2 = 1 := by omega
                rcases this with k | k <;> rw [k] at e
                exacts [.inl e, .inr e]⟩
              omega
  exact main s.stage.length 0 s.digests (fun _ => 0) (by simp) h2 (fun p h4 => (hc p h4).1) (fun _ h => absurd h (by omega))
    (fun _ _ => rfl) (fun _ _ => by show _ ∨ 0 = 0 ∧ _; omega) _ (by rw [← List.range_eq_range'])
end Refine.Ogive.Chain
