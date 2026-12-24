import Refine.MoulinHelped.Core.Proof.Stream.Draws
import Refine.MoulinHelped.Proof.Channel.Keys
open Common MoulinMajority MoulinHelped
/-! # Streams of pairs: dealt points and pads -/
noncomputable section
namespace Refine.Helped
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {role : Role} {early : Bool} {skew : ℕ} {ch : channel.Channel} {H : Here G}
  {F : Type} {I : field.Scalar F} {b : Bool} {L : Laws I (modulus b)}

/-- The other party of a pair that holds the own party. -/
def otherOf (H : Here G) (p : Party G × Party G) : Party G := if p.1 = H.l.party then p.2 else p.1
/-- The draws of a + b streams are those of the first a and then of the others. -/
theorem drawnAt_add (m a c count : ℕ) (g st ad i) : drawnAt m (a + c) count g st ad i =
    drawnAt m a count g st ad i + drawnAt m c count (fun k => g (a + k)) (fun k => st (a + k)) (fun k => ad (a + k)) i :=
  sum_range_add ..
/-- The row y is the row x plus v, place by place. -/
def Plus {m : ℕ} (L : Laws I m) (x y : Slice F) (v : ℕ → ZMod m) : Prop := y.val.length = x.val.length ∧ Goods L y.val ∧
  ∀ i < x.val.length, (y.val.map L.val).getD i 0 = (x.val.map L.val).getD i 0 + v i
/-- A loop that adds the draws of n streams, block by block. -/
theorem blocks_loop {m : ℕ} (L : Laws I m) (n count : ℕ) (g st ad) (x₀ : Slice F) (hg : Goods L x₀.val)
    (body : Slice F × Usize → Result (ControlFlow (Slice F × Usize) (Slice F)))
    (hs : ∀ x (f : Usize), f.val < n → Goods L x.val → x.val.length = x₀.val.length → body (x, f) ⦃ r => ∃ y, ∃ l : Usize,
      r = .cont (y, l) ∧ f.val < l.val ∧ l.val ≤ n ∧ Plus L x y (drawnAt m (l.val - f.val) count (fun k => g (f.val + k))
        (fun k => st (f.val + k)) fun k => ad (f.val + k)) ⦄)
    (hd : ∀ x (f : Usize), f.val = n → body (x, f) ⦃ r => r = .done x ⦄) :
    loop body (x₀, 0#usize) ⦃ r => Plus L x₀ r (drawnAt m n count g st ad) ⦄ := by
  refine loop.spec_decr_nat (fun z => n - z.2.val) (fun z => z.2.val ≤ n ∧ Plus L x₀ z.1 (drawnAt m z.2.val count g st ad)) _ _ _ ?_
    ⟨Nat.zero_le _, rfl, hg, fun i _ => (add_zero _).symm⟩
  rintro ⟨x, f⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  rcases h1.lt_or_eq with c | c
  · refine spec_mono (hs x f c h3 h2) ?_
    rintro _ ⟨y, l, rfl, a1, a2, a3, a4, a5⟩
    refine ⟨⟨a2, a3.trans h2, a4, fun i hi => ?_⟩, by dsimp only; omega⟩
    dsimp only
    rw [a5 i (h2 ▸ hi), h4 i hi, show l.val = f.val + (l.val - f.val) by omega, drawnAt_add, add_assoc, Nat.add_sub_cancel_left]
  · refine spec_mono (hd x f c) ?_
    rintro _ rfl
    exact ⟨h2, h3, c ▸ h4⟩
theorem width_ok (b : Bool) : ((modulus b).log2 + 8) / 8 = 3 ∨ ((modulus b).log2 + 8) / 8 = 6 := by cases b <;> decide +kernel
theorem min_four (n f : Usize) (h : f.val < n.val) {β} (k : Usize → Result β) (post : β → Prop) (hn : n.val + 4 ≤ Usize.max)
    (hk : ∀ l : Usize, f.val < l.val → l.val ≤ n.val → l.val ≤ f.val + 4 → k l ⦃ post ⦄) :
    (do let i ← f + 4#usize; let l ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize n i; k l) ⦃ post ⦄ := by
  step as ⟨i, hi⟩
  step as ⟨l, hl⟩
  exact hk l (by scalar_tac) (by scalar_tac) (by scalar_tac)

/-- The stream under the session key of two parties, one of which is the own party. -/
theorem ChannelIs.stream_spec (h : ChannelIs role true skew ch H) (hr : role ≠ .follower) {label : Str} {w : String} (hw : Labels label w)
    {i j : Party G} (ho : (i = H.l.party ∨ j = H.l.party) ∧ otherOf H (i, j) ∈ H.l.task.partners H.l.party) {p q : Usize}
    (ep : p.val = placeOf H.l.task i) (eq : q.val = placeOf H.l.task j) (a c : Slice U8) :
    channel.Channel.stream (X := X.ext) ch label p q a c ⦃ r => Opens r (X.gOf w (H.runs (otherOf H (i, j)) ::
      [le 2 (H.l.task.number i), le 2 (H.l.task.number j), bytes a.val] ++ if c.val = [] then [] else [bytes c.val])) ⦄ := by
  have s := h.group.sound
  have hO := partners_sub ho.2
  have hm := h.me_eq hr
  have hi : i ∈ partyList H.l.task := by
    by_cases e : i = H.l.party
    · exact e ▸ h.member
    · simpa [otherOf, e] using hO
  have hj : j ∈ partyList H.l.task := by
    by_cases e : i = H.l.party
    · simpa [otherOf, e] using hO
    · exact (ho.1.resolve_left e) ▸ h.member
  obtain ⟨k1, k2⟩ := h.runs hr rfl
  have sz := s.size_le
  have lt := placeOf_lt hO
  unfold channel.Channel.stream
  refine spec_bind (Pₘ := fun o : Usize => o.val = placeOf H.l.task (otherOf H (i, j))) ?_ fun o eo => ?_
  · by_cases e : i = H.l.party
    · rw [if_pos (UScalar.eq_of_val_eq (by rw [ep, hm, e]))]; exact (spec_ok _).2 (by simp [otherOf, e, eq])
    · rw [if_neg fun c => e (placeOf_inj hi (by rw [← ep, ← hm, c]))]; exact (spec_ok _).2 (by simp [otherOf, e, ep])
  simp only [Moulin.secret_deref, bind_tc_ok]
  have key : committee.KEY.val = 64 := by unfold committee.KEY; rfl
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨k, ek⟩
  have eK : bytes k.val = H.runs (otherOf H (i, j)) := by
    rw [← k2 _ ho.2, ek, blockAt, List.slice, bytes_take, bytes_drop, e1, e3, e2, key, eo]
    congr 1; omega
  refine spec_bind (h.group.number_spec hi ep) fun a1 n1 => spec_bind (h.group.number_spec hj eq) fun a2 n2 => ?_
  step as ⟨z, hz⟩
  split
  · next c0 =>
    have c0 : c.val = [] := by simpa [hz] using c0
    simp only [Std.lift, bind_tc_ok]
    refine spec_mono (X.g_under_spec k hw _) fun r e => ?_
    simpa [parts, eK, n1, n2, c0] using e
  · next c0 =>
    have c0 : ¬ c.val = [] := by simpa [hz] using c0
    simp only [Std.lift, bind_tc_ok]
    refine spec_mono (X.g_under_spec k hw _) fun r e => ?_
    simpa [parts, eK, n1, n2, c0] using e
theorem fin16 {n : ℕ} (h : n ≤ 256) : (Fin.ofNat (2 ^ 16) n).val = n := Nat.mod_eq_of_lt (by omega)
/-- A stream under a session key, read in one half. -/
theorem arc_run {o i j : Party G} {u : Use} (hu : u ≠ .online) (ho : o ∈ H.l.task.partners H.l.party) {w y}
    (e : StreamId.input (u, b, .ofNat _ (H.l.task.number i), .ofNat _ (H.l.task.number j)) = some (w, y)) {n : ℕ} (hn : n < 2 ^ 21) :
    half b (nth (H.arcAt X o i j u) n) = ((X.gOf w (H.runs o :: y)).draw (modulus b) n : ZMod (modulus b)) := by
  rw [nth, dif_pos hn]
  cases b <;> simp only [Here.arcAt, half, if_neg hu, if_pos ho, Link.streamId, e] <;> rfl
theorem arc_late (o i j : Party G) {n : ℕ} (hn : n < 2 ^ 21) : half b (nth (H.arcAt X o i j .online) n) =
    ((X.prfOf (H.keys o) "pad" [H.l.sid, H.l.task.part i, H.l.task.part j, le 8 (modulus b)]).draw (modulus b) n : ZMod (modulus b)) := by
  rw [nth, dif_pos hn]
  cases b <;> simp only [Here.arcAt, half, if_true] <;> rfl
/-- A loop that gathers the streams from place f to place l. -/
def Gathered (g : ℕ → MoulinHelped.Stream) (f k : ℕ) (v : alloc.vec.Vec hash.Stream) : Prop :=
  v.val.length + f = k ∧ ∀ n (hn : n < v.val.length), Opens v.val[n] (g (f + n))
theorem Gathered.push {g f k v} (h : Gathered g f k v) {x} (hx : Opens x (g k)) {v' : alloc.vec.Vec hash.Stream} (e : v'.val = v.val ++ [x]) :
    Gathered g f (k + 1) v' := by
  refine ⟨by rw [e]; have := h.1; simp; omega, fun n hn => ?_⟩
  simp only [e]
  by_cases c : n < v.val.length
  · rw [List.getElem_append_left c]; exact h.2 n c
  · have : n = v.val.length := by simp [e] at hn; omega
    subst this
    rw [List.getElem_append_right le_rfl, show f + v.val.length = k by have := h.1; omega]
    simpa using hx
theorem modulus_bytes (S : Side L b) {β} (k : Slice U8 → Result β) (post : β → Prop)
    (hk : ∀ y : Slice U8, bytes y.val = le 8 (modulus b) → k y ⦃ post ⦄) :
    (do let i ← I.MODULUS; let a ← Std.lift (core.num.U64.to_le_bytes i); let y ← Std.lift (Array.to_slice a); k y) ⦃ post ⦄ := by
  refine spec_bind S.modulus_spec fun i hi => ?_
  simp only [Std.lift, bind_tc_ok]
  exact hk _ (by rw [← hi]; simpa using u64_to_le i)
/-- draw adds, or takes away, the stream of each pair from its start on. u is the use .point d or .deal d. -/
theorem ChannelIs.draw_spec (h : ChannelIs role true skew ch H) (hr : role ≠ .follower) (S : Side L b) {label : Str} {d : Bool} {u : Use}
    (hu : u = .point d ∧ Labels label "point" ∨ u = .deal d ∧ Labels label "deal") {called : Slice U8}
    (hn : bytes called.val = text (if d then "kept" else "plain")) {pairs : Slice (Array Usize 2#usize)} {ps : List (Party G × Party G)}
    (hp : List.Forall₂ (fun (a : Array Usize 2#usize) p => nats a.val = [placeOf H.l.task p.1, placeOf H.l.task p.2]) pairs.val ps)
    (ho : ∀ p ∈ ps, (p.1 = H.l.party ∨ p.2 = H.l.party) ∧ otherOf H p ∈ H.l.task.partners H.l.party) (hl : ps.length ≤ 2 ^ 32)
    (adds : Bool) {count : Usize} (hc : count.val ≤ 2 ^ 21) {into : Slice F} (hg : Goods L into.val) {starts : Slice Usize}
    (hs : ps.length ≤ starts.val.length) (hi : ∀ k < ps.length, starts.val[k]!.val + count.val ≤ into.val.length) :
    channel.Channel.draw (X := X.ext) I ch label called pairs adds count into starts ⦃ r => r.val.length = into.val.length ∧ Goods L r.val ∧
      ∀ i < into.val.length, (r.val.map L.val).getD i 0 = (into.val.map L.val).getD i 0 + ∑ k ∈ range ps.length,
        if starts.val[k]!.val ≤ i ∧ i < starts.val[k]!.val + count.val then (if adds then 1 else -1) *
          ps[k]?.elim 0 fun p => half b (nth (H.arcAt X (otherOf H p) p.1 p.2 u) (i - starts.val[k]!.val)) else 0 ⦄ := by
  have s := h.group.sound
  have mx := s.max
  obtain ⟨w, hw, hin⟩ : ∃ w, Labels label w ∧ u ≠ .online ∧ ∀ x y : Fin (2 ^ 16), StreamId.input (u, b, x, y) =
      some (w, [le 2 x, le 2 y] ++ [text (if d then "kept" else "plain"), le 8 (modulus b)]) := by
    rcases hu with ⟨rfl, a⟩ | ⟨rfl, a⟩
    exacts [⟨_, a, by simp, fun _ _ => rfl⟩, ⟨_, a, by simp, fun _ _ => rfl⟩]
  let g (k : ℕ) : MoulinHelped.Stream := ps[k]?.elim 0 fun p => X.gOf w (H.runs (otherOf H p) ::
    [le 2 (H.l.task.number p.1), le 2 (H.l.task.number p.2)] ++ [text (if d then "kept" else "plain"), le 8 (modulus b)])
  have len : pairs.val.length = ps.length := hp.length_eq
  unfold channel.Channel.draw channel.Channel.draw_loop0
  refine spec_mono (blocks_loop L ps.length count.val g (starts.val[·]!.val) (fun _ => adds) into hg _ ?_ ?_) ?_
  · intro x f hf gx lx
    simp only [channel.Channel.draw_loop0.body]
    rw [if_pos (by scalar_tac)]
    refine min_four _ f (by scalar_tac) _ _ (by scalar_tac) fun l l1 l2 l3 => ?_
    have l2 : l.val ≤ ps.length := by scalar_tac
    refine spec_bind (Pₘ := Gathered g f.val l.val) ?_ fun v hv => ?_
    · unfold channel.Channel.draw_loop0_loop0
      refine index_loop _ (Gathered g f.val) _ f l _ l1.le ⟨by simp, fun n hn => by simp at hn⟩ ?_ ?_
      · intro k it it' v hk en hv
        simp only [channel.Channel.draw_loop0_loop0.body, en, bind_tc_ok]
        have kp : k.val < ps.length := by omega
        have ea := List.Forall₂.get hp (len ▸ kp) kp
        simp only [List.get_eq_getElem] at ea
        step as ⟨a, e1⟩
        step as ⟨i, e2⟩
        step as ⟨a', e3⟩
        step as ⟨j, e4⟩
        have ei : i.val = placeOf H.l.task ps[k.val].1 := by
          have := congrArg (·[0]?) ea; rw [← e1, nats_at (by simp)] at this; rw [e2]; simpa using this
        have ej : j.val = placeOf H.l.task ps[k.val].2 := by
          have := congrArg (·[1]?) ea; rw [← e3, nats_at (by simp)] at this; rw [e4]; simpa using this
        refine modulus_bytes S _ _ fun y ey => spec_bind (h.stream_spec hr hw (ho _ (List.getElem_mem kp)) ei ej called y) fun z hz => ?_
        have ny : ¬ y.val = [] := fun c => by have := congrArg List.length ey; simp [c, le] at this
        rw [if_neg ny, hn, ey] at hz
        refine spec_bind (alloc.vec.Vec.push_spec v z (by have := hv.1; scalar_tac)) fun v' e' => (spec_ok _).2 ⟨v', rfl, hv.push ?_ e'⟩
        simpa only [g, List.getElem?_eq_getElem kp, Option.elim_some, List.cons_append, List.nil_append] using hz
      · intro it it' v en hv
        simp only [channel.Channel.draw_loop0_loop0.body, en, bind_tc_ok]
        exact (spec_ok _).2 ⟨v, rfl, hv⟩
    have lv : v.val.length = l.val - f.val := by have := hv.1; omega
    step as ⟨st, est⟩
    step as ⟨c, ec⟩
    step as ⟨ad, ead⟩
    have est' (k) (hk : k < l.val - f.val) : st.val[k]! = starts.val[f.val + k]! := by
      rw [est, List.slice]; simp [List.getElem!_eq_getElem?_getD, hk]
    have ead' (k) (hk : k < l.val - f.val) : ad.val[k]! = adds := by
      have : k < 4 := by omega
      rw [ead]; simp [List.slice, ec, hk, this]; interval_cases k <;> rfl
    refine spec_bind (draws_into_spec (X := X.core) L (width_ok b) v count x st ad (fun k => g (f.val + k)) (by omega) hc hv.2 gx
      (by rw [est]; simp [List.slice]; omega) (by rw [ead]; simp [List.slice]; omega)
      fun k hk => by rw [est' k (lv ▸ hk), lx]; exact hi _ (by omega)) fun y ⟨y1, y2, y3⟩ => (spec_ok _).2 ⟨y, l, rfl, l1, l2, y1, y2, fun i hi => ?_⟩
    rw [y3 i hi, lv]
    exact congrArg _ (sum_congr rfl fun k hk => by simp only [est' k (mem_range.1 hk), ead' k (mem_range.1 hk)])
  · intro x f hf
    simp only [channel.Channel.draw_loop0.body]
    rw [if_neg (by scalar_tac)]
    exact (spec_ok _).2 rfl
  · rintro r ⟨r1, r2, r3⟩
    refine ⟨r1, r2, fun i hi => (r3 i hi).trans (congrArg _ (sum_congr rfl fun k hk => ?_))⟩
    have kp := mem_range.1 hk
    split_ifs with c _ <;> try rfl
    all_goals
      simp only [g, List.getElem?_eq_getElem kp, Option.elim_some]
      rw [arc_run hin.1 (ho _ (List.getElem_mem kp)).2 (hin.2 _ _) (by dsimp only at c; omega), fin16 (s.number_le _).2, fin16 (s.number_le _).2]
      rfl
/-- The parties of s are all old or all new. -/
def OneSide (t : MoulinHelped.Task G) (s : Finset (Party G)) : Prop := s ⊆ t.parties ∨ s ⊆ t.receivers
theorem OneSide.good {t : MoulinHelped.Task G} {s} (h : OneSide t s) : Good t (s.sort (· ≤ ·)) :=
  ⟨sort_nodup _ _, fun _ a => mem_partiesOf.2 (h.imp (· ((mem_sort _).1 a)) (· ((mem_sort _).1 a)))⟩
theorem OneSide.lt {t : MoulinHelped.Task G} {s} (h : OneSide t s) (S : Sound t) {i j} (hi : i ∈ s) (hj : j ∈ s) : placeOf t i < placeOf t j ↔ i < j := by
  rcases h with h | h
  · exact S.place_lt_old (h hi) (h hj)
  · have d := disjoint_left.1 (disjoint_old_new S.task)
    rw [placeOf, placeOf, partyList, List.idxOf_append_of_notMem fun c => d (mem_olds.1 c) (h hi),
      List.idxOf_append_of_notMem fun c => d (mem_olds.1 c) (h hj), Nat.add_lt_add_iff_left, Task.receiverList, idxOf_sort_lt (h hi) (h hj)]
/-- padded adds the stream of each other party of s, or takes it away, by the order of the two parties. -/
theorem ChannelIs.padded_spec (h : ChannelIs role early skew ch H) (hr : role ≠ .follower) {label : Str} {number : Usize} {context : Slice U8}
    {s : Finset (Party G)} (hs : OneSide H.l.task s) (hm : H.l.party ∈ s) (str : Party G → MoulinHelped.Stream)
    (hp : ∀ j ∈ s.erase H.l.party, ∀ p : Usize, p.val = placeOf H.l.task j →
      channel.Channel.pad_stream (X := X.ext) I ch label number context p ⦃ r => Opens r (str j) ⦄)
    {«over» : Slice Usize} (ho : nats «over».val = placesOf H.l.task (s.sort (· ≤ ·))) {values : Slice F} (hg : Goods L values.val)
    (hc : values.val.length ≤ 2 ^ 21) : channel.Channel.padded (X := X.ext) I ch label number context «over» values ⦃ r =>
      Plus L values r fun i => ∑ j ∈ s.erase H.l.party, (if H.l.party < j then 1 else -1) * ((str j).draw (modulus b) i : ZMod (modulus b)) ⦄ := by
  have sd := h.group.sound
  have mx := sd.max
  have gs := hs.good
  let os := (s.sort (· ≤ ·)).erase H.l.party
  have mo (j) : j ∈ os ↔ j ∈ s.erase H.l.party := by simp [os, gs.1.mem_erase_iff]
  have nd : os.Nodup := gs.1.erase _
  have lo : os.length ≤ 256 := (List.Subperm.length_le (List.subperm_of_subset nd (gs.erase _).2.1)).trans sd.size_le
  let g (k : ℕ) : MoulinHelped.Stream := os[k]?.elim 0 str
  let ad (k : ℕ) : Bool := os[k]?.any fun j => decide (H.l.party < j)
  unfold channel.Channel.padded
  refine spec_bind (without_spec _ _) fun ot eo => ?_
  rw [ho, h.me_eq hr, placesOf_erase gs.2 gs.1 h.member] at eo
  have len : ot.val.length = os.length := by simpa [placesOf] using congrArg List.length eo
  unfold channel.Channel.padded_loop0
  refine spec_mono (blocks_loop L os.length values.val.length g (fun _ => 0) ad values hg _ ?_ ?_) ?_
  · intro x f hf gx lx
    simp only [channel.Channel.padded_loop0.body]
    rw [if_pos (by scalar_tac)]
    refine min_four _ f (by scalar_tac) _ _ (by scalar_tac) fun l l1 l2 l3 => ?_
    have l2 : l.val ≤ os.length := by scalar_tac
    let J (k : ℕ) (z : alloc.vec.Vec hash.Stream × alloc.vec.Vec Bool) : Prop :=
      Gathered g f.val k z.1 ∧ z.2.val = (List.range (k - f.val)).map fun n => ad (f.val + n)
    refine spec_bind (Pₘ := J l.val) ?_ fun ⟨v, av⟩ ⟨hv, ha⟩ => ?_
    · unfold channel.Channel.padded_loop0_loop0
      refine index_loop _ J _ f l _ l1.le ⟨⟨by simp, fun n hn => by simp at hn⟩, by simp⟩ ?_ ?_
      · rintro k it it' ⟨v, av⟩ hk en ⟨hv, ha⟩
        simp only [channel.Channel.padded_loop0_loop0.body, en, bind_tc_ok]
        have kp : k.val < os.length := by omega
        have kf : f.val ≤ k.val := by have := hv.1; omega
        have mk := (mo _).1 (List.getElem_mem kp)
        have ek : (ot.val[k.val]'(len ▸ kp)).val = placeOf H.l.task os[k.val] := by
          have := congrArg (·[k.val]?) eo; rw [nats_at (len ▸ kp)] at this; simpa [placesOf, os, List.getElem?_eq_getElem kp] using this
        step as ⟨p, ep⟩
        refine spec_bind (hp _ mk p (ep ▸ ek)) fun z hz => ?_
        refine spec_bind (alloc.vec.Vec.push_spec v z (by have := hv.1; dsimp only at this; scalar_tac)) fun v' e' => ?_
        step as ⟨p', ep'⟩
        dsimp only at ha
        refine spec_bind (alloc.vec.Vec.push_spec av _ (by rw [ha]; simp; omega)) fun a' ea => (spec_ok _).2 ⟨(v', a'), rfl,
          hv.push (by simpa only [g, List.getElem?_eq_getElem kp, Option.elim_some] using hz) e', ?_⟩
        dsimp only
        rw [ea, ha, show k.val + 1 - f.val = (k.val - f.val) + 1 by omega, List.range_succ, List.map_append, List.map_singleton,
          show f.val + (k.val - f.val) = k.val by omega]
        congr 2
        simp only [ad, List.getElem?_eq_getElem kp, Option.any_some, decide_eq_decide]
        rw [← hs.lt sd hm (mem_of_mem_erase mk), ← ek, ← h.me_eq hr, ep']
        rfl
      · rintro it it' ⟨v, av⟩ en hv
        simp only [channel.Channel.padded_loop0_loop0.body, en, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, hv⟩
    dsimp only at hv ha ⊢
    have lv : v.val.length = l.val - f.val := by have := hv.1; omega
    step as ⟨c, ec⟩
    step as ⟨st, est⟩
    have est' (k) (hk : k < l.val - f.val) : st.val[k]!.val = 0 := by
      have : k < 4 := by omega
      rw [est]; simp [List.slice, ec, hk, this]; interval_cases k <;> rfl
    have ead' (k) (hk : k < l.val - f.val) : av.deref.val[k]! = ad (f.val + k) := by
      rw [deref_val, ha]; simp [hk]
    refine spec_bind (draws_into_spec (X := X.core) L (width_ok b) v _ x st _ (fun k => g (f.val + k)) (by omega) (by simpa using hc) hv.2 gx
      (by rw [est]; simp [List.slice]; omega) (by rw [deref_val, ha]; simp; omega)
      fun k hk => by rw [est' k (lv ▸ hk), lx]; simp) fun y ⟨y1, y2, y3⟩ => (spec_ok _).2 ⟨y, l, rfl, l1, l2, y1, y2, fun i hi => ?_⟩
    rw [y3 i hi, lv]
    exact congrArg _ (sum_congr rfl fun k hk => by simp only [est' k (mem_range.1 hk), ead' k (mem_range.1 hk), Slice.len_val, Slice.length])
  · intro x f hf
    simp only [channel.Channel.padded_loop0.body]
    rw [if_neg (by scalar_tac)]
    exact (spec_ok _).2 rfl
  · rintro r ⟨r1, r2, r3⟩
    refine ⟨r1, r2, fun i hi => (r3 i hi).trans (congrArg _ ?_)⟩
    dsimp only
    rw [show s.erase H.l.party = os.toFinset from Finset.ext fun j => by rw [List.mem_toFinset, mo], List.sum_toFinset _ nd, drawnAt,
      ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_fun_getElem]
    refine sum_congr rfl fun k _ => ?_
    rw [if_pos ⟨Nat.zero_le _, by omega⟩]
    simp only [g, ad, List.getElem?_eq_getElem k.isLt, Option.elim_some, Option.any_some, decide_eq_true_eq, Nat.sub_zero]
/-- The lower and the higher of the own party and the party j on its side. -/
theorem ChannelIs.low_high (h : ChannelIs role early skew ch H) (hr : role ≠ .follower) {j : Party G}
    (hl : placeOf H.l.task H.l.party < placeOf H.l.task j ↔ H.l.party < j)
    {p : Usize} (e : p.val = placeOf H.l.task j) {β} (k : Usize → Usize → Result β) (post : β → Prop)
    (hk : ∀ lo hi : Usize, lo.val = placeOf H.l.task (if H.l.party < j then H.l.party else j) →
      hi.val = placeOf H.l.task (if H.l.party < j then j else H.l.party) → k lo hi ⦃ post ⦄) :
    (do let a ← channel.lower_first ch.me p; let lo ← Array.index_usize a 0#usize; let hi ← Array.index_usize a 1#usize; k lo hi) ⦃ post ⦄ := by
  have c : ch.me.val < p.val ↔ H.l.party < j := by rw [h.me_eq hr, e, hl]
  step as ⟨a, ea⟩
  step as ⟨lo, e1⟩
  step as ⟨hi, e2⟩
  have m := h.me_eq hr
  simp only [c] at ea
  refine hk lo hi ?_ ?_ <;> by_cases d : H.l.party < j <;> simp only [e1, e2, ea, d, if_true, if_false] <;> assumption
/-- The label and number of a pad, and the use that they name in the half b. -/
inductive PadOf (label : Str) (number : ℕ) : Bool → Use → Prop
  | opening (h : Labels label "show pad") (hn : number < 32) : PadOf label number false (.opening (.ofNat 32 number))
  | rounding (h : Labels label "round pad") (hn : number = 0) : PadOf label number false .rounding
  | field (h : Labels label "field pad") (hn : number = 0) : PadOf label number true .rounding
  | late (h : (show Slice U8 from label).val = []) (b : Bool) : PadOf label number b .online
/-- The streams of the use u that the party holds are those of its keys. -/
def Here.NamedAt (X : Tables) (H : Here G) (u : Use) : Prop := ∀ j ∈ (partyList H.l.task).erase H.l.party, ∀ n,
  (H.own.streams j).1 u n = H.arcAt X j H.l.party j u n ∧ (H.own.streams j).2 u n = H.arcAt X j j H.l.party u n
theorem Here.Named.at (h : H.Named X) (u : Use) : H.NamedAt X u := fun j hj => h j hj u
/-- pad adds the pad over the parties s of one side. A pad under session keys needs them, and one under pair keys needs a party. -/
theorem ChannelIs.pad_side (h : ChannelIs role early skew ch H) (hr : role ≠ .follower) {u : Use} (hN : H.NamedAt X u) (S : Side L b) {label : Str}
    {number : Usize} (hu : PadOf label number.val b u) {s : Finset (Party G)} (hs : OneSide H.l.task s) (hm : H.l.party ∈ s)
    (hk : if u = .online then role = .live ∧ H.l.n ≠ 0 ∧ H.Keyed else early ∧ ∀ j ∈ s.erase H.l.party, j ∈ H.l.task.partners H.l.party)
    {«over» : Slice Usize} (ho : nats «over».val = placesOf H.l.task (s.sort (· ≤ ·))) {values : Slice F} (hg : Goods L values.val)
    (hc : values.val.length ≤ 2 ^ 21) :
    channel.Channel.pad (X := X.ext) I ch label number «over» values ⦃ r => r.val.length = values.val.length ∧ Goods L r.val ∧
      ∀ i < values.val.length, (r.val.map L.val).getD i 0 = (values.val.map L.val).getD i 0 + half b (padOver H.l.party s H.own.streams u i) ⦄ := by
  have sd := h.group.sound
  let lo (j : Party G) := if H.l.party < j then H.l.party else j
  let hi (j : Party G) := if H.l.party < j then j else H.l.party
  have old (j) (hj : j ∈ s.erase H.l.party) : j ∈ s := mem_of_mem_erase hj
  have all (j) (hj : j ∈ s) : j ∈ partyList H.l.task := hs.good.2 ((mem_sort _).2 hj)
  have fin (str : Party G → MoulinHelped.Stream) (e : ∀ j ∈ s.erase H.l.party, ∀ n < 2 ^ 21,
      half b (nth (H.arcAt X j (lo j) (hi j) u) n) = ((str j).draw (modulus b) n : ZMod (modulus b))) {r : Slice F}
      (hr : Plus L values r fun i => ∑ j ∈ s.erase H.l.party, (if H.l.party < j then 1 else -1) * ((str j).draw (modulus b) i : ZMod (modulus b))) :
      Plus L values r fun i => half b (padOver H.l.party s H.own.streams u i) := by
    refine ⟨hr.1, hr.2.1, fun i hv => (hr.2.2 i hv).trans (congrArg _ ?_)⟩
    dsimp only
    rw [padOver, if_pos hm, Finset.sum_apply, map_sum]
    refine sum_congr rfl fun j hj => ?_
    have n := hN j ((sd.nodup.mem_erase_iff).2 ⟨ne_of_mem_erase hj, all j (old j hj)⟩)
    rw [← e j hj i (by omega)]
    by_cases c : H.l.party < j
    · simp only [lo, hi, if_pos c, one_mul, funext fun k => (n k).1]
    · simp only [lo, hi, if_neg c, Pi.neg_apply, map_neg, neg_mul, one_mul, funext fun k => (n k).2]
  have run {w : String} (hw : Labels label w) (hu : u ≠ .online) (hn : number.val < 32)
      (e : ∀ x y : Fin (2 ^ 16), StreamId.input (u, b, x, y) = some (w, [le 2 x, le 2 y] ++ [le 2 number.val])) :
      channel.Channel.pad (X := X.ext) I ch label number «over» values ⦃ r => Plus L values r fun i => half b (padOver H.l.party s H.own.streams u i) ⦄ := by
    rw [if_neg hu] at hk
    obtain ⟨rfl, hk⟩ := hk
    have nl : ¬ (show Slice U8 from label).val = [] := fun c => by
      have := congrArg List.length (show hash.spelled label = _ from hw)
      simp [hash.spelled, c, text] at this
    simp only [channel.Channel.pad, core.str.Str.is_empty, nl, decide_false, bind_tc_ok, Std.lift, Bool.false_eq_true, if_false]
    refine spec_mono (h.padded_spec (L := L) hr hs hm (fun j => X.gOf w (H.runs j ::
      [le 2 (H.l.task.number (lo j)), le 2 (H.l.task.number (hi j))] ++ [le 2 number.val])) (fun j hj p ep => ?_) ho hg hc) fun r => fin _ fun j hj n hn => ?_
    · unfold channel.Channel.pad_stream
      refine h.low_high hr (hs.lt sd hm (old j hj)) ep _ _ fun a c ea ec => ?_
      step as ⟨z, hz⟩
      rw [if_pos (by simpa using hz)]
      simp only [Std.lift, bind_tc_ok]
      have o : otherOf H (lo j, hi j) = j := by
        by_cases c : H.l.party < j <;> simp [otherOf, lo, hi, c, ne_of_mem_erase hj]
      refine spec_mono (h.stream_spec hr hw (i := lo j) (j := hi j) ⟨by by_cases c : H.l.party < j <;> simp [lo, hi, c], o.symm ▸ hk j hj⟩ ea ec _ _) fun r e => ?_
      have v : (UScalar.cast .U16 number).val = number.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
      have := u16_to_le (UScalar.cast .U16 number)
      rw [v] at this
      rw [o, if_pos (show (Std.Array.empty U8).to_slice.val = [] from rfl)] at e
      simpa [this] using e
    · rw [arc_run hu (hk j hj) (e _ _) hn, fin16 (sd.number_le _).2, fin16 (sd.number_le _).2]
      rfl
  cases hu with
  | opening a c => exact run a (by simp) c fun x y => by simp [StreamId.input, Nat.mod_eq_of_lt c]
  | rounding a c => exact run a (by simp) (by omega) fun x y => by rw [c]; rfl
  | field a c => exact run a (by simp) (by omega) fun x y => by rw [c]; rfl
  | late a _ =>
    rw [if_pos rfl] at hk
    obtain ⟨rfl, hz, hK⟩ := hk
    simp only [channel.Channel.pad, core.str.Str.is_empty, a, decide_true, bind_tc_ok, Std.lift, if_true]
    refine spec_mono (h.padded_spec (L := L) hr hs hm (fun j => X.prfOf (H.keys j) "pad"
      [H.l.sid, H.l.task.part (lo j), H.l.task.part (hi j), le 8 (modulus b)]) (fun j hj p ep => ?_) ho hg hc) fun r => fin _ fun j _ n hn => arc_late _ _ _ hn
    unfold channel.Channel.pad_stream
    refine h.low_high hr (hs.lt sd hm (old j hj)) ep _ _ fun a c ea ec => ?_
    step as ⟨z, hz'⟩
    rw [if_neg (by rw [hz']; simp [← List.length_eq_zero_iff])]
    have m1 : lo j ∈ partyList H.l.task := by by_cases c : H.l.party < j <;> simp [lo, c, h.member, all j (old j hj)]
    have m2 : hi j ∈ partyList H.l.task := by by_cases c : H.l.party < j <;> simp [hi, c, h.member, all j (old j hj)]
    refine spec_bind (h.group.part_spec m1 ea) fun x1 e1 => spec_bind (h.group.part_spec m2 ec) fun x2 e2 => ?_
    refine spec_bind (h.pair_key_spec (all j (old j hj)) (ne_of_mem_erase hj) (hK j (all j (old j hj)) (ne_of_mem_erase hj)) ep) fun k ek => ?_
    refine modulus_bytes S _ _ fun y ey => ?_
    simp only [Std.lift, bind_tc_ok]
    refine spec_mono (X.prf_spec k label_pad _) fun r e => ?_
    simpa [parts, ek, e1, e2, ey, h.session hz] using e
/-- The same on values that the list holds. -/
theorem ChannelIs.pad_holds_at (h : ChannelIs role early skew ch H) (hr : role ≠ .follower) {u : Use} (hN : H.NamedAt X u) (S : Side L b) {label : Str}
    {number : Usize} (hu : PadOf label number.val b u) {s : Finset (Party G)} (hs : OneSide H.l.task s) (hm : H.l.party ∈ s)
    (hk : if u = .online then role = .live ∧ H.l.n ≠ 0 ∧ H.Keyed else early ∧ ∀ j ∈ s.erase H.l.party, j ∈ H.l.task.partners H.l.party)
    {«over» : Slice Usize} (ho : nats «over».val = placesOf H.l.task (s.sort (· ≤ ·))) {values : Slice F} {n : ℕ} {z : Vals}
    (hv : HoldsIn L b values.val n z) (hc : n ≤ 2 ^ 21) :
    channel.Channel.pad (X := X.ext) I ch label number «over» values ⦃ r => HoldsIn L b r.val n (z + padOver H.l.party s H.own.streams u) ⦄ := by
  obtain ⟨g, e⟩ := holdsIn_iff.1 hv
  have l := hv.length
  refine spec_mono (h.pad_side hr hN S hu hs hm hk ho g (l ▸ hc)) fun r ⟨r1, r2, r3⟩ => holdsIn_iff.2 ⟨r2, List.ext_getElem (by simp [r1, l]) fun i h1 h2 => ?_⟩
  have hi : i < n := by simpa using h2
  have := r3 i (l ▸ hi)
  rw [e, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ (by simpa using hi)] at this
  simpa using this
theorem ChannelIs.pad_holds_side (h : ChannelIs role early skew ch H) (hr : role ≠ .follower) (hN : H.Named X) (S : Side L b) {label : Str}
    {number : Usize} {u : Use} (hu : PadOf label number.val b u) {s : Finset (Party G)} (hs : OneSide H.l.task s) (hm : H.l.party ∈ s)
    (hk : if u = .online then role = .live ∧ H.l.n ≠ 0 ∧ H.Keyed else early ∧ ∀ j ∈ s.erase H.l.party, j ∈ H.l.task.partners H.l.party)
    {«over» : Slice Usize} (ho : nats «over».val = placesOf H.l.task (s.sort (· ≤ ·))) {values : Slice F} {n : ℕ} {z : Vals}
    (hv : HoldsIn L b values.val n z) (hc : n ≤ 2 ^ 21) :
    channel.Channel.pad (X := X.ext) I ch label number «over» values ⦃ r => HoldsIn L b r.val n (z + padOver H.l.party s H.own.streams u) ⦄ :=
  h.pad_holds_at hr (hN.at u) S hu hs hm hk ho hv hc
theorem ChannelIs.pad_spec (h : ChannelIs role early skew ch H) (hr : role ≠ .follower) (hN : H.Named X) (S : Side L b) {label : Str}
    {number : Usize} {u : Use} (hu : PadOf label number.val b u) {s : Finset (Party G)} (hs : s ⊆ H.l.task.parties) (hm : H.l.party ∈ s)
    (hk : if u = .online then role = .live ∧ H.l.n ≠ 0 ∧ H.Keyed else early ∧ ∀ j ∈ s.erase H.l.party, j ∈ H.l.task.partners H.l.party)
    {«over» : Slice Usize} (ho : nats «over».val = placesOf H.l.task (s.sort (· ≤ ·))) {values : Slice F} (hg : Goods L values.val)
    (hc : values.val.length ≤ 2 ^ 21) :
    channel.Channel.pad (X := X.ext) I ch label number «over» values ⦃ r => r.val.length = values.val.length ∧ Goods L r.val ∧
      ∀ i < values.val.length, (r.val.map L.val).getD i 0 = (values.val.map L.val).getD i 0 + half b (padOver H.l.party s H.own.streams u i) ⦄ :=
  h.pad_side hr (hN.at u) S hu (.inl hs) hm hk ho hg hc
theorem ChannelIs.pad_holds (h : ChannelIs role early skew ch H) (hr : role ≠ .follower) (hN : H.Named X) (S : Side L b) {label : Str}
    {number : Usize} {u : Use} (hu : PadOf label number.val b u) {s : Finset (Party G)} (hs : s ⊆ H.l.task.parties) (hm : H.l.party ∈ s)
    (hk : if u = .online then role = .live ∧ H.l.n ≠ 0 ∧ H.Keyed else early ∧ ∀ j ∈ s.erase H.l.party, j ∈ H.l.task.partners H.l.party)
    {«over» : Slice Usize} (ho : nats «over».val = placesOf H.l.task (s.sort (· ≤ ·))) {values : Slice F} {n : ℕ} {z : Vals}
    (hv : HoldsIn L b values.val n z) (hc : n ≤ 2 ^ 21) :
    channel.Channel.pad (X := X.ext) I ch label number «over» values ⦃ r => HoldsIn L b r.val n (z + padOver H.l.party s H.own.streams u) ⦄ :=
  h.pad_holds_side hr hN S hu (.inl hs) hm hk ho hv hc
/-- mask on the context y adds the pad among the parties s. -/
theorem ChannelIs.mask_holds (h : ChannelIs .live early skew ch H) (hK : H.Keyed) (S : Side L b) {s : Finset (Party G)} (hs : s ⊆ H.l.task.parties)
    (hm : H.l.party ∈ s) {cx : Array U8 64#usize} {y : Bytes} (hy : bytes cx.val = y)
    {«over» : Slice Usize} (ho : nats «over».val = placesOf H.l.task (s.sort (· ≤ ·))) {values : Slice F} {n : ℕ} {z : Vals}
    (hv : HoldsIn L b values.val n z) (hc : n ≤ 2 ^ 21) :
    channel.Channel.mask (X := X.ext) I ch suite.PAD cx «over» values ⦃ r => HoldsIn L b r.val n (z + H.padsOnAt X s y) ⦄ := by
  obtain ⟨g, e⟩ := holdsIn_iff.1 hv
  have l := hv.length; have sd := h.group.sound
  replace hs : OneSide H.l.task s := .inl hs
  have all (j) (hj : j ∈ s.erase H.l.party) : j ∈ partyList H.l.task := hs.good.2 ((mem_sort _).2 (mem_of_mem_erase hj))
  simp only [channel.Channel.mask, Std.lift, bind_tc_ok]
  refine spec_mono (h.padded_spec (L := L) (by simp) hs hm (fun j => X.prfOf (H.keys j) "pad" (y ::
    (if H.l.party < j then [H.l.party, j] else [j, H.l.party]).map H.l.task.part ++ [le 8 (modulus b)])) (fun j hj p ep => ?_) ho g (l ▸ hc))
    fun r ⟨r1, r2, r3⟩ => holdsIn_iff.2 ⟨r2, List.ext_getElem (by simp [r1, l]) fun i h1 h2 => ?_⟩
  · unfold channel.Channel.pad_stream
    refine h.low_high (by simp) (hs.lt sd hm (mem_of_mem_erase hj)) ep _ _ fun a c ea ec => ?_
    step as ⟨q, hq⟩
    rw [if_neg (by rw [hq]; simp)]
    refine spec_bind (h.group.part_spec (by split; exacts [h.member, all j hj]) ea) fun x1 e1 =>
      spec_bind (h.group.part_spec (by split; exacts [all j hj, h.member]) ec) fun x2 e2 => ?_
    refine spec_bind (h.pair_key_spec (all j hj) (ne_of_mem_erase hj) (hK j (all j hj) (ne_of_mem_erase hj)) ep) fun k ek => ?_
    refine modulus_bytes S _ _ fun z ey => ?_
    simp only [Std.lift, bind_tc_ok]
    refine spec_mono (X.prf_spec k label_pad _) fun r e => ?_
    by_cases c : H.l.party < j <;> simpa [parts, ek, e1, e2, ey, hy, c] using e
  · have hi : i < n := by simpa using h2
    have := r3 i (l ▸ hi)
    rw [e, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ (by simpa using hi)] at this
    have pad : half b (H.padsOnAt X s y i) = ∑ j ∈ s.erase H.l.party, (if H.l.party < j then 1 else -1) * ((X.prfOf (H.keys j) "pad" (y ::
        (if H.l.party < j then [H.l.party, j] else [j, H.l.party]).map H.l.task.part ++ [le 8 (modulus b)])).draw (modulus b) i : ZMod (modulus b)) := by
      rw [Here.padsOnAt, List.filter_eq_self.2 fun _ _ => decide_eq_true hm, ← List.sum_toFinset _ (sort_nodup _ _), sort_toFinset, Finset.sum_apply, map_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [nth, dif_pos (show i < 2 ^ 21 by omega), drawnOf, map_mul, apply_ite (half b), map_one, map_neg]
      cases b <;> rfl
    rw [this, List.getElem_map, List.getElem_map, List.getElem_range, Pi.add_apply, map_add, pad]
end Refine.Helped
