import Refine.MoulinHelpedSealed.Keys.Proof.KeyDefs
import Refine.MoulinHelpedSealed.Keys.Proof.MakingWrap
import Refine.MoulinHelpedSealed.Proof.WrapperOuter
import Refine.MoulinHelpedSealed.Proof.FormatsSize
/-! # Key generation: the committee, the seating and the outer tests -/
noncomputable section
namespace Refine.MoulinHelpedSealed.Keys
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Bid Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.Keys MoulinHelped.Sealed.OnBytes.Keys.Making
open MoulinHelped.Sealed.OnBytes.Keys.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open Refine.Helped (Here afterFirst keyIn ChannelIs placeOf blockAt partyList CommitteeIs)
open Refine.Helped.ShutKey (Place InnerAt Shown keyAfter greeting)
open Refine.Helped.Shut (bareCh)
open Refine.Helped.Key (keepAt moveSent passed after24 after28)
open MoulinHelped.Sealed.OnBytes (taggers unframe Listing Mark)
open Aeneas.Std.WP
open Refine.HelpedLayer (Waits Tested Wrapped Cuts digest closedBytes Leaves Octets)
variable {G : Setup} {α : Type}

namespace Machine
variable {M : Machine G} {b : Purse G} {a : Held G} {H : Here G} {y : Bytes}
/-- The members in a row. -/
abbrev all (M : Machine G) : List (Party G) := (G.members M.T.home).sort (· ≤ ·)
theorem piece_at (f : Party G → Bytes) {n : ℕ} (h : ∀ j, (f j).length = n) : ∀ (l : List (Party G)) (p : ℕ) (hp : p < l.length) (z : Bytes),
    ((l.flatMap f ++ z).drop (n * p)).take n = f l[p]
  | x :: l, 0, _, z => by simp [h x]
  | x :: l, p + 1, hp, z => by
    rw [List.flatMap_cons, List.append_assoc, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (h x)]
    exact piece_at f h l p (by simpa using hp) z
theorem place_point (hS : Suits M.T G M.X.K) {p} (hp : p < M.all.length) : G.point M.all[p] = p + 1 := by
  have := congrArg (·[p]?) (hS.laid.all_points M.T.home)
  simp only [List.getElem?_map] at this
  rw [List.getElem?_eq_getElem hp, List.getElem?_eq_getElem (by simpa using hp)] at this
  simpa [Nat.add_comm] using this
theorem slot_key (hS : Suits M.T G M.X.K) {p} (hp : p < M.all.length) : ((M.T.bytes M.pk).drop (4 + 1568 * p)).take 1568 = M.pk M.all[p] := by
  rw [Site.bytes, List.append_assoc, ← List.drop_drop, List.drop_left' (by simp)]
  exact piece_at M.pk (fun _ => hS.sized.key _) _ p hp _
theorem key_member (hS : Suits M.T G M.X.K) {j} (hj : j ∈ G.members M.T.home) : keyIn (M.T.bytes M.pk) j = M.pk j := by
  have m : j ∈ M.all := (mem_sort _).2 hj
  have lt := List.idxOf_lt_length_of_mem m
  have := place_point hS lt
  rw [List.getElem_idxOf] at this
  rw [Helped.keyIn, this, Nat.add_sub_cancel, slot_key hS lt, List.getElem_idxOf]
theorem formed_iff (hS : Suits M.T G M.X.K) : Formed (G.threshold M.T.home) #(G.members M.T.home) (G.f M.T.home) (M.T.bytes M.pk) ↔ (M.T.setting M.pk).Apart := by
  have e : ((List.range #(G.members M.T.home)).map fun p => ((M.T.bytes M.pk).drop (4 + 1568 * p)).take 1568) = M.all.map M.pk :=
    List.ext_getElem (by simp) fun p h h' => by rw [List.getElem_map, List.getElem_range, List.getElem_map, slot_key hS]
  have l : (M.T.bytes M.pk).length = 4 + 1568 * #(G.members M.T.home) + 96 := by
    rw [Site.bytes, List.length_append, List.length_append, MoulinHelpedSealed.length_flat _ M.pk 1568 fun _ _ => hS.sized.key _, hS.context]; simp
  have k {j} (hj : j ∈ G.members M.T.home) : (M.T.setting M.pk).key j = M.pk j := key_member hS hj
  rw [Helped.Formed, e, List.nodup_map_iff_inj_on (sort_nodup ..)]
  refine ⟨fun h i hi j hj u => h.2.2 i ((mem_sort _).2 hi) j ((mem_sort _).2 hj) (by rwa [k hi, k hj] at u),
    fun h => ⟨by simp [Site.bytes], l, fun i hi j hj u => h i ((mem_sort _).1 hi) j ((mem_sort _).1 hj) (by rwa [k ((mem_sort _).1 hi), k ((mem_sort _).1 hj)])⟩⟩
theorem claims (hS : Suits M.T G M.X.K) (R : HelpedLayer.Reading G) (i keys hedge) : HelpedLayer.PartyClaim R i keys hedge :=
  HelpedLayer.party_claim hS.wide R i keys hedge
theorem list_all (ρ : ℕ) : partyList (.keygen ρ : MoulinHelped.Task G) = (G.members ρ).sort (· ≤ ·) := by
  simp [partyList, Task.partyList, Task.receiverList, Task.receivers, Task.parties]
theorem taggers_all {t : MoulinHelped.Task G} (h : t = .keygen M.T.home) (d) : taggers t d = G.members M.T.home := by subst h; unfold taggers; split <;> rfl
theorem ofFn_blockAt {n p : ℕ} {z : Bytes} (h : n * p + n ≤ z.length) : List.ofFn (block n z p) = blockAt n p z :=
  List.ext_getElem (by simp [blockAt]; omega) fun k u v => by
    have : k < n := by simpa using u
    simp [block, blockAt, List.getElem?_eq_getElem (show n * p + k < z.length by omega)]
/-- The channel seats all members under the keys that it holds. -/
theorem seated {c : channel.Channel} {e} (ch : ChannelIs .live e 0 (bareCh c) H) (ht : H.l.task = .keygen M.T.home) (hp : H.l.party = M.i)
    {R : HelpedLayer.Reading G} (hR : R.number = G.point) {keys : Party G → Dig}
    (hk : ∀ j ∈ G.members M.T.home, blockAt 64 (M.all.idxOf j) (bytes (show Octets from c.pair_keys).val) = List.ofFn (keys j)) :
    HelpedLayer.Seated R c M.all [] M.i keys := by
  have g := ch.group; have mem := ch.member; have me := ch.me; have ln := ((if_pos rfl).mp ch.keys).1
  rw [ht] at g mem me ln; rw [list_all] at mem ln; rw [hp] at mem me
  have few := g.sound.size_le
  rw [list_all] at few
  refine ⟨by simpa using (Finset.sortedLT_sort _).pairwise, by simpa using few, g.old, ⟨g.new, g.joining.trans (by simp [Task.receiverList, Task.receivers])⟩,
    ⟨fun _ _ => by rw [hR], nofun⟩, ?_, ?_⟩
  · rw [List.append_nil, show c.me.val = M.all.idxOf M.i from me.trans (by rw [if_neg nofun, placeOf, list_all]), List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem mem),
      List.getElem_idxOf]
  · have ln' : (bytes (show Octets from c.pair_keys).val).length = 64 * M.all.length := by rw [bytes_length]; exact ln
    rw [List.append_nil, ← List.flatMap_congr fun j m => hk j ((mem_sort _).1 m), flat_places (sort_nodup ..) fun p => blockAt 64 p _]
    conv_lhs => rw [← blocks_flat _ _ ln']
    exact List.flatMap_congr fun p m => ofFn_blockAt (by have := List.mem_range.1 m; rw [ln']; omega)
/-- The keys that a channel holds. -/
def heldBy (M : Machine G) (c : channel.Channel) (j : Party G) : Dig := block 64 (bytes (show Octets from c.pair_keys).val) (M.all.idxOf j)
theorem seated_held {c : channel.Channel} {e} (ch : ChannelIs .live e 0 (bareCh c) H) (ht : H.l.task = .keygen M.T.home) (hp : H.l.party = M.i)
    {R : HelpedLayer.Reading G} (hR : R.number = G.point) : HelpedLayer.Seated R c M.all [] M.i (M.heldBy c) :=
  seated ch ht hp hR fun j m => (ofFn_blockAt (by
    have ln := ((if_pos rfl).mp ch.keys).1
    rw [ht, list_all] at ln
    have : M.all.idxOf j < ((G.members M.T.home).sort (· ≤ ·)).length := List.idxOf_lt_length_of_mem ((mem_sort (· ≤ ·)).2 m)
    rw [bytes_length, show (show Octets from c.pair_keys).val.length = _ from ln]; omega)).symm
/-- The keys as the channel lists them after the first reply. -/
def listed (M : Machine G) (b : Purse G) (κ : Ring G) (j : Party G) : Dig := if j = M.i then 0 else M.keyAt b j (κ j)
theorem seated_listed {c : channel.Channel} {e} (ch : ChannelIs .live e 0 (bareCh c) H) (ht : H.l.task = .keygen M.T.home) (s : M.Standing b a H) (d : a.proc.depth ≠ 0)
    {R : HelpedLayer.Reading G} (hR : R.number = G.point) : HelpedLayer.Seated R c M.all [] M.i (M.listed b a.ring) :=
  seated ch ht s.party hR fun j m => by
    have pl (k) : placeOf H.l.task k = M.all.idxOf k := by rw [ht, placeOf, list_all]
    unfold listed; split
    · next u => rw [u, ← pl, ← s.party]; exact (ch.own rfl (s.party ▸ s.self)).trans (by simp)
    · next u =>
      have k := (s.begun d).2.2 j m u
      rw [← k, ← pl]
      exact ((if_pos rfl).mp ch.keys).2 j (by rw [ht, list_all]; exact (mem_sort _).2 m) (s.party ▸ u) (by rw [k]; simp)
end Machine

/-- The reply is too short, or its own hash or its sum is false. -/
def Fails (F : Fixed G Unit) (a : Proc G) (y : Bytes) : Prop := let m := if a.depth ≤ 1 then 0 else 48; let n := y.length - 64 * (Fixed.row a).length - m
  y.length < 64 * (Fixed.row a).length + m ∨ ¬ y.length < 64 * (Fixed.row a).length + m ∧
    (((List.range (Fixed.row a).length).map (block 64 (y.drop (n + m)))).getD ((Fixed.row a).idxOf F.i) 0 ≠
        F.point (.hash (.part ((unframe (y.take n)).2 ++ (y.drop n).take m))) ∨
      (if m = 0 then none else some (block 48 ((y.drop n).take m) 0)) ≠ F.dueAt a)
open Fixed in
theorem outer {F : Fixed G Unit} {a : Proc G} {y : Bytes} (keys : Party G → Dig) (hy : y.length < 2 ^ 60) (me : F.i ∈ row a) :
    (∃ inner r, F.Passes a y inner r ∧ r ≠ [] ∧ Tested (F.readingFor a inner) F.i keys F.store.2.2 (F.dueAt a) y (.inr (inner, r.flatMap List.ofFn))) ∨
    Fails F a y ∧ ∃ inner u, Tested (F.readingFor a inner) F.i keys F.store.2.2 (F.dueAt a) y (.inl u) := by
  obtain ⟨m, hm⟩ : ∃ m, m = if a.depth ≤ 1 then 0 else 48 := ⟨_, rfl⟩
  unfold Fails
  rw [← hm]
  by_cases c : y.length < 64 * (row a).length + m
  · exact .inr ⟨.inl c, [], _, .short (by rw [due_length, ← hm]; exact c)⟩
  obtain ⟨n, hn⟩ : ∃ n, n = y.length - 64 * (row a).length - m := ⟨_, rfl⟩
  dsimp only
  rw [← hn]
  let r : List Dig := (List.range (row a).length).map (block 64 (y.drop (n + m)))
  let sum : Option Mark := if m = 0 then none else some (block 48 ((y.drop n).take m) 0)
  have ls : ((y.drop n).take m).length = m := by rw [List.length_take, List.length_drop]; omega
  have es : sum.elim [] List.ofFn = (y.drop n).take m := by
    by_cases z : m = 0
    · simp only [sum, if_pos z]; rw [z]; rfl
    · have : m = 48 := by rw [hm] at z ⊢; split_ifs at z ⊢ <;> omega
      simp only [sum, if_neg z]; exact ofFn_block (ls.trans this)
  have er : r.flatMap List.ofFn = y.drop (n + m) := by
    rw [List.flatMap_map]; exact blocks_flat _ _ (by rw [List.length_drop]; omega)
  have wh : y = y.take n ++ (y.drop n).take m ++ r.flatMap List.ofFn := by
    rw [er, List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have el : ((row a).flatMap fun j => List.ofFn (r.getD ((row a).idxOf j) 0)) = r.flatMap List.ofFn := by
    rw [flat_places (Finset.sort_nodup ..) fun p => List.ofFn (r.getD p 0), List.flatMap_map]
    refine List.flatMap_congr fun p hp => ?_
    rw [List.getD_eq_getElem _ _ (by simpa [r] using hp)]; simp [r]
  have W : Wrapped (F.readingFor a (y.take n)) y (y.take n) 0 0 sum fun j => r.getD ((row a).idxOf j) 0 := ⟨by rw [es]; exact el ▸ wh, rfl⟩
  have T := Tested.long (i := F.i) (keys := keys) (hedge := F.store.2.2) (due := F.dueAt a) W (by
    by_cases z : a.depth ≤ 1
    · rw [due_none.2 z]; simp only [sum, hm, if_pos z, if_true]
    · simp only [sum, hm, dueAt, if_neg z]; rfl)
  rw [read_part (by
    have : (unframe (y.take n)).2.length ≤ y.length := by simp only [unframe, List.length_drop, List.length_take]; omega
    omega), es] at T
  split_ifs at T with b1 b2
  · exact .inr ⟨.inr ⟨c, .inl b1⟩, _, _, T⟩
  · exact .inr ⟨.inr ⟨c, .inr b2⟩, _, _, T⟩
  · have e := not_not.1 b2
    refine .inl ⟨y.take n, r, ⟨by rw [← e, es]; exact wh, by simp [r], by rw [← e, es]; exact not_not.1 b1⟩, fun u => ?_, el ▸ T⟩
    have : (row a).length = 0 := by simpa [r] using congrArg List.length u
    rw [List.length_eq_zero_iff.1 this] at me; cases me

namespace Machine
variable {M : Machine G} {b : Purse G} {a : Held G} {H : Here G} {y : Bytes}
theorem eval_under (Wp : WishPart) (κ nm l) (p : Steps G α) : Hop.eval (M.asks b) (old κ p) = (M.under b κ nm l).runs p := by
  rw [old, Hop.eval_via]
  exact congrArg (Hop.eval · p) (funext fun x => (Wp G M b).2.2.1 κ nm l x)
theorem take_layer (h : a.proc.t = .keygen M.T.home) (armed x) : a.take M.i M.W armed (.layer x) = match x with
    | .reply r handed tags sum list own => if a.proc.live ∧ a.proc.waits then a.reply M.i M.W r handed tags sum list own else pure none
    | .drop => if a.proc.live ∧ (a.proc.depth = 0 ∨ a.proc.waits) then a.drop else pure none
    | _ => pure none := (if_neg (by rw [h]; nofun)).trans (by cases x <;> rfl)
/-- A key generation takes replies alone. -/
theorem takes_other (s : M.Standing b a H) (armed) {y : Feed} (h : ∀ z, y ≠ .reply z) : M.takes b armed a y = none := by
  have e : a.reads M.i M.W y = pure (.layer .pass) := (if_neg (by rw [s.task]; nofun)).trans (by cases y <;> first | exact (h _ rfl).elim | rfl)
  rw [takes, e, Hop.eval_pure, take_layer s.task]; rfl
/-- No step of a key generation erases a batch. -/
theorem never_falls (h : a.proc.t = .keygen M.T.home) (y : Feed) (w) : a.falls M.i M.W (Hop.eval (M.asks b) (a.reads M.i M.W y)) w = false := by
  unfold Seat.reads
  dsimp only
  rw [if_neg (by rw [h]; nofun), Hop.eval_pure]
  cases y <;> dsimp only <;> repeat' split
  all_goals rfl
theorem greet_bad (Fp : FurtherPart) {u x} {list : Listing G} {own} (h : list M.i ≠ (M.beneath b a).point (.hash (.part own))) :
    Hop.eval (M.asks b) (a.greet M.i M.W u x list own) = some (.nothing, { a with proc.live := false }, none) := by
  unfold Seat.greet
  rw [Hop.eval_bind]
  refine (congrArg _ (if_pos (.inl ?_))).trans rfl
  rw [show Hop.eval (M.asks b) (wish _) = M.asks b _ from rfl, (Fp G M b).1]
  exact h
theorem reply_bad (Wp : WishPart) (ht : a.proc.t = .keygen M.T.home) {r u tags sum} {list : Listing G} {own}
    (h : list M.i ≠ (M.beneath b a).point (.hash (.part own)) ∨ 2 ≤ a.proc.depth ∧ sum ≠ (M.beneath b a).dueAt a.proc) :
    Hop.eval (M.asks b) (a.reply M.i M.W r u tags sum list own) = some (.nothing, { a with proc.live := false }, none) := by
  have tg (d) : tagging a.proc.t d = taggers a.proc.t d := by rw [ht]; rfl
  unfold Seat.reply
  dsimp only
  rw [Hop.eval_bind, eval_under Wp a.ring [] []]
  by_cases c : list M.i ≠ (M.beneath b a).point (.hash (.part own))
  · exact (congrArg _ (if_pos c)).trans rfl
  obtain ⟨d, e⟩ := h.resolve_left c
  refine (congrArg _ (if_neg c)).trans ?_
  rw [if_neg (show ¬ a.proc.depth = 1 by omega), Hop.eval_bind]
  refine (congrArg _ (if_pos ?_)).trans rfl
  cases sum with
  | none => exact Bool.false_ne_true
  | some x =>
    rw [Fixed.dueAt, if_neg (by omega)] at e
    rw [Option.elim_some, eval_under Wp a.ring [] [], tg]
    show ¬ (M.beneath b a).asks (.due ..) = true
    rw [Fixed.asks_due]; simpa using e
theorem takes_fails (Wp : WishPart) (Fp : FurtherPart) (s : M.Standing b a H) (armed) (f : Fails (M.beneath b a) a.proc y) :
    M.takes b armed a (.reply y) = some (.nothing, { a with proc.live := false }, none) := by
  have tg (d) : tagging a.proc.t d = taggers a.proc.t d := by rw [s.task]; rfl
  have dr : Hop.eval (M.asks b) (a.take M.i M.W armed (.layer .drop)) = some (.nothing, { a with proc.live := false }, none) := by
    rw [take_layer s.task]
    exact (congrArg _ (if_pos ⟨s.live, (eq_or_ne _ _).imp id s.waits⟩)).trans rfl
  unfold takes Seat.reads
  dsimp only
  rw [if_neg (by rw [s.task]; nofun), Hop.eval_pure, tg]
  rcases f with c | ⟨c, bad⟩
  · rw [if_pos c]; exact dr
  rw [if_neg c]
  by_cases z : a.proc.depth = 0
  · rw [if_pos z]
    split
    swap; · exact dr
    rename_i hc
    have ev : everyone a.proc.t = taggers a.proc.t a.proc.depth := by rw [s.task, z]; exact union_empty _
    have bad' := bad.resolve_right (by rw [Fixed.due_none.2 (by omega)]; simp [z])
    refine (congrArg _ (if_pos ⟨s.live, z, by rw [s.task]; nofun, hc, by rw [ev]⟩)).trans (greet_bad Fp ?_)
    rw [if_pos (show a.proc.depth ≤ 1 by omega)] at bad' ⊢
    rwa [List.take_zero, List.append_nil] at bad'
  rw [if_neg z]
  split
  swap; · exact dr
  rw [take_layer s.task]
  refine (congrArg _ (if_pos ⟨s.live, s.waits z⟩)).trans (reply_bad Wp s.task (bad.imp id fun e => ⟨?_, e⟩))
  by_contra u
  exact e (by rw [if_pos (if_pos (by omega)), Fixed.due_none.2 (by omega)])
end Machine
end Refine.MoulinHelpedSealed.Keys
