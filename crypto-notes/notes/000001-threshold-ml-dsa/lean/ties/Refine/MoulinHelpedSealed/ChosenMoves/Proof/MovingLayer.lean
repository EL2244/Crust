import Refine.MoulinHelpedSealed.ChosenMoves.Proof.MoveDefs
import Refine.MoulinHelpedSealed.Keys.Proof.MakingBase
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.MovingWrap
/-! # Resharing: the layer among parties that sit by place -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed unframe total Mark)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs Here ChannelIs placeOf blockAt partyList CommitteeIs taskParts TaskIs greeted keyIn SharedIs keyHashAt)
open Refine.Helped.ShutKey (keyAfter greeting)
open Refine.Helped.ShutMove (InnerAt Shown listedKey MoveClaim)
open Refine.Helped.Shut (bareCh)
open Refine.Helped.Reshare (Pos kept summing afterSum afterGreet moved storing' afterStore)
open Refine.MoulinHelpedSealed.Keys (pointsOf)
open Refine.HelpedLayer (Waits Tested Wrapped Cuts digest closedBytes Leaves Octets first Reading)
open Aeneas.Std.WP
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α : Type}

/-- The channel is that of party i among the old parties and then the new ones, by place, under its pair keys. -/
structure Sits (ch : channel.Channel) (olds news : List (Party G)) (i : Party G) (keys : Party G → Dig) : Prop where
  (apart : (olds ++ news).Nodup) (few : (olds ++ news).length ≤ 256) (old : nats ch.group.old.val = olds.map G.point)
  (new : ch.group.new.val = news.length ∧ nats ch.group.joining.val = news.map G.point) (me : (olds ++ news)[ch.me.val]? = some i)
  keys : bytes (show Octets from ch.pair_keys).val = (olds ++ news).flatMap fun j => List.ofFn (keys j)
section
variable (X : Tables) (num : Party G → Bytes) (keys : Party G → Dig) (i : Party G)
def markOf (v : Dig) (a c j : Party G) : Mark := first 48 (X.prfOf (List.ofFn (keys j)) "view tag" [num a, num c, List.ofFn v])
def dueOf (l : List (Party G)) (v : Dig) : Mark := total (l.map fun j => markOf X num keys v j i j)
/-- The sealed form of m among the peers l on the hash v. -/
def closing (l : List (Party G)) (v : Dig) (last : Bool) (m : Bytes) : Bytes :=
  l.flatMap (fun j => List.ofFn (markOf X num keys v i j j)) ++
    (if last then l.flatMap fun j => List.ofFn (first 64 (X.gOf "sealed tag hash" [List.ofFn v, num j, num i, List.ofFn (markOf X num keys v j i j)])) else []) ++
    Sealed.OnBytes.under (X.gOf "view stream" [List.ofFn (dueOf X num keys i l v), List.ofFn v, num i]) (List.replicate 48 0 ++ m)
variable {X num keys i}
theorem dueOf_congr {keys' : Party G → Dig} {l v} (h : ∀ j ∈ l, keys j = keys' j) : dueOf X num keys i l v = dueOf X num keys' i l v :=
  congrArg total (List.map_congr_left fun j m => by rw [markOf, markOf, h j m])
theorem closing_congr {keys' : Party G → Dig} {l v last m} (h : ∀ j ∈ l, keys j = keys' j) : closing X num keys i l v last m = closing X num keys' i l v last m := by
  have mk (a c j) (u : j ∈ l) : markOf X num keys v a c j = markOf X num keys' v a c j := by rw [markOf, markOf, h j u]
  rw [closing, closing, dueOf_congr h]
  congr 2
  · exact List.flatMap_congr fun j u => by rw [mk _ _ j u]
  · exact if_congr Iff.rfl (List.flatMap_congr fun j u => by rw [mk _ _ j u]) rfl
end
/-- The reply passes the outer tests among the parties L. -/
structure Pass (X : Tables) (L : List (Party G)) (i : Party G) (due : Option Mark) (y inner : Bytes) (l : List Dig) : Prop where
  (whole : y = inner ++ due.elim [] List.ofFn ++ l.flatMap List.ofFn) (count : l.length = L.length)
  own : l.getD (L.idxOf i) 0 = first 64 (X.gOf "private" [(unframe inner).2 ++ due.elim [] List.ofFn])
/-- The message m leaves as out. -/
def Parts (X : Tables) (num : Party G → Bytes) (keys : Party G → Dig) (i : Party G) (ch : channel.Channel) (olds news : List (Party G)) (last : Bool)
    (m out : Bytes) (y y' : sealed.party.Layer) : Prop :=
  let l := (if ch.group.kind = .Reshare ∧ 7 ≤ ch.round.val then news else olds ++ news).filter (· ≠ i)
  if 3 ≤ ch.round.val then out = closing X num keys i l (digest ch.view) last m ∧ Waits y' (some (dueOf X num keys i l (digest ch.view))) else out = m ∧ y' = y

/-! ## The places as parties -/
def places (G : Setup) (L : List (Party G)) : Setup := { G with n := L.length, corrupt := ∅, committee := fun _ => 0, point := fun p => G.point (L.get p) }
section
variable (olds news : List (Party G))
abbrev allAt : List (Party (places G (olds ++ news))) := List.finRange (olds ++ news).length
abbrev oldAt := (allAt olds news).take olds.length
abbrev newAt := (allAt olds news).drop olds.length
def partyAt (p : Party (places G (olds ++ news))) : Party G := (olds ++ news).get p
def readAt (X : Tables) (own : Bytes) : Reading (places G (olds ++ news)) :=
  ⟨X, [], fun _ => [], fun p => G.point (partyAt olds news p) + if p.val < olds.length then 0 else 128, fun _ => [], fun _ _ => own, allAt olds news,
    fun x => x.law.support_nonempty.some⟩
variable {olds news}
theorem len_at : (allAt olds news).length = (olds ++ news).length := List.length_finRange
theorem val_at (k) (h : k < (allAt olds news).length) : ((allAt olds news)[k]).val = k := congrArg Fin.val (List.getElem_finRange (n := (olds ++ news).length) h)
theorem all_at : (allAt olds news).map (partyAt olds news) = olds ++ news :=
  List.ext_getElem (by rw [List.length_map, len_at]) fun k a b => by
    rw [List.getElem_map]; exact congrArg (olds ++ news).get (Fin.ext (val_at k _) : _ = (⟨k, b⟩ : Fin (olds ++ news).length))
theorem rows_at {l : List Dig} (h : l.length = (olds ++ news).length) : ((allAt olds news).flatMap fun q => List.ofFn (l.getD q.val 0)) = l.flatMap List.ofFn := by
  have : l = (allAt olds news).map fun q => l.getD q.val 0 :=
    List.ext_getElem (by rw [List.length_map, len_at, h]) fun k a b => by rw [List.getElem_map, val_at, List.getD_eq_getElem _ _ a]
  conv_rhs => rw [this, List.flatMap_map]
theorem old_at : (oldAt olds news).map (partyAt olds news) = olds := by rw [List.map_take, all_at, List.take_left]
theorem new_at : (newAt olds news).map (partyAt olds news) = news := by rw [List.map_drop, all_at, List.drop_left]
theorem both_at : oldAt olds news ++ newAt olds news = allAt olds news := List.take_append_drop ..
theorem rising_at : (allAt olds news).Pairwise (· < ·) := List.pairwise_lt_finRange _
theorem at_inj (h : (olds ++ news).Nodup) : Injective (partyAt olds news) := List.nodup_iff_injective_get.1 h
variable {ch : channel.Channel} {i : Party G} {keys : Party G → Dig} {X : Tables} {own : Bytes}
theorem Sits.seated (h : Sits ch olds news i keys) {p} (hp : partyAt olds news p = i) :
    HelpedLayer.Seated (readAt olds news X own) ch (oldAt olds news) (newAt olds news) p fun q => keys (partyAt olds news q) := by
  refine ⟨both_at ▸ rising_at, by rw [both_at, len_at]; exact h.few, ?_, ⟨h.new.1.trans (by rw [List.length_drop, len_at]; simp), ?_⟩, ⟨fun j m => ?_, fun j m => ?_⟩, ?_, ?_⟩
  · rw [h.old]; conv_lhs => rw [← old_at (olds := olds) (news := news), List.map_map]
    rfl
  · rw [h.new.2]; conv_lhs => rw [← new_at (olds := olds) (news := news), List.map_map]
    rfl
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem m
    rw [List.length_take] at hk
    show _ + (if _ then 0 else 128) = _
    rw [if_pos (by rw [List.getElem_take, val_at]; omega)]; rfl
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem m
    show _ + (if _ then 0 else 128) = _
    rw [if_neg (by rw [List.getElem_drop, val_at]; omega)]; rfl
  · obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 h.me
    rw [both_at, List.getElem?_eq_getElem (len_at ▸ lt)]
    exact congrArg some (at_inj h.apart (((congrArg (olds ++ news).get (Fin.ext (val_at _ _) : _ = (⟨_, lt⟩ : Fin (olds ++ news).length))).trans e).trans hp.symm))
  · rw [both_at, h.keys]; conv_lhs => rw [← all_at (olds := olds) (news := news), List.flatMap_map]
theorem others_at (h : (olds ++ news).Nodup) {l : List (Party (places G (olds ++ news)))} (r : l.Pairwise (· < ·)) {p} (hp : partyAt olds news p = i) :
    (HelpedLayer.others l.toFinset p).map (partyAt olds news) = (l.map (partyAt olds news)).filter (· ≠ i) := by
  have : HelpedLayer.others l.toFinset p = l.filter (· ≠ p) := by
    rw [HelpedLayer.others, ← HelpedLayer.sort_rising (r.filter _)]; congr 1; ext x; simp [and_comm]
  rw [this, List.filter_map]
  congr 1
  exact List.filter_congr fun x _ => by rw [← hp]; simp [(at_inj h).eq_iff]
variable {num : Party G → Bytes} (hn : ∀ q, (readAt olds news X own).num q = num (partyAt olds news q))
include hn
theorem leaves_at (h : (olds ++ news).Nodup) {p hedge last m out y y'} (hp : partyAt olds news p = i)
    (v : Leaves (readAt olds news X own) p (fun q => keys (partyAt olds news q)) hedge ch (oldAt olds news) (newAt olds news) last m out y y') :
    Parts X num keys i ch olds news last m out y y' := by
  unfold Parts
  unfold HelpedLayer.Leaves at v
  dsimp only
  split
  swap; · next c => rwa [if_neg c] at v
  next c =>
  rw [if_pos c] at v
  obtain ⟨e, w, -⟩ := v
  obtain ⟨l, r, el, es⟩ : ∃ l : List (Party (places G (olds ++ news))), l.Pairwise (· < ·) ∧ HelpedLayer.tagging ch (oldAt olds news) (newAt olds news) = l.toFinset ∧
      l.map (partyAt olds news) = if ch.group.kind = .Reshare ∧ 7 ≤ ch.round.val then news else olds ++ news := by
    unfold HelpedLayer.tagging; split
    exacts [⟨_, rising_at.sublist (List.drop_sublist ..), rfl, new_at⟩, ⟨_, both_at ▸ rising_at, rfl, by rw [both_at, all_at]⟩]
  rw [← es, ← others_at h r hp]
  rw [el] at e w
  have mk (a c j) : (readAt olds news X own).point (.keyed (keys (partyAt olds news j)) (.mark .view a c (digest ch.view))) =
      markOf X num keys (digest ch.view) (partyAt olds news a) (partyAt olds news c) (partyAt olds news j) := by rw [markOf, ← hn, ← hn]; rfl
  have du : (readAt olds news X own).due p (fun q => keys (partyAt olds news q)) (digest ch.view) l.toFinset =
      dueOf X num keys i ((HelpedLayer.others l.toFinset p).map (partyAt olds news)) (digest ch.view) := by
    rw [dueOf, List.map_map, ← hp]; exact congrArg total (List.map_congr_left fun j _ => mk ..)
  refine ⟨?_, du ▸ w⟩
  rw [e, HelpedLayer.asks_close, closedBytes, closing, ← du]
  dsimp only
  rw [List.flatMap_map, List.flatMap_map, ← hp]
  congr 1
  · congr 1
    · exact List.flatMap_congr fun j _ => congrArg List.ofFn (mk ..)
    · cases last
      · rfl
      · simp only [if_true, List.flatMap_map]
        refine List.flatMap_congr fun j _ => congrArg List.ofFn ?_
        rw [mk, ← hn, ← hn]; rfl
  · rw [← hn]
    exact congrArg (HelpedLayer.under · _) (Fixed.nth_self _)
omit hn in
theorem tested_pass {p hedge due y inner l} (hp : partyAt olds news p = i) (h : (olds ++ news).Nodup) (t : Pass X (olds ++ news) i due y inner l) :
    Tested (readAt olds news X (unframe inner).2) p (fun q => keys (partyAt olds news q)) hedge due y (.inr (inner, l.flatMap List.ofFn)) := by
  have el := rows_at t.count
  have W : Wrapped (readAt olds news X (unframe inner).2) y inner 0 0 due fun q => l.getD q.val 0 := ⟨t.whole.trans (congrArg _ el.symm), rfl⟩
  have T := Tested.long (i := p) (keys := fun q => keys (partyAt olds news q)) (hedge := hedge) (due := due) W rfl
  have ix : (olds ++ news).idxOf i = p.val := by rw [← hp]; exact h.idxOf_getElem p.val p.2
  rw [if_neg (not_not.2 (by rw [← ix]; exact t.own)), if_neg (not_not.2 rfl)] at T
  exact el ▸ T
omit hn in
theorem tested_fail {p hedge due y} (hp : partyAt olds news p = i) (h : (olds ++ news).Nodup) (t : ∀ inner l, ¬ Pass X (olds ++ news) i due y inner l) :
    ∃ own u, Tested (readAt olds news X own) p (fun q => keys (partyAt olds news q)) hedge due y (.inl u) := by
  obtain ⟨m, hm⟩ : ∃ m, m = (due.elim [] List.ofFn).length := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (olds ++ news).length := ⟨_, rfl⟩
  by_cases c : y.length < 64 * N + m
  · exact ⟨[], _, .short (by rw [show (readAt olds news X []).listed.length = N by rw [hN]; exact len_at, ← hm]; exact c)⟩
  obtain ⟨n, hn⟩ : ∃ n, n = y.length - 64 * N - m := ⟨_, rfl⟩
  let r : List Dig := (List.range N).map (block 64 (y.drop (n + m)))
  let sum : Option Mark := due.map fun _ => block 48 ((y.drop n).take m) 0
  have ls : ((y.drop n).take m).length = m := by rw [List.length_take, List.length_drop]; omega
  have es : sum.elim [] List.ofFn = (y.drop n).take m := by
    cases due with
    | none => rw [show m = 0 from hm]; rfl
    | some z => exact ofFn_block (ls.trans (hm.trans List.length_ofFn))
  have er : r.flatMap List.ofFn = y.drop (n + m) := by
    rw [List.flatMap_map]; exact blocks_flat _ _ (by rw [List.length_drop]; omega)
  have wh : y = y.take n ++ (y.drop n).take m ++ r.flatMap List.ofFn := by
    rw [er, List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have lr : r.length = (olds ++ news).length := by simp [r, hN]
  have el := rows_at lr
  have W : Wrapped (readAt olds news X (unframe (y.take n)).2) y (y.take n) 0 0 sum fun q => r.getD q.val 0 := ⟨by rw [es]; exact wh.trans (congrArg _ el.symm), rfl⟩
  have T := Tested.long (i := p) (keys := fun q => keys (partyAt olds news q)) (hedge := hedge) (due := due) W (by simp [sum])
  have ix : (olds ++ news).idxOf i = p.val := by rw [← hp]; exact h.idxOf_getElem p.val p.2
  split_ifs at T with b1 b2
  exacts [⟨_, _, T⟩, ⟨_, _, T⟩, (t (y.take n) r ⟨by rw [← not_not.1 b2, es]; exact wh, lr, by rw [ix, ← not_not.1 b2]; exact not_not.1 b1⟩).elim]
end

variable {olds news : List (Party G)} {i : Party G} {keys : Party G → Dig} {X : Tables} {s : moulin_helped.sealed.Reshare} {due : Option Mark} {y : Bytes}
theorem Sits.place {ch} (h : Sits ch olds news i keys) : ∃ p, partyAt olds news p = i := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 h.me; exact ⟨⟨_, lt⟩, e⟩
theorem Sits.forget {x : moulin_helped.reshare.Reshare} (X : Tables) (h : Sits x.ch olds news i keys) : ∃ k, x.forget = .ok { x with ch := { x.ch with pair_keys := k } } :=
  let ⟨_, hp⟩ := h.place; HelpedLayer.forget_ok (h.seated (X := X) (own := []) hp)
/-- A reply that fails the outer tests ends both calls with an abort. -/
theorem move_refuses (hw : System.Platform.numBits = 64) (h : Sits s.inner.ch olds news i keys) (w : Waits s.layer due) (hy : y.length < 2 ^ 60)
    (t : ∀ inner l, ¬ Pass X (olds ++ news) i due y inner l) (hi : s.idle = true → due ≠ none ∧ s.inner.ch.round.val < 2 ^ 32) : letI := X.ext
    (∃ a z, s.round (slice y) = .ok (.Err a, z)) ∧ ∃ a, s.confirm (slice y) = .ok (.Err a) := by
  obtain ⟨p, hp⟩ := h.place
  obtain ⟨own, u, T⟩ := tested_fail (keys := keys) (hedge := 0) hp h.apart t
  obtain ⟨⟨z, q⟩, q'⟩ := HelpedLayer.moved_refuses (R := readAt olds news X own) (HelpedLayer.layer_claim hw) (incoming := slice y) (h.seated hp) both_at.symm w
    ((slice_bytes hy hw).symm ▸ T) hi
  exact ⟨⟨_, _, q⟩, _, q'⟩
theorem num_at {own} {num : Party G → Bytes} (no : ∀ j ∈ olds, num j = le 2 (G.point j)) (nn : ∀ j ∈ news, num j = le 2 (G.point j + 128)) (q) :
    (readAt olds news X own).num q = num (partyAt olds news q) := by
  by_cases c : q.val < olds.length
  · rw [no _ (by have lt : q.val < (olds ++ news).length := q.2; show (olds ++ news)[q.val]'lt ∈ _; rw [List.getElem_append_left c]; exact List.getElem_mem _)]
    exact congrArg (le 2) ((congrArg _ (if_pos c)).trans (Nat.add_zero _))
  · rw [nn _ (by have lt : q.val < (olds ++ news).length := q.2; show (olds ++ news)[q.val]'lt ∈ _; rw [List.getElem_append_right (by omega)]; exact List.getElem_mem _)]
    exact congrArg (le 2) (congrArg _ (if_neg c))
/-- A reply that passes goes to the inner calls, and the message leaves sealed among the places. -/
theorem move_passes (hw : System.Platform.numBits = 64) (h : Sits s.inner.ch olds news i keys) (w : Waits s.layer due) (hy : y.length < 2 ^ 60) {inner l}
    (t : Pass X (olds ++ news) i due y inner l) {num : Party G → Bytes} (no : ∀ j ∈ olds, num j = le 2 (G.point j)) (nn : ∀ j ∈ news, num j = le 2 (G.point j + 128)) :
    letI := X.ext; ∃ tail : Octets, bytes tail.val = l.flatMap List.ofFn ∧ tail.val ≠ [] ∧ bytes (slice inner).val = inner ∧
      let x : moulin_helped.reshare.Reshare := { s.inner with ch := { s.inner.ch with tail := tail } }; let z := { s.layer with due := alloc.vec.Vec.new U8 }
      s.confirm (slice y) = x.confirm (slice inner) ∧ ∀ q keys', s.idle = false → x.round (slice inner) = .ok q →
        (∀ m, (q.1 = .Ok (.Send m) ∨ ∃ u, q.1 = .Ok (.Done u m)) → 3 ≤ q.2.ch.round.val → Sits q.2.ch olds news i keys' ∧ 48 + m.val.length ≤ 2 ^ 25) →
        ∃ r, s.step (slice y) = .ok r ∧ r.2.inner = q.2 ∧ match q.1 with
          | .Err a => r.1 = .Err a
          | .Ok (.Send m) => ∃ out, r.1 = .Ok (.Send out) ∧ r.2.idle = false ∧ Parts X num keys' i q.2.ch olds news false (bytes m.val) (bytes out.val) z r.2.layer
          | .Ok (.Done u m) => ∃ out, r.1 = .Ok (if u.isNone then .Send out else .Done u out) ∧ r.2.idle = u.isNone ∧
              Parts X num keys' i q.2.ch olds news false (bytes m.val) (bytes out.val) z r.2.layer := by
  obtain ⟨p, hp⟩ := h.place
  have T := tested_pass (keys := keys) (hedge := 0) hp h.apart t
  have ln := congrArg List.length t.whole
  simp only [List.length_append] at ln
  have mx := HelpedLayer.wide_max hw
  have hb := slice_bytes hy hw
  let tail : Octets := .from (unbytes (l.flatMap List.ofFn)) (by rw [unbytes_length]; omega)
  have et : bytes tail.val = l.flatMap List.ofFn := by rw [alloc.vec.Vec.from_val, bytes_unbytes]
  have ec : bytes (slice inner).val = inner := slice_bytes (by omega) hw
  have hn := num_at (X := X) (own := (unframe inner).2) no nn
  obtain ⟨k₁, k₂⟩ := HelpedLayer.moved_passes (R := readAt olds news X (unframe inner).2) (HelpedLayer.layer_claim hw) (incoming := slice y) (cut := slice inner) (tail := tail)
    (h.seated hp) both_at.symm w (by rw [hb, et]; exact T) (bytes_injective (by rw [ec, bytes_take, hb, t.whole, List.append_assoc, List.take_left]))
  refine ⟨tail, et, fun u => ?_, ec, k₁, fun q keys' id eq ft => ?_⟩
  · have := congrArg List.length et
    rw [u, HelpedLayer.flat_length fun x : Dig => x, t.count] at this
    have lt : p.val < (olds ++ news).length := p.2
    have z : (bytes ([] : List U8)).length = 0 := rfl
    omega
  obtain ⟨r, er, e, c⟩ := spec_imp_exists (k₂ (fun q => keys' (partyAt olds news q)) q id (HelpedLayer.layer_claim hw) eq fun m u three => ⟨(ft m u three).1.seated hp, (ft m u three).2⟩)
  refine ⟨r, er, e, ?_⟩
  rcases q with ⟨(m | ⟨u, m⟩) | a, q⟩
  · obtain ⟨out, e₁, e₀, e₂⟩ := c; exact ⟨out, e₁, e₀, leaves_at hn h.apart hp e₂⟩
  · obtain ⟨out, e₁, e₀, e₂⟩ := c; exact ⟨out, e₁, e₀, leaves_at hn h.apart hp e₂⟩
  · exact c
/-- An old party that only tags moves the hash on, and its empty message leaves sealed among the places. -/
theorem move_idles (hw : System.Platform.numBits = 64) (h : Sits s.inner.ch olds news i keys) {d} (w : Waits s.layer (some d)) (hy : y.length < 2 ^ 60) {inner l}
    (t : Pass X (olds ++ news) i (some d) y inner l) {num : Party G → Bytes} (no : ∀ j ∈ olds, num j = le 2 (G.point j)) (nn : ∀ j ∈ news, num j = le 2 (G.point j + 128))
    (id : s.idle = true) (rd : 2 ≤ s.inner.ch.round.val ∧ s.inner.ch.round.val < 2 ^ 32) : letI := X.ext; let last := decide (s.inner.ch.round.val = 5)
    ∃ out c z, s.step (slice y) = .ok (.Ok (if last then .Done none out else .Send out), ⟨{ s.inner with ch := c }, z, !last⟩) ∧ Sits c olds news i keys ∧
      c.group = s.inner.ch.group ∧ c.session = s.inner.ch.session ∧ c.round.val = s.inner.ch.round.val + 1 ∧
      digest c.view = X.hashOf "view" [bytes s.inner.ch.view.val, (unframe inner).1, l.flatMap List.ofFn] ∧ Parts X num keys i c olds news last [] (bytes out.val) s.layer z := by
  obtain ⟨p, hp⟩ := h.place
  have T := tested_pass (keys := keys) (hedge := 0) hp h.apart t
  obtain ⟨out, c, z, e, a₁, a₂, a₃, a₄⟩ := HelpedLayer.moved_idles (R := readAt olds news X (unframe inner).2) (HelpedLayer.layer_claim hw) (incoming := slice y)
    (h.seated hp) both_at.symm id w rd.2 ((slice_bytes hy hw).symm ▸ T)
  refine ⟨out, c, z, e, ?_, by rw [a₁], by rw [a₁], a₂, a₃, leaves_at (hedge := 0) (num_at no nn) h.apart hp ((if_pos (by omega)).mpr a₄)⟩
  rw [a₁]; exact ⟨h.apart, h.few, h.old, h.new, h.me, h.keys⟩
end Refine.MoulinHelpedSealed.ChosenMoves
