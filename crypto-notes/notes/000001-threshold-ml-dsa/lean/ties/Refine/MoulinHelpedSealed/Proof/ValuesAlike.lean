import Refine.MoulinHelpedSealed.Proof.ValuesRuns
import Refine.MoulinHelpedSealed.Inner.Stands
import MoulinHelped.Proof.CallFlowBlind
/-! # Keys, tags, streams and dithers of the process and of the state of the tie -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
open Moulin.Engine (nth)
open MoulinHelped.Sessions (pairOf Mac)
open MoulinHelped.ByteBlame.Road.Sight (Alike KeysAlike Reads Outs reads_member)
open MoulinHelped.Linking.Step (seedCount)
open Refine.Helped (Sound afterFirst)
open Refine.Helped.Prep (keepOf loadSent difference)
variable {t : MoulinHelped.Task G} {i j : Party G}
theorem number_plain (h : t.receivers = ∅) (j : Party G) : t.number j = G.point j := by simp [Task.number, h]
theorem part_plain (h : t.receivers = ∅) (j : Party G) : t.part j = Sealed.OnBytes.part j := by simp [Task.part, Task.number, h, Sealed.OnBytes.part]
theorem list_plain (h : t.receivers = ∅) : t.receiverList = [] := by simp [Task.receiverList, h]
/-- The two ends of a pair, in the order of their numbers. -/
theorem ends_pair {l : Link G} (hG : G.Ok) (h : l.task.receivers = ∅) {ρ} (hi : l.party ∈ G.members ρ) (hj : j ∈ G.members ρ) :
    l.ends j = [(pairOf l.party j).1, (pairOf l.party j).2] := by
  unfold Link.ends pairOf
  rw [number_plain h, number_plain h]
  split_ifs with c
  · have := ((hG.2 ρ).1.lt_iff_lt hi hj).1 c; rw [min_eq_left this.le, max_eq_right this.le]
  · have : j ≤ l.party := not_lt.1 fun u => c (((hG.2 ρ).1.lt_iff_lt hi hj).2 u)
    rw [min_eq_right this, max_eq_left this]
theorem partners_eq {S key K} (e : t = .batch S key K) : partners t i = t.partners i := by
  have r : t.receiverList = [] := list_plain (e ▸ rfl)
  have nd : t.partyList.Nodup := Finset.sort_nodup ..
  have o : others t.parties i = t.partyList.erase i := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort ..) ((Finset.pairwise_sort ..).sublist List.erase_sublist)
      ((List.perm_ext_iff_of_nodup (Finset.sort_nodup ..) (nd.erase _)).2 fun j => ?_)
    rw [nd.mem_erase_iff]; simp [Task.partyList]
  unfold partners Task.partners
  rw [o, r, List.append_nil]
  split_ifs with c
  · exact List.filter_eq_self.2 fun j _ => by rcases c with c | c <;> simp [c]
  · rw [not_or, not_not] at c
    have d : t.dealers = t.partyList.take (2 * t.f + 1) := by
      subst e; obtain ⟨K, _ | k, w, T⟩ := K
      exacts [rfl, nomatch c.2]
    have sub : t.dealers.Sublist t.partyList := d ▸ List.take_sublist ..
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (((Finset.pairwise_sort ..).sublist List.erase_sublist).sublist List.filter_sublist)
      (((Finset.pairwise_sort ..).sublist sub).sublist List.erase_sublist)
      ((List.perm_ext_iff_of_nodup ((nd.erase _).filter _) ((nd.sublist sub).erase _)).2 fun j => ?_)
    simp only [List.mem_filter, nd.mem_erase_iff, (nd.sublist sub).mem_erase_iff, c.1, c.2, ne_eq, not_true, false_or, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, sub.subset h.2⟩, h.2⟩⟩
theorem places_map {β : Type} (h : t.candidates ≤ 64) (f : ℕ → β) : (places t i).map (fun c : Fin 64 => f c.val) = (List.range (seedCount t i)).map f := by
  unfold Sealed.OnBytes.places seedCount
  split_ifs
  · have : ((List.finRange 64).filter (·.1 < t.candidates)).map (·.1) = List.range t.candidates := by
      rw [show ((List.finRange 64).filter (·.1 < t.candidates)).map (·.1) = ((List.finRange 64).map (·.1)).filter (· < t.candidates) from by
        rw [List.filter_map]; rfl, List.map_coe_finRange_eq_range]
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
      rw [hm, List.range_add, List.filter_append, List.filter_eq_self.2 fun a m => by simpa using m, List.filter_eq_nil_iff.2 fun a m => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 m; simp, List.append_nil]
    rw [← this, List.map_map]; rfl
  · rfl
theorem candidates_le (h : Sound t) : t.candidates ≤ 64 := by have := h.attempts_le; have := h.audits_le; unfold Task.candidates; omega

namespace Fixed
variable {F : Fixed G V} {H : Here G} {rid : Dig}
theorem pair_in (hi : F.In F.i) (hj : F.In j) : F.In (pairOf F.i j).1 ∧ F.In (pairOf F.i j).2 := by
  unfold pairOf; rcases le_total F.i j with u | u <;> simp [u, hi, hj]
section
variable (hG : G.Ok) (hr : H.l.task.receivers = ∅) (hp : H.l.party = F.i) (hi : F.In F.i) (hj : F.In j)
include hG hr hp hi hj
theorem runKey_bytes (hs : H.l.sid = List.ofFn rid) : H.runKeyAt F.X (List.ofFn (F.key j)) j = List.ofFn (F.runKey j rid) := by
  rw [runKey, show pairOf F.i j = ((pairOf F.i j).1, (pairOf F.i j).2) from rfl, point_run (pair_in hi hj).1 (pair_in hi hj).2, ofFn_first,
    Here.runKeyAt, ends_pair hG hr (hp ▸ hi) hj, hp, hs, List.map_cons, List.map_cons, List.map_nil, part_plain hr, part_plain hr]
theorem bindKey_bytes (hs : H.l.sid = List.ofFn rid) (rk : Dig) : List.ofFn (F.point (.bindKey rk rid (pairOf F.i j))) =
    (F.X.gOf "key" ([List.ofFn rk] ++ H.l.sid :: (H.l.ends j).map fun i => le 2 (H.l.task.number i))).read 0 192 := by
  rw [show pairOf F.i j = ((pairOf F.i j).1, (pairOf F.i j).2) from rfl, point_bindKey (pair_in hi hj).1 (pair_in hi hj).2, ofFn_first,
    ends_pair hG hr (hp ▸ hi) hj, hp, hs, List.map_cons, List.map_cons, List.map_nil, number_plain hr, number_plain hr]; rfl
omit hG in
/-- The tag for party j. -/
theorem tag_to {th : Dig} {w x} (hk : H.keys j = List.ofFn (F.key j)) (hd : H.l.digest = List.ofFn th) (h : (text w ++ H.l.picks).length < 2 ^ 64)
    (h' : x.length < 2 ^ 64) : List.ofFn (F.point (.keyed (F.key j) (.echo F.i j th (.inl (text w ++ H.l.picks, x))))) = H.tagAt F.X w F.i j x := by
  rw [point_echo hi hj h h', ofFn_first, Here.tagAt, if_pos hp.symm, hk, Link.tagged, part_plain hr, part_plain hr, hd]
omit hG in
/-- The tag from party j. -/
theorem tag_from {th : Dig} {w x} (ne : j ≠ F.i) (hk : H.keys j = List.ofFn (F.key j)) (hd : H.l.digest = List.ofFn th)
    (h : (text w ++ H.l.picks).length < 2 ^ 64) (h' : x.length < 2 ^ 64) :
    List.ofFn (F.point (.keyed (F.key j) (.echo j F.i th (.inl (text w ++ H.l.picks, x))))) = H.tagAt F.X w j F.i x := by
  rw [point_echo hj hi h h', ofFn_first, Here.tagAt, if_neg (hp ▸ ne), hk, Link.tagged, part_plain hr, part_plain hr, hd]
end
/-- The pad on a context is that of the state. -/
theorem padOn_eq (hr : H.l.task.receivers = ∅) (hp : H.l.party = F.i) {s : Finset (Party G)} (hm : F.i ∈ s) (hs : ∀ j ∈ s, F.In j)
    (hk : ∀ j ∈ s, j ≠ F.i → H.keys j = List.ofFn (F.key j)) (v : Dig) : F.padOn v s = H.padsOnAt F.X s (List.ofFn v) := by
  unfold padOn Here.padsOnAt others
  dsimp only
  rw [hp, List.filter_eq_self.2 fun _ _ => decide_eq_true hm]
  refine congrArg List.sum (List.map_congr_left fun j m => funext fun n => ?_)
  obtain ⟨ne, mj⟩ := mem_erase.1 ((mem_sort _).1 m)
  have two : (if F.i < j then [F.i, j] else [j, F.i]) = [(pairOf F.i j).1, (pairOf F.i j).2] := by
    unfold pairOf; split_ifs with c
    · rw [min_eq_left c.le, max_eq_right c.le]
    · rw [min_eq_right (not_lt.1 c), max_eq_left (not_lt.1 c)]
  have pi := pair_in (hs _ hm) (hs j mj)
  rw [two, hk j mj ne, show pairOf F.i j = ((pairOf F.i j).1, (pairOf F.i j).2) from rfl, point_pad pi.1 pi.2, List.map_cons, List.map_cons, List.map_nil,
    part_plain hr, part_plain hr]
  have key (f g : Fin (2 ^ 21) → ℕ) : nth (fun k => ((f k : Moulin.Fp), (g k : Fq))) n = (((nth f n : ℕ) : Moulin.Fp), ((nth g n : ℕ) : Fq)) := by
    unfold nth; split_ifs
    exacts [rfl, Prod.ext Nat.cast_zero.symm Nat.cast_zero.symm]
  split_ifs
  · rw [one_mul]; exact key _ _
  · rw [neg_one_mul]; exact congrArg Neg.neg (key _ _)
/-- A stream that the steps read is that of the state. -/
theorem same_arc (hr : H.l.task.receivers = ∅) {a b : Party G} (ha : F.In a) (hb : F.In b) (hr' : H.runs j = List.ofFn (F.runKey j rid)) :
    MoulinHelped.ByteBlame.Road.Sight.Same H.l.task H.l.party j (F.point (.streams (F.runKey j rid) a b)) (H.arcAt F.X j a b) := fun m => by
  have at' (u n) (hu : u ≠ .online) : H.arcAt F.X j a b u n = ((F.drawnAt (F.runKey j rid) a b u false).elim 0 fun d => (d n : Moulin.Fp),
      (F.drawnAt (F.runKey j rid) a b u true).elim 0 fun d => (d n : Fq)) := by
    simp only [Here.arcAt, if_neg hu, if_pos m, Link.streamId, number_plain hr, hr', drawnAt]
    congr 1 <;> split <;> rename_i e <;> rw [e] <;> rfl
  have both (u) (hu : u ≠ .online) (h₁ : (F.drawnAt (F.runKey j rid) a b u false).isSome) (h₂ : (F.drawnAt (F.runKey j rid) a b u true).isSome) :
      F.point (.streams (F.runKey j rid) a b) u = H.arcAt F.X j a b u := funext fun n => by
    obtain ⟨x, e₁⟩ := Option.isSome_iff_exists.1 h₁; obtain ⟨y, e₂⟩ := Option.isSome_iff_exists.1 h₂
    rw [point_streams ha hb, at' u n hu, e₁, e₂]; rfl
  refine ⟨fun c => ⟨both _ nofun rfl rfl, both _ nofun rfl rfl⟩, both _ nofun rfl rfl, fun f n => ?_⟩
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (show (F.drawnAt (F.runKey j rid) a b (.opening f) false).isSome from rfl)
  rw [point_streams ha hb, at' (.opening f) n nofun, e]; rfl
theorem alike_keys (hr : H.l.task.receivers = ∅) (hp : H.l.party = F.i) (hs : ∀ j ∈ H.l.task.parties, F.In j) (hi : F.In F.i) (hn : H.Named F.X)
    (runs : ∀ j ∈ H.l.task.partners F.i, H.runs j = List.ofFn (F.runKey j rid)) : KeysAlike H.l.task F.i (F.streamsOf rid) H.own.streams := by
  intro j m
  have hj : F.In j := hs j (by have := List.mem_of_mem_erase m; rw [list_plain hr, List.append_nil] at this; simpa [Task.partyList] using this)
  have e₁ : (H.own.streams j).1 = H.arcAt F.X j F.i j := funext₂ fun u n => hp ▸ (hn j (hp ▸ m) u n).1
  have e₂ : (H.own.streams j).2 = H.arcAt F.X j j F.i := funext₂ fun u n => hp ▸ (hn j (hp ▸ m) u n).2
  rw [e₁, e₂]
  exact ⟨fun p => same_arc hr hi hj (runs j p) (hp ▸ p), fun p => same_arc hr hj hi (runs j p) (hp ▸ p)⟩
/-- The seeds of the state are those of the draw s on the hash th. -/
theorem shut_seeds (hr : H.l.task.receivers = ∅) (hp : H.l.party = F.i) (hi : F.In F.i) (hc : H.l.task.candidates ≤ 64) (s th) :
    Refine.Helped.Shut.shutSeeds F.X H (List.ofFn (F.secret s)) (List.ofFn th) = (places H.l.task F.i).map fun c => List.ofFn (F.asks (.seeds s th) c) := by
  simp only [asks_seeds, seeds_read hi]
  rw [places_map hc fun c => (F.X.prfOf (List.ofFn (F.secret s)) "sealed seed" [List.ofFn th, num F.i]).read (64 * c) 64,
    Refine.Helped.Shut.shutSeeds, hp, number_plain hr]; rfl
section
variable {seeds : Fin 64 → Dig} (hr : H.l.task.receivers = ∅) (hp : H.l.party = F.i) (hi : F.In F.i) (hc : H.l.task.candidates ≤ 64)
  (hs : H.seeds = (places H.l.task F.i).map fun c => List.ofFn (seeds c))
include hc hs in
theorem seeds_at (c : ℕ) : H.seeds[c]? = if c < seedCount H.l.task F.i then some (List.ofFn (nth seeds c)) else none := by
  have : (fun c : Fin 64 => List.ofFn (seeds c)) = fun c : Fin 64 => List.ofFn (nth seeds c) := funext fun c => by rw [nth, dif_pos c.2]
  rw [hs, this, places_map hc fun c => List.ofFn (nth seeds c), List.getElem?_map]
  split_ifs with u
  · rw [List.getElem?_range u]; rfl
  · rw [List.getElem?_eq_none (by simpa using u)]; rfl
include hr hp hi hc hs
/-- The hashes of the seeds. -/
theorem seed_hashes {nonce : Dig} (hn : H.l.nonce = List.ofFn nonce) : Refine.Helped.Shut.seedHashes F.X H =
    ((places H.l.task F.i).map fun c => F.point (.bindSeed (seeds c) nonce F.i c)).flatMap List.ofFn := by
  have e (c : Fin 64) : seeds c = nth seeds c := by rw [nth, dif_pos c.2]
  rw [List.flatMap_map, Refine.Helped.Shut.seedHashes, hs, hn, hp, number_plain hr]
  simp only [point_bindSeed hi, ofFn_first, e]
  rw [List.flatMap, List.flatMap, places_map hc fun c => List.ofFn (nth seeds c),
    places_map hc fun c => (F.X.gOf "seed" [List.ofFn (nth seeds c), List.ofFn nonce, num F.i, le 2 c]).read 0 192]
  congr 1
  refine List.ext_getElem (by simp only [List.length_map, List.length_zipIdx]) fun n _ _ => by
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, zero_add, num]
/-- The dithers after the reply to round 2, whose word is the salt. -/
theorem dith_eq {salt : Dig} (home : H.l.task.committee = G.committee F.i) (h₁ : H.l.sid = List.ofFn rid) (h₂ : H.l.ditherSalt = List.ofFn salt)
    (c : ℕ) (h : c < seedCount H.l.task F.i) :
    nth (fun c : Fin 64 => ditherAt F.i (F.point (.dither (seeds c) rid salt F.i c))) c = H.seeds[c]?.elim 0 fun s =>
      ditherOf H.l.task.roundingRow (nth fun j : Fin 8 => F.X.gOf "dither" (s :: H.l.dither c ++ [le 2 j])) := by
  have lt : c < 64 := by unfold seedCount at h; split_ifs at h <;> omega
  rw [seeds_at hc hs, if_pos h, nth, dif_pos lt, nth, dif_pos lt, point_dither hi, ditherAt, Task.roundingRow, home, Link.dither, h₁, h₂, hp, number_plain hr]
  rfl
end
end Fixed

/-! ## The steps of a batch read no more -/
theorem second_eq (t : MoulinHelped.Task G) (i : Party G) : Ev.second t i = afterFirst t i := rfl
theorem reads_second (hG : G.Ok) (ht : t.Ok) : Reads t i (Outs t i) (afterFirst t i) := (reads_member hG ht t.plan).2 {} 0
/-- The step after the deal reads nothing of its reply. -/
theorem second_send (t : MoulinHelped.Task G) (i : Party G) : ∃ s p, afterFirst t i = .send s fun _ _ => p := by
  by_cases h : t.slots ≠ 0
  · exact ⟨_, _, by unfold afterFirst Plan.party; simp only [exchange]; rw [if_pos h]; rfl⟩
  · exact ⟨_, _, by unfold afterFirst Plan.party; simp only [exchange]; rw [if_neg h]; rfl⟩
theorem second_blind {s k} (e : afterFirst t i = .send s k) (r l r' l') : k r l = k r' l' := by
  obtain ⟨s', p, e'⟩ := second_send t i
  cases e.symm.trans e'; rfl
/-- Points that agree but for the late pad. -/
def OffPad (o o' : OutputShares) : Prop := ∀ x, x ≠ .pad → o x = o' x
theorem entered_keep {H : Here G} {l : Shares G} {a : Sessions.Batch G} {κ : PrepResult G} {v : Vals} (hp : H.l.party = i) (out : Outs t i κ)
    (h : Alike t i a.own H.own) (hv : (Sessions.share l a.transcript.afterCommit.task i).getD 0 = v) :
    OffPad (Ev.entered i l a κ).own (keepOf H κ v) := fun x hx => by
  simp only [Ev.entered, keepOf, hv, hp, out _ _ h]
  by_cases e : x = .key
  · subst e; simp
  · simp [Function.update_of_ne e, Pi.single_eq_of_ne hx]
theorem OffPad.load {o o'} (h : OffPad o o') (t : MoulinHelped.Task G) : (loadSent t).body o = (loadSent t).body o' := by
  simp only [loadSent, difference, h .key nofun, h .keyMask nofun]
theorem OffPad.ready {o o'} (h : OffPad o o') {b} {H : Here G} {p} (r : Refine.Helped.Sign.Ready b H o p) : Refine.Helped.Sign.Ready b H o' p := by
  obtain ⟨pub, r⟩ := r
  have k : o .key = o' .key := h _ nofun
  refine ⟨pub, ⟨⟨r.ch, r.task, r.past, r.keyed, r.key, r.table, r.params, r.difference, k ▸ r.gram, k ▸ r.s1⟩, r.count, r.beyond, fun τ u => ?_⟩⟩
  have := r.attempts τ u
  generalize b.attempts.val[τ] = x, p.image τ = y at this
  cases this with
  | none => exact .none
  | some a =>
    have g : Refine.Helped.Gate.gateOf τ o = Refine.Helped.Gate.gateOf τ o' := by
      funext n; simp only [Refine.Helped.Gate.gateOf, h (.nonce τ) nofun, h (.cross τ) nofun]
    exact .some ⟨a.image, a.shared, g ▸ a.statistic, h (.noise τ) nofun ▸ a.coin, h (.nonce τ) nofun ▸ a.mask⟩
end Refine.MoulinHelpedSealed
