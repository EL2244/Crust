import Refine.MoulinMajorityFull.Proof.ReplayParty
import MoulinMajority.Proof.CallFlowBlind
open MoulinMajority MoulinMajority.ByteBlame MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Again
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.ByteBlame.Road (Batch Fitted gots Same nonceAt atN Fills lockAt handedAt)
variable {G : Setup} {X : Tables} {K : Kem} {t : MoulinMajority.Task G} {h : ByteBlame.RoundLog G} {H : Here G} {i j : Party G} {parts seeds : List Bytes}
  {runs : Party G → Bytes} {n : ℕ} {e : Road.Flown G} {l : Link G} {p : PreCommit G (PrepResult G)} {log : List Point} {s : Outgoing G (PartyState G)}

def ownV (X : Tables) (t : MoulinMajority.Task G) (h : ByteBlame.RoundLog G) (j : Party G) (seeds : List Bytes) (runs : Party G → Bytes) : PartyState G :=
  ⟨fun a => (((t.partners j).map fun a => (a, arcV X t (runs a) j a, arcV X t (runs a) a j)).lookup a).getD 0, handedAt t h j,
    fun c => (seeds.zipIdx.map (ditherV X t (sidAt X h) (nuAt h) j)).getD c 0⟩
def seedIn (t : MoulinMajority.Task G) (h : ByteBlame.RoundLog G) (j : Party G) (x : Bytes) (c : ℕ) : List Bytes := [x, nonceAt h j, le 2 (t.number j), le 2 c]
def keyHashV (X : Tables) (t : MoulinMajority.Task G) (rid : Bytes) (j : Party G) (key : Party G → Bytes) (a : Party G) : Bytes :=
  (X.gOf "key" (key a :: rid :: ((bareLink t 0 j).ends a).map (le 2 ∘ t.number))).read 0 192
structure Shown (X : Tables) (log : List Point) (t : MoulinMajority.Task G) (h : ByteBlame.RoundLog G) (j : Party G) (seeds : List Bytes) (runs : Party G → Bytes) : Prop where
  (many : seeds.length = many t j) (long : ∀ x ∈ seeds, x.length = 64)
  seeds : ∀ y ∈ seeds.zipIdx, .inr (.g (label "seed") (encode (seedIn t h j y.1 y.2))) ∈ log ∧
    (X.gOf "seed" (seedIn t h j y.1 y.2)).read 0 192 = (h.octets 0 j).getD y.2 []
  keys : (t.partners j).map (keyHashV X t (sidAt X h) j runs) = h.octets 1 j
theorem octets_eq {q : ByteBlame.Parts G} (hb : Batch t) (hn : n ≤ lockAt t) (e : q.map (·.1) = t.rounds.getD n []) {x} (hx : x ∈ q)
    (u : x.1 matches .octets _) : q.octets = x.2 := by
  have c : (t.rounds.getD n []).countP (· matches .octets _) ≤ 1 := by
    have := (commit_le t).1
    have hn : n ≤ 17 := by omega
    obtain ⟨S, key, K, rfl⟩ | ⟨S, key, K, k, w, rfl⟩ := kinds hb <;> interval_cases n <;> exact Nat.le_of_ble_eq_true rfl
  rw [← e, List.countP_map] at c
  unfold Parts.octets
  erw [Linking.Keep.find_one c hx u]; rfl
theorem take_at (hn : n ≤ h.length) : (1 ≤ n → sidAt X (h.take n) = sidAt X h) ∧ (2 ≤ n → nuAt (h.take n) = nuAt h) ∧
    (3 ≤ n → auditedAt (h.take n) = auditedAt h) := by
  refine ⟨fun u => ?_, fun u => ?_, fun u => ?_⟩ <;> simp only [sidAt, nuAt, auditedAt] <;>
    rw [List.getElem?_take_of_lt (by omega)]
theorem received_take {b a x} (f : Road.Filled t j n b a x) : ∀ h : ByteBlame.RoundLog G, n ≤ h.length → handedAt t (h.take n) j b a x = handedAt t h j b a x := by
  intro h
  induction h using List.reverseRecOn with
  | nil => simp
  | append_singleton h y ih =>
    intro le
    rcases le.eq_or_lt with e | lt
    · rw [e, List.take_length]
    have le : n ≤ h.length := by simp at lt; omega
    rw [List.take_append_of_le_length le, ih le, Road.handedAt_append, Task.receives]
    unfold Road.Filled at f
    split_ifs at f ⊢ with k0 one
    · omega
    · rfl
    · have := place_mono t b (show n + 1 ≤ h.length + 1 by omega)
      exact (if_neg (by omega)).symm
variable (hG : G.Ok) (hb : Batch t) (c : Chronicle X { bareLink t 0 i with parts := parts } h l p) (hn : h.length ≤ lockAt t) (hj : j ∈ t.parties)
  (u : h[n]? = some e) (n1 : 1 ≤ n) (W : Waiting X K t parts seeds runs h j n e.1 H s)
include hG hb c hj u n1 W in
theorem body_eq : H.l.last = s.body (ownV X t h j seeds runs) := by
  obtain ⟨-, A, -⟩ := c.each hb u
  have lt := (List.getElem?_eq_some_iff.1 u).1
  have len : (h.take n).length = n := by rw [List.length_take]; omega
  obtain ⟨a1, a2, -⟩ := take_at (X := X) lt.le
  obtain ⟨k, -, -, fl, -⟩ := W.go
  have keys : ∀ a ∈ t.partners j, ∀ u ≠ Use.online, (H.own.streams a).1 u = ((ownV X t h j seeds runs).streams a).1 u ∧
      (H.own.streams a).2 u = ((ownV X t h j seeds runs).streams a).2 u := fun a ha u hu => by
    simpa only [ownV, Road.lookup_map (fun a => (arcV X t (runs a) j a, arcV X t (runs a) a j)) ha, Option.getD_some] using
      W.holds.named (by rw [← List.length_pos_iff, len]; omega) a ha u hu
  rw [W.last]
  have len' : ((h.take n).map (·.2.2.2)).length = n := by rw [List.length_map, len]
  refine Road.blind G t j _ s k _ _ hG hb hj (Road.gots_eq ▸ fl) ⟨keys, fun b a e f => ?_, fun two c _ _ => ?_⟩
  · rw [len'] at f
    exact (congrFun (congrFun (congrFun W.holds.received b) a) e).trans (received_take f h lt.le)
  · rw [len'] at two
    show H.dither c = _
    rw [W.holds.dither (by omega), A.sid, A.nu, a1 n1, a2 two]; rfl
include hG hb c hn hj u n1 W in
theorem octets_met (S : Shown X log t h j seeds runs) (au : Audited X log t h) (no : ¬ Clash X log) :
    ∀ x ∈ e.2.1 j, x.1 matches .octets _ → j ∈ x.1.senders e.1.task → x.2.flatten = entryV X H H.l.last x.1 := by
  intro x hx o se
  obtain ⟨F, A, -, s₀, k₀, fl⟩ := c.each hb u
  have lt := (List.getElem?_eq_some_iff.1 u).1
  have len : (h.take n).length = n := by rw [List.length_take]; omega
  obtain ⟨a1, -, a3⟩ := take_at (X := X) lt.le
  have fm := F.fitted.formed (A.t ▸ hj : j ∈ e.1.task.parties)
  have fs : (e.2.1 j).map (·.1) = t.rounds.getD n [] := by rw [fm.1, fields_of A.attempts, A.t, A.n, len]
  have oc := octets_eq hb (by omega) fs hx o
  have bf := before hb (n := n) (by omega) x.1 (fs ▸ List.mem_map_of_mem hx)
  have fi := fm.2 x hx
  have hn' : H.l.n = n := by rw [W.holds.n, A.n, len]
  obtain ⟨f, x⟩ := x
  cases f <;> try cases o
  rcases bf with ⟨z | z, rfl⟩ | ⟨z, rfl⟩
  · omega
  · subst z
    have r : j ∈ t.rounders := (mem_sort _).1 se
    unfold sentForm at fi
    dsimp only at fi
    rw [if_neg (not_not.2 se)] at fi
    simp only [if_false, A.n, len, A.t, Nat.reduceEqDiff] at fi
    obtain ⟨g, hg⟩ : ∃ g, h[2]? = some g := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨q1, q2⟩ := squared hG hb (Road.gots_eq ▸ fl) (g := g.2.2.2) (by simp [List.getElem?_take, hg])
    have ad : e.1.audited = g.2.2.2.audited := by rw [A.audited, a3 le_rfl, auditedAt, hg]; rfl
    have xl : x.length = (e.1.audited.sort (· ≤ ·)).length := by rw [← fi.length_eq, ad, length_sort, q1, List.length_replicate]
    simp only [entryV, hn', W.holds.audited, W.holds.seeds', List.flatMap_def]
    refine congrArg _ (List.ext_getElem (by rw [xl, List.length_map]) fun q h1 h2 => by_contra fun ne => no ?_)
    rw [List.getElem_map] at ne
    generalize hc : (e.1.audited.sort (· ≤ ·))[q]'(xl ▸ h1) = cc at ne
    have lt' : cc < seeds.length := by
      have := mem_range.1 (q2 (ad ▸ (mem_sort _).1 (hc ▸ List.getElem_mem _)))
      rw [S.many, many, if_pos r]; exact this
    obtain ⟨b1, b2⟩ := au e u j r (cc, x[q]) (by
      rw [oc]; exact List.mem_iff_getElem?.2 ⟨q, by simp [List.getElem?_zip_eq_some, ← hc, List.getElem?_eq_getElem h1]⟩)
    obtain ⟨d1, d2⟩ := S.seeds (seeds[cc], cc) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem lt'))
    rw [List.getD_eq_getElem _ _ lt'] at ne
    refine ⟨_, _, fun eq => ne ?_, .inr (.inr ⟨b1, d1, b2.trans d2.symm⟩)⟩
    have nl : (nonceAt h j).length ≤ 2 ^ 64 := by
      obtain ⟨g₀, hg₀⟩ : ∃ g, h[0]? = some g := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [nonce_length hb c hj hg₀]; decide
    have := Byte.encode_inj _ _ (Exec.HubEq.encode_short (by
      simp only [seedIn, List.forall_mem_cons, Byte.le_length, S.long _ (List.getElem_mem lt')]
      exact ⟨by decide, nl, by decide, by decide, nofun⟩) (by simp [seedIn])) eq.symm
    exact (List.cons.inj this).1.symm
  · subst z
    simp only [entryV, hn', W.holds.t', W.holds.party, W.holds.runs', W.holds.sid, A.sid, a1 le_rfl]
    rw [show x = h.octets 1 j from oc.symm.trans (by simp [RoundLog.octets, u]), ← S.keys]
    refine congrArg _ (List.map_congr_left fun a _ => ?_)
    simp only [keyHashV, Link.ends, W.holds.t', W.holds.party, bareLink]
    congr
include hG hb c hn hj u n1 W in
theorem msg_short (oct : ∀ x ∈ e.2.1 j, x.1 matches .octets _ → j ∈ x.1.senders e.1.task → x.2.flatten = entryV X H H.l.last x.1) :
    (msgV X H H.l.last).length < 2 ^ 60 := by
  obtain ⟨F, A, -⟩ := c.each hb u
  have lt := (List.getElem?_eq_some_iff.1 u).1
  have len : (h.take n).length = n := by rw [List.length_take]; omega
  have fm := F.fitted.formed (A.t ▸ hj : j ∈ e.1.task.parties)
  have hF : H.l.fields = e.1.fields := by rw [fields_of W.holds.attempts, fields_of A.attempts, W.holds.t', A.t, W.holds.n]
  have fs : (e.2.1 j).map (·.1) = t.rounds.getD n [] := by rw [fm.1, fields_of A.attempts, A.t, A.n, len]
  obtain ⟨four, nr⟩ := narrow hG hb (n := n) (by omega)
  have seats := Linking.Count.seats_le hG hb.1.1
  have k32 := Linking.Count.audits_le (t := t) (by obtain ⟨S, key, K, rfl⟩ := hb.form; exact hb.1.2.2.2.2.1.trans (by decide))
  rw [msgV_eq (W.holds.t'.trans A.t.symm) W.holds.party hF fm.1]
  refine (Linking.Count.flat_le (n := 2 ^ 50) fun x hx => ?_).trans_lt (by rw [← fs, List.length_map] at four; omega)
  split_ifs with se
  swap; · simp
  have m : x.1 ∈ t.rounds.getD n [] := fs ▸ List.mem_map_of_mem hx
  have bf := before hb (n := n) (by omega) x.1 m
  have nr := nr _ m
  have fi := fm.2 x hx
  have o := oct x hx
  obtain ⟨f, x⟩ := x
  cases f with
  | nonces => exact absurd bf (by simp only [Before]; omega)
  | ciphertexts => exact bf.elim
  | batched => exact bf.elim
  | packed m => simpa only [entryV, W.holds.t'] using packed_short ⟨hG, hb.1, bf.2.1⟩ bf.2.2 _
  | clear => cases se
  | word => cases se
  | image => cases se
  | sum => exact (Byte.pack_length ..).trans_le (nr.size.trans (show 2 ^ 37 ≤ 2 ^ 50 by decide))
  | toCoordinator => exact (Byte.pack_length ..).trans_le (nr.size.trans (show 2 ^ 37 ≤ 2 ^ 50 by decide))
  | list F => exact (Byte.pack_length F _).trans_le (nr.size.trans (show 2 ^ 37 ≤ 2 ^ 50 by decide))
  | echo =>
    refine (Byte.pack_length _ _).trans_le ?_
    simp only [Field.entry, W.holds.t']
    generalize (if t.slots = 0 then t.dealers else holders t true) = D
    split_ifs
    exacts [nr.2.size.trans (show 2 ^ 37 ≤ 2 ^ 50 by decide), (List.append_nil _).symm ▸ nr.1.size.trans (show 2 ^ 37 ≤ 2 ^ 50 by decide)]
  | deal d =>
    refine (Linking.Count.flat_le (n := 2 ^ 37) fun a _ => (Byte.pack_length ..).trans_le (W.holds.t' ▸ (thin_deal ⟨hb, bf.2⟩ d).size)).trans ?_
    have : ((Field.deal d).targets H.l.task H.l.party).length ≤ 256 := by
      refine (List.length_filter_le ..).trans ?_
      have := Linking.Count.dealers_le (t := t)
      rw [List.length_append] at seats
      rw [W.holds.t']; unfold Task.holders; split_ifs <;> simp only [Task.partyList, Task.receiverList, length_sort] at * <;> omega
    omega
  | octets =>
    rw [← o rfl se]
    unfold sentForm at fi
    dsimp only at fi
    rw [if_neg (not_not.2 se)] at fi
    have := Linking.Count.partners_le seats j
    have all {w N} (fi : List.Forall₂ Fills (.replicate N ([], w)) x) : x.flatten.length = N * w := by
      rw [List.length_flatten, List.map_congr_left (g := fun _ => w), List.map_const', List.sum_replicate, ← fi.length_eq, List.length_replicate]
      · rfl
      · exact Road.right_of_forall₂ (R := fun a b => a = (([] : Form), w) ∧ Fills a b) (List.forall₂_and_left _ _ |>.2
          ⟨fun _ m => List.eq_of_mem_replicate m, fi⟩) fun _ _ v => (v.1 ▸ v.2).bytes
    rw [List.map_const'] at fi
    rw [A.t] at fi
    split_ifs at fi <;> rw [all fi] <;> omega
end Refine.MoulinMajorityFull.Coordinator.Again
