import Refine.MoulinMajority.Join.KeepsStop
import Refine.MoulinMajority.Join.OnlineState
open MoulinMajority
/-! # The start of an online phase keeps the tie -/
noncomputable section
namespace Refine.Moulin
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Common Aeneas.Std moulin_majority
variable {G : Setup} {k : Kit G} {X : Tables} {Ready : sign.Batch → Here G → OutputShares → ReadyBatch → Prop}
  {Signs : Here G → OutputShares → ReadyBatch → sign.Signing → Stage G (Last Bool) → Prop} {M n : ℕ} {w : World G} {t : Count × List (Seen G)}
  {s : OnState G} {ch : Pick} {u : Fin 2 → Fin 64 → Fin 256}

/-- The tests of a request. -/
def Asked (H : Here G) (p : ReadyBatch) (data : Bytes) : Prop := ∃ sid ts msg, decodeParts data = some [sid, ts, msg] ∧ sid = H.l.sid ∧
  ts = counted (ts.tail.map (·.val)) ∧ ts.tail.map (·.val) ≠ [] ∧ (ts.tail.map (·.val)).Pairwise (· < ·) ∧ ∀ τ ∈ ts.tail.map (·.val), p.image τ ≠ none
theorem online_refused_here (K : Kem) (keep : OutputShares) {p : ReadyBatch} {data : Bytes} {H : Here G} (h : ¬ Asked H p data) (L : Line) :
    next X ((onlineRun K keep p data).run H).run L = .done (.error .refused) L := by
  show next X (Run.prog (onlineRun K keep p data) H) L = _
  unfold onlineRun
  rw [next_run_bind, (endsR_get (X := X) H L).2]
  dsimp only
  split
  · rename_i sid ts msg e
    rw [next_run_bind, (endsR_lift_err (X := X) (endsP_need_neg .refused L fun c => h ⟨sid, ts, msg, e, c⟩)).2]
  · rfl
theorem online_no_halt (K : Kem) (keep : OutputShares) {p : ReadyBatch} {data : Bytes} {H : Here G} (h : Asked H p data) (L L' : Line) (e : Halt) :
    next X ((onlineRun K keep p data).run H).run L ≠ .done (.error e) L' := by
  obtain ⟨sid, ts, msg, hd, c⟩ := h
  obtain ⟨Kw, hK⟩ := signingHere_head H.l.task H.l.party p (ts.tail.map (·.val)) msg
  rw [show ((onlineRun K keep p data).run H).run = Run.prog (onlineRun K keep p data) H from rfl, online_local X K keep p data H _ sid ts msg hd c,
    online_head X K keep H.l.task H.l.party p _ msg ⟨[], [], [], [], [], 0⟩ ⟨H.l.party, ⟨H.l.task, []⟩, (0, 0), [], none, none⟩ _ _ Kw hK]
  obtain ⟨m, hm⟩ := Filing.gives_message (X := X) (Here.staged { H with l := onlineLink H.l 0 (List.ofFn (X.fn (.hash (encode (label "sign" :: [H.l.digest, ts, msg]))))) ts.tail.length } .other) {}
  rw [late_send_next X K keep (serve keep) { echo := H.l.task.parties } _ pure _ _ rfl m (hm L).1]
  split <;> nofun
theorem rising_length {l : Bytes} (h : (l.map (·.val)).Pairwise (· < ·)) : (l.map (·.val)).length ≤ 256 := by
  have nd : l.Nodup := (List.Pairwise.of_map _ (fun a b (u : a.val < b.val) e => by subst e; omega) h)
  simpa using nd.length_le_card
theorem part_short {y : Bytes} (i : ℕ) : (part y i).length ≤ y.length := by
  unfold part
  rcases e : decodeParts y with _ | l
  · simp
  rcases u : l[i]? with _ | x <;> simp only [Option.getD_some, List.getD_eq_getElem?_getD, u]
  · simp
  · rw [← Byte.decode_sound _ _ e]; exact Byte.length_lt_of_mem (List.mem_of_getElem? u)
/-- The task of a ready batch is on the key of the session's share, among the holders. -/
theorem TaskTie.ready {e : Session G} {l} (h : TaskTie w s e l) (nk : ¬ Keying e.task) (k0 : l.task.slots = 0) :
    l.task.parties = World.holders e ∧ ∃ z ∈ e.base, ∃ key S K, KeyOf w s z key ∧ l.task = .batch S key K := by
  have := h.2
  revert this
  rcases e.base with _ | z
  · exact fun a => absurd (.inl a.2) nk
  rintro ⟨key, a, ⟨_, _, -, b⟩ | ⟨S, ⟨K, _ | kk, ww⟩, b, -, -, d, -⟩⟩
  · exact absurd (.inr b) nk
  · obtain b : l.task = _ := b.elim id (·.1)
    exact ⟨b ▸ d, z, rfl, key, S, _, a, b⟩
  · rcases b with b | b
    · rw [b] at k0; cases k0
    · exact ⟨b.1 ▸ d, z, rfl, key, _, _, a, b.1⟩

theorem tied_sign' (E : Env k X Ready Signs M) (T : Tied k X Ready Signs n w t s) (c request) (hn : s.1.2.2.2.attemptsSpent + min 256 (part request 1).length ≤ G.maxAttempts) :
    Kept' k X Ready Signs n w t s ch u (.sign c request) := by
  unfold Kept'
  show (if request.length < 2 ^ 60 then w.sign X c request else (none, w)).1 = _ ∧
    Tied k X Ready Signs (n + 1) (if request.length < 2 ^ 60 then w.sign X c request else (none, w)).2 _ _
  have held (h : ¬ (request.length < 2 ^ 60 ∧ ¬ t.2[c]?.any (·.dropped) ∧ (part request 2).take 1 ≠ [255])) :
      relayAt k X ch (.sign c request) t s ⟨List.ofFn u, 0⟩ = ((none, t), s, ⟨List.ofFn u, 0⟩) := by
    unfold relayAt; obtain ⟨a, b⟩ := t; simp only [relayed] at h ⊢; rw [if_neg h]; rfl
  have sent (h : request.length < 2 ^ 60 ∧ ¬ t.2[c]?.any (·.dropped) ∧ (part request 2).take 1 ≠ [255]) : relayAt k X ch (.sign c request) t s ⟨List.ofFn u, 0⟩ =
      (let g := wireAt k X ch (.sign c request) (hedged s 3).1.1 ((hedged s 3).1.2.2, (hedged s 3).2) ⟨List.ofFn u, 0⟩
       ((g.1, t.1, if g.1.isSome then t.2 ++ (t.2[c]?.map ({ · with online := true })).toList else t.2), joined g.2.1, g.2.2)) := by
    unfold relayAt; obtain ⟨a, b⟩ := t; simp only [relayed] at h ⊢; rw [if_pos h]; rfl
  by_cases short : request.length < 2 ^ 60
  swap
  · rw [if_neg short, held fun c => short c.1]; exact ⟨rfl, T.more⟩
  rw [if_pos short]
  have refused (h : ∀ l e a pool, s.1.1.links[c]? = some l → l.runBelow = .inr e → s.1.2.2.2.runs[e]? = some a → a.result = some (some pool) →
      ¬ Asked { l := l } pool request) : none = (relayAt k X ch (.sign c request) t s ⟨List.ofFn u, 0⟩).1.1 ∧ Tied k X Ready Signs (n + 1) w
        (relayAt k X ch (.sign c request) t s ⟨List.ofFn u, 0⟩).1.2 (relayAt k X ch (.sign c request) t s ⟨List.ofFn u, 0⟩).2.1 := by
    by_cases d : ¬ t.2[c]?.any (·.dropped) ∧ (part request 2).take 1 ≠ [255]
    swap
    · rw [held fun c => d c.2]; exact ⟨rfl, T.more⟩
    · rw [sent ⟨short, d⟩, wire_online_refused k X ch (hedged s 3).1.1 ((hedged s 3).1.2.2, (hedged s 3).2) _ fun l e a pool sid ts msg a1 a2 a3 a4 a5 a6 a7 a8 =>
        h l e a pool a1 a2 a3 a4 ⟨sid, ts, msg, a5, a6, a7, a8⟩]
      exact ⟨rfl, (T.hedged 3).more⟩
  unfold World.sign
  rcases he : w.sessions[c]? with _ | e
  · exact refused fun l _ _ _ h => absurd (List.getElem?_eq_some_iff.1 h).1 (by rw [T.links]; exact not_lt.2 (List.getElem?_eq_none_iff.1 he))
  have lt := (List.getElem?_eq_some_iff.1 he).1
  obtain ⟨r, hr⟩ : ∃ r, t.2[c]? = some r := ⟨_, List.getElem?_eq_getElem (T.seen ▸ lt)⟩
  obtain ⟨p1, p2, p3, p4, S⟩ := T.sessions c e r he hr
  have idle (h : r.dropped = true ∨ Unkept c s) : none = (relayAt k X ch (.sign c request) t s ⟨List.ofFn u, 0⟩).1.1 ∧ Tied k X Ready Signs (n + 1) w
        (relayAt k X ch (.sign c request) t s ⟨List.ofFn u, 0⟩).1.2 (relayAt k X ch (.sign c request) t s ⟨List.ofFn u, 0⟩).2.1 := by
    rcases h with h | h
    · rw [held fun c => c.2.1 (by simp [hr, h])]; exact ⟨rfl, T.more⟩
    · exact refused fun l i a pool a1 a2 a3 a4 => absurd ((h l i a a1 a2 a3).symm.trans a4) nofun
  have un {δ : Type} {ready : δ → Option (OutputShares × ReadyBatch)} {g} (F : Tracks X w s ready c e r g) : r.dropped = true ∨ Unkept c s := by
    cases g
    exacts [let ⟨_, _, _, _, _, U, _⟩ := F; .inr U, let ⟨_, _, _, _, _, U, _⟩ := F; .inr U, F.imp_right (·.2)]
  obtain ⟨party, task, base, stands, id⟩ := e
  unfold StandTie at S
  rcases stands with st | st | st | ⟨st, i⟩ | ⟨st, i⟩ | b | ⟨b, st⟩ | _ <;> dsimp only at S ⊢
  · obtain ⟨-, _, _, -, -, -, F⟩ := S; exact idle (un F)
  · obtain ⟨-, -, _, _, -, -, -, F⟩ := S; exact idle (un F)
  · obtain ⟨-, -, _, _, -, -, F, -⟩ := S; exact idle (un F)
  · obtain ⟨-, _, -, _, -, F, -⟩ := S; exact idle (un F)
  · obtain ⟨-, _, -, _, -, F, -⟩ := S; exact idle (un F)
  rotate_left
  · obtain ⟨-, -, _, _, _, _, -, -, F, -⟩ := S; exact idle (un F)
  · exact idle (S.imp_right (·.2))
  obtain ⟨nk, live, H, keep, p, l, R, En, Cl, hl, LT, old, n3⟩ := S
  have mshort : (part request 2).length < 2 ^ 60 := (part_short 2).trans_lt short
  have claim (H keep p) (R : Ready b H keep p) := E.online.sign b H keep p (slice request) (slice (part request 2)) (lineOf k w party 3 u) R
    ⟨rfl, rfl, nofun, rfl, nofun⟩ (by rw [← bytes_length, bytes_of_slice E.bits short]; exact short)
    (by rw [← bytes_length, bytes_of_slice E.bits mshort]; exact mshort)
  simp only [bytes_of_slice E.bits short, bytes_of_slice E.bits mshort] at claim
  obtain ⟨⟨v, b'⟩, ev, -⟩ := WP.spec_imp_exists (claim H keep p R)
  by_cases mark : (part request 2).take 1 = [255]
  · have := claim H keep p R
    rw [ev, WP.spec_ok, if_neg fun c => c.2 mark] at this
    cases this
    erw [ev, after_ok]
    show heard .Task = _ ∧ Tied k X Ready Signs (n + 1) { w with sessions := w.sessions.set c _ } _ _
    rw [set_same he, held fun c => c.2.2 mark]
    exact ⟨rfl, T.more⟩
  have val (H keep p) (R : Ready b H keep p) : Starts (Signs H keep p) (next X ((onlineRun X.K keep p request).run H).run (lineOf k w party 3 u)) v ∧
      (match v with | .Ok _ => Ready b' H keep (spent p request) | .Err _ => b' = b) := by
    have := claim H keep p R
    rw [ev, WP.spec_ok, if_pos ⟨show ((decodeParts request).getD []).getD 2 [] = part request 2 from rfl, mark⟩] at this
    cases v <;> exact this
  erw [ev, after_ok]
  obtain ⟨l₀, i, a, h1, hS, hSec, hat, ha, hseat, hkeep, htask, hkept, hok, h2, hmk, hbare, htaken, hround, k0, rid1, rid2, rid3⟩ := _root_.id En
  cases hl.symm.trans h1
  obtain ⟨st1, st2⟩ := val H keep p R
  by_cases A : Asked H p request
  swap
  · rw [online_refused_here _ _ A] at st1
    obtain ⟨ab, rfl, rfl⟩ := st1
    obtain rfl : b' = b := st2
    show heard .Task = _ ∧ Tied k X Ready Signs (n + 1) { w with sessions := w.sessions.set c _ } _ _
    rw [set_same he]
    exact refused fun l' i' a' pool a1 a2 a3 a4 ⟨sid, ts, msg, z1, z2, z3⟩ => by
      cases hl.symm.trans a1; cases hat.symm.trans a2; cases ha.symm.trans a3; cases hkept.symm.trans a4
      exact A ⟨sid, ts, msg, z1, z2.trans hS.rid, z3⟩
  have nohalt := online_no_halt (X := X) X.K keep A (lineOf k w party 3 u)
  obtain ⟨sid, ts, msg, hd, z1, z2, z3, z4, z5⟩ := A
  obtain ⟨hold, z, hz, key, S, K, kz, ht⟩ := LT.task.ready nk (hS.t ▸ k0)
  have T₁ := T.hedged 3
  have len := rising_length z4
  have hW : OnlineOk (hedged s 3) H p request (ts.tail.map (·.val)) msg := ⟨sid, ts, hd, z1, z2, rfl, z3, z4, z5, by
    rw [part, hd] at hn; simp only [List.length_map, List.length_tail, Option.getD_some, List.getD_cons_succ, List.getD_cons_zero] at len hn ⊢
    show s.1.2.2.2.attemptsSpent + _ ≤ _; split <;> omega⟩
  have tH : H.l.task = l.task := hS.t.symm
  have sH : H.l.party = party := hS.party.symm.trans LT.party
  have En₁ : EndedL (hedged s 3) c H keep (some p) :=
    ⟨l, i, a, hl, hS, ⟨hSec.sent, hSec.seeds, hSec.seedsIn, hSec.audited, hSec.keys, hSec.runs⟩, hat, ha, hseat, hkeep, htask, hkept, hok, h2, hmk,
      hbare, htaken, hround, k0, rid1, rid2, rid3⟩
  have AG := online_joined k X ch En₁ hW ⟨S, key, K, tH.trans ht⟩ (by rw [tH, sH]; exact old) (lineOf k w party 3 u).host ⟨List.ofFn u, 0⟩
    (by rw [sH]; exact host_line T party 3 0)
  obtain ⟨l₁, i₁, a₁, Kw, q1, q2, q3, -, -, -, -, state⟩ := online_state k X ch En₁ hW ⟨S, key, K, tH.trans ht⟩ (by rw [tH, sH]; exact old) ⟨List.ofFn u, 0⟩
  cases hl.symm.trans q1; cases hat.symm.trans q2; cases ha.symm.trans q3
  have FR := wire_framed k X ch T₁.well.apart T₁.well.names (.sign c request) ⟨List.ofFn u, 0⟩
  have CB := coreBare_wire k X ch T₁.well.bare (.sign c request) ⟨List.ofFn u, 0⟩
  rw [sent ⟨short, by simp [hr, live], mark⟩]
  rw [← E.kem] at AG
  change Agree k shown _ _ _ _ (next X _ (lineOf k w party 3 u)) at AG
  generalize wireAt k X ch (.sign c request) _ _ _ = g at AG state FR CB
  obtain ⟨y, g⟩ := g
  dsimp only at state; subst state
  generalize next X _ _ = o at AG st1 nohalt
  rcases o with ⟨h | _, L⟩ | ⟨m, f, L⟩
  · exact absurd rfl (nohalt L h)
  · exact st1.elim
  obtain ⟨st, mv, rfl, bm, At⟩ := st1
  obtain ⟨y1, p', rfl, J, -⟩ := AG
  dsimp only at y1; subst y1
  have ia := (List.getElem?_eq_some_iff.1 ha).1
  have fa := T.well.sound.late a (List.mem_of_getElem? ha)
  obtain ⟨S', K', pt, pA⟩ := fa.2.1 p hkept
  obtain rfl : key = p.key := by have := (ht.symm.trans (tH.symm.trans htask.symm)).trans pt; cases this; rfl
  have runs : (onlineSettled X s.1.2.2.2 i a p (ts.tail.map (·.val)) msg Kw).runs = s.1.2.2.2.runs.set i { a with result := some (some (spent p request)) } ++
      [⟨a.party, ⟨a.transcript.task, { request := (ts.tail.map (·.val), msg) } :: a.transcript.past⟩, a.own, [({ echo := a.transcript.task.parties }, {})],
        some fun r l => Kw (Tables.valueOf X.ora (digest MoulinMajority.hash (p.key.pk p.A) msg)) r l >>= onlineFin, none⟩] := by
    simp only [onlineSettled, onlineState, spent, hd, Option.getD_some, List.getD_cons_succ, List.getD_cons_zero]
    rw [List.set_append_right _ _ (by simp), List.length_set, Nat.sub_self, List.set_cons_zero]
  have opens : OpensOn (G := G) ⟨a.transcript.task, { request := (ts.tail.map (·.val), msg) } :: a.transcript.past⟩ request := ⟨_, rfl, z3, by
    rw [Cored.reply_one_cons _ _ rid3, rid1, show List.ofFn (fix 64 H.l.sid) = _ from ofFn_fix _ _ rid2, ← z1, ← z2, Byte.decode_sound _ _ hd]⟩
  refine ⟨congrArg some bm, ?_⟩
  simp only [Option.isSome_some, if_true, hr, Option.map_some, Option.toList_some]
  set e : Session G := ⟨party, task, base, .ready b, id⟩
  set w' : World G := { w.put c e (.ready b') with
    sessions := (w.put c e (.ready b')).sessions ++ [{ e with stands := .signs c st }], signed := (e, request) :: w.signed } with hw'
  have ses (j : ℕ) (x) (h : w'.sessions[j]? = some x) : j = c ∧ x = { e with stands := .ready b' } ∨ j = w.sessions.length ∧ x = { e with stands := .signs c st } ∨
      j ≠ c ∧ w.sessions[j]? = some x := by
    simp only [hw', World.put, List.getElem?_append, List.length_set] at h
    split at h
    · by_cases v : c = j
      · subst v; exact .inl ⟨rfl, set_self he h⟩
      · exact .inr (.inr ⟨Ne.symm v, (List.getElem?_set_ne v).symm.trans h⟩)
    · obtain ⟨v, rfl⟩ := List.getElem?_eq_some_iff.1 h
      exact .inr (.inl ⟨by simp at v; omega, by simp⟩)
  have at_c : w'.sessions[c]? = some { e with stands := .ready b' } := by
    simp only [hw', World.put]; rw [List.getElem?_append_left (by simpa using lt), List.getElem?_set_self lt]
  have stay (j : ℕ) (x) (v : j ≠ c) (h : w.sessions[j]? = some x) : w'.sessions[j]? = some x := by
    simp only [hw', World.put]
    rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 h).1), List.getElem?_set_ne (Ne.symm v), h]
  have old' (j : ℕ) (x) (h : w'.sessions[j]? = some x) (mk : x.stands.Making) : w.sessions[j]? = some x := by
    rcases ses j x h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, v⟩
    exacts [mk.elim, mk.elim, v]
  have g : Grown Ready (some c) w (hedged s 3) w' _ := ⟨FR.2.2, T₁.well.names, rfl, fun _ h => h, fun _ h => h, List.prefix_refl _,
    ⟨[], rfl, nofun, Nat.zero_le _⟩, fun j x bt H' keep' p' hx hs R' => by
      by_cases v : j = c
      · subst v; cases he.symm.trans hx; cases hs
        exact ⟨_, at_c, b', _, rfl, (val H' keep' p' R').2, rfl, rfl, rfl⟩
      · exact ⟨x, stay j x v hx, bt, p', hs, R', rfl, rfl, rfl⟩,
    fun x hx i' hi => by
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hx
      by_cases v : j = c
      · subst v; cases he.symm.trans hj; exact ⟨_, List.mem_of_getElem? at_c, rfl, hi⟩
      · exact ⟨x, List.mem_of_getElem? (stay j x v hj), rfl, hi⟩,
    fun x hx mk i' hi => let ⟨j, hj⟩ := List.mem_iff_getElem?.1 hx; .inl ⟨x, List.mem_of_getElem? (old' j x hj mk), rfl, hi, mk⟩⟩
  have lc : c < s.1.1.links.length := T.links ▸ lt
  have lk : (s.1.1.links ++ [onlineOpen X l s.1.2.2.2.runs.length (ts.tail.map (·.val)) msg])[c]? = some l := by
    rw [List.getElem?_append_left lc, hl]
  refine T₁.next g ⟨FR.1, FR.2.1, CB, ⟨T.well.sound.plain, fun x hx => ?_⟩, T.well.barred, T.well.wirePk, T.well.safePk⟩ T.whole T.count T.committees T.once
    (fun _ h => .inl h) (by simp [joined, hedged, hw', World.put, T.links]) (by simp [hw', World.put, T.seen]) (fun j x y hx hy => ?_)
    (fun j j' x x' hx hx' mk pp ii ne => ?_) T.lengths (fun _ h => .inl h)
    (.cons ⟨by simp [part, hd], htask.symm ▸ tH ▸ hold, opens, z, hz, _, kz, rfl, by rw [← pA]⟩ (T₁.started.imp fun _ _ h => h.grow g))
    (fun τ h => (List.mem_cons.1 h).elim (fun v => .inr (.inr ⟨_, List.mem_cons_self, v ▸ (hseat.trans sH).symm, v ▸ opens⟩)) .inl)
    (List.subset_cons_self _ _) (fun _ h => h) (fun _ h => .inl h) (T.runs.trans (Nat.le_succ _)) T.led T.rings
    (by have := T.met; show s.1.2.2.2.attemptsSpent + _ ≤ _; split <;> omega)
  · replace hx : x ∈ (onlineSettled X s.1.2.2.2 i a p (ts.tail.map (·.val)) msg Kw).runs := hx
    rw [runs] at hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact T.well.sound.late x hx
      · exact ⟨fa.1, by rintro _ ⟨⟩; exact ⟨S', K', pt, pA⟩, fa.2.2⟩
    · rw [List.mem_singleton.1 hx]
      obtain ⟨⟨n1, y, hy, n2, n3⟩, -⟩ := fa
      exact ⟨⟨nofun, y, hy, n2.trans (congrArg Broadcast.sid (Cored.reply_one_cons _ _ n1).symm), n3⟩, nofun,
        by rintro _ ⟨⟩ r l; exact Cored.pools_bind _ _ fun _ => Cored.pools_none _ _⟩
  · rcases ses j x hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨v, hx⟩
    · rw [List.getElem?_append_left (T.seen ▸ lt), hr] at hy; cases hy
      refine .inr ⟨p1, p2, p3, p4, nk, live, H, keep, _, l, st2, ⟨l, i, { a with result := some (some (spent p request)) }, lk, hS, g.framed.secrets T₁.well.names hl
        ⟨hSec.sent, hSec.seeds, hSec.seedsIn, hSec.audited, hSec.keys, hSec.runs⟩, hat, ?_, hseat, hkeep, htask, rfl, hok, h2, hmk, hbare, htaken,
        hround, k0, rid1, rid2, rid3⟩, fun l' h => ?_, lk, ⟨LT.party, TaskTie.grow g (e := e) LT.task, LT.first, LT.id, LT.online, LT.replies, LT.late, LT.member⟩, old, n3⟩
      · show (onlineSettled X s.1.2.2.2 i a p (ts.tail.map (·.val)) msg Kw).runs[i]? = _
        rw [runs, List.getElem?_append_left (by simpa using ia), List.getElem?_set_self ia]
      · cases lk.symm.trans h; exact Cl _ hl
    · rw [← T.seen, List.getElem?_concat_length] at hy; cases hy
      have nl : (s.1.1.links ++ [onlineOpen X l s.1.2.2.2.runs.length (ts.tail.map (·.val)) msg])[w.sessions.length]? =
          some (onlineOpen X l s.1.2.2.2.runs.length (ts.tail.map (·.val)) msg) := by
        rw [← T.links, List.getElem?_concat_length]
      refine .inr ⟨p1, p2, p3, p4, nk, rfl, H, keep, p, _, At, trivial, ⟨live, p', _, rfl, T.links ▸ J, fun l' i' a' v1 v2 v3 => ?_, nl,
        ⟨LT.party, TaskTie.grow g (e := e) LT.task, LT.first, LT.id, ⟨fun _ => mt List.length_eq_zero_iff.1 z3, fun _ => rfl⟩, nofun, fun _ => ⟨n3, nk⟩, LT.member⟩⟩,
        _, at_c, b', _, rfl, st2, rfl, rfl, rfl⟩
      cases nl.symm.trans v1; cases v2
      replace v3 : (onlineSettled X s.1.2.2.2 i a p (ts.tail.map (·.val)) msg Kw).runs[s.1.2.2.2.runs.length]? = some a' := v3
      rw [runs, List.getElem?_append_right (by simp)] at v3
      simp only [List.length_set, Nat.sub_self, List.getElem?_cons_zero] at v3
      cases v3; rfl
    · rw [List.getElem?_append_left (T.seen ▸ (List.getElem?_eq_some_iff.1 hx).1)] at hy
      exact .inl ⟨fun z => v (Option.some.inj z).symm, hx, hy⟩
  · have hx₀ := old' j x hx mk
    have same (y) (h : y.party = party ∧ y.id = id) (v : x' = y) : j = c := (T.distinct j c x e hx₀ he mk (by rw [← pp, v]; exact h.1.symm)
      (by rw [← ii, v]; exact h.2.symm) ne).symm
    rcases ses j' x' hx' with ⟨rfl, v⟩ | ⟨-, v⟩ | ⟨-, v⟩
    · exact (same _ ⟨rfl, rfl⟩ v).symm
    · cases same _ ⟨rfl, rfl⟩ v; cases he.symm.trans hx₀; exact mk.elim
    · exact T.distinct j j' x x' hx₀ v mk pp ii ne
theorem tied_sign (E : Env k X Ready Signs M) (T : Tied k X Ready Signs n w t s) (hn : n < M) (c request) :
    Kept' k X Ready Signs n w t s ch u (.sign c request) := tied_sign' E T c request (by have := T.met; have := E.reach.2.2.2; omega)
end Refine.Moulin
