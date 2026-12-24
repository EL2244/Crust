import Refine.MoulinHelped.Join.BriefCore
import Refine.MoulinHelped.Join.OnlineJoin
import Refine.MoulinHelped.Join.SettleLateReply
import MoulinHelped.Proof.DepositPad.Tries
open MoulinMajority MoulinHelped
/-! # A reply to a short phase -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ : Type} (k : Kit G) (X : Tables) (ch : Pick) {s : OnState G} {c : ℕ} {p : Paused G (Last Bool)} {keep : OutputShares}

theorem fields_short {l : Link G} (hs : l.fast = true) (ht : l.attempts ≠ 0) (hn : l.n ≤ l.start + 3) : ∃ S F, l.fields = [.sum S F] := by
  rw [Link.fields, if_neg ht, hs, if_pos rfl]
  match h : l.n - l.start with
  | 0 | 1 | 2 | 3 => exact ⟨_, _, rfl⟩
  | n + 4 => omega
theorem listed_sum {l : Link G} {S F} (fs : l.fields = [.sum S F]) {common private' x} (hx : l.cut common private' = some x) (j) : x.listed j = none := by
  simp only [Link.cut, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hx
  obtain ⟨z1, -, z2, -, rfl⟩ := hx
  rw [Cut.listed, List.find?_eq_none.2, Option.map_none]
  intro y hy
  obtain ⟨u, hu, e⟩ := List.mem_map.1 (List.of_mem_zip hy).1
  simp only [fs, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hu
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hu
  simp [← e]
/-- The tests of a reply to a sum fail on its form alone. -/
theorem tests_short {l : Link G} {H : Here G} {S F} (fs : l.fields = [.sum S F]) (common private' : Bytes)
    (κ : Wires G → Cut G → Finset (Party G) → W G β) (κ' : Here G → Cut G → Finset (Party G) → Run G γ) (w : Wires G)
    (b : GameState G × Safe G × KemState G) (f : Feed) (L : Line) (hopen : l.isOpen = true) (hS : Like l H.l) (hSec : Secrets b.2.1 l H) (hok : l.task.Ok)
    (hn : 3 ≤ l.n) : let w' := { w with links := w.links.set c { l with isOpen := false } }
    (Msg.runW k X ch (wTests l c common private' κ) w b f = ((none, w'), b, f) ∧
      next X (Run.prog (lTests common private' κ') H) L = .done (.error .malformed) L) ∨
    ∃ x bad bad', Msg.runW k X ch (wTests l c common private' κ) w b f = Msg.runW k X ch (κ w x bad) w' b f ∧
      next X (Run.prog (lTests common private' κ') H) L = next X (Run.prog (κ' H x bad') H) L := by
  let H₀ : Here G := { H with l := { H.l with digest := l.digest, picks := l.picks } }
  have hS₀ : Same l H₀.l := { hS with dg := rfl, picks := rfl }
  have sec₀ : Secrets b.2.1 l H₀ := ⟨hSec.sent, hSec.seeds, hSec.seedsIn, hSec.audited, hSec.keys, hSec.runs⟩
  have both := tests_join (k := k) (X := X) (ch := ch) l H₀ c common private' κ (fun _ _ _ => (pure () : Run G Unit)) w b f L rfl hopen hS₀ rfl (fun fd hfd _ =>
    Msg.alike_entry l H₀ fd hS₀ (fun j => (sec₀.sent j).1) sec₀.seeds (by omega) (fun _ e => by rw [fs, e] at hfd; simp at hfd) l.last)
    fun x hx => cut_keys l H₀ b.2.1 sec₀ (ok_disjoint _ hok) (by omega) common private' x hx
  have cut₀ : H₀.l.cut common private' = l.cut common private' := by unfold Link.cut; rw [hS₀.fields, hS₀.t, hS₀.party]
  have cut : H.l.cut common private' = l.cut common private' := cut₀
  rcases hx : l.cut common private' with _ | x <;> rw [hx] at cut cut₀ both
  · refine .inl ⟨(both.resolve_right nofun).1, ?_⟩
    unfold lTests
    rw [next_run_bind_ok X (endsR_get H L)]; simp only [cut]; rfl
  have pass {δ} (H : Here G) (cut : H.l.cut common private' = some x) (κ' : Here G → Cut G → Finset (Party G) → Run G δ) :
      next X (Run.prog (lTests common private' κ') H) L = next X (Run.prog (κ' H x (badOf X H.l H x)) H) L := by
    unfold lTests
    rw [next_run_bind_ok X (endsR_get H L)]; simp only [cut, listed_sum fs hx]
    exact next_run_bind_ok X (endsR_lift (spoiled_ends X H.l H x (by constructor <;> rfl) L))
  rcases both with ⟨-, e, -, u⟩ | ⟨_, ⟨⟩, u, -⟩
  · cases (pass H₀ cut₀ _).symm.trans u
  · exact .inr ⟨x, _, _, u, pass H cut _⟩
theorem Like.fields_eq {l l' : Link G} (h : Like l l') : l.fields = l'.fields := h.fields
theorem lastOf_like {l l' : Link G} (h : Like l l') : lastOf l = lastOf l' := lastOf_same (l := { l with digest := l'.digest, picks := l'.picks }) h
/-- The link and the session form one message. -/
theorem message_short {l : Link G} {H : Here G} (hS : Like l H.l) {S F} (fs : l.fields = [.sum S F]) {sf : Safe G × KemState G} (hSec : Secrets sf.1 l H)
    (hok : l.task.Ok) (hn : 1 ≤ l.n) (B : Message G) (f : Feed) (L : Line) : ∃ msg, (∀ z w, Msg.runW k X ch (l.message B) w (z, sf) f = ((some msg, w), (z, sf), f)) ∧
      exec X (H.message B).run L = (.ok (.ok msg), L) ∧ (if H.Sends then some msg else none).getD [] = msg := by
  let H₀ : Here G := { H with l := { H.l with digest := l.digest, picks := l.picks } }
  have e : H₀.message B = H.message B := by
    have f1 : H.l.fields = [.sum S F] := hS.fields.symm.trans fs
    unfold Here.message
    rw [show H₀.l.fields = _ from f1, f1, List.filter_cons]
    split
    · simp only [List.filter_nil, List.mapM_cons, List.mapM_nil, Here.entry]; rfl
    · simp only [List.filter_nil, List.mapM_nil]
  have hS₀ : Same l H₀.l := { hS with dg := rfl, picks := rfl }
  obtain ⟨m, a, b, c⟩ := message_both k X ch hS₀ (sf := sf)
    ⟨hSec.sent, hSec.seeds, hSec.seedsIn, hSec.audited, hSec.keys, hSec.runs⟩ hok hn B f L
  exact ⟨m, a, e ▸ b, c⟩
/-- The link after a reply whose facts are m. -/
def heardLink (l : Link G) (m common : Bytes) : Link G := { l with n := l.n + 1, digest := maskOf X l.digest m common }
theorem rest_short {l : Link G} (h3 : 3 ≤ l.n) (ht : l.attempts ≠ 0) (common : Bytes) (κ : MoulinHelped.Task G → Link G → Cut G → Broadcast G → Finset (Party G) → W G β)
    (w w' : Wires G) (x bad) (b : GameState G × Safe G × KemState G) (f : Feed) {m} (hm : Msg.runW k X ch (l.facts x w common) w' b f = ((some (some m), w'), b, f)) :
    Msg.runW k X ch (wRest k l common κ w x bad) w' b f =
      Msg.runW k X ch (κ l.task (heardLink X l m common) x (marked (some m) ((heardLink X l m common).common x w 0 common)) bad) w' b f := by
  unfold wRest
  simp only [show l.n ≠ 0 by omega, show l.n + 1 ≠ 1 by omega, show l.n + 1 ≠ 2 by omega, show l.n + 1 ≠ 3 by omega, if_false, false_and, pure_bind, ht, and_false]
  rw [Msg.runW_bind, hm]
  dsimp only
  rw [Msg.runW_bind, runW_hash]
  rfl
theorem facts_short {l : Link G} (hs : l.fast = true) (ht : l.attempts ≠ 0) {e} (hat : l.runBelow = .inr e) (x w common) {b : GameState G × Safe G × KemState G} {f : Feed}
    {st} (peek : vaultAt k X ch (.peek e (l.common x w 0 common)) b f = (st, b, f)) (w') : let v := (l.common x w 0 common).sum
    Msg.runW k X ch (l.facts x w common) w' b f = ((some (some (if l.n = l.start then factsOf l.masked l.picks v st else l.later v common)), w'), b, f) := by
  unfold Link.facts
  rw [if_pos ⟨hs, ht⟩]
  split
  · rw [runW_map, runW_down, hat, Sum.elim_inr, id, peek]
  · rfl
theorem owing_short {l : Link G} (hs : l.fast = true) (ht : l.attempts ≠ 0) {e} (hat : l.runBelow = .inr e) {y} {r : Broadcast G} {common : Bytes}
    (hr : r.aux = common.map (·.val)) {b : GameState G × Safe G × KemState G} {f : Feed} {st : Step} (peek : vaultAt k X ch (.peek e (marked (some y) r)) b f = (st, b, f))
    (hy : l.n = l.start + 1 → ∃ d ts w, y = factsOf d ts w st) : ∃ ex, (∀ w', Msg.runW k X ch (l.owing (marked (some y) r)) w' b f =
      ((some { l with extra := ex }, w'), b, f)) ∧ (StepAt (l.n - l.start) st → ex = l.owes st) := by
  unfold Link.owing
  rw [if_neg fun h => ht h.2.1, if_pos ⟨hs, ht⟩]
  split
  · next h =>
    obtain ⟨d, ts, w, rfl⟩ := hy h
    refine ⟨_, fun _ => rfl, fun g => ?_⟩
    rw [h, Nat.add_sub_cancel_left] at g
    clear peek
    cases st <;> first | exact g.elim | skip
    exact owes_first _ _ _ _ _ _ fun n hn => by
      rw [hr] at hn
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hn
      exact b.2.ne
  · refine ⟨_, fun w' => ?_, fun _ => rfl⟩
    rw [runW_map, runW_down, show l.runBelow.elim id id = e from congrArg (Sum.elim id id) hat, peek]
theorem like_heard {l : Link G} {H : Here G} (hS : Like l H.l) (hs : l.fast = true) (ht : l.attempts ≠ 0) (h3 : 3 ≤ l.n) (x y common ex nu au) :
    Like { heardLink X l y common with extra := ex } { stepped X H.l x common with ditherSalt := if H.l.n = 1 then nu else H.l.ditherSalt
                                                                                   audited := if H.l.n = 2 then au else H.l.audited } := by
  have q0 : l.task = H.l.task := hS.t
  have q1 : l.attempts = H.l.attempts := hS.attempts
  have q2 : l.live = H.l.live := hS.live
  have q3 : l.start = H.l.start := hS.start
  have q4 : l.fast = H.l.fast := hS.short
  have q5 : l.n = H.l.n := hS.n
  refine ⟨hS.party, q0, hS.parts, hS.nonce, hS.rid.trans (if_neg (by omega)).symm, rfl, hS.nu.trans (if_neg (by omega)).symm, congrArg (· + 1) q5, q3, q1, q2, ?_,
    hS.last, hS.audited.trans (if_neg (by omega)).symm, hS.open', hS.side, rfl, q4⟩
  unfold Link.fields heardLink
  simp only [← q0, ← q1, ← q2, ← q3, ← q4, ← q5, ht, hs, if_true, if_false]
/-- The context of the next pad is the link's new digest. -/
theorem pad_heard {l : Link G} {H : Here G} {r : Broadcast G} {common : Bytes} (hr : H.past.head? = some r) (aux : r.aux = common.map (·.val))
    (hn : H.l.n = l.n + 1) (hst : l.start ≤ l.n) (q : l.task = H.l.task ∧ l.live = H.l.live ∧ l.start = H.l.start) (g1 : l.digest = H.context)
    (g2 : ∀ k < 2816, (l.masked k).1 = H.masked k) (g3 : l.picks = if l.n = l.start then H.asked else H.l.picks) {st} (h : StepAt (l.n - l.start + 1) st)
    (L : Line) : EndsP X (H.padOn st) L (.ok (maskOf X l.digest (if l.n = l.start then factsOf l.masked l.picks r.sum st else l.later r.sum common) common)) L := by
  have hd : H.past.headD {} = r := by rw [List.headD_eq_head?_getD, hr]; rfl
  have back : H.lastCommon = common := by
    rw [Here.lastCommon, hd, aux, List.map_map]; exact (List.map_congr_left fun b _ => by simp).trans (List.map_id _)
  have later (h : l.n ≠ l.start) : ({ H.l with n := H.l.n - 1 } : Link G).later r.sum common = l.later r.sum common := by
    rw [if_neg h] at g3
    unfold Link.later
    simp only [← q.1, ← q.2.1, hn, ← q.2.2, ← g3, Nat.add_sub_cancel]
  unfold Here.padOn
  rw [back, hd, ← g1]
  by_cases c : l.n = l.start
  · rw [c, Nat.sub_self] at h
    rw [if_pos c] at g3 ⊢
    cases st <;> first | exact h.elim | skip
    rw [facts_congr g2, g3]; exact mask_ends X _ _ _ L
  · rw [if_neg c, ← later c]
    rw [show l.n - l.start + 1 = l.n - l.start - 1 + 2 by omega] at h
    generalize l.n - l.start - 1 = z at h
    cases st <;> first | exact mask_ends X _ _ _ L | (exfalso; rcases z with _ | _ | z <;> exact h)
theorem paused_short {kf} (hp : p.Short k.K keep kf) (common private' : Bytes) : p.prog (some (common, private')) =
    Run.prog (Here.take k.K common private' >>= fun y => lateShort k.K keep (serve keep) (kf y.1 y.2) >>= fun e => pure (briefEnd e)) p.H := by
  unfold Paused.prog
  rw [hp]
  show Run.prog (briefEnd <$> (Last.done <$> Here.take k.K common private' >>= _)) p.H = _
  rw [map_eq_pure_bind, map_eq_pure_bind, LawfulMonad.bind_assoc (m := StateT (Here G) Prg), LawfulMonad.bind_assoc (m := StateT (Here G) Prg)]
  congr 2
theorem lookup_other {α : Type} {e e' : ℕ} (h : e' ≠ e) : ∀ l : List (ℕ × α), (l.filter (·.1 ≠ e)).lookup e' = l.lookup e'
  | [] => rfl
  | (a, y) :: l => by
    by_cases u : a = e
    · subst u; simpa [List.lookup_cons, beq_false_of_ne h] using lookup_other h l
    · rw [List.filter_cons_of_pos (by simpa using u), List.lookup_cons, List.lookup_cons, lookup_other h l]

/-- A reply in the game and in the session. -/
theorem brief_both (hM : MirrorS k.K s c p keep) (common private' : Bytes) (L : Line) (f : Feed) :
    let g := wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f
    (HostIs k L.host p.H.l.party (s.1.2.2, s.2) f → Agree k onlineOut c (fun s' p' => MirrorS k.K s' c p' keep) (fun _ _ _ => True) g
      (next X (p.prog (some (common, private'))) L)) ∧
    g.2.1.1.stored = s.1.1.stored ∧ (∀ l', g.2.1.1.links[c]? = some l' → ∃ l, s.1.1.links[c]? = some l ∧ l'.runBelow = l.runBelow) ∧
      (g.2.1.2.1.2 = s.1.2.2.2 ∨ ∃ l e a r, s.1.1.links[c]? = some l ∧ l.runBelow = .inr e ∧ s.1.2.2.2.runs[e]? = some a ∧ r.request.1 = [] ∧
        Briefed e a r s.1.2.2.2 g.2.1.2.1.2) ∧
      match next X (p.prog (some (common, private'))) L with
      | .wait _ _ L' | .done (.ok _) L' => L' = L | .done (.error e) L' => L' = L ∧ e = .malformed := by
  obtain ⟨l, e, ar, kf, hl, hS, hSec, hat, ha, hw, paid, hP, ⟨hsh, hopen, hok, hk0, htt, htr, h3, hst, hlt⟩, ⟨aseat, ⟨⟨gdg, gmask, gpicks⟩, summed⟩, atask, akept, await', apast⟩,
    ⟨hecho, hlists, hspread, htaken⟩, hlive, hpicks, hbrisk⟩ := hM
  have hc : c < s.1.1.links.length := (List.getElem?_eq_some_iff.1 hl).1
  have hel : e < s.1.2.2.2.runs.length := (List.getElem?_eq_some_iff.1 ha).1
  have at' {ls : List (Link G)} {u : Link G} (hu : u.runBelow = l.runBelow) (l') (h : (ls.set c u)[c]? = some l') : ∃ l, s.1.1.links[c]? = some l ∧ l'.runBelow = l.runBelow := by
    rw [List.getElem?_set] at h
    simp only [if_true] at h
    split at h <;> cases h
    exact ⟨l, hl, hu⟩
  have hnH : l.n = p.H.l.n := hS.n
  have htH : l.task = p.H.l.task := hS.t
  obtain ⟨S, F, fs⟩ := fields_short hsh htr (by omega)
  rw [paused_short k hP, ((take_spent_where X k.K common private' _ p.H L).resolve_left fun u => by omega), wire_reply k X ch c common private' s.1.1 _ f l hl,
    reply_pre_post, replyPre_eq, take_eq, LawfulMonad.bind_assoc, lTests_bind]
  rcases tests_short k X ch (c := c) fs common private' _ _ s.1.1 (s.1.2.2, s.2) f L hopen hS hSec hok (by omega) with ⟨u, v⟩ | ⟨x, bad, bad', u, v⟩
  · rw [u, v]
    exact ⟨fun _ => ⟨rfl, fun _ => closed_set _ _ _⟩, rfl, at' rfl, .inl rfl, rfl, rfl⟩
  have hn0 : p.H.l.n ≠ 0 := by omega
  rw [u, v, rest_late X k.K common p.H x _ L.host _ _ (by omega) (fun h => by
      have := h.2; rw [← htH] at this; rcases e : l.task with _ | _ | _ <;> rw [e] at this htt <;> first | exact htt rfl | cases this) (htH ▸ hk0),
    hereL_of_ne X p.H x common L.host hn0]
  have aux : (commonL X p.H x common).aux = common.map (·.val) := rfl
  have plain (l₁ : Link G) (h : l₁.task = l.task) : (l₁.common x s.1.1 0 common).sum = (commonL X p.H x common).sum ∧
      (l₁.common x s.1.1 0 common).list = (commonL X p.H x common).list := ⟨rfl, by
    show (fun j => (x.listed j).elim 0 fun y => MoulinHelped.unpack (y.1.entry l₁.task j) y.2) = fun j => (x.listed j).elim 0 fun y => MoulinHelped.unpack (y.1.entry p.H.l.task j) y.2
    rw [h, htH]⟩
  generalize commonL X p.H x common = r at aux plain ⊢
  generalize eH : ({ p.H with l := _ } : Here G) = H
  -- the step that the reply brings, the facts of the round and what the link adds to the next field
  let st := stepOf (lateHead X ar (kf r 0) s.1.2.2.2).1
  have peek (r' : Broadcast G) (h : r'.sum = r.sum) : vaultAt k X ch (.peek e r') (s.1.2.2, s.2) f = (st, (s.1.2.2, s.2), f) := by
    rw [vaultAt_peek k X ch e r' (s.1.2.2, s.2) f ha hw, summed r' r h, peek_head X ar ar _ s.1.2.2.2 (hbrisk r 0).2]
  have hy := facts_short k X ch hsh htr hat x s.1.1 common (peek _ (plain l rfl).1)
  simp only [(plain l rfl).1] at hy
  generalize ey : (if l.n = l.start then factsOf l.masked l.picks r.sum st else l.later r.sum common) = y at hy
  rw [rest_short k X ch (by omega) htr common _ _ _ x bad _ f (hy _)]
  obtain ⟨rs, rl⟩ := plain (heardLink X l y common) rfl
  have raux : ((heardLink X l y common).common x s.1.1 0 common).aux = common.map (·.val) := rfl
  have rwave : ((heardLink X l y common).common x s.1.1 0 common).request.1 = [] := rfl
  generalize (heardLink X l y common).common x s.1.1 0 common = r₀ at rs rl raux rwave
  obtain ⟨ex, hex, eex⟩ := owing_short k X ch (l := heardLink X l y common) hsh htr hat raux (peek _ ((marked_sum (some y) r₀).trans rs))
    fun h => ⟨_, _, _, ey.symm.trans (if_pos (Nat.succ_injective h))⟩
  rw [show (heardLink X l y common).n - (heardLink X l y common).start = l.n - l.start + 1 by show l.n + 1 - l.start = _; omega] at eex
  rw [replyOwe, Msg.runW_bind, hex]
  dsimp only
  have wave : (marked (some y) r₀).request.1 = [] := (congrArg (·.1) (marked_online ..)).trans rwave
  have rs' : (marked (some y) r₀).sum = r.sum := (marked_sum ..).trans rs
  have rl' : (marked (some y) r₀).list = r.list := (marked_list ..).trans rl
  generalize marked (some y) r₀ = g at wave rs' rl' ⊢
  generalize el : ({ heardLink X l y common with extra := ex } : Link G) = l1
  have n1 : l1.n = l.n + 1 := by rw [← el]; rfl
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ : l1.task = l.task ∧ l1.party = l.party ∧ l1.runBelow = l.runBelow ∧ l1.fast = l.fast ∧
      l1.attempts = l.attempts ∧ l1.start = l.start ∧ l1.isOpen = l.isOpen ∧ l1.live = l.live ∧ l1.picks = l.picks ∧ l1.owed = l.owed ∧ l1.masked = l.masked ∧
      l1.digest = maskOf X l.digest y common ∧ (StepAt (l.n - l.start + 1) st → l1.extra = l1.owes st) := by
    rw [← el]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, eex⟩
  have hS1 : Like l1 H.l := by rw [← el, ← eH]; exact like_heard X hS hsh htr (by omega) ..
  have hSec1 : Secrets s.2.1 l1 H := by
    rw [← el, ← eH]
    exact ⟨hSec.sent, hSec.seeds, hSec.seedsIn, hSec.audited, fun j a b _ => hSec.keys j a b (.inl (by omega)), fun _ => hSec.runs (by omega)⟩
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ : H.echo = ∅ ∧ H.lists = false ∧ H.spread = false ∧ H.full = p.H.full ∧ H.masked = p.H.masked ∧
      H.l.picks = p.H.l.picks := by rw [← eH]; exact ⟨hecho, hlists, hspread, rfl, rfl, rfl⟩
  have seat : H.l.party = p.H.l.party := by rw [← eH]
  have cx (h : StepAt (l.n - l.start + 1) st) : EndsP X ((lateMid r H).padOn st) L (.ok l1.digest) L := by
    rw [e12, ← ey]
    exact pad_heard X (H := lateMid r H) rfl aux (hS1.n.symm.trans n1) hst ⟨e1.symm.trans hS1.t, e8.symm.trans hS1.live, e6.symm.trans hS1.start⟩
      (by rw [← eH]; exact gdg) (by rw [← eH]; exact gmask) (by rw [← eH]; exact gpicks) h L
  have take := takeEnd_ends (X := X) x r bad' (lateMid r H) L
  simp only [show (lateMid r H).lists = false from g2, show (lateMid r H).echo = ∅ from g1, show (lateMid r H).spread = false from g3,
    Bool.false_eq_true, false_and, if_false, erase_empty, filter_empty, min_empty] at take
  rw [next_run_bind_ok X take]
  obtain ⟨pad, p1, p2⟩ := pads_alike k X ch (b := (s.1.2.2, s.2)) (f := f) (L := L) (l := l1) (H := H) hS1.t hS1.party hSec1 (by omega)
  let a1 : OnlineRun G := { ar with transcript := ⟨ar.transcript.task, g :: ar.transcript.past⟩ }
  let s1 : State G := { s.1.2.2.2 with runs := s.1.2.2.2.runs.set e a1, fast.waits := s.1.2.2.2.fast.waits.filter (·.1 ≠ e) }
  have ha1 : s1.runs[e]? = some a1 := List.getElem?_set_self hel
  obtain ⟨b1, b2, b3⟩ := brisk_head X k.K keep (fun e => (pure (briefEnd e) : Run G _)) a1 (hbrisk r 0).2 s1
  have b4 := (paid r).head X a1 s1 (hbrisk r 0).2
  have b5 : st = stepOf (lateHead X a1 (kf r 0) s1).1 :=
    (peek_head X ar ar s.1.2.2.2 _ (hbrisk r 0).2).symm.trans (peek_head X ar a1 _ s1 (hbrisk r 0).2)
  have core (q) : vaultAt k X ch (.step l1 g q) (s.1.2.2, s.2) f =
      let z := Tables.valueOf X.ora (State.fastSettle bared e (pad + l1.extra) (lateHead X a1 (kf r 0) s1).1 s1); (z.1, ((s.1.2.2.1, z.2), s.2), f) := by
    rw [vault_onward k X ch p1 (e3.trans hat) (e4.trans hsh), coreAt_onward X ch e g _ _ f ar kf ha hw, summed g r rs', brief_head X e _ a1 _ s1 ha1, b1]
  have idle : ¬ l1.Loaded := fun h => htr (e5 ▸ h.2.1)
  dsimp only
  rw [(hbrisk r _).1, b3]
  have na := lateHead_not_ask X a1 (kf r 0) s1
  generalize lateHead X a1 (kf r 0) s1 = z at b2 b4 b5 core na
  obtain ⟨hd, z⟩ := z
  dsimp only at b2 b4 b5 core
  have moved {z} (h : Briefed e ar g s.1.2.2.2 z) : z = s.1.2.2.2 ∨ ∃ l e a r, s.1.1.links[c]? = some l ∧ l.runBelow = .inr e ∧ s.1.2.2.2.runs[e]? = some a ∧
    r.request.1 = [] ∧ Briefed e a r s.1.2.2.2 z := .inr ⟨l, e, ar, g, hl, hat, ha, wave, h⟩
  have quiet (h : Tables.valueOf X.ora (State.fastSettle bared e (pad + l1.extra) hd s1) = (.quiet, s1)) : ∃ u : Link G, u.runBelow = l.runBelow ∧ u.isOpen = false ∧
      Msg.runW k X ch (replyPost c l.task l1 x g bad) { s.1.1 with links := s.1.1.links.set c { l with isOpen := false } } (s.1.2.2, s.2) f =
        ((some [], { s.1.1 with links := (s.1.1.links.set c { l with isOpen := false }).set c u }), ((s.1.2.2.1, s1), s.2), f) := by
    rw [post_any k X ch c _ l1 x g bad _ _ f e (e3.trans hat) _ _ _ (by rw [core, h]) (by simp [s1]), if_neg (lt_irrefl _), deposits_idle idle,
      runW_put_other k X ch _ c .quiet nofun]
    exact ⟨_, by exact e3, by rfl, rfl⟩
  have still : Briefed e ar g s.1.2.2.2 s1 := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl⟩, fun _ h => lookup_other h _, .inl rfl⟩
  cases hd with
  | ask => exact absurd rfl (na _ _ _)
  | done | fail =>
    obtain ⟨u, h3, h4, h5⟩ := quiet rfl
    rw [h5]
    exact ⟨fun _ => ⟨rfl, trivial, closed_of_set { s.1.1 with links := s.1.1.links.set c { l with isOpen := false } } _ _ _ rfl h4⟩, rfl, at' h3, moved still, rfl⟩
  | send m k' =>
    obtain ⟨⟨m1, m2, m3, m4, m5⟩, m6⟩ := b2
    obtain ⟨d1, d2, d3, d4⟩ := b4
    have b5 : st = m.step := b5
    rw [b5] at e13 cx
    obtain ⟨d5, d6⟩ := d4 l1 e1 e2 e10 (fun h => by rw [e9, gpicks, if_neg (by omega)]) pad
    have eT : (lateMid r H).l.task = l.task := hS1.t.symm.trans e1
    have eS : (lateMid r H).l.party = l.party := hS1.party.symm.trans e2
    have hsame : Like { l1 with
        picks := ((lateMid r H).staged m.step).l.picks, live := ((lateMid r H).staged m.step).l.live
        taken := (fit G.point l1.task.parties l1.task.f r.list).elim 0 fun y => (List.range ((lateMid r H).staged m.step).l.live).countP fun n => (y 0 n).1 = 1 }
        ((lateMid r H).staged m.step).l := same_send hS1 r m.step _ rfl
    obtain ⟨S', F', fs'⟩ := fields_short (l := ((lateMid r H).staged m.step).l) (hsame.short.symm.trans (e4.trans hsh)) (hsame.attempts ▸ e5 ▸ htr)
      (by rw [← hsame.n, ← hsame.start]; show l1.n ≤ l1.start + 3; omega)
    rw [brief_send X e _ m k' s1 a1 ha1, show a1.transcript.task = l.task from atask, show a1.party = l.party from aseat, e13 d1] at core
    dsimp only at core
    rw [← eT, ← eS] at d6 d5 core
    generalize ez : (m.body (additiveShares (lateMid r H).l.task (lateMid r H).l.party a1.own.2)).sum + (pad + l1.owes m.step) = yg at core
    generalize ey' : (m.body (additiveShares (lateMid r H).l.task (lateMid r H).l.party keep)).sum + pad = y' at d5 d6
    rw [show (m.body (additiveShares (lateMid r H).l.task (lateMid r H).l.party ar.own.2)).sum + (pad + l1.owes m.step) = yg from ez] at d5 d6
    have d2 : m.holds (s1.last a1) ↔ m.holds (lateMid r H).full := d2.trans (by rw [show (lateMid r H).full = p.H.full from g4])
    have shown : briefShown m (s1.last a1) yg = briefShown m (lateMid r H).full y' := by unfold briefShown; rw [d5]; simp only [d2]
    obtain ⟨msg, w1, w2, w3⟩ := message_short k X ch hsame (hsame.fields_eq.trans fs') (sf := s.2)
      (hSec1.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) (e1 ▸ hok) (by show 1 ≤ l1.n; omega) { sum := briefShown m (lateMid r H).full y' } f L
    have step : ((briefStaged s1 e a1 m k' yg).runs.map (·.log.head?.elim .other (·.1.step)))[e]? = some m.step := by simp [briefStaged, s1, hel]
    rw [post_any k X ch c _ l1 x g bad _ _ f e (e3.trans hat) _ _ _ (core _) (by simp [briefStaged, s1]),
      if_neg (show ¬ s.1.2.2.2.stored.length < (briefStaged s1 e a1 m k' yg).stored.length from lt_irrefl _), deposits_idle idle]
    dsimp only
    rw [step, rl', shown,
      show liveStep (some m.step) l1.live = ((lateMid r H).staged m.step).l.live by
        have : l1.live = H.l.live := hS1.live
        cases m.step <;> simp [liveStep, Here.staged, lateMid, this],
      show picksStep (some m.step) = ((lateMid r H).staged m.step).l.picks by cases m.step <;> rfl, ← e1,
      runW_put_sent k X ch _ c _ _ _ f msg (w1 _), short_send_next X k.K keep m k' (lateMid r H) L (cx d1) p2 (ey' ▸ w2), ey', lastOf_like hsame]
    have flown : Briefed e ar g s.1.2.2.2 (briefStaged s1 e a1 m k' yg) := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨_, List.set_set ..⟩,
      fun _ h => by simp only [briefStaged, List.lookup_cons, beq_false_of_ne h]; exact lookup_other h _, by
        simp only [briefStaged]; split; exacts [.inr ⟨_, rfl⟩, .inl rfl]⟩
    by_cases u : lastOf ((lateMid r H).staged m.step).l = true
    · rw [if_pos u]
      exact ⟨fun _ => ⟨rfl, trivial, closed_of_set _ _ _ _ rfl (by simp [u])⟩, rfl, at' e3, moved flown, rfl⟩
    rw [if_neg u]
    have lt : l1.n < l1.start + 3 := by
      simp only [lastOf, fs', ← hsame.short, e4, hsh, ← hsame.n, ← hsame.start, List.any_cons, List.any_nil, if_true, Bool.or_false,
        decide_eq_true_eq] at u
      omega
    have holds (v) : m.holds v := m4 (by omega) _
    refine ⟨fun hH => ⟨congrArg some w3.symm, _, rfl, ⟨_, e, { a1 with log := (m, _) :: a1.log }, k', List.getElem?_set_self (by simpa using hc),
      { hsame with last := rfl, open' := by simp [u]; exact hS1.open'.symm.trans (e7.trans hopen) }, hSec1.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      e3.trans hat, List.getElem?_set_self (by simpa [s1] using hel), List.lookup_cons_self, fun r' => ?_, rfl,
      ⟨e4.trans hsh, by simp [u], e1 ▸ hok, e1 ▸ hk0, e1 ▸ htt, e5 ▸ htr, e6 ▸ h3, by show l1.start ≤ l1.n; omega, lt⟩,
      ⟨aseat.trans e2.symm, ⟨⟨rfl, fun j hj => (congrArg (fun v : Vals => (v j).1) e11).trans ((gmask j hj).trans (congrFun g5 j).symm),
        (if_neg (show l1.n ≠ l1.start by omega)).symm⟩, d3⟩, atask.trans e1.symm, akept, await', nofun⟩,
      ⟨m1, m2, m3, by
        have : l1.task = H.l.task := hS1.t
        show _ = ((lateMid r H).staged m.step).l.taken
        generalize m.step = st; cases st <;> simp [Here.staged, lateMid, this]⟩, fun z hz => ?_, staged_picks (lateMid r H) m.step, fun r' l' => ⟨m5 r' l', ?_⟩⟩,
      hH.seed.trans (congrArg _ (congrArg _ seat.symm)), hH.hedge, hH.reads⟩, rfl, at' e3, moved flown, rfl⟩
    · have := d6 r'
      rw [eT, eS, ← e1, ← e2, ← e10, show l.n - l.start + 1 = l1.n - l1.start by omega] at this
      rw [show picksAt m.step = ((lateMid r H).staged m.step).l.picks by cases m.step <;> rfl] at this
      simpa only [joined, briefStaged, Here.briefed, holds, if_true, List.lookup_cons_self, Option.getD_some] using this
    · rw [show m.step = .testValue z from hz]; rfl
    · rw [show _ - _ + 1 = l.n - l.start + 1 + 1 by show l1.n - l1.start + 1 = _; omega]; exact m6 r' l'
end Refine.Helped
