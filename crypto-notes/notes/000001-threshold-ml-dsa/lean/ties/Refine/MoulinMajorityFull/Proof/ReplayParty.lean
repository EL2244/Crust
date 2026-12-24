import Refine.MoulinMajorityFull.Proof.ReplayFlow
import Refine.MoulinMajorityFull.Proof.ReplayStep
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Again
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.ByteBlame.Road (Batch Fitted gots Same nonceAt atN csOf' lockAt)
variable {G : Setup} {X : Tables} {K : Kem} {t : MoulinMajority.Task G} {h : ByteBlame.RoundLog G} {H : Here G} {i j : Party G} {parts seeds : List Bytes}
  {runs : Party G → Bytes} {n : ℕ} {e : Road.Flown G} {l : Link G} {p : PreCommit G (PrepResult G)}

def ownAt (h : ByteBlame.RoundLog G) (j : Party G) (n : ℕ) : Bytes := h[n]?.elim [] (bareAt · j)
def tapeOf (h : ByteBlame.RoundLog G) (j : Party G) (n : ℕ) : List Got := (List.range n).map fun q =>
  some ((h.map (·.2.2.1.common)).getD q [], ownAt h j q, q + 1)
theorem tapeOf_succ (h : ByteBlame.RoundLog G) (j n) : tapeOf h j (n + 1) =
    tapeOf h j n ++ [some ((h.map (·.2.2.1.common)).getD n [], ownAt h j n, n + 1)] := by
  simp only [tapeOf, List.range_succ, List.map_append, List.map_singleton]
def sends (X : Tables) (H : Here G) : Option Bytes := if H.Sends then some (msgV X H H.l.last) else none
structure Waiting (X : Tables) (K : Kem) (t : MoulinMajority.Task G) (parts seeds : List Bytes) (runs : Party G → Bytes) (h : ByteBlame.RoundLog G) (j : Party G) (n : ℕ)
    (l : Link G) (H : Here G) (s : Outgoing G (PartyState G)) : Prop where
  (holds : Holds X t j (nonceAt h j) seeds runs (h.take n) l H) (last : H.l.last = s.body H.own) (spread : H.spread = false) (lists : H.lists = s.lists)
  (first : n = 0 → s.lists = false) (deal : t.slots = 0 → n = 1 → ∀ o, (s.body o).entry = 0)
  go : ∃ k, ∃ (k' : Broadcast G → (Party G → Vals) → PreCommit G Unit) (κ : Got → Prg Unit), (t.plan.party t j).after (gots (h.take n)) = .send s k ∧ (∀ r l, Pre (k' r l) (k r l)) ∧
    Rest X (replayRun K t j parts (nonceAt h j) seeds runs) (tapeOf h j n) (query (.trade (sends X H)) >>= κ) ∧
    ∀ c y q, κ (some (c, y, q)) = ((Here.take K c y >>= fun r => early K (k' r.1 r.2)).run H >>= fun _ => pure ())
theorem send_eq {s : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → Vals) → PreCommit G Unit} (st : s.step = .other) (pk : H.l.picks = [])
    (any : H.l.fields.any (fun | .echo w _ to' .. => H.l.party ∉ to' ∧ (H.l.task.slots = 0 ∨ w = "locked") | .toCoordinator .. => H.l.attempts ≠ 0 | _ => false) = false) :
    let H' : Here G := { H with l := { H.l with last := s.body H.own }, echo := s.echo, lists := s.lists, spread := s.spread }
    ∃ κ : Got → Prg Unit, ((early K (.send s k)).run H >>= fun _ => pure ()) =
      (H.message (s.body H.own) >>= fun m => query (.trade (if H.Sends then some m else none)) >>= κ) ∧
      ∀ c y q, κ (some (c, y, q)) = ((Here.take K c y >>= fun r => early K (k r.1 r.2)).run H' >>= fun _ => pure ()) := by
  cases s; dsimp only at st; subst st
  intro H'
  have fl : H.staged .other = H := by simp only [Here.staged, ← pk]
  refine ⟨fun got => ((match got with | none => Here.ended false | some (c, y, _) => Last.done <$> Here.take K c y : Run G (Last _)) >>= fun
    | .last m => pure (.last m) | .done (r, l) => early K (k r l)).run H' >>= fun _ => pure (), ?a, fun c y q => ?b⟩
  case a =>
    simp only [early, earlyP, show (partyRole K).oneRound = Here.send (G := G) K from rfl, Here.send_eq, show (partyRole K).own = Here.own (G := G) from rfl,
      show (partyRole K).after = fun _ _ _ => (pure () : Run G Unit) from rfl, fl, lift, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_lift, pure_bind,
      LawfulMonad.bind_assoc]
    erw [any]
    simp only [Bool.false_eq_true, if_false, StateT.run_bind, StateT.run_lift, pure_bind, LawfulMonad.bind_assoc]
    refine congrArg _ (funext fun m => ?_)
    refine congrArg₂ _ rfl (funext fun got => ?_)
    rcases got with _ | ⟨c, y, q⟩ <;> refine congrArg₂ _ rfl (funext fun ⟨x, _⟩ => ?_) <;> rcases x with ⟨r, l⟩ | m <;> rfl
  case b =>
    simp only [StateT.run_bind, StateT.run_map, bind_map_left, LawfulMonad.bind_assoc]
variable (hG : G.Ok) (hb : Batch t) (c : Chronicle X { bareLink t 0 i with parts := parts } h l p) (hn : h.length ≤ lockAt t) (hj : j ∈ t.parties)
include hG hb c hn hj
theorem waiting_of (u : h[n]? = some e) {f} (I : Holds X t j (nonceAt h j) seeds runs (h.take n) e.1 H)
    (pre : Pre f ((t.plan.party t j).after (gots (h.take n))))
    (rest : Rest X (replayRun K t j parts (nonceAt h j) seeds runs) (tapeOf h j n) ((early K f).run H >>= fun _ => pure ())) :
    ∃ H s, Waiting X K t parts seeds runs h j n e.1 H s := by
  obtain ⟨-, A, -, s₀, k₀, fl⟩ := c.each hb u
  have lt := (List.getElem?_eq_some_iff.1 u).1
  have len : ((h.take n).map (·.2.2.2)).length = n := by rw [List.length_map, List.length_take]; omega
  obtain ⟨s, k, fl, st, sp, s0, s1⟩ := sends_round hG hb (Road.gots_eq ▸ fl) (by omega) j
  rw [← Road.gots_eq] at fl
  rw [fl] at pre
  obtain ⟨k', rfl, pre'⟩ := pre.send_of (by rw [st]; nofun)
  obtain ⟨κ, e1, e2⟩ := send_eq (K := K) (H := H) (k := k') st I.picks (List.any_eq_false.2 fun f hf => by
    have ln : H.l.n = n := by rw [I.n, A.n, List.length_take]; omega
    have := before hb (n := H.l.n) (by omega) f (by rwa [fields_of I.attempts, I.t'] at hf)
    cases f <;> simp [I.attempts]
    refine fun u => ⟨fun z => u ?_, fun z => by have := this.2.2.2 z; omega⟩
    rw [this.2.2.1 (I.t' ▸ z), I.party]; exact Linking.Keep.mem_olds.2 hj)
  exact ⟨{ H with l := { H.l with last := s.body H.own }, echo := s.echo, lists := s.lists, spread := s.spread }, s, ⟨I.t', I.party, I.parts, I.nonce', I.n, I.sid, I.dg, I.nu, I.audited, I.attempts, I.bare, I.seeds', I.runs', I.picks, I.named, I.received,
    I.dither⟩, rfl, sp, rfl, fun z => s0 (len.trans z), fun y z => s1 y (len.trans z), k, k', κ, fl, pre',
    (rest.of_eq e1).computes (computes_message I.bare), e2⟩
theorem waiting_zero (u : h[0]? = some e) : ∃ H s, Waiting X K t parts seeds runs h j 0 e.1 H s := by
  obtain ⟨-, A, -⟩ := c.each hb u
  refine waiting_of hG hb c hn hj u (f := toCommit t j)
    (H := { l := { bareLink t 0 j with parts := parts, nonce := nonceAt h j }, runs := runs, seeds := seeds, bare := true })
    ⟨rfl, rfl, A.parts.symm, rfl, A.n.symm, A.sid.symm, ?_, A.nu.symm, A.audited.symm, rfl, rfl, rfl, rfl, rfl, fun u => (u rfl).elim, rfl, nofun⟩
    ((PartySteps.st_after_nil _).symm ▸ pre_party hG hb) ((rest_refl _).of_eq (bind_pure_comp _ _).symm)
  exact (c.first hb u).symm
theorem waiting_succ {s e'} (u : h[n]? = some e) (u' : h[n + 1]? = some e') (W : Waiting X K t parts seeds runs h j n e.1 H s)
    (met : n ≠ 0 → ∀ x ∈ e.2.1 j, j ∈ x.1.senders t → bareOf x = entryV X H H.l.last x.1) :
    ∃ H s, Waiting X K t parts seeds runs h j (n + 1) e'.1 H s := by
  obtain ⟨F, A, A', -⟩ := c.each hb u
  have lt := (List.getElem?_eq_some_iff.1 u').1
  have len : (h.take n).length = n := by rw [List.length_take]; omega
  obtain ⟨k, k', κ, fl, pre, rest, go⟩ := W.go
  obtain ⟨w, g, w1, w2, -⟩ := F.word
  have b' : Batch e.1.task := A.t ▸ hb
  have cc : cutCommon e.1 e.2.2.1.common = ⟨csOf' e.1 e.2.1 w, []⟩ := w2 ▸ cut_common b' F.fitted w1
  have fm := F.fitted.formed (A.t ▸ hj : j ∈ e.1.task.parties)
  have bf := before hb (n := n) (by omega)
  rw [← A.t, ← len, ← A.n, ← fields_of A.attempts, A.n, len, A.t] at bf
  have t2 : ∀ y ∈ (cutCommon e.1 e.2.2.1.common).listed j, y.2 = entryV X H H.l.last y.1 := by
    rintro ⟨f, y⟩ hy
    obtain ⟨q, a, li, se, rfl⟩ := Road.listed_spec (cc ▸ hy)
    have bq := bf f (List.fst_mem_of_mem_zipIdx a)
    have mem := fm.at a
    by_cases z : n = 0
    · subst z
      have fs : e.1.fields = [.nonces, .octets (t.rounders.sort (· ≤ ·))] := by
        rw [fields_of A.attempts, A.n, len, A.t]; obtain ⟨S, key, K, rfl⟩ | ⟨S, key, K, k, w, rfl⟩ := kinds hb <;> rfl
      rw [fs] at a
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, Prod.mk.injEq,
        List.not_mem_nil, or_false] at a
      rcases a with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
      · rw [entryV, W.holds.nonce', nonceAt, u, atN, Option.elim_some]; cases (e.2.1 j)[0]? <;> rfl
      · exact li.elim
    · rw [← met z _ mem (A.t ▸ se)]
      have fi := fm.2 _ mem
      unfold sentForm at fi; dsimp only at fi; rw [if_neg (not_not.2 se)] at fi
      cases f <;> first | exact li.elim | rfl | exact (z bq).elim | skip
      generalize atN e.2.1 j q = x at fi
      cases fi with | cons _ fi => cases fi; simp [bareOf]
  obtain ⟨H', t1, I'⟩ := take_step K hb W.holds A F (by omega) W.spread t2 (fun li => by
    obtain ⟨f, f1, f2, f3, f4⟩ := Road.listsFit G t j _ s k hG hb hj (Road.gots_eq ▸ fl) (W.lists ▸ li)
    rw [List.length_map, ← A.n, ← A.t, ← fields_of A.attempts] at f1
    obtain ⟨y, hy⟩ := Road.listed_some (m := e.2.1) (word := w) (ps := []) f1 f2 (A.t ▸ f3)
    have := t2 _ (cc ▸ hy)
    have z : n ≠ 0 := fun z => by have := W.lists; rw [W.first z, li] at this; cases this
    have ent : entryV X H H.l.last f = MoulinMajority.pack (f.entry t j) (H.l.last.entry j) := by
      have := bf f f1
      cases f <;> first | exact f2.elim | exact (z this).elim | simp only [entryV, W.holds.t', W.holds.party]
    rw [F.heard]
    show ((cutCommon e.1 e.2.2.1.common).listed j).elim 0 (fun y => MoulinMajority.unpack (y.1.entry e.1.task j) y.2) = _
    rw [cc, hy, Option.elim, this, ent, A.t, Byte.unpack_pack, W.last, f4]) fun y z => by rw [W.last, W.deal y (len ▸ z)]; rfl
  have tk : h.take n ++ [e] = h.take (n + 1) := by rw [List.take_add_one, u]; rfl
  rw [tk, ← c.next hb u u'] at I'
  refine waiting_of hG hb c hn hj u' I' (f := k' e.2.2.2 e.2.2.2.list) ?_ ?_
  · rw [← tk, Road.gots_append, PartySteps.after_append_st, fl]
    exact (PartySteps.st_after_nil _).symm ▸ pre _ _
  · have := (rest.trade (some (e.2.2.1.common, bareAt e j, n + 1))).of_eq (go ..)
    rw [tapeOf_succ]
    convert this.step t1 using 6
    · simp [List.getD_eq_getElem?_getD, u]
    · simp [ownAt, u]
end Refine.MoulinMajorityFull.Coordinator.Again
