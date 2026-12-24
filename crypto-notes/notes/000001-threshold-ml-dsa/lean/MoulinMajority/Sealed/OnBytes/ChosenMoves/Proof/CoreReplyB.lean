import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreReplyA
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
  Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinMajority.Sealed.OnBytes.Core (took' lastIn partOf echoIn lookup_at)
variable {w : Both W} {m : ℕ} {i j : Party G} {run p : ℕ} {a a' : Seat G} {o : Origin G} {v th : Dig} {H : Path G} {r : Broadcast G}
  {handed : Bool → Party G → Vals} {tags : Party G → Mac} {sm : Option Mark} {list : Listing G} {own : Bytes}

/-! # A reply after which the party sends -/
theorem guards_eq (t : Task G) : guards t = Both.eligible t := by cases t <;> rfl
theorem tags_next (a : w.At i o v H) {e} (s : w.Sent o (e :: H)) (old : ¬ isBatch o.t → ¬ Writes o.t i → H.length < 4) : i ∈ tagging o.t (H.length + 2) := by
  have mi := a.2.2.2.1
  by_cases kb : isBatch o.t
  · have st := Core.Sent.stage a.2.2.1 a.mem s
    rw [tagging_batch kb]; rw [everyone_batch kb] at mi
    unfold taggers; split_ifs with c
    · by_cases sl : o.t.slots = 0
      · rwa [signers_plain sl]
      · exact a.1 ▸ st.2.2.2.2.2.2.2.2.2.2.2.1 kb (by simp only [lock, if_pos kb, OnBytes.Core.lockAt, if_neg sl, List.length_cons]; omega)
    · exact mi
  by_cases wr : Writes o.t i
  · generalize o.t = t at *
    cases t with
    | batch => exact (kb rfl).elim
    | keygen ρ => rw [tagging_keygen]; exact everyone_keygen ρ ▸ mi
    | reshare =>
      unfold tagging; dsimp only; split_ifs
      exacts [wr.resolve_left nofun, mi]
  · rwa [tagging_early kb (by have := old kb wr; omega)]
namespace Both
section
variable {N L dS dB dr} (V : w.Wider N L dS) (fo : Follows i o a) (at' : w.At i o a.proc.th H) (dp : a.proc.depth = H.length + 1) (mem : i ∈ tagging o.t (H.length + 1))
  (rp : (.inl (partOf a.proc i handed tags sm own), list i) ∈ N.seen) (rv : (.inl (viewAt a r list), th) ∈ N.seen)
include V fo at' dp mem rp rv
theorem At.next : (w.ext N L dS dB dr).At i o th ((r, handed, th) :: H) := by
  obtain ⟨p₁, p₂, p₃, p₄, ⟨κ, p₅, p₆⟩, p₇⟩ := at'.ext V (dB := dB) (dr := dr)
  exact ⟨p₁, p₂, p₃, p₄, ⟨κ, p₅, .next r handed tags sm _ th p₆ (by show (_, only _ _ _) ∈ _; rw [p₁, only, if_pos (by rw [dp, fo.1]; exact mem)]; exact rp) rv⟩, p₇⟩
end
theorem Passed.next (at' : w.At i o v H) (mem : i ∈ tagging o.t (H.length + 1)) (q : isBatch o.t → r.request.1 = []) (sn : w.Sent o H) (op : w.Open i o v H)
    (ts : w.Tests i o v r handed H) : w.Passed i o ((r, handed, th) :: H) := fun e H₀ u => by
  obtain ⟨rfl, rfl⟩ := List.cons.inj u
  rw [at'.before]; exact ⟨mem, q, sn, op, ts⟩
variable {new : Seen G} {ks : List (Dig × Bool)}
/-- The message after the reply, where the game has taken a write already. -/
theorem Inv.sent_end (hG : G.Ok) (sd : Sound w.g) (h : w.Inv m) (hi : i ∉ G.corrupt) (hl : (w.S.desk i).procs p = some a) (ok : w.ProcOk i a a')
    (lv : a.proc.live) (wt : a.proc.waits) (A : w.s.Good) (A' : Seen.Apart (new ++ w.s.seen)) (tr : True' w.g new []) (no : ∀ c v, (.inr (.inr (.inl c)), v) ∉ new)
    (kd : ∀ y ∈ ks, y ∈ w.s.kinds ∨ Kind (new ++ w.s.seen) y.1 y.2) (at' : w.At i o a.proc.th H)
    (rp : (.inl (partOf a.proc i handed tags sm own), list i) ∈ new ++ w.s.seen) (rv : (.inl (viewAt a r list), th) ∈ new ++ w.s.seen)
    (q : isBatch o.t → r.request.1 = []) (op : w.Open i o a.proc.th H) (ts : w.Tests i o a.proc.th r handed H) {H'} (eH : H' = (r, handed, th) :: H) (sn₁ : w.Sent o H')
    {μ'} (sd' : Shade (w.A o H').2 μ') (sf' : ¬ isBatch o.t → ∀ b ∈ μ'.batch, b.own.streams = shift w.g w.K o)
    {y' : Option (KeyInfo × Vals)} (ey : y'.map (·.1) = (w.wrote o H').map (·.1)) (st : (w.wrote o H').isSome → o.x.rid ∈ w.B.stored)
    {mk} (hm : ∀ x, x ∈ mk ↔ i ∈ echoOf (w.A o H').2 ∧ ∃ k, x = (o.ring k, i, k, th, W.said (faceOf (w.A o H').2 0) i ((w.msg o H').entry k))) {x₀} :
    let a'' := w.B.mended i a'; let q := took' a.proc th r (w.A o H').2; let c := goneOn i a q; let c' := goneOn i a'' (took' a''.proc th r μ')
    let S := tagging o.t (H.length + 2); let y := bytesAt W w.g w.K o H' th
    let s' := Mid.closed w.g true i o.ring { noted w.s (kinded w.s new ks) with made := mk ++ w.s.made } .view th S y
    let wd := Word.sealed (s'.sealedAt w.g true i o.ring .view th S (lastAt i q) y)
    let rc := (w.wrote o H').map (recordOf a.ring); let rc' := y'.map (recordOf a''.ring)
    let ev : Event (layered W) := .step i run x₀ ⟨wd, [], some (a.proc.t, a.proc.rid, a.proc.age), rc.map (·.1), (nameOf i c rc).1, none, (nameOf i c rc).2⟩ []
    Budget (w.S.log.add ev) → ∃ B, ∃ σ : Under G, (∀ k l, acts w.g (ChosenMoves.sealing i ⟨aged a'' c', handed, (rc.map (·.1)).isSome⟩) (shell w.B k l) w.σ = .pure ((wd, shell B k l), σ)) ∧
      Inv ⟨w.g, ⟨w.S.log.add ev, update w.S.desk i (placed (w.S.desk i) p (some (aged a c)) (titled c rc))⟩, s',
        shell B (w.booked i p (aged a'' c') (titled c' rc')).desk (w.B.log.add ev), σ.1, σ.2.1, σ.2.2.1, σ.2.2.2, w.fedX, w.opened⟩ m := by
  intro a'' q₀ c c' S y s' wd rc rc' ev bu
  subst eH
  let H' : Path G := (r, handed, th) :: H
  obtain ⟨o₀, H₀, fo, es, -, a₀, -, kn, ps, -, -, sn, age, dp, -, -, mem, -, old⟩ := ok.waiting lv wt
  obtain ⟨rfl, rfl⟩ := At.same A.1 h.static.seen at' a₀
  rw [fo.1] at mem old
  have er : a.proc.rid = o.x.rid := by rw [← fo.2.1]; rfl
  have sh : Shadow a a'' := ok.1.mended w.B
  have st₁ := Core.Sent.stage at'.2.2.1 at'.mem sn₁
  have V := h.wide (i := i) (p := p) (run := run) (x := x₀) (wd := ⟨wd, [], some (a.proc.t, a.proc.rid, a.proc.age), rc.map (·.1), (nameOf i c rc).1, none, (nameOf i c rc).2⟩) (y := titled c rc) (ks := ks) A' tr
  let w₀ := w.grown i p (kinded w.s new ks) ev (titled c rc) (titled c' rc')
  have at₀ : w₀.At i o th H' := At.next V fo at' dp mem rp rv
  have ps₀ : w.Passed i o H' := Passed.next at' mem q sn op ts
  have sto : w₀.Stores := by
    rcases wr : w.wrote o H' with _ | u
    · have e₁ : rc = none := congrArg (Option.map _) wr
      have e₂ : rc' = none := by rw [wr, Option.map_none, Option.map_eq_none_iff] at ey; exact congrArg (Option.map _) ey
      refine h.stores_ext V (recs_same _ (by rw [e₁]; exact List.append_nil _)) (recs_same _ (by rw [e₂]; exact List.append_nil _)) (stored_step (by rw [e₁]; rfl))
    · obtain ⟨u', e', e₃⟩ := Option.map_eq_some_iff.1 (ey.trans (congrArg (Option.map _) wr))
      have e₁ : rc = some (recordOf a.ring u) := congrArg (Option.map _) wr
      have e₂ : rc' = some (recordOf a''.ring u') := congrArg (Option.map _) e'
      have len := (st₁.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [show Core.wrote w.g w.K o _ = _ from wr]; rfl)).2
      have ne : H ≠ [] := fun c => by subst c; revert len; cases o.t <;> simp [writeK]
      refine h.recorded (e := (r, handed, th)) hG ⟨at', ne, sn, op, ts⟩ wr (st (by rw [wr]; rfl)) A ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ _ _ _ a => a.ext V) (fun _ _ _ _ a => a) (fun _ _ _ a => a)
        ⟨at₀, ps₀⟩ rfl (by rw [e₁]; rfl) (fun j n => ⟨congrArg _ (update_of_ne n ..), congrArg _ (update_of_ne n ..)⟩) (share' := u'.2) ⟨?_, ?_⟩
      · show (update w.S.desk i (placed (w.S.desk i) p none (titled c rc)) i).named = _
        rw [update_self, e₁, ← fo.2.2]; rfl
      · show (update w.B.desk i (placed (w.mendedDesk i) p none (titled c' rc')) i).named = _
        rw [update_self, e₂, ← fo.2.2, ← sh.1, ← show u'.1 = u.1 from e₃]; rfl
  have h₀ : w₀.Inv m := h.grow V (h.kinds no kd V) sto
  have A₀ : w₀.s.Good := ⟨A', A.2⟩
  obtain ⟨ag', lin⟩ := h.stepped (y' := titled c' rc') hl ok lv wt V
  have bs : (w.A o H').2.batch.isSome := st₁.2.2.2.2.1
  have d₁ : q₀.depth = H.length + 2 := by simp [q₀, Proc.depth, took', show (w.A o ((r, handed, th) :: H)).2.batch.isSome from bs, ps]
  have s₃ : aged a c = { c with proc.age := a.proc.age + 1 } := by rw [aged, if_neg (show c.proc.depth ≠ 0 by rw [show c.proc.depth = _ from d₁]; omega)]
  have mem₁ := tags_next at' sn₁ old
  let f : Formed G := ⟨aged a'' c', handed, (rc.map (·.1)).isSome⟩
  have sf : Shadow (aged a c) f.seat := (sh.aged (sh.gone (sh.2.2.took sd'))).1
  obtain ⟨t₁, t₂, -, t₄, t₅, t₆⟩ := sf.task (i := i)
  have fl : decide (¬ f.seat.proc.live) = lastAt i q₀ := by rw [t₅]; show decide (¬ (decide (¬ lastAt i q₀) = true)) = _; cases lastAt i q₀ <;> rfl
  have ff : Follows i o f.seat := ⟨t₁.trans fo.1, t₆.trans fo.2.1, sf.1.trans fo.2.2⟩
  have ks' : s'.keys = w.K := closed_keys _
  have zs : s'.seen = new ++ w.s.seen := closed_seen _
  have fin {B} {σ : Under G} (eB : B.desk = w₀.B.desk) (sa : ∀ c, c.1 ≠ th → B.said.lookup c = w.B.said.lookup c)
      (I : Inv { w₀ with s := s', B := B, d := σ.1, z := σ.2.1, u := σ.2.2.1, used := σ.2.2.2 } m) :
      Inv ⟨w.g, ⟨w.S.log.add ev, update w.S.desk i (placed (w.S.desk i) p (some (aged a c)) (titled c rc))⟩, s',
        shell B (w.booked i p (aged a'' c') (titled c' rc')).desk (w.B.log.add ev), σ.1, σ.2.1, σ.2.2.1, σ.2.2.2, w.fedX, w.opened⟩ m := by
    let w₁ : Both W := { w₀ with s := s', B := B, d := σ.1, z := σ.2.1, u := σ.2.2.1, used := σ.2.2.2 }
    have up {o v H} : w₁.At i o v H ↔ w₀.At i o v H := by
      show At { w₀ with s := Mid.closed .. } i o v H ↔ _
      unfold Mid.closed; split_ifs <;> rfl
    have eA {o H} : w₁.A o H = w.A o H := congrArg (runAt W w.g · o H) ks'
    have sends : s'.sends = w.s.sends := by show Mid.sends (Mid.closed ..) = _; unfold Mid.closed; split_ifs <;> rfl
    have g' := (I.seals.gave .view th i).1 (closed_gave.2 (.inl rfl))
    obtain ⟨f₁, e₄⟩ := Option.isSome_iff_exists.1 g'
    obtain ⟨o₁, r₁, H₁, a₂, p₂, k₂, -⟩ := I.records.view _ _ f₁ e₄
    obtain ⟨rfl, eH⟩ := At.same A' h₀.static.seen at₀ (up.1 a₂)
    rw [← eH] at p₂
    have := I.seat (p := p) (by show s'.seen.Apart; rwa [zs]) hi (a := aged a c) (a' := f.seat) ⟨sf, ok.2.1, ok.2.2.1, by
      show _ ∈ s'.seen; rw [zs]; exact List.mem_append_right _ ok.2.2.2.1, trivial,
      fun lv₁ => .inr ⟨o, H', fo, es, fun kb b mb => by show _ = shift w.g s'.keys o; rw [ks']; exact sf' kb b mb, up.2 at₀, p₂, k₂, congrArg (r :: ·) ps, ?_⟩⟩ ?_
    · have eL : B.log = w.B.log.add ev := I.static.log.symm.trans (congrArg (·.add ev) h.static.log)
      simp only [seated, eB, w₀, grown, Both.ext, update_self, update_idem] at this
      rw [show shell B _ (w.B.log.add ev) = shell B _ B.log by rw [eL]]; exact this
    · rw [s₃] at lv₁ ⊢
      have nl : ¬ lastAt i q₀ := of_decide_eq_true lv₁
      refine ⟨ag', .inl ⟨eA.symm ▸ rfl, ?_, congrArg (· + 1) age, nofun, fun _ => g', fo.1.symm ▸ mem₁, fun kb n u => nl ?_, fun kb n => ?_⟩⟩
      · show Core.Sent W w.g s'.keys o H'; rw [ks']; exact sn₁
      · exact (if_pos kb).trans (decide_eq_true ⟨n, u⟩)
      · have lt := old (fo.1 ▸ kb) (fo.1 ▸ n)
        by_contra ge
        refine nl ((if_neg kb).trans (decide_eq_true ⟨?_, fun u => n (.inr u), by rw [d₁]; simp [H'] at ge; omega⟩))
        have n' : ¬ Writes q₀.t i := n
        have kb' : ¬ isBatch q₀.t := kb
        revert n' kb'; cases q₀.t <;> simp [Writes, isBatch]
    · rw [s₃]
      intro v₀ o' th' H₁ c₁ ts msg bg s l _ _ e lt
      have u : (Sum.inl (.opening th' ts msg), v₀) ∈ new ++ w.s.seen := zs ▸ bg.2.2.2.2.2.2.2
      have ne : v₀ ≠ th := fun e => by subst e; cases A'.eq u rv
      have := (lin (show (ages w₀.S.log i a.proc.rid).Nodup by rw [show a.proc.rid = o'.x.rid from e]; exact l)).1 v₀ o' th' H₁ ts msg (up.1 bg.1) u
        (by rw [← sa (v₀, i) ne]; exact s) e.symm
      exact (Nat.not_lt.2 this lt).elim
  by_cases again : w.B.Gave .view th i
  · obtain ⟨f₁, e₄⟩ := Option.isSome_iff_exists.1 again
    obtain ⟨o₁, r₁, H₁, a₂, -, -, -, -, -, -, -, -, -, -, -, -, -, se, -⟩ := h₀.records.view _ _ f₁ e₄
    obtain ⟨rfl, eH⟩ := At.same A' h₀.static.seen at₀ a₂
    rw [← eH] at se
    have I := h₀.remade (new := mk) fun x mx => by
      obtain ⟨ec, k, rfl⟩ := (hm x).1 mx
      exact h₀.tags.given i o th H' at₀ again ec k
    have cl : s' = { noted w.s (kinded w.s new ks) with made := mk ++ w.s.made } := if_pos ((h.seals.gave ..).2 again)
    refine ⟨w₀.B, w.σ, fun k l => ?_, fin rfl (fun _ _ => rfl) (cl ▸ I)⟩
    show acts w.g (ChosenMoves.sealing i f) _ _ = _
    rw [sealing_on, show f.seat.proc.th = th from t₂, ff.1, show f.seat.proc.depth = H.length + 2 from sf.public.1.trans d₁]
    refine (acts_then _ (acts_get ..)).trans ((acts_then _ (acts_marking (b := shell w.B k l) (K := w.K) h.static.shown ..)).trans ?_)
    refine (acts_neg (by exact not_not.2 again)).trans ((acts_then _ (acts_get ..)).trans ((acts_pure ..).trans ?_))
    rw [show marks (shell w.B k l) w.g w.K i .view th (tagging o.t (H.length + 2)) f = shell w.B k l from if_pos again,
      show (shell w.B k l).sent.lookup (th, i) = _ from se, fl, ff.2.2]
    simp only [wd, sealed_at, ks']
    rw [cl, show (shell w.B k l).fresh = w.s.fresh from h.seals.fresh.symm]
    rfl
  · obtain ⟨g, hg, ln⟩ := good_party (L := w.S.log.add ev) (fun j => by have := h₀.static.bad j; rwa [← h₀.static.log] at this) bu (ran_step rfl)
    have snd : w₀.Sending i o th r H f mk := ⟨at₀, ps₀, kn, sn₁, mem₁, fun k u => er ▸ ag' k (by omega), ff, sf', t₂, t₄.trans (congrArg (r :: ·) ps), sd',
      by show ((rc.map _).isSome) = _; simp only [rc, Option.isSome_map]; rfl, fun u => st (by simpa only [f, rc, Option.isSome_map] using u), again,
      fun l => have l' : w₀.Line i a.proc.rid := by rw [er]; exact l
        ⟨er ▸ (lin l').2.1, fun v' o' H₁ g a₁ e => by have := (lin l').2.2 v' o' H₁ g a₁ (e.trans er.symm); omega⟩,
      ⟨g, by rw [guards_eq, ← fo.1]; exact hg, er ▸ ln⟩, hm⟩
    obtain ⟨B, σ, eB, -, sa, T, I⟩ := h₀.sealing (w := w₀) hG sd A₀ snd
    rw [fl] at T
    exact ⟨B, σ, fun k l => T k l, fin eB sa I⟩
end Both
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Core
