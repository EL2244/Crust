import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreDeposit
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf lastOf echoAt quickAt bodyAt Same)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinHelped.Sealed.OnBytes.Core (took' lastIn partOf echoIn lookup_at termed lockAt)
variable {w : Both W} {m : ℕ} {i j : Party G} {run p : ℕ} {a a' : Seat G} {o : Origin G} {v th : Dig} {H : Path G} {r : Broadcast G}
  {handed : Bool → Party G → Vals} {tags : Party G → Mac} {sm : Option Mark} {list : Listing G} {own : Bytes}

/-! # A reply after which the party sends -/
theorem guards_eq (t : Task G) : guards t = Both.eligible t := by cases t <;> rfl
theorem tags_next (a : w.At i o v H) (late : isBatch o.t → lockAt o.t < H.length + 2 → i ∈ o.t.holders) (old : ¬ isBatch o.t → ¬ Writes o.t i → H.length < 4) :
    i ∈ tagging o.t (H.length + 2) := by
  have mi := a.2.2.2.1
  by_cases kb : isBatch o.t
  · rw [tagging_batch kb]; rw [everyone_batch kb] at mi
    unfold taggers; split_ifs with c
    · by_cases sl : o.t.slots = 0
      · rwa [holders_plain sl]
      · exact late kb (by simp only [lockAt, if_neg sl]; omega)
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
/-- Party i seals on th, for the first time or again. -/
theorem Inv.sealed (hG : G.Ok) (sd : Sound w.g) (h : w.Inv m) (A : w.s.Good) {f : Formed G} {mk} {H'} (eH : H' = (r, f.handed, th) :: H) (at' : w.At i o th H')
    (ps : w.Passed i o H') (kn : w.Known o) (sn : w.Says o H') (mem : i ∈ tagging o.t (H.length + 2)) (ag : w.Aged i o.x.rid (H.length + 2))
    (ff : Follows i o f.seat) (sf : w.Shifted o f.seat) (fv : f.seat.proc.th = th) (fp : f.seat.proc.past = H'.map (·.1)) (sh : Shade (w.A o H').2 f.seat.proc.memory)
    (dp : f.seat.proc.depth = H.length + 2) (fw : f.wrote = (w.wrote o H').isSome) (st : f.wrote → o.x.rid ∈ w.B.stored)
    (top : w.Line i o.x.rid → ¬ w.B.Gave .failed o.x.rid i ∧ ∀ v' o' H', w.B.Gave .view v' i → w.At i o' v' H' → o'.x.rid = o.x.rid → H'.length ≤ H.length)
    (good : ∃ g ∈ guards o.t \ G.corrupt, w.Line g o.x.rid) (hm : ∀ x, x ∈ mk ↔ i ∈ echoAt (w.A o H').2 ∧ ∃ k, x = (o.ring k, i, k, th, W.said (faceOf (w.A o H').2 0) i ((w.word o H').entry k)))
    {la : Bool} (fl : decide (¬ f.seat.proc.live ∨ OnBytes.ready f.seat.proc.memory) = la) :
    let S := tagging o.t (H.length + 2); let y := bytesAt W w.g w.K o H' th
    let s' := Mid.closed w.g true i o.ring { w.s with made := mk ++ w.s.made } .view th S y
    ∃ B, ∃ σ : Under G, B.desk = w.B.desk ∧ B.spoke = w.B.spoke ∧ (∀ c, c.1 ≠ th → B.said.lookup c = w.B.said.lookup c) ∧
      (∀ k l, acts w.g (ChosenMoves.sealing i f) (shell w.B k l) w.σ = .pure ((.sealed (s'.sealedAt w.g true i o.ring .view th S la y), shell B k l), σ)) ∧
      Inv { w with s := s', B := B, d := σ.1, z := σ.2.1, u := σ.2.2.1, used := σ.2.2.2 } m := by
  intro S y s'
  have ks' : s'.keys = w.K := closed_keys _
  by_cases again : w.B.Gave .view th i
  · obtain ⟨f₁, e₄⟩ := Option.isSome_iff_exists.1 again
    obtain ⟨o₁, r₁, H₁, a₂, -, -, -, -, -, -, -, -, -, -, -, -, -, se, -⟩ := h.records.view _ _ f₁ e₄
    obtain ⟨rfl, eH₁⟩ := At.same A.1 h.static.seen at' a₂
    rw [← eH₁, show H'.length + 1 = H.length + 2 by rw [eH]; rfl] at se
    have I := h.remade (new := mk) fun x mx => by
      obtain ⟨ec, k, rfl⟩ := (hm x).1 mx
      exact h.tags.given i o th H' at' again ec k
    have cl : s' = { w.s with made := mk ++ w.s.made } := if_pos ((h.seals.gave ..).2 again)
    refine ⟨w.B, w.σ, rfl, rfl, fun _ _ => rfl, fun k l => ?_, cl ▸ I⟩
    rw [sealing_on, fv, ff.1, dp]
    refine (acts_then _ (acts_get ..)).trans ((acts_then _ (acts_marking (b := shell w.B k l) (K := w.K) h.static.shown ..)).trans ?_)
    refine (acts_neg (by exact not_not.2 again)).trans ((acts_then _ (acts_get ..)).trans ((acts_pure ..).trans ?_))
    rw [show marks (shell w.B k l) w.g w.K i .view th (tagging o.t (H.length + 2)) f = shell w.B k l from if_pos again,
      show (shell w.B k l).sent.lookup (th, i) = _ from se, fl, ff.2.2]
    simp only [sealed_at, ks']
    rw [cl, show (shell w.B k l).fresh = w.s.fresh from h.seals.fresh.symm]
    rfl
  · subst eH
    obtain ⟨B, σ, eB, -, sp, sa, T, I⟩ := h.sealing hG sd A ⟨at', ps, kn, sn, mem, ag, ff, sf, fv, fp, sh, fw, st, again, top, good, hm⟩
    rw [fl] at T
    exact ⟨B, σ, eB, sp, sa, fun k l => T k l, I⟩
/-- After the seal the process takes its place again. No phase of its session has opened at its line. -/
theorem Inv.reseat {N ev rc rc'} (hi : i ∈ G.corrupt → False) (el : w.S.log = w.B.log) {s₀ : Mid G} {mk S y B} {σ : Under G} {c c' : Seat G} {n} :
    let w₀ : Both W := { w.grown i p N ev rc rc' with s := s₀ }; let s' := Mid.closed w.g true i o.ring { s₀ with made := mk ++ s₀.made } .view th S y
    let w₁ : Both W := { w₀ with s := s', B := B, d := σ.1, z := σ.2.1, u := σ.2.2.1, used := σ.2.2.2 }
    w₀.Inv m → s₀.seen.Apart → w₀.At i o th H → c.proc.rid = o.x.rid → (isBatch o.t → n ≤ lockAt o.t + 2) →
    (w₀.Line i o.x.rid → ∀ v' o' H', w₀.B.Gave .view v' i → w₀.At i o' v' H' → o'.x.rid = o.x.rid → H'.length + 1 ≤ n) →
    B.desk = w₀.B.desk → B.spoke = w₀.B.spoke → (∀ c, c.1 ≠ th → B.said.lookup c = w₀.B.said.lookup c) → w₁.Inv m →
    (w₁.At i o th H → w₁.Passed i o H → w₁.Known o → w₁.B.Gave .view th i → w₁.ProcOk i c c') →
    Inv ⟨w.g, ⟨w.S.log.add ev, update w.S.desk i (placed (w.S.desk i) p (some c) rc)⟩, s',
      shell B (w.booked i p c' rc').desk (w.B.log.add ev), σ.1, σ.2.1, σ.2.2.1, σ.2.2.2, w.fedX, w.opened, w.fedY, w.told⟩ m := by
  intro w₀ s' w₁ h₀ A at₀ er short lin eB sp sa I ok
  have ks' : s'.keys = s₀.keys := closed_keys _
  have zs : s'.seen = s₀.seen := closed_seen _
  have up {o v H} : w₁.At i o v H ↔ w₀.At i o v H := by
    show At { w₀ with s := Mid.closed .. } i o v H ↔ _
    unfold Mid.closed; split_ifs <;> rfl
  have g' := (I.seals.gave .view th i).1 (closed_gave.2 (.inl rfl))
  obtain ⟨f₁, e₄⟩ := Option.isSome_iff_exists.1 g'
  obtain ⟨o₁, r₁, H₁, a₂, p₂, k₂, -⟩ := I.records.view _ _ f₁ e₄
  obtain ⟨rfl, eH⟩ := At.same A h₀.static.seen at₀ (up.1 a₂)
  rw [← eH] at p₂
  have shut {k v₀ o' th' H₁ c₁ ts msg} (bg : w₁.Began i k v₀ o' th' H₁ c₁ ts msg) (op : w₀.Opened k v₀ i) (l : w₀.Line i o'.x.rid) (e : c.proc.rid = o'.x.rid) : False :=
    h₀.unopened A at₀ (lin (er ▸ e ▸ l)) short op (up.1 bg.1) (zs ▸ bg.seen)
      (by have := bg.2.2.2.2.2.1; rwa [Both.A, show Both.K w₁ = w₀.K from ks'] at this) (e.symm.trans er)
  have := I.seat (p := p) (by show s'.seen.Apart; rwa [zs]) hi (ok (up.2 at₀) p₂ k₂ g') ⟨fun k v₀ o' th' H₁ c₁ ts msg bg op l _ _ e _ => (shut bg ?_ l e).elim,
    fun v v₀ o' th' H₁ c₁ ts msg Y s bg sm l _ _ e _ => (shut bg ?_ l e).elim⟩
  · have eL : B.log = w.B.log.add ev := I.static.log.symm.trans (congrArg (·.add ev) el)
    simp only [seated, eB, w₁, w₀, grown, Both.ext, update_self, update_idem] at this
    rw [show shell B _ (w.B.log.add ev) = shell B _ B.log by rw [eL]]; exact this
  · cases k
    · have ne : v₀ ≠ th := fun u => by subst u; exact at₀.ne_led A (zs ▸ bg.seen) .first
      have o' : (B.said.lookup (v₀, i)).isSome := op
      rw [sa (v₀, i) ne] at o'; exact o'
    · exact (congrArg (fun l => (List.lookup (v₀, i) l).isSome = true) sp).mp op
  · obtain ⟨f₁, u₁⟩ := Option.isSome_iff_exists.1 s
    obtain ⟨v₁, _, _, _, _, _, _, _, _, b₁, o₁, sm₁, -⟩ := I.pads.record v i f₁ u₁
    obtain ⟨rfl, -⟩ := Summed.one (by show s'.seen.Apart; rwa [zs]) b₁.seen bg.seen sm₁ sm
    exact (congrArg (fun l => (List.lookup (v₁, i) l).isSome = true) sp).mp o₁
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
        shell B (w.booked i p (aged a'' c') (titled c' rc')).desk (w.B.log.add ev), σ.1, σ.2.1, σ.2.2.1, σ.2.2.2, w.fedX, w.opened, w.fedY, w.told⟩ m := by
  intro a'' q₀ c c' S y s' wd rc rc' ev bu
  subst eH
  let H' : Path G := (r, handed, th) :: H
  obtain ⟨o₀, H₀, fo, es, -, a₀, -, kn, ps, -, -, sn, age, dp, -, -, mem, -, old, nq⟩ := ok.waiting lv wt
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
  have mem₁ := tags_next at' (fun kb l => at'.1 ▸ st₁.2.2.2.2.2.2.2.2.2.2.2.1 kb (by rw [lock, if_pos kb]; exact l)) old
  let f : Formed G := ⟨aged a'' c', handed, (rc.map (·.1)).isSome⟩
  have sf : Shadow (aged a c) f.seat := (sh.aged (sh.gone (sh.2.2.took sd'))).1
  obtain ⟨t₁, t₂, -, t₄, t₅, t₆⟩ := sf.task (i := i)
  have nr : OnBytes.ready f.seat.proc.memory = false := sf.public.2.2.1.trans (Bool.eq_false_iff.2 st₁.2.2.2.1)
  have fl : decide (¬ f.seat.proc.live ∨ OnBytes.ready f.seat.proc.memory) = lastAt i q₀ := by
    rw [t₅, nr]; show decide (¬ (decide (¬ lastAt i q₀) = true) ∨ _) = _; by_cases u : lastAt i q₀ <;> simp [u]
  have ff : Follows i o f.seat := ⟨t₁.trans fo.1, t₆.trans fo.2.1, sf.1.trans fo.2.2⟩
  have ks' : s'.keys = w.K := closed_keys _
  have zs : s'.seen = new ++ w.s.seen := closed_seen _
  have sends : s'.sends = w.s.sends := by show Mid.sends (Mid.closed ..) = _; unfold Mid.closed; split_ifs <;> rfl
  obtain ⟨g, hg, ln⟩ := good_party (L := w.S.log.add ev) (fun j => by have := h₀.static.bad j; rwa [← h₀.static.log] at this) bu (ran_step rfl)
  have lin' (l : w₀.Line i o.x.rid) := lin (show w₀.Line i a.proc.rid by rw [er]; exact l)
  obtain ⟨B, σ, eB, sp, sa, T, I⟩ := h₀.sealed (w := w₀) (f := f) (mk := mk) hG sd A₀ rfl at₀ ps₀ kn (.inl sn₁) mem₁ (fun k u => er ▸ ag' k (by omega)) ff sf' t₂
    (t₄.trans (congrArg (r :: ·) ps)) sd' (sf.public.1.trans d₁) (by show ((rc.map _).isSome) = _; simp only [rc, Option.isSome_map]; rfl)
    (fun u => st (by simpa only [f, rc, Option.isSome_map] using u))
    (fun l => ⟨er ▸ (lin' l).1, fun v' o' H₁ g a₁ e => by have := (lin' l).2 v' o' H₁ g a₁ (e.trans er.symm); omega⟩)
    ⟨g, by rw [guards_eq, ← fo.1]; exact hg, er ▸ ln⟩ (by have := hm; rwa [← (at'.word sn₁).1, ← (at'.word sn₁).2] at this) fl
  refine ⟨B, σ, T, Inv.reseat (N := kinded w.s new ks) (n := a.proc.age) hi h.static.log h₀ A' at₀ er (fun kb => ?_) (fun l v' o' H₁ g a₁ e => (lin' l).2 v' o' H₁ g a₁ (e.trans er.symm)) eB sp sa I
    fun a₁ p₁ k₁ g' => ⟨sf, ok.2.1, ok.2.2.1, by
      show _ ∈ s'.seen; rw [zs]; exact List.mem_append_right _ ok.2.2.2.1, trivial,
      fun lv₁ => .inr ⟨o, H', fo, es, fun kb b mb => by show _ = shift w.g s'.keys o; rw [ks']; exact sf' kb b mb, a₁, p₁, k₁, congrArg (r :: ·) ps, ?_⟩⟩⟩
  · have := (Core.Sent.stage at'.2.2.1 at'.mem sn).2.2.1 kb
    rw [lock, if_pos kb] at this; omega
  rw [s₃] at lv₁ ⊢
  have nl : ¬ lastAt i q₀ := of_decide_eq_true lv₁
  refine ⟨ag', .inl ⟨congrArg (fun K => (runAt W w.g K o H').2) ks'.symm, ?_, congrArg (· + 1) age, nofun, fun _ => g', fo.1.symm ▸ mem₁, fun kb n u => nl ?_, fun kb n => ?_, nq⟩⟩
  · show Core.Sent W w.g s'.keys o H'; rw [ks']; exact sn₁
  · exact (if_pos kb).trans (decide_eq_true ⟨n, u⟩)
  · have lt := old (fo.1 ▸ kb) (fo.1 ▸ n)
    by_contra ge
    refine nl ((if_neg kb).trans (decide_eq_true ⟨⟨?_, fun u => n (.inr u)⟩, by rw [d₁]; simp [H'] at ge; omega⟩))
    have n' : ¬ Writes q₀.t i := n
    have kb' : ¬ isBatch q₀.t := kb
    revert n' kb'; cases q₀.t <;> simp [Writes, isBatch]
/-- The deposit after the last reply of a batch. -/
theorem Inv.deposit_end (hG : G.Ok) (sd : Sound w.g) (h : w.Inv m) (hi : i ∉ G.corrupt) (hl : (w.S.desk i).procs p = some a) (ok : w.ProcOk i a a')
    (lv : a.proc.live) (wt : a.proc.waits) (A : w.s.Good) (A' : Seen.Apart (new ++ w.s.seen)) (tr : True' w.g new []) (no : ∀ c v, (.inr (.inr (.inl c)), v) ∉ new)
    (kd : ∀ y ∈ ks, y ∈ w.s.kinds ∨ Kind (new ++ w.s.seen) y.1 y.2) (at' : w.At i o a.proc.th H)
    (rp : (.inl (partOf a.proc i handed tags sm own), list i) ∈ new ++ w.s.seen) (rv : (.inl (viewAt a r list), th) ∈ new ++ w.s.seen)
    (q : isBatch o.t → r.request.1 = []) (op : w.Open i o a.proc.th H) (ts : w.Tests i o a.proc.th r handed H) {H'} (eH : H' = (r, handed, th) :: H)
    (bt : isBatch o.t) (rd : OnBytes.ready (w.A o H').2) {μ' b b' pl} (sd' : Shade (w.A o H').2 μ') (eb : (w.A o H').2.phases 0 = some b) (res : b.result.join = some pl)
    (eb' : μ'.phases 0 = some b') (ev : v = base w.g (.hash (.deposit o.x.rid (slotted pl.maskedKey)))) (rd₀ : (.inl (.deposit o.x.rid (slotted pl.maskedKey)), v) ∈ new ++ w.s.seen)
    {x₀ d z} (ed₀ : does w.g true true true true i (.old o.ring (.deposit o.x.rid v o.t.holders)) (noted w.s (kinded w.s new ks)) = d)
    (ez₀ : does w.g true true true true i (.old o.ring (.close .view th (tagging o.t (H.length + 2)) true
      ((took' a.proc th r (w.A o H').2).bytes i (formOf W) (if i ∈ o.t.signers then {} else { sum := termOn i b pl d.1 }) 0 0))) d.2 = z) :
    let a'' := w.B.mended i a'; let q := took' a.proc th r (w.A o H').2
    let c : Seat G := { a with proc := termed q b (termOn i b pl d.1) }; let c' : Seat G := { a'' with proc := termed (took' a''.proc th r μ') b' (termOn i b' pl 0) }
    let ev : Event (layered W) := .step i run x₀ ⟨.sealed z.1, [], some (a.proc.t, a.proc.rid, a.proc.age), none, [], none, []⟩ []
    Budget (w.S.log.add ev) → ∃ B, ∃ σ : Under G, (∀ k l, acts w.g (ChosenMoves.sealing i ⟨aged a'' c', handed, false⟩) (shell w.B k l) w.σ = .pure ((.sealed z.1, shell B k l), σ)) ∧
      Inv ⟨w.g, ⟨w.S.log.add ev, update w.S.desk i (placed (w.S.desk i) p (some (aged a c)))⟩, z.2,
        shell B (w.booked i p (aged a'' c')).desk (w.B.log.add ev), σ.1, σ.2.1, σ.2.2.1, σ.2.2.2, w.fedX, w.opened, w.fedY, w.told⟩ m := by
  intro a'' q₀ c c' ev₀ bu
  subst eH
  let H' : Path G := (r, handed, th) :: H
  obtain ⟨o₀, H₀, fo, es, -, a₀, -, kn, ps, -, -, sn, age, dp, -, -, mem, -, -, nq⟩ := ok.waiting lv wt
  obtain ⟨rfl, rfl⟩ := At.same A.1 h.static.seen at' a₀
  rw [fo.1] at mem
  have er : a.proc.rid = o.x.rid := by rw [← fo.2.1]; rfl
  have xi : o.x.i = i := at'.1
  have sh : Shadow a a'' := ok.1.mended w.B
  obtain ⟨ln, -, -, qt, np, hold, -⟩ := ready_stage at'.2.2.1 at'.mem sn rd
  rw [xi] at hold
  have V := h.wide (i := i) (p := p) (run := run) (x := x₀) (wd := ⟨.sealed z.1, [], some (a.proc.t, a.proc.rid, a.proc.age), none, [], none, []⟩) (y := none) (ks := ks) A' tr
  let w₀ := w.grown i p (kinded w.s new ks) ev₀
  have at₀ : w₀.At i o th H' := At.next V fo at' dp mem rp rv
  have ps₀ : w.Passed i o H' := Passed.next at' mem q sn op ts
  have h₀ : w₀.Inv m := h.grow V (h.kinds no kd V) (h.stores_grown V rfl)
  have A₀ : w₀.s.Good := ⟨A', A.2⟩
  obtain ⟨ag', lin⟩ := h.stepped (y' := none) hl ok lv wt V
  have lin' (l : w₀.Line i o.x.rid) := lin (show w₀.Line i a.proc.rid by rw [er]; exact l)
  obtain ⟨g, hg, lg⟩ := good_party (L := w.S.log.add ev₀) (fun j => by have := h₀.static.bad j; rwa [← h₀.static.log] at this) bu (ran_step rfl)
  have good : ∃ g ∈ guards o.t \ G.corrupt, w₀.Line g o.x.rid := ⟨g, by rw [guards_eq, ← fo.1]; exact hg, er ▸ lg⟩
  have mk : maskedOf b = pl.maskedKey := by rw [maskedOf, OnBytes.Core.maskedOf, res]; rfl
  obtain ⟨sv, nm, ln', h₁⟩ := h₀.deposited (v := v) hG A₀ at₀ ps₀ bt rd eb (by rwa [guards, if_pos bt] at good) (mk ▸ ev) (mk ▸ rd₀) o.t.holders
  let s₁ := w₀.s.deposited i o.ring o.x.rid v o.t.holders
  let w₁ : Both W := { w₀ with s := s₁ }
  have nw : o.ring.new = ∅ := at'.new.trans (by revert bt; cases o.t <;> first | exact fun _ => rfl | exact nofun)
  have ed : d = (s₁.padAt w.g true true i o.ring (some o.x.rid) v o.t.holders, s₁) := ed₀.symm.trans ((does_deposit ..).trans (if_neg fun u => u.2.elim (· sv) (· nw)))
  have arm : ({ b with own := update b.own .part (termOn i b pl d.1) } : Phase G) = armed w.g w.K o b := by
    have := pad_named (g := w.g) (s := s₁) (o := o) nw (xi ▸ hold) nm (xi ▸ ln')
    rw [xi] at this
    rw [ed]; simp only [armed, OnBytes.Core.armed, res, Option.elim_some, this, xi, termOn]
    rw [show OnBytes.Core.base (narrow w.g) (.hash (.deposit o.x.rid (slotted pl.maskedKey))) = v from ev.symm, lined, known, xi]; rfl
  have bs : (w.A o H').2.batch.isSome := Owned.batched (owned_at at'.2.2.1 at'.mem) (by rw [show (runAt W w.g w.K o H').2.phases 0 = _ from eb]; rfl)
  have d₁ : q₀.depth = H.length + 2 := by simp [q₀, Proc.depth, took', show (w.A o ((r, handed, th) :: H)).2.batch.isSome from bs, ps]
  have s₃ : aged a c = { c with proc.age := a.proc.age + 1 } := by rw [aged, if_neg (show c.proc.depth ≠ 0 by rw [show c.proc.depth = _ from d₁]; omega)]
  have lk : Like b b' := by
    rcases sd'.phases 0 with ⟨u, -⟩ | ⟨_, _, u, u', l⟩
    · cases eb.symm.trans u
    · cases eb.symm.trans u; cases eb'.symm.trans u'; exact l
  let f : Formed G := ⟨aged a'' c', handed, false⟩
  have sf : Shadow (aged a c) f.seat := (sh.aged (b := c) (b' := c') ⟨sh.1, sh.2.1, (sh.2.2.took sd').termed lk⟩).1
  obtain ⟨t₁, t₂, -, t₄, -, t₆⟩ := sf.task (i := i)
  have shf : Shade (w.A o H').2 f.seat.proc.memory := by
    refine ⟨sd'.batch, fun k => ?_⟩
    by_cases k0 : k = 0
    · subst k0; exact .inr ⟨b, { b' with own := _ }, eb, update_self 0 _ μ'.phases, ⟨lk.1, lk.2, lk.3, lk.4, lk.5, lk.6⟩⟩
    · rw [show f.seat.proc.memory.phases k = μ'.phases k from update_of_ne k0 _ _]; exact sd'.phases k
  have eby : q₀.bytes i (formOf W) (if i ∈ o.t.signers then {} else { sum := termOn i b pl d.1 }) 0 0 = bytesAt W w.g w.K o H' th := by
    have ew : w.word o H' = if i ∈ o.t.signers then {} else { sum := termOn i b pl d.1 } := by
      refine (if_pos rd).trans ?_
      rw [xi]
      refine if_ctx_congr Iff.rfl (fun _ => rfl) fun _ => ?_
      rw [show (runAt W w.g w.K o H').2.phases 0 = some b from eb, Option.elim_some]
      exact congrArg (fun y : Vals => ({ sum := y } : Message G)) ((congrArg (·.own .part) arm.symm).trans (update_self Output.part _ b.own))
    rw [bytesAt, show wordAt W w.g w.K o H' = _ from ew]
    exact OnBytes.Core.bytes_eq fo.1 (congrArg (r :: ·) ps) xi (by rw [show OnBytes.Core.faceIn (runAt W w.g w.K o H').2 = {} from if_pos rd]; rfl) fun k hk => by split_ifs at hk <;> cases hk
  have ag₀ : s₁.Agrees .view th (tagging o.t (H.length + 2)) i o.ring := (h₁.agrees hG A' at₀).1 (tags_next at' (fun _ _ => hold) fun n => (n bt).elim)
  let s' := Mid.closed w.g true i o.ring s₁ .view th (tagging o.t (H.length + 2)) (bytesAt W w.g w.K o H' th)
  have ez : z = (s'.sealedAt w.g true i o.ring .view th (tagging o.t (H.length + 2)) true (bytesAt W w.g w.K o H' th), s') := by
    rw [← ez₀, eby, show d.2 = s₁ from congrArg Prod.snd ed, does_close, if_neg fun u => u.2 ag₀]
  obtain ⟨B, σ, eB, sp, sa, T, I⟩ := h₁.sealed (w := w₁) (f := f) (mk := []) (la := true) hG sd A₀ rfl at₀ ps₀ kn (.inr rd) (tags_next at' (fun _ _ => hold) fun n => (n bt).elim)
    (fun k u => er ▸ ag' k (by omega)) ⟨t₁.trans fo.1, t₆.trans fo.2.1, sf.1.trans fo.2.2⟩ (fun n => (n bt).elim) t₂ (t₄.trans (congrArg (r :: ·) ps)) shf
    (sf.public.1.trans d₁) (by rw [Both.wrote, wrote_batch bt]; rfl) nofun
    (fun l => ⟨er ▸ (lin' l).1, fun v' o' H₁ g a₁ e => by have := (lin' l).2 v' o' H₁ g a₁ (e.trans er.symm); omega⟩) good
    (fun x => ⟨nofun, fun u => by rw [show echoAt (w₁.A o H').2 = ∅ from (ready_word rd).1] at u; cases u.1⟩)
    (decide_eq_true (.inr (by rw [OnBytes.Core.Both.shade_ready shf]; exact rd)))
  have z₁ := congrArg Prod.fst ez; have z₂ := congrArg Prod.snd ez
  dsimp only at z₁ z₂
  have ks' : s'.keys = w.K := closed_keys _
  have zs : s'.seen = new ++ w.s.seen := closed_seen _
  have sends : s'.sends = w.s.sends := by show Mid.sends (Mid.closed ..) = _; unfold Mid.closed; split_ifs <;> rfl
  refine ⟨B, σ, fun k l => by rw [z₁]; exact T k l, ?_⟩
  rw [z₂]
  refine Inv.reseat (N := kinded w.s new ks) (n := a.proc.age) (mk := []) hi h.static.log h₁ A' at₀ er (fun _ => by omega) (fun l v' o' H₁ g a₁ e => (lin' l).2 v' o' H₁ g a₁ (e.trans er.symm)) eB sp sa I
    fun a₁ p₁ k₁ g' => ⟨sf, ok.2.1, ok.2.2.1, by
      show _ ∈ s'.seen; rw [zs]; exact List.mem_append_right _ ok.2.2.2.1, trivial,
      fun _ => .inr ⟨o, H', fo, es, fun n => (n bt).elim, a₁, p₁, k₁, congrArg (r :: ·) ps, ?_⟩⟩
  rw [s₃]
  have eA : runAt W w.g s'.keys o H' = w.A o H' := by rw [ks']
  refine ⟨ag', .inr ⟨fo.1.symm ▸ bt, fo.1.symm ▸ hold, (congrArg (fun y => OnBytes.ready y.2 = true) eA).mpr rd, g', congrArg (·.2.batch) eA.symm, armed w.g w.K o b, fun _ => False, ?_,
    by rw [OnBytes.Core.spend_none, ← arm]; exact update_self 0 _ (w.A o H').2.phases,
    fun k => .inl ⟨(update_of_ne (f := (w.A o H').2.phases) (Nat.succ_ne_zero k) (some { b with own := update b.own .part (termOn i b pl d.1) })).trans (np k), nq k⟩⟩⟩
  show ((runAt W w.g s'.keys o H').2.phases 0).map (armed w.g s'.keys o) = _
  rw [eA, ks', eb]; rfl
end Both
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
