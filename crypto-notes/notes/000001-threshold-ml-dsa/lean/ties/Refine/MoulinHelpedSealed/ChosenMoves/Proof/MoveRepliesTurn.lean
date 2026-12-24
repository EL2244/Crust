import Refine.MoulinHelpedSealed.ChosenMoves.Proof.MoveRepliesRead
/-! # Resharing: one reply after the first -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le number nums
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Refine.MoulinHelpedSealed.Keys (pointsOf)
open Moulin.Proof.Box (Ora)
open Refine.Helped (Here taskParts Sound RoundOk isTagged partyList greeted afterFirst)
open Refine.Helped.ShutKey (keyAfter greeting)
open Refine.Helped.ShutMove (InnerAt Shown listedKey)
open Refine.Helped.Reshare (Pos kept summing afterSum afterGreet afterDeal afterLock dealing locking moved storing' afterStore)
open MoulinHelped.Sealed.OnBytes (unframe total Mark Face tagIn Listing lastEntry commits faceAt others bytesOf hashIn xofIn prfIn Label want)
open MoulinHelped.ByteBlame.Road.Sight (Alike KeysAlike)
open MoulinHelped.Sessions (Memory Mac pairOf)
open Refine.MoulinHelpedSealed.Ev (sendP tookLate)
open Refine.HelpedLayer (first)
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}
open Rounds
namespace Machine.Move
variable {M : Machine G} {b : Wallet G} {p : Refine.Helped.Reshare.Fixed G} {a : Held G} {H : Here G} {pos : Pos G} {y inner : Bytes} {l : List Dig} {seed : Dig} {s}
theorem Standing.ht (h : Standing M b p a H) : a.proc.t = .reshare p.S p.key p.ρ := h.task
theorem Standing.some (h : Standing M b p a H) : a.proc.t.receivers ≠ ∅ := by rw [h.task]; exact h.ok.2.2.2.2.2.ne_empty
theorem part_two {t : MoulinHelped.Task G} (h : t.receivers ≠ ∅) (j) : t.part j = le 2 (number t.receivers j) := by rw [Task.part, if_neg h, number_eq]
theorem mem_all {t : MoulinHelped.Task G} {j} (h : j ∈ partyList t) : j ∈ everyone t := all_mem.1 h
section
variable (fp : FurtherPart) (hG : G.Ok) (st : Standing M b p a H) (pr : Paired M a) (d0 : a.proc.depth ≠ 0) (tk : H.l.task = a.proc.t) {j} (hj : j ∈ everyone a.proc.t) (ne : j ≠ M.i)
  {w : String} {x : Bytes} (h : (text w ++ H.l.picks).length < 2 ^ 64) (h' : x.length < 2 ^ 64)
include fp hG st pr d0 tk hj ne h h'
theorem tag_to : List.ofFn (M.asks b (.old a.ring (.tag j a.proc.th (.inl (text w ++ H.l.picks, x))))) = H.tagAt M.X w M.i j x := by
  obtain ⟨-, dg, ks⟩ := st.begun d0
  rw [asks_tag fp, st.new, ← st.task, spot_echo hG (pr j hj ne).1 st.some h h', Fixed.ofFn_first, Here.tagAt, if_pos st.party.symm, ks j (st.task ▸ hj) ne, Link.tagged, tk,
    part_two st.some, part_two st.some, dg]
omit fp in
theorem tag_from : List.ofFn (M.spot (.keyed (M.keyAt b j (a.ring j)) (.echo (marks (a.ring j) a.ring.new j M.i) a.proc.th (.inl (text w ++ H.l.picks, x))))) = H.tagAt M.X w j M.i x := by
  obtain ⟨-, dg, ks⟩ := st.begun d0
  rw [st.new, ← st.task, spot_echo hG (pr j hj ne).2 st.some h h', Fixed.ofFn_first, Here.tagAt, if_neg (st.party ▸ ne), ks j (st.task ▸ hj) ne, Link.tagged, tk,
    part_two st.some, part_two st.some, dg]
end
/-- The setting whose formats the game reads. -/
abbrev plainN (G : Setup) : Setting G Unit := ⟨.ret ((), fun _ => false), fun _ _ => 0, 0, [], fun _ => []⟩
/-- The run c waits in the round at which H stands. -/
structure Waiting {O Q β : Type} {R : Q → Type} (M : Machine G) (b : Wallet G) (p : Refine.Helped.Reshare.Fixed G) (a : Held G) (H : Here G) (c : MoulinHelped.Run G O O Q R β) (k) : Prop where
  (standing : Standing M b p a H) (paired : Paired M a) (task : H.l.task = a.proc.t) (sound : Sound a.proc.t) (zero : H.l.attempts = 0) (face : faceOf a.proc.memory 0 = faceAt c)
  (entry : lastEntry M.i a.proc.memory = H.l.last.entry M.i) (wait : c.wait = some k) (last : Last M c H) (goes : H.l.n < 3 ∨ M.i ∈ a.proc.t.receivers)
  (run : c.transcript.task = a.proc.t) (count : c.transcript.past.length = H.l.n) (quiet : ∀ r ∈ c.transcript.past, r.request.1 = []) (n0 : H.l.n ≠ 0)
section
variable {O Q β : Type} {R : Q → Type} {c : MoulinHelped.Run G O O Q R β} {k} {x : Cut G}
theorem facing (hz : H.l.attempts = 0) (la : Last M c H) (t : c.transcript.task = H.l.task) (n : c.transcript.past.length = H.l.n)
    (q : ∀ r ∈ c.transcript.past, r.request.1 = []) : Facing (faceAt c) H := by
  obtain ⟨-, s, v, e, h₁, h₂, h₃, pk, -⟩ := la
  have : faceAt c = ⟨c.transcript.task, c.transcript.past, s.step, s.echo, s.lists, s.spread⟩ := by unfold faceAt; rw [e]; rfl
  rw [this]; exact facing_batch q t n hz pk h₁ h₂ h₃
theorem Waiting.d0 (w : Waiting M b p a H c k) : a.proc.depth ≠ 0 := w.standing.depth ▸ w.n0
theorem Waiting.busy (w : Waiting M b p a H c k) : ¬ (Departs M.i a.proc.t ∧ 3 ≤ a.proc.depth) := fun u =>
  w.goes.elim (fun v => by have := u.2; have := w.standing.depth; omega) u.1.2
theorem Waiting.round (w : Waiting M b p a H c k) : Rounding a.proc.t a.proc.depth H := rounding_move w.standing.ht w.task w.standing.depth.symm w.zero
theorem Waiting.audit (w : Waiting M b p a H c k) (x : Cut G) : 0 = H.auditAt M.X x := by
  rw [Here.auditAt, if_neg fun u => u.2 (by rw [w.task, w.standing.ht]; rfl)]
/-- The common part as the process reads it. -/
def heard (M : Machine G) (a : Held G) (H : Here G) (x : Cut G) (inner : Bytes) : Broadcast G := { (H.landingAt M.X x (unframe inner).1).r with
  sid := if a.proc.depth = 1 then block 64 x.word 0 else a.proc.rid
  audited := if a.proc.depth = 2 ∧ ¬ Sealed.OnBytes.Served (H.auditAt M.X x) a.proc.t.audits a.proc.t.candidates 0 then ∅ else (H.landingAt M.X x (unframe inner).1).r.audited }
abbrev onCut (M : Machine G) (b : Wallet G) (a : Held G) (H : Here G) (x : Cut G) (inner : Bytes) : Moved G :=
  stepped M b a (heard M a H x inner) ((H.linkAt M.X x (unframe inner).1).received x) (tagIn x)
theorem Waiting.uncut (w : Waiting M b p a H c k) (h : Passes M b a y inner l) (hx : H.l.cut (unframe inner).1 (unframe inner).2 = none) (armed) :
    Drops a (M.takes b armed a (.reply y)) := by
  have e : Hop.eval (M.asks b) (a.reads M.i M.W (.reply y)) = .layer .drop := by
    rw [reads_passes w.standing.ht h, Hop.eval_pure]; dsimp only; rw [if_neg w.d0, if_neg w.busy]
    rcases read_none (N := plainN G) (rid := a.proc.rid) (u := 0) (e := lastEntry M.i a.proc.memory) w.round w.standing.party hx with u | u
    · rw [show M.W.common = (plainN G).wire.common from rfl, u]
    · rw [show M.W.own = (plainN G).wire.own from rfl, u]; split <;> first | rfl | simp_all
  rw [takes, e, take_drop w.standing.ht w.standing.live w.standing.waits]
  exact drops_self
theorem inner_short (h : Passes M b a y inner l) (hy : y.length < 2 ^ 60) : (unframe inner).1.length < 2 ^ 60 ∧ ((unframe inner).2 ++ (dueAt M b a).elim [] List.ofFn).length < 2 ^ 61 := by
  have := congrArg List.length h.whole
  simp only [List.length_append] at this
  simp only [unframe, List.length_append, List.length_take, List.length_drop]; omega
variable (fp : FurtherPart) (hG : G.Ok)
include fp hG
theorem Waiting.reply_eq (w : Waiting M b p a H c k) (h : Passes M b a y inner l) (hy : y.length < 2 ^ 60)
    (hx : H.l.cut (unframe inner).1 (unframe inner).2 = some x) (armed) {z} (hz : onCut M b a H x inner = z) :
    let th := nextHash M a inner l; let u := movedTo a th (heard M a H x inner) z.2.1
    let last : Prop := Departs M.i a.proc.t ∧ u.proc.depth = 5
    M.takes b armed a (.reply y) = match z.1.1 with
    | .sent m => some (.sealed (M.asks b (.old a.ring (.close .view th (tagging u.proc.t u.proc.depth) last
        (u.proc.bytes M.i (formOf M.W) m 0 (tagsFor M b a th (faceOf z.2.1 0) m))))), { u with proc.live := ¬ last },
        z.2.2.map fun x => (x.1, x.2, ⟨fun j => if j ∈ G.members x.1.committee then a.ring j else none, ∅⟩))
    | _ => some (confirmed z.2.1, { a with proc.live := false }, none) := by
  intro th u last
  have st := w.standing
  rw [takes, reads_passes st.ht h, Hop.eval_pure]; dsimp only
  rw [if_neg w.d0, if_neg w.busy, show M.W.common = (plainN G).wire.common from rfl, show M.W.own = (plainN G).wire.own from rfl, common_at w.round w.n0 hx (w.audit x),
    own_at (X := M.X) w.round st.party w.entry hx, w.audit x]
  dsimp only
  rw [take_reply st.ht st.live (st.waits w.d0)]
  refine (eval_reply fp st.ht _ _ _ _ _ _ hz).trans (if_neg ?_)
  rintro (v | v)
  · exact v (h.own.trans (spot_part ((inner_short h hy).2.trans (by norm_num))).symm)
  · refine v ?_
    unfold dueAt; split
    · next e => rw [if_pos e.le]; rfl
    · rw [if_neg (by have := w.d0; omega), Option.elim_some, due_eq hG st.ht (st.new.trans (by rw [st.task])) w.paired fp]; simp
theorem Waiting.dead (w : Waiting M b p a H c k) (h : Passes M b a y inner l) (hy : y.length < 2 ^ 60)
    (hx : H.l.cut (unframe inner).1 (unframe inner).2 = some x) (armed) {wd} (e : (onCut M b a H x inner).1.1 = .quiet ∧ confirmed (onCut M b a H x inner).2.1 = wd) : Ends wd a (M.takes b armed a (.reply y)) := by
  have := w.reply_eq fp hG h hy hx armed rfl
  dsimp only at this
  rw [this, e.1, e.2]; exact ⟨_, rfl, rfl, rfl, Iff.rfl, fun _ => rfl⟩
/-- The tests, and then the inner step. -/
theorem Waiting.split (w : Waiting M b p a H c k) (bk : H.ReadsBack M.X) (qt : H.l.n = 3 → H.lists = false ∧ H.echo = ∅) (hp : Passes M b a y inner l) (hy : y.length < 2 ^ 60) (armed)
    (bad : ∀ r u tags z, (Sessions.took c r u fun j e => tests M b a a.proc.th (faceOf a.proc.memory 0) j e (tags j)) = some (.inl z) →
      (stepped M b a r u tags).1.1 = .quiet ∧ confirmed (stepped M b a r u tags).2.1 = .nothing)
    (good : ∀ x, H.l.cut (unframe inner).1 (unframe inner).2 = some x →
      (Sessions.took c (heard M a H x inner) ((H.linkAt M.X x (unframe inner).1).received x) fun j e =>
        tests M b a a.proc.th (faceOf a.proc.memory 0) j e (tagIn x j)) = some (.inr (k (heard M a H x inner) (H.landingAt M.X x (unframe inner).1).lst)) →
      Goes M b (Beside M) p a (keyAfter M.X H p.kem seed x (unframe inner).1 (l.flatMap List.ofFn)) (H.landingAt M.X x (unframe inner).1).r
        (H.landingAt M.X x (unframe inner).1).lst (M.takes b armed a (.reply y)) pos) : RepliesAt M b p a H pos (M.takes b armed a (.reply y)) inner l seed := by
  unfold RepliesAt
  dsimp only
  cases hx : H.l.cut (unframe inner).1 (unframe inner).2 with
  | none => rw [test_none hx]; exact w.uncut hp hx armed
  | some x =>
    have st := w.standing
    have fc := facing w.zero w.last (w.run.trans w.task.symm) w.count w.quiet
    obtain ⟨pu, z, v, e, h₁, h₂, h₃, pk, sp, ft⟩ := w.last
    have ht := w.task.trans st.ht
    have kn := knows_move ht w.zero pk
    by_cases n3 : H.l.n = 3
    · have fs : H.l.fields = [.sum (partyList H.l.task) [(false, 5912), (true, 2608), (false, 16), (true, 32)]] := by rw [fields_move ht w.zero, n3]; rfl
      rw [Refine.Helped.testAt_one fs hx]
      refine good x hx ?_
      simp only [Sessions.took, w.wait, e, List.head?_cons, h₁, h₂, h₃, sp, (qt n3).1, (qt n3).2]
      rw [landing_lst, sp]; simp; rfl
    have ok : RoundOk H.l := Refine.Helped.roundOk_session (w.task ▸ w.sound) w.zero (.inr n3)
    have ft' := ft.fitted (fields_move ht w.zero) sp
    have T := took_move (N := plainN G) (a := c) (k := k) (s := z) (b := H.l.last) (r := heard M a H x inner) (handed := (H.linkAt M.X x (unframe inner).1).received x)
      (τ := fun j e => M.spot (.keyed (M.keyAt b j (a.ring j)) (.echo (marks (a.ring j) a.ring.new j M.i) a.proc.th e))) fc kn ft' ok bk (later_move ht w.zero w.n0) w.wait
      (by rw [e]; rfl) (pu.trans st.party.symm) rfl ⟨h₁, h₂, h₃⟩ hx (by rw [h₃, landing_lst]; rfl) fun j hj f hf tg y hy => by
        obtain ⟨f', m, tg', sr⟩ := ft'.sources j hj
        rw [st.party]
        exact tag_from hG st w.paired w.d0 w.task (w.task ▸ mem_all ((ok.senders f' m).2 ((mem_sources tg').1 sr).1)) (st.party ▸ ne_of_mem_erase hj) (kn.short f hf) (by omega)
    have same : (Sessions.took c (heard M a H x inner) ((H.linkAt M.X x (unframe inner).1).received x) fun j e => tests M b a a.proc.th (faceOf a.proc.memory 0) j e (tagIn x j)) =
        Sessions.took c (heard M a H x inner) ((H.linkAt M.X x (unframe inner).1).received x) fun j e => decide (tagIn x j =
          M.spot (.keyed (M.keyAt b j (a.ring j)) (.echo (marks (a.ring j) a.ring.new j M.i) a.proc.th ((plainN G).wire.said (faceAt c) j e)))) := by
      simp only [Sessions.took, w.wait, e, List.head?_cons]
      rw [filter_congr fun j hj => by rw [tests, asks_check fp (pu ▸ ne_of_mem_erase hj), w.face]]
      rfl
    dsimp only at T
    rw [← same] at T
    generalize H.testAt M.X _ _ = o at T
    rcases o with _ | x'
    · obtain ⟨z, e⟩ := T
      exact w.dead fp hG hp hy hx armed (bad _ _ _ z e)
    · obtain ⟨rfl, e⟩ := T
      exact good _ hx e
omit fp hG in
theorem next_eq (so : Sound a.proc.t) (h : Passes M b a y inner l) (hy : y.length < 2 ^ 60) :
    nextHash M a inner l = M.X.hashOf "view" [List.ofFn a.proc.th, (unframe inner).1, l.flatMap List.ofFn] := by
  have := (inner_short h hy).1
  have few : l.length ≤ 256 := by
    rw [h.count, row, placed_length]
    refine (card_le_card fun j m => List.mem_toFinset.2 (all_mem.2 m)).trans ((List.toFinset_card_le _).trans so.size_le)
  exact spot_view (by omega) (by omega)
omit fp hG in
theorem Waiting.digest (w : Waiting M b p a H c k) (h : Passes M b a y inner l) (hy : y.length < 2 ^ 60) :
    List.ofFn (M.X.hashOf "view" [H.l.digest, (unframe inner).1, l.flatMap List.ofFn]) = List.ofFn (nextHash M a inner l) := by
  rw [(w.standing.begun w.d0).2.1, next_eq w.sound h hy]
/-- The inner step sends the last message of H₂, and the run is then c₂. -/
theorem Waiting.sends (w : Waiting M b p a H c k) (h : Passes M b a y inner l) (hy : y.length < 2 ^ 60)
    (hx : H.l.cut (unframe inner).1 (unframe inner).2 = some x) (armed) {O' Q' β' : Type} {R' : Q' → Type} {c₂ : MoulinHelped.Run G O' O' Q' R' β'} {m τ v}
    {H₂ : Here G} (e : onCut M b a H x inner = ((.sent H₂.l.last, τ), m, v)) (bs : m.batch.isSome) (pn : a.proc.past.length + 1 = H.l.n)
    (wt : (movedTo a (nextHash M a inner l) (heard M a H x inner) m).proc.waits = true)
    (tk : H₂.l.task = H.l.task) (hz : H₂.l.attempts = 0) (pa : H₂.l.party = M.i) (hn : H₂.l.n = H.l.n + 1) (sid : H₂.l.sid = H.l.sid)
    (dg : H₂.l.digest = List.ofFn (nextHash M a inner l)) (ks : H₂.keys = H.keys) (fc : faceOf m 0 = faceAt c₂) (la : Last M c₂ H₂)
    (rn : c₂.transcript.task = a.proc.t) (ct : c₂.transcript.past.length = H₂.l.n) (q : ∀ r ∈ c₂.transcript.past, r.request.1 = []) :
    let u : Held G := { movedTo a (nextHash M a inner l) (heard M a H x inner) m with proc.live := true }
    Sends M b a u false (H₂.messageAt M.X H₂.l.last) (v.map fun x => (x.1, x.2, ⟨fun j => if j ∈ G.members x.1.committee then a.ring j else none, ∅⟩))
      (M.takes b armed a (.reply y)) ∧ Standing M b p u H₂ := by
  intro u
  have s := w.standing
  have o := w.reply_eq fp hG h hy hx armed e
  dsimp only at o
  let u' : Held G := movedTo a (nextHash M a inner l) (heard M a H x inner) m
  have dp : u'.proc.depth = H₂.l.n := (if_pos bs).trans (by rw [hn, ← pn]; rfl)
  have el : ¬ (Departs M.i a.proc.t ∧ u'.proc.depth = 5) := fun v => w.goes.elim (fun z => by have := v.2; omega) v.1.2
  have s' : Standing M b p { u' with proc.live := true } H₂ := ⟨s.task, s.ok, s.member, s.fixed, s.listed, rfl, dp, fun _ => wt, pa, s.owns, s.new, ks ▸ s.self,
    fun _ => ⟨sid.trans (s.begun w.d0).1, dg, ks ▸ (s.begun w.d0).2.2⟩⟩
  have t₂ := tk.trans w.task; have ht := t₂.trans s.ht
  have f₂ := facing hz la (rn.trans t₂.symm) ct q
  obtain ⟨-, -, -, -, -, -, -, pk, -, ft⟩ := la
  have kn := knows_move ht hz pk
  have ok := ok_move (t₂ ▸ w.sound) ht hz
  have fs := fields_move ht hz
  have rd := rounding_move s.ht t₂ (dp.symm.trans (if_pos bs)) hz
  obtain ⟨e₁, e₂⟩ := code_move (N := plainN G) (i := M.i) (past := u'.proc.past) s.ht w.sound (List.cons_ne_nil _ _)
    ({ H₂.l.last with seeds := fun _ => none }, fun c => (H₂.l.last.seeds c).map fun _ => (0 : Fin 64 → Dig) c, tagsFor M b a u'.proc.th (faceOf m 0) H₂.l.last)
  have eb : u'.proc.bytes M.i (formOf M.W) H₂.l.last 0 (tagsFor M b a u'.proc.th (faceOf m 0) H₂.l.last) = H₂.messageAt M.X H₂.l.last := by
    refine e₁.trans ((body_seeds ..).trans ?_)
    refine body_message' (N := plainN G) (τ := fun j e => M.asks b (.old a.ring (.tag j u'.proc.th e))) ⟨rd.task, pa.symm, rd.fields⟩ f₂ kn (fs ▸ ft.sends) ok
      (later_move ht hz (by omega)) (ft.canon' fs) (fun v j => ?_) (fun f hf tg j hj y hy => ?_) fun S v => absurd (fs ▸ v) (no_octets _ S)
    · rw [tagsFor, fc, if_pos (pa ▸ v), pa]; rfl
    · obtain ⟨-, sb, nm⟩ := (ok f hf tg).targets f hf H₂.l.party
      rw [pa]
      exact tag_to (a := { u' with proc.live := true }) fp hG s' w.paired (fun z => by have := dp.symm.trans z; omega) t₂ (by have := mem_all (sb hj); rwa [t₂] at this)
        (fun v => nm (by have w : j = H₂.l.party := v.trans pa.symm; subst w; exact hj)) (kn.short f hf) (by omega)
  refine ⟨⟨rfl, dp.trans (hn.trans (by rw [s.depth])), rfl, rfl, fun _ => ⟨rfl, rfl, eb ▸ e₂⟩, .sealed (M.asks b (.old a.ring (.close .view u'.proc.th (tagging u'.proc.t u'.proc.depth) false
    (H₂.messageAt M.X H₂.l.last)))), o.trans ?_, ?_⟩, s'⟩
  · rw [← eb, decide_eq_false el, decide_eq_true el]; rfl
  · rw [if_neg w.d0]; exact close_eq (a := u) hG s.ht (s.new.trans (by rw [← s.task]; rfl)) w.paired fp ..
end
end Machine.Move
end Refine.MoulinHelpedSealed.ChosenMoves
