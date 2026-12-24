import Refine.MoulinHelped.Join.SettleLate
import Refine.MoulinHelped.Join.Take
import Refine.MoulinHelped.Join.TakeHeard
import Refine.MoulinHelped.Join.TakeWide
open Refine.Helped.Msg MoulinMajority MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
open Refine.Helped.Msg
variable {G : Setup} {β γ : Type} (X : Tables)

theorem takeTail_eq (K : Kem) (y : Landing G) : (Here.takeTail K y : Run G _) = (get >>= fun H =>
    lift (if y.n = 0 then H.keyed K y.x else pure H) >>= fun H =>
      takeMid y.n y.x y.r H (fun _ => pure (y.r, y.lst))) := rfl
def headRest (common : Bytes) (H : Here G) (x : Cut G) (bad : Finset (Party G)) : Run G (Landing G) := do
  let l := H.l; let t := l.task
  let sid ← lift (if l.n = 0 then hashAt "rid" (l.parts ++ (t.partyList ++ t.receiverList).map x.bytes) else pure l.sid)
  let dg ← lift (hashAt "view" [if l.n = 0 then sid else l.digest, common])
  let n := l.n
  let l := { l with sid := sid, n := n + 1, digest := dg }
  let a ← lift (if n = 2 ∧ t.attempts ≠ 0 then gAt "audit" [sid, x.word] else pure 0)
  let r := l.common x { pk := fun _ => [] } a common
  let l := { l with ditherSalt := (if n = 1 then x.word else l.ditherSalt), audited := (if n = 2 then r.audited else l.audited) }
  let lst := if H.spread then l.received x false else r.list
  lift (need (¬ (H.lists ∧ lst l.party ≠ l.last.entry l.party)) (.failed .inconsistent))
  match ((H.echo.erase l.party).filter (· ∈ bad)).min with
  | some j => if t.attempts = 0 then lift (halt .falseTag) else do
      let _ ← lift (query (.leave (some (le 1 (t.number j))))); lift (halt .blame)
  | none => do
    set { H with l := l }
    pure ⟨n, x, r, lst⟩
theorem takeHead_eq (common private' : Bytes) :
    (Here.takeHead0 common private' : Run G (Landing G)) = lTests common private' (headRest common) := rfl
theorem take_eq (K : Kem) (common private' : Bytes) :
    (Here.take0 K common private' : Run G _) = lTests common private' (headRest common) >>= Here.takeTail K := rfl
abbrev headT2 (common : Bytes) (H : Here G) (x : Cut G) : Prop :=
  let l₁ := stepped X H.l x common
  let r := commonL X H x common
  let l₂ : Link G := { l₁ with ditherSalt := (if H.l.n = 1 then x.word else l₁.ditherSalt), audited := (if H.l.n = 2 then r.audited else l₁.audited) }
  let lst := if H.spread then l₂.received x false else r.list
  H.lists ∧ lst l₂.party ≠ l₂.last.entry l₂.party
def headLink (common : Bytes) (H : Here G) (x : Cut G) : Link G :=
  let l₁ := stepped X H.l x common
  { l₁ with ditherSalt := (if H.l.n = 1 then x.word else l₁.ditherSalt), audited := (if H.l.n = 2 then (commonL X H x common).audited else l₁.audited) }
def headList (common : Bytes) (H : Here G) (x : Cut G) : Party G → Vals :=
  if H.spread then (headLink X common H x).received x false else (commonL X H x common).list
def headOut (common : Bytes) (H : Here G) (x : Cut G) (bad : Finset (Party G)) (L : Line) :
    Except Halt (Landing G × Here G) × Line :=
  if headT2 X common H x then (.error (.failed .inconsistent), L) else
  match ((H.echo.erase H.l.party).filter (· ∈ bad)).min with
  | some j => if H.l.task.attempts = 0 then (.error .falseTag, L) else (.error .blame, L.leave (some (le 1 (H.l.task.number j))))
  | none => (.ok (⟨H.l.n, x, commonL X H x common, headList X common H x⟩, { H with l := headLink X common H x }), L)

theorem headRest_ends (common : Bytes) (H : Here G) (x : Cut G) (bad : Finset (Party G)) (L : Line) :
    EndsR X (headRest common H x bad) H L (headOut X common H x bad L).1 (headOut X common H x bad L).2 := by
  have hridL : EndsP X (if H.l.n = 0 then hashAt "rid" (H.l.parts ++ (H.l.task.partyList ++ H.l.task.receiverList).map x.bytes) else pure H.l.sid)
      L (.ok (ridOf X H.l x)) L := by
    unfold ridOf; split_ifs
    · exact endsP_map (endsP_query (ends_fn _ _)) _
    · exact endsP_pure _ _
  have hdgL : EndsP X (hashAt "view" [if H.l.n = 0 then ridOf X H.l x else H.l.digest, common]) L (.ok (dgOf X H.l x common)) L :=
    endsP_map (endsP_query (ends_fn _ _)) _
  have haL : EndsP X (if H.l.n = 2 ∧ H.l.task.attempts ≠ 0 then gAt "audit" [ridOf X H.l x, x.word] else pure 0) L
      (.ok (auditOf X H.l x)) L := by
    unfold auditOf; split_ifs
    · have := endsP_query (X := X) (ends_fn (.g (label "audit") (encode [ridOf X H.l x, x.word])) L)
      rw [call_g X _ label_audit_ne] at this
      exact this
    · exact endsP_pure _ _
  unfold headRest
  refine endsR_bind_ok (endsR_lift hridL) ?_
  refine endsR_bind_ok (endsR_lift hdgL) ?_
  refine endsR_bind_ok (endsR_lift haL) ?_
  unfold headOut
  by_cases h1 : headT2 X common H x
  · rw [if_pos h1]
    refine endsR_bind_err (endsR_lift_err ?_)
    unfold need
    rw [if_neg]
    · exact endsP_halt _ _
    · exact not_not.2 h1
  · rw [if_neg h1]
    refine endsR_bind_ok (a := ()) (l₁ := L) (H₁ := H) (endsR_lift ?_) ?_
    · unfold need
      rw [if_pos]
      · exact endsP_pure _ _
      · exact h1
    · rcases hm : ((H.echo.erase H.l.party).filter (· ∈ bad)).min with _ | j
      · exact endsR_bind_ok (endsR_set _ _ _) (endsR_pure _ _ _)
      · by_cases ht : H.l.task.attempts = 0
        · simp only [ht, ↓reduceIte]; exact endsR_lift_err (endsP_halt _ _)
        · simp only [ht, ↓reduceIte]
          exact endsR_bind_ok (endsR_lift (endsP_query (ends_leave _ _))) (endsR_lift_err (endsP_halt _ _))
theorem tail_late (K : Kem) (y : Landing G) (H : Here G) (L : Line) (hn : 2 ≤ y.n)
    (hw : ¬ (y.n = 22 ∧ (H.l.task matches .keygen _) = true)) (hk : H.l.task.slots = 0) :
    EndsR X (Here.takeTail K y) H L (.ok ((y.r, y.lst), lateMid y.r H)) L := by
  have h0 : ¬ (y.n = 0) := fun h => by omega
  have h0' : y.n ≠ 0 := by omega
  have h1 : y.n ≠ 1 := by omega
  unfold Here.takeTail
  refine endsR_bind_ok (endsR_get (X := X) H L) ?_
  simp only [h0', h1, false_and, ↓reduceIte]
  refine endsR_bind_ok (endsR_lift (endsP_pure _ _)) ?_
  refine endsR_bind_ok (endsR_lift (endsP_pure _ _)) ?_
  refine endsR_bind_ok (endsR_lift (endsP_pure _ _)) ?_
  refine endsR_bind_ok (a := H.wide) (l₁ := L) (H₁ := H) (endsR_lift ?_) ?_
  · rw [if_neg]
    · exact endsP_pure _ _
    · exact fun h => hw h
  · have hh : H.l.task.receives y.n H.handed (H.l.received y.x) = H.handed := by simp only [Task.receives, hk, h1, if_true, if_false]
    rw [hh]
    exact endsR_bind_ok (endsR_set _ _ _) (endsR_pure _ _ _)
theorem takeEnd_late (common : Bytes) (H : Here G) (x : Cut G) (bad : Finset (Party G)) (L : Line) :
    EndsR X (takeEnd x (commonL X H x common) bad (lateMid (commonL X H x common) { H with l := headLink X common H x }))
      (lateMid (commonL X H x common) { H with l := headLink X common H x }) L
      (if headT2 X common H x then .error (.failed .inconsistent) else
        match ((H.echo.erase H.l.party).filter (· ∈ bad)).min with
        | some _ => if H.l.task.attempts = 0 then .error .falseTag else .error .blame
        | none => .ok ((commonL X H x common, headList X common H x),
            lateMid (commonL X H x common) { H with l := headLink X common H x }))
      (if headT2 X common H x then L else
        match ((H.echo.erase H.l.party).filter (· ∈ bad)).min with
        | some j => if H.l.task.attempts = 0 then L else L.leave (some (le 1 (H.l.task.number j)))
        | none => L) := by
  unfold takeEnd
  by_cases h1 : headT2 X common H x
  · rw [if_pos h1, if_pos h1]
    refine endsR_bind_err (endsR_lift_err ?_)
    unfold need
    rw [if_neg]
    · exact endsP_halt _ _
    · exact not_not.2 h1
  · rw [if_neg h1, if_neg h1]
    refine endsR_bind_ok (a := ()) (l₁ := L) (endsR_lift ?_) ?_
    · unfold need
      rw [if_pos]
      · exact endsP_pure _ _
      · exact h1
    · show EndsR X (match ((H.echo.erase H.l.party).filter (· ∈ bad)).min with
        | some j => if H.l.task.attempts = 0 then lift (halt .falseTag) else do
            let _ ← lift (query (.leave (some (le 1 (H.l.task.number j))))); lift (halt .blame)
        | none => pure (commonL X H x common, headList X common H x)) _ L _ _
      rcases hm : ((H.echo.erase H.l.party).filter (· ∈ bad)).min with _ | j
      · exact endsR_pure _ _ _
      · by_cases ht : H.l.task.attempts = 0
        · simp only [ht, ↓reduceIte]; exact endsR_lift_err (endsP_halt _ _)
        · simp only [ht, ↓reduceIte]
          exact endsR_bind_ok (endsR_lift (endsP_query (ends_leave _ _))) (endsR_lift_err (endsP_halt _ _))

theorem rest_late (K : Kem) (common : Bytes) (H : Here G) (x : Cut G) (bad : Finset (Party G)) (h : Host)
    (g : Broadcast G × (Party G → Vals) → Run G β) (L : Line) (hn : 2 ≤ H.l.n)
    (hw : ¬ (H.l.n = 22 ∧ (H.l.task matches .keygen _) = true)) (hk : H.l.task.slots = 0) :
    next X (Run.prog (headRest common H x bad >>= fun y => Here.takeTail K y >>= g) H) L =
      next X (Run.prog (takeEnd x (commonL X H x common) bad (lateMid (commonL X H x common) (hereL X H x common h)) >>= g)
        (lateMid (commonL X H x common) (hereL X H x common h))) L := by
  rw [← LawfulMonad.bind_assoc]
  have h0 : H.l.n ≠ 0 := by omega
  have hhere : hereL X H x common h = { H with l := headLink X common H x } := by
    simp only [hereL, if_neg h0]; rfl
  rw [hhere]
  have e := headRest_ends X common H x bad L
  have e2 := takeEnd_late X common H x bad L
  unfold headOut at e
  by_cases h1 : headT2 X common H x
  · rw [if_pos h1] at e
    rw [if_pos h1, if_pos h1] at e2
    rw [next_run_bind_err X (endsR_bind_err e), next_run_bind_err X e2]
  · rw [if_neg h1] at e
    rw [if_neg h1, if_neg h1] at e2
    rcases hm : ((H.echo.erase H.l.party).filter (· ∈ bad)).min with _ | j
    · rw [hm] at e
      rw [hm] at e2
      have et := tail_late X K ⟨H.l.n, x, commonL X H x common, headList X common H x⟩ { H with l := headLink X common H x } L hn hw hk
      rw [next_run_bind_ok X (endsR_bind_ok e et), next_run_bind_ok X e2]
    · rw [hm] at e
      rw [hm] at e2
      dsimp only at e e2
      by_cases ht : H.l.task.attempts = 0
      · rw [if_pos ht] at e
        rw [if_pos ht, if_pos ht] at e2
        rw [next_run_bind_err X (endsR_bind_err e), next_run_bind_err X e2]
      · rw [if_neg ht] at e
        rw [if_neg ht, if_neg ht] at e2
        rw [next_run_bind_err X (endsR_bind_err e), next_run_bind_err X e2]
theorem lTests_bind {δ : Type} (common private' : Bytes) (κ : Here G → Cut G → Finset (Party G) → Run G γ)
    (f : γ → Run G δ) : lTests common private' κ >>= f = lTests common private' (fun H x bad => κ H x bad >>= f) := by
  unfold lTests
  simp only [LawfulMonad.bind_assoc]
  congr 1; funext H
  split
  · split <;> simp only [LawfulMonad.bind_assoc]
  · apply StateT.ext; intro s
    simp [lift, halt, StateT.run_lift, StateT.run_bind]
def endOut (x : Cut G) (r : Broadcast G) (bad : Finset (Party G)) (M : Here G) :
    Except Halt ((Broadcast G × (Party G → Vals)) × Here G) :=
  if M.lists ∧ (if M.spread then M.l.received x false else r.list) M.l.party ≠ M.l.last.entry M.l.party then .error (.failed .inconsistent) else
    match ((M.echo.erase M.l.party).filter (· ∈ bad)).min with
    | some _ => if M.l.task.attempts = 0 then .error .falseTag else .error .blame
    | none => .ok ((r, if M.spread then M.l.received x false else r.list), M)
def endLine (x : Cut G) (r : Broadcast G) (bad : Finset (Party G)) (M : Here G) (L : Line) : Line :=
  if M.lists ∧ (if M.spread then M.l.received x false else r.list) M.l.party ≠ M.l.last.entry M.l.party then L else
    match ((M.echo.erase M.l.party).filter (· ∈ bad)).min with
    | some j => if M.l.task.attempts = 0 then L else L.leave (some (le 1 (M.l.task.number j)))
    | none => L
theorem takeEnd_ends' (x : Cut G) (r : Broadcast G) (bad : Finset (Party G)) (M : Here G) (L : Line) :
    EndsR X (takeEnd x r bad M) M L (endOut x r bad M) (endLine x r bad M L) := takeEnd_ends (X := X) x r bad M L

theorem head_err (common : Bytes) (H : Here G) (x : Cut G) (bad : Finset (Party G)) (L L' : Line) (ee : Halt)
    (k : Landing G → Run G γ) (hO : headOut X common H x bad L = (.error ee, L')) :
    next X (Run.prog (headRest common H x bad >>= k) H) L = .done (.error ee) L' := by
  have e := headRest_ends X common H x bad L
  rw [hO] at e
  exact next_run_bind_err X e
theorem head_ok (common : Bytes) (H : Here G) (x : Cut G) (bad : Finset (Party G)) (L L' : Line) (y : Landing G) (H₁ : Here G)
    (k : Landing G → Run G γ) (hO : headOut X common H x bad L = (.ok (y, H₁), L')) :
    next X (Run.prog (headRest common H x bad >>= k) H) L = next X (Run.prog (k y) H₁) L' := by
  have e := headRest_ends X common H x bad L
  rw [hO] at e
  exact next_run_bind_ok X e
theorem hereL_ne (H : Here G) (x : Cut G) (common : Bytes) (h : Host) (h0 : H.l.n ≠ 0) :
    hereL X H x common h = { H with l := headLink X common H x } := by
  simp only [hereL, if_neg h0]; rfl
theorem hereL_zero (H : Here G) (x : Cut G) (common : Bytes) (h : Host) (h0 : H.l.n = 0) :
    hereL X H x common h = keyedL X { H with l := headLink X common H x } x h := by
  simp only [hereL, if_pos h0]; rfl
theorem headOut_t2 (common : Bytes) (H : Here G) (x : Cut G) (bad : Finset (Party G)) (L : Line)
    (h1 : headT2 X common H x) : headOut X common H x bad L = (.error (.failed .inconsistent), L) := by
  unfold headOut; rw [if_pos h1]
theorem headOut_t4 (common : Bytes) (H : Here G) (x : Cut G) (bad : Finset (Party G)) (L : Line) (j : Party G)
    (h1 : ¬ headT2 X common H x) (hm : ((H.echo.erase H.l.party).filter (· ∈ bad)).min = some j) :
    headOut X common H x bad L =
      if H.l.task.attempts = 0 then (.error .falseTag, L) else (.error .blame, L.leave (some (le 1 (H.l.task.number j)))) := by
  unfold headOut; rw [if_neg h1, hm]
theorem headOut_ok (common : Bytes) (H : Here G) (x : Cut G) (bad : Finset (Party G)) (L : Line)
    (h1 : ¬ headT2 X common H x) (hm : ((H.echo.erase H.l.party).filter (· ∈ bad)).min = none) :
    headOut X common H x bad L =
      (.ok (⟨H.l.n, x, commonL X H x common, headList X common H x⟩, { H with l := headLink X common H x }), L) := by
  unfold headOut; rw [if_neg h1, hm]
theorem key_zero (K : Kem) (common : Bytes) (H : Here G) (x : Cut G) (h : Host) (L : Line)
    (hL : L.past = [] ∧ L.host = h ∧ L.stopped = false) (h0 : H.l.n = 0) (hbare : H.bare = false)
    (hall : ∀ z ∈ x.ps, K.ct z.2) (κ : Here G → Run G γ) :
    next X (Run.prog (lift (if H.l.n = 0 then ({ H with l := headLink X common H x } : Here G).keyed K x
        else pure { H with l := headLink X common H x }) >>= κ) { H with l := headLink X common H x }) L =
      next X (Run.prog (κ (hereL X H x common h)) { H with l := headLink X common H x }) L := by
  rw [if_pos h0, next_run_bind_ok X (endsR_lift ((keyed_ends X K { H with l := headLink X common H x } x h L hL).1 hall)),
    hereL_zero X H x common h h0]
theorem key_ne (K : Kem) (common : Bytes) (H : Here G) (x : Cut G) (h : Host) (L : Line) (h0 : H.l.n ≠ 0)
    (κ : Here G → Run G γ) :
    next X (Run.prog (lift (if H.l.n = 0 then ({ H with l := headLink X common H x } : Here G).keyed K x
        else pure { H with l := headLink X common H x }) >>= κ) { H with l := headLink X common H x }) L =
      next X (Run.prog (κ (hereL X H x common h)) { H with l := headLink X common H x }) L := by
  rw [if_neg h0, next_run_bind_ok X (endsR_lift (endsP_pure _ _)), hereL_ne X H x common h h0]

theorem takeMid_bind {δ : Type} (n : ℕ) (x : Cut G) (r : Broadcast G) (H : Here G) (κ : Here G → Run G γ) (g : γ → Run G δ) :
    takeMid n x r H κ >>= g = takeMid n x r H (fun H' => κ H' >>= g) := by
  unfold takeMid
  simp only [LawfulMonad.bind_assoc]

theorem endOut_like (common : Bytes) (H : Here G) (x : Cut G) (bad : Finset (Party G)) (M : Here G) (L : Line)
    (h1 : M.lists = H.lists) (h2 : M.echo = H.echo) (h3 : M.l.party = H.l.party) (h4 : M.l.last = H.l.last)
    (h5 : M.l.task = H.l.task) (h6 : (if M.spread then M.l.received x false else (commonL X H x common).list) = headList X common H x) :
    endOut x (commonL X H x common) bad M = (if headT2 X common H x then .error (.failed .inconsistent) else
        match ((H.echo.erase H.l.party).filter (· ∈ bad)).min with
        | some _ => if H.l.task.attempts = 0 then .error .falseTag else .error .blame
        | none => .ok ((commonL X H x common, headList X common H x), M)) ∧
      endLine x (commonL X H x common) bad M L = (if headT2 X common H x then L else
        match ((H.echo.erase H.l.party).filter (· ∈ bad)).min with
        | some j => if H.l.task.attempts = 0 then L else L.leave (some (le 1 (H.l.task.number j)))
        | none => L) := by
  unfold endOut endLine
  rw [h6, h1, h2, h3, h4, h5]
  exact ⟨rfl, rfl⟩

theorem local_after (K : Kem) (common : Bytes) (H : Here G) (x : Cut G) (bad : Finset (Party G)) (L LK : Line)
    (HK M : Here G) (g : Broadcast G × (Party G → Vals) → Run G γ)
    (hkey : ∀ κ : Here G → Run G γ, next X (Run.prog (lift (if H.l.n = 0 then
        ({ H with l := headLink X common H x } : Here G).keyed K x else pure { H with l := headLink X common H x }) >>= κ)
        { H with l := headLink X common H x }) L = next X (Run.prog (κ HK) { H with l := headLink X common H x }) LK)
    (hmid : next X (Run.prog (takeMid H.l.n x (commonL X H x common) HK
        (fun _ => (pure (commonL X H x common, headList X common H x) : Run G _) >>= g)) { H with l := headLink X common H x }) LK =
      next X (Run.prog (g (commonL X H x common, headList X common H x)) M) LK)
    (h1 : M.lists = H.lists) (h2 : M.echo = H.echo) (h3 : M.l.party = H.l.party) (h4 : M.l.last = H.l.last)
    (h5 : M.l.task = H.l.task) (h6 : (if M.spread then M.l.received x false else (commonL X H x common).list) = headList X common H x) :
    next X (Run.prog (headRest common H x bad >>= fun y => Here.takeTail K y >>= g) H) L =
      match endOut x (commonL X H x common) bad M with
      | .error ee => .done (.error ee) (endLine x (commonL X H x common) bad M L)
      | .ok (y, M') => next X (Run.prog (g y) M') LK := by
  obtain ⟨hE, hEL⟩ := endOut_like X common H x bad M L h1 h2 h3 h4 h5 h6
  rw [hE, hEL]
  by_cases ht2 : headT2 X common H x
  · rw [if_pos ht2, if_pos ht2, head_err X common H x bad L L (.failed .inconsistent) _ (headOut_t2 X common H x bad L ht2)]
  · rw [if_neg ht2, if_neg ht2]
    rcases hm4 : ((H.echo.erase H.l.party).filter (· ∈ bad)).min with _ | j
    · rw [head_ok X common H x bad L L _ _ _ (headOut_ok X common H x bad L ht2 hm4), takeTail_eq]
      simp only [LawfulMonad.bind_assoc]
      rw [next_run_bind_ok X (endsR_get (X := X) _ L)]
      rw [hkey, takeMid_bind]
      exact hmid
    · have hO := headOut_t4 X common H x bad L j ht2 hm4
      by_cases ht : H.l.task.attempts = 0
      · rw [if_pos ht] at hO
        dsimp only; rw [if_pos ht, if_pos ht, head_err X common H x bad L L .falseTag _ hO]
      · rw [if_neg ht] at hO
        dsimp only; rw [if_neg ht, if_neg ht, head_err X common H x bad L _ .blame _ hO]

theorem linkW_attempts (l : Link G) (x : Cut G) (common : Bytes) (w : Wires G) (s : Safe G) : (linkW X l x common w s).attempts = l.attempts := by
  obtain ⟨ks, rs, ap, e⟩ := keyedW_eq X l x common w s
  unfold linkW; rw [e]
/-- The link owes nothing after this reply. -/
theorem idle_after {l : Link G} (h : l.fast = false ∨ l.attempts = 0) (hn : ¬ (l.n + 1 = 19 ∧ l.task.attempts ≠ 0)) (x : Cut G) (common : Bytes) (w : Wires G)
    (s : Safe G) : ((linkW X l x common w s).fast = false ∨ (linkW X l x common w s).attempts = 0) ∧ ¬ (linkW X l x common w s).Loaded := by
  obtain ⟨a, -, b⟩ := linkW_n X l x common w s
  exact ⟨by rwa [linkW_short, linkW_attempts], fun u => hn ⟨a ▸ u.1, b ▸ u.2.2⟩⟩
/-- A reply at a link before its commit point: both sides refuse its bytes, or the game steps on the common part that the
session reads. -/
theorem take_join_plain' (k : Kit G) (ch : Pick) (l : Link G) (H : Here G) (c e : ℕ) (common private' : Bytes)
    (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) (h : Host) (L : Line)
    (hL : L.past = [] ∧ L.host = h ∧ L.stopped = false) (hopen : l.isOpen = true) (hS : Same l H.l)
    (hidle : (l.fast = false ∨ l.attempts = 0) ∧ ¬ (l.n + 1 = 19 ∧ l.task.attempts ≠ 0))
    (hent : ∀ fd ∈ l.fields, l.party ∈ fd.senders l.task →
      Helped.Msg.Alike k X ch { w with links := w.links.set c { l with isOpen := false } } b f L (l.entry l.last fd) (H.entry l.last fd))
    (hk : ∀ x, l.cut common private' = some x → ∀ y ∈ x.ps, TagsIn y.1.1 → b.2.1.pairs.getD (l.keys y.1.2) [] = H.keys y.1.2)
    (he : l.runBelow = .inl e) (hw : l.attempts = 0 ∨ l.taken = H.l.taken) (hnd : (l.task.partyList ++ l.task.receiverList).Nodup)
    (hnw : ¬ (l.n = 22 ∧ isMake H.l.task = true)) (hfirst : H.l.n = 0 → H.lists = false ∧ H.echo = ∅)
    (hsec : ∀ x, l.cut common private' = some x → ¬ (l.n = 0 ∧ ¬ ∀ z ∈ x.ps, k.K.ct z.2) →
      Secrets (safeW k X l x common b.2.1 b.2.2) (linkW X l x common w b.2.1) (hereL X H x common h))
    (g : Broadcast G × (Party G → Vals) → Run G γ) :
    (∃ more ee L', runW k X ch (l.reply k c common private') w b f =
        ((none, { w with links := w.links.set c { l with isOpen := false } }), (b.1, { b.2.1 with pairs := b.2.1.pairs ++ more }, b.2.2), f) ∧
      next X (Run.prog (Here.take0 k.K common private' >>= g) H) L = .done (.error ee) L' ∧ Mute ee) ∨
    ∃ x named d, l.cut common private' = some x ∧ ¬ (l.n = 0 ∧ ¬ ∀ z ∈ x.ps, k.K.ct z.2) ∧
      runW k X ch (l.reply k c common private') w b f =
        runW k X ch (replyTail c l.task (linkW X l x common w b.2.1) (commonW X l x common w b.2.1)
            (vaultAt k X ch .look (b.1, safeW k X l x common b.2.1 b.2.2, b.2.2) f).1
            (coreAt X ch (.reply e (commonW X l x common w b.2.1) (privOf (linkW X l x common w b.2.1) x (badOf X l H x) named)
              (d.getD · 0) 0) (vaultAt k X ch .look (b.1, safeW k X l x common b.2.1 b.2.2, b.2.2) f).2.1.1
              (vaultAt k X ch .look (b.1, safeW k X l x common b.2.1 b.2.2, b.2.2) f).2.2).1)
          { w with links := w.links.set c { l with isOpen := false } }
          ((coreAt X ch (.reply e (commonW X l x common w b.2.1) (privOf (linkW X l x common w b.2.1) x (badOf X l H x) named)
              (d.getD · 0) 0) (vaultAt k X ch .look (b.1, safeW k X l x common b.2.1 b.2.2, b.2.2) f).2.1.1
              (vaultAt k X ch .look (b.1, safeW k X l x common b.2.1 b.2.2, b.2.2) f).2.2).2.1,
            safeW k X l x common b.2.1 b.2.2, b.2.2)
          (coreAt X ch (.reply e (commonW X l x common w b.2.1) (privOf (linkW X l x common w b.2.1) x (badOf X l H x) named)
              (d.getD · 0) 0) (vaultAt k X ch .look (b.1, safeW k X l x common b.2.1 b.2.2, b.2.2) f).2.1.1
              (vaultAt k X ch .look (b.1, safeW k X l x common b.2.1 b.2.2, b.2.2) f).2.2).2.2 ∧
      next X (Run.prog (Here.take0 k.K common private' >>= g) H) L =
        (match endOut x (commonL X H x common) (badOf X l H x)
            (midHere l.n x (commonL X H x common) (hereL X H x common h) named d (hereL X H x common h).wide) with
          | .error ee => .done (.error ee) (endLine x (commonL X H x common) (badOf X l H x)
              (midHere l.n x (commonL X H x common) (hereL X H x common h) named d (hereL X H x common h).wide) L)
          | .ok (y, M) => next X (Run.prog (g y) M) L) := by
  rw [reply_pre_post, replyPre_eq, take_eq, LawfulMonad.bind_assoc, lTests_bind]
  rcases tests_join (k := k) (X := X) (ch := ch) l H c common private' (wRest k l common (replyOwe c))
      (fun H x bad => headRest common H x bad >>= fun y => Here.takeTail k.K y >>= g) w b f L hL.1 hopen hS rfl hent hk with
    ⟨hw1, ee, hee, hl1⟩ | ⟨x, hx, hw1, hl1⟩
  · left
    refine ⟨[], ee, L, ?_, hl1, hee⟩
    rw [hw1]; simp only [List.append_nil]
  · obtain ⟨hfail, hok⟩ := rest_join (k := k) (X := X) (ch := ch) l H common x (badOf X l H x) (replyOwe c)
      (fun _ _ _ _ _ => (pure () : Run G Unit)) w { w with links := w.links.set c { l with isOpen := false } } b f h L hL hS hidle.1
    rw [hl1]
    have hn : H.l.n = l.n := hS.n.symm
    by_cases hc : l.n = 0 ∧ ¬ ∀ z ∈ x.ps, k.K.ct z.2
    · left
      obtain ⟨⟨more, hm⟩, -⟩ := hfail hc
      refine ⟨more, ?_⟩
      have h0 : H.l.n = 0 := by rw [hn]; exact hc.1
      have h1 : ¬ headT2 X common H x := fun u => by have := u.1; rw [(hfirst h0).1] at this; cases this
      have hm4 : ((H.echo.erase H.l.party).filter (· ∈ badOf X l H x)).min = none := by rw [(hfirst h0).2]; rfl
      rw [head_ok X common H x _ L L _ _ _ (headOut_ok X common H x _ L h1 hm4), takeTail_eq]
      simp only [LawfulMonad.bind_assoc]
      rw [next_run_bind_ok X (endsR_get (X := X) _ L)]
      obtain ⟨L', hL'⟩ := (keyed_ends X k.K { H with l := headLink X common H x } x h L hL).2 hc.2
      refine ⟨.malformed, L', by rw [hw1, hm], ?_, Or.inl rfl⟩
      rw [if_pos (show H.l.n = 0 from h0)]
      exact next_run_bind_err X (endsR_lift_err hL')
    · right
      obtain ⟨hw2, -⟩ := hok hc
      obtain ⟨hn', he', ht'⟩ := linkW_n X l x common w b.2.1
      have hS' := same_after X hS hw x common w b.2.1 h
      have hH : (hereL X H x common h).l.task = H.l.task := rfl
      have hsec2 := hsec x hx hc
      obtain ⟨named, d, hv, hmid⟩ := step_plain k X ch (linkW X l x common w b.2.1) (hereL X H x common h) l.n e
        (commonW X l x common w b.2.1) ⟨fun _ => none, (linkW X l x common w b.2.1).received x, badOf X l H x⟩ x
        (commonL X H x common) (fun _ => (pure (commonL X H x common, headList X common H x) : Run G _) >>= g)
        { H with l := headLink X common H x }
        (vaultAt k X ch .look (b.1, safeW k X l x common b.2.1 b.2.2, b.2.2) f).2.1
        (vaultAt k X ch .look (b.1, safeW k X l x common b.2.1 b.2.2, b.2.2) f).2.2 L
        (by rw [he', he]) hn' hS' (by rw [look_safe]; exact hsec2) (by rw [ht']; exact hnd) (by rw [hH]; exact hnw)
      refine ⟨x, named, d, hx, hc, ?_, ?_⟩
      · obtain ⟨i1, i2⟩ := idle_after X hidle.1 hidle.2 x common w b.2.1
        rw [hw1, hw2, owe_idle i1 i2, reply_post_tail, runW_bind, runW_down_take]
        simp only [deposits_idle i2]
        rw [runW_bind, runW_down_take, hv]
        rfl
      · refine local_after X k.K common H x (badOf X l H x) L L (hereL X H x common h)
          (midHere l.n x (commonL X H x common) (hereL X H x common h) named d (hereL X H x common h).wide) g ?_ ?_
          (by unfold midHere hereL; split <;> rfl) (by unfold midHere hereL; split <;> rfl)
          (by unfold midHere hereL; split <;> rfl) (by unfold midHere hereL; split <;> rfl)
          (by unfold midHere hereL; split <;> rfl) (by unfold midHere hereL; split <;> rfl)
        · intro κ
          by_cases h0 : H.l.n = 0
          · exact key_zero X k.K common H x h L hL h0 rfl (by
              by_contra hh; exact hc ⟨by rw [← hn]; exact h0, hh⟩) κ
          · exact key_ne X k.K common H x h L h0 κ
        · rw [hn, hmid, next_run_bind_ok X (endsR_pure _ _ _)]
theorem local_after_R (K : Kem) (common : Bytes) (H : Here G) (x : Cut G) (bad : Finset (Party G)) (L LK : Line)
    (HK M : Here G) (g : Broadcast G × (Party G → Vals) → Run G γ) (R : Next (Except Halt (γ × Here G)))
    (hkey : ∀ κ : Here G → Run G γ, next X (Run.prog (lift (if H.l.n = 0 then
        ({ H with l := headLink X common H x } : Here G).keyed K x else pure { H with l := headLink X common H x }) >>= κ)
        { H with l := headLink X common H x }) L = next X (Run.prog (κ HK) { H with l := headLink X common H x }) LK)
    (hmid : next X (Run.prog (takeMid H.l.n x (commonL X H x common) HK
        (fun _ => (pure (commonL X H x common, headList X common H x) : Run G _) >>= g)) { H with l := headLink X common H x }) LK = R)
    (h1 : M.lists = H.lists) (h2 : M.echo = H.echo) (h3 : M.l.party = H.l.party) (h4 : M.l.last = H.l.last)
    (h5 : M.l.task = H.l.task) (h6 : (if M.spread then M.l.received x false else (commonL X H x common).list) = headList X common H x) :
    next X (Run.prog (headRest common H x bad >>= fun y => Here.takeTail K y >>= g) H) L =
      match endOut x (commonL X H x common) bad M with
      | .error ee => .done (.error ee) (endLine x (commonL X H x common) bad M L)
      | .ok _ => R := by
  obtain ⟨hE, hEL⟩ := endOut_like X common H x bad M L h1 h2 h3 h4 h5 h6
  rw [hE, hEL]
  by_cases ht2 : headT2 X common H x
  · rw [if_pos ht2, if_pos ht2, head_err X common H x bad L L (.failed .inconsistent) _ (headOut_t2 X common H x bad L ht2)]
  · rw [if_neg ht2, if_neg ht2]
    rcases hm4 : ((H.echo.erase H.l.party).filter (· ∈ bad)).min with _ | j
    · rw [head_ok X common H x bad L L _ _ _ (headOut_ok X common H x bad L ht2 hm4), takeTail_eq]
      simp only [LawfulMonad.bind_assoc]
      rw [next_run_bind_ok X (endsR_get (X := X) _ L)]
      rw [hkey, takeMid_bind]
      exact hmid
    · have hO := headOut_t4 X common H x bad L j ht2 hm4
      by_cases ht : H.l.task.attempts = 0
      · rw [if_pos ht] at hO
        dsimp only; rw [if_pos ht, if_pos ht, head_err X common H x bad L L .falseTag _ hO]
      · rw [if_neg ht] at hO
        dsimp only; rw [if_neg ht, if_neg ht, head_err X common H x bad L _ .blame _ hO]

/-- The same at the 23rd reply of key generation, where both sides read a seed. -/
theorem take_join_wide' (k : Kit G) (ch : Pick) (l : Link G) (H : Here G) (c e : ℕ) (common private' : Bytes)
    (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) (h : Host) (L : Line) (v : Sixty') (u : List Sixty')
    (hL : L.past = [] ∧ L.host = h ∧ L.stopped = false) (hopen : l.isOpen = true) (hS : Same l H.l)
    (hlong : l.fast = false ∨ l.attempts = 0)
    (hent : ∀ fd ∈ l.fields, l.party ∈ fd.senders l.task →
      Helped.Msg.Alike k X ch { w with links := w.links.set c { l with isOpen := false } } b f L (l.entry l.last fd) (H.entry l.last fd))
    (hk : ∀ x, l.cut common private' = some x → ∀ y ∈ x.ps, TagsIn y.1.1 → b.2.1.pairs.getD (l.keys y.1.2) [] = H.keys y.1.2)
    (he : l.runBelow = .inl e) (hn22 : l.n = 22) (hmk : isMake H.l.task = true) (hf : f.u = v :: u)
    (g : Broadcast G × (Party G → Vals) → Run G γ) :
    (∃ more ee L', runW k X ch (l.reply k c common private') w b f =
        ((none, { w with links := w.links.set c { l with isOpen := false } }), (b.1, { b.2.1 with pairs := b.2.1.pairs ++ more }, b.2.2), f) ∧
      next X (Run.prog (Here.take0 k.K common private' >>= g) H) L = .done (.error ee) L' ∧ Mute ee) ∨
    ∃ x, l.cut common private' = some x ∧
      runW k X ch (l.reply k c common private') w b f =
        runW k X ch (replyTail c l.task (linkW X l x common w b.2.1) (commonW X l x common w b.2.1)
            (vaultAt k X ch .look (b.1, safeW k X l x common b.2.1 b.2.2, b.2.2) f).1
            (coreAt X ch (.reply e (commonW X l x common w b.2.1) (privOf (linkW X l x common w b.2.1) x (badOf X l H x) [])
              (([] : List Pair).getD · 0) (wideW X (safeW k X l x common b.2.1 b.2.2) v))
              (vaultAt k X ch .look (b.1, safeW k X l x common b.2.1 b.2.2, b.2.2) f).2.1.1 ⟨u, f.i⟩).1)
          { w with links := w.links.set c { l with isOpen := false } }
          ((coreAt X ch (.reply e (commonW X l x common w b.2.1) (privOf (linkW X l x common w b.2.1) x (badOf X l H x) [])
              (([] : List Pair).getD · 0) (wideW X (safeW k X l x common b.2.1 b.2.2) v))
              (vaultAt k X ch .look (b.1, safeW k X l x common b.2.1 b.2.2, b.2.2) f).2.1.1 ⟨u, f.i⟩).2.1,
            wideSafe X (safeW k X l x common b.2.1 b.2.2) v, b.2.2)
          (coreAt X ch (.reply e (commonW X l x common w b.2.1) (privOf (linkW X l x common w b.2.1) x (badOf X l H x) [])
              (([] : List Pair).getD · 0) (wideW X (safeW k X l x common b.2.1 b.2.2) v))
              (vaultAt k X ch .look (b.1, safeW k X l x common b.2.1 b.2.2, b.2.2) f).2.1.1 ⟨u, f.i⟩).2.2 ∧
      next X (Run.prog (Here.take0 k.K common private' >>= g) H) L =
        match endOut x (commonL X H x common) (badOf X l H x)
            (midHere 22 x (commonL X H x common) (hereL X H x common h) [] [] (wideL X h)) with
        | .error ee => .done (.error ee) (endLine x (commonL X H x common) (badOf X l H x)
            (midHere 22 x (commonL X H x common) (hereL X H x common h) [] [] (wideL X h)) L)
        | .ok _ => next X (Run.prog (g (commonL X H x common, headList X common H x))
            (midHere 22 x (commonL X H x common) (hereL X H x common h) [] [] (wideL X h))) (lineW L h) := by
  rw [reply_pre_post, replyPre_eq, take_eq, LawfulMonad.bind_assoc, lTests_bind]
  rcases tests_join (k := k) (X := X) (ch := ch) l H c common private' (wRest k l common (replyOwe c))
      (fun H x bad => headRest common H x bad >>= fun y => Here.takeTail k.K y >>= g) w b f L hL.1 hopen hS rfl hent hk with
    ⟨hw1, ee, hee, hl1⟩ | ⟨x, hx, hw1, hl1⟩
  · left
    refine ⟨[], ee, L, ?_, hl1, hee⟩
    rw [hw1]; simp only [List.append_nil]
  · right
    have hn : H.l.n = l.n := hS.n.symm
    have h0 : H.l.n ≠ 0 := by rw [hn, hn22]; decide
    have hc : ¬ (l.n = 0 ∧ ¬ ∀ z ∈ x.ps, k.K.ct z.2) := fun hh => by rw [hn22] at hh; exact absurd hh.1 (by decide)
    obtain ⟨-, hok⟩ := rest_join (k := k) (X := X) (ch := ch) l H common x (badOf X l H x) (replyOwe c)
      (fun _ _ _ _ _ => (pure () : Run G Unit)) w { w with links := w.links.set c { l with isOpen := false } } b f h L hL hS hlong
    obtain ⟨hw2, -⟩ := hok hc
    obtain ⟨hn', he', ht'⟩ := linkW_n X l x common w b.2.1
    have hmk' : isMake (hereL X H x common h).l.task = true := hmk
    have hmkW : isMake (linkW X l x common w b.2.1).task = true := by rw [ht', hS.t]; exact hmk
    have hkey := fun κ => key_ne X (γ := γ) k.K common H x h L h0 κ
    have hn22' : H.l.n = 22 := by rw [hn, hn22]
    refine ⟨x, hx, ?_, ?_⟩
    · obtain ⟨i1, i2⟩ := idle_after X hlong (fun u => by omega) x common w b.2.1
      rw [hw1, hw2, owe_idle i1 i2, reply_post_tail, runW_bind, runW_down_take]
      simp only [deposits_idle i2]
      rw [runW_bind, runW_down_take, step_wide k X ch _ e _ _ _ _ v u (by rw [he', he]) (by rw [hn', hn22]) hmkW
        (by rw [look_feed]; exact hf)]
      rfl
    · rw [hl1]
      refine local_after_R X k.K common H x (badOf X l H x) L L (hereL X H x common h)
        (midHere 22 x (commonL X H x common) (hereL X H x common h) [] [] (wideL X h)) g _ hkey ?_
        (by unfold midHere hereL; split <;> rfl) (by unfold midHere hereL; split <;> rfl)
        (by unfold midHere hereL; split <;> rfl) (by unfold midHere hereL; split <;> rfl)
        (by unfold midHere hereL; split <;> rfl) (by unfold midHere hereL; split <;> rfl)
      rw [hn22', mid_wide_local X (hereL X H x common h) x (commonL X H x common) _ _ L h hL hmk',
        next_run_bind_ok X (endsR_pure _ _ _)]
theorem headT2_false (common : Bytes) (H : Here G) (x : Cut G)
    (hown : H.spread = false → H.lists = true → ∃ y, x.listed H.l.party = some y ∧
      MoulinHelped.unpack (y.1.entry H.l.task H.l.party) y.2 = H.l.last.entry H.l.party) (hsk : H.spread = true → H.l.task.slots = 0) :
    ¬ headT2 X common H x := by
  unfold headT2
  intro ⟨hl, hne⟩
  cases hs : H.spread
  · obtain ⟨y, hy, hu⟩ := hown hs hl
    rw [hs] at hne
    simp only [Bool.false_eq_true, ↓reduceIte, commonL] at hne
    apply hne
    simp only [Link.common, hy, Option.elim]
    exact hu
  · rw [hs] at hne
    have hk := hsk hs
    simp only [↓reduceIte, Link.received, hk, ne_eq, not_true_eq_false] at hne
end Refine.Helped
