import Graupel.Proof.HeadPoly
import Graupel.Proof.LastMessage.MirLeft
import Graupel.Proof.LastMessage.SignCore
import Graupel.Proof.LastMessage.SignLabel
import Graupel.Proof.LastMessage.SignLock
import Graupel.Proof.LastMessage.SignSet
import Graupel.Proof.LastMessage.SignTable
import Graupel.Proof.Top.MirLastAll
import Graupel.Proof.TwoRowsLimbs
import Graupel.Proof.TwoUpHeldTop
import Graupel.Proof.TwoWholeWideCountShares
import Graupel.Proof.TwoWholeWideJoinTop
import Graupel.Proof.TwoWholeWideMoreCount
import Graupel.Proof.TwoWholeWideWaitAll
import Graupel.Statement.Strong.Game
/-! # Graupel: the marks at a fixed table, and what the log shows of each party's picks -/
noncomputable section
namespace Graupel.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals handle position hashOf val_yields val_call beside avg_under first_under first_on fix_comp)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.LastMessage (Stays Does Watched sideOk sideNote onLeft watch)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ}
variable {α β δ X : Type}
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood

/-! ## The marks at a fixed table -/
section
variable (ora : (z : Oracle) → z.Ans)
def openVal (S : Finset Party) (v : Party → Opener → Digest × β) (L : ByParty Digest) (r : ByParty Opener) : Option (Party → Option β) :=
  let y (j : Party) := if j ∈ S then some (v j ((r j).getD 0)) else none
  if ∀ j ∈ S, (y j).map (·.1) = L j then some fun j => (y j).map (·.2) else none
def chalVal (A : Mat) (μ : Bytes) (w : Rounded) : Option Pick :=
  let o (j : Fin 16) := ora (.H (rankedPoints A μ w j)); let c (j : Fin 16) := sampleInBall (ora (.H (take 48 (o j))))
  (firstGood c).map fun j => (fun i => o j (i.castLE (by decide)), c j)
def pickVal (A : Mat) (μ : Bytes) (S : Finset Party) (rid : Digest) (x : Bodies) (o : Attempt → ByParty Opener) (a : Attempt) :
    Option (Option Pick) := (openVal S (fun j o => ora (.wCommit rid a j o)) (x a).2 (o a)).map fun streams =>
  chalVal ora A μ ((x a).1 - ∑ j ∈ S, (streams j).getD 0)
variable (F T N) (w : Log (scheme F T N)) (h : Threshold.Holding types) (msg μ : Bytes)
def eventVal : Event (scheme F T N) → List Bytes
  | .step c run (.inr (.openers o)) (.valueShares _) _ => (requestOf F T N w c run).elim [] fun (r, rid) =>
      (bodiesOf F T N w c rid).elim [] fun x => (List.finRange 56).filterMap fun a => Option.map (fun y => List.ofFn y.1)
        (if r.share = h ∧ r.msg = msg ∧ AnsweredOn F T N w r o a then (pickVal ora w.pub.A μ r.signers rid x o a).join else none)
  | _ => []
def marksVal : List Bytes := (w.events.map (eventVal F T N ora w h msg (muOf (fun y => ora (.H y)) w.pub.pk msg))).flatten
variable {ora} {ev : Code E δ → X} (u : ∀ z, Yields ev (oracle z) (ora z))
include u
theorem yields_open (S rid a L r) : Yields ev (openAll S (fun j o => oracle (.wCommit rid a j o)) L r)
    (openVal S (fun j o => ora (.wCommit rid a j o)) L r) :=
  (Yields.each (w := fun j => if j ∈ S then some (ora (.wCommit rid a j ((r j).getD 0))) else none) fun j => by
    split_ifs; exacts [(u _).map _, .pure _]).map _
theorem yields_chal (A μ w) : Yields ev (pickChallenge A μ w) (chalVal ora A μ w) :=
  (Yields.each fun j => u (.H (rankedPoints A μ w j))).bind ((Yields.each fun j =>
    (u (.H (take 48 (ora (.H (rankedPoints A μ w j)))))).map sampleInBall).bind (.pure _))
theorem yields_pick (A μ S rid x o a) : Yields ev (pickOf A μ S rid x o a) (pickVal ora A μ S rid x o a).join := by
  refine (yields_open u S rid a _ _).bind ?_
  unfold pickVal
  cases openVal S (fun j o => ora (.wCommit rid a j o)) (x a).2 (o a)
  exacts [.pure _, yields_chal u _ _ _]
theorem yields_step (A μ S rid x o a) : Yields ev (openAll S (fun j o => oracle (.wCommit rid a j o)) (x a).2 (o a) >>= fun
      | none => pure none
      | some streams => some <$> pickChallenge A μ ((x a).1 - ∑ j ∈ S, (streams j).getD 0)) (pickVal ora A μ S rid x o a) := by
  refine (yields_open u S rid a _ _).bind ?_
  unfold pickVal
  cases openVal S (fun j o => ora (.wCommit rid a j o)) (x a).2 (o a)
  exacts [.pure _, (yields_chal u _ _ _).map _]
theorem yields_marks : Yields ev (marks F T N w h msg) (marksVal F T N ora w h msg) := by
  refine (Proof.Sign.yields_digest (v := fun y => ora (.H y)) (fun y => u (.H y)) _ _).bind (Yields.map _ ?_)
  refine yields_loop (fun e => ?_) _ []
  unfold eventVal
  split
  swap
  · next no => split; exacts [(no _ _ _ _ _ rfl).elim, .pure _]
  next c run o _ _ =>
  dsimp only
  cases requestOf F T N w c run with
  | none => exact .pure _
  | some q =>
    obtain ⟨r, rid⟩ := q
    dsimp only [Option.elim]
    cases bodiesOf F T N w c rid with
    | none => exact .pure _
    | some x => exact (Yields.each fun a => by split_ifs; exacts [yields_pick u _ _ _ _ _ _ _, .pure _]).map _
end
theorem yields_stays {ora : (z : Oracle) → z.Ans} (P : δ → Seen E → Prop) (l : Seen E) (z) :
    Yields (Stays (answers F ora) lists P · l) (oracle z) (ora z) := fun _ => propext ⟨fun h => h _ rfl, fun h _ e => e ▸ h⟩

/-! ## One step of a party -/
variable (F) in
structure Made (ora : (z : Oracle) → z.Ans) (s : State E) (r : ℕ) (x : Input) (y : Output × State E) (l : Seen E) : Prop where
  idle : s.run r = .idle → y = (.refused, s) ∨ (∃ t, x = .start t) ∨ ∃ S rid I m, x = .sign S rid I m
  commit : ∀ rid z, y.1 = .commitments rid z → s.batch rid = none ∧ (s.run r).Early ∧ y.2.run r = .bound rid ∧ y.2.batch rid ≠ none
  done : y.1 = .done → ∃ rid, s.run r = .bound rid ∧ y.2.run r = .idle
  stay : ∀ rid, s.run r = .bound rid → y.2.run r = .bound rid ∨ y.2.run r = .idle
  bound : ∀ rid, y.2.run r = .bound rid → s.run r = .bound rid ∨ ∃ z, y.1 = .commitments rid z
  batch : ∀ rid, s.batch rid ≠ none → y.2.batch rid ≠ none
  ready : ∀ rid t v b kept, y.2.batch rid = some (.ready t v b kept) → (∃ kept', s.batch rid = some (.ready t v b kept')) ∨
    y.1 = .done ∧ s.run r = .bound rid ∧ x = .bodies b
  opened : ∀ t rid v m b kept, y.2.run r = .opened t rid v m b kept → s.run r = y.2.run r ∨ ∃ v₀ kept' I,
    s.batch rid = some (.ready t v₀ b kept') ∧ v = F.hash (.request v₀ I m) ∧ .request v₀ I m ∈ l
  told : ∀ t rid v live, y.2.run r = .told t rid v live → s.run r = y.2.run r ∨ ∃ v₁ m b kept o,
    s.run r = .opened t rid v₁ m b kept ∧ v = F.hash (.openers v₁ o) ∧ .openers v₁ o ∈ l ∧
    ∀ a k, live a = some k → pickVal ora s.secrets.table.A m t.signers rid b o a = some (some k.2)
section
variable {ora : (z : Oracle) → z.Ans} {s : State E} {r : ℕ} {x : Input} {l : Seen E} {o : Output} {u : Run E}
theorem store_ne {rid rid' b} (h : s.batch rid' ≠ none) : (s.store rid b).batch rid' ≠ none := by
  by_cases e : rid' = rid
  · subst e; exact (update_self ..).trans_ne nofun
  · exact (update_of_ne e ..).trans_ne h
theorem store_ready {rid rid' w t v b kept} (h : (s.store rid w).batch rid' = some (.ready t v b kept)) :
    s.batch rid' = some (.ready t v b kept) ∨ rid' = rid ∧ w = .ready t v b kept := by
  by_cases e : rid' = rid
  · subst e; simp only [State.store, update_self] at h; exact .inr ⟨rfl, Option.some.inj h⟩
  · simp only [State.store, update_of_ne e] at h; exact .inl h
theorem Made.refuse : Made F ora s r x (.refused, s) l :=
  ⟨fun _ => .inl rfl, nofun, nofun, fun _ => .inl, fun _ => .inl, fun _ => id, fun _ _ _ _ _ e => .inl ⟨_, e⟩,
    fun _ _ _ _ _ _ _ => .inl rfl, fun _ _ _ _ _ => .inl rfl⟩
/-- The run moves to a state u that is idle or early, and the output is neither commitments nor done. -/
theorem Made.put (a : u = .idle ∨ u.Early) (b : (∀ rid z, o ≠ .commitments rid z) ∧ o ≠ .done)
    (c : s.run r = .idle → (∃ t, x = .start t) ∨ ∃ S rid I m, x = .sign S rid I m) (d : ∀ rid, s.run r = .bound rid → u = .idle) :
    Made F ora s r x (o, s.put r u) l := by
  have no {v : Run E} (e : (s.put r u).run r = v) (n : v ≠ .idle ∧ ¬ v.Early) : False :=
    a.elim (fun z => n.1 ((put_run.symm.trans e).symm.trans z)) fun z => n.2 ((put_run.symm.trans e) ▸ z)
  exact ⟨fun e => .inr (c e), fun _ _ e => (b.1 _ _ e).elim, fun e => (b.2 e).elim, fun rid e => .inr (put_run.trans (d rid e)),
    fun _ e => (no e ⟨nofun, id⟩).elim, fun _ => id, fun _ _ _ _ _ e => .inl ⟨_, e⟩, fun _ _ _ _ _ _ e => (no e ⟨nofun, id⟩).elim,
    fun _ _ _ _ e => (no e ⟨nofun, id⟩).elim⟩
theorem Made.drop {rid} (c : s.run r ≠ .idle) : Made F ora s r x (.dropped, (s.put r .idle).store rid .dropped) l :=
  { Made.put (F := F) (ora := ora) (s := s) (r := r) (x := x) (l := l) (o := .dropped) (.inl rfl) ⟨nofun, nofun⟩ (fun e => (c e).elim)
      fun _ _ => rfl with
    idle := fun e => (c e).elim
    commit := nofun
    batch := fun _ => store_ne (s := s.put r .idle)
    ready := fun _ _ _ _ _ e => .inl ⟨_, (store_ready (s := s.put r .idle) e).resolve_right (fun z => nomatch z.2)⟩ }
end
theorem step_made (ora : (z : Oracle) → z.Ans) (s : State E) (r : ℕ) (x : Input) (l : Seen E) :
    Stays (answers F ora) lists (Made F ora s r x) (step s r x) l := by
  unfold step
  dsimp only
  split
  case h_1 e =>
    split_ifs
    exacts [stays_then fun _ _ _ => stays_then fun _ _ _ => stays_then fun _ _ _ => stays_then fun _ _ _ =>
      Made.put (.inr trivial) ⟨nofun, nofun⟩ (fun _ => .inl ⟨_, rfl⟩) (fun _ z => nomatch e.symm.trans z), Made.refuse]
  case h_2 e =>
    split_ifs
    exacts [Made.put (.inr trivial) ⟨nofun, nofun⟩ (fun z => nomatch e.symm.trans z) (fun _ z => nomatch e.symm.trans z),
      Made.put (.inl rfl) ⟨nofun, nofun⟩ (fun z => nomatch e.symm.trans z) fun _ _ => rfl]
  case h_3 e =>
    have stop {l} : Made F ora s r (.coinOpeners ‹_›) (.dropped, s.put r .idle) l :=
      Made.put (.inl rfl) ⟨nofun, nofun⟩ (fun z => nomatch e.symm.trans z) fun _ _ => rfl
    split_ifs
    swap; · exact stop
    refine stays_then fun y _ _ => ?_
    cases y
    · exact stop
    refine stays_then fun _ _ _ => stays_then fun _ _ _ => stays_then fun _ _ _ => stays_then fun _ _ _ =>
      stays_then fun _ _ _ => ?_
    split_ifs with u
    swap; · exact stop
    refine stays_then fun _ _ _ => ⟨fun z => (nomatch e.symm.trans z), fun _ _ z => ?_, nofun, fun _ z => (nomatch e.symm.trans z),
      fun _ z => .inr ?_, fun _ => store_ne (s := s.put r _), fun _ _ _ _ _ z => .inl ⟨_, (store_ready (s := s.put r _) z).resolve_right
        (fun q => nomatch q.2)⟩, fun _ _ _ _ _ _ z => (nomatch put_run.symm.trans z), (fun _ _ _ _ z => nomatch put_run.symm.trans z)⟩
    · cases z; exact ⟨u.2, e ▸ trivial, put_run, (update_self ..).trans_ne nofun⟩
    · cases put_run.symm.trans z; exact ⟨_, rfl⟩
  case h_4 e =>
    split
    · split_ifs
      swap; · exact Made.drop (e.trans_ne nofun)
      refine stays_over fun _ _ _ => ⟨fun z => (nomatch e.symm.trans z), nofun, fun _ => ⟨_, e, put_run⟩, fun _ _ => .inr put_run,
        fun _ z => (nomatch put_run.symm.trans z), fun _ => store_ne (s := s.put r _), fun _ _ _ _ _ z => ?_,
        fun _ _ _ _ _ _ z => (nomatch put_run.symm.trans z), (fun _ _ _ _ z => nomatch put_run.symm.trans z)⟩
      obtain q | ⟨rfl, q⟩ := store_ready (s := s.put r _) z
      · exact .inl ⟨_, q⟩
      · cases q; exact .inr ⟨rfl, e, rfl⟩
    · exact Made.refuse
  case h_5 signers rid I msg e =>
    split
    · next t view b kept e' =>
      split_ifs with u
      swap; · exact Made.refuse
      refine stays_digest (stays_hash (stays_then fun y l' sub => ⟨fun _ => .inr (.inr ⟨_, _, _, _, rfl⟩), nofun, nofun,
        fun _ z => (nomatch e.symm.trans z), fun _ z => (nomatch put_run.symm.trans z), fun _ => store_ne (s := s.put r _),
        fun _ _ _ _ _ z => .inl ?_, fun _ _ _ _ _ _ z => .inr ?_, (fun _ _ _ _ z => nomatch put_run.symm.trans z)⟩))
      · obtain q | ⟨rfl, q⟩ := store_ready (s := s.put r _) z
        · exact ⟨_, q⟩
        · cases q; exact ⟨_, e'⟩
      · cases put_run.symm.trans z
        exact ⟨view, kept, I, e', rfl, sub List.mem_cons_self⟩
    · exact Made.refuse
  case h_6 t rid view μ b kept o e =>
    split_ifs
    rotate_left
    · exact Made.drop (e.trans_ne nofun)
    · exact Made.refuse
    refine ((Yields.each (ev := (Stays (answers F ora) lists (Made F ora s r (.openers o)) · l)) (w := fun a => (kept a).map fun _ => pickVal ora s.secrets.table.A μ t.signers rid b o a) fun a => ?_) _).mpr ?_
    · cases kept a
      exacts [.pure _, (yields_step (yields_stays _ l) _ _ _ _ _ _ _).map _]
    split_ifs
    · exact Made.drop (e.trans_ne nofun)
    refine stays_hash (stays_over fun _ _ sub => ⟨fun z => (nomatch e.symm.trans z), nofun, nofun, fun _ z => (nomatch e.symm.trans z),
      fun _ z => (nomatch put_run.symm.trans z), fun _ => id, fun _ _ _ _ _ z => .inl ⟨_, z⟩,
      fun _ _ _ _ _ _ z => (nomatch put_run.symm.trans z), fun _ _ _ _ z => .inr ?_⟩)
    cases put_run.symm.trans z
    refine ⟨_, _, _, _, _, e, rfl, sub List.mem_cons_self, fun a k q => ?_⟩
    rcases h : kept a with _ | v <;> simp only [h] at q
    · cases q
    · rcases h' : pickVal ora s.secrets.table.A μ t.signers rid b o a with _ | _ | c <;> simp only [h', Option.map] at q <;> cases q
      rfl
  case h_7 e =>
    split_ifs
    exacts [stays_then fun _ _ _ => stays_over fun _ _ _ => Made.put (.inl rfl) ⟨nofun, nofun⟩ (fun z => nomatch e.symm.trans z)
      fun _ _ => rfl, Made.drop (e.trans_ne nofun), Made.refuse]
  case h_8 => exact Made.refuse
end Graupel.Mirror
