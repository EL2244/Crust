import Gyre.Party.Proof.SeedMember
/-! # A member reads its seeds at few places: messages, frames and deliveries -/
noncomputable section
namespace Gyre.Party.Seeds
open Common Classical Member
open Gyre.Engine (Plan)
variable {O : Oracles} {S S' : Keyed} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {x : Member} {id id' : Identity}

theorem run_rel (c : Ctx O S S' x id id') (hs : Stay x x) {r : Run} (hr : x.phase = .running r) (k b) :
    RelE x (x.run (put O S) E Ends (some id) r k b) ((ers x).run (put O S') E Ends (some id') r k b) := by
  have h := hs.members r hr
  have ask {i req} (e : request b i r.members x.batch.f = some req) : ∀ l ∈ req.active, l ∈ x.task.who.all := fun l m => h l (request_mem e l m)
  have c' : Ctx O S S' { x with approved := none } id id' := { c with }
  have lift {a a'} (m : Rel { x with approved := none } a a') : Rel x a a' := ⟨m.1, m.2.1, { m.2.2 with }⟩
  unfold run; dsimp only
  rw [if_neg (by simp), if_neg (by simp)]
  split
  · exact answer_rel c hs b
  · show RelE x (match parties b 0 x.batch.listed with | some l => _ | _ => _) (match parties b 0 x.batch.listed with | some l => _ | _ => _)
    cases parties b 0 x.batch.listed with
    | none => exact rfl
    | some l =>
      dsimp only; split
      · show RelE x ((request b _ r.members x.batch.f).elim _ _ >>= _) ((request b _ r.members x.batch.f).elim _ _ >>= _)
        cases e : request b (1 + l.length * (1 + sealBytes)) r.members x.batch.f with
        | none => exact rfl
        | some req => exact ⟨Prod.ext (answerParts_eq c (ask e)) rfl, answerParts_head, hs⟩
      · exact echo_rel h _
      · exact rfl
      · exact ⟨rfl, by simp, hs⟩
  · rename_i v k' _ _
    cases unpack b 0 v.length with
    | none => exact rfl
    | some o =>
      show RelE x ((request b _ r.members x.batch.f).elim _ _ >>= _) ((request b _ r.members x.batch.f).elim _ _ >>= _)
      cases e : request b (packedLen v.length) r.members x.batch.f with
      | none => exact rfl
      | some req => exact enter_rel c (ask e) _ h
  · show RelE x ((request b _ r.members x.batch.f).elim _ _ >>= _) ((request b _ r.members x.batch.f).elim _ _ >>= _)
    cases e : request b 0 r.members x.batch.f with
    | none => exact rfl
    | some req => exact ⟨Prod.ext (answerParts_eq c (ask e)) rfl, answerParts_head, hs⟩
  · split <;> rename_i q
    · rw [if_pos ((quorum_iff c h ..).2 q)]; exact enter_rel c (by simp) _ h
    · rw [if_neg (mt (quorum_iff c h ..).1 q)]; exact rfl
  · rw [opened_eq c h]
    cases x.opened (put O S) r _ _ b with
    | none => exact rfl
    | some o => exact enter_rel c (by simp) _ h
  · split <;> rename_i q
    · rw [if_pos (show (ers x).approved = _ from q)]; exact lift (enter_rel c' (by simp) _ h)
    · rw [if_neg (show ¬ (ers x).approved = _ from q)]; exact rfl
  · rw [show (ers x).approvals (put O S') b = x.approvals (put O S) b from rfl]
    cases x.approvals (put O S) b with
    | none => exact rfl
    | some o => exact enter_rel c (by simp) _ h
  · exact echo_rel (r := { r with vote := .cast }) h _
  · exact rfl
/-- The reply with the seed put in. -/
def patch (σ : Bytes) (r : Except Abort Bytes) : Except Abort Bytes := if r = pure (6 :: zeros 32) then pure (6 :: σ) else r
def Shown (x : Member) : Prop := ∃ r, x.phase = .running r ∧ r.vote = .disclosed
theorem patch_ne {σ} {r : Bytes} (h : r.head? ≠ some 6) : patch σ (pure r) = pure r := if_neg fun e => h (by cases e; rfl)
def RelH (x : Member) : Reply → Reply → Prop
  | .ok a, .ok a' => a'.2 = ers a.2 ∧ Stay x a.2 ∧ ¬ Shown x ∧ pure a.1 = patch x.seed (pure a'.1) ∧ (a'.1.head? = some 6 → Shown a.2)
  | .error e, .error e' => e' = e
  | _, _ => False
/-- A message after dealing. -/
theorem handle_rel (c : Ctx O S S' x id id') (hs : Stay x x) (k b) :
    RelH x (x.handle (put O S) H E Ends (some id) k b) ((ers x).handle (put O S') H E Ends (some id') k b) := by
  have of {a a'} (n : ¬ Shown x) (h : RelE x a a') : RelH x a a' := by
    cases a <;> cases a' <;> first | exact h | skip
    obtain ⟨rfl, b, c⟩ := h; exact ⟨rfl, c, n, (patch_ne b).symm, fun e => absurd e b⟩
  have e : (ers x).phase = x.phase := by have := hs.dealt; unfold ers; cases h : x.phase <;> simp_all [plain]
  unfold handle; rw [e]
  split
  · exact absurd ‹_› (hs.dealt _)
  · exact of (by simp [Shown, *]) (test_rel c ..)
  · exact of (by simp [Shown, *]) (answer_rel c hs b)
  · exact of (by simp [Shown, *]) (answered_rel c ..)
  · rename_i r hr; split
    · exact of (by simp [Shown, *]) (run_rel c hs hr ..)
    · split; exact rfl
      split <;> rename_i q
      · rw [if_pos ((quorum_iff c (hs.members r hr) ..).2 q)]
        exact ⟨rfl, stay_at (r := { r with vote := .disclosed }) (hs.members r hr), by simp [Shown, *], (if_pos rfl).symm, fun _ => ⟨_, rfl, rfl⟩⟩
      · rw [if_neg (mt (quorum_iff c (hs.members r hr) ..).1 q)]; exact rfl
    · exact rfl
  · exact rfl
theorem attest_eq (h : Signs O S S' id id') (b) : (ers x).attest (put O S') (some id') b = x.attest (put O S) (some id) b ∧
    ∀ r, x.attest (put O S) (some id) b = .ok r → r.head? ≠ some 6 := by
  unfold attest; dsimp only
  by_cases c : b.length ≠ 65 ∨ b.head? ≠ some 13
  · simp only [if_pos c]; exact ⟨rfl, fun _ e => by cases e⟩
  simp only [if_neg c]
  show (if x.stated ≠ some b.tail ∧ x.earlier ≠ some b.tail then _ else _) = _ ∧ _
  split
  · exact ⟨rfl, fun _ e => by cases e⟩
  · exact ⟨congrArg (fun s => Except.ok (14 :: s)) (h _ _ (by simp at c; simp [c.1])), fun _ e => by cases e; simp⟩
theorem Stay.trans {y z : Member} (a : Stay x y) (b : Stay y z) : Stay x z :=
  ⟨b.task.trans a.task, b.me.trans a.me, b.link.trans a.link, b.seed.trans a.seed, b.batch.trans a.batch, b.hedge.trans a.hedge, b.calls.trans a.calls, b.dealt,
    a.task ▸ b.members⟩
theorem Stay.self {y : Member} (a : Stay x y) : Stay y y := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, a.dealt, a.task ▸ a.members⟩
theorem Ctx.stay (c : Ctx O S S' x id id') {y : Member} (a : Stay x y) : Ctx O S S' y id id' :=
  ⟨a.task ▸ c.kind, c.len, a.task ▸ a.batch ▸ c.listed, by rw [a.task, a.seed, a.batch, a.me]; exact c.keys, c.signs, a.link ▸ c.kem⟩
/-- The last replies agree up to the seed, which is put in only after a disclosure. -/
def Last (x : Member) (l l' : Except Abort Bytes) : Prop := l = patch x.seed l' ∧ (l' = pure (6 :: zeros 32) → Shown x)
theorem last_error (e) : Last x (.error e) (.error e) := ⟨(if_neg (by simp [pure, Except.pure])).symm, by simp [pure, Except.pure]⟩
theorem last_ok {r : Bytes} (h : r.head? ≠ some 6) : Last x (pure r) (pure r) := ⟨(patch_ne h).symm, fun e => absurd (by cases e; rfl) h⟩
/-- The result of frames on both sides. -/
def Ends' (x : Member) (a a' : Except Abort Bytes × Member) : Prop := a'.2 = ers a.2 ∧ Last a.2 a.1 a'.1 ∧ Stay x a.2 ∧ (Shown x → Shown a.2)
theorem frames_rel (n : ℕ) (c : Ctx O S S' x id id') (hs : Stay x x) {l l'} (hl : Last x l l') (b) :
    Ends' x (frames (put O S) H E Ends (some id) n x l b) (frames (put O S') H E Ends (some id') n (ers x) l' b) := by
  induction n generalizing x l l' b with
  | zero => exact ⟨rfl, hl, hs, fun h => h⟩
  | succ n ih =>
    cases b with
    | nil => exact ⟨rfl, hl, hs, fun h => h⟩
    | cons u b =>
      unfold frames; dsimp only
      split; exact ⟨rfl, last_error _, hs, fun h => h⟩
      split
      · obtain ⟨e, f⟩ := attest_eq (x := x) c.signs (cut (u :: b) 8 (number (cut (u :: b) 4 4)))
        rw [e]; refine ⟨rfl, ?_, hs, fun h => h⟩
        dsimp only; generalize x.attest _ _ _ = a at f; cases a; exact last_error _; exact last_ok (f _ rfl)
      rw [show (ers x).seen = x.seen from rfl]
      split; exact ⟨rfl, last_error _, hs, fun h => h⟩
      split; exact ih c hs hl _
      generalize decide ((u :: b).length = 8 + number (cut (u :: b) 4 4)) = la
      have := handle_rel (H := H) (E := E) (Ends := Ends) (x := { x with last := la }) { c with } { hs with } ((cut (u :: b) 8 (number (cut (u :: b) 4 4))).headD 0).val
        (cut (u :: b) 8 (number (cut (u :: b) 4 4))).tail
      change RelH _ _ (handle _ _ _ _ { ers x with last := la, seen := x.seen } _ _ _) at this
      revert this
      cases handle _ _ _ _ { x with last := la } _ _ _ <;> cases handle _ _ _ _ { ers x with last := la, seen := x.seen } _ _ _ <;> intro this <;> first | exact this.elim | skip
      · cases this; exact ⟨rfl, last_error _, { hs with }, fun h => h⟩
      · rename_i a a'; obtain ⟨r, y⟩ := a; obtain ⟨r', y'⟩ := a'; obtain ⟨rfl, st, ns, p1, p2⟩ := this
        have st' : Stay x { y with seen := y.seen + 1 } := { st with }
        have := ih (x := { y with seen := y.seen + 1 }) (c.stay st') st'.self (l := pure r) (l' := pure r')
          ⟨st.seed ▸ p1, fun e => p2 (by cases e; rfl)⟩ ((u :: b).drop (8 + number (cut (u :: b) 4 4)))
        exact ⟨this.1, this.2.1, st'.trans this.2.2.1, fun h => absurd h ns⟩
/-- The batch in which a waiting member deals at this delivery. It reads no seed. -/
def opening (O : Oracles) : ℕ → Member → Bytes → Option Batch
  | n + 1, x, b@(_ :: _) =>
    let num := number (b.take 4); let len := number (cut b 4 4); let m := cut b 8 len
    if b.length < 9 ∨ len = 0 ∨ b.length < 8 + len then none else if num = 2 ^ 32 - 1 then none
    else if x.seen < num ∨ num = 2 ^ 32 - 2 then none else if num < x.seen then opening O n x (b.drop (8 + len))
    else if (m.headD 0).val = 1 then (batchOf O x.task m.tail).filter fun B => ¬ (x.me ∉ B.listed ∨
      cut m.tail (1 + B.listed.length + B.listed.idxOf x.me * (helloHead + sigBytes)) helloHead ≠ x.hello.take helloHead) else none
  | _, _, _ => none
theorem opening_batch {n x b B} (h : opening O n x b = some B) : ∃ b', batchOf O x.task b' = some B := by
  induction n generalizing b with
  | zero => cases h
  | succ n ih =>
    cases b with
    | nil => cases h
    | cons u b =>
      unfold opening at h; dsimp only at h
      split_ifs at h <;> first | exact ih h | exact ⟨_, (Option.filter_eq_some_iff.1 h).1⟩
structure Pre (O : Oracles) (S S' : Keyed) (x : Member) (id id' : Identity) : Prop where
  kind : x.task.kind ≠ .reshare
  len : ∀ k b, (O.digest k b).length = 64
  signs : Signs O S S' id id'
  kem : S'.linkKemSeed [] = S.linkKemSeed x.link
  links : ∀ l ∈ x.task.who.all, S'.linkCoins [] (O.digest 9 (x.task.who.linkKey l)) = S.linkCoins x.link (O.digest 9 (x.task.who.linkKey l))
  session : S'.sessionSeed = fun _ _ _ => zeros 32
theorem handle_hello {y : Member} {bs me k b} (h : y.phase = .hello bs) :
    y.handle O H E Ends me k b = if k = 1 then y.start O me bs b else throw .outOfTurn := by
  unfold handle; rw [h]; split <;> simp_all
theorem frames_hello (n : ℕ) (c : Pre O S S' x id id') {bs} (hp : x.phase = .hello bs) {l} (hl : Last x l l) (b)
    (hk : ∀ B ∈ opening O n x b, Keys S S' (· ∈ x.task.who.all) (S.sessionSeed bs B.sid x.me) (zeros 32) B.sid x.me) :
    let a := frames (put O S) H E Ends (some id) n x l b; let a' := frames (put O S') H E Ends (some id') n (ers x) l b
    a'.2 = ers a.2 ∧ Last a.2 a.1 a'.1 ∧ (opening O n x b = none → ∃ l, a.2 = { x with last := l }) ∧
      ∀ B ∈ opening O n x b, Stay { x with batch := B, seed := S.sessionSeed bs B.sid x.me } a.2 := by
  induction n generalizing l b with
  | zero => exact ⟨rfl, hl, fun _ => ⟨_, rfl⟩, by simp [opening]⟩
  | succ n ih =>
    cases b with
    | nil => exact ⟨rfl, hl, fun _ => ⟨_, rfl⟩, by simp [opening]⟩
    | cons u b =>
      unfold opening at hk ⊢; unfold frames; dsimp only at hk ⊢
      split; exact ⟨rfl, last_error _, fun _ => ⟨_, rfl⟩, by simp⟩
      split
      · obtain ⟨e, f⟩ := attest_eq (x := x) c.signs (cut (u :: b) 8 (number (cut (u :: b) 4 4)))
        rw [e]; refine ⟨rfl, ?_, fun _ => ⟨_, rfl⟩, by simp⟩
        dsimp only; generalize x.attest _ _ _ = a at f; cases a; exact last_error _; exact last_ok (f _ rfl)
      rw [show (ers x).seen = x.seen from rfl]
      split; exact ⟨rfl, last_error _, fun _ => ⟨_, rfl⟩, by simp⟩
      split
      · rename_i h1 h2 h3 h4; rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4] at hk; exact ih hl _ hk
      rename_i h1 h2 h3 h4; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4] at hk
      generalize cut (u :: b) 8 (number (cut (u :: b) 4 4)) = m at hk ⊢
      generalize decide ((u :: b).length = 8 + number (cut (u :: b) 4 4)) = la
      have e : (ers x).phase = .hello [] := by simp [ers, hp, plain]
      rw [handle_hello (y := { ers x with last := la, seen := x.seen }) e, handle_hello (y := { x with last := la }) hp]
      by_cases k : (m.headD 0).val = 1
      swap
      · simp only [if_neg k]; exact ⟨rfl, last_error _, fun _ => ⟨_, rfl⟩, by simp⟩
      simp only [if_pos k] at hk ⊢; unfold start; dsimp only
      rw [show batchOf (put O S') (ers x).task m.tail = batchOf O x.task m.tail from rfl, show batchOf (put O S) x.task m.tail = batchOf O x.task m.tail from rfl]
      cases hB : batchOf O x.task m.tail with
      | none => exact ⟨rfl, last_error _, fun _ => ⟨_, rfl⟩, by simp⟩
      | some B =>
        rw [hB] at hk
        simp only [show (ers x).me = x.me from rfl, show (ers x).link = [] from rfl, show (ers x).task = x.task from rfl,
          show (ers x).hello = x.hello from rfl, c.session]
        by_cases v : x.me ∉ B.listed ∨ cut m.tail (1 + B.listed.length + B.listed.idxOf x.me * (helloHead + sigBytes)) helloHead ≠ x.hello.take helloHead
        · simp only [if_pos v, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
          exact ⟨rfl, last_error _, fun _ => ⟨_, rfl⟩, by simp [Option.filter, -not_or, v]⟩
        have hf : (some B).filter (fun B => ¬ (x.me ∉ B.listed ∨ cut m.tail (1 + B.listed.length + B.listed.idxOf x.me * (helloHead + sigBytes))
          helloHead ≠ x.hello.take helloHead)) = some B := by simp only [Option.filter, v]; simp
        rw [hf] at hk ⊢
        have K := hk B rfl
        simp only [if_neg v]
        rw [seals_eq K (batchOf_mem hB) c.links, deal_eq K (batchOf_mem hB), c.signs _ (B.named (put O S') 14 x.me _) (c.len ..)]
        generalize B.deal (put O S) x.me _ _ = d
        let y : Member := { x with batch := B, seed := S.sessionSeed bs B.sid x.me, phase := .dealt d.header d.own [], seen := x.seen + 1, last := la }
        have st : Stay y y := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [y], by simp [y]⟩
        have := frames_rel (H := H) (E := E) (Ends := Ends) n (x := y) ⟨c.kind, c.len, batchOf_mem hB, K, c.signs, c.kem⟩ st
          (last_ok (r := 1 :: d.header ++ id.sign (put O S) "gyre/header" (B.named O 14 x.me d.header) ++ d.parcels.flatten) (by simp))
          ((u :: b).drop (8 + number (cut (u :: b) 4 4)))
        exact ⟨this.1, this.2.1, by simp, fun B' e => by cases e; exact { this.2.2.1 with }⟩
/-- What holds of a member between deliveries. -/
structure Fit (x : Member) : Prop where
  kind : x.task.kind ≠ .reshare
  dealt : (∀ b, x.phase ≠ .hello b) → Stay x x ∧ (∀ l ∈ x.batch.listed, l ∈ x.task.who.all) ∧ x.batch.sid.length = 64
def opens (O : Oracles) (x : Member) (b : Bytes) : Option Batch := match x.phase with | .hello _ => opening O b.length x b | _ => none
theorem opening_calls (n) (x : Member) (c b) : opening O n { x with calls := c } b = opening O n x b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => cases b; rfl; unfold opening; simp only [ih]
def soft : Except Abort Bytes × Member → Except Abort Bytes × Member
  | (.error .tooFew, y) | (.error .notApproved, y) => (pure (13 :: word y.seen), y)
  | y => y
theorem step_eq (me b) : x.step O H E Ends me b = soft (frames O H E Ends (me.map fun id => { id with fresh := O.hedge x.hedge ((x.calls + 1) % 2 ^ 64) })
    b.length { x with calls := (x.calls + 1) % 2 ^ 64 } (if b = [] then pure (9 :: word x.seen) else throw .outOfTurn) b) := by
  unfold step soft; dsimp only; split <;> simp_all
/-- What a delivery keeps and sets. -/
def After (O : Oracles) (S : Keyed) (x : Member) (b : Bytes) (z : Member) : Prop :=
  Fit z ∧ z.hedge = x.hedge ∧ z.calls = (x.calls + 1) % 2 ^ 64 ∧ z.task = x.task ∧ z.me = x.me ∧ z.link = x.link ∧ (Shown x → Shown z) ∧
    match x.phase, opens O x b with
    | .hello bs, some B => (∀ b, z.phase ≠ .hello b) ∧ z.batch = B ∧ z.seed = S.sessionSeed bs B.sid x.me
    | .hello _, none => z.phase = x.phase ∧ z.batch = x.batch
    | _, _ => (∀ b, z.phase ≠ .hello b) ∧ z.batch = x.batch ∧ z.seed = x.seed
/-- A delivery. -/
theorem step_rel (f : Fit x) (P : Pre O S S' x { id with fresh := S.hedge x.hedge ((x.calls + 1) % 2 ^ 64) }
      { id' with fresh := S'.hedge [] ((x.calls + 1) % 2 ^ 64) }) (b)
    (k1 : (∀ b, x.phase ≠ .hello b) → Keys S S' (· ∈ x.task.who.all) x.seed (zeros 32) x.batch.sid x.me)
    (k2 : ∀ bs, x.phase = .hello bs → ∀ B ∈ opens O x b, Keys S S' (· ∈ x.task.who.all) (S.sessionSeed bs B.sid x.me) (zeros 32) B.sid x.me) :
    let a := x.step (put O S) H E Ends (some id) b; let a' := (ers x).step (put O S') H E Ends (some id') b
    a'.2 = ers a.2 ∧ Last a.2 a.1 a'.1 ∧ After O S x b a.2 := by
  let y : Member := { x with calls := (x.calls + 1) % 2 ^ 64 }
  have P' : Pre O S S' y { id with fresh := S.hedge x.hedge y.calls } { id' with fresh := S'.hedge [] y.calls } := { P with }
  have l0 : Last y (if b = [] then pure (9 :: word y.seen) else throw .outOfTurn) (if b = [] then pure (9 :: word y.seen) else throw .outOfTurn) := by
    split; exact last_ok (by simp); exact last_error _
  have fin {a a' : Except Abort Bytes × Member} {Φ : Member → Prop} (h : a'.2 = ers a.2 ∧ Last a.2 a.1 a'.1 ∧ Φ a.2) :
      (soft a').2 = ers (soft a).2 ∧ Last (soft a).2 (soft a).1 (soft a').1 ∧ Φ (soft a).2 := by
    obtain ⟨r, z⟩ := a; obtain ⟨r', z'⟩ := a'; obtain ⟨rfl, ⟨e, e'⟩, t⟩ := h
    dsimp only at e e' t; subst e
    cases r' with
    | ok r' =>
      unfold patch; split <;> rename_i c
      · exact ⟨rfl, ⟨(if_pos c).symm, e'⟩, t⟩
      · exact ⟨rfl, ⟨(if_neg c).symm, e'⟩, t⟩
    | error r' => rw [(last_error (x := z) r').1.symm]; cases r' <;> first | exact ⟨rfl, last_error _, t⟩ | exact ⟨rfl, last_ok (by simp), t⟩
  simp only [step_eq]
  refine fin (Φ := After O S x b) ?_
  have after {w z : Member} (st : Stay w z) (t : w.task = x.task) 
      (li : ∀ l ∈ w.batch.listed, l ∈ w.task.who.all) (sd : w.batch.sid.length = 64) : Fit z :=
    ⟨st.task ▸ t ▸ f.kind, fun _ => ⟨st.self, st.task ▸ st.batch ▸ li, st.batch ▸ sd⟩⟩
  by_cases hp : ∃ bs, x.phase = .hello bs
  · obtain ⟨bs, hp⟩ := hp
    have eo : opens O x b = opening O b.length y b := by simp only [opens, hp]; exact (opening_calls ..).symm
    obtain ⟨a1, a2, a3, a4⟩ := frames_hello (H := H) (E := E) (Ends := Ends) b.length P' (bs := bs) hp l0 b (eo ▸ k2 bs hp)
    refine ⟨a1, a2, ?_⟩
    change After O S x b (frames _ _ _ _ (some { id with fresh := S.hedge x.hedge y.calls }) _ y (if b = [] then pure (9 :: word y.seen) else throw .outOfTurn) b).2
    generalize frames (put O S) H E Ends _ b.length _ _ b = A at a3 a4 ⊢
    unfold After; rw [eo]; simp only [hp]
    cases e : opening O b.length y b with
    | none =>
      obtain ⟨l, a3⟩ := a3 e
      rw [a3]; exact ⟨⟨f.kind, fun h => absurd hp (h _)⟩, rfl, rfl, rfl, rfl, rfl, fun h => h, hp, rfl⟩
    | some B =>
      have st := a4 B e; obtain ⟨b', hb⟩ := opening_batch e
      have := after st rfl (batchOf_mem hb) (batchOf_sid P.len hb)
      exact ⟨this, st.hedge, st.calls, st.task, st.me, st.link, fun ⟨r, h, _⟩ => by simp [hp] at h, st.dealt, st.batch, st.seed⟩
  · have hp' : ∀ b, x.phase ≠ .hello b := fun b e => hp ⟨b, e⟩
    obtain ⟨s1, s2, s3⟩ := f.dealt hp'
    obtain ⟨a1, a2, st, a4⟩ := frames_rel (H := H) (E := E) (Ends := Ends) b.length (x := y) ⟨f.kind, P.len, s2, k1 hp', P.signs, P.kem⟩ { s1 with calls := rfl } l0 b
    have := after st rfl s2 s3
    refine ⟨a1, a2, this, st.hedge, st.calls, st.task, st.me, st.link, a4, ?_⟩
    split
    · exact absurd ‹_› (hp' _)
    · exact absurd ‹_› (hp' _)
    · exact ⟨st.dealt, st.batch, st.seed⟩
end Gyre.Party.Seeds
