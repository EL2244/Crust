import Nunatak.Engine.Keygen.Witness.Signed.Host
/-! # Witnesses for key generation with signed broadcasts

The premises of `Statement.Signed` are met by ML-DSA-65 on fixed hash functions with a plain layout of a signed message
(`PlainMet`). The game can be played to its end: both instances of a run pass their checks on each other's messages, no message is
forged, and the three shares agree (`Completes`). Three controls show that the signature is read and what it must cover. An adversary
that finds a valid signature plants a message of its own and holds all three pieces of the key (`PlantWins`). Under a verifier that
refuses every signature no check passes (`RefusedStops`). With a code that leaves out the ciphertexts, a signature that was given for
one message carries another (`UncoveredPasses`).

The witness and two controls take a signer that draws nothing and always answers with a signature that verifies (`Sure`), which a toy
scheme meets (`SureMet`), and a digest that draws nothing (`DigestMet`). No claim is made here for a signer that draws or gives up, as ML-DSA's does. The
controls end at the pieces of the key or at a forged message, before a signature of the threshold key. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Signed.Witness
open Classical Function Common Nunatak.Protocol Honest
open Keygen.Control (Steps Fine start fine_start result_map mean_update)
open Wire (pairUp)
open Wire.Witness (wired Ready wired_left leads)
open Bind (Sent helloOf OProg Draws draws started blank act got digestOf nextRun noteAfter hears third_facts peer_of)
open Bind.Witness (sentBy sentBy_at Wired Early Walks result_act result_got pair_inbox first_at)
open Nunatak.Whole (leaves_all leaves_bind leaves_map leaves_mono leaves_via leaves_serve)
open scoped ENNReal
variable {G : FieldQ} {κ : Kem} {Γ : Scheme} {Yb α : Type} {L : ℕ}

/-! ## The adversaries -/

section Adversaries
variable (c : Party) (code : Party → Said κ → Bytes) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
  (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (ik : Γ.PK)
/-- What each party sent last, with its digest and signature if it sent them. -/
abbrev Last (G : FieldQ) (κ : Kem) (Γ : Scheme) := Party → Sent G κ × Option (Str64 × Option Γ.Sig)
/-- One ask of the honest parties. -/
def asks (x : Ask G κ Γ Yb) : Adversary G κ Γ Yb x.Reply := outerCall (RX := Ask.Reply) x
/-- The message of round 1 that party `j` sent to party `i`, with its signature. -/
def signedBy (z : Last G κ Γ) (j i : Party) : Option (Said κ × Γ.Sig) :=
  (z j).2.bind fun y => y.2.bind fun σ => (ctsOf (((z j).1 i).bind Sum.getLeft?)).map fun x => ((y.1, x), σ)
/-- Gives party `i` of run 0 what the other two sent it last, with `ik` as the corrupt party's key and `msg` as the signed message.
The corrupt party's digest is the one that `i` itself sent. -/
def give (i : Party) (msg : Option (Said κ × Γ.Sig)) (z : Last G κ Γ) :
    Adversary G κ Γ Yb (Sent G κ × Option (Str64 × Option Γ.Sig)) :=
  (·.getD (fun _ => none, none)) <$> asks (.deliver 0 i (((z c).1 i).bind Sum.getLeft?)
    (helloOf (((z (third i c)).1 i).bind Sum.getLeft?)) ik (((z i).2.map Prod.fst).getD 0) msg
    fun j => ((z j).1 i).bind Sum.getRight?)
/-- One step of party `p`, which the adversary plays as the protocol says, in the state `st` and on the coins `cs`. -/
def plays (p : Party) (cs : Party → κ.Coins) (st : PState G κ) (z : Last G κ Γ) : Adversary G κ Γ Yb (PState G κ × Sent G κ) :=
  ((fun y => (y.2.elim st.stop (·.2), y.1.getD fun _ => none)) <$>
    ((if st.stage ≤ 2 then
        pure (some (pairUp (p + 1) p (((z (p + 1)).1 p).bind Sum.getLeft?) (((z (p + 2)).1 p).bind Sum.getLeft?)))
      else got (p + 1) C nm Mac F cs st p fun j => ((z j).1 p).bind Sum.getRight?) >>=
      act (p + 1) C nm Mac F expandA cs st p)).via oracle
/-- One round between the two instances of run 0 and the corrupt party, with all messages carried unchanged. -/
def carry (cs : Party → κ.Coins) (u : PState G κ × Last G κ Γ) : Adversary G κ Γ Yb (PState G κ × Last G κ Γ) := do
  let o₁ ← give c ik (c + 1) (signedBy u.2 (c + 2) (c + 1)) u.2
  let o₂ ← give c ik (c + 2) (signedBy u.2 (c + 1) (c + 2)) u.2
  let x ← plays C nm Mac F expandA c cs u.1 u.2
  pure (x.1, fun j => if j = c then (x.2, none) else if j = c + 1 then o₁ else o₂)
/-- The first `n` rounds, with the fresh string `f` and the coins `cs` for the corrupt party. -/
def carried (n : ℕ) (ρ : Roles) (f : Str32) (cs : Party → κ.Coins) : Adversary G κ Γ Yb (PState G κ × Last G κ Γ) :=
  (List.range n).foldlM (fun u _ => carry c C nm Mac F expandA ik cs u) (.init c ρ f, fun _ => (fun _ => none, none))
/-- Draws fresh strings and coins for two parties, starts one run in the roles `ρ` and goes on as `rest`. -/
def oneRun (ρ : Roles) (rest : Str32 → (Party → κ.Coins) → Str32 → (Party → κ.Coins) → Adversary G κ Γ Yb α) :
    Adversary G κ Γ Yb α := do
  let f ← sample (unif Str32)
  let cs ← sample (unif (Party → κ.Coins))
  let f' ← sample (unif Str32)
  let ch ← sample (unif (Party → κ.Coins))
  asks (.start ρ)
  rest f cs f' ch
/-- Carries ten rounds, reads both shares, names the instance of party `c + 1` and guesses that the three shares agree. -/
def follow (ρ : Roles) (f : Str32) (cs : Party → κ.Coins) : Adversary G κ Γ Yb ((ℕ × Party) × Prop) := do
  let u ← carried c C nm Mac F expandA ik 10 ρ f cs
  let s₁ ← asks (.share 0 (c + 1))
  let s₂ ← asks (.share 0 (c + 2))
  pure ((0, c + 1), AgreeShares expandA fun j => if j = c then u.1.kept else if j = c + 1 then s₁ else s₂)
/-- One round against party `i` alone. The adversary plays both other parties. It puts the digest that `i` sent on the other
honest party's ciphertexts, and signs them by `fg`. -/
def against (fg : Bytes → Γ.Sig) (i : Party) (cs ch : Party → κ.Coins) (u : PState G κ × PState G κ × Last G κ Γ) :
    Adversary G κ Γ Yb (PState G κ × PState G κ × Last G κ Γ) := do
  let o ← give c ik i (signedBy u.2.2 (third i c) i) u.2.2
  let x ← plays C nm Mac F expandA c cs u.1 u.2.2
  let y ← plays C nm Mac F expandA (third i c) ch u.2.1 u.2.2
  let head := o.2.map fun a => (a.1, some (fg (code (third i c) (a.1, (ctsOf ((y.2 i).bind Sum.getLeft?)).getD []))))
  pure (x.1, y.1, fun j => if j = c then (x.2, none) else if j = i then o else (y.2, head))
/-- A signature that verifies under the key `pk`, if there is one: the search of an adversary with no bound on its work. -/
def found [Nonempty Γ.Sig] (pk : Γ.PK) (m : Bytes) : Γ.Sig := Classical.epsilon fun σ => Γ.verify pk m σ = pure True
/-- Reads the other honest party's key and plays ten rounds against party `i` on its own draws. Then it names that instance, and
guesses that its share agrees with the shares of the adversary's own two states. -/
def plant [Nonempty Γ.Sig] (i : Party) (ρ : Roles) (f : Str32) (cs : Party → κ.Coins) (f' : Str32) (ch : Party → κ.Coins) :
    Adversary G κ Γ Yb ((ℕ × Party) × Prop) := do
  let pk := (← asks (.key (third i c))).getD ik
  let u ← (List.range 10).foldlM (fun u _ => against c code C nm Mac F expandA ik (found pk) i cs ch u)
    (.init c ρ f, .init (third i c) ρ f', fun _ => (fun _ => none, none))
  let s ← asks (.share 0 i)
  pure ((0, i), AgreeShares expandA fun j => if j = c then u.1.kept else if j = i then s else u.2.1.kept)
/-- Carries rounds 0 and 1, and gives party `i` the other honest party's digest and signature on other ciphertexts, `ch x` in
place of `x`. -/
def swap (ch : Cts κ → Cts κ) (i : Party) (ρ : Roles) (f : Str32) (cs : Party → κ.Coins) : Adversary G κ Γ Yb Unit := do
  let u ← carried c C nm Mac F expandA ik 2 ρ f cs
  let _ ← give c ik i ((signedBy u.2 (third i c) i).map fun m => ((m.1.1, ch m.1.2), m.2)) u.2
end Adversaries

/-! ## One step on fixed answers -/

variable {c : Party} {code : Party → Said κ → Bytes} {C : Wire.Code G L} {nm : Str64 → Bytes → Str64}
  {Mac : Str32 → Bytes → Wire.Tag} {w : Setup G κ (Yb × Wire.Link L)} {dg : Digest G κ Γ} {pk : Party → Γ.PK}
  {sg : Party → Bytes → Option Γ.Sig} {ik : Γ.PK} {D : Str64}
/-- The last messages without their heads. -/
def bare (z : Last G κ Γ) : Bind.Witness.Last G κ := fun j => ((z j).1, none)
variable (w D) in
/-- Party `i` of the run `r` has followed the honest run for `n` rounds, and its note names the run `src`, or a forged message. -/
structure Inst (src : Option ℕ) (n : ℕ) (S : Stand G κ) (r : Run G κ Γ (Yb × Wire.Link L)) (i : Party) : Prop where
  coins : r.run.coins i = w.coins i
  party : r.run.party i = S.1 i
  roles : r.note.roles = w.roles
  own : 1 ≤ n → r.note.own i = some (w.hello i)
  blank : n ≤ 1 → r.note.digest i = none
  heard : 2 ≤ n → r.note.heard i = w.hello ∧ r.note.digest i = some D ∧ r.run.sent 1 i = w.second i
  passed : r.note.passed i = if 3 ≤ n then src else none
  forged : (r.note.forged i).isSome ↔ 3 ≤ n ∧ src = none
  home : r.note.abroad = []
theorem second_at {i j : Party} (h : j ≠ i) : w.second j i = some (.cts (w.cts j)) := if_neg h.symm
theorem Inst.said {src n S r i} (h : Inst (Γ := Γ) w D src n S r i) (hi : i ≠ c) (l : 2 ≤ n) : said c r.base i = some (D, w.cts i) := by
  have := h.heard l
  simp only [Signed.said, Run.base, this.2.1, this.2.2, second_at (third_facts i c hi).2.1.symm, ctsOf, Option.bind_some,
    Option.map_some]
theorem Inst.lent {src n S r i} (h : Inst (Γ := Γ) w D src n S r i) : ¬ Lent ([r].map Run.note) := by
  rintro ⟨_, -, _, _, -, _, a, x, hx, -⟩
  rw [List.mem_singleton.1 a, h.home] at hx
  cases hx
variable [Fintype Yb] [Nonempty Yb]
theorem result_plays {n : ℕ} {S S' : Stand G κ} {z : Last G κ Γ} (wire : Wired C nm Mac w n S (bare z)) (f : Fine w n S)
    (hself : ∀ i, S.2 i i = none) (rd : Ready w n S) (e : Steps w S S') (p : Party) (s : Runs G κ Γ Yb L) :
    result w.g ((plays C nm Mac w.F w.expandA p (w.coins p) (S.1 p) z).serve (hostAt c code C nm Mac w.F w.expandA dg pk sg) s) =
      some ((S'.1 p, sentBy C nm Mac w (p + 1) n S' p), s) := by
  have := Bind.Witness.result_plays (c := c) (dg := flat) (new := fun _ => draws) wire f hself rd e p []
  rw [Bind.Witness.plays, Bind.Witness.serve_oracle, result_map] at this
  obtain ⟨y, hy, x⟩ := Option.map_eq_some_iff.1 this
  rw [plays, serve_oracle, result_map]
  exact Option.map_eq_some_iff.2 ⟨y, hy, congrArg (·, s) (Prod.mk.inj x).1⟩
theorem result_moves {n : ℕ} {src} {S S' : Stand G κ} {z : Last G κ Γ} (wire : Wired C nm Mac w n S (bare z)) (f : Fine w n S)
    (hself : ∀ i, S.2 i i = none) (rd : Ready w n S) (e : Steps w S S') (ea : Early w n S) {i : Party} (hi : i ≠ c)
    {r} (h : Inst w D src n S r i) {d : Str64} {msg} (chk : n = 2 → Ok c code pk r i d msg ∧ ∃ σ, msg = some ((D, w.cts (third i c)), σ)) :
    result w.g (moves c code C nm Mac w.F w.expandA pk r i (((z c).1 i).bind Sum.getLeft?)
      (helloOf (((z (third i c)).1 i).bind Sum.getLeft?)) d msg fun j => ((z j).1 i).bind Sum.getRight?) =
      some (some (sentBy C nm Mac w c n S' i), some (S'.2 i, S'.1 i)) := by
  have n₂ := (third_facts i c hi).2.1
  have a := result_act (C := C) (nm := nm) (Mac := Mac) e c i
  have ib := pair_inbox (m := fun j => S.2 j i) hi (hself i)
  have w₁ : (z c).1 i = _ := wire i c hi.symm
  have w₂ : (z (third i c)).1 i = _ := wire i _ n₂
  rw [(f i).1] at a
  rw [moves, result_seq, given, h.coins, h.party, (f i).1]
  by_cases l : 3 ≤ n
  · rw [if_neg (by omega), if_neg (by omega)]
    exact (congrArg (Option.bind · _) (result_got wire rd l hi (f i).1 (hself i))).trans a
  rw [w₁, w₂, wired_left (rd.1 (by omega) _ i), wired_left (rd.1 (by omega) _ i)]
  rw [← a, ← ib]
  obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  · obtain rfl := ea.2.1 rfl
    rw [if_neg (by omega), if_pos (by omega), inboxOf, if_neg (by simp)]; rfl
  · rw [if_pos (.inl rfl), if_pos rfl, (ea.2.2.1 rfl).2, first_at n₂]; rfl
  · obtain ⟨ok, σ, rfl⟩ := chk rfl
    rw [if_pos (.inr rfl), if_neg (by omega), if_pos ok, ea.2.2.2 rfl, second_at n₂]; rfl
theorem result_give (hv : ∀ pk m σ, NoDraw (Γ.verify pk m σ)) (hD : result w.g (dg (false, update pk c ik) w.roles w.hello) = some D)
    {n : ℕ} {src} (hn : n < 10) {S S' : Stand G κ} {z : Last G κ Γ} (wire : Wired C nm Mac w n S (bare z)) (f : Fine w n S)
    (hself : ∀ i, S.2 i i = none) (rd : Ready w n S) (e : Steps w S S') (ea : Early w n S) {i : Party} (hi : i ≠ c) {r}
    (h : Inst w D src n S r i) {msg} (chk : n = 2 → (z i).2.map Prod.fst = some D ∧ (∃ σ, msg = some ((D, w.cts (third i c)), σ) ∧
      Γ.verify (pk (third i c)) (code (third i c) (D, w.cts (third i c))) σ = pure True) ∧
      source c [r] (third i c) (D, w.cts (third i c)) = src) :
    ∃ r', result w.g ((give c ik i msg z).serve (hostAt c code C nm Mac w.F w.expandA dg pk sg) [r]) =
        some ((sentBy C nm Mac w c n S' i, if n = 1 then some (D, sg i (code i (D, w.cts i))) else none), [r']) ∧
      Inst w D src (n + 1) S' r' i ∧ r'.note.opened = r.note.opened ∧ r'.note.forged c = r.note.forged c ∧
      (∀ j ≠ i, r'.note.digest j = r.note.digest j ∧ r'.run.party j = r.run.party j) ∧ ∀ j ≠ i, ∀ a m T, Inst w D a m T r j → Inst w D a m T r' j := by
  obtain ⟨n₁, n₂, -⟩ := third_facts i c hi
  have st : (r.run.party i).stage = n := by rw [h.party, (f i).1]
  have live : ¬ (i = c ∨ (r.run.party i).done) := by
    rw [PState.done, st, h.party, (f i).2.1]; simp [hi]; omega
  have ok : n = 2 → Ok c code pk r i (((z i).2.map Prod.fst).getD 0) msg := fun l => by
    obtain ⟨x, ⟨σ, rfl, y⟩, -⟩ := chk l
    exact ⟨st.trans l, by rw [x]; exact ⟨(h.heard l.ge).2.1, rfl, by rw [y]; trivial⟩⟩
  have no : n ≠ 2 → ¬ Ok c code pk r i (((z i).2.map Prod.fst).getD 0) msg := fun l x => l (st.symm.trans x.1)
  have m := result_moves wire f hself rd e ea hi h fun l => ⟨ok l, let ⟨_, ⟨σ, x, _⟩, _⟩ := chk l; ⟨σ, x⟩⟩
  have or : origin c code pk [r] r i (((z i).2.map Prod.fst).getD 0) msg = if n = 2 then src else none := by
    unfold origin
    by_cases l : n = 2
    · obtain ⟨-, ⟨σ, rfl, -⟩, y⟩ := chk l
      rw [if_pos (ok l), if_pos l]; exact y
    · rw [if_neg (no l), if_neg l]
  have ck : n = 2 → src ≠ none → Bind.Checks c ([r].map Run.base) r.base i (((z i).2.map Prod.fst).getD 0) src := fun l ne => by
    obtain ⟨x, -, y⟩ := chk l
    rw [source, List.findIdx?_singleton] at y
    split at y
    · next t =>
      subst y
      obtain ⟨g, hg, t⟩ := Option.bind_eq_some_iff.1 (of_decide_eq_true t)
      obtain ⟨_, -, t⟩ := Option.map_eq_some_iff.1 t
      rw [x]
      exact ⟨(h.heard l.ge).2.1, hg.trans (congrArg some (Prod.mk.inj t).1)⟩
    · exact absurd y.symm ne
  have ms : n = 2 → msg.isSome := fun l => by obtain ⟨-, ⟨σ, rfl, -⟩, -⟩ := chk l; rfl
  have pe : n = 1 → ((z c).1 i).bind Sum.getLeft? = some (.hello (w.hello c)) ∧
      helloOf (((z (third i c)).1 i).bind Sum.getLeft?) = some (w.hello (third i c)) := fun l => by
    have w₁ : (z c).1 i = _ := wire i c hi.symm
    have w₂ : (z (third i c)).1 i = _ := wire i _ n₂
    rw [w₁, w₂, wired_left (rd.1 (by omega) _ i), wired_left (rd.1 (by omega) _ i), (ea.2.2.1 l).2, first_at n₂, first_at hi.symm]
    exact ⟨rfl, rfl⟩
  rw [give]
  generalize ((z c).1 i).bind Sum.getLeft? = bad at m pe ⊢
  generalize helloOf (((z (third i c)).1 i).bind Sum.getLeft?) = peer at m pe ⊢
  generalize ((z i).2.map Prod.fst).getD 0 = d at m ok no or ck ⊢
  have he : n = 1 → hears c i bad peer r.note.toNote = w.hello := fun l => funext fun j => by
    unfold hears
    split_ifs with x y
    · rw [h.own l.ge, x]; rfl
    · rw [(pe l).1, y]; rfl
    · rw [(pe l).2, peer_of i j c hi y x]; rfl
  have dig : result w.g (digestOf c (dg (false, update pk c ik)) i bad peer (some (sentBy C nm Mac w c n S' i)) n r.note.toNote) =
      some (if n = 1 then some D else none) := by
    unfold digestOf
    by_cases l : n = 1
    · rw [if_pos ⟨l, rfl⟩, if_pos l, result_map, he l, h.roles, hD]; rfl
    · rw [if_neg fun x => l x.1, if_neg l]; rfl
  have ea' := ea.next e
  let y : Option (Sent G κ) × Option (Outbox G κ × PState G κ) := (some (sentBy C nm Mac w c n S' i), some (S'.2 i, S'.1 i))
  let r' := (ends c code pk sg [r] r i bad peer ik d msg y (if n = 1 then some D else none)).2
  have now : Inst w D src (n + 1) S' r' i := by
    have se : 2 ≤ n → (r.run.after i n (some (S'.2 i, S'.1 i))).sent 1 i = w.second i := fun l =>
      (congrFun (update_of_ne (by omega) _ _) i).trans (h.heard l).2.2
    have fo : ((if Ok c code pk r i d msg ∧ (if n = 2 then src else none) = none then update r.note.forged i msg
        else r.note.forged) i).isSome ↔ 3 ≤ n + 1 ∧ src = none := by
      by_cases l : n = 2
      · rw [if_pos l]
        by_cases x : src = none
        · rw [if_pos ⟨ok l, x⟩, update_self]; exact ⟨fun _ => ⟨by omega, x⟩, fun _ => ms l⟩
        · rw [if_neg fun t => x t.2, h.forged]; exact ⟨fun t => absurd t.2 x, fun t => absurd t.2 x⟩
      · rw [if_neg fun t => no l t.1, h.forged]; exact and_congr_left' (by omega)
    simp only [r', ends, or, nextRun, noteAfter, Run.base, st, y] at fo ⊢
    by_cases x : n = 1
    · subst x
      refine ⟨h.coins, update_self .., h.roles, fun _ => h.own le_rfl, by omega,
        fun _ => ⟨(update_self ..).trans (he rfl), update_self .., ?_⟩, h.passed, fo, h.home⟩
      simp only [Run.after, update_self, ea'.2.2.2 rfl]
    by_cases x' : n = 0
    · subst x'
      refine ⟨h.coins, update_self .., h.roles, fun _ => (update_self ..).trans ?_, fun _ => h.blank (by omega), by omega, h.passed, fo,
        h.home⟩
      rw [Option.bind_some, sentBy_at hi hi, (ea'.2.2.1 rfl).2, first_at hi]; rfl
    rw [if_neg x, if_neg x']
    have l : 2 ≤ n := by omega
    by_cases v : n = 2 ∧ Bind.Checks c ([r].map Run.base) ⟨r.run, r.note.toNote⟩ i d (if n = 2 then src else none)
    · rw [if_pos v]
      obtain ⟨rfl, -⟩ := v
      exact ⟨h.coins, update_self .., h.roles, fun _ => h.own (by omega), by omega,
        fun _ => ⟨(h.heard l).1, (h.heard l).2.1, se l⟩, update_self .., fo, h.home⟩
    · rw [if_neg v]
      refine ⟨h.coins, update_self .., h.roles, fun _ => h.own (by omega), by omega,
        fun _ => ⟨(h.heard l).1, (h.heard l).2.1, se l⟩, h.passed.trans ?_, fo, h.home⟩
      rw [if_pos (by omega : 3 ≤ n + 1)]
      split
      · rfl
      · obtain rfl : n = 2 := by omega
        exact by_contra fun t => v ⟨rfl, ck rfl (Ne.symm t)⟩
  refine ⟨r', ?_, now, ?_, ?_, fun j hj => ⟨(Bind.noteAfter_ne c bad peer _ y.1 hj _ _ _ _).2.2.2.1, update_of_ne hj _ _⟩,
    fun j hj a m T t => ?_⟩
  · simp only [serve_map, asks, outerCall, serve_call, host_deliver c code C nm Mac w.F w.expandA dg pk sg [r] r i bad peer ik d msg _ hv
      (k := 0) rfl live, result_map, result_seq, m, st, dig, Option.bind_some, Option.map_some]
    refine congrArg (fun o => some ((_, o), [r'])) ?_
    by_cases l : n = 1
    · have := now.said hi (by omega)
      simp only [if_pos l, Option.map_some, st]
      exact congrArg (fun o => some (D, Option.bind o fun v => sg i (code i v))) (by simpa only [r', ends, Run.base, if_pos l, st] using this)
    · simp only [if_neg l, Option.map_none]
  · simp only [r', ends, nextRun, noteAfter]
    split_ifs <;> rfl
  · simp only [r', ends]
    split
    exacts [update_of_ne hi.symm .., rfl]
  · obtain ⟨a₁, -, a₃, a₄, a₅⟩ := Bind.noteAfter_ne c bad peer (origin c code pk [r] r i d msg) y.1 hj
      (r.run.party i).stage (Bind.Checks c ([r].map Run.base) r.base i d (origin c code pk [r] r i d msg)) r.note.toNote
      (if n = 1 then some D else none)
    have se : (r.run.after i (r.run.party i).stage y.2).sent 1 j = r.run.sent 1 j := by
      simp only [Run.after, y]
      by_cases l : 1 = (r.run.party i).stage
      · rw [← l, update_self, update_of_ne hj]
      · rw [update_of_ne l]
    have fo : r'.note.forged j = r.note.forged j := by
      simp only [r', ends]
      split
      exacts [update_of_ne hj .., rfl]
    refine ⟨t.coins, (update_of_ne hj _ _).trans t.party, Eq.trans ?_ t.roles, fun l => a₁.trans (t.own l),
      fun l => a₄.trans (t.blank l), fun l => ⟨a₃.trans (t.heard l).1, a₄.trans (t.heard l).2.1, se.trans (t.heard l).2.2⟩,
      a₅.trans t.passed, fo ▸ t.forged, t.home⟩
    simp only [r', ends, nextRun, noteAfter]
    split_ifs <;> rfl

/-! ## The rounds -/

omit [Fintype Yb] [Nonempty Yb] in
theorem signed_at {S : Stand G κ} {z : Last G κ Γ} (wire : Wired C nm Mac w 2 S (bare z)) (rd : Ready w 2 S) (ea : Early w 2 S)
    {i j : Party} (hj : j ≠ i) {σ} (h : (z j).2 = some (D, some σ)) : signedBy z j i = some ((D, w.cts j), σ) := by
  have w₁ : (z j).1 i = _ := wire i j hj
  rw [signedBy, h, w₁, wired_left (rd.1 le_rfl _ i), ea.2.2.2 rfl, second_at hj]; rfl
omit [Fintype Yb] [Nonempty Yb] in
theorem Inst.source {src n S r j} (h : Inst (Γ := Γ) w D src n S r j) (hj : j ≠ c) (l : 2 ≤ n) :
    source c [r] j (D, w.cts j) = some 0 := by
  rw [Signed.source, List.findIdx?_singleton, if_pos (decide_eq_true (h.said hj l))]
theorem folds {U : Type} {step : U → Adversary G κ Γ Yb U} {I : ℕ → Stand G κ → Runs G κ Γ Yb L → U → Prop} {P}
    (one : ∀ n S S' s u, n < 10 → Fine w n S → (∀ i, S.2 i i = none) → Ready w n S → Steps w S S' → Early w n S → I n S s u →
      ∃ s' u', result w.g ((step u).serve (hostAt c code C nm Mac w.F w.expandA dg pk sg) s) = some (u', s') ∧ I (n + 1) S' s' u')
    (l : List ℕ) {n m : ℕ} {S s u} (hn : n + l.length = m) (hm : m ≤ 10) (f : Fine w n S) (ea : Early w n S)
    (e : Walks w P l.length n S) (h : I n S s u) :
    ∃ S' s' u', result w.g ((l.foldlM (fun u _ => step u) u).serve (hostAt c code C nm Mac w.F w.expandA dg pk sg) s) =
      some (u', s') ∧ I m S' s' u' ∧ Early w m S' ∧ P S' := by
  induction l generalizing n S s u with
  | nil => exact ⟨S, s, u, rfl, hn ▸ h, hn ▸ ea, e⟩
  | cons a l ih =>
    obtain ⟨hself, rd, S', e₁, f', e₂⟩ := e
    rw [List.length_cons] at hn
    obtain ⟨s', u', d, h'⟩ := one n S S' s u (by omega) f hself rd e₁ ea h
    rw [List.foldlM_cons, serve_seq, result_seq, d, Option.bind_some]
    exact ih (by omega) f' (ea.next e₁) e₂ h'
variable (c pk sg) in
/-- Each honest party's signatures verify under its key. -/
def Valid : Prop := ∀ i ≠ c, ∀ m, ∃ σ, sg i m = some σ ∧ Γ.verify (pk i) m σ = pure True
/-- A new run on given draws. -/
def fresh (ρ : Roles) (v : Draws κ) : Run G κ Γ (Yb × Wire.Link L) := ⟨started ρ v, blank ρ, fun _ => none, fun _ => none, []⟩
omit [Fintype Yb] [Nonempty Yb] in
theorem inst_start {v : Draws κ} {i : Party} (h : v.1 i = w.fresh i ∧ v.2.1 i = w.coins i) (src : Option ℕ) :
    Inst (Γ := Γ) w D src 0 (start w) (fresh w.roles v) i :=
  ⟨h.2, congrArg (PState.init i w.roles) h.1, rfl, nofun, fun _ => rfl, nofun, rfl, by simp [fresh], rfl⟩
variable (c code C nm Mac w sg D) in
/-- After `n` rounds both instances of the run and the corrupt party stand as in the honest run. -/
structure At (n : ℕ) (S : Stand G κ) (s : Runs G κ Γ Yb L) (u : PState G κ × Last G κ Γ) : Prop where
  inst : ∃ r, s = [r] ∧ (∀ i ≠ c, Inst w D (some 0) n S r i) ∧ (r.note.opened = fun _ => false) ∧ r.note.forged c = none
  own : u.1 = S.1 c
  wire : Wired C nm Mac w n S (bare u.2)
  head : n = 2 → ∀ i ≠ c, (u.2 i).2 = some (D, sg i (code i (D, w.cts i)))
theorem carry_rounds (hv : ∀ pk m σ, NoDraw (Γ.verify pk m σ)) (hs : Valid c pk sg)
    (hD : result w.g (dg (false, update pk c ik) w.roles w.hello) = some D) {P} {m : ℕ} (hm : m ≤ 10) (e : Walks w P m 0 (start w))
    {v : Draws κ} (hw : ∀ i ≠ c, v.1 i = w.fresh i ∧ v.2.1 i = w.coins i) :
    ∃ S' s' u', result w.g ((carried c C nm Mac w.F w.expandA ik m w.roles (w.fresh c) (w.coins c)).serve
      (hostAt c code C nm Mac w.F w.expandA dg pk sg) [fresh w.roles v]) = some (u', s') ∧
      At c code C nm Mac w sg D m S' s' u' ∧ Early w m S' ∧ P S' := by
  refine folds (I := At c code C nm Mac w sg D) ?_ _ (by simp) hm fine_start Bind.Witness.early_start (by simpa using e)
    ⟨⟨_, rfl, fun i hi => inst_start (hw i hi) _, rfl, rfl⟩, rfl, fun _ _ _ => rfl, nofun⟩
  clear e hm
  rintro n S S' t ⟨st, z⟩ hn f hself rd e ea ⟨⟨r, rfl, inst, shut, fo⟩, own, wire, head⟩
  obtain ⟨h1, h2, h21, t1, t2, all⟩ := Control.parties c
  obtain rfl : st = S.1 c := own
  have msg (l : n = 2) {i j : Party} (hi : i ≠ c) (hj : j = third i c) : (z i).2.map Prod.fst = some D ∧
      ∃ σ, signedBy z j i = some ((D, w.cts (third i c)), σ) ∧
        Γ.verify (pk (third i c)) (code (third i c) (D, w.cts (third i c))) σ = pure True := by
    subst l hj
    obtain ⟨n₁, n₂, -⟩ := third_facts i c hi
    obtain ⟨σ, x, y⟩ := hs _ n₁ (code (third i c) (D, w.cts (third i c)))
    exact ⟨congrArg _ (head rfl i hi), σ, signed_at wire rd ea n₂ ((head rfl _ n₁).trans (by rw [x])), y⟩
  obtain ⟨r₁, d₁, j₁, o₁, g₁, -, f₁⟩ := result_give (sg := sg) hv hD hn wire f hself rd e ea h1 (inst _ h1) fun l =>
    ⟨(msg l h1 t1.symm).1, (msg l h1 t1.symm).2, by rw [t1]; exact (inst _ h2).source h2 l.ge⟩
  obtain ⟨r₂, d₂, j₂, o₂, g₂, -, f₂⟩ := result_give (sg := sg) hv hD hn wire f hself rd e ea h2 (f₁ _ h21 _ _ _ (inst _ h2)) fun l =>
    ⟨(msg l h2 t2.symm).1, (msg l h2 t2.symm).2, by rw [t2]; exact j₁.source h1 (by omega)⟩
  let γ (i : Party) := if n = 1 then some (D, sg i (code i (D, w.cts i))) else none
  refine ⟨[r₂], (S'.1 c, fun j => if j = c then (sentBy C nm Mac w (c + 1) n S' c, none)
    else if j = c + 1 then (sentBy C nm Mac w c n S' (c + 1), γ (c + 1)) else (sentBy C nm Mac w c n S' (c + 2), γ (c + 2))), ?_,
    ⟨r₂, rfl, fun i hi => ?_, o₂.trans (o₁.trans shut), g₂.trans (g₁.trans fo)⟩, rfl, fun i j ne => ?_, fun l i hi => ?_⟩
  · simp only [carry, serve_seq, result_seq, d₁, d₂, Option.bind_some, result_plays wire f hself rd e, serve_pure]
    rfl
  · rcases all i with rfl | rfl | rfl
    exacts [absurd rfl hi, f₂ _ h21.symm _ _ _ j₁, j₂]
  · dsimp only [bare]
    split_ifs with a b
    · subst a; exact sentBy_at h1.symm ne _ _
    · subst b; exact sentBy_at h1 ne _ _
    · obtain rfl := ((all j).resolve_left a).resolve_left b
      exact sentBy_at h2 ne _ _
  · simp only [if_neg hi, γ, if_pos (by omega : n = 1)]
    rcases all i with rfl | rfl | rfl
    exacts [absurd rfl hi, by rw [if_pos rfl], by rw [if_neg h21]]
theorem result_share {r} {i : Party} (hi : i ≠ c) :
    result w.g ((asks (.share 0 i)).serve (hostAt c code C nm Mac w.F w.expandA dg pk sg) [r]) = some ((r.run.party i).kept, [r]) := by
  simp only [asks, outerCall, serve_call, host_share, Bind.shareOf, if_neg hi]
  rfl
omit [Fintype Yb] [Nonempty Yb] in
theorem shut_one {r : Run G κ Γ (Yb × Wire.Link L)} (h : r.note.opened = fun _ => false) {a : ℕ} {n : Note κ Γ}
    (e : ([r].map Run.note)[a]? = some n) (j : Party) : ¬ n.opened j := by
  obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? e)
  simp [h]
theorem follow_wins (hv : ∀ pk m σ, NoDraw (Γ.verify pk m σ)) (hs : Valid c pk sg) (hw : w.Good)
    (hD : result w.g (dg (false, update pk c ik) w.roles w.hello) = some D) {v : Draws κ}
    (h₀ : ∀ i ≠ c, v.1 i = w.fresh i ∧ v.2.1 i = w.coins i) :
    ∃ y s, result w.g ((follow c C nm Mac w.F w.expandA ik w.roles (w.fresh c) (w.coins c)).serve
      (hostAt c code C nm Mac w.F w.expandA dg pk sg) [fresh w.roles v]) = some (y, s) ∧ Wins c y (s.map Run.note) ∧
      ¬ Forged (s.map Run.note) ∧ ∀ n ∈ s.map Run.note, ∀ i ≠ c, n.passed i = some 0 := by
  obtain ⟨h1, h2, h21, t1, t2, all⟩ := Control.parties c
  obtain ⟨S, s, u, e, ⟨⟨r, rfl, inst, shut, fo⟩, own, -, -⟩, -, ha⟩ := carry_rounds (C := C) (nm := nm) (Mac := Mac) (code := code)
    hv hs hD le_rfl (Bind.Witness.walks_of_leads (leads hw)) h₀
  refine ⟨((0, c + 1), Agree w.expandA S.1), [r], ?_, ⟨ha, _, rfl, .inl (by simp [(inst _ h1).passed]), shut_one shut (a := 0) rfl _,
    fun _ _ _ x => shut_one shut x _⟩, ?_, fun n hn i hi => ?_⟩
  · simp only [follow, serve_seq, result_seq, e, Option.bind_some, result_share h1, result_share h2, serve_pure, own,
      (inst _ h1).party, (inst _ h2).party]
    refine congrArg (fun o => some (((0, c + 1), AgreeShares w.expandA o), [r])) (funext fun i => ?_)
    rcases all i with rfl | rfl | rfl <;> simp [*]
  · rintro ⟨n, hn, i, x⟩
    obtain rfl := List.mem_singleton.1 hn
    by_cases hi : i = c
    · simp [hi, fo] at x
    · cases ((inst i hi).forged.1 x).2
  · obtain rfl := List.mem_singleton.1 hn
    exact (inst i hi).passed
variable (c code C nm Mac w D) in
/-- After `n` rounds party `i` and the adversary's two states stand as in the honest run, and the other instance has not moved
from the state `st`. -/
structure Against (fg : Bytes → Γ.Sig) (i : Party) (st : PState G κ) (n : ℕ) (S : Stand G κ) (s : Runs G κ Γ Yb L)
    (u : PState G κ × PState G κ × Last G κ Γ) : Prop where
  inst : ∃ r, s = [r] ∧ Inst w D none n S r i ∧ (r.note.opened = fun _ => false) ∧ r.note.digest (third i c) = none ∧
    r.run.party (third i c) = st
  own : u.1 = S.1 c
  other : u.2.1 = S.1 (third i c)
  wire : Wired C nm Mac w n S (bare u.2.2)
  head : n = 2 → (u.2.2 i).2.map Prod.fst = some D ∧
    (u.2.2 (third i c)).2 = some (D, some (fg (code (third i c) (D, w.cts (third i c)))))
theorem against_rounds (hv : ∀ pk m σ, NoDraw (Γ.verify pk m σ)) (hD : result w.g (dg (false, update pk c ik) w.roles w.hello) = some D)
    {fg : Bytes → Γ.Sig} {i : Party} (hi : i ≠ c) (hf : ∀ m, Γ.verify (pk (third i c)) m (fg m) = pure True) {P}
    (e : Walks w P 10 0 (start w)) {v : Draws κ} (h₀ : v.1 i = w.fresh i ∧ v.2.1 i = w.coins i) :
    ∃ S s u, result w.g (((List.range 10).foldlM
      (fun u _ => against c code C nm Mac w.F w.expandA ik fg i (w.coins c) (w.coins (third i c)) u)
      (.init c w.roles (w.fresh c), .init (third i c) w.roles (w.fresh (third i c)), fun _ => (fun _ => none, none))).serve
      (hostAt c code C nm Mac w.F w.expandA dg pk sg) [fresh w.roles v]) = some (u, s) ∧
      Against c code C nm Mac w D fg i (.init (third i c) w.roles (v.1 (third i c))) 10 S s u ∧ Early w 10 S ∧ P S := by
  refine folds (I := Against c code C nm Mac w D fg i _) ?_ _ rfl le_rfl fine_start Bind.Witness.early_start e
    ⟨⟨_, rfl, inst_start h₀ _, rfl, rfl, rfl⟩, rfl, rfl, fun _ _ _ => rfl, nofun⟩
  clear e
  rintro n S S' t ⟨st, sh, z⟩ hn f hself rd e ea ⟨⟨r, rfl, inst, shut, quiet, still⟩, own, other, wire, head⟩
  obtain ⟨n₁, n₂, -⟩ := third_facts i c hi
  obtain rfl : st = S.1 c := own
  obtain rfl : sh = S.1 (third i c) := other
  obtain ⟨r', d, j, o, -, k, -⟩ := result_give (sg := sg) (msg := signedBy z (third i c) i) hv hD hn wire f hself rd e ea hi inst
    fun l => ⟨(head l).1, ⟨_, by subst l; exact signed_at wire rd ea n₂ (head rfl).2, hf _⟩, by
      rw [source, List.findIdx?_singleton, if_neg]
      simp [said, Run.base, quiet]⟩
  let γ := if n = 1 then some (D, sg i (code i (D, w.cts i))) else none
  let y := sentBy C nm Mac w (third i c + 1) n S' (third i c)
  refine ⟨[r'], (S'.1 c, S'.1 (third i c), fun j => if j = c then (sentBy C nm Mac w (c + 1) n S' c, none) else
    if j = i then (sentBy C nm Mac w c n S' i, γ) else
      (y, γ.map fun a => (a.1, some (fg (code (third i c) (a.1, (ctsOf ((y i).bind Sum.getLeft?)).getD [])))))), ?_,
    ⟨r', rfl, j, o.trans shut, (k _ n₂).1.trans quiet, (k _ n₂).2.trans still⟩, rfl, rfl, fun a b ne => ?_, fun l => ?_⟩
  · simp only [against, serve_seq, result_seq, d, Option.bind_some, result_plays wire f hself rd e, serve_pure]
    rfl
  · dsimp only [bare]
    split_ifs with x x'
    · subst x; exact sentBy_at (Control.parties b).1.symm ne _ _
    · subst x'; exact sentBy_at hi ne _ _
    · obtain rfl := peer_of i b c hi x x'
      exact sentBy_at (Control.parties _).1.symm ne _ _
  · obtain rfl : n = 1 := by omega
    have x : (y i).bind Sum.getLeft? = some (.cts (w.cts (third i c))) := by
      have s₂ := (ea.next e).2.2.2 rfl
      simp only [y]
      rw [sentBy_at (Control.parties _).1.symm n₂, s₂, second_at n₂]; rfl
    simp only [if_neg hi, if_neg n₁, if_neg n₂, if_true, γ, x, ctsOf, Option.map_some, Option.getD_some, and_self]
theorem plant_wins [Nonempty Γ.Sig] (hv : ∀ pk m σ, NoDraw (Γ.verify pk m σ)) (hs : Valid c pk sg) (hw : w.Good)
    (hD : result w.g (dg (false, update pk c ik) w.roles w.hello) = some D) {i : Party} (hi : i ≠ c) {v : Draws κ}
    (h₀ : v.1 i = w.fresh i ∧ v.2.1 i = w.coins i) :
    ∃ y s, result w.g ((plant c code C nm Mac w.F w.expandA ik i w.roles (w.fresh c) (w.coins c) (w.fresh (third i c))
      (w.coins (third i c))).serve (hostAt c code C nm Mac w.F w.expandA dg pk sg) [fresh w.roles v]) = some (y, s) ∧
      Wins c y (s.map Run.note) ∧ Forged (s.map Run.note) ∧ ¬ Lent (s.map Run.note) := by
  obtain ⟨n₁, n₂, -⟩ := third_facts i c hi
  obtain ⟨S, s, u, e, ⟨⟨r, rfl, j, shut, -⟩, own, other, -⟩, -, ha⟩ := against_rounds (C := C) (nm := nm) (Mac := Mac) (code := code)
    (sg := sg) (fg := found (pk (third i c))) hv hD hi
    (fun m => Classical.epsilon_spec (p := fun σ => Γ.verify (pk (third i c)) m σ = pure True)
      (let ⟨σ, _, x⟩ := hs _ n₁ m; ⟨σ, x⟩)) (Bind.Witness.walks_of_leads (leads hw)) h₀
  have fo := j.forged.2 ⟨by omega, rfl⟩
  refine ⟨((0, i), Agree w.expandA S.1), [r], ?_, ⟨ha, _, rfl, .inr fo, shut_one shut (a := 0) rfl _, fun _ _ _ x => shut_one shut x _⟩,
    ⟨_, List.mem_singleton.2 rfl, i, fo⟩, j.lent⟩
  have key (s) : result w.g ((asks (.key (third i c))).serve (hostAt c code C nm Mac w.F w.expandA dg pk sg) s) =
      some (some (pk (third i c)), s) := by
    simp only [asks, outerCall, serve_call, hostAt, host, if_neg n₁]; rfl
  simp only [plant, serve_seq, result_seq, key, Option.bind_some, Option.getD_some, e, result_share hi, serve_pure, own, other, j.party]
  refine congrArg (fun o => some (((0, i), AgreeShares w.expandA o), _)) (funext fun p => ?_)
  split_ifs with x y
  exacts [x ▸ rfl, y ▸ rfl, peer_of i p c hi x y ▸ rfl]
theorem swap_forged (hv : ∀ pk m σ, NoDraw (Γ.verify pk m σ)) (hs : Valid c pk sg)
    (hD : result w.g (dg (false, update pk c ik) w.roles w.hello) = some D) {ch : Cts κ → Cts κ} (hc : ∀ x, ch x ≠ x)
    (drop : ∀ j g x x', code j (g, x) = code j (g, x')) {i : Party} (hi : i ≠ c) {v : Draws κ}
    (h₀ : ∀ i ≠ c, v.1 i = w.fresh i ∧ v.2.1 i = w.coins i) :
    ∀ y ∈ (fixed w.g ((swap c C nm Mac w.F w.expandA ik ch i w.roles (w.fresh c) (w.coins c)).serve
      (hostAt c code C nm Mac w.F w.expandA dg pk sg) [fresh w.roles v])).support, Forged (y.2.map Run.note) := by
  obtain ⟨n₁, n₂, -⟩ := third_facts i c hi
  obtain ⟨S, s, u, e, ⟨⟨r, rfl, inst, -, -⟩, -, wire, head⟩, ea, -, f, rd⟩ := carry_rounds (C := C) (nm := nm) (Mac := Mac)
    (code := code) hv hs hD (by omega : 2 ≤ 10) (Bind.Witness.walks_two.also (J := fun n S => Early w n S ∧ (n = 2 → Ready w 2 S))
      (fun n S S' k f e => ⟨k.1.next e, fun l => ⟨fun _ a b => by
        rw [(k.1.next e).2.2.2 l, Setup.second]; split <;> rfl, by omega⟩⟩) fine_start ⟨Bind.Witness.early_start, nofun⟩) h₀
  obtain ⟨σ, x, ok⟩ := hs _ n₁ (code (third i c) (D, w.cts (third i c)))
  have st : (r.run.party i).stage = 2 := by rw [(inst i hi).party, (f i).1]
  have live : ¬ (i = c ∨ (r.run.party i).done) := by
    rw [PState.done, st, (inst i hi).party, (f i).2.1]; simp [hi]
  rw [swap, serve_seq]
  refine Bind.Witness.support_then (P := fun y : Unit × Runs G κ Γ Yb L => Forged (y.2.map Run.note)) e ?_
  rw [signed_at wire (rd.2 rfl) ea n₂ ((head rfl _ n₁).trans (by rw [x]))]
  simp only [give, head rfl i hi, serve_seq, serve_map, asks, outerCall, serve_call, serve_pure, Option.map_some, Option.getD_some,
    host_deliver c code C nm Mac w.F w.expandA dg pk sg [r] r i _ _ ik _ _ _ hv (k := 0) rfl live]
  refine leaves_bind (P := fun y : _ × Runs G κ Γ Yb L => Forged (y.2.map Run.note)) (leaves_map _ (leaves_bind (leaves_all (P := fun _ => True)
    (fun _ => trivial) _) fun y _ => leaves_map _ (leaves_all (fun g => ⟨_, List.mem_singleton.2 rfl, i, ?_⟩) _))) fun _ h => h
  have pass : Ok c code pk r i D (some ((D, ch (w.cts (third i c))), σ)) :=
    ⟨st, ((inst i hi).heard le_rfl).2.1, rfl, by dsimp only; rw [drop _ _ _ (w.cts (third i c)), ok]; trivial⟩
  have none : origin c code pk [r] r i D (some ((D, ch (w.cts (third i c))), σ)) = none := by
    rw [origin, if_pos pass, Option.bind_some, source, List.findIdx?_singleton, if_neg]
    simpa [(inst _ n₁).said n₁ le_rfl] using (hc _).symm
  simp only [ends, if_pos (And.intro pass none), update_self, Option.isSome_some]

/-! ## From fixed answers to chances -/

omit [Fintype Yb] [Nonempty Yb] in
theorem mean_two {V : Type} [Fintype V] [Nonempty V] (a c : Party) (φ : (Party → V) → ℝ≥0∞) :
    (mean (unif V) fun x => mean (unif V) fun y => mean (unif (Party → V)) fun v => φ (update (update v a y) c x)) =
      mean (unif (Party → V)) φ := by
  rw [← mean_update c φ]
  exact congrArg _ (funext fun x => mean_update a fun v => φ (update v c x))
/-- The signer draws nothing and always answers, and its signatures verify. -/
def Sure (Γ : Scheme) : Prop :=
  Leaves (fun k => ∀ m, ∃ σ, Γ.sign k.2 m = pure (some σ) ∧ Γ.verify k.1 m σ = pure True) Γ.keygen
variable (c code C nm Mac dg) in
/-- The event `E` holds but for failures of ML-KEM, if it holds on all answers when the adversary's draws for parties `c` and `a`
and the run's other draws form an honest run. -/
theorem chance_ge (sure : Sure Γ) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (ρ : Roles) (a : Party)
    (rest : Str32 → (Party → κ.Coins) → Str32 → (Party → κ.Coins) → Adversary G κ Γ Yb α) (E : α → List (Note κ Γ) → Prop)
    (h : ∀ pk sg g f cs f' ch (v : Draws κ), Valid c pk sg →
      Setup.Good ⟨F, expandA, g, update (update v.2.1 a ch) c cs, update (update v.1 a f') c f, ρ⟩ →
      ∀ y ∈ (fixed g ((rest f cs f' ch).serve (hostAt c code C nm Mac F expandA dg pk sg) [fresh ρ v])).support,
        E y.1 (y.2.map Run.note)) :
    1 - 3 * κ.fails ≤ chance c code C nm Mac F expandA dg E (oneRun ρ rest) := by
  unfold chance
  generalize hq : (_ <$> play c code C nm Mac F expandA dg (oneRun ρ rest) : OProg G κ Prop) = q
  have bad : (Env.random Call.law).law (Not <$> q) True ≤ 3 * mean (unif (κ.Coins × κ.Coins)) fun c => ind (Fails κ c) := by
    rw [← hq, play, keys]
    simp only [map_bind, bind_assoc, pure_bind]
    refine law_shut _ sure fun k₁ h₁ => law_shut _ sure fun k₂ h₂ => ?_
    choose s₁ e₁ v₁ using h₁
    choose s₂ e₂ v₂ using h₂
    let sg (i : Party) (m : Bytes) : Option Γ.Sig := some (two c s₁ s₂ i m)
    have valid : Valid c (fun i => (two c k₁ k₂ i).1) sg := fun i _ m => ⟨_, rfl, by
      dsimp only [two]; split; exacts [v₁ m, v₂ m]⟩
    have e (hd) (hk : hd = answers sg) :
        ((oneRun ρ rest).serve (host c code C nm Mac F expandA dg fun i => (two c k₁ k₂ i).1) []).via hd =
        sample (unif Str32) >>= fun f => sample (unif (Party → κ.Coins)) >>= fun cs => sample (unif Str32) >>= fun f' =>
        sample (unif (Party → κ.Coins)) >>= fun ch => sample (unif (Party → Str32)) >>= fun f₁ =>
        sample (unif (Party → Party → κ.Coins)) >>= fun c₁ => sample (unif Str32) >>= fun k =>
          (rest f cs f' ch).serve (hostAt c code C nm Mac F expandA dg (fun i => (two c k₁ k₂ i).1) sg) [fresh ρ (f₁, c₁, k)] := by
      subst hk
      exact (via_serve ..).trans rfl
    refine le_trans ?_ (mean_bad κ)
    rw [e]
    swap
    · funext x
      rcases x with x | ⟨i, m⟩
      · rfl
      · simp only [answers, sg, two]
        split
        exacts [congrArg shut (e₁ m), congrArg shut (e₂ m)]
    rw [← mean_two a c, ← mean_ind_true]
    simp only [map_bind, Env.law_sample_seq, mean_bind]
    refine mean_le _ fun f _ => mean_mono _ fun cs _ => mean_le _ fun f' _ => mean_mono _ fun ch _ => mean_le _ fun f₁ _ =>
      mean_mono _ fun c₁ _ => mean_le _ fun k _ => mean_le _ fun P hP => ind_mono fun hn => ?_
    by_contra hg
    rw [Env.law_random] at hP
    obtain ⟨g, -, hP⟩ := lazy_support _ _ _ hP
    rw [Functor.map_map, ← bind_pure_comp, fixed_seq] at hP
    obtain ⟨y, hy, hP⟩ := (PMF.mem_support_bind_iff _ _ _).1 hP
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hP
    exact hn (h _ sg g f cs f' ch (f₁, c₁, k) valid (fun i j hij => not_not.1 fun hne => hg ⟨i, j, hij, hne⟩) y hy)
  have b := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (mean_ind_ne_top _ _)) bad
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at b
  have b' := (Env.random Call.law).pr_not q
  have : (Env.random Call.law).Pr (Not <$> q) ≤ 3 * κ.fails := b
  linarith
omit [Fintype Yb] [Nonempty Yb] in
theorem result_plain {Q : Type} {R : Q → Type} (g : (x : Q) → R x) {p : Prog Q R α} (h : NoDraw p) : ∃ a, result g p = some a := by
  induction p with
  | ret a => exact ⟨a, rfl⟩
  | draw l k ih => cases h
  | ask x k ih => exact ih _ (h _)

/-! ## The witnesses and the controls -/

/-- A layout of a signed message: a label, the sender's number, the digest and the ciphertexts. -/
def layout (label : Bytes) (dig : Str64 → Bytes) (ct : κ.CT → Bytes) : Party → Said κ → Bytes := fun j m =>
  label ++ Fin.castLE (by norm_num) j :: (dig m.1 ++ m.2.flatMap ct)
/-- **The premises are met by ML-DSA-65.** Take fixed functions in place of `H` and ExpandA, any label, the digests as the byte game
writes them, and any one-to-one writing of ciphertexts in a fixed positive length. Then ML-DSA-65's verifier draws nothing, and the
layout is one to one for each sender. -/
def PlainMet : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (L : ℕ) (C : Wire.Code G L) (H : Bytes → Out) (expandA : Rho → Mat) (full : Bool) (P : ℕ) (label : Bytes)
    (ct : κ.CT → Bytes) (l : ℕ), Injective ct → (∀ x, (ct x).length = l + 1) →
    Plain (κ := κ) ((World.plain H expandA).mldsa full Stock.key P 55) (layout label C.dig ct)
/-- A toy scheme with no key: the signature is the message. -/
def echo : Scheme := ⟨Unit, Unit, Bytes, pure ((), ()), fun _ m => pure (some m), fun _ m σ => pure (σ = m)⟩
/-- **A sure signer exists.** The toy scheme is sure, its verifier draws nothing, and it refuses a signature on another message. -/
def SureMet : Prop := Sure echo ∧ (∀ pk m σ, NoDraw (echo.verify pk m σ)) ∧ echo.verify () [0] [] = pure False
/-- **The digests of the claims draw nothing.** The random oracle and each fixed function draw nothing and make at most one call. -/
def DigestMet : Prop := ∀ (G : FieldQ) (κ : Kem) (Γ : Scheme) (dg : Digest G κ Γ),
  ((∃ pt, dg = byOracle pt) ∨ ∃ f : Head Γ → Roles → (Party → Hello κ) → Str64,
    dg = fun ik => Bind.byFunction (f ik)) →
  ∀ ik ρ hs, NoDraw (dg ik ρ hs) ∧ (dg ik ρ hs).Calls (fun _ => true) 1
/-- **A run completes.** Let the signer be sure, and let the verifier and the digest draw nothing. The adversary plays the corrupt
party as the protocol says, under any public key, and carries all messages of one run. Then both instances pass their checks on
each other's messages, no message is forged, the three shares agree and `Wins` holds for the first instance, but with a chance of
three times ML-KEM's rate of failure. -/
def Completes : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Γ : Scheme) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L)
    (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G)
    (expandA : Rho → Mat) (c : Party) (code : Party → Said κ → Bytes) (dg : Digest G κ Γ) (ik : Γ.PK) (ρ : Roles),
    Sure Γ → (∀ pk m σ, NoDraw (Γ.verify pk m σ)) → (∀ ik ρ hs, NoDraw (dg ik ρ hs)) →
    1 - 3 * κ.fails ≤ chance c code C nm Mac F expandA dg
      (fun y N => Wins c y N ∧ ¬ Forged N ∧ ∀ n ∈ N, ∀ i ≠ c, n.passed i = some 0)
      (oneRun ρ fun f cs _ _ => follow c C nm Mac F expandA ik ρ f cs)
/-- **Control: a forged signature breaks the key.** Under the same premises, the adversary finds a signature that verifies under
the other honest party's key, which takes unbounded work unless the scheme is weak, and plays both other parties against honest
party `i`. That instance passes its check on a forged message, and keeps a share of a key of which the adversary's own two states
hold all three pieces. So `Wins` and `Forged` hold with no message lent, but with a chance of three times ML-KEM's rate of failure. -/
def PlantWins : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Γ : Scheme) [Nonempty Γ.Sig] (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L)
    (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G)
    (expandA : Rho → Mat) (c i : Party) (code : Party → Said κ → Bytes) (dg : Digest G κ Γ) (ik : Γ.PK) (ρ : Roles), i ≠ c →
    Sure Γ → (∀ pk m σ, NoDraw (Γ.verify pk m σ)) → (∀ ik ρ hs, NoDraw (dg ik ρ hs)) →
    1 - 3 * κ.fails ≤ chance c code C nm Mac F expandA dg (fun y N => Wins c y N ∧ Forged N ∧ ¬ Lent N)
      (oneRun ρ (plant c code C nm Mac F expandA ik i ρ))
/-- **Control: the check reads the signature.** Under a verifier that refuses every signature, no check passes, for every adversary
and on all draws and answers. -/
def RefusedStops : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Γ : Scheme) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L)
    (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G)
    (expandA : Rho → Mat) (c : Party) (code : Party → Said κ → Bytes) (dg : Digest G κ Γ) (α : Type) (B : Adversary G κ Γ Yb α),
    (∀ pk m σ, Γ.verify pk m σ = pure False) →
    Leaves (fun y => ∀ r ∈ y.2, ∀ i, ¬ r.note.Passed i) (play c code C nm Mac F expandA dg B)
/-- **Control: the signature must cover the ciphertexts.** Let the signer be sure, and let the code leave out the ciphertexts. The
adversary carries rounds 0 and 1, and gives honest party `i` the other honest party's digest and signature, as they were sent, on
other ciphertexts. The check passes on this message, which no instance signed, but with a chance of three times ML-KEM's rate of
failure. The adversary computes no signature. The claim leaves out the forgers' advantage in this case. -/
def UncoveredPasses : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Γ : Scheme) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L)
    (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G)
    (expandA : Rho → Mat) (c i : Party) (code : Party → Said κ → Bytes) (dg : Digest G κ Γ) (ik : Γ.PK) (ρ : Roles)
    (ch : Cts κ → Cts κ), i ≠ c → Sure Γ → (∀ pk m σ, NoDraw (Γ.verify pk m σ)) → (∀ ik ρ hs, NoDraw (dg ik ρ hs)) →
    (∀ j g x x', code j (g, x) = code j (g, x')) → (∀ x, ch x ≠ x) →
    1 - 3 * κ.fails ≤ chance c code C nm Mac F expandA dg (fun _ => Forged)
      (oneRun ρ fun f cs _ _ => swap c C nm Mac F expandA ik ch i ρ f cs)

theorem plainMet : PlainMet := by
  intro G κ L C H expandA full P label ct l inj len
  refine ⟨fun pk m σ => ?_, fun j ⟨g, x⟩ ⟨g', x'⟩ e => ?_⟩
  · exact (congrArg NoDraw (Whole.accepts_pure H _ m σ)).mpr trivial
  obtain ⟨a, t⟩ := List.append_inj (List.cons.inj (List.append_cancel_left e)).2 ((C.dig_length g).trans (C.dig_length g').symm)
  refine Prod.ext (C.dig_injective a) ?_
  change x.flatMap ct = x'.flatMap ct at t
  show x = x'
  clear a e
  have ne (y : κ.CT) (z : Cts κ) : (y :: z).flatMap ct ≠ [] := fun e => by
    have := congrArg List.length e
    rw [List.flatMap_cons, List.length_append, len, List.length_nil] at this
    omega
  induction x generalizing x' with
  | nil => exact x'.casesOn (fun _ => rfl) (fun y z t => absurd t.symm (ne y z)) t
  | cons y x ih =>
    rcases x' with _ | ⟨y', x'⟩
    · exact absurd t (ne y x)
    · obtain ⟨a, t⟩ := List.append_inj (s₁ := ct y) (s₂ := ct y') t ((len y).trans (len y').symm)
      rw [inj a, ih x' t]
theorem sureMet : SureMet :=
  ⟨fun m => ⟨m, rfl, congrArg pure (eq_true rfl)⟩, fun _ _ _ => trivial, congrArg pure (eq_false nofun)⟩
theorem digestMet : DigestMet := by
  rintro G κ Γ dg (⟨pt, rfl⟩ | ⟨f, rfl⟩) ik ρ hs
  exacts [⟨fun _ => trivial, Prog.Calls.call_one _⟩, ⟨trivial, trivial⟩]
theorem completes : Completes := by
  intro G κ Γ Yb _ _ L C nm Mac F expandA c code dg ik ρ sure hv hd
  refine chance_ge c code C nm Mac dg sure F expandA ρ c _ _ fun pk sg g f cs f' ch v hs hw y hy => ?_
  obtain ⟨D, hD⟩ := result_plain g (hd (false, update pk c ik) ρ _)
  obtain ⟨y', s, e, h⟩ := follow_wins (code := code) (C := C) (nm := nm) (Mac := Mac) (v := v) hv hs hw hD fun i hi => by simp [hi]
  simp only [update_self] at e
  rw [fixed_of_result _ _ e] at hy
  exact (PMF.mem_support_pure_iff _ _).1 hy ▸ h
theorem plantWins : PlantWins := by
  intro G κ Γ _ Yb _ _ L C nm Mac F expandA c i code dg ik ρ hi sure hv hd
  obtain ⟨n₁, n₂, -⟩ := third_facts i c hi
  refine chance_ge c code C nm Mac dg sure F expandA ρ (third i c) _ _ fun pk sg g f cs f' ch v hs hw y hy => ?_
  obtain ⟨D, hD⟩ := result_plain g (hd (false, update pk c ik) ρ _)
  obtain ⟨y', s, e, h⟩ := plant_wins (code := code) (C := C) (nm := nm) (Mac := Mac) (v := v) hv hs hw hD hi (by simp [hi, n₂.symm])
  simp only [update_self, update_of_ne n₁] at e
  rw [fixed_of_result _ _ e] at hy
  exact (PMF.mem_support_pure_iff _ _).1 hy ▸ h
theorem uncoveredPasses : UncoveredPasses := by
  intro G κ Γ Yb _ _ L C nm Mac F expandA c i code dg ik ρ ch hi sure hv hd drop hc
  refine chance_ge c code C nm Mac dg sure F expandA ρ c _ _ fun pk sg g f cs f' ch' v hs _ y hy => ?_
  let w : Setup G κ (Yb × Wire.Link L) := ⟨F, expandA, g, update (update v.2.1 c ch') c cs, update (update v.1 c f') c f, ρ⟩
  obtain ⟨D, hD⟩ := result_plain g (hd (false, update pk c ik) ρ w.hello)
  refine swap_forged (w := w) (C := C) (nm := nm) (Mac := Mac) (v := v) hv hs hD hc drop hi (fun i hi => by simp [w, hi]) y ?_
  simpa only [w, update_self] using hy
theorem refusedStops : RefusedStops := by
  intro G κ Γ Yb _ _ L C nm Mac F expandA c code dg α B hv
  have any {Q β γ : Type} {R : Q → Type} {P : γ → Prop} (p : Prog Q R β) {f} (h : ∀ y, Leaves P (f y)) : Leaves P (p >>= f) :=
    leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun y _ => h y
  refine any _ fun ks => leaves_via (leaves_serve (Inv := fun s : Runs G κ Γ Yb L => ∀ r ∈ s, ∀ i, ¬ r.note.Passed i)
    (fun x s hs => ?_) B fun _ h => by cases h) _
  rcases x with x | i | ⟨i, m | ⟨k, x, cts⟩⟩ | ρ | ⟨k, i, bad, peer, ik, d, msg, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩ <;>
    simp only [host]
  · exact fun _ => hs
  · exact hs
  · split
    exacts [hs, fun _ => hs]
  · split
    · exact hs
    next r e =>
    split
    · exact hs
    · exact any _ fun _ _ u hu => (List.mem_or_eq_of_mem_set hu).elim (hs u) fun a => a ▸ (hs r (List.mem_of_getElem? e) :)
  · refine any _ fun _ r hr => (List.mem_append.1 hr).elim (hs r) fun a i => ?_
    simp [List.mem_singleton.1 a, Note.Passed]
  · split
    · exact hs
    next r e =>
    split
    · exact hs
    have old := hs r (List.mem_of_getElem? e)
    refine leaves_map _ (leaves_mono (P := fun y => ∀ j, ¬ y.2.note.Passed j) ?_ fun y hy u hu =>
      (List.mem_or_eq_of_mem_set hu).elim (hs u) fun a => a ▸ hy)
    have no : check c code (fun i => (ks i).1) (r.note.digest i) i d msg = pure False := by
      rcases msg with _ | m
      · rfl
      · simp only [check, hv, map_pure, and_false]
    have keep (o g) (j : Party) : (noteAfter c i bad peer none o (r.run.party i).stage
        (Bind.Checks c (s.map Run.base) r.base i d none) r.note.toNote g).passed j = r.note.passed j := by
      unfold noteAfter
      split_ifs with x y z
      exacts [rfl, rfl, absurd z.2.2 nofun, rfl]
    unfold deliver
    simp only [no, shut, via_pure, pure_bind, ite_self, if_false, false_and, Bind.mark_eq, via_map, bind_map_left]
    split <;> refine any _ fun y => any _ fun g => ?_ <;> split <;>
      first | exact any _ fun _ j x => old j (x.imp_left (keep _ g j ▸ ·)) | exact fun j x => old j (x.imp_left (keep _ g j ▸ ·))
  iterate 3 exact leaves_map _ (leaves_all (fun _ => hs) _)
  split
  · exact hs
  next r e =>
  split
  · exact hs
  · exact fun u hu => (List.mem_or_eq_of_mem_set hu).elim (hs u) fun a => a ▸ hs r (List.mem_of_getElem? e)

end Nunatak.Engine.Keygen.Signed.Witness
