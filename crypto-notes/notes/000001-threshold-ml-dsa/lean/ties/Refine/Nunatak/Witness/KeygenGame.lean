import Refine.Nunatak.Witness.KeygenOutside
import Refine.Nunatak.Proof.Keygen.Game.Returns
import Refine.Nunatak.Proof.Keygen.Game.Link
import Refine.Nunatak.Proof.Keygen.Top
/-!
# The game on the code runs to its end

The courier plays the corrupt party by the steps of Statement.Keygen on its own hashes, and carries each message as relay
does. If ML-KEM never fails, it sees both honest shares, with one public key and one t₀, on every draw of the game.
-/
noncomputable section
namespace Refine.Nunatak.Keygen.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen Function Game
open Wire (world)

variable {B : Hashes} {Yb : Type}
def give (i : Party) (x : Bytes) : Prog (Move B Yb) Move.Reply (Option Bytes) := call (R := Move.Reply) (.deliver 0 i x true)
/-- Round r, with the party's state, the three inputs and its last reply, and then the rest on the new ones. -/
def once (H : Hashes) (own : Bytes) (c : Party) (ρ : Roles) (r : ℕ) (st : State H) (ins : List Bytes) (last : Bytes)
    (rest : State H → List Bytes → Bytes → Prog (Move B Yb) Move.Reply Unit) : Prog (Move B Yb) Move.Reply Unit := do
  let a ← give (c + 1) (if r ≤ 2 then last else ins[(c + 1).val]!)
  let b ← give (c + 2) (if r ≤ 2 then last else ins[(c + 2).val]!)
  (next H own st [] ins[c.val]!).toOption.elim (pure ()) fun o =>
    let reply (j : Party) := if j = c then sealed H o.2 r o.1 else if j = c + 1 then a.getD [] else b.getD []
    rest o.2 ((relayed ρ r (.ofFn reply)).toOption.getD []) (reply c)
/-- n more rounds from round r. -/
def carry (H : Hashes) (own : Bytes) (c : Party) (ρ : Roles) :
    ℕ → ℕ → State H → List Bytes → Bytes → Prog (Move B Yb) Move.Reply Unit
  | 0, _ => fun _ _ _ => pure ()
  | n + 1, r => fun st ins last => once H own c ρ r st ins last (carry H own c ρ n (r + 1))
theorem carry_succ (H own c ρ n r st ins last) : carry (B := B) (Yb := Yb) H own c ρ (n + 1) r st ins last =
    once H own c ρ r st ins last (carry H own c ρ n (r + 1)) := rfl
def courier (C : Outside B) (T : Game.Tables B) (c : Party) (ρ : Roles) (n : Str32) (cs : Party → (kem B).Coins) :
    Prog (Move B Yb) Move.Reply Prop := do
  call (R := Move.Reply) (.start ρ)
  carry (onto B (C.H T n cs)) (ownOf (onto B (C.H T n cs))) c ρ 10 0 (.init c ρ n) [[], [], []] []
  let x ← call (R := Move.Reply) (.share 0 (c + 1))
  let y ← call (R := Move.Reply) (.share 0 (c + 2))
  pure (∃ a ∈ x, ∃ b ∈ y, a.1 = b.1 ∧ a.2.1 = b.2.1)
/-- Decapsulation gives the encapsulated secret. -/
def Correct (B : Hashes) : Prop := ∀ a b,
  (kem B).decaps ((kem B).keygen a).2 ((kem B).encaps ((kem B).keygen a).1 b).1 = ((kem B).encaps ((kem B).keygen a).1 b).2
/-- **The courier sees both shares.** The constant hashes meet the premises. -/
def Lives : Prop := (Takes HH ∧ Correct HH) ∧ (Words64 → ∀ (B : Hashes) (C : Outside B) (T : Game.Tables B) (Yb : Type)
  (F : Str32 → Name → Rec Yb × KRec field) (c : Party) (ρ : Roles) (n : Str32) (cs : Party → (kem B).Coins),
  Points B T → Takes B → Correct B → Leaves (·.1) (play C T F c (courier C T c ρ n cs)))

/-! ## Two sets of hashes that a party cannot tell apart -/

structure Alike (B H H' : Hashes) (own own' : Bytes) : Prop where
  oracle : ∀ x : Call field (kem B), Valid x → oracle (onto B H) x = oracle (onto B H') x
  record : record (onto B H) = record (onto B H')
  coins : coinsOf (onto B H) own = coinsOf (onto B H') own'
  tag : tagOn (onto B H) = tagOn (onto B H')
  pad : ∀ st r i j (t x : Bytes), t.length = 32 → padded (onto B H) st r i j t x = padded (onto B H') st r i j t x
/-- The answers to the calls other than the oracles, from the records and the coins. -/
def plainAns (f : Str32 → Str64 → KRec field) (cs : Party → (kem B).Coins) (T : Game.Tables B) : (x : PCall field (kem B)) → x.Reply :=
  ans (Yb := Unit) T (fun k x => ((), f k (x.elim id id))) cs
theorem answers_plain (H : Hashes) (own : Bytes) :
    answers (onto B H) own = plainAns (record (onto B H)) (coinsOf (onto B H) own) (oracle (onto B H)) := by
  funext x; cases x <;> rfl
theorem msg_onto (H : Hashes) : msgBytes (onto B H) = msgBytes B ∧ headBytes (onto B H) = headBytes B :=
  ⟨funext fun m => by cases m <;> rfl, funext fun m => by cases m <;> rfl⟩
section Alike
variable {H H' : Hashes} {own own' : Bytes} (A : Alike B H H' own own') {st : State B}
include A
theorem Alike.runs {α : Type} {prog : Program B α} (h : Safe prog) : run (onto B H) own prog = run (onto B H') own' prog :=
  (Only.valid (H := B) (A := answers (onto B H) own) (A' := answers (onto B H') own') h A.oracle fun x o => by
    rw [answers_plain, answers_plain, A.record, A.coins]
    cases x with
    | oracle y => exact absurd rfl (o y)
    | _ => rfl).1
theorem Alike.inboxes (f : KeptFit st) (P) : inbox (onto B H) own st P = inbox (onto B H') own' st P := by
  funext i
  unfold Keygen.inbox
  have k : KeyRefused (onto B H) own i st.me (P i) = KeyRefused (onto B H') own' i st.me (P i) := by simp only [KeyRefused, A.coins]
  have h (r) := A.runs (safe_headsFrom (H := B) (f.keep r i (inbox_fits (ρ := st.roles) (r := r) (i := i) (j := st.me) (x := P i))) r i)
  generalize st.stage - 1 = r
  rcases r with _ | _ | r
  · simp only [k]; rfl
  · rfl
  · exact congrArg (fun o => if i = st.me then none else if bodyLength st.roles (r + 2) i st.me = 0 then none else
      some (Msg.body (o.getD (none, none)) ((readBody st.roles (r + 2) i st.me (P i)).getD (.rho 0)))) (h (r + 2))
theorem Alike.seals (r out) : sealed (onto B H) st r out = sealed (onto B H') st r out := by
  unfold Keygen.sealed
  simp only [(msg_onto _).1, (msg_onto _).2, A.tag, 
    fun j y x => A.pad st r st.me j (tagOn (onto B H') st r st.me j y) x List.length_ofFn]
  rfl
theorem Alike.nexts (f : Fit st) {x : Bytes} (h : st.stage = 0 ∧ x = [] ∨ ∃ r w, st.stage = r + 1 ∧ r ≤ 8 ∧ x = Game.inputOf r w ∧
    ∀ j, (w j).length = messageLength st.roles r j st.me) (e e') :
    (next (onto B H) own st e x).toOption = (next (onto B H') own' st e' x).toOption := by
  have step (P) : run (onto B H) own (st.step noExt expandA (Keygen.inbox (onto B H) own st P)) =
      run (onto B H') own' (st.step noExt expandA (Keygen.inbox (onto B H') own' st P)) := by
    rw [A.inboxes f.1]; exact A.runs (only_step (ext := noExt) (expand := expandA) f _).safe
  rcases h with ⟨s, rfl⟩ | ⟨r, w, s, l, rfl, len⟩
  · exact (next_ok (opened_zero (H := onto B H) s)).trans ((step _).trans (next_ok (opened_zero (H := onto B H') s)).symm)
  have plain (two : ¬ r < 2) (j) : plainIn (onto B H) st r j (w j) = plainIn (onto B H') st r j (w j) := by
    by_cases d : bodyLength st.roles r j st.me = 0
    · have : w j = [] := List.length_eq_zero_iff.1 (by rw [len, messageLength, d]; simp)
      rw [this]; rfl
    · exact A.pad _ _ _ _ _ _ (by rw [List.length_drop, len, message_long (H := B) (by omega) d]; omega)
  have pre (j y) : prefixOf (onto B H) own st r j y = prefixOf (onto B H') own' st r j y := by
    exact congrArg₂ (fun (a : Option Str64) (b : Fin 3 → Option (Fin 6 → Str64)) => (if st.roles.symm j = 0 then [] else
      if st.role ≠ 0 ∧ r = (st.roles.symm j).val + 1 then y.take 64 else a.elim [] str64) ++
      ((finalOf r (st.roles.symm j) st.role).bind b).elim [] chainBytes) (A.runs (safe_delta st _))
      (funext fun p => A.runs (safe_myDigests f.1 p))
  have o : opened (onto B H) own st (Game.inputOf r w) = opened (onto B H') own' st (Game.inputOf r w) := by
    refine (opened_parts (H := onto B H) s l len).trans (Eq.trans ?_ (opened_parts (H := onto B H') s l len).symm)
    split <;> rename_i two
    · rfl
    · exact if_congr (forall_congr' fun j => imp_congr_right fun _ => by simp only [Holding, plain two, pre, A.tag])
        (congrArg _ (funext (plain two))) rfl
  cases z : opened (onto B H') own' st (Game.inputOf r w) with
  | error a => exact (next_error (o.trans z)).trans (next_error z).symm
  | ok P => exact (next_ok (o.trans z)).trans ((step P).trans (next_ok z).symm)
end Alike

/-! ## One set of hashes for the three parties -/

/-- The hashes H, with the coins of party p in the streams of the seed of p bytes. -/
def joint (H : Hashes) (coins : Party → Party → (kem B).Coins) : Hashes := { H with
  str k s l m := if Own l then again (source (coins (.ofNat 3 k.length)) l m) else H.str k s l m }
def seeds (p : Party) : Bytes := List.replicate p.val 0
section Joint
variable (C : Outside B) (T : Game.Tables B) (coins : Party → Party → (kem B).Coins) (n₀ : Str32) (cs₀ : Party → (kem B).Coins)
theorem joint_coins (H : Hashes) (p : Party) : coinsOf (onto B (joint H coins)) (seeds p) = coins p := funext fun j => by
  have e (j : Party) : Fin.ofNat 3 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.2)
  have l : Fin.ofNat 3 (seeds p).length = p := by rw [seeds, List.length_replicate, e]
  have a : source (coins p) (label "kem") j = .ofFn (coins p j).1 := by rw [source, if_pos rfl, e]
  have b : source (coins p) (label "coins") j = .ofFn (coins p j).2 := by rw [source, if_neg (by decide +kernel), if_pos rfl, e]
  refine Prod.ext ((congrArg (fun f => fix 64 (Mldsa.read f 0 64)) (if_pos (.inl rfl))).trans ?_)
    ((congrArg (fun f => fix 32 (Mldsa.read f 0 32)) (if_pos (.inr rfl))).trans ?_)
  · rw [l, a]; exact fix_again le_rfl _
  · rw [l, b]; exact fix_again (by omega) _
theorem alike (n : Str32) (p : Party) :
    Alike B (C.H T n (coins p)) (joint (C.H T n₀ cs₀) coins) (ownOf (onto B (C.H T n (coins p)))) (seeds p) := by
  have o {l : String} (h : label l ≠ label "kem" ∧ label l ≠ label "coins") (k s m) :
      (joint (C.H T n₀ cs₀) coins).str k s (label l) m = (C.H T n₀ cs₀).str k s (label l) m := if_neg (not_or.2 h)
  have v (H : Hashes) {x : Call field (kem B)} (h : Valid x) : @Valid (onto B H) x :=
    (proper_iff (H := onto B H)).1 ((proper_iff (H := B)).2 h)
  refine ⟨fun x h => (C.tables T n _ x (v _ h)).trans ((C.tables T n₀ cs₀ x (v _ h)).symm.trans (by cases x <;> rfl)), (C.records ..).trans ((C.records T n₀ cs₀).symm.trans ?_),
    (C.own ..).2.trans (joint_coins coins _ p).symm, (C.links ..).1.trans ((C.links T n₀ cs₀).1.symm.trans ?_),
    fun st r i j t x l => ((C.links ..).2 st r i j t x l).trans (((C.links T n₀ cs₀).2 st r i j t x l).symm.trans ?_)⟩
  · funext k s
    simp only [record, oneUse, o (l := "pair") (by decide +kernel), o (l := "digit") (by decide +kernel),
      o (l := "dealt") (by decide +kernel), o (l := "piece") (by decide +kernel), o (l := "rho") (by decide +kernel),
      o (l := "proof") (by decide +kernel), o (l := "salt") (by decide +kernel), o (l := "held") (by decide +kernel),
      o (l := "open") (by decide +kernel), o (l := "echo") (by decide +kernel), o (l := "seal") (by decide +kernel)]
  · funext st r i j d
    simp only [tagOn, oneUse, o (l := "link") (by decide +kernel)]
    rfl
  · simp only [padded, o (l := "pad") (by decide +kernel)]
    rfl
end Joint

/-! ## The run of the courier -/

section Run
open Honest (replyOf)
variable {C : Outside B} {T : Game.Tables B} (F : Str32 → Name → Rec Yb × KRec field) {c : Party} {ρ : Roles}
  {fresh : Party → Str32} {coins : Party → Party → (kem B).Coins} {n : Str32} {cs : Party → (kem B).Coins}
variable (C T c coins n cs) in
abbrev all : Hashes := onto B (joint (C.H T n cs) (update coins c cs))
variable (C T c ρ fresh coins n cs) in
abbrev wires := Honest.wire (all C T c coins n cs) seeds ρ (update fresh c n)
variable (C T c ρ fresh coins n cs) in
abbrev Stage := Honest.At (all C T c coins n cs) seeds ρ (update fresh c n)
variable (C T c ρ fresh coins n cs) in
/-- The honest party i at stage r of the honest run. -/
def Phased (r : ℕ) (i : Party) (ph : Phase) : Prop := ∃ st, Stage C T c ρ fresh coins n cs r i st ∧ Fit st ∧
  if r ≤ 9 then ∃ x, ph = .live x ∧ Holds (onto B (C.H T (fresh i) (coins i))) (ownOf (onto B (C.H T (fresh i) (coins i)))) x st
  else ∃ y sh, ph = .kept y ∧ sh ∈ st.kept ∧ IsShare (onto B (C.H T (fresh i) (coins i))) y st sh
variable (K : ∀ n cs, @Calls (onto B (C.H T n cs)) (C.X T n cs)) (A : Honest.Agree (all C T c coins n cs) seeds)
  (U : ∀ p i, ¬ KeyRefused (all C T c coins n cs) (seeds p) i p
    (helloBytes _ (Honest.helloOf (all C T c coins n cs) seeds (update fresh c n) i)))
include A U in
/-- Each party's own hashes take the step of the honest run. -/
theorem next_own {r p st} (l : r ≤ 9) (h : Stage C T c ρ fresh coins n cs r p st) (f : Fit st) (m : Str32) (e) :
    ∃ o, (next (onto B (C.H T m (update coins c cs p))) (ownOf (onto B (C.H T m (update coins c cs p)))) st e
      (Honest.inputOf (wires C T c ρ fresh coins n cs) r p)).toOption = some o ∧ Stage C T c ρ fresh coins n cs (r + 1) p o.2 ∧ Fit o.2 ∧
      (r < 9 → sealed (onto B (C.H T m (update coins c cs p))) o.2 r o.1 = replyOf (wires C T c ρ fresh coins n cs) r p) := by
  obtain ⟨o, a, b, d⟩ := (Honest.course (ρ := ρ) A (reads _) U).step r l p st e h
  obtain ⟨m₁, m₂, m₃⟩ := h.facts
  have L := alike C T (update coins c cs) n cs m p
  refine ⟨o, (L.nexts f ?_ e e).trans (by rw [a]; rfl), b, ?_, fun z => (L.seals r o.1).trans (d z)⟩
  · cases r with
    | zero => exact .inl ⟨m₃, rfl⟩
    | succ r => exact .inr ⟨r, _, m₃, by omega, rfl, fun j => by rw [m₁, m₂]; exact Honest.wire_length A (reads _) (by omega) j p⟩
  · cases z : opened _ (seeds p) st (Honest.inputOf (wires C T c ρ fresh coins n cs) r p) with
    | error x => have := next_error (early := e) z; rw [a] at this; exact nomatch this
    | ok P =>
      have := next_ok (early := e) z
      rw [a] at this
      exact ((only_step (ext := noExt) (expand := expandA) f _).agree (A := answers _ (seeds p)) fun _ _ => rfl).2 o this.symm
include A in
theorem input_short (r : ℕ) (l : r ≤ 9) (p : Party) : (Honest.inputOf (wires C T c ρ fresh coins n cs) r p).length < 2 ^ 30 := by
  cases r with
  | zero => simp [Honest.inputOf]
  | succ r =>
    have m (j) := (Honest.wire_length (ρ := ρ) (fresh := update fresh c n) A (reads _) (by omega : r ≤ 8) j p).trans_le
      (messageLength_le ..)
    have := m 0; have := m 1; have := m 2
    simp only [wires, Honest.inputOf, Honest.flat3, List.length_cons, List.length_append]
    omega
include K A U in
theorem one {t : Game.Table B} (s : t.roles = ρ ∧ t.fresh = fresh ∧ t.coins = coins) {i : Party} (hi : i ≠ c) {r : ℕ} (l : r ≤ 9)
    (h : Phased C T c ρ fresh coins n cs r i (t.phase i)) {last : Bytes}
    (old : ∀ s, r = s + 1 → s < 2 → last = replyOf (wires C T c ρ fresh coins n cs) s c ∧
      t.sent s (third i c) = some (replyOf (wires C T c ρ fresh coins n cs) s (third i c))) (zero : r = 0 → last = []) :
    ∃ o ph sent, Game.host C T F c (.deliver 0 i (if r ≤ 2 then last else Honest.inputOf (wires C T c ρ fresh coins n cs) r i) true)
        ⟨[t], false⟩ = pure (some o, ⟨[{ t with phase := update t.phase i ph, sent := sent }], false⟩) ∧
      Phased C T c ρ fresh coins n cs (r + 1) i ph ∧ (r < 9 → o = replyOf (wires C T c ρ fresh coins n cs) r i ∧
        sent = update t.sent r (update (t.sent r) i (some o))) := by
  obtain ⟨rfl, rfl, rfl⟩ := s
  obtain ⟨st, a, f, h⟩ := h
  rw [if_pos l] at h
  obtain ⟨x, ph, h⟩ := h
  have e : x.step.val = r := h.place.2.1.trans a.facts.2.2
  obtain ⟨o, n₁, n₂, n₃, n₄⟩ := next_own A U l a f (t.fresh i) (early (onto B (C.H T (t.fresh i) (t.coins i))) x st)
  rw [update_of_ne hi] at n₁ n₄
  obtain ⟨z, ez, bz⟩ := slice_of_length ((input_short A r l i).trans (by norm_num))
  have short : ¬ (i = c ∨ 2 ^ 30 ≤ (if r ≤ 2 then last else Honest.inputOf (wires C T c t.roles t.fresh t.coins n cs) r i).length) := by
    refine not_or.2 ⟨hi, not_le.2 ?_⟩
    split
    · cases r with
      | zero => simp [zero rfl]
      | succ s =>
        rw [(old s rfl (by omega)).1, replyOf, if_pos (by omega)]
        exact ((Honest.wire_length A (reads _) (by omega) _ _).trans_le (messageLength_le ..)).trans_lt (by norm_num)
    · exact input_short A r l i
  have input : (if r = 0 then [] else if 3 ≤ r then (if r ≤ 2 then last else Honest.inputOf (wires C T c t.roles t.fresh t.coins n cs) r i)
      else (if true = true then t.sent (r - 1) (third i c) else none).elim [] fun y => Fin.ofNat 256 r :: (List.finRange 3).flatMap
        fun j => if j = c then (if r ≤ 2 then last else Honest.inputOf (wires C T c t.roles t.fresh t.coins n cs) r i)
          else if j = third i c then y else []) = Honest.inputOf (wires C T c t.roles t.fresh t.coins n cs) r i := by
    cases r with
    | zero => rfl
    | succ s =>
      rw [if_neg (by omega)]
      split
      · rw [if_neg (by omega)]
      · obtain ⟨p, q⟩ := old s rfl (by omega)
        have two : s < 2 := by omega
        have w (j) (d : i ≠ j) : replyOf (wires C T c t.roles t.fresh t.coins n cs) s j = wires C T c t.roles t.fresh t.coins n cs s j i := by
          rw [replyOf, if_pos two]; unfold wires Honest.wire; rw [(Honest.sent_early two d).1]; simp only [two, if_true]
        rw [if_pos rfl, Nat.add_sub_cancel, q, if_pos (by omega), p]
        refine congrArg (_ :: ·) (congrArg (List.flatMap · _) (funext fun j => ?_))
        split <;> rename_i y
        · rw [y]; exact w c hi
        · split <;> rename_i y'
          · rw [y']; exact w _ (third_ne hi).1.symm
          · rw [(honest_cases hi y).resolve_right y']; unfold wires Honest.wire; rw [Honest.sent_self]; rfl
  simp only [eq_self, if_true] at input
  letI := C.X T (t.fresh i) (t.coins i)
  have ok {α} {g : Except nunatak.Abort α} {v} (u : g.toOption = some v) : g = .ok v := by
    cases g with
    | error => exact nomatch u
    | ok => exact congrArg _ (Option.some.inj u)
  by_cases nine : r = 9
  · obtain ⟨v, ev, p⟩ := value_of_spec ((K _ _).finish _ x st z h)
    rw [if_pos (a.facts.2.2.trans nine), bz, ok n₁] at p
    obtain ⟨y, rfl, sh, p₁, p₂⟩ := Honest.Gives.ok p
    refine ⟨[], .kept y, t.sent, ?_, ⟨o.2, n₂, n₃, by rw [if_neg (by omega)]; exact ⟨y, sh, rfl, p₁, p₂⟩⟩, by omega⟩
    simp only [Game.host, List.getElem?_cons_zero, ph, short, if_false, Game.step, e, eq_self, if_true, input, ez,
      Option.bind_some]
    simp only [nine, if_true, ev, Option.map_some]
    rfl
  · obtain ⟨v, ev, p⟩ := value_of_spec ((K _ _).advance _ x st z h)
    rw [if_neg (a.facts.2.2 ▸ nine), bz, ok n₁] at p
    obtain ⟨y, rfl, p₁, p₂⟩ := Honest.Gives.ok p
    rw [a.facts.2.2] at p₂
    refine ⟨bytes y.2.val, .live y.1, _, ?_, ⟨o.2, n₂, n₃, by rw [if_pos (by omega)]; exact ⟨y.1, rfl, p₁⟩⟩,
      fun z => ⟨p₂.trans (n₄ z), rfl⟩⟩
    simp only [Game.host, List.getElem?_cons_zero, ph, short, if_false, Game.step, e, eq_self, if_true, input, ez,
      Option.bind_some]
    simp only [nine, if_false, ev, Option.map_some]
    rfl
include K A U in
theorem rounds_run (k : ℕ) : ∀ r, r + k = 10 → ∀ (t : Game.Table B) (st : State (onto B (C.H T n cs))) last,
    t.roles = ρ ∧ t.fresh = fresh ∧ t.coins = coins →
    (∀ i ≠ c, Phased C T c ρ fresh coins n cs r i (t.phase i)) → Stage C T c ρ fresh coins n cs r c st → Fit st →
    (∀ s, r = s + 1 → s < 2 → last = replyOf (wires C T c ρ fresh coins n cs) s c ∧
      ∀ i ≠ c, t.sent s i = some (replyOf (wires C T c ρ fresh coins n cs) s i)) → (r = 0 → last = []) →
    ∀ ins, (r ≤ 9 → ins = .ofFn (Honest.inputOf (wires C T c ρ fresh coins n cs) r)) → ∃ t' : Game.Table B,
      (carry (onto B (C.H T n cs)) (ownOf (onto B (C.H T n cs))) c ρ k r st ins last).serve (Game.host C T F c) ⟨[t], false⟩ =
        pure ((), ⟨[t'], false⟩) ∧ ∀ i ≠ c, Phased C T c ρ fresh coins n cs 10 i (t'.phase i) := by
  induction k with
  | zero => exact fun r e t _ _ _ h _ _ _ _ _ _ => ⟨t, rfl, by obtain rfl : r = 10 := e; exact h⟩
  | succ k ih =>
    intro r e t st last s h a f old zero ins hi
    have l : r ≤ 9 := by omega
    obtain rfl := hi l
    have get (j : Party) : (List.ofFn (Honest.inputOf (wires C T c ρ fresh coins n cs) r))[j.val]! =
        Honest.inputOf (wires C T c ρ fresh coins n cs) r j := by rcases Honest.three_cases j with rfl | rfl | rfl <;> rfl
    obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ : c + 1 ≠ c ∧ c + 2 ≠ c ∧ c + 2 ≠ c + 1 ∧ third (c + 1) c = c + 2 ∧ third (c + 2) c = c + 1 := by
      clear * -; revert c; decide
    obtain ⟨o₁, ph₁, s₁, e₁, p₁, q₁⟩ := one F K A U s c₁ l (h _ c₁)
      (fun z x y => ⟨(old z x y).1, (old z x y).2 _ (c₄ ▸ c₂)⟩) zero
    obtain ⟨o₂, ph₂, s₂, e₂, p₂, q₂⟩ := one (t := { t with phase := update t.phase (c + 1) ph₁, sent := s₁ }) F K A U s c₂ l
      (by show Phased _ _ _ _ _ _ _ _ _ _ (update t.phase (c + 1) ph₁ (c + 2)); rw [update_of_ne c₃]; exact h _ c₂)
      (fun z x y => ⟨(old z x y).1, by
        show s₁ z _ = _
        rw [(q₁ (by omega)).2, update_of_ne (by omega)]; exact (old z x y).2 _ (c₅ ▸ c₁)⟩) zero
    obtain ⟨o, n₁, n₂, n₃, n₄⟩ := next_own A U l a f n []
    rw [update_self] at n₁ n₄
    have two (i : Party) (hi : i ≠ c) : i = c + 1 ∨ i = c + 2 := by clear * - hi; revert i c; decide
    rw [carry_succ]
    unfold once give
    rw [serve_seq, serve_call, get, e₁, pure_bind, serve_seq, serve_call, get, e₂, pure_bind, get, n₁]
    have reply (z : r < 9) : (fun j : Party => if j = c then sealed (onto B (C.H T n cs)) o.2 r o.1 else
        if j = c + 1 then (some o₁).getD [] else (some o₂).getD []) = replyOf (wires C T c ρ fresh coins n cs) r := by
      funext j
      split <;> rename_i x
      · rw [x]; exact n₄ z
      · rcases two j x with rfl | rfl
        · rw [if_pos rfl]; exact (q₁ z).1
        · rw [if_neg c₃]; exact (q₂ z).1
    dsimp only [Option.elim_some]
    refine ih (r + 1) (by omega) ⟨t.roles, t.fresh, t.coins, update (update t.phase (c + 1) ph₁) (c + 2) ph₂, s₂⟩ o.2 _ s
      (fun i hi => ?_) n₂ n₃ (fun z x y => ?_) (by omega) _ fun z => ?_
    · rcases two i hi with rfl | rfl
      · show Phased _ _ _ _ _ _ _ _ _ _ (update (update t.phase (c + 1) ph₁) (c + 2) ph₂ (c + 1))
        rw [update_of_ne c₃.symm, update_self]; exact p₁
      · show Phased _ _ _ _ _ _ _ _ _ _ (update (update t.phase (c + 1) ph₁) (c + 2) ph₂ (c + 2))
        rw [update_self]; exact p₂
    · obtain rfl : r = z := by omega
      refine ⟨congrFun (reply (by omega)) c, fun i hi => ?_⟩
      show s₂ r i = _
      rw [(q₂ (by omega)).2, update_self]
      rcases two i hi with rfl | rfl
      · rw [update_of_ne c₃.symm]
        show s₁ r _ = _
        rw [(q₁ (by omega)).2, update_self, update_self, (q₁ (by omega)).1]
      · rw [update_self, (q₂ (by omega)).1]
    · rw [reply (by omega), (Honest.course (ρ := ρ) A (reads _) U).relay r (by omega)]; rfl
end Run
/-- The courier's run to the end of round 9. -/
def opening (C : Outside B) (T : Game.Tables B) (c : Party) (ρ : Roles) (n : Str32) (cs : Party → (kem B).Coins) :
    Prog (Move B Yb) Move.Reply Unit := do
  call (R := Move.Reply) (.start ρ)
  carry (onto B (C.H T n cs)) (ownOf (onto B (C.H T n cs))) c ρ 10 0 (.init c ρ n) [[], [], []] []
theorem carried (W : Words64) (C : Outside B) (T : Game.Tables B) (F : Str32 → Name → Rec Yb × KRec field) (c : Party) (ρ : Roles)
    (n : Str32) (cs : Party → (kem B).Coins) (P : Points B T) (t : Takes B) (k : Correct B) :
    Leaves (fun r => ∃ fresh coins t', r.2 = ⟨[t'], false⟩ ∧ ∀ i ≠ c, Phased C T c ρ fresh coins n cs 10 i (t'.phase i))
      ((opening C T c ρ n cs).serve (Game.host C T F c) ⟨[], false⟩) := by
  have K (n cs) := (@generates W (C.X T n cs) _ (C.runs T n cs P)).2.1
  unfold opening
  rw [serve_seq, serve_call]
  refine Game.leaves_bind (P := fun r => ∃ fresh coins, ∃ z : Game.Table B, r.2 = ⟨[z], false⟩ ∧
    (z.roles = ρ ∧ z.fresh = fresh ∧ z.coins = coins) ∧ ∀ i, ∃ x, z.phase i = .live x ∧
      Holds (onto B (C.H T (fresh i) (coins i))) (ownOf (onto B (C.H T (fresh i) (coins i)))) x (.init i ρ (fresh i))) ?_ ?_
  · intro fresh coins
    have made (i : Party) : ∃ x, (Game.value (@nunatak.keygen.Keygen.new (C.X T (fresh i) (coins i)) ⟨BitVec.ofNat _ i⟩
        (rustRoles ρ) Game.zeros 0#u64)).join = some x ∧
        Holds (onto B (C.H T (fresh i) (coins i))) (ownOf (onto B (C.H T (fresh i) (coins i)))) x (.init i ρ (fresh i)) := by
      letI := C.X T (fresh i) (coins i)
      obtain ⟨r, e, p⟩ := value_of_spec ((K (fresh i) (coins i)).new ⟨BitVec.ofNat _ i⟩ (rustRoles ρ) Game.zeros 0#u64)
      rw [e]
      cases r with
      | none => exact absurd ⟨(party_val i).trans_lt i.isLt, _, isRoles_rust _⟩ p
      | some x =>
        obtain ⟨j, ρ', a, b, h⟩ := p
        obtain rfl : i = j := Fin.ext ((party_val i).symm.trans a)
        obtain rfl : ρ' = ρ := by
          have c := isRoles_rust ρ
          ext k
          match k with
          | 0 => exact b.1.symm.trans c.1
          | 1 => exact b.2.1.symm.trans c.2.1
          | 2 => exact b.2.2.symm.trans c.2.2
        exact ⟨x, rfl, Eq.mp (congrArg (fun m => Holds _ _ x (.init i ρ' m)) (C.own T (fresh i) (coins i)).1) h⟩
    choose x e h using made
    refine ⟨fresh, coins, ⟨ρ, fresh, coins, fun i => .live (x i), fun _ _ => none⟩, ?_, ⟨rfl, rfl, rfl⟩, fun i => ⟨x i, rfl, h i⟩⟩
    simp only [e, Option.elim_some, reduceCtorEq, exists_false, decide_false, Bool.or_false, List.nil_append]
  rintro ⟨_, _⟩ ⟨fresh, coins, z, rfl, s, h⟩
  have A : Honest.Agree (all C T c coins n cs) seeds := fun i j _ => k _ _
  letI := C.X T n cs
  have R := C.runs T n cs P
  have U (p i) : ¬ KeyRefused (all C T c coins n cs) (seeds p) i p
      (helloBytes _ (Honest.helloOf (all C T c coins n cs) seeds (update fresh c n) i)) := by
    rintro ⟨l, e⟩
    have m : p.val - i.val - 1 < 2 - i.val := by have : i.val < p.val := l; omega
    have g := blocksAt_get (helloBytes _ (Honest.helloOf (all C T c coins n cs) seeds (update fresh c n) i)) 32 m
    have b : blocksAt (helloBytes _ (Honest.helloOf (all C T c coins n cs) seeds (update fresh c n) i)) 32 (2 - i.val) = _ :=
      congrArg Prod.snd (read_hello _ (Honest.hello_length i))
    have w : (Honest.helloOf (all C T c coins n cs) seeds (update fresh c n) i).2[p.val - i.val - 1]? =
        some (Honest.ekOf (all C T c coins n cs) seeds i p) := by
      rcases Honest.three_cases i with rfl | rfl | rfl <;> rcases Honest.three_cases p with rfl | rfl | rfl <;>
        first | rfl | exact absurd l (by decide)
    have v := Option.some.inj (w.symm.trans (b ▸ g))
    have len (y) : (B.publicKey (.ofFn y)).length = 1568 := Honest.publicKey_length R y
    rw [← ofFn_fix_take (by rw [List.length_drop, helloBytes_length, Honest.hello_length]; omega), ← v,
      show List.ofFn (Honest.ekOf (all C T c coins n cs) seeds i p) = B.publicKey (.ofFn (coinsOf (all C T c coins n cs) (seeds i) p).1) from
        (ofFn_fix_take (len _).ge).trans (List.take_of_length_le (len _).le)] at e
    refine t.1 _ _ List.length_ofFn ?_ e
    obtain ⟨y, ey⟩ := Honest.exists_slice (B.publicKey (.ofFn (coinsOf (all C T c coins n cs) (seeds i) p).1)) (by rw [len]; norm_num)
    obtain ⟨r, -, er⟩ := spec_imp_exists (R.coins (arr 32#usize (coinsOf (all C T c coins n cs) (seeds p) i).2) y)
    rw [show bytes (arr 32#usize (coinsOf (all C T c coins n cs) (seeds p) i).2).val = .ofFn _ from bytes_arr 32#usize _, ey] at er
    exact (congrArg List.length er).symm.trans (by simp)
  obtain ⟨z', e, d⟩ := rounds_run F K A U 10 0 rfl z (.init c ρ n) [] s (fun i hi => by
    obtain ⟨x, a, b⟩ := h i
    exact ⟨_, by show _ = PState.init i ρ (update fresh c n i); rw [update_of_ne hi], fit_init .., x, a, b⟩)
    (by show _ = PState.init c ρ (update fresh c n c); rw [update_self]) (fit_init ..) (by omega) (fun _ => rfl) [[], [], []] fun _ => rfl
  dsimp only
  erw [e]
  exact ⟨fresh, coins, z', rfl, d⟩
theorem lives : Lives := by
  refine ⟨⟨takes, fun _ _ => rfl⟩, fun W B C T Yb F c ρ n cs P t k => ?_⟩
  have e : courier (Yb := Yb) C T c ρ n cs = opening C T c ρ n cs >>= fun _ => (do
      let x ← call (R := Move.Reply) (.share 0 (c + 1))
      let y ← call (R := Move.Reply) (.share 0 (c + 2))
      pure (∃ a ∈ x, ∃ b ∈ y, a.1 = b.1 ∧ a.2.1 = b.2.1)) := (LawfulMonad.bind_assoc ..).symm
  unfold Keygen.Game.play
  rw [e, serve_seq]
  refine Game.leaves_bind (carried W C T F c ρ n cs P t k) ?_
  rintro ⟨_, _⟩ ⟨fresh, coins, z', rfl, d⟩
  obtain ⟨c₁, c₂⟩ : c + 1 ≠ c ∧ c + 2 ≠ c := by clear * -; revert c; decide
  obtain ⟨s₁, a₁, -, y₁, h₁, p₁, k₁, i₁⟩ := d _ c₁
  obtain ⟨s₂, a₂, -, y₂, h₂, p₂, k₂, i₂⟩ := d _ c₂
  obtain rfl := Option.some.inj ((a₁.2.2 rfl).symm.trans k₁)
  obtain rfl := Option.some.inj ((a₂.2.2 rfl).symm.trans k₂)
  dsimp only
  rw [serve_seq, serve_call]
  simp only [Game.host, c₁, c₂, if_false, List.getElem?_cons_zero, Option.bind_some, p₁, p₂, pure_bind, serve_seq, serve_call]
  exact ⟨_, rfl, _, rfl, i₁.key.2.1.trans i₂.key.2.1.symm, i₁.key.2.2.trans i₂.key.2.2.symm⟩

/-! ## The premises at the design's hashes -/

/-- F read from the streams. -/
def streams (B : Hashes) (k : Str32) (x : Name) : Rec Unit × KRec field :=
  let s := x.elim id id
  (((), fun p => read32 (oneUse B (str32 k) (str64 s) "link" (3 * p.1 + p.2)),
    fun p n => B.str (str32 k) (str64 s) (label "pad") (3 * p.1 + p.2) n), record B k s)
/-- **The premises of the game hold together** at the design's hashes, for each ML-KEM that takes its own keys, whatever the
coins. -/
def Together : Prop := AmpleKeygen → ∀ (K : nunatak.Ext) pk en de, @KemRuns K pk en de →
  (∀ seed m : Bytes, seed.length = 64 → m.length = 32 → en (pk seed) m ≠ none) →
  (∀ ek m m' : Bytes, m.length = 32 → m'.length = 32 → en ek m = none → en ek m' = none) →
  ∃ H, IsDesign H pk en de ∧ Nonempty (Outside H) ∧ Takes H ∧ Game.Expands H (streams H) ∧ Coded
theorem together : Together := fun A K pk en de h a b => by
  obtain ⟨H, d, o⟩ := keygenServed A K pk en de h
  refine ⟨H, d, o, ⟨fun s m => ?_, fun ek m m' => ?_⟩, ⟨fun _ _ => ⟨rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩, fun x _ => ?_⟩, coded⟩
  · rw [d.kem.1, d.kem.2.1]; exact a s m
  · rw [d.kem.2.1]; exact b ek m m'
  · rw [d.sha]; simp [Fips204.Keccak.sha3]

end Refine.Nunatak.Keygen.Witness
