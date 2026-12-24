import Refine.Nunatak.Witness.KeygenGame
/-!
# A courier of key generation that calls the oracles

It plays the corrupt party by the model's steps on its own fresh string and coins, with the records and links of B, and it
reaches the oracles by calls alone. So it is an adversary of the game, the same on all tables. It takes the pads off its
inputs and tests no tag.
-/
noncomputable section
namespace Refine.Nunatak.Keygen.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen Function Game Finset
open Wire (world)

variable {B : Hashes} {Yb : Type} (cs : Party → (kem B).Coins)
/-- A program of the party, with a call for each oracle. -/
def asked {α : Type} (p : Program B α) : Prog (Move B Yb) Move.Reply (Option α) := p.run.via fun
  | .oracle z => call (R := Move.Reply) (.oracle z)
  | x => pure (plainAns (record B) cs (oracle B) x)
/-- The plain bytes of each sender in an input. -/
def partsOf (st : State B) (x : Bytes) (j : Party) : Bytes :=
  let r := st.stage - 1
  let w := (x.drop (1 + ∑ k with k < j, messageLength st.roles r k st.me)).take (messageLength st.roles r j st.me)
  if st.stage = 0 then [] else if r < 2 then w else plainIn B st r j w
def bodyOf (st : State B) (parts : Party → Bytes) (i : Party) : Body field :=
  (readBody st.roles (st.stage - 1) i st.me (parts i)).getD (.rho 0)
/-- The messages in these bytes, under the heads hd. -/
def boxOf (st : State B) (parts : Party → Bytes) (hd : Party → Option Heads) : Outbox field (kem B) := fun i =>
  let ek := ((parts i).drop (32 + 1568 * (st.me.val - i.val - 1))).take 1568
  if i = st.me then none else match st.stage - 1 with
  | 0 => if i < st.me ∧ B.encaps ek (B.coins (.ofFn (cs i).2) ek) = none then some (.cts [])
      else some (.hello (read32 (parts i), blocksAt (parts i) 32 (2 - i.val)))
  | 1 => some (.cts (blocksAt (parts i) 0 i.val))
  | r => if bodyLength st.roles r i st.me = 0 then none else some (.body ((hd i).getD (none, none)) (bodyOf st parts i))
/-- The party's step on an input. -/
def stepBy (st : State B) (x : Bytes) : Prog (Move B Yb) Move.Reply (Option (Outbox field (kem B) × State B)) := do
  let parts := partsOf st x
  let heads (i : Party) := asked (Yb := Yb) cs (headsFrom (st.keep (st.stage - 1) i (bodyOf st parts i)) (st.stage - 1) i)
  let h₀ ← heads 0
  let h₁ ← heads 1
  let h₂ ← heads 2
  asked cs (st.step noExt expandA (boxOf cs st parts ![h₀, h₁, h₂]))
/-- n more rounds from round r, with the party's state, the three inputs and its last reply. It gives the last state. -/
def carries (c : Party) (ρ : Roles) : ℕ → ℕ → State B → List Bytes → Bytes → Prog (Move B Yb) Move.Reply (State B)
  | 0, _, st, _, _ => pure st
  | n + 1, r, st, ins, last => do
    let a ← give (c + 1) (if r ≤ 2 then last else ins[(c + 1).val]!)
    let b ← give (c + 2) (if r ≤ 2 then last else ins[(c + 2).val]!)
    (← stepBy cs st ins[c.val]!).elim (pure st) fun o =>
      let reply (j : Party) := if j = c then sealed B o.2 r o.1 else if j = c + 1 then a.getD [] else b.getD []
      carries c ρ n (r + 1) o.2 ((relayed ρ r (.ofFn reply)).toOption.getD []) (reply c)
/-- One run, to the end of round 9. -/
def follow (c : Party) (ρ : Roles) (n : Str32) : Prog (Move B Yb) Move.Reply (State B) := do
  call (R := Move.Reply) (.start ρ)
  carries cs c ρ 10 0 (.init c ρ n) [[], [], []] []

section Step
variable (C : Outside B) (T : Game.Tables B) (F : Str32 → Name → Rec Yb × KRec field) (c : Party) (n : Str32)
theorem asked_eq {α : Type} {p : Program B α} (h : Safe p) (w) : (asked cs p).serve (Game.host C T F c) w =
    pure (run (onto B (C.H T n cs)) (ownOf (onto B (C.H T n cs))) p, w) := by
  have v {x : Call field (kem B)} (h : Valid x) : @Valid (onto B (C.H T n cs)) x :=
    (proper_iff (H := onto B (C.H T n cs))).1 ((proper_iff (H := B)).2 h)
  have e := (Only.valid (H := B) (A := plainAns (record B) cs T)
    (A' := answers (onto B (C.H T n cs)) (ownOf (onto B (C.H T n cs)))) h (fun x y => (C.tables T n cs x (v y)).symm) fun x o => by
      rw [answers_plain, C.records, (C.own ..).2]
      cases x with
      | oracle y => exact absurd rfl (o y)
      | _ => rfl).1
  refine Eq.trans ?_ (congrArg (fun a => pure (a, w)) e)
  unfold asked
  unfold Safe Only at h
  generalize p.run = q at h
  induction q with
  | ret a => rfl
  | draw l k ih => exact h.elim
  | ask x k ih => cases x <;> exact ih _ (h.2 _)
theorem sealed_own (st : State B) (r out) : sealed (onto B (C.H T n cs)) st r out = sealed B st r out := by
  unfold Keygen.sealed
  simp only [(msg_onto _).1, (msg_onto _).2, (C.links T n cs).1,
    fun j y x => (C.links T n cs).2 st r st.me j (tagOn B st r st.me j y) x List.length_ofFn]
  rfl
/-- An input of the length that the stage asks. -/
def Shaped' (st : State B) (x : Bytes) : Prop := st.stage = 0 ∧ x = [] ∨ ∃ r w, st.stage = r + 1 ∧ r ≤ 8 ∧ x = Game.inputOf r w ∧
  ∀ j, (w j).length = messageLength st.roles r j st.me
theorem step_eq {st : State B} (f : Fit st) {x e o} (h : Shaped' st x)
    (a : (next (onto B (C.H T n cs)) (ownOf (onto B (C.H T n cs))) st e x).toOption = some o) (w) :
    (stepBy cs st x).serve (Game.host C T F c) w = pure (some o, w) := by
  cases z : opened (onto B (C.H T n cs)) (ownOf (onto B (C.H T n cs))) st x with
  | error _ => rw [next_error z] at a; cases a
  | ok P =>
    have parts : partsOf st x = P := by
      funext j
      rcases h with ⟨s, rfl⟩ | ⟨r, v, s, l, rfl, len⟩
      · rw [opened_zero (H := onto B (C.H T n cs)) s] at z; cases z; exact if_pos s
      have m : ((Game.inputOf r v).drop (1 + ∑ k with k < j, messageLength st.roles r k st.me)).take
          (messageLength st.roles r j st.me) = v j := by
        rw [Game.inputOf, Nat.add_comm 1, List.drop_succ_cons, Honest.part_flat _ _ len]
      rw [opened_parts (H := onto B (C.H T n cs)) s l len] at z
      simp only [partsOf, s, Nat.add_sub_cancel, m, Nat.succ_ne_zero, if_false]
      split at z <;> rename_i two
      · cases z; exact if_pos two
      · split at z
        · cases z
          rw [if_neg two]
          by_cases d : bodyLength st.roles r j st.me = 0
          · have : v j = [] := List.length_eq_zero_iff.1 (by rw [len, messageLength, d]; simp)
            show plainIn B st r j (v j) = plainIn (onto B (C.H T n cs)) st r j (v j)
            rw [this]; rfl
          · exact ((C.links T n cs).2 _ _ _ _ _ _ (by rw [List.length_drop, len, message_long (H := B) (by omega) d]; omega)).symm
        · cases z
    have hd (i) := asked_eq (Yb := Yb) cs C T F c n
      (safe_headsFrom (H := B) (f.1.keep (st.stage - 1) i (b := bodyOf st P i) inbox_fits) (st.stage - 1) i) w
    unfold stepBy
    simp only [parts, serve_seq, hd, pure_bind]
    rw [asked_eq cs C T F c n (only_step (ext := noExt) (expand := expandA) f _).safe, ← a, next_ok z]
    refine congrArg (fun b => pure (run (onto B (C.H T n cs)) (ownOf (onto B (C.H T n cs))) (st.step noExt expandA b), w)) (funext fun i => ?_)
    unfold boxOf Keygen.inbox bodyOf
    simp only [KeyRefused, (C.own T n cs).2]
    generalize st.stage - 1 = r
    rcases r with _ | _ | r
    · rfl
    · rfl
    · rcases Honest.three_cases i with rfl | rfl | rfl <;> rfl
end Step

section Run
open Honest (replyOf)
variable {C : Outside B} {T : Game.Tables B} (F : Str32 → Name → Rec Yb × KRec field) {c : Party} {ρ : Roles}
  {fresh : Party → Str32} {coins : Party → Party → (kem B).Coins} {n : Str32} {cs}
variable (K : ∀ n cs, @Calls (onto B (C.H T n cs)) (C.X T n cs)) (A : Honest.Agree (all C T c coins n cs) seeds)
  (U : ∀ p i, ¬ KeyRefused (all C T c coins n cs) (seeds p) i p
    (helloBytes _ (Honest.helloOf (all C T c coins n cs) seeds (update fresh c n) i)))
include A in
theorem shaped {r p st} (l : r ≤ 9) (h : Stage C T c ρ fresh coins n cs r p st) :
    Shaped' st (Honest.inputOf (wires C T c ρ fresh coins n cs) r p) := by
  obtain ⟨m₁, m₂, m₃⟩ := h.facts
  cases r with
  | zero => exact .inl ⟨m₃, rfl⟩
  | succ r => exact .inr ⟨r, _, m₃, by omega, rfl, fun j => by rw [m₁, m₂]; exact Honest.wire_length A (reads _) (by omega) j p⟩
include K A U in
theorem carries_run (k : ℕ) : ∀ r, r + k = 10 → ∀ (t : Game.Table B) (st : State B) last,
    t.roles = ρ ∧ t.fresh = fresh ∧ t.coins = coins →
    (∀ i ≠ c, Phased C T c ρ fresh coins n cs r i (t.phase i)) → Stage C T c ρ fresh coins n cs r c st → Fit st →
    (∀ s, r = s + 1 → s < 2 → last = replyOf (wires C T c ρ fresh coins n cs) s c ∧
      ∀ i ≠ c, t.sent s i = some (replyOf (wires C T c ρ fresh coins n cs) s i)) → (r = 0 → last = []) →
    ∀ ins, (r ≤ 9 → ins = .ofFn (Honest.inputOf (wires C T c ρ fresh coins n cs) r)) → ∃ (t' : Game.Table B) (st' : State B),
      (carries cs c ρ k r st ins last).serve (Game.host C T F c) ⟨[t], false⟩ = pure (st', ⟨[t'], false⟩) ∧
        Stage C T c ρ fresh coins n cs 10 c st' ∧ ∀ i ≠ c, Phased C T c ρ fresh coins n cs 10 i (t'.phase i) := by
  induction k with
  | zero => exact fun r e t st _ _ h a _ _ _ _ _ => ⟨t, st, rfl, by obtain rfl : r = 10 := e; exact ⟨a, h⟩⟩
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
    have n₄' := sealed_own cs C T n o.2 r o.1
    have two (i : Party) (hi : i ≠ c) : i = c + 1 ∨ i = c + 2 := by clear * - hi; revert i c; decide
    have n₅ := step_eq (Yb := Yb) cs C T F c n f (shaped A l a) n₁
    rw [n₄'] at n₄
    rw [carries]
    unfold give
    rw [serve_seq, serve_call, get, e₁, pure_bind, serve_seq, serve_call, get, e₂, pure_bind, get, serve_seq, n₅]
    erw [pure_bind]
    have reply (z : r < 9) : (fun j : Party => if j = c then sealed B o.2 r o.1 else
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
section End
variable (W : Words64) (C : Outside B) (T : Game.Tables B) (F : Str32 → Name → Rec Yb × KRec field) (c : Party) (ρ : Roles)
  (n : Str32) (P : Points B T) (t : Takes B)
include W P in
theorem started : ∃ x : (Party → Str32) → (Party → Party → (kem B).Coins) → Party → nunatak.keygen.Keygen,
    Game.host C T F c (.start ρ) ⟨[], false⟩ = (sample (unif (Party → Str32)) >>= fun fresh =>
      sample (unif (Party → Party → (kem B).Coins)) >>= fun coins =>
        pure ((), ⟨[⟨ρ, fresh, coins, fun i => .live (x fresh coins i), fun _ _ => none⟩], false⟩)) ∧ ∀ fresh coins i,
      Holds (onto B (C.H T (fresh i) (coins i))) (ownOf (onto B (C.H T (fresh i) (coins i)))) (x fresh coins i) (.init i ρ (fresh i)) := by
  have K (n cs) := (@generates W (C.X T n cs) _ (C.runs T n cs P)).2.1
  have made (fresh : Party → Str32) (coins : Party → Party → (kem B).Coins) (i : Party) : ∃ x, (Game.value (@nunatak.keygen.Keygen.new (C.X T (fresh i) (coins i)) ⟨BitVec.ofNat _ i⟩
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
  refine ⟨x, ?_, h⟩
  simp only [Game.host, e, Option.elim_some, reduceCtorEq, exists_false, decide_false, Bool.or_false, List.nil_append]
include P t in
theorem unrefused (fresh coins p i) : ¬ KeyRefused (all C T c coins n cs) (seeds p) i p
    (helloBytes _ (Honest.helloOf (all C T c coins n cs) seeds (update fresh c n) i)) := by
  letI := C.X T n cs
  have R := C.runs T n cs P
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
include W P t in
/-- If ML-KEM never fails, all three parties end the honest run, on each draw of the game. -/
theorem follow_eq (k : Correct B) : ∃ (st : _ → _ → State B) (t' : _ → _ → Game.Table B),
    (follow cs c ρ n).serve (Game.host C T F c) ⟨[], false⟩ = (sample (unif (Party → Str32)) >>= fun fresh =>
      sample (unif (Party → Party → (kem B).Coins)) >>= fun coins => pure (st fresh coins, ⟨[t' fresh coins], false⟩)) ∧
    ∀ fresh coins, Stage C T c ρ fresh coins n cs 10 c (st fresh coins) ∧
      ∀ i ≠ c, Phased C T c ρ fresh coins n cs 10 i ((t' fresh coins).phase i) := by
  obtain ⟨x, e, h⟩ := started W C T F c ρ P
  have run (fresh coins) := carries_run F (fun n cs => (@generates W (C.X T n cs) _ (C.runs T n cs P)).2.1)
    (fun i j _ => k _ _) (unrefused cs C T c n P t fresh coins) 10 0 rfl
    ⟨ρ, fresh, coins, fun i => .live (x fresh coins i), fun _ _ => none⟩ (.init c ρ n) [] ⟨rfl, rfl, rfl⟩ (fun i hi =>
      ⟨_, by show _ = PState.init i ρ (update fresh c n i); rw [update_of_ne hi], fit_init .., _, rfl, h fresh coins i⟩)
    (by show _ = PState.init c ρ (update fresh c n c); rw [update_self]) (fit_init ..) (by omega) (fun _ => rfl) [[], [], []] fun _ => rfl
  choose t' st e' d using run
  refine ⟨st, t', ?_, d⟩
  unfold follow
  rw [serve_seq, serve_call, e, LawfulMonad.bind_assoc]
  refine bind_congr fun fresh => ?_
  rw [LawfulMonad.bind_assoc]
  exact bind_congr fun coins => (LawfulMonad.pure_bind ..).trans (e' fresh coins)
end End

end Refine.Nunatak.Keygen.Witness
