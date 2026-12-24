import Block.Witness.TossSteps
/-! # The scheme with tossed coins signs, and its goal can be reached

Two parties hold the key at `T = 2`, and party 1 is corrupt. The networks below are those of `Witness/Main`, carried to the scheme with
tossed coins, and the relay runs the toss in place of its call for the coin. The chances are shown to be positive along one path,
on which the key, the matrix, the nonce and all masks are 0, the hash is constant and the test rejects the attempt. Their size is not shown. -/
noncomputable section
namespace Block.Witness.Tossed
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row lines18)
open MoulinUnaided.EngineWire Block.Tossed
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
variable [kit : Kit]

/-- A message of the toss to party 0, and what it shows. -/
def send (t : Toss) : Net caps {1} (Option (Piece × Piece ⊕ Piece)) :=
  (fun r => r.bind (·.1.elim (fun _ => none) id)) <$> call (Move.step (S := Tossed.tossed caps {1}) 0 1 (.inr (.inr t)))
/-- The toss of session 1. Party 0 commits, the relay commits for party 1 by a call of `G`, party 0 opens and reads, and the relay
asks for the coin that preprocessing took. -/
def tossOnce : Net caps {1} kit.Pub := do
  let c ← send (.commit 1 {0, 1})
  let y ← call (Move.oracle (S := Tossed.tossed caps {1}) (.inl (.G (.commit (1, {0, 1}) 1 0))))
  let r ← send (.reveal 1 fun j => if j = 0 then (c.bind Sum.getLeft?).getD 0 else y)
  let _ ← send (.read 1 fun j => if j = 0 then (r.bind Sum.getRight?).getD 0 else 0)
  (fun v => v.join.getD (Classical.arbitrary _)) <$> call (Move.ideal (S := Tossed.tossed caps {1}) none (.inl (.inl (.coin 1))))
/-- The relay of `Witness.sign` after the coin `k`: it names the block, loads it and signs with attempt `a`. -/
def rest (a : Slot) (key : Key) (dq : Vec 5 ℤ) (msg : Bytes) (k : kit.Pub) : Relay Unit := do
  let t := Task.batch 0 ⟨key, com⟩ {0, 1} k
  name 1 t
  let (_, d) ← round 2 (.inl (.other (.batch 1 0 {0, 1} k))) ⟨1, t, none, []⟩
  let y := In.loaded (d .load) (d .dw)
  vow 2 y ⟨1, t, none, [y]⟩; let _ ← go 2 (.inr .go)
  let (_, w) ← round 3 (.inl (.sign (request key msg a))) ⟨1, t, some (a, msg), [y]⟩
  let (_, v) ← round 3 (.inr (.W (w .W))) ⟨1, t, some (a, msg), [.W (w .W), y]⟩
  let (_, s) ← round 3 (.inr (.v (v .v))) ⟨1, t, some (a, msg), [.v (v .v), .W (w .W), y]⟩
  let (_, z) ← round 3 (.inr (.sum (s .masked))) ⟨1, t, some (a, msg), [.sum (s .masked), .v (v .v), .W (w .W), y]⟩
  let p ← (Core.pickOn call key msg (unpack (w .W))).via oracle
  let own := embed (scale ((p.map (·.c)).getD 0) (lagrange Fq {0, 1} {0, 1} 1 • modq dq))
  let _ ← go 4 (.inl (.coordinate (request key msg a))); let _ ← go 4 (.inr (.last 0 (w .W) (z .z + own)))
/-- Key generation, the toss, a block and its attempt `a`, which party 0 coordinates in its run 4. -/
def relay (a : Slot) (msg : Bytes) : Adversary (Tossed.tossed caps {1}) (Session τ × Request τ) := fun _ => do
  let (key, dq) ← keygen.via carry
  let _ ← (go 1 (.inl (.other (.coin 1 0)))).via carry
  let k ← tossOnce
  (rest a key dq msg k).via carry
  pure (⟨⟨key, com⟩, 0, 4⟩, request key msg a)
/-- The coordinator noted a valid signature. It is built from the four rounds of party 0, as in `Witness.Stops.built`, on a block whose
coin is the one that party 0 read from its toss. -/
def built : Goal (Tossed.tossed caps {1}) (Session τ × Request τ) := fun (p, r) g => do
  let cs ← Tossed.lift {1} ((g.log.notes p.i p.run).mapM fun | .signature s => (some ∘ sampleInBall) <$> call (Oracle.hash s.ct) | _ => pure none)
  pure ((← (capped (Tossed.tossed caps {1}) caps).delivered (p, r) g) ∧
    (∃ k ∈ g.shared.2.entered 1 0, ∃ b ∈ (g.state 0).1.loaded 1, b.task = .batch 0 r.share r.signers k) ∧ ∀ c, some c ∈ cs →
      Built g.log .inl (fun i => (g.state i).1) (shown g.shared.1.2 g.log.Corrupt r.msg) (Stops.own (g.state 0).1 c) p r)
/-- The forger of `Witness/Main`, which bets that `t₁ = 0`. -/
def forger (msg : Bytes) : Adversary (Tossed.tossed caps {1}) (Forgery τ) := fun _ => (Witness.forger msg ((), fun _ => none)).via carry
def Signs : Prop := ∀ a msg, 0 < chance built (relay a msg)
section
omit kit
/-- **The scheme signs on a tossed coin**, at both kits on lines. -/
def Delivers : Prop := @Signs lines18 ∧ @Signs wide18
/-- **The premise on the adversary can be met, and the goal of the claims is no empty event**, at any kit. -/
def Forges : Prop := ∀ [Kit] msg, Plays caps {1} (forger msg) 0 4 14 ∧ 0 < tossedForgery caps {1} (forger msg)
/-- **No view, no coin.** A network that never asks an honest party to open leaves preprocessing with no coin. -/
def Unopened : Prop := ∀ [Kit] Q C α (A : Adversary (Tossed.tossed Q C) α), (∀ w, (A w).Calls isReveal 0) →
  chance (fun _ g => pure (g.shared.1.1.1.coins ≠ [])) A = 0
/-- **A party opens only on a view that lists its own commitment.** -/
def Dropped : Prop := ∀ [Kit] C i sid S c k (st : ℕ → Stage), st sid = .vowed S c → k i ≠ c → toss C i (.reveal sid k) st = pure (none, st)
end

omit kit in
theorem dropped : Dropped := fun C i sid S c k st h e => by
  unfold toss; simp only [h, if_neg e]
omit kit in
theorem unopened : Unopened := fun _ _ _ _ h => chance_zero fun _ =>
  Leaves.bind (bare_run (avoids_of_calls (h _)) ⟨rfl, fun _ _ _ _ => nofun⟩) fun _ e q => q e.1

/-! ## Counts -/
section
variable {c : Move (scheme caps) → Bool} {a b : ℕ} (ha : ∀ z, (c (.oracle z)).toNat ≤ a)
  (hb : ∀ x, x.isOracle = false → isCoin x = false → (c x).toNat ≤ b)
include hb
theorem calls_go (n x) : (go n x).Calls c b := ((Prog.Calls.call _).mono (hb _ rfl rfl)).map
theorem calls_look (y) : (look y).Calls c b := (Prog.Calls.call _).mono (hb _ rfl rfl)
theorem calls_name (s t) : (name s t).Calls c b := ((Prog.Calls.call _).mono (hb _ rfl rfl)).map
theorem calls_round (n x p) : (round n x p).Calls c (2 * b) :=
  .bind_le (calls_go hb _ _) (fun _ => .bind (calls_look hb _) fun _ => .pure _ 0) (by omega)
theorem calls_vow (n x p) : (vow n x p).Calls c (3 * b) :=
  .bind_le (calls_go hb _ _) (fun _ => .bind (calls_look hb _) fun _ => .bind (calls_go hb _ _) fun _ => .pure _ 0) (by omega)
theorem calls_keygen : keygen.Calls c (14 * b) :=
  have r := calls_round hb; have v := calls_vow hb
  .bind_le (calls_name hb _ _) (fun _ => .bind (r _ _ _) fun ⟨_, _⟩ => .bind (r _ _ _) fun ⟨_, _⟩ => .bind (v _ _ _) fun _ => .bind (r _ _ _)
    fun ⟨_, _⟩ => .bind (v _ _ _) fun _ => .bind (calls_go hb _ _) fun _ => .pure _ 0) (by omega)
include ha
theorem calls_forger (msg i) : (Witness.forger msg i).Calls c (14 * b + 4 * a) :=
  have o (z) : (oracle z).Calls c a := (Prog.Calls.call _).mono (ha z)
  .bind_le (calls_keygen hb) (fun ⟨_, _⟩ => .bind (o _) fun _ => .bind (Prog.Calls.via (o := fun _ => true) (k := a)
    (fun z => (o z).mono (by simp)) (Prog.Calls.digest (k := 1) (fun _ => .call_one _) _ _)) fun _ => .bind (o _) fun _ => .pure _ 0) (by omega)
end
theorem rest_even (a key dq msg k) : (rest a key dq msg k).Calls isCoin 0 :=
  have hb : ∀ x : Move (scheme caps), x.isOracle = false → isCoin x = false → (isCoin x).toNat ≤ 0 := fun _ _ h => by simp [h]
  have r := calls_round hb; have g := calls_go hb
  .bind_le (calls_name hb _ _) (fun _ => .bind (r _ _ _) fun ⟨_, _⟩ => .bind (calls_vow hb _ _ _) fun _ => .bind (g _ _) fun _ =>
    .bind (r _ _ _) fun ⟨_, _⟩ => .bind (r _ _ _) fun ⟨_, _⟩ => .bind (r _ _ _) fun ⟨_, _⟩ => .bind (r _ _ _) fun ⟨_, _⟩ =>
    .bind (calls_via_none' _) fun _ => .bind (g _ _) fun _ => .bind (g _ _) fun _ => .pure _ 0) le_rfl
where calls_via_none' {α : Type} (p : Prog Oracle Oracle.Answer α) : (p.via oracle).Calls isCoin 0 :=
  Prog.Calls.via (o := fun _ => false) (k := 0) (g := oracle) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none p 0)
theorem calls_carry {α : Type} {p : Relay α} {o : Move (scheme caps) → Bool} {o' : Move (Tossed.tossed caps {1}) → Bool} {m : ℕ} (h : p.Calls o m)
    (h₁ : ∀ z, (o' (.oracle (.inr z))).toNat ≤ (o (.oracle z)).toNat) (h₂ : ∀ i n x y, (o' (.step i n x)).toNat ≤ (o (.step i n y)).toNat)
    (h₃ : ∀ c y, (o' (.ideal c (.inl y))).toNat ≤ (o (.ideal c y)).toNat) : (p.via carry).Calls o' m :=
  (Prog.Calls.via (k := 1) (fun x => by
    rw [one_mul]
    cases x
    exacts [(Prog.Calls.call _).mono (h₁ _), ((Prog.Calls.call _).mono (h₂ ..)).map, trivial, (Prog.Calls.call _).mono (h₃ ..)]) h).mono (one_mul _).le

/-! ## The paths -/
theorem start_rel {cmd} : ∃ c, At cmd c 0 [] .init .empty (.init _) ∧ Tossed.Carried c (start (C := {1}) 0) :=
  ⟨⟨⟨(), ({1} : Finset ℕ).toList.map .corrupt⟩, fun _ => .init, (.empty, 0), .init _⟩,
    ⟨⟨funext fun i => by simp [Log.Corrupt, bad], fun _ _ _ => by simp [Log.Started], fun _ _ _ => by simp [Log.Noted]⟩, rfl, rfl⟩,
    fun e h => by obtain ⟨i, m, rfl⟩ := List.mem_map.1 h; exact List.mem_map.2 ⟨i, m, rfl⟩,
    fun e h => by obtain ⟨i, m, rfl⟩ := List.mem_map.1 h; exact .inl ⟨.corrupt i, List.mem_map.2 ⟨i, m, rfl⟩, rfl⟩, fun _ => rfl, rfl⟩
section
variable {α β : Type} {z : Tosses.State (plan {1})}
theorem mem_lift {p : Prog Oracle Oracle.Answer α} {a} (h : a ∈ (fixed table p).support) : (a, z) ∈ (lawWith (real {1} table) (Tossed.lift {1} p) z).support := by
  rw [real_lift]; exact (PMF.mem_support_map_iff ..).2 ⟨a, h, rfl⟩
theorem mem_next {p : Prog (Hashes {1}) (Hashes.Ans {1}) α} {k : α → Prog (Hashes {1}) (Hashes.Ans {1}) β} {b} (a)
    (h : (a, z) ∈ (lawWith (real {1} table) p z).support) (h' : (b, z) ∈ (lawWith (real {1} table) (k a) z).support) :
    (b, z) ∈ (lawWith (real {1} table) (p >>= k) z).support := by
  rw [lawWith_seq]; exact (PMF.mem_support_bind_iff ..).2 ⟨_, h, h'⟩
theorem mem_holds {P : Prop} (h : P) : (True, z) ∈ (lawWith (real {1} table) (pure P) z).support :=
  (PMF.mem_support_pure_iff ..).2 (Prod.ext (eq_true h).symm rfl)
theorem mem_all {f : α → Prog (Hashes {1}) (Hashes.Ans {1}) Prop} (l : List α) (h : ∀ y ∈ l, (True, z) ∈ (lawWith (real {1} table) (f y) z).support) :
    (l.map (fun _ => True), z) ∈ (lawWith (real {1} table) (l.mapM f) z).support := by
  induction l with
  | nil => exact mem_pure _
  | cons y l ih =>
    rw [List.mapM_cons]
    exact mem_next True (h y List.mem_cons_self) (mem_next _ (ih fun y m => h y (List.mem_cons_of_mem _ m)) (mem_pure _))
end
omit kit in
theorem forges : Forges := fun msg => by
  refine ⟨fun _ => ⟨calls_carry (.none _ 0) (fun _ => le_rfl) (fun _ _ _ _ => le_rfl) fun _ _ => le_rfl,
    calls_carry (calls_forger (c := Move.isOracle) (a := 1) (b := 0) (fun _ => le_rfl) (fun _ h _ => by simp [h]) msg _)
      (fun _ => le_rfl) (fun _ _ _ _ => le_rfl) fun _ _ => le_rfl,
    calls_carry (calls_forger (c := (!·.isOracle)) (a := 0) (b := 1) (fun _ => le_rfl) (fun _ _ _ => Bool.toNat_le _) msg _)
      (fun _ => le_rfl) (fun _ _ _ _ => le_rfl) fun _ _ => le_rfl,
    calls_carry (.none _ 0) (fun _ => le_rfl) (fun _ _ _ _ => le_rfl) fun _ _ => le_rfl⟩, chance_pos (g := table) fun _ => ?_⟩
  obtain ⟨c, A, R⟩ := start_rel (cmd := fun _ => .keygen com (.keygen 0))
  have C : Still fun _ => .keygen com (.keygen 0) := ⟨rfl, nofun⟩
  have path : Can table (Witness.forger msg ((), fun _ => none)) c fun f c' => f = ⟨hold0, msg, sig0 0⟩ ∧
      Told (fun _ => .keygen com (.keygen 0)) c'.log 1 [(0, .key key0)] := by
    refine .bind ((can_keygen (fun _ ⟨_, _, _, _, e⟩ => nomatch e) rfl A).mono ?_)
    rintro _ c ⟨rfl, B, -, A⟩
    refine .bind ((can_oracle _).mono ?_); rintro _ _ ⟨rfl, rfl⟩
    refine .bind ((can_plain (p := digest (fun y => call (Oracle.hash y)) _ _) (fun _ _ => trivial) _).mono ?_); rintro _ _ ⟨-, rfl⟩
    refine .bind ((can_oracle _).mono ?_); rintro _ c ⟨rfl, rfl⟩
    exact .pure ⟨rfl, A.told⟩
  refine (carries (calls_forger (a := 0) (b := 0) (fun _ => le_rfl) (fun _ _ h => by simp [h]) msg _) path R).mono ?_
  rintro _ d z ⟨-, -, c, R, rfl, T⟩
  have new : (model caps).New c.log c.log.Answered true 4 ⟨hold0, msg, sig0 0⟩ := fun h l ⟨r, _, e, _⟩ => by
    obtain rfl := line C T l
    refine absurd e (not_le.2 (bears fun x p => p.elim (fun ⟨y, p⟩ => ?_) fun p => ?_).1)
    · obtain ⟨n, -, p⟩ := party.1 p; simpa using ((T.noted ..).1 p).2
    · exact by_contra fun b => p ⟨party.2 trivial, fun q => b (T.corrupt ▸ (party.1 q).1)⟩
  exact ⟨z, mem_next True (mem_next True (mem_lift (mem_of_eq (fixed_verify 0)))
    (mem_holds ⟨trivial, R.agree.protects ⟨rfl, rfl⟩ (protects C T one_pos (List.mem_singleton_self _) _)⟩))
    (mem_holds ⟨trivial, R.agree.new ⟨rfl, rfl⟩ new⟩)⟩

omit kit in
theorem sorted : ({0, 1} : Finset ℕ).sort (· ≤ ·) = [0, 1] := by rw [sort_insert] <;> simp
theorem toss_path {cmd k notes m b B c} {d : Config (Tossed.tossed caps {1})} (one : One cmd) (A : At cmd c k notes m b B) (R : Tossed.Carried c d)
    (hb : b.coins = []) (st : (d.state 0).2 1 = .joined) (L : d.shared.2 = ⟨fun _ => none, 0, fun _ _ => none⟩) (v) :
    Goes table tossOnce d (.init _) fun r d' _ => r = v ∧ d'.shared.2.entered 1 0 = some v ∧
      ∃ c', Tossed.Carried c' d' ∧ At cmd c' k notes m (b.toss 1 v) B := by
  obtain ⟨w, s, sh⟩ := c
  obtain ⟨T, hm, rfl⟩ := A
  have hon : ¬ w.Corrupt 0 := by rw [show w.Corrupt = bad from T.corrupt]; simp [bad]
  have cap : (attempts fun t => ∃ i n, w.Started i n t).encard ≤ caps.attempts :=
    (Set.encard_le_encard fun y hy => by obtain ⟨h, S, msg, i, n, e⟩ := hy; exact ⟨_, _, _, _, ((T.started ..).1 e).2.2.symm⟩).trans
      (Set.encard_le_one_iff_subsingleton.2 one)
  obtain ⟨a, ha, y, hy, r, rev, read⟩ := real_toss (P := plan {1}) (s := (1, {0, 1})) (i := 0) (j := 1) (z := .init _)
    (by show ((if #({0, 1} : Finset ℕ) ≤ 128 then ({0, 1} : Finset ℕ) else ∅).sort (· ≤ ·)) = _; rw [if_pos (by decide)]; exact sorted)
    id rfl rfl (fun _ => rfl) (v := v) (mem_unif _) 0
  have ld : lead {1} {0, 1} = 0 := Nat.sInf_eq_zero.2 (.inl (by simp))
  refine .bind (.map ((toss_go (r := ((some (.inl a.1), update (d.state 0).2 1 (.vowed {0, 1} a.1)),
    (⟨update (fun _ => none) 1 (some {0, 1}), 0, fun _ _ => none⟩, b.coins), a.2)) R hon cap 1 _ ?_).mono ?_))
  · have yes : (0 : ℕ) ∈ ({0, 1} : Finset ℕ) ∧ #({0, 1} : Finset ℕ) ≤ 128 := by decide
    simp only [toss, st, if_pos yes, lawWith_ask, withLedger, keep, L, Option.not_mem_none, false_imp_iff, implies_true, if_true, PMF.pure_bind,
      PMF.bind_map]
    exact (PMF.mem_support_bind_iff ..).2 ⟨a, ha, mem_pure _⟩
  rintro _ d _ ⟨rfl, rfl, R, st, L⟩
  refine .bind (.call (y.1, d, y.2) ((PMF.mem_support_map_iff ..).2 ⟨((y.1, d), y.2),
    (PMF.mem_support_bind_iff ..).2 ⟨y, hy, mem_pure _⟩, rfl⟩) ?_)
  simp only [Option.bind_some, Sum.elim_inr, id, Sum.getLeft?_inl, Option.getD_some]
  generalize hk : (fun j : ℕ => if j = 0 then a.1 else y.1) = κ
  have k₀ : κ 0 = a.1 := hk ▸ if_pos rfl
  have k₁ : κ 1 = y.1 := hk ▸ if_neg one_ne_zero
  refine .bind (.map ((toss_go (r := ((some (.inr r), update (d.state 0).2 1 (.opened {0, 1} κ)),
    (⟨update (fun _ => none) 1 (some {0, 1}), 1, fun _ _ => none⟩, b.coins), y.2)) R hon cap 1 _ ?_).mono ?_))
  · have s₁ : (d.state 0).2 1 = .vowed {0, 1} a.1 := by rw [st]; simp only [update_self]
    simp only [toss, s₁, if_pos k₀, lawWith_ask, withLedger, keep, L, ld, ne_eq, not_true, if_false, show 0 < caps.blocks from one_pos, if_true,
      PMF.pure_bind, rev, PMF.pure_map]
    exact mem_pure _
  rintro _ d _ ⟨rfl, rfl, R, st, L⟩
  simp only [Option.bind_some, Sum.elim_inr, id, Sum.getRight?_inr, Option.getD_some]
  obtain ⟨z', hz⟩ := read κ (fun j => if j = 0 then r else 0) k₀ k₁ (if_pos rfl) (if_neg one_ne_zero)
  refine .bind (.map ((toss_go (r := ((none, update (d.state 0).2 1 .ended), (⟨update (fun _ => none) 1 (some {0, 1}), 1,
    update (fun _ _ => none) 1 (update (fun _ => none) 0 (some v))⟩, b.coins ++ [(1, v)]), z')) R hon cap 1 _ ?_).mono ?_))
  · have s₁ : (d.state 0).2 1 = .opened {0, 1} κ := by rw [st]; simp only [update_self]
    simp only [toss, s₁, lawWith_ask, withLedger, PMF.bind_map]
    refine (PMF.mem_support_bind_iff ..).2 ⟨_, hz, ?_⟩
    simp only [comp_apply, Option.elim_some, lawWith_ask, withLedger, keep, L, PMF.pure_bind, up, hb]
    rw [if_pos ⟨rfl, by simp⟩]
    exact mem_pure _
  rintro _ d z₃ ⟨rfl, -, R, st, L⟩
  refine .map (.call (some (some v), d, z₃) ?_ ⟨rfl, by rw [L]; simp, _, R, T, hm, rfl⟩)
  rw [answer_ideal, if_pos (by simp)]
  refine (PMF.mem_support_map_iff ..).2 ⟨((some v, d.shared), z₃), (PMF.mem_support_pure_iff ..).2 ?_, rfl⟩
  rw [R.shared]; simp [up, hb]

attribute [local irreducible] pick in
theorem can_rest [Path] (zero : Vanishes Path.k) {msg : Bytes} {c : Config (scheme caps)} {B : Board rounds} (F : Fresh B 16)
    (A : At (cmd msg) c 2 [(1, .token ()), (0, .key key0)] held prepT B) :
    Stops.Sure table (rest a₀ key0 0 msg Path.k) c fun _ c' =>
      (∃ k, Told (cmd msg) c'.log 5 [(4, .signature (sig0 k)), (3, .release []), (1, .token ()), (0, .key key0)]) ∧
      (c'.state 0).stored 0 = some ⟨hold0, false, 0, 0⟩ ∧ (c'.state 0).loaded 1 = some ⟨bat, 2, 0, hold0, 0, 0⟩ ∧
      Built c'.log id c'.state (shown c'.shared.2 c'.log.Corrupt msg) 0 ⟨hold0, 0, 4⟩ (req msg) := by
  have z : (0 : Val) .load = 0 ∧ (0 : Val) .dw = 0 ∧ (0 : Val) .W = 0 ∧ (0 : Val) .masked = 0 ∧ (0 : Val) .z = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine .bind ((Stops.sure_name A 1 bat).mono fun _ _ A => .bind ((Stops.sure_round (o := none) (l := []) (m' := bm []) (b' := prep1) (v := 0)
    (one msg) A (.inr ⟨rfl, rfl, rfl⟩) (pair1 _ _) F rfl ?_).mono ?_))
  · simp only [cmd, Machine.step, Machine.start, stored_0, Option.elim]
    refine mem_fetch ?_ ?_ (mem_map batch0 (zero_batch zero) rfl) ?_
    · erw [name1]; rw [prepT, prep0, name0]; simp [Prep.may, Prep.toss, Prep.join, Prep.give, Prep.empty, bad, Task.S]
    · erw [name1]; rw [prepT, prep0, name0]; simp [Prep.toss, Prep.join, Prep.give, Prep.empty]
    · rw [deliver1]; exact mem_of_eq (b₀ ..)
  rintro _ _ ⟨rfl, B, -, F, A⟩
  simp only [z]
  refine .bind ((Stops.sure_vow (one msg) A (pair1 _ _) F rfl rfl (b₁ ..) b₂).mono ?_)
  rintro _ _ ⟨B, p, F, A⟩
  refine .bind ((Stops.sure_go (one msg) A (.inl ⟨rfl, rfl⟩) (mem_of_eq (b₃ _ _ p))).mono fun _ _ ⟨_, A⟩ => ?_)
  refine .bind ((Stops.sure_round (one msg) A (.inr ⟨rfl, rfl, rfl⟩) (pair1 _ _) (j := 25) (B₀ := (Board.act bad 0 (.follow 2) _).2)
    (F.mono (Nat.le_of_ble_eq_true rfl)) rfl (mem_of_eq (o₀ ..))).mono ?_)
  rintro _ _ ⟨rfl, B, ⟨s₁, -⟩, F, A⟩
  simp only [z]
  obtain ⟨v, h⟩ := o₁ (prep1, 0) B msg
  refine .bind ((Stops.sure_round (one msg) A (.inl ⟨rfl, rfl⟩) (pair1 _ _) F rfl (mem_of_eq h)).mono ?_)
  rintro _ _ ⟨rfl, B, ⟨s₂, k₂⟩, F, A⟩
  simp only [Field.of_self]
  refine .bind ((Stops.sure_round (one msg) A (.inl ⟨rfl, rfl⟩) (pair1 _ _) F rfl (mem_of_eq (o₂ ..))).mono ?_)
  rintro _ _ ⟨rfl, B, ⟨s₃, k₃⟩, F, A⟩
  simp only [z]
  refine .bind ((Stops.sure_round (one msg) A (.inl ⟨rfl, rfl⟩) (pair1 _ _) F rfl (mem_of_eq (o₃ ..))).mono ?_)
  rintro _ _ ⟨rfl, B, ⟨s₄, k₄⟩, F, A⟩
  refine .bind ((Stops.sure_plain (noDraw_pickOn _ _ _) _).mono ?_)
  rintro p _ ⟨-, rfl⟩
  simp only [z, modq_zero, smul_zero, scale_zero, show embed 0 = 0 from funext fun _ => by simp [embed], add_zero]
  refine .bind ((Stops.sure_go (one msg) A (.inr ⟨rfl, rfl, rfl⟩) (mem_pure _)).mono fun _ _ ⟨_, A₀⟩ => ?_)
  refine .bind ((Stops.sure_go (n := 4) (o := none) (l := [.signature (sig0 (pick0 0).offset)]) (m' := ((lm.set 3 none).set 4 (Run.gathering key0 msg)).set 4 none)
    (b' := prep1) (B' := B) (one msg) A₀ (.inl ⟨rfl, rfl⟩) (mem_of_eq (by simp only [Machine.step, set_runs]; exact g₁ ..))).mono
    fun _ c ⟨⟨_, w⟩, A⟩ => .pure ⟨⟨(pick0 0).offset, A.told⟩, A.state ▸ stored_0, A.state ▸ loaded_1, 1, a₀, 0, 0, 0, rfl,
      fun y o l σ e s => ?_, fun i hi hon => ?_⟩)
  · rcases List.mem_cons.1 (w ▸ e :) with e | e
    · exact (Event.step.inj e).2.2.1.trans (by rw [add_zero]; rfl)
    · simpa using ((A₀.told.noted ..).1 ⟨y, o, l, e, s⟩).2
  · obtain rfl : i = 0 := (mem_insert.1 hi).resolve_right fun e => hon (A.told.corrupt ▸ mem_singleton.1 e)
    rw [A.state, A.told.corrupt, show c.shared.2 = B from congrArg Prod.snd A.shared]
    exact ⟨_, loaded_1, rfl, rfl, congrArg (·.pub a₀) got_1, 0, Field.v.of v, 0, 0, Stops.shows (pair1 _ _) (k₄ _ _ (k₃ _ _ (k₂ _ _ s₁))), rfl,
      Stops.shows (pair1 _ _) (k₄ _ _ (k₃ _ _ s₂)), by rw [Field.of_self]; exact Stops.shows (pair1 _ _) (k₄ _ _ s₃),
      by rw [Field.of_self]; exact Stops.shows (pair1 _ _) s₄, rfl⟩
theorem mem_notes {O : Type} {R : O → Type} {S : Scheme τ O R} {w : Log S} {i n y} : y ∈ w.notes i n ↔ w.Noted i n y := by
  rw [Log.notes, List.mem_flatMap]
  constructor
  · rintro ⟨_ | _, h, m⟩
    · dsimp only at m; split_ifs at m with e
      · obtain ⟨rfl, rfl⟩ := e; exact ⟨_, _, _, h, m⟩
      · cases m
    · cases m
  · rintro ⟨x, o, n, h, m⟩; exact ⟨_, h, by simpa using m⟩
theorem live_of {c : Config (scheme caps)} {d : Config (Tossed.tossed caps {1})} (R : Tossed.Carried c d) {b p r} (h : (model caps).Live c.log b p r) :
    (capped (Tossed.tossed caps {1}) caps).Live d.log b p r := by
  have e := R.agree
  have clean : c.log.Clean = d.log.Clean := by unfold Log.Clean; rw [e.party, e.corrupt]
  have serves : c.log.Serves = d.log.Serves := by
    unfold Log.Serves Log.Holds Log.Approved Log.Echoed; rw [e.party, e.started, e.noted, e.given]
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  refine ⟨e.corrupt ▸ h₁, e.started ▸ h₂, ?_, ?_, e.protects ⟨rfl, rfl⟩ h₅, e.line ⟨rfl, rfl⟩ h₆⟩
  · unfold Log.Ready at h₃ ⊢; rwa [← clean, ← serves]
  · unfold Model.Fitting at h₄ ⊢; rw [← clean]; exact h₄
theorem signs_on [Path] (zero : Vanishes Path.k) (msg) : 0 < chance built (relay a₀ msg) := chance_pos (g := table) fun _ => by
  obtain ⟨c, A, R⟩ := start_rel (cmd := cmd msg)
  have hb : ∀ x : Move (scheme caps), x.isOracle = false → isCoin x = false → (isCoin x).toNat ≤ 0 := fun _ _ h => by simp [h]
  refine .bind ((carries (calls_keygen hb) (can_keygen (one msg) rfl A) R).mono ?_)
  rintro _ d _ ⟨rfl, K, c, R, rfl, B, F, A⟩
  obtain ⟨r, hr, e, -, A⟩ := can_reply (g := table) (one msg) A (.inr ⟨rfl, rfl, rfl⟩) (mem_join (by rw [stored_0]; rfl))
  rw [serve_call] at hr
  refine .bind ?_
  rw [go, via_map, via_call]
  refine .map ((carry_step R 0 1 _ hr).mono ?_)
  rintro _ d' _ ⟨rfl, rfl, R, K', st⟩
  refine .bind ((toss_path (one msg) A R (by rw [prep0, name0]; rfl) ?_ (K'.1.trans K.1) Path.k).mono ?_)
  · rw [st _ e]
    simp only [cmd, joins, List.mem_singleton, true_and]
    split_ifs with h
    exacts [update_self .., (K.2 0 (fun _ => .inl rfl) 1).resolve_left h]
  rintro _ d z ⟨rfl, ent, c, R, A⟩
  refine .bind ((carries (rest_even ..) (can_rest zero F A).can R).mono ?_)
  rintro _ d' z₂ ⟨-, K, c, R, ⟨k, T⟩, st, ld, tied⟩
  refine .pure ⟨z₂, ?_⟩
  have own (x) : Stops.own (d'.state 0).1 x = 0 := by
    rw [R.state, Stops.own, st]; simp only [Option.elim, modq_zero, smul_zero, scale_zero]; exact funext fun _ => by simp [embed]
  have notes (y) : y ∈ d'.log.notes 0 4 ↔ y = .signature (sig0 k) := by
    rw [mem_notes, ← R.agree.noted, T.noted]; simp
  have clean {x : ℕ} (h : ¬ bad x) : c.log.Clean x := ⟨party.2 trivial, fun q => h (T.corrupt ▸ party.1 q)⟩
  have live : (model caps).Live c.log true ⟨hold0, 0, 4⟩ (req msg) := by
    refine ⟨T.corrupt ▸ by simp [bad], (T.started ..).2 ⟨rfl, Nat.lt_succ_self 4, rfl⟩, ⟨Subset.rfl, le_rfl, fun x hx cl => ?_, .inl rfl⟩,
      bears fun x p => by_contra fun b => p (clean b), protects (still msg) T (by decide) (by simp) _, .first⟩
    obtain rfl : x = 0 := (mem_insert.1 hx).resolve_right fun e => cl.2 (party.2 (T.corrupt ▸ mem_singleton.1 e))
    refine ⟨.inr (party.2 ⟨0, _, .inl ((T.started ..).2 ⟨rfl, by decide, rfl⟩), (T.noted ..).2 ⟨rfl, by simp [request]⟩⟩), fun p => ?_,
      party.2 ⟨3, (T.started ..).2 ⟨rfl, by decide, rfl⟩⟩, nofun⟩
    obtain ⟨n, p⟩ := party.1 p; simpa using ((T.noted ..).1 p).2
  have tied' : Built d'.log .inl (fun i => (d'.state i).1) (shown d'.shared.1.2 d'.log.Corrupt msg) 0 ⟨hold0, 0, 4⟩ (req msg) := by
    obtain ⟨sid, a, pub, W, Z, e, noted, all⟩ := tied
    refine ⟨sid, a, pub, W, Z, e, fun y o l σ h s => ?_, ?_⟩
    · obtain ⟨x, o', m, rfl⟩ := R.back h (.inr (List.ne_nil_of_mem s))
      rw [noted x o' l σ m s]; rfl
    · simp only [R.state, R.shared, ← R.agree.corrupt]; exact all
  exact mem_next _ (mem_lift (PMF.support_nonempty _).some_mem) (mem_next True (mem_next True (mem_next _ (mem_all _ fun y m => by
    obtain rfl := (notes y).1 m; exact mem_lift (mem_of_eq (fixed_verify k))) (mem_holds ⟨True, List.mem_map.2 ⟨_, (notes _).2 rfl, rfl⟩, trivial⟩))
    (mem_holds ⟨live_of R live, trivial⟩)) (mem_holds ⟨trivial, ⟨_, K.1 ▸ ent, _, (R.state 0).symm ▸ ld, rfl⟩, fun x _ => (own x).symm ▸ tied'⟩))
theorem signs {k : kit.Pub} (zero : Vanishes k) : Signs := fun a msg => @signs_on kit ⟨a, k⟩ zero msg
omit kit in
theorem delivers : Delivers := ⟨@signs lines18 _ vanishes18, @signs wide18 _ vanishesWide⟩
end Block.Witness.Tossed
