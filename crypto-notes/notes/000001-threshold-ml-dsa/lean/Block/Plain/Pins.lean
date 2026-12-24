import Block.Plain.Main
import Block.Joined.Witness.Path
/-! # What the wins on the engine count

Two honest parties hold the key at `T = 2`. Each relay runs key generation and a block on the engine as that of `Joined/Witness/Path` does, and
hands in a bet on a fixed signature only if no move was refused and no sum was missing. The first runs the four rounds of a request on one message and bets on another. The
second has party 0 alone take a request, and bets on the message of this request. Both win, so neither win asks that no request was answered, or
that no honest party took part. The chances are shown to be positive along one path, on which the key, the matrix and the nonce are 0. -/
noncomputable section
namespace Block.Plain.Pins
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Block.Joined Block.Joined.Path
open IdealSigner (Oracle)
open MoulinTracked.Signer (row)
open Block.Witness (caps Relay table com level sig0 mem_pure mem_then mem_true mem_of_eq party)
set_option linter.unusedSectionVars false
variable [Params]

/-- The load of the block, and then a request that party 0 alone gets. It says whether this party noted its release. -/
def alone (key : Key) (k : kit.Pub) (a : MoulinTracked.Signer.Slot) (msg : Bytes) : Relay Prop := do
  let t := Task.batch 0 ⟨key, com⟩ {0, 1} k
  let (_, _, d) ← round 4 (.inl (.other (.batch 2 0 {0, 1} k))) ⟨2, t, none, []⟩
  let y := In.loaded (d .load) (d .dw)
  vow 4 y ⟨2, t, none, [y]⟩; both 4 (.inr .go)
  (fun r => ∃ y ∈ r, .release [] ∈ y.2) <$> call (Move.step (S := scheme caps) 0 5 (.inl (.sign (request key msg a))))
/-- Key generation, a block, the rounds `p`, and the bet on `msg` if they say so. -/
def forger (p : Key → kit.Pub × Vec 5 Fp × Vec 6 Fp → Relay Prop) (msg : Bytes) : Player (Forgery τ) :=
  (·.getD ⟨⟨default, 0, ∅, 0⟩, msg, [], 0, fun _ => false⟩) <$> OptionT.run do
    let key ← opening
    let y ← batched 2 loaded ⟨2, key, 0, 0⟩ (0 : Tn)
    if ← later (p key y) then later (bet key msg) else failure
def Wins (A : Player (Forgery τ)) : Prop :=
  0 < joined caps (Z := pair) (C := ∅) (R := 2) 4 (fun _ => A) ∧ 0 < Joined.forgery caps (Z := pair) (C := ∅) (R := 2) 4 fun _ => A
def Both : Prop := ∀ msg, (∀ other ≠ msg, Wins (forger (fun key y => (fun _ => True) <$> sign key y.1 (0 : Tn) y.2 msg) other)) ∧
  Wins (forger (fun key y => alone key y.1 (0 : Tn) msg) msg)
omit [Params] in
/-- **Four rounds on one message leave the others open, and one signer of two does not close a message**, at both parameter sets. -/
def Counts : Prop := @Both .small ∧ @Both .large
omit [Params] in
/-- **The first relay meets the premises of the bounds**, with four calls of the oracles and 512 other moves. -/
def Meets : Prop := ∀ [Params] msg other, let A : Attacker caps pair ∅ 2 := fun _ => forger (fun key y => (fun _ => True) <$> sign key y.1 (0 : Tn) y.2 msg) other
  pair.Ok ∅ ∧ caps.names = 1 ∧ (∀ i, Law.Calls (isOracle caps) (A i) 4) ∧ Common.Sends (isOracle caps) A 512

variable {f g : ℕ → Fetched} {x : Keying} {X : Batch} {k : kit.Pub} {a : MoulinTracked.Signer.Slot} {msg : Bytes}
theorem can_alone (K : Keyed f x) (T : Tried a g X) {live : Lives} (hl : live 2 a) {c : Config (scheme caps)} {b : Prep} {N B notes}
    (hn : b.named 2 = some (bat x k, N)) (hd : b.drawn 2 = some g) (hf : ∀ i, (i, 2, false) ∉ b.fetched) (F : Fresh B 16)
    (A : At (cmd x k a msg) c joinedRuns notes (two (held f x 0) (held f x 1)) b B) :
    Can live (alone (keyOn x) k a msg) c fun r c' => r ∧
      Told (cmd x k a msg) c'.log ((0, 5) :: (1, 4) :: (0, 4) :: joinedRuns) ((0, 5, .release []) :: notes) := by
  let ρ := row
  refine (two_round (a := none) (j := 32) (one msg) A (F.mono (by norm_num)) nofun
    (fun B _ => b₀ (N := N) 0 b (by simp [Prep.may, hn, hf, clean, Task.S]) hd B)
    (fun B _ => b₀ (N := N) (g := g) 1 _ (by simp [Prep.may, Prep.give, hn, hf, clean, Task.S]) (by simp [Prep.give]) B) (pair1 _ _) rfl
    (fun t e => by cases e; exact ⟨rfl, by decide, by decide⟩) fun _ => trivial).then ?_
  rintro _ c ⟨rfl, B, F, A⟩
  rw [bump_two] at A
  rw [first_0, first_1, (K.wide 0 (by omega)).2, (K.wide 1 le_rfl).2]
  generalize e : (g 0).batch.first _ _ + (g 1).batch.first _ _ = d
  have hD : d .load = x.M - X.M := by
    simp only [← e, BatchShare.first, Pi.add_apply, Field.of_self, Field.of_ne (show Field.load ≠ .dw by decide), add_zero]
    rw [← add_sub_add_comm, ← add_smul, weights, one_smul, T.load]
  dsimp only
  generalize d .load = D at hD
  generalize d .dw = dw
  refine (two_vow (one msg) A F (b₁ D dw 0 _) (b₁ D dw 1 _) (b₂ _) (b₂ _) (pair1 _ _) rfl rfl (by
    rw [← BatchShare.check_add, BatchShare.check, Prod.snd_add, Prod.fst_add, T.rows]
    refine (Batch.check_total X ρ D).trans (sum_eq_zero fun j _ => ?_)
    simp [keyError, hD, K.key, K.tag])).then ?_
  rintro _ c ⟨B, p, F, A⟩
  refine (two_both (one msg) A F p (b₃ D dw (.inl rfl) _) (b₃ D dw (.inr rfl) _)).then ?_
  rintro _ c ⟨B, F, A⟩
  obtain ⟨l, h⟩ := o₀ (f := f) (g := g) (x := x) (k := k) (a := a) D dw msg 0 ((b.give 0 2 false g).give 1 2 false g) B
  rw [← two_zero (lm D dw k f g x 0) (lm D dw k f g x 1)] at h
  exact .map ((can_reply (i := 0) (n := 5) (o := none) (x := .inl (.sign (request (keyOn x) msg a))) (one msg) A (fun t e => by cases e; exact ⟨rfl, by decide⟩) hl h).mono
    fun _ _ ⟨e, A, _⟩ => ⟨⟨_, e, List.mem_singleton_self _⟩, A.told⟩)
theorem wins (hA : Accepts row (2 ^ 41) 0) {p other} (hp : ∀ key y, Bare (p key y))
    (h : ∀ {f G x X live c b N B}, Keyed f x → Tried (0 : Tn) G X → live 2 (0 : Tn) → b.named 2 = some (bat x level, N) → b.drawn 2 = some G →
      (∀ i, (i, 2, false) ∉ b.fetched) → Fresh B 16 → At (cmd x level (0 : Tn) msg) c joinedRuns (tokens (keyOn x)) (two (held f x 0) (held f x 1)) b B →
      Can live (p (keyOn x) (level, (G 0).pub (0 : Tn))) c fun r c' => r ∧ ∃ k n, Told (cmd x level (0 : Tn) msg) c'.log k n ∧ (0, 0) ∈ k ∧
        (0, 0, .key (keyOn x)) ∈ n ∧ Unsigned c'.log c'.log.Answered other) : Wins (forger p other) := by
  have main {win : Goal (scheme caps) (Forgery τ)} (hw : ∀ x (c : Config (scheme caps)) k n, Told (cmd x level (0 : Tn) msg) c.log k n → (0, 0) ∈ k →
      (0, 0, .key (keyOn x)) ∈ n → Unsigned c.log c.log.Answered other → True ∈ (fixed table (win ⟨hold x, other, sig0 0⟩ c)).support) :
      0 < Path.played caps pair ∅ 2 win 4 fun _ => forger p other := chance_pos (.map (leads_opening.goes fun _ _ o => by
    obtain ⟨x, rfl, f, G, X, B, K, Tr, F, go⟩ := leads_loaded hA msg o
    refine Leads.goes go ?_
    rintro _ ⟨m, w, ⟨g, live⟩, coins⟩ ⟨rfl, lv, b, b₁, b₂, b₃, A⟩
    refine Leads.goes ((h K Tr lv b₁ b₂ b₃ F A).leads (hp ..) m w coins) ?_
    rintro r _ ⟨c, ⟨yes, k, n, T, h₁, h₂, h₃⟩, rfl⟩
    rw [if_pos yes]
    refine (Can.leads (live := live) (g := c) (P := fun a c => True ∈ (fixed table (win a c)).support) ((can_oracle _).then (by
      rintro _ _ ⟨rfl, rfl⟩
      refine (can_plain (p := digest (fun y => call (Oracle.hash y)) _ _) (fun _ _ => trivial) _).then ?_; rintro _ _ ⟨-, rfl⟩
      refine (can_oracle _).then ?_; rintro _ c ⟨rfl, rfl⟩
      exact .pure (hw x _ k n T h₁ h₂ h₃))) (bare_bet _ other) m w coins).mono fun _ _ ⟨_, e, _, h, e'⟩ => e ▸ e' ▸ h))
  refine ⟨main (win := early _) fun x c k n T h₁ h₂ h₃ => mem_then True (mem_of_eq (fixed_verify _ 0))
    (mem_true ⟨trivial, (protects T h₁ h₂ true).1, h₃⟩), main (win := (model caps).unanswered 4) fun x c k n T h₁ h₂ h₃ =>
    mem_then True (mem_then True (mem_of_eq (fixed_verify _ 0)) (mem_true ⟨trivial, protects T h₁ h₂ _⟩)) (mem_true ⟨trivial, ?_⟩)⟩
  rintro h l ⟨r, e, en, all, -⟩
  obtain rfl := line T l
  obtain ⟨j, m, -, d⟩ := h₃ r e.2 (by_contra fun no => not_le.2 (bears fun y p => p.elim (fun q => no ⟨y, q⟩) (· (honest T _ _))).1 en)
  exact d (all j m (honest T _ _))
theorem answered {w : Log (scheme caps)} {k n j r} (T : Told (cmd x level a msg) w k n) (h : w.Answered j r) :
    r = request (keyOn x) msg a ∧ ∃ run y, (j, run, Note.release (τ := τ) y) ∈ n := by
  obtain ⟨y, p⟩ := h
  obtain ⟨run, s, q⟩ := party.1 p
  refine ⟨?_, run, y, (T.noted ..).1 q⟩
  have := ((T.started ..).1 s).2
  rcases run with _ | _ | _ | _ | _ | _ | _ | run <;> cases this
  rfl
theorem both (hA : Accepts row (2 ^ 41) 0) : Both := fun msg => by
  refine ⟨fun other ne => wins (msg := msg) hA (fun _ _ => .map (bare_sign ..)) fun K Tr lv b₁ b₂ b₃ F A =>
    .map ((can_sign msg K Tr lv b₁ b₂ b₃ F A (by simp)).mono fun _ _ ⟨⟨_, T⟩, _⟩ => ⟨trivial, _, _, T, by simp, by simp, fun r e ⟨_, d⟩ => ?_⟩),
    wins hA (fun _ _ => .bind (bare_round ..) fun _ => .bind (bare_vow ..) fun _ => .bind (bare_both ..) fun _ => .map (.call_zero rfl 0))
      fun K Tr lv b₁ b₂ b₃ F A => (can_alone K Tr lv b₁ b₂ b₃ F A).mono fun _ _ ⟨yes, T⟩ => ⟨yes, _, _, T, by simp, by simp, fun r e ⟨_, d⟩ => ?_⟩⟩
  · rw [(answered T d).1] at e; exact (ne e.symm).elim
  · rw [(answered T d).1]
    exact ⟨1, by simp [request], T.corrupt ▸ id, fun q => by simpa using (answered T q).2⟩
omit [Params] in
theorem counts : Counts := ⟨@both .small (@Path.admitted .small).1, @both .large (@Path.admitted .small).2⟩
section
open MoulinUnaided.Joined (Cnt via_calls)
variable {c : Play caps pair ∅ 2 → Bool} {u v : ℕ} (hu : ∀ z, (c (.base (.inl (.oracle z)))).toNat ≤ u) (hv : ∀ y, ¬ isOracle caps y → (c y).toNat ≤ v)
include hv
theorem session_calls (o t w) : Law.Calls c (Path.session o t w) (v * 100) := by
  have each {β γ : Type} {q : γ → MoulinBlock.Engine.Witness.Relay (face caps pair ∅ 2) β} {n} (h : ∀ x, Cnt c (q x) n) (l : List γ) : Cnt c (l.mapM q) (n * l.length) := by
    induction l with
    | nil => trivial
    | cons x l ih => rw [List.mapM_cons]; exact Law.calls_mono ((h x).bind fun _ => ih.bind (m := 0) fun _ => trivial) (by simp only [List.length_cons]; nlinarith)
  have roll {β : Type} (d) {q : ℕ → _ → MoulinBlock.Engine.Witness.Relay (face caps pair ∅ 2) β} (h : ∀ c' j, Cnt c (q c' j) v) :
      Cnt c (MoulinBlock.Engine.Witness.roll (t.old.sort (· ≤ ·) ++ (t.new \ t.old).sort (· ≤ ·)) d q) (v * 4) := by
    refine .map _ (Law.calls_mono (each (fun x => h _ _) _) (Nat.mul_le_mul_left v ?_))
    rw [List.length_zipIdx, List.length_append, length_sort, length_sort]
    exact add_le_add (card_le_univ _ : _ ≤ 2) (card_le_univ _ : _ ≤ 2)
  have fold {β : Type} {q : β → ℕ → MoulinBlock.Engine.Witness.Relay (face caps pair ∅ 2) β} (h : ∀ r x, Cnt c (q r x) (v * 4)) (l : List ℕ) (r) : Cnt c (l.foldlM q r) (v * 4 * l.length) := by
    induction l generalizing r with
    | nil => trivial
    | cons x l ih => rw [List.foldlM_cons]; exact Law.calls_mono ((h r x).bind ih) (by simp only [List.length_cons]; nlinarith)
  refine Hop.calls_le (n := v * 4 + v * 4 * 21) (m := v) (Cnt.bind (roll _ fun _ _ => .call (hv _ nofun)) fun first => Law.calls_mono
    (fold (fun _ _ => ?_) _ first) (Nat.mul_le_mul_left _ ?_)) (fun _ => ⟨hv _ nofun, fun _ => trivial⟩) (by omega)
  · exact roll _ fun _ _ => .call (hv _ nofun)
  · rw [List.length_range]; cases Layout.kindOf t <;> decide
include hu
theorem forger_calls (msg other) : Law.Calls c (forger (fun key y => (fun _ => True) <$> sign key y.1 (0 : Tn) y.2 msg) other) (4 * u + 512 * v) := by
  let e (x : Move (scheme caps)) := c (.base (.inl x))
  have b {α β : Type} {p : OptionT Player α} {f : α → OptionT Player β} {n m} (h : Law.Calls c p.run n) (h' : ∀ a, Law.Calls c (f a).run m) :
      Law.Calls c (p >>= f).run (n + m) := Hop.calls_le h (fun r => by cases r; exacts [trivial, h' _]) le_rfl
  have l {α : Type} {p : Relay α} {n} (h : p.Calls e n) : Law.Calls c (later p).run n := by
    have st : (Block.Witness.Stops.stopping p).Calls e n := by
      induction p generalizing n with
      | ret a => trivial
      | draw d k ih => exact fun b => ih b (h b)
      | ask x k ih => exact ⟨h.1, fun r => .ite trivial (ih r (h.2 r))⟩
    exact via_calls (fun x => by cases x <;> exact ⟨le_rfl, fun _ => trivial⟩) st.law
  have s {α β : Type} {p : Relay α} {f : α → Relay β} {n m} (h : p.Calls e n) (h' : ∀ a, (f a).Calls e m) : (p >>= f).Calls e (n + m) := h.bind h'
  have g (i n x) : (go i n x).Calls e v := ⟨hv (.base (.inl (.step i n x))) nofun, fun _ => trivial⟩
  have k (y) : (Block.Witness.look y).Calls e v := (Prog.Calls.call _).mono (hv _ nofun)
  have o (z) : (Block.Witness.oracle z).Calls e u := (Prog.Calls.call _).mono (hu z)
  have r (n x p) : (Path.round n x p).Calls e (v + (v + (v + 0))) := s (g ..) fun _ => s (g ..) fun _ => s (k _) fun _ => trivial
  have w (n x p) : (vow n x p).Calls e (v + (v + (v + (v + (v + (v + 0)))))) :=
    s (g ..) fun _ => s (g ..) fun _ => s (k _) fun _ => s (k _) fun _ => s (g ..) fun _ => s (g ..) fun _ => trivial
  have t (n x) : (Path.both n x).Calls e (v + (v + 0)) := s (g ..) fun _ => s (g ..) fun _ => trivial
  refine Law.calls_map.2 (Law.calls_mono (b (b (session_calls hv ..) fun _ => l (s (r ..) fun _ => s (r ..) fun _ => s (w ..) fun _ => s (r ..) fun _ =>
    s (w ..) fun _ => s (m := 0) (t ..) fun _ => trivial)) fun _ => b (b (session_calls hv ..) fun _ => b (n := v) ⟨hv _ nofun, fun _ => trivial⟩ fun _ =>
      b (n := v) ⟨hv _ nofun, fun _ => trivial⟩ fun _ => b (n := 0) (m := 0) trivial fun _ => trivial) fun _ =>
    b (m := u + (u + u + (u + 0))) (l (Prog.Calls.map (s (r ..) fun _ => s (w ..) fun _ => s (t ..) fun _ => s (r ..) fun _ => s (r ..) fun _ => s (r ..) fun _ =>
      s (r ..) fun _ => s (g ..) fun _ => s (m := 0) (g ..) fun _ => trivial))) fun _ => ?_) (by omega))
  split_ifs
  exacts [l (s (o _) fun _ => s (m := u + 0) (s (o _) fun _ => ⟨hu _, fun _ => trivial⟩) fun _ => s (o _) fun _ => trivial), trivial]
end
omit [Params] in
theorem meets : Meets := fun msg other => ⟨pair_ok, rfl, fun _ => forger_calls (u := 1) (v := 0) (fun _ => le_rfl) (fun y h => by simp [h]) msg other,
  fun _ => forger_calls (u := 0) (v := 1) (fun _ => le_rfl) (fun _ _ => Bool.toNat_le _) msg other⟩
end Block.Plain.Pins
