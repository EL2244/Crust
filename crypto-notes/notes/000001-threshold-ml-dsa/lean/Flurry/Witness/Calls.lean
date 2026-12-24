import Flurry.Statement.Calls
import Flurry.Witness.Setup
import Flurry.Proof.QuantumRun
import Common.Ladder.Witness.OneOracle
/-! # Controls for the counts of signatures and decapsulations, and for the step to the published problem -/
noncomputable section
open Common
namespace Flurry.Wit
open Classical Finset Function Setup Strong

/-- An output with no vouch and no signature. -/
def blank (G : Setting) : Output G echo 1 := ⟨⟨⟨∅, 0, [], []⟩, ⟨0, 0, 0⟩, [], 0, Nat.zero_le _, Fin.elim0⟩, ∅, fun _ => []⟩
/-- Asks the honest party 0 to sign another string, `n` times. -/
def asks : ℕ → Prog (Move (trio {2}) echo openKem) Move.Reply (Output (trio {2}) echo 1)
  | 0 => .ret (blank _)
  | n + 1 => .ask (.other 0 []) fun _ => asks n
/-- Fixes the list and stops. -/
def lists : Adversary (trio {2}) echo openKem 1 := fun _ => .ask (.list [] (fun _ => ()) fun _ => ()) fun _ => .ret (blank _)
/-- Fixes the list, and lets party 2 join on the ciphertext of the honest party 1 and on another one from the corrupt party 0. -/
def joiner (S : Strings (trio {0}) openKem) : Adversary (trio {0}) echo openKem 1 := fun _ =>
  .ask (.list [] (fun _ => ()) fun _ => ()) fun r =>
    let k (i : Fin 3) : PairKey := ((r.bind fun c => c 1 2).elim 0 (·.1)) + if i = 0 then 1 else 0
    .ask (.join 2 fun i => (k i, S.pair [] (i, 2, k i))) fun _ => .ret (blank _)
/-- **The counts of `FewOwnCalls` bind,** at two of three on the toy schemes. `n + 1` requests cost the forger more than `n` signatures,
so the term `qS` is needed. The list is one move and costs it more than one, so `qS` alone is too small. One Join costs the attacker on
the KEM a decapsulation. -/
def OwnCallsBind : Prop :=
  (∀ S n, Moves (fun _ => asks (n + 1)) (n + 1) 0 0 ∧ ¬ Law.Calls Sum.isRight (toEuf S (fun _ => asks (n + 1)) 0 ()) n) ∧
  (∀ S, Moves lists 1 0 0 ∧ ¬ Law.Calls Sum.isRight (toEuf S lists 0 ()) 1) ∧
  ∀ S ch, Moves (joiner S) 2 0 0 ∧ ¬ Law.Calls Sum.isRight (toKem S (joiner S) (1, 2) ch) 0
/-- Three honest parties on the rows, with one offer, and an adversary that does nothing. -/
abbrev calm : Setting := Rows.setting true 3 2 1 ∅
def idle : Adversary calm echo openKem 0 := fun _ => .ret ⟨⟨⟨∅, 0, [], []⟩, ⟨0, 0, 0⟩, [], 0, Nat.zero_le _, Fin.elim0⟩, ∅, fun _ => []⟩
/-- A solver that hands in a fixed point, at once or after one call of `H` at another point. -/
def never : Rho × Mat → Vec 6 Fq → P World.Target := fun _ _ => .ret (.replicate 64 0, 0, 0)
def once : Rho × Mat → Vec 6 Fq → P World.Target := fun a t => .ask (List.replicate 64 1 ++ w1Encode 0) fun _ => never a t
/-- **Controls for the step to the published problem.** The premises of `AtCaps` can be met at 128 parties and `2^40` offers, with
ML-DSA-65 identity keys of 814 passes that show `t` in full, the toy KEM and a count above `2^127`. (The proof takes an adversary that does nothing, so that
count is slack in `q`.) The price passes `2^-128` at `2^128` calls, so its bound needs the cap. Around an idle adversary the new term is at
most `2^-225` beside the price. This shows only that the term can be small, since that adversary hands in no well-formed point, and no
control runs the step on one. The step calls the published oracle around a solver with no call of
`H`, and more than once around a solver with one. No control shows that the price is needed. -/
def StepBinds : Prop := (¬ AtCaps fun G I _ K _ _ _ n =>
    ¬ (G.N = 128 ∧ G.U = 2 ^ 40 ∧ I = World.rom.mldsa true Stock.key 814 55 ∧ K = openKem ∧ 2 ^ 127 < n)) ∧
  1 / 2 ^ 128 < Ladder.oracleLoss (2 ^ 128) ∧
  (∀ S τ n, published (Strong.toSis (toIdeal S idle) τ) n ≤ 1 / 2 ^ 225 + Ladder.oracleLoss n) ∧
  ∀ A t, ¬ Law.Calls (fun _ => true) (Ladder.toOne never A t) 0 ∧ ¬ Law.Calls (fun _ => true) (Ladder.toOne once A t) 1

/-! ## Proofs -/
section
variable {G : Setting} {Z α : Type} {V : Z → Type} {o : Z → Bool} {hash : Bytes → Prog Z V Out}
  {e : (x : Ext G openKem) → Prog Z V (x.Ans echo)} {out : Many G 1 × Prop × Desk G echo openKem → Prop → Mem G → α}
theorem keeps_left {Z' β : Type} {V' : Z' → Type} (ν : (z : Z') → PMF (V' z)) (p : Prog Z V β) (T) :
    (p.via fun z => call (Sum.inl z)).serve (keeps ν) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem ask_private {Z' β : Type} {V' : Z' → Type} {ν : (z : Z') → PMF (V' z)} {z : Z'} {F : V' z → Prog (Z ⊕ Z') (Two V V') β} {T n}
    (h : Law.Calls o ((Prog.ask (Sum.inr z) F).serve (keeps ν) T) n) : ∃ v T', Law.Calls o ((F v).serve (keeps ν) T') n := by
  change Law.Calls o ((keeps ν (.inr z) T).bind _) n at h
  simp only [keeps] at h
  split at h
  exacts [⟨_, _, h⟩, ⟨_, _, h _ (ν z).support_nonempty.some_mem⟩]
/-- The layer's part of a run, under some table of G. -/
def Left (o : Z → Bool) (H : (x : Call G ⊕ Ext G openKem) → Mem G × Secrets G → Prog (Z ⊕ GIn G) (Two V GIn.Ans) (Below G echo openKem x × Mem G × Secrets G))
    (p : Prog (Call G ⊕ Ext G openKem) (Below G echo openKem) α) (n : ℕ) : Prop :=
  ∃ s T, Law.Calls o ((p.serve H s).serve (keeps GIn.law) T) n
theorem left_run {p n} (h : Law.Calls o (Setup.run hash e p out) n) : ∃ H a, Left o H (p a) n ∧ ∀ x s, H (.inr x) s =
    (·, s) <$> (((e x).via fun z => call (Sum.inl z)) >>= x.hashed fun s h i j => call (Sum.inr (keyAt s h i j))) := by
  have := h default (by simp)
  change Law.Calls o (Prod.fst <$> Prog.serve (keeps _) (Prog.serve _ (p default) _ >>= _) _) n at this
  rw [Law.calls_map, serve_seq] at this
  exact ⟨_, _, ⟨_, _, calls_of_spends (Law.calls_bind.1 this)⟩, fun _ _ => rfl⟩
/-- The hash keeps signatures and ciphertexts. -/
def Kept : (x : Ext G openKem) → x.Ans echo → x.Ans echo → Prop
  | .sign .., r, r' => r' = r | .encaps .., r, r' => r'.1 = r.1 | .decaps .., _, _ => True
theorem peel {H : (x : Call G ⊕ Setup.Ext G openKem) → Mem G × Secrets G → Prog (Z ⊕ GIn G) (Two V GIn.Ans) (Below G echo openKem x × Mem G × Secrets G)}
    (hH : ∀ x s, H (.inr x) s =
      (·, s) <$> (((e x).via fun z => call (Sum.inl z)) >>= x.hashed fun s h i j => call (Sum.inr (keyAt s h i j))))
    {x : Setup.Ext G openKem} {k : _ → Prog _ _ α} {n} (h : Left o H (.ask (.inr x) k) n) (r : x.Ans echo) (c : ℕ)
    (E : ∀ m P, Law.Spends o (e x) m P → c ≤ m ∧ P r (m - c)) : c ≤ n ∧ ∃ r', Kept x r r' ∧ Left o H (k r') (n - c) := by
  obtain ⟨s, T, h⟩ := h
  change Law.Calls o ((H (.inr x) s >>= _).serve _ T) n at h
  rw [hH, bind_map_left, LawfulMonad.bind_assoc, serve_seq, keeps_left] at h
  obtain ⟨l, h⟩ := E _ _ (Law.spends_map.1 (Law.calls_bind.1 h))
  refine ⟨l, ?_⟩
  cases x with
  | sign => exact ⟨r, rfl, s, T, h⟩
  | encaps => obtain ⟨v, T', h⟩ := ask_private h; exact ⟨(r.1, v), rfl, s, T', h⟩
  | decaps => obtain ⟨v, T', h⟩ := ask_private h; exact ⟨v, trivial, s, T', h⟩
end

theorem euf_run (S : Strings (trio {2}) openKem) {𝒜 n} (h : Law.Calls Sum.isRight (toEuf (I := echo) (w := 1) S 𝒜 0 ()) n) :
    ∃ hash e ek own vk out, Law.Calls (R := Two (fun _ : Bytes => Out) fun _ : Bytes => Option Bytes) Sum.isRight
        (Setup.run (α := Bytes × Bytes) hash e (front S False ek own vk 𝒜) out) n ∧
      (∀ u m P, Law.Spends Sum.isRight (e (.sign 0 u)) m P → 1 ≤ m ∧ P none (m - 1)) ∧
      ∀ i j k m P, Law.Spends Sum.isRight (e (.encaps [] i j k)) m P → 0 ≤ m ∧ P (0, 0) (m - 0) := by
  have h := h 0 (by simp)
  dsimp only [Prog.bind] at h
  refine ⟨_, _, _, _, _, _, h, ?_, ?_⟩
  exacts [fun _ _ _ h => ⟨h.1, h.2 none⟩, fun _ _ _ _ _ h => ⟨Nat.zero_le _, h 0 (by simp)⟩]
theorem other_run (S : Strings (trio {2}) openKem) (ek own) (d : Desk (trio {2}) echo openKem) (hd : d.h = none) :
    (host S False ek own (.other 0 [])).run d =
      .ask (.inr (.sign 0 [])) fun r => .ret (some r, { d with signed := (0, []) :: d.signed }) := by
  simp only [host]
  rw [act_run_bind, get_run, pure_bind]; dsimp only
  rw [act_run_bind, test_run, pure_bind, if_pos ⟨by decide, by simp [hd]⟩]; rfl
theorem list_run (S : Strings (trio {2}) openKem) (ek own vk) :
    ∃ k : PairKey × PairKey → Option Bytes → PairKey × PairKey → Option Bytes → _,
    (host (I := echo) S False ek own (.list [] (fun _ => ()) fun _ => ())).run ⟨none, vk, fun _ _ => none, ∅, [], []⟩ =
      .ask (.inr (.encaps [] 0 1 ())) fun c => .ask (.inr (.sign 0 (S.pair [] (0, 1, c.1)))) fun s =>
      .ask (.inr (.encaps [] 0 2 ())) fun c' => .ask (.inr (.sign 0 (S.pair [] (0, 2, c'.1)))) (k c s c') := by
  simp only [host]
  rw [act_run_bind, get_run, pure_bind]; dsimp only
  rw [act_run_bind, test_run, pure_bind, if_pos ⟨rfl, by simp⟩]
  exact ⟨_, rfl⟩
theorem asks_signs (S : Strings (trio {2}) openKem) (n : ℕ) : ¬ Law.Calls Sum.isRight (toEuf S (fun _ => asks (n + 1)) 0 ()) n := by
  intro h
  obtain ⟨hash, e, ek, own, vk, out, h, E, -⟩ := euf_run S h
  obtain ⟨H, a, h, hH⟩ := left_run h
  have go (n) : ∀ (d : Desk (trio {2}) echo openKem) m (f : _ → Prog _ _ (Many (trio {2}) 1 × Prop × Desk (trio {2}) echo openKem)),
      d.h = none → Left Sum.isRight H ((asks n).serve (fun x => (host S False ek own x).run) d >>= f) m → n ≤ m := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro d m f hd h
      rw [asks, Prog.serve, other_run S ek own d hd] at h
      obtain ⟨l, _, -, h⟩ := peel hH h none 1 (E _)
      have := ih _ _ _ (by exact hd) h
      omega
  unfold front at h
  exact absurd (go _ _ _ _ rfl h) (by omega)
theorem lists_signs (S : Strings (trio {2}) openKem) : ¬ Law.Calls Sum.isRight (toEuf S lists 0 ()) 1 := by
  intro h
  obtain ⟨hash, e, ek, own, vk, out, h, E, E'⟩ := euf_run S h
  obtain ⟨H, a, h, hH⟩ := left_run h
  obtain ⟨k, q⟩ := list_run S ek own vk
  unfold front lists at h
  simp only [Prog.serve] at h
  rw [q] at h
  obtain ⟨-, _, -, h⟩ := peel hH h (0, 0) 0 (E' _ _ _)
  obtain ⟨-, _, -, h⟩ := peel hH h none 1 (E _)
  obtain ⟨-, _, -, h⟩ := peel hH h (0, 0) 0 (E' _ _ _)
  exact absurd (peel hH h none 1 (E _)).1 (by decide)

theorem kem_run (S : Strings (trio {0}) openKem) {𝒜 n ch} (h : Law.Calls Sum.isRight (toKem (I := echo) (w := 1) S 𝒜 (1, 2) ch) n) :
    ∃ hash e ek own vk out, Law.Calls (R := Two (fun _ : Bytes => Out) fun _ : PairKey => Option PairKey) Sum.isRight
        (Setup.run (α := Prop) hash e (front S True ek own vk 𝒜) out) n ∧
      (∀ i u m P, Law.Spends Sum.isRight (e (.sign i u)) m P → 0 ≤ m ∧ P (some u) (m - 0)) ∧
      (∀ k m P, Law.Spends Sum.isRight (e (.encaps [] 1 2 k)) m P → 0 ≤ m ∧ P ch.2 (m - 0)) ∧
      ∀ c m P, Law.Spends Sum.isRight (e (.decaps [] 0 2 c)) m P → 1 ≤ m ∧ P 0 (m - 1) := by
  have h := h 0 (by simp)
  dsimp only [Prog.bind] at h
  refine ⟨_, _, _, _, _, _, h, ?_, ?_, ?_⟩
  exacts [fun _ _ _ _ h => ⟨Nat.zero_le _, h⟩, fun _ _ _ h => ⟨Nat.zero_le _, h⟩, fun _ _ _ h => ⟨h.1, h.2 none⟩]
theorem list_run' (S : Strings (trio {0}) openKem) (ek own vk) :
    (host (I := echo) S True ek own (.list [] (fun _ => ()) fun _ => ())).run ⟨none, vk, fun _ _ => none, ∅, [], []⟩ =
      .ask (.inr (.encaps [] 1 2 ())) fun c => .ask (.inr (.sign 1 (S.pair [] (1, 2, c.1)))) fun s =>
        .ret (some fun i j => if i = 1 ∧ j = 2 then some (c.1, s) else none,
          ⟨some [], fun _ => (), fun i j => if i = 1 ∧ j = 2 then some c else none, ∅, [(1, S.pair [] (1, 2, c.1))], []⟩) := by
  simp only [host]
  rw [act_run_bind, get_run, pure_bind]; dsimp only
  rw [act_run_bind, test_run, pure_bind, if_pos ⟨rfl, by simp⟩]
  refine congrArg (Prog.ask _) (funext fun c => congrArg (Prog.ask _) (funext fun s => congrArg Prog.ret ?_))
  refine Prod.ext (congrArg some ?_) ?_
  · funext i j; fin_cases i <;> fin_cases j <;> rfl
  · dsimp only; congr 1; funext i j; fin_cases i <;> fin_cases j <;> rfl
theorem join_run (S : Strings (trio {0}) openKem) (ek own) (d : Desk (trio {0}) echo openKem) (k : Fin 3 → PairKey) (u)
    (h1 : d.h = some []) (h2 : d.joined = ∅) (h3 : d.sent 1 2 = some (k 1, u)) (h4 : k 0 ≠ k 1) : ∃ f,
    (host S True ek own (.join 2 fun i => (k i, S.pair [] (i, 2, k i)))).run d = .ask (.inr (.decaps [] 0 2 (k 0))) f := by
  have a : (2 : Fin 3) ∉ ({0} : Finset (Fin 3)) ∧ 2 ∉ d.joined ∧ Set.InjOn k {i | i < 2} :=
    ⟨by decide, by simp [h2], fun i hi j hj e => by fin_cases i <;> fin_cases j <;> simp_all⟩
  have b : True → ∀ i < (2 : Fin 3), i ∉ ({0} : Finset (Fin 3)) → (d.sent i 2).map (·.1) = some (k i) := fun _ i hi hc => by
    fin_cases i <;> simp_all
  simp only [host]
  rw [act_run_bind, get_run, pure_bind]; dsimp only
  rw [h1, act_run_bind]; change ∃ f, (pure _ >>= _ : Prog _ _ _) = _; rw [pure_bind]; dsimp only
  rw [act_run_bind, test_run, pure_bind, if_pos a]; dsimp only
  have p (i m) (d : Desk (trio {0}) echo openKem) : (passes i m m).run d = pure (some (), { d with passed := (i, m, m) :: d.passed }) := by
    rw [passes, act_run_bind, get_run, pure_bind]; dsimp only
    rw [act_run_bind]; change (pure _ >>= _ : Prog _ _ _) = _; rw [pure_bind]; dsimp only
    rw [act_run_bind, test_run, pure_bind, if_pos rfl]; rfl
  rw [act_run_bind, each_succ_run, act_run_bind, if_pos (by decide), p, pure_bind]; dsimp only
  rw [act_run_bind, each_succ_run, act_run_bind, if_pos (by decide), p, pure_bind]; dsimp only
  change ∃ f, (pure _ >>= _ : Prog _ _ _) = _; rw [pure_bind]; dsimp only
  rw [act_run_bind, test_run, pure_bind, if_pos b]
  exact ⟨_, rfl⟩
theorem joiner_decaps (S : Strings (trio {0}) openKem) (ch) : ¬ Law.Calls Sum.isRight (toKem S (joiner S) (1, 2) ch) 0 := by
  intro h
  obtain ⟨hash, e, ek, own, vk, out, h, E, E', E''⟩ := kem_run S h
  obtain ⟨H, a, h, hH⟩ := left_run h
  unfold front joiner at h
  simp only [Prog.serve] at h
  rw [list_run'] at h
  obtain ⟨-, c, -, h⟩ := peel hH h _ 0 (E' _)
  obtain ⟨-, _, rfl, h⟩ := peel hH h _ 0 (E _ _)
  obtain ⟨f, q⟩ := join_run S ek own ⟨some [], fun _ => (), fun i j => if i = 1 ∧ j = 2 then some c else none, ∅,
    [(1, S.pair [] (1, 2, c.1))], []⟩ (fun i => c.1 + if i = 0 then 1 else 0) c.2 rfl rfl (by simp) (by
      simp; exact fun e => absurd (congrFun e 0) (by decide))
  change Left _ H (Prog.bind (OptionT.run (host S True ek own (.join 2 _)) _) _ >>= _) _ at h
  erw [q] at h
  exact absurd (peel hH h _ 1 (E'' _)).1 (by decide)
theorem ownCallsBind : OwnCallsBind := by
  have a (n) : (asks n).Calls (!·.isHash) n ∧ ∀ c : Move (trio {2}) echo openKem → Bool, c (.other 0 []) = false → (asks n).Calls c 0 := by
    induction n with
    | zero => exact ⟨trivial, fun _ _ => trivial⟩
    | succ n ih => exact ⟨⟨Nat.le_add_left .., fun _ => ih.1⟩, fun c e => ⟨by simp [e], fun _ => by simpa using ih.2 c e⟩⟩
  exact ⟨fun S n => ⟨fun _ => ⟨(a _).1, (a _).2 _ rfl, (a _).2 _ rfl⟩, asks_signs S n⟩,
    fun S => ⟨fun _ => ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩, lists_signs S⟩,
    fun S ch => ⟨fun _ => ⟨⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
      le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, joiner_decaps S ch⟩⟩
theorem merged_free {x : Bytes} (h : x.length ≠ 832) (T) {β} (k : _ → Ladder.One β) (hk : ∀ r, (k r).Calls (fun _ => true) 0) :
    ((Ladder.merged x T).bind k).Calls (fun _ => true) 0 := by
  have e : Ladder.parse x = none := by
    cases e : Ladder.parse x with
    | none => rfl
    | some y => exact absurd (Ladder.parse_len e) h
  unfold Ladder.merged
  split
  · exact hk _
  · rw [e]; exact fun _ => hk _
theorem idle_small {β : Type} (p : PMF β) :
    Ladder.stmsisPublished (Ladder.toOne fun _ _ => .draw p fun _ => .ret ([], 0, 0)) ≤ 1 / 2 ^ 225 := by
  refine Ladder.guessing _ _ _ _ (by positivity) (fun c => ?_) fun A t rho b => ?_
  · rw [Ladder.uniformBall_eq, PMF.uniformOfFinset_apply]
    have := Ladder.uniform_ball.2.1
    split_ifs
    · rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.inv_le_inv]
      have e : ENNReal.ofReal (2 ^ 225) = ((2 ^ 225 : ℕ) : ENNReal) := by rw [← ENNReal.ofReal_natCast]; norm_num
      rw [e]; exact_mod_cast this
    · exact zero_le
  · have assoc {α β γ : Type} (p : Ladder.One α) (f : α → Ladder.One β) (g : β → Ladder.One γ) :
        (p.bind f).bind g = p.bind fun a => (f a).bind g := LawfulMonad.bind_assoc p f g
    change Prog.Calls _ (Prog.bind (Prog.bind (Ladder.merged ([] ++ w1Encode 0) _) _) _) 0
    rw [assoc]
    refine merged_free (by simp [Ladder.w1Encode_len]) _ _ fun r => ?_
    change Prog.Calls _ (Prog.bind (Prog.bind (Ladder.merged (take 48 r.1) _) _) _) 0
    rw [assoc]
    exact merged_free (by simp [Ladder.take_len]) _ _ fun _ => trivial
theorem once_twice (A t) : ¬ Law.Calls (fun _ => true) (Ladder.toOne once A t) 1 := fun h => by
  have h := h 0 (by simp) 0 (by simp)
  change Law.Calls _ (Prog.bind (Prog.bind (match Ladder.parse (List.replicate 64 1 ++ w1Encode 0) with
    | none => _ | some (mu, w1) => _) _) _) _ at h
  rw [Ladder.parse_append (by simp)] at h
  obtain ⟨o, ho⟩ := (given (unif Out) (sampleInBall · = (0 : Fin 256 → ℤ))).support_nonempty
  have h := h.2 0 o ho
  have n1 : List.replicate 64 (0 : Fin 256) ++ w1Encode 0 ≠ List.replicate 64 1 ++ w1Encode 0 := by
    intro e; have := List.append_cancel_right e; simp at this
  have n2 : List.replicate 64 (0 : Fin 256) ++ w1Encode 0 ≠ take 48 (0 : Out) := by
    intro e; have := congrArg List.length e; simp [Ladder.w1Encode_len, Ladder.take_len] at this
  change Law.Calls _ (Prog.bind (Prog.bind (Ladder.merged (List.replicate 64 0 ++ w1Encode 0) _) _) _) _ at h
  unfold Ladder.merged at h
  simp only [update_of_ne n1, update_of_ne n2] at h
  have h := h 0 (by simp)
  change Law.Calls _ (Prog.bind (Prog.bind (match Ladder.parse (List.replicate 64 0 ++ w1Encode 0) with
    | none => _ | some (mu, w1) => _) _) _) _ at h
  rw [Ladder.parse_append (by simp)] at h
  exact absurd h.1 (by decide)
set_option exponentiation.threshold 400 in
theorem stepBinds : StepBinds := by
  refine ⟨fun h => ?_, by unfold Ladder.oracleLoss; norm_num,
    fun S τ n => add_le_add (idle_small (unif Rho)) le_rfl, fun A t => ⟨fun h => ?_, once_twice A t⟩⟩
  · obtain ⟨S, ap⟩ := stringsExist (Rows.setting true 128 86 (2 ^ 40) ∅) openKem inferInstance
    let s : Sig := ⟨take 48 0, 0, fun _ => false⟩
    let _ : Inhabited (World.rom.mldsa true Stock.key 814 55).Sig := ⟨s⟩
    exact h 128 86 (2 ^ 40) ∅ (by simp) (by norm_num) le_rfl (World.rom.mldsa true Stock.key 814 55) openKem S _ ap
      (stockBounded true 814) 1 (2 ^ 127) (2 ^ 64) (2 ^ 64) (2 ^ 63)
      (fun _ => .ret ⟨⟨⟨∅, 0, [], []⟩, ⟨0, 0, 0⟩, [], 0, Nat.zero_le _, Fin.elim0⟩, ∅, fun _ => s⟩)
      (fun _ => ⟨trivial, trivial, trivial⟩) (fun _ => trivial) (by norm_num [mine, Rows.setting]) le_rfl le_rfl (by norm_num)
      ⟨rfl, rfl, rfl, rfl, by norm_num⟩
  · have h := h 0 (by simp) 0 (by simp)
    change Law.Calls _ (Prog.bind (Prog.bind (match Ladder.parse (List.replicate 64 0 ++ w1Encode 0) with
      | none => _ | some (mu, w1) => _) _) _) _ at h
    rw [Ladder.parse_append (by simp)] at h
    exact absurd h.1 (by decide)
end Flurry.Wit
