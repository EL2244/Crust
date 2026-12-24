import Refine.Nunatak.Proof.Keygen.Game.History
import Common.LowBits.Proof.GameAsks
/-! # The heads that a party expects -/
noncomputable section
namespace Refine.Nunatak.Keygen.Game
open Classical Function Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen

variable {B : Hashes}
/-! ## The programs of the heads -/

section Programs
variable {G : FieldQ} {κ : Kem} {A : (x : PCall G κ) → x.Reply}
theorem ev_myDigests (s : PState G κ) (p : Fin 3) : ev A (s.myDigests p) =
    if s.role = firstOf p then (s.got (provesAt p) (s.roles p)).bind digestsIn
    else ((s.got (provesAt p) (s.roles p)).bind madeIn).bind fun m => ev A (s.digestsOf m.1 m.2.1 m.2.2.1 m.2.2.2) := by
  have sent (r j) : ev A (do match ← s.body r j with
      | .digests g => pure g
      | .digestsFinal g _ => pure g
      | _ => failure : PProg G κ (Fin 6 → Str64)) = (s.got r j).bind digestsIn := by
    rw [ev_bind, ev_body]; congr 1; funext b; cases b <;> rfl
  have made (r j) : ev A (do match ← s.body r j with
      | .dealt o lv => s.digestsOf 0 0 (.inl o) lv
      | .signer δ d lv => s.digestsOf 1 δ (.inr d) lv
      | .signerFinal δ d lv _ => s.digestsOf 2 δ (.inr d) lv
      | _ => failure : PProg G κ (Fin 6 → Str64)) =
      ((s.got r j).bind madeIn).bind fun m => ev A (s.digestsOf m.1 m.2.1 m.2.2.1 m.2.2.2) := by
    rw [ev_bind, ev_body, Option.bind_assoc]; congr 1; funext b; cases b <;> rfl
  match p with
  | 0 => exact (ev_ite ..).trans (congrArg₂ _ (sent ..) (made ..))
  | 1 => exact (ev_ite ..).trans (congrArg₂ _ (sent ..) (made ..))
  | 2 => exact (ev_ite ..).trans (congrArg₂ _ (sent ..) (made ..))
theorem ev_pair {x : PProg G κ (Option Str64)} {y : PProg G κ (Option (Fin 6 → Str64))} {hd : Heads} :
    ev A (x >>= fun δ => y >>= fun g => pure (δ, g)) = some hd ↔ ev A x = some hd.1 ∧ ev A y = some hd.2 := by
  obtain ⟨δ, g⟩ := hd
  rw [ev_bind]
  cases ev A x <;> simp only [Option.bind_some, Option.bind_none, ev_bind, reduceCtorEq, false_and]
  cases ev A y <;> simp
theorem final_roles {r : ℕ} {a b : Role} {p : Fin 3} (n : a ≠ b) (e : finalOf r a b = some p) :
    b = firstOf p ∧ a = secondOf p ∨ b = secondOf p ∧ a = firstOf p := by
  unfold finalOf at e
  split_ifs at e with x y z <;> obtain rfl := Option.some.inj e
  · have := x.2; clear x e; revert a b; decide
  · have w := fun h => x ⟨y.1, h⟩; have := y.2; clear y e x; revert a b; decide
  · have := z.2; clear x y z e; revert a b; decide
theorem verifiers (p : Fin 3) : firstOf p ≠ p ∧ secondOf p ≠ p ∧ firstOf p ≠ secondOf p ∧ lacking (PState.secondPair p) = firstOf p := by
  revert p; decide
/-- The other signer reads the digest of the dealing at the head of the first body. -/
theorem ev_delta_other (s : PState G κ) {a : Role} (x : s.role ≠ 0) (y : s.role ≠ a) (z : a ≠ 0) :
    ev A (s.delta a) = (s.got (a.val + 1) (s.roles a)).bind Body.head := by
  have e : (if a = 1 then 2 else 3) = a.val + 1 := by clear y; revert a; decide
  unfold PState.delta
  rw [if_neg (by simp [x, y]), ev_bind, ev_body, e]
  congr 1; funext b
  cases b.head <;> rfl
theorem keep_got (s : PState G κ) (r j b r' j') : (s.keep r j b).got r' j' = if r' = r ∧ j' = j then some b else s.got r' j' := by
  simp only [PState.keep, update_apply]
  split <;> rename_i x <;> simp [x, update_apply]
end Programs
section Pairs
variable {A : (x : PCall field (kem B)) → x.Reply} {hd : Heads}
theorem ev_headsFrom {st : State B} {r j} : ev A (headsFrom st r j) = some hd ↔
    (if st.roles.symm j = 0 then hd.1 = none else ev A (some <$> st.delta (st.roles.symm j)) = some hd.1) ∧
      (finalOf r (st.roles.symm j) st.role).elim (hd.2 = none) fun p => (ev A (st.myDigests p)).map some = some hd.2 := by
  unfold headsFrom
  dsimp only
  split <;> split <;> rename_i e <;> rw [ev_pair, e] <;> simp only [ev_pure, ev_map, Option.some.injEq, Option.elim, eq_comm]
end Pairs
theorem readBody_head {ρ : Roles} {r i j x b δ} (e : readBody ρ r i j x = some b) (h : b.head = some δ) : δ = read64 x := by
  unfold readBody at e
  generalize levelsLength 1 = L at e
  split at e <;> (try split_ifs at e) <;>
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.map_eq_map, Option.map_eq_some_iff,
      Option.some.injEq] at e
  all_goals first
    | (subst e; exact nomatch h)
    | (obtain ⟨_, -, rfl⟩ := e; exact nomatch h)
    | (obtain ⟨_, -, _, -, rfl⟩ := e; first | exact (Option.some.inj h).symm | exact nomatch h)
    | (obtain ⟨_, -, _, -, _, -, rfl⟩ := e; exact (Option.some.inj h).symm)
theorem first_long (ρ : Roles) {a k : Role} (n : a ≠ k) (x : a ≠ 0) (y : k ≠ 0) : 64 ≤ bodyLength ρ (a.val + 1) (ρ a) (ρ k) := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := apart ρ
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : a = 1 ∧ k = 2 ∨ a = 2 ∧ k = 1 := by revert a k; decide
  · show 64 ≤ bodyLength ρ 2 (ρ 1) (ρ 2)
    unfold bodyLength
    generalize levelsLength 1 = L
    simp only [n₃, n₄, if_false, ne_eq, not_true]; omega
  · show 64 ≤ bodyLength ρ 3 (ρ 2) (ρ 1)
    unfold bodyLength
    generalize levelsLength 1 = L
    simp only [n₆, n₄, if_false, if_true]; omega
/-- What the receiver's tag reads before the body is the bytes of the heads that it expects. -/
theorem prefix_eq {H : Hashes} {own : Bytes} {st : State H} {r : ℕ} {j : Party} {x : Bytes} {hd} (hj : j ≠ st.me) (two : 2 ≤ r)
    (len : x.length = bodyLength st.roles r j st.me) (due : 0 < bodyLength st.roles r j st.me)
    (e : run H own (headsFrom (st.keep r j ((readBody st.roles r j st.me x).getD (.rho 0))) r j) = some hd) (b) :
    prefixOf H own st r j x = headBytes H (.body hd b) := by
  obtain ⟨a, rfl⟩ := st.roles.surjective j
  have ak : a ≠ st.role := fun z => hj (by rw [z, PState.role, Equiv.apply_symm_apply])
  generalize hb : (readBody st.roles r (st.roles a) st.me x).getD (.rho 0) = b' at e
  rw [run_eq_ev, ev_headsFrom] at e
  simp only [show (st.keep r (st.roles a) b').roles = st.roles from rfl, show (st.keep r (st.roles a) b').role = st.role from rfl,
    Equiv.symm_apply_apply] at e
  obtain ⟨e₁, e₂⟩ := e
  simp only [prefixOf, headBytes, Equiv.symm_apply_apply, run_eq_ev]
  congr 1
  · split <;> rename_i z
    · rw [if_pos z] at e₁; rw [e₁]; rfl
    rw [if_neg z, ev_map] at e₁
    obtain ⟨δ, e₁, y⟩ := Option.map_eq_some_iff.1 e₁
    rw [← y]
    by_cases k : st.role = 0
    · rw [if_neg (by simp [k]), show ev (answers H own) (st.delta a) = some δ from Eq.trans ?_ e₁]
      unfold PState.delta
      simp only [show (st.keep r (st.roles a) b').role = st.role from rfl, k, true_or, if_true]
      split <;> rfl
    · rw [ev_delta_other (st.keep r (st.roles a) b') k ak.symm z, keep_got] at e₁
      by_cases w : r = a.val + 1
      · rw [if_pos ⟨k, w⟩]
        rw [if_pos ⟨w.symm, rfl⟩, Option.bind_some, ← hb] at e₁
        have hd : δ = read64 x := by
          cases u : readBody st.roles r (st.roles a) st.me x with
          | none => rw [u] at e₁; exact nomatch e₁
          | some b => rw [u] at e₁; exact readBody_head u e₁
        rw [hd, Option.elim_some, str64_read64 (by rw [len, w, me_eq st rfl]; exact first_long _ ak z k)]
      · rw [if_neg fun y => w y.2, ev_delta_other st k ak.symm z]
        rw [if_neg fun y => w y.1.symm] at e₁
        exact congrArg (·.elim [] str64) e₁
  · cases f : finalOf r a st.role with
    | none => rw [f] at e₂; rw [show hd.2 = none from e₂]; rfl
    | some p =>
      rw [f] at e₂
      obtain ⟨g, e₂, y⟩ := Option.map_eq_some_iff.1 e₂
      have n : st.roles p ≠ st.roles a := st.roles.injective.ne (by
        obtain ⟨v₁, v₂, -⟩ := verifiers p
        rcases final_roles ak f with z | z <;> rw [z.2] <;> exact Ne.symm ‹_›)
      rw [ev_myDigests, keep_got, show (st.keep r (st.roles a) b').roles = st.roles from rfl,
        if_neg (c := _ ∧ _) fun w => n w.2] at e₂
      rw [← y, Option.bind_some, ev_myDigests]
      exact congrArg (·.elim [] chainBytes) e₂
section Costs
variable {G : FieldQ} {κ : Kem} {α β : Type}
def isOracle : PCall G κ → Bool
  | .oracle _ => true
  | _ => false
/-- The program draws nothing and calls the oracles at most n times. -/
def Costs (p : PProg G κ α) (n : ℕ) : Prop := NoDraw p.run ∧ p.run.Calls isOracle n
theorem noDraw_bind {Q : Type} {S : Q → Type} {p : Prog Q S α} {f : α → Prog Q S β} (h : NoDraw p) (h' : ∀ a, NoDraw (f a)) :
    NoDraw (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw l k ih => exact h.elim
  | ask x k ih => exact fun v => ih v (h v)
theorem Costs.pure (a : α) (n) : Costs (pure a : PProg G κ α) n := ⟨trivial, trivial⟩
theorem Costs.failure (n) : Costs (failure : PProg G κ α) n := ⟨trivial, trivial⟩
theorem Costs.bind {p : PProg G κ α} {f : α → PProg G κ β} {m n k} (h : Costs p m) (h' : ∀ a, Costs (f a) n) (e : m + n ≤ k := by omega) :
    Costs (p >>= f) k :=
  ⟨noDraw_bind h.1 fun o => by cases o; exacts [trivial, (h' _).1],
    LowBits.calls_mono (LowBits.calls_bind h.2 fun o => by cases o; exacts [trivial, (h' _).2]) e⟩
theorem Costs.map {p : PProg G κ α} (f : α → β) {n} (h : Costs p n) : Costs (f <$> p) n := by
  rw [← bind_pure_comp]; exact h.bind fun _ => .pure _ 0
theorem costs_ask (x : Call G κ) : Costs (ask x) 1 := ⟨fun _ => trivial, le_rfl, fun _ => trivial⟩
variable (s : PState G κ)
theorem costs_values (K) : Costs (s.values K) 0 := ⟨fun _ => trivial, le_rfl, fun _ => trivial⟩
theorem costs_body (r j) : Costs (s.body r j) 0 := by unfold PState.body; split; exacts [.pure _ _, .failure _]
theorem costs_held (K o) : Costs (s.held K o) 1 := (costs_values s K).bind fun _ => costs_ask _
theorem costs_delta (a) : Costs (s.delta a) 1 := by
  have one : Costs s.dealtOne 0 := (costs_values s _).bind fun _ => .pure _ 0
  have dig (K) : Costs (s.digits K) 0 := (costs_values s _).bind fun _ => .pure _ 0
  unfold PState.delta
  split
  · split
    · exact one.bind fun _ => costs_held s _ _
    · split
      · exact Costs.bind (m := 0) ((dig _).bind fun _ => (dig _).bind (k := 0) fun _ => one.bind (k := 0) fun _ => .pure _ 0)
          fun _ => costs_held s _ _
      · refine Costs.bind (m := 0) ((costs_body s _ _).bind (n := 0) fun b => ?_) fun _ => costs_held s _ _
        split; exacts [.pure _ _, .failure _]
  · refine (costs_body s _ _).bind (n := 0) fun b => ?_
    split; exacts [.pure _ _, .failure _]
theorem costs_digestsOf (p δ stmt lv) : Costs (s.digestsOf p δ stmt lv) 7 := by
  have salt : Costs (s.saltOf p δ) 1 := (costs_values s _).bind (n := 1) fun _ => by split; exacts [.pure _ _, costs_ask _]
  exact salt.bind fun _ => (costs_ask _).bind (k := 6) fun _ => (costs_ask _).bind (k := 5) fun _ => (costs_ask _).bind (k := 4)
    fun _ => (costs_ask _).bind (k := 3) fun _ => (costs_ask _).bind (k := 2) fun _ => (costs_ask _).bind (k := 1) fun _ => .pure _ 0
theorem costs_myDigests (p) : Costs (s.myDigests p) 7 := by
  unfold PState.myDigests
  dsimp only
  split <;> split <;> refine (costs_body s _ _).bind (n := 7) fun b => ?_ <;> split <;>
    first | exact .pure _ _ | exact .failure _ | exact costs_digestsOf s _ _ _ _
theorem noDraw_headsFrom (r j) : NoDraw (Engine.Keygen.Wire.headsFrom s r j).run := by
  refine (?_ : Costs _ 8).1
  unfold Engine.Keygen.Wire.headsFrom
  dsimp only
  split
  · refine Costs.bind (m := 0) (n := 7) (.pure _ _) fun _ => ?_
    split
    · exact ((costs_myDigests _ _).map _).bind fun _ => .pure _ 0
    · exact Costs.bind (m := 0) (.pure _ _) fun _ => .pure _ 0
  · refine Costs.bind (m := 1) (n := 7) ((costs_delta _ _).map _) fun _ => ?_
    split
    · exact ((costs_myDigests _ _).map _).bind fun _ => .pure _ 0
    · exact Costs.bind (m := 0) (.pure _ _) fun _ => .pure _ 0
end Costs
theorem headsFrom_eq (s : State B) (r j) : Engine.Keygen.Wire.headsFrom s r j = headsFrom s r j := by
  unfold Engine.Keygen.Wire.headsFrom headsFrom
  dsimp only
  cases finalOf r (s.roles.symm j) s.role <;> rfl

end Refine.Nunatak.Keygen.Game
