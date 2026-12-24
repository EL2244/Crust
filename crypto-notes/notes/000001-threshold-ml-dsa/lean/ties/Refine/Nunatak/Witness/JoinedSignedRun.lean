import Refine.Nunatak.Statement.JoinedSigned
import Refine.Nunatak.Witness.JoinedBound
import Nunatak.Engine.Keygen.Proof.Signed.Core
/-! # Honest runs with signed replies -/
noncomputable section
namespace Refine.Nunatak.Keygen.Witness
open Classical Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen Function Game
open Wire (world)
open Honest (replyOf)

variable {B : Hashes} {C : Linked.Outside B} {T : Game.Tables B} {c : Party} {ρ : Roles} {keys : Linked.Identity}
  {fresh : Party → Str32} {coins : Party → Party → (kem B).Coins} {n : Str32} {cs : Party → (kem B).Coins}
  (A : Honest.Agree (all C.toOutside T c coins n cs) seeds)
  (U : ∀ p i, ¬ KeyRefused (all C.toOutside T c coins n cs) (seeds p) i p (helloBytes _ (hellos C T c fresh coins n cs i)))
  {Q σ : Type} {R : Q → Type} (g : (q : Q) → σ → world.Prog (R q × σ)) (ask : (z : Call field (kem B)) → Prog Q R z.Reply)
  (O : ∀ z s, (ask z).serve g s = pure (T z, s)) (send : ℕ → Party → Bytes → Bytes → Prog Q R (Option Bytes))
  (Good : (Party → ℕ) → σ → Prop) (top : ℕ) (ten : top ≤ 10)
  (S : ∀ sg s i, i ≠ c → Good sg s → sg i < top → sg (third i c) = sg i + (if i = c + 1 then 0 else 1) →
    Leaves (fun r => ∃ o, r.1 = some o ∧ Good (update sg i (sg i + 1)) r.2 ∧
      (sg i < 9 → o = shown C T c ρ keys fresh coins n cs (sg i) i) ∧ (sg i = 1 → (runDigest C T c ρ keys fresh coins n cs).length = 64))
    ((send (sg i) i (Honest.inputOf (wires C.toOutside T c ρ fresh coins n cs) (sg i) i)
      (before C T c ρ keys fresh coins n cs (sg i))).serve g s))
include A U O S ten in
/-- bears_run, for a host that may draw. -/
theorem bears_leaves (k : ℕ) : ∀ r, r + k ≤ top → ∀ sg s (st : State B), Good sg s → (∀ i ≠ c, sg i = r) →
    Stage C.toOutside T c ρ fresh coins n cs r c st → Fit st → ∀ ins last,
    (r ≤ 9 → ins = .ofFn (Honest.inputOf (wires C.toOutside T c ρ fresh coins n cs) r) ∧ last = before C T c ρ keys fresh coins n cs r) →
    Leaves (fun y => ∃ sg', Good sg' y.2 ∧ (∀ i ≠ c, sg' i = r + k) ∧ (r + k ≤ 9 → y.1 = before C T c ρ keys fresh coins n cs (r + k)))
      ((bears send (thinks cs ask) c ρ k r st ins last).serve g s) := by
  induction k with
  | zero => exact fun r _ sg s _ h e _ _ _ last i => ⟨sg, h, e, fun l => (i l).2⟩
  | succ k ih =>
    intro r e sg s st h at' a f ins last hi
    have l : r ≤ 9 := by omega
    obtain ⟨rfl, rfl⟩ := hi l
    have get (j : Party) : (List.ofFn (Honest.inputOf (wires C.toOutside T c ρ fresh coins n cs) r))[j.val]! =
        Honest.inputOf (wires C.toOutside T c ρ fresh coins n cs) r j := by rcases Honest.three_cases j with rfl | rfl | rfl <;> rfl
    obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ : c + 1 ≠ c ∧ c + 2 ≠ c ∧ c + 2 ≠ c + 1 ∧ third (c + 1) c = c + 2 ∧ third (c + 2) c = c + 1 := by
      clear * -; revert c; decide
    have s₁ := S sg s _ c₁ h (by rw [at' _ c₁]; omega) (by rw [c₄, at' _ c₁, at' _ c₂, if_pos rfl]; rfl)
    rw [at' _ c₁] at s₁
    rw [bears, serve_seq, get]
    refine Game.leaves_bind s₁ ?_
    rintro ⟨_, s₁⟩ ⟨o₁, rfl, p₁, q₁, d₁⟩
    have x : update sg (c + 1) (r + 1) (c + 2) = r := by rw [update_of_ne c₃, at' _ c₂]
    have s₂ := S _ s₁ _ c₂ p₁ (by rw [x]; omega) (by rw [x, c₅, update_self, if_neg c₃])
    rw [x] at s₂
    dsimp only
    rw [serve_seq, get]
    refine Game.leaves_bind s₂ ?_
    rintro ⟨_, s₂⟩ ⟨o₂, rfl, p₂, q₂, -⟩
    obtain ⟨o, n₁, n₂, n₃, n₄⟩ := next_own A U l a f n []
    rw [update_self] at n₁ n₄
    rw [sealed_own cs C.toOutside T n o.2 r o.1] at n₄
    have two (i : Party) (hi : i ≠ c) : i = c + 1 ∨ i = c + 2 := by clear * - hi; revert i c; decide
    dsimp only
    rw [get, serve_seq, thinks_eq g ask O f (shaped A l a) n₁]
    erw [pure_bind]
    have cut (j) : (shown C T c ρ keys fresh coins n cs r j).drop (if r = 1 then 85 else 0) =
        replyOf (wires C.toOutside T c ρ fresh coins n cs) r j := by
      unfold shown
      split
      · exact List.drop_left' (by rw [headOf_length, d₁ ‹_›])
      · rfl
    have reply (z : r < 9) : (fun j : Party => if j = c then sealed B o.2 r o.1 else
        if j = c + 1 then ((some o₁).getD []).drop (if r = 1 then 85 else 0) else ((some o₂).getD []).drop (if r = 1 then 85 else 0)) =
        replyOf (wires C.toOutside T c ρ fresh coins n cs) r := by
      funext j
      split <;> rename_i x
      · rw [x]; exact n₄ z
      · rcases two j x with rfl | rfl
        · rw [if_pos rfl, Option.getD_some, q₁ z, cut]
        · rw [if_neg c₃, Option.getD_some, q₂ z, cut]
    dsimp only [Option.elim_some]
    rw [show r + (k + 1) = r + 1 + k by omega]
    refine ih (r + 1) (by omega) _ s₂ o.2 p₂ (fun i hi => ?_) n₂ n₃ _ _ fun z => ⟨?_, ?_⟩
    · rcases two i hi with rfl | rfl
      · rw [update_of_ne c₃.symm, update_self]
      · rw [update_self]
    · rw [reply (by omega), (Honest.course (ρ := ρ) A (reads _) U).relay r (by omega)]; rfl
    · rw [if_pos rfl, n₄ (by omega), before, shown]
      congr 1
      split <;> rename_i one
      · have := headOf_length (c + 1) []
        rw [Option.getD_some, q₁ (by omega), shown, if_pos one, headOf, headOf, headOf, List.append_assoc _ (runDigest ..),
          List.drop_left' (by simpa [headOf] using this), List.take_left' (d₁ one)]
      · rfl
/-- A call changes one broadcast at most: that of its party in its round. -/
theorem called_sent {t u : Linked.Table B} {i x z y o} (e : Linked.called c C T keys t i x z y = some (o, u)) {r j}
    (d : j ≠ i ∨ r ≠ x.step.val) : u.sent r j = t.sent r j := by
  have moved (w) : update t.sent x.step.val (update (t.sent x.step.val) i w) r j = t.sent r j := by
    by_cases a : r = x.step.val
    · subst a; rw [update_self, update_of_ne (d.resolve_right fun b => b rfl)]
    · rw [update_of_ne a]
  unfold Linked.called at e
  dsimp only at e
  obtain ⟨z', -, e⟩ := Option.bind_eq_some_iff.1 e
  by_cases one : x.step.val = 1
  · rw [if_pos one] at e
    obtain ⟨v, -, e⟩ := Option.map_eq_some_iff.1 e
    rcases v with _ | _ <;> cases e
    exacts [moved _, rfl]
  rw [if_neg one] at e
  by_cases two : x.step.val = 2
  · rw [if_pos two] at e
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨v, -, e⟩ := Option.map_eq_some_iff.1 e
    rcases v with _ | _ <;> cases e
    exacts [moved _, rfl]
  rw [if_neg two] at e
  by_cases nine : x.step.val = 9
  · rw [if_pos nine] at e
    obtain ⟨v, -, e⟩ := Option.map_eq_some_iff.1 e
    rcases v with _ | _ <;> cases e <;> rfl
  rw [if_neg nine] at e
  obtain ⟨v, -, e⟩ := Option.map_eq_some_iff.1 e
  rcases v with _ | _ <;> cases e
  exacts [moved _, rfl]
/-- Only round 2 reads the other honest party's reply. -/
theorem called_blind {t : Linked.Table B} {i x z} (d : x.step.val ≠ 2) (y y') :
    Linked.called c C T keys t i x z y = Linked.called c C T keys t i x z y' := by
  simp only [Linked.called, if_neg d]
end Refine.Nunatak.Keygen.Witness

namespace Refine.Nunatak.Joined.Signed.Witness
open Classical Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Function
open _root_.Nunatak.Engine.Keygen (Str32 PState third)
open _root_.Nunatak.Engine.Keygen.Signed (Scheme shut Valid plain_eq shut_via)
open _root_.Nunatak.Whole.Bound renaming pairAt → runOf
open Refine.Nunatak.Keygen Refine.Nunatak.Keygen.Witness
open Refine.Nunatak.Keygen.Game (Takes honest_cases)
open Refine.Nunatak.Keygen.Linked (Identity Keyed called)
open Refine.Nunatak.Joined.Bound.Witness (Crossing crossRun cross_send pick)
open Refine.Nunatak.Wire (world)

variable {B : Keygen.Hashes} {Γ : Scheme} (c : Party)
/-- Carries the signed replies: a delivery gives the last signed reply of the other honest party. -/
def carry : (m : Bound.Run B) → (Party → Option (Bytes × Γ.Sig)) →
    Prog (Run B Γ) Run.Reply (m.Reply × (Party → Option (Bytes × Γ.Sig)))
  | .start ρ, M => (·, M) <$> call (R := Run.Reply) (.start ρ)
  | .deliver k i z _, M => (fun o : Option (Bytes × Option Γ.Sig) =>
      (o.map (·.1), (o.bind fun y => y.2.map (y.1, ·)).elim M fun y => update M i (some y))) <$>
      call (R := Run.Reply) (.deliver k i z (M (third i c)))
  | .oracle z, M => (·, M) <$> call (R := Run.Reply) (.oracle z)
  | .opens k i, M => (·, M) <$> call (R := Run.Reply) (.opens k i)
/-- The signer under k always answers, with a signature that verifies. -/
def Signs (k : Γ.PK × Γ.SK) : Prop := ∀ m, Leaves (fun o => ∃ σ, o = some σ ∧ Valid k.1 m σ) (Γ.sign k.2 m)
/-- The signer under k answers the message m, with a signature that verifies. -/
def SignsOn (k : Γ.PK × Γ.SK) (m : Bytes) : Prop := Leaves (fun o => ∃ σ, o = some σ ∧ Valid k.1 m σ) (Γ.sign k.2 m)
/-- The fresh strings and the coins of one run. -/
abbrev Drawn (B : Keygen.Hashes) := (Party → Str32) × (Party → Party → (kem B).Coins)
/-- The draws at the starts of two runs. -/
def draws (B : Keygen.Hashes) : world.Prog (Drawn B × Drawn B) := do
  let f ← sample (unif (Party → Str32))
  let a ← sample (unif (Party → Party → (kem B).Coins))
  let f' ← sample (unif (Party → Str32))
  let a' ← sample (unif (Party → Party → (kem B).Coins))
  pure ((f, a), f', a')
/-- The program starts with these draws, and its ends meet E after each draw that meets G. -/
def After {α : Type} (G : Drawn B × Drawn B → Prop) (E : α → Prop) (p : world.Prog α) : Prop :=
  ∃ k, p = draws B >>= k ∧ ∀ d, G d → Leaves E (k d)
section After
variable {α β : Type} {G : Drawn B × Drawn B → Prop} {E : α → Prop} {E' : β → Prop} {p : world.Prog α}
theorem After.bind (h : After G E p) {f : α → world.Prog β} (hf : ∀ a, E a → Leaves E' (f a)) : After G E' (p >>= f) :=
  let ⟨k, e, l⟩ := h; ⟨fun d => k d >>= f, by rw [e, LawfulMonad.bind_assoc], fun d g => Code.leaves_bind (l d g) hf⟩
theorem After.map (h : After G E p) {f : α → β} (hf : ∀ a, E a → E' (f a)) : After G E' (f <$> p) := by
  rw [← bind_pure_comp]; exact h.bind hf
theorem After.mono (h : After G E p) {F : α → Prop} (hf : ∀ a, E a → F a) : After G F p :=
  let ⟨k, e, l⟩ := h; ⟨k, e, fun d g => Code.leaves_mono (l d g) hf⟩
theorem After.leaves (h : After G E p) (all : ∀ d, G d) : Leaves E p :=
  let ⟨_, e, l⟩ := h; e ▸ Code.leaves_bind (Code.leaves_true _) fun d _ => l d (all d)
theorem misses_le {G : α → Prop} (p : world.Prog α) {f : α → world.Prog β} (h : ∀ a, G a → Leaves E' (f a)) :
    Code.odds ((¬ E' ·) <$> (p >>= f)) ≤ Code.odds ((¬ G ·) <$> p) := by
  induction p with
  | ret a =>
    by_cases e : G a
    · exact (Code.odds_of_never (E := (¬ E' ·)) (Code.leaves_mono (h a e) fun _ => not_not_intro)).le.trans zero_le
    · exact (PMF.coe_le_one _ _).trans (Code.odds_of_leaves (E := (¬ G ·)) (p := .ret a) e).ge
  | draw l k ih =>
    refine (Code.odds_draw _ l fun x => k x >>= f).le.trans (le_trans ?_ (Code.odds_draw ..).ge)
    exact ENNReal.tsum_le_tsum fun x => mul_le_mul_right (ih x) _
  | ask x => exact x.elim
theorem After.chance (h : After G E p) : world.Pr ((¬ E ·) <$> p) ≤ world.Pr ((¬ G ·) <$> draws B) :=
  let ⟨_, e, l⟩ := h; e ▸ ENNReal.toReal_mono (PMF.apply_ne_top _ _) (misses_le _ l)
end After

variable {c} {ρ : Roles} {n : Str32} {cs : Party → (kem B).Coins} {C : Keygen.Linked.Outside B}
  {T : Keygen.Game.Tables B × Whole.Tables} {keys : Identity} {pk : Party → Γ.PK}
theorem taken_eq (V : ∀ pk m σ, NoDraw (Γ.verify pk m σ)) (k : Γ.PK) (m : Option (Bytes × Γ.Sig)) :
    taken k m = pure (m.bind fun y => if Valid k y.1 y.2 ∧ y.1.length < 2 ^ 30 then some y.1 else none) := by
  rcases m with _ | m
  · rfl
  · rw [taken, plain_eq (V ..)]; rfl
/-- A delivery to a live instance, from the call that it makes. -/
theorem runs_deliver {shut' k i z m y t x o u} {s : State B Γ} (f : s.forged = none) (et : s.w.runs[k]? = some t) (ph : t.phase i = .live x)
    (hi : i ≠ c) (short : z.length < 2 ^ 30) (v : taken (pk (third i c)) m = pure y)
    (e : called c C T.1 keys t.toLinked i x z (y.getD []) = some (o, u)) :
    let src := y.bind fun y => s.w.runs.findIdx? fun u => u.sent 1 (third i c) = some y
    runs C T c pk keys shut' (.deliver k i z m) s = (fun σ => (o.map (·, σ), { s with
      w := { s.w with runs := s.w.runs.set k ⟨u, Keygen.Bound.noted c (s.w.runs.map (·.note)) t.note i x.step.val z src o⟩ }
      forged := if x.step.val = 2 ∧ o.isSome ∧ src = none then m.map (third i c, ·) else none })) <$>
      if x.step.val = 1 then o.elim (pure none) (sign i) else pure none := by
  intro src
  have no : ¬ (s.forged.isSome ∨ i = c ∨ 2 ^ 30 ≤ z.length) := by
    rw [f]; exact fun a => a.elim nofun fun a => a.elim hi short.not_ge
  simp only [runs, et, ph, no, if_false, deliver, v]
  erw [pure_bind]
  simp only [e]
  split <;> simp only [bind_pure_comp, map_pure, pure_bind] <;> rfl
/-- A delivery that names the run which sent the bytes is a delivery of Statement.JoinedBound. -/
theorem deliver_eq {shut' k i z m y t x o src w'} {s : State B Γ} (f : s.forged = none) (et : s.w.runs[k]? = some t)
    (ph : t.phase i = .live x) (v : taken (pk (third i c)) m = pure y)
    (e : Bound.runs C T c keys shut' (.deliver k i z src) s.w = pure (some o, w'))
    (two : x.step.val = 2 → ∃ y₀ a, y = some y₀ ∧ src = some a ∧ (s.w.runs.findIdx? fun u => u.sent 1 (third i c) = some y₀) = some a) :
    runs C T c pk keys shut' (.deliver k i z m) s =
      (fun σ => (some (o, σ), { s with w := w' })) <$> (if x.step.val = 1 then sign i o else pure none) ∧
    ∀ (a : ℕ) u, w'.runs[a]? = some u → ∃ u', s.w.runs[a]? = some u' ∧ ∀ j, j ≠ i ∨ a ≠ k → u.sent 1 j = u'.sent 1 j := by
  simp only [Bound.runs, Keygen.Bound.host, et, ph] at e
  replace e := Prog.ret.inj e
  split at e
  · cases e
  rename_i no
  obtain ⟨hi, short⟩ := not_or.1 no
  have same : called c C T.1 keys t.toLinked i x z (y.getD []) =
      called c C T.1 keys t.toLinked i x z (((src.bind (s.w.runs[·]?)).bind fun u => u.sent 1 (third i c)).getD []) := by
    by_cases d : x.step.val = 2
    · obtain ⟨y₀, a, rfl, rfl, found⟩ := two d
      obtain ⟨l, p, -⟩ := List.findIdx?_eq_some_iff_getElem.1 found
      rw [Option.bind_some, List.getElem?_eq_getElem l, Option.bind_some, of_decide_eq_true p]
    · exact called_blind d ..
  split at e
  · cases e
  rename_i o' u eu
  cases e
  refine ⟨?_, fun a r er => ?_⟩
  · rw [runs_deliver f et ph hi (not_le.1 short) v (same.trans eu)]
    congr 1
    funext σ
    by_cases d : x.step.val = 2
    · obtain ⟨y₀, a, rfl, rfl, found⟩ := two d
      simp only [Option.bind_some, found, reduceCtorEq, and_false, if_false, ← f, Option.map_some]
    · simp only [d, false_and, if_false, ← f, Option.map_some, Keygen.Bound.noted]
  by_cases b : k = a
  · subst b
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 et).1] at er
    cases er
    exact ⟨t, et, fun j d => called_sent eu (.inl (d.resolve_right fun b => b rfl))⟩
  · rw [List.getElem?_set_ne b] at er
    exact ⟨r, er, fun _ _ => rfl⟩

/-! ## The follower's run -/

variable (ks : Party → Γ.PK × Γ.SK)
/-- Each caller signs under its own key. -/
abbrev signer (y : Party × Bytes) : world.Prog (Option Γ.Sig) := Γ.sign (ks y.1).2 y.2
abbrev Held (B : Keygen.Hashes) (Γ : Scheme) := (Party → Option (Bytes × Γ.Sig)) × State B Γ
variable (c C T keys) in
/-- A call through carry, on the runs with their callers. -/
def carried (m : Bound.Run B) (u : Held B Γ) : world.Prog (m.Reply × Held B Γ) :=
  ((fun r => (r.1.1, r.1.2, r.2)) <$> (carry c m u.1).serve (runs C T c (fun i => (ks i).1) keys fun _ _ => False) u.2).via (signer ks)
theorem serve_carried {α : Type} (p : Prog (Bound.Run B) Bound.Run.Reply α) (M s) :
    ((p.serve (carry c) M).serve (runs C T c (fun i => (ks i).1) keys fun _ _ => False) s).via (signer ks) =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> p.serve (carried c C T keys ks) (M, s) := by
  rw [serve_serve_pair, via_map, via_serve]; rfl
variable {fresh : Party → Str32} {coins : Party → Party → (kem B).Coins} {K : Party → ℕ}
variable (c ρ n cs C T keys fresh coins K) in
/-- The honest run on the instances K, with nothing forged, no reply of round 1 from another instance, and the signed replies held. -/
def Going (sg : Party → ℕ) (u : Held B Γ) : Prop := u.2.forged = none ∧ Crossing c ρ n cs C T keys fresh coins K sg u.2.w ∧
  (∀ (a : ℕ) t, u.2.w.runs[a]? = some t → ∀ j, a ≠ K j → t.sent 1 j = none) ∧
  ∀ i ≠ c, 2 ≤ sg i → ∃ σ, u.1 i = some (Keygen.Witness.shown C T.1 c ρ keys fresh coins n cs 1 i, σ) ∧
    Valid (ks i).1 (Keygen.Witness.shown C T.1 c ρ keys fresh coins n cs 1 i) σ
variable (c ρ n cs C T keys) in
/-- On these draws each decapsulation of the follower's run gives the encapsulated secret, and each honest signer signs its reply
of round 1. The instance of party i has the draws of run K i. -/
def Serves (K : Party → ℕ) (d : Drawn B × Drawn B) : Prop := Decodes (update (pick K d.1.2 d.2.2) c cs) ∧
  ∀ i ≠ c, SignsOn (ks i) (Keygen.Witness.shown C T.1 c ρ keys (pick K d.1.1 d.2.1) (pick K d.1.2 d.2.2) n cs 1 i)
theorem serves (k : Correct B) (S : ∀ i ≠ c, Signs (ks i)) (K d) : Serves c ρ n cs C T keys ks K d :=
  ⟨fun _ _ _ => k _ _, fun i hi => S i hi _⟩
variable (W : Words64) (P : Game.Points B T.1) (t : Takes B) (Y : Keyed keys) (V : ∀ pk m σ, NoDraw (Γ.verify pk m σ))
include W P t Y V in
theorem going_send (A : Honest.Agree (all C.toOutside T.1 c coins n cs) seeds)
    (S : ∀ i ≠ c, SignsOn (ks i) (Keygen.Witness.shown C T.1 c ρ keys fresh coins n cs 1 i)) (sg : Party → ℕ) (u : Held B Γ) (i : Party) (hi : i ≠ c) (h : Going c ρ n cs C T keys ks fresh coins K sg u)
    (l : sg i < 10) (m : sg i ≤ sg (third i c)) :
    Leaves (fun r => ∃ o, r.1 = some o ∧ Going c ρ n cs C T keys ks fresh coins K (update sg i (sg i + 1)) r.2 ∧
      (sg i < 9 → o = Keygen.Witness.shown C T.1 c ρ keys fresh coins n cs (sg i) i) ∧
      (sg i = 1 → (runDigest C T.1 c ρ keys fresh coins n cs).length = 64))
    ((call (R := Bound.Run.Reply) (.deliver (K i) i (if sg i = 2 then before C T.1 c ρ keys fresh coins n cs (sg i)
      else Honest.inputOf (wires C.toOutside T.1 c ρ fresh coins n cs) (sg i) i) (some (K (third i c))))).serve
        (carried c C T keys ks) u) := by
  obtain ⟨M, s⟩ := u
  obtain ⟨f, cr, quiet, held⟩ := h
  obtain ⟨o, w', e, cr', ho, long⟩ := cross_send W P t A Y (fun _ _ => False) sg s.w i hi cr (by omega) m
  rw [serve_call] at e
  obtain ⟨n₁, n₂, -⟩ := Game.third_ne hi
  obtain ⟨-, -, v, rv, at'⟩ := cr
  obtain ⟨a, ea, al, -⟩ := at' i hi
  obtain ⟨a', ea', al', -⟩ := at' _ n₂
  obtain ⟨x, ph, xs, -⟩ := call_met Keygen.bound W P t A Y rv hi (by omega)
  obtain ⟨d, keep⟩ := deliver_eq (pk := fun i => (ks i).1) (m := M (third i c)) f ea (al.2.2.1.trans ph) (taken_eq V _ _) e fun two => by
    have two : sg i = 2 := xs.symm.trans two
    obtain ⟨σ, eM, val⟩ := held _ n₂ (by omega)
    refine ⟨Keygen.Witness.shown C T.1 c ρ keys fresh coins n cs 1 (third i c), _, ?_, rfl, List.findIdx?_eq_some_iff_getElem.2 ⟨(List.getElem?_eq_some_iff.1 ea').1, ?_, fun j lt => ?_⟩⟩
    · rw [show M (third i c) = _ from eM, Option.bind_some, if_pos ⟨val, shown_short A Nat.one_lt_two (fun _ => rv.long hi two) _⟩]
    · rw [(List.getElem?_eq_some_iff.1 ea').2]
      exact decide_eq_true ((al'.2.2.2.1 1).trans (rv.sent _ n₂ 1 Nat.one_lt_two (by omega)))
    · rw [quiet j _ (List.getElem?_eq_getElem _) _ lt.ne]
      simp
  have quiet' (b : ℕ) (r) (er : w'.runs[b]? = some r) (j) (ne : b ≠ K j) : r.sent 1 j = none := by
    obtain ⟨r', er', same⟩ := keep b r er
    exact (same j ((Classical.em (j = i)).elim (fun x => .inr (x ▸ ne)) .inl)).trans (quiet b r' er' j ne)
  rw [serve_call, carried, carry, serve_map, serve_call]
  erw [d]
  simp only [Functor.map_map, via_map, xs]
  refine Code.leaves_map ?_
  by_cases one : sg i = 1
  · rw [if_pos one, sign, via_call]
    refine Code.leaves_mono (show SignsOn (ks i) o by rw [ho (by omega), one]; exact S i hi) ?_
    rintro _ ⟨σ, rfl, val⟩
    refine ⟨o, rfl, ⟨f, cr', quiet', fun j hj two => ?_⟩, ho, long⟩
    by_cases z : j = i
    · subst z
      have eo := ho (by omega)
      rw [one] at eo
      exact ⟨σ, by rw [← eo]; exact update_self .., eo ▸ val⟩
    · rw [update_of_ne z] at two
      obtain ⟨σ', e', val'⟩ := held j hj two
      exact ⟨σ', (update_of_ne z ..).trans e', val'⟩
  · rw [if_neg one]
    refine ⟨o, rfl, ⟨f, cr', quiet', fun j hj two => held j hj ?_⟩, ho, long⟩
    by_cases z : j = i
    · subst z; rw [update_self] at two; omega
    · rwa [update_of_ne z] at two
include W P t Y V in
theorem cross_going (j : ℕ) (two : ∀ i, runOf c j i < 2) : After (Serves c ρ n cs C T keys ks (runOf c j))
    (fun r => ∃ f x sg, Going c ρ n cs C T keys ks f x (runOf c j) sg r.2 ∧ Honest.Agree (all C.toOutside T.1 c x n cs) seeds ∧
      ∀ i ≠ c, sg i = 10) ((crossRun c ρ n cs j).serve (carried c C T keys ks) (fun _ => none, ⟨⟨[], false⟩, [], none⟩)) := by
  obtain ⟨x, e, h⟩ := started W C.toOutside T.1 (Classical.arbitrary (Prf B)) c ρ P
  rw [← Keygen.Linked.start_eq C _ _ _ Y.2 ρ] at e
  let new (f a) : Keygen.Bound.Table B := ⟨⟨⟨ρ, f, a, fun i => .live (x f a i), fun _ _ => none⟩, fun _ => none⟩, ρ, fun _ => none,
    fun _ => none, fun _ _ => default, fun _ => none, fun _ => none, fun _ => false⟩
  have first (f a f' a') : Crossing c ρ n cs C T keys (pick (runOf c j) f f') (pick (runOf c j) a a') (runOf c j) (fun _ => 0)
      ⟨[new f a, new f' a'], false⟩ := by
    refine ⟨rfl, by simp [new], ⟨⟨ρ, pick (runOf c j) f f', pick (runOf c j) a a',
      pick (runOf c j) (fun i => .live (x f a i)) fun i => .live (x f' a' i), fun _ _ => none⟩, fun _ => none⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun i hi => ⟨.init i ρ (pick (runOf c j) f f' i), ?_, fit_init .., ?_⟩,
        fun _ _ _ _ l => absurd l (Nat.not_lt_zero _), fun _ _ e => nomatch e⟩, fun i _ => ?_⟩
    · show _ = PState.init i ρ (update (pick (runOf c j) f f') c n i); rw [update_of_ne hi]
    · rw [if_pos (Nat.zero_le 9)]
      by_cases z : runOf c j i = 0
      · rw [show pick (runOf c j) f f' i = f i from if_pos z, show pick (runOf c j) a a' i = a i from if_pos z]
        exact ⟨_, if_pos z, h f a i⟩
      · rw [show pick (runOf c j) f f' i = f' i from if_neg z, show pick (runOf c j) a a' i = a' i from if_neg z]
        exact ⟨_, if_neg z, h f' a' i⟩
    · have := two i
      by_cases z : runOf c j i = 0
      · exact ⟨new f a, by rw [z]; rfl, by simp only [Bound.Witness.Alike, Bound.Witness.pick, if_pos z, new, implies_true, and_self], rfl, nofun, nofun, nofun⟩
      · exact ⟨new f' a', by rw [show runOf c j i = 1 by omega]; rfl,
          by simp only [Bound.Witness.Alike, Bound.Witness.pick, if_neg z, new, implies_true, and_self], rfl, nofun, nofun, nofun⟩
  have start (M) (l : List (Keygen.Bound.Table B)) : carried c C T keys ks (.start ρ) (M, ⟨⟨l, false⟩, [], none⟩) =
      (sample (unif (Party → Str32)) >>= fun f => sample (unif (Party → Party → (kem B).Coins)) >>= fun a =>
        pure ((), M, ⟨⟨l ++ [new f a], false⟩, [], none⟩)) := by
    simp only [carried, carry, serve_map, serve_call, runs, Bound.runs, Keygen.Bound.host, e]
    rfl
  refine ⟨fun d => (bears (fun r i x last => call (R := Bound.Run.Reply)
      (.deliver (runOf c j i) i (if r = 2 then last else x) (some (runOf c j (third i c)))))
    (thinks cs fun z => call (R := Bound.Run.Reply) (.oracle z)) c ρ 10 0 (.init c ρ n) [[], [], []] []).serve (carried c C T keys ks)
      (fun _ => none, ⟨⟨[new d.1.1 d.1.2, new d.2.1 d.2.2], false⟩, [], none⟩), ?_, ?_⟩
  · unfold crossRun
    rw [serve_seq, serve_call, start]
    refine congrArg (Prog.draw _) (funext fun f => congrArg (Prog.draw _) (funext fun a => ?_))
    show Prog.serve _ (_ >>= _) _ = _
    rw [serve_seq, serve_call, start]
    rfl
  rintro ⟨⟨f, a⟩, f', a'⟩ ⟨A, S⟩
  replace A := A.agrees (C := C) (T := T.1) (n := n)
  refine Code.leaves_mono (bears_leaves A
    (unrefused cs C.toOutside T.1 c n P t (pick (runOf c j) f f') (pick (runOf c j) a a')) (carried c C T keys ks)
    (fun z => call (R := Bound.Run.Reply) (.oracle z)) (fun _ _ => rfl)
    (fun r i x last => call (R := Bound.Run.Reply) (.deliver (runOf c j i) i (if r = 2 then last else x) (some (runOf c j (third i c)))))
    (Going c ρ n cs C T keys ks (pick (runOf c j) f f') (pick (runOf c j) a a') (runOf c j)) 10 le_rfl
    (fun sg u i hi h l m => going_send ks W P t Y V A S sg u i hi h l (m ▸ Nat.le_add_right ..)) 10 0 le_rfl (fun _ => 0) (fun _ => none, ⟨⟨[new f a, new f' a'], false⟩, [], none⟩) (.init c ρ n)
    ⟨rfl, first f a f' a', fun b r er _ _ => ?_, fun _ _ l => absurd (show 2 ≤ 0 from l) (by decide)⟩ (fun _ _ => rfl)
    (by show _ = PState.init c ρ (update (pick (runOf c j) f f') c n c); rw [update_self]) (fit_init ..) [[], [], []] []
    fun _ => ⟨rfl, rfl⟩) fun r ⟨sg, g, s, _⟩ => ⟨_, _, sg, g, A, s⟩
  have := List.mem_of_getElem? er
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl <;> rfl

end Refine.Nunatak.Joined.Signed.Witness
