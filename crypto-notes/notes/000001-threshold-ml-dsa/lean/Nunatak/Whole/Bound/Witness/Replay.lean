import Nunatak.Whole.Bound.Main
import Nunatak.Whole.Bound.Witness.Play
/-! # What the check refuses, and what it does not

With a random oracle, the instance that hears the replay of `Witness.Play` does not pass on the replayed digest. The check does not guard an instance
that is opened before it forms its digest. The forger pairs it with a new instance, plays it on the draws shown, and holds the
key. The two instances are paired, so the game does not count that forgery. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Bind.Witness
open Classical Function Common Nunatak.Protocol Keygen.Honest
open Keygen.Control (Steps Fine start fine_start result_map result_of_ev ok_of_ev mean_update)
open Keygen.Wire (pairUp)
variable {G : FieldQ} {κ : Kem} {Yb α : Type} {L : ℕ}
section A
variable (c : Party) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
  (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat)
/-- One carried round, beside which the adversary plays party `V` again on the draws that an opening showed. -/
def shadowed (K : Party → ℕ) (V : Party) (cs ch : Party → κ.Coins) (u : PState G κ × PState G κ × Last G κ) :
    Adversary G κ Yb (PState G κ × PState G κ × Last G κ) := do
  let o₁ ← give c (K (c + 1)) (c + 1) (K (c + 2)) u.2.2
  let o₂ ← give c (K (c + 2)) (c + 2) (K (c + 1)) u.2.2
  let x ← plays C nm Mac F expandA c cs u.1 u.2.2
  let y ← plays C nm Mac F expandA V ch u.2.1 u.2.2
  pure (x.1, y.1, fun j => if j = c then (x.2, none) else if j = c + 1 then o₁ else o₂)
/-- Opens the instance of party `V` in run 0 before any delivery, then carries ten rounds on the pair `K`. -/
def revived (K : Party → ℕ) (V : Party) (ρ : Roles) (f : Str32) (cs : Party → κ.Coins) :
    Adversary G κ Yb (PState G κ × PState G κ) := do
  let y := (← asks (.opens 0 V)).getD (.init c ρ f, cs)
  let u ← (List.range 10).foldlM (fun u _ => shadowed c C nm Mac F expandA K V cs y.2 u)
    (.init c ρ f, .init V ρ y.1.fresh, fun _ => (fun _ => none, none))
  pure (u.1, u.2.1)
end A
variable {c : Party} {C : Wire.Code G L} {nm : Str64 → Bytes → Str64} {Mac : Str32 → Bytes → Wire.Tag}
  {w : Setup G κ (Yb × Wire.Link L)} {dg : Digest G κ} {D : Roles → (Party → Hello κ) → Str64}
  {new : Runs G κ Yb L → OProg G κ (Draws κ)} [Fintype Yb] [Nonempty Yb]
variable (c C nm Mac w D) in
/-- After `n` rounds the two instances and the adversary's two states follow the honest run, and party `i` is not opened. -/
structure At' (K : Party → ℕ) (V i : Party) (n : ℕ) (S : Stand G κ) (s : Runs G κ Yb L)
    (u : PState G κ × PState G κ × Last G κ) : Prop where
  inst : ∀ j ≠ c, ∃ r, s[K j]? = some r ∧ Inst c w D (K (third j c)) n S r j
  shut : ∀ r ∈ s, r.note.opened i = false
  own : u.1 = S.1 c
  other : u.2.1 = S.1 V
  wire : Wired C nm Mac w n S u.2.2
  dig : n = 2 → ∀ j ≠ c, (u.2.2 j).2 = some (D w.roles w.hello)
theorem shadow_rounds (hD : ∀ ρ hs, result w.g (dg ρ hs) = some (D ρ hs)) {K : Party → ℕ} {V i : Party} {s : Runs G κ Yb L} {P}
    (e : Walks w P 10 0 (start w))
    (inst : ∀ j ≠ c, ∃ r, s[K j]? = some r ∧ Inst c w D (K (third j c)) 0 (start w) r j)
    (shut : ∀ r ∈ s, r.note.opened i = false) :
    ∃ S' s' u', result w.g (((List.range 10).foldlM
      (fun u _ => shadowed c C nm Mac w.F w.expandA K V (w.coins c) (w.coins V) u)
      (.init c w.roles (w.fresh c), .init V w.roles (w.fresh V), fun _ => (fun _ => none, none))).serve
      (hostOn c C nm Mac w.F w.expandA dg new) s) = some (u', s') ∧ At' c C nm Mac w D K V i 10 S' s' u' ∧ Early w 10 S' ∧ P S' := by
  refine folds (I := At' c C nm Mac w D K V i) ?_ _ rfl le_rfl fine_start early_start e
    ⟨inst, shut, rfl, rfl, fun _ _ _ => rfl, nofun⟩
  clear e inst shut
  rintro n S S' t ⟨st, sh, z⟩ hn f hself rd e ea ⟨inst, shut, own, other, wire, dig⟩
  obtain ⟨h1, h2, h21, t1, t2, all⟩ := Control.parties c
  obtain rfl : st = S.1 c := own
  obtain rfl : sh = S.1 V := other
  obtain ⟨r₁, e₁, i₁⟩ := inst _ h1
  obtain ⟨r₁', d₁, j₁, o₁, f₁⟩ := result_give (new := new) hD hn wire f hself rd e ea h1 e₁ i₁ fun l => ⟨dig l _ h1, by
    obtain ⟨u, eu, x⟩ := inst _ h2
    rw [t1]; exact ⟨u, eu, (x.heard l.ge).2.1, congrFun (x.heard l.ge).2.2 _⟩⟩
  obtain ⟨r₂, e₂, i₂⟩ := set_at e₁ (f₁ _ h21 _ _ _) (inst _ h2)
  obtain ⟨r₂', d₂, j₂, o₂, f₂⟩ := result_give (new := new) hD hn wire f hself rd e ea h2 e₂ i₂ fun l => ⟨dig l _ h2, by
    rw [t2]; exact ⟨r₁', set_self e₁ _, (j₁.heard (by omega)).2.1, congrFun (j₁.heard (by omega)).2.2 _⟩⟩
  rw [t1] at d₁
  rw [t2] at d₂
  let γ := if n = 1 then some (D w.roles w.hello) else none
  refine ⟨(t.set (K (c + 1)) r₁').set (K (c + 2)) r₂', (S'.1 c, S'.1 V, fun j => if j = c then (sentBy C nm Mac w (c + 1) n S' c, none)
    else if j = c + 1 then (sentBy C nm Mac w c n S' (c + 1), γ) else (sentBy C nm Mac w c n S' (c + 2), γ)), ?_,
    fun i hi => ?_, fun r hr => ?_, rfl, rfl, fun i j ne => ?_, fun l i hi => ?_⟩
  · simp only [shadowed, serve_seq, result_seq, d₁, d₂, Option.bind_some, result_plays wire f hself rd e, serve_pure]
    rfl
  · rcases all i with rfl | rfl | rfl
    exacts [absurd rfl hi, set_at e₂ (f₂ _ h21.symm _ _ _) ⟨_, set_self e₁ _, j₁⟩, ⟨_, set_self e₂ _, j₂⟩]
  · have a : ∀ r ∈ t.set (K (c + 1)) r₁', r.note.opened i = false := fun r hr =>
      (List.mem_or_eq_of_mem_set hr).elim (shut r) fun x => x ▸ (congrFun o₁ i).trans (shut _ (List.mem_of_getElem? e₁))
    exact (List.mem_or_eq_of_mem_set hr).elim (a r) fun x => x ▸ (congrFun o₂ i).trans (a _ (List.mem_of_getElem? e₂))
  · dsimp only
    split_ifs with a b
    · subst a; exact sentBy_at h1.symm ne _ _
    · subst b; exact sentBy_at h1 ne _ _
    · obtain rfl := ((all j).resolve_left a).resolve_left b
      exact sentBy_at h2 ne _ _
  · simp only [if_neg hi, γ, if_pos (by omega : n = 1)]
    split <;> rfl
theorem revived_ends (hD : ∀ ρ hs, result w.g (dg ρ hs) = some (D ρ hs)) {K : Party → ℕ} {i : Party} (hi : i ≠ c) {P}
    (k₀ : K (third i c) = 0) (k₁ : K i = 1) (e : Walks w P 10 0 (start w)) {v₀ v₁ : Draws κ}
    (h₀ : v₀.1 (third i c) = w.fresh (third i c) ∧ v₀.2.1 (third i c) = w.coins (third i c))
    (h₁ : v₁.1 i = w.fresh i ∧ v₁.2.1 i = w.coins i) :
    ∃ S s u, result w.g ((revived c C nm Mac w.F w.expandA K (third i c) w.roles (w.fresh c) (w.coins c)).serve
      (hostOn c C nm Mac w.F w.expandA dg new) [⟨started w.roles v₀, blank w.roles⟩, ⟨started w.roles v₁, blank w.roles⟩]) =
      some ((S.1 c, S.1 (third i c)), s) ∧ At' c C nm Mac w D K (third i c) i 10 S s u ∧ P S := by
  obtain ⟨n₁, n₂, n₃⟩ := third_facts i c hi
  obtain ⟨S, s, u, d, h, -, hP⟩ := shadow_rounds (c := c) (C := C) (nm := nm) (Mac := Mac) (new := new) (K := K) (V := third i c)
    (i := i) (s := [openAt ⟨started w.roles v₀, blank w.roles⟩ (third i c), ⟨started w.roles v₁, blank w.roles⟩]) hD e
    (fun j hj => by
      by_cases x : j = i
      · subst x; rw [k₁]; exact ⟨_, rfl, inst_start h₁ _⟩
      · obtain rfl := peer_of i j c hi hj x
        rw [k₀]
        have := inst_start (c := c) (D := D) h₀ (K (third (third i c) c))
        exact ⟨_, rfl, this.coins, this.party, this.roles, this.own, this.peer, this.heard, this.passed⟩)
    (by simp [openAt, blank, n₂.symm])
  refine ⟨S, s, u, ?_, h, hP⟩
  have op : result w.g ((asks (.opens 0 (third i c))).serve (hostOn c C nm Mac w.F w.expandA dg new)
      [⟨started w.roles v₀, blank w.roles⟩, ⟨started w.roles v₁, blank w.roles⟩]) =
      some (some (.init (third i c) w.roles (w.fresh (third i c)), w.coins (third i c)),
        [openAt ⟨started w.roles v₀, blank w.roles⟩ (third i c), ⟨started w.roles v₁, blank w.roles⟩]) := by
    simp only [asks, outerCall, serve_call, hostOn, List.getElem?_cons_zero, if_neg n₁, ← h₀.1, ← h₀.2]
    rfl
  simp only [revived, serve_seq, result_seq, op, Option.bind_some, Option.getD_some]
  refine (congrArg (Option.bind · _) d).trans ?_
  simp only [Option.bind_some, serve_pure, h.own, h.other]
  rfl
end Nunatak.Engine.Keygen.Bind.Witness
namespace Nunatak.Whole.Bound.Witness
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
open Nunatak.Engine.Keygen.Bind (draws chance_eq at_note note_at openAt third_facts peer_of byOracle byFunction law_leaves)
open Nunatak.Whole.Bytes (Both)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option exponentiation.threshold 1024
set_option maxRecDepth 8000
variable {G : FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} {α β : Type} (c : Party) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
  (Fw : PairKey → Sid → Engine.Wire.Record F M L) (D : Keygen.Wire.Code G L') (nm : Str64 → Bytes → Str64)
  (Mac : Str32 → Bytes → Keygen.Wire.Tag) (prf : PairKey → Name → Both L L' × KRec G) (expandA : Rho → Mat)
  (dg : Bind.Digest G κ) (H : Bytes → Out) (C : Engine.Wire.Code F M L)
open Nunatak.Engine.Keygen.Bind.Witness

theorem leaves_result {Q γ : Type} {R : Q → Type} {g : (x : Q) → R x} {P : γ → Prop} {p : Prog Q R γ} {a : γ} (h : Leaves P p)
    (e : Honest.result g p = some a) : P a := by
  induction p with
  | ret b => exact Option.some.inj e ▸ h
  | draw l k ih => cases e
  | ask x k ih => exact ih _ (h _) e
/-- In run 0 the other honest party formed its digest on party `i`'s own broadcast of run 0. -/
def Same (i : Party) (s : State G κ L L') : Prop :=
  ∃ r, s[0]? = some r ∧ ∃ g, r.note.digest (third i c) = some g ∧ r.note.own i = some (r.note.heard (third i c) i)
/-- The same, read from the notes. -/
def SameN (i : Party) (N : List (Bind.Note κ)) : Prop :=
  ∃ n, N[0]? = some n ∧ ∃ g, n.digest (third i c) = some g ∧ n.own i = some (n.heard (third i c) i)
theorem stays (P : State G κ L L' → Prop) (hP : ∀ s s', Bind.More s s' → P s → P s') (p : Bind.Adversary G κ (Raw L) α)
    {s : State G κ L L'} (t : ∀ r ∈ s, Bind.Tidy r) (h : P s) :
    Leaves (fun y => (∀ r ∈ y.2, Bind.Tidy r) ∧ P y.2) (p.serve (real c D nm Mac prf expandA dg) s) :=
  leaves_serve (Inv := fun u => (∀ r ∈ u, Bind.Tidy r) ∧ P u) (fun x u hu =>
    leaves_mono (Bind.host_next c D nm Mac prf expandA dg (W := fun _ => True) (leaves_all (fun _ => trivial) _) x)
      fun y n => ⟨(n.tidy hu.1).1, hP _ _ (n.tidy hu.1).2 hu.2⟩) p ⟨t, h⟩
/-- **With a random oracle the replay is refused.** Party `i` of run 1 passes its check on the digest of run 0, the only one that the
replayer names, with chance at most three times ML-KEM's rate of failure and `2^-252`. An instance that does not pass keeps no share
(`Keygen.Bind.Gated`). -/
theorem replay_stops {i : Party} (hi : i ≠ c) (ρ : Roles) :
    Bind.chance c D nm Mac prf expandA byOracle (fun _ N => ∃ n, N[1]? = some n ∧ n.passed i = some 0)
      (twoRuns ρ (replayed (Yb := Raw L) (κ := κ) c D nm Mac prf expandA i ρ)) ≤ 3 * κ.fails + 1 / 2 ^ 252 := by
  obtain ⟨n₁, n₂, n₃⟩ := third_facts i c hi
  have a : 1 - 3 * κ.fails ≤ Bind.chance c D nm Mac prf expandA byOracle (fun _ N => SameN c i N)
      (twoRuns ρ (replayed (Yb := Raw L) (κ := κ) c D nm Mac prf expandA i ρ)) := by
    refine le_trans (by simp) (chance_ge c D nm Mac _ prf expandA ρ (third i c) c _ _ (fun _ _ => False) (ε := 0) (by simp) (by simp)
      fun g f cs v₀ v₁ hw _ => ?_)
    let w : Honest.Setup G κ (Raw L × Keygen.Wire.Link L') := ⟨prf, expandA, g,
      update (update v₁.2.1 (third i c) (v₀.2.1 (third i c))) c cs, update (update v₁.1 (third i c) (v₀.1 (third i c))) c f, ρ⟩
    have a (j : Party) (hj : j ≠ i) : (earlier w i v₀).fresh j = w.fresh j ∧ (earlier w i v₀).coins j = w.coins j :=
      ⟨update_of_ne hj _ _, update_of_ne hj _ _⟩
    obtain ⟨Dg, hD⟩ : ∃ Dg : Roles → (Party → Hello κ) → Str64, ∀ ρ hs, Honest.result g (byOracle ρ hs) = some (Dg ρ hs) :=
      ⟨_, fun _ _ => rfl⟩
    obtain ⟨S₀, s, u, d, h, -⟩ := carry_rounds (c := c) (C := D) (nm := nm) (Mac := Mac) (new := fun _ => draws) (dg := byOracle)
      (w := earlier w i v₀) (K := fun _ => 0) hD (by omega : 2 ≤ 10) walks_two
      (fun j hj => ⟨_, rfl, inst_start (by
        by_cases x : j = i
        · subst x; simp [earlier]
        · rw [(a j x).1, (a j x).2, peer_of i j c hi hj x]; simp [w, n₁]) _⟩) (shut_start ρ v₀ v₁)
    rw [(a c hi.symm).1, (a c hi.symm).2] at d
    simp only [w, update_self] at d
    have t : ∀ r ∈ s, Bind.Tidy r := (leaves_result (stays c D nm Mac prf expandA byOracle (fun _ => True) (fun _ _ _ _ => trivial) _
      (by simp [Bind.tidy_start]) trivial) d).1
    obtain ⟨r, er, x⟩ := h.inst _ n₁
    obtain ⟨r', er', x'⟩ := h.inst _ hi
    obtain rfl : r = r' := Option.some.inj (er.symm.trans er')
    have sm : Same c i s := ⟨r, er, _, (x.heard le_rfl).2.1, by rw [(x.heard le_rfl).1]; exact x'.own (by omega)⟩
    rw [replayed, serve_seq]
    refine support_then d (leaves_mono (stays c D nm Mac prf expandA byOracle (Same c i) ?_ _ t sm) ?_)
    · rintro s s' m ⟨r, er, g, dg, ow⟩
      obtain ⟨r', er', gr⟩ := m 0 r er
      exact ⟨r', er', g, (gr.digest _ _ dg).1, by rw [(gr.digest _ _ dg).2]; exact gr.own _ _ ow⟩
    · rintro y ⟨-, r, er, g, dg, ow⟩
      exact ⟨_, at_note er, g, dg, ow⟩
  have calls {o : BindCall G κ L → Bool} {l b : ℕ} hl hb h := replay_calls c D nm Mac prf expandA (o := o) (l := l) (b := b) hl hb h i ρ
  have b := Bind.birthday G κ _ L' D nm Mac prf expandA c _ (twoRuns ρ (replayed (Yb := Raw L) (κ := κ) c D nm Mac prf expandA i ρ)) 14 4752
    ((calls (o := Bind.isDeliver) (l := 0) (b := 1) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl) fun _ _ => rfl).of_le
      (by rintro (_ | _ | _ | _ | _ | _ | _) h <;> exact h))
    (calls (l := 1) (b := 0) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl) fun _ _ => rfl)
  have cl := Bind.clash_rare c D nm Mac prf expandA byOracle _ (n := 2)
    (calls (o := Bind.isStart) (l := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl) fun _ _ => rfl)
  rw [chance_eq] at a b ⊢
  generalize hp : (twoRuns ρ (replayed (Yb := Raw L) (κ := κ) c D nm Mac prf expandA i ρ)).serve
    (Bind.hostOn c D nm Mac prf expandA byOracle fun _ => draws) [] = p at a b cl ⊢
  have inv : Leaves (fun y => Bind.Inv c y.2) p := hp ▸ Bind.play_inv c D nm Mac prf expandA byOracle _ _
  have s₁ := Env.pr_le_add_of_imp (Env.random Keygen.Call.law) p (A := fun y => ∃ n, (y.2.map Bind.Run.note)[1]? = some n ∧ n.passed i = some 0)
    (B := fun y => ¬ SameN c i (y.2.map Bind.Run.note)) (C := fun y => Bind.Collides (y.2.map Bind.Run.note) ∨ Bind.Clash c y.2)
    fun y hy ⟨n, en, pa⟩ => by
      have t := Bind.law_leaves _ inv y hy
      refine (Classical.em _).symm.imp_right fun ⟨n₀, e₀, g, dg, ow⟩ => ?_
      by_cases pd : Bind.Paired c (y.2.map Bind.Run.note) 1 i 0
      · obtain ⟨m, m', em, em', d₁, -, -, he⟩ := pd
        obtain rfl := Option.some.inj (e₀.symm.trans em')
        obtain ⟨r₁, er₁, rfl⟩ := note_at em
        obtain ⟨r₀, er₀, rfl⟩ := note_at e₀
        have g₁ := ((t r₁ (List.mem_of_getElem? er₁)).2 i).1
        have g₀ := ((t r₀ (List.mem_of_getElem? er₀)).2 i).1
        refine .inr ⟨0, 1, r₀, r₁, i, by omega, hi, er₀, er₁, ?_⟩
        rw [← g₀.fresh _ ow, ← g₁.fresh _ (g₁.mine d₁), he]
      · exact Bind.unbound_cases t ⟨1, i, n, 0, en, pa, fun x => pd ((x 0).2 rfl)⟩
  have s₂ := Env.pr_le_add_of_imp (Env.random Keygen.Call.law) p (A := fun y => Bind.Collides (y.2.map Bind.Run.note) ∨ Bind.Clash c y.2)
    (B := fun y => Bind.Collides (y.2.map Bind.Run.note)) (C := fun y => Bind.Clash c y.2) fun y _ h => h
  have s₃ := (Env.random Keygen.Call.law).pr_not ((fun y => SameN c i (y.2.map Bind.Run.note)) <$> p)
  rw [Functor.map_map] at s₃
  have num : ((4752 : ℕ) + 301 * (14 : ℕ) : ℝ) ^ 2 / 2 ^ 512 + ((2 : ℕ) : ℝ) ^ 2 / 2 ^ 255 ≤ 1 / 2 ^ 252 := by norm_num
  linarith
/-- The forger that opens the instance of the party other than `i` in run 0 before any delivery, pairs it with party `i` of run 1, and
signs only if its own two states hold a secret key. -/
def reviver (i : Party) (ρ : Roles) : Forger (paired G κ L c) F M (.plain H expandA) :=
  ⟨PState G κ × PState G κ, (across c (third i c), ·) <$>
      twoRuns ρ (revived c D nm Mac prf expandA (pairAt c (across c (third i c))) (third i c) ρ),
    fun u pk _ => pure ([], signHeld c H u pk)⟩
theorem revive_calls {o : BindCall G κ L → Bool} {l b : ℕ} (hl : ∀ x, (o (.inl x)).toNat ≤ l)
    (hb : ∀ k i bad peer d src xs, (o (.inr (.deliver k i bad peer d src xs))).toNat ≤ b)
    (h : ∀ k i, o (.inr (.opens k i)) = false) (K V ρ) : (twoRuns ρ (revived c D nm Mac prf expandA K V ρ)).Calls o
    (2 * (o (.inr (.start ρ))).toNat + 10 * (2 * b + l * 432)) := by
  have one (cs ch u) : (shadowed (Yb := Raw L) c D nm Mac prf expandA K V cs ch u).Calls o (2 * b + l * 432) := by
    refine (give_calls c hb ..).bind_le (b := b + (l * 216 + l * 216)) (fun _ => (give_calls c hb ..).bind
      fun _ => (plays_calls D nm Mac prf expandA hl ..).bind fun _ => ?_) (by omega)
    exact (plays_calls D nm Mac prf expandA hl ..).bind_le (b := 0) (fun _ => Prog.Calls.pure _ _) le_rfl
  refine twoRuns_calls ρ fun _ cs => (Prog.Calls.call_zero (h ..) 0).bind_le (b := 10 * (2 * b + l * 432)) (fun y => ?_) (by omega)
  exact (fold_calls (one cs _) (List.range 10) _).bind_le (b := 0) (fun _ => Prog.Calls.pure _ _) le_rfl
variable [EarlyRule] (strong : Bool)
theorem after_ended' (out : Nunatak.Key → Sig) {k : ℕ} {own : PState G κ} {s : State G κ L L'}
    (h : Ended c expandA k own s) : ∃ (u w : Share), own.kept = some w ∧ w.key = u.key ∧
      (after (X := paired G κ L c) c e e' Fw H expandA C strong k fun pk _ => pure ([], out pk)).serve
        (real c D nm Mac prf expandA dg) s = pure (verdict H (.of u.key.1 u.key.2) [] (out u.key), s) := by
  obtain ⟨u, v, w, ag, a, b, -, r1, r2, ⟨keys, -, r3⟩, y, r4⟩ := ended_reads c D nm Mac prf expandA dg h
  obtain ⟨h1, h2, -⟩ := Control.parties c
  have e₁ := Whole.batches_shut (RO := BindReply G κ L) c Fw H expandA C u.key.1 (keyOf (piecesOf c u v)) (piecesOf c u v) keys
    (pure ([], out u.key) : Prog Empty (fun _ => Unit) (Bytes × Sig))
  refine ⟨u, w, a, b, ?_⟩
  simp only [Whole.after_eq, serve_seq, r1, r2, pure_bind, if_pos ag, serve_map, handed, r3, r4 _ h1, r4 _ h2]
  refine (congrArg (fun p => _ <$> (Prog.serve _ p _).serve _ s) e₁).trans ?_
  refine congrArg (fun P => Prog.ret (P, s)) ?_
  cases strong <;> simp [Whole.won]
/-- **An instance that is opened before round 1 gives the key away.** With the digest a random oracle or any fixed function, the reviver
passes the game's test under the key of the unopened instance of party `i` in run 1, which passed its check, but for the failures of
ML-KEM. That it does so by a secret key follows with `reviver_bad` and `signHeld_only`. -/
theorem reviver_forges (hd : dg = byOracle ∨ ∃ f, dg = byFunction f) {i : Party} (hi : i ≠ c) (ρ : Roles) :
    1 - 3 * κ.fails ≤ Bind.chance c D nm Mac prf expandA dg
      (fun y N => y.2 ∧ ∃ n, N[1]? = some n ∧ n.passed i = some 0 ∧ ¬ n.opened i)
      (outside c e e' Fw expandA H C strong (reviver (κ := κ) c D nm Mac prf expandA H i ρ)) := by
  obtain ⟨n₁, n₂, n₃⟩ := third_facts i c hi
  obtain ⟨h1, h2, -, t1, t2, all⟩ := Control.parties c
  let out (u : PState G κ × PState G κ) (pk : Nunatak.Key) : Sig := signHeld c H u pk
  have e₁ : outside c e e' Fw expandA H C strong (reviver (κ := κ) c D nm Mac prf expandA H i ρ) = twoRuns ρ fun f cs =>
      revived c D nm Mac prf expandA (pairAt c (across c (third i c))) (third i c) ρ f cs >>= fun u => (across c (third i c), ·) <$>
        after (X := paired G κ L c) c e e' Fw H expandA C strong (across c (third i c)) fun pk _ => pure ([], out u pk) := by
    rw [outside_eq, reviver, via_map, via_guard (revive_calls c D nm Mac prf expandA (l := 0) (b := 0) (fun _ => le_rfl)
      (fun _ _ _ _ _ _ _ => le_rfl) (fun _ _ => rfl) _ _ ρ), bind_map_left]
    simp only [twoRuns, LawfulMonad.bind_assoc]
    rfl
  rw [e₁]
  refine le_trans (by simp) (chance_ge c D nm Mac dg prf expandA ρ (third i c) c _ _ (fun _ _ => False) (ε := 0) (by simp) (by simp)
    fun g f cs v₀ v₁ hw _ => ?_)
  obtain ⟨Dg, hD⟩ : ∃ Dg : Roles → (Party → Hello κ) → Str64, ∀ ρ hs, Honest.result g (dg ρ hs) = some (Dg ρ hs) := by
    rcases hd with rfl | ⟨f, rfl⟩
    exacts [⟨_, fun _ _ => rfl⟩, ⟨f, fun _ _ => rfl⟩]
  have k₁ : pairAt c (across c (third i c)) i = 1 := (across_at c _ hi).trans (if_neg n₂.symm)
  have k₀ : pairAt c (across c (third i c)) (third i c) = 0 := (across_at c _ n₁).trans (if_pos rfl)
  obtain ⟨S, s, u, d, t, ha, fi, ke⟩ := revived_ends (c := c) (C := D) (nm := nm) (Mac := Mac) (new := fun _ => draws) hD hi k₀ k₁
    ((walks_of_leads (Keygen.Wire.Witness.leads hw)).also (J := Whole.Witness.Keyed _)
      (fun _ _ _ j f e => j.step hw f e) Control.fine_start (.inl ⟨rfl, rfl⟩)) (v₀ := v₀) (v₁ := v₁)
    (by simp [n₁]) (by simp [hi, n₂.symm])
  simp only [update_self] at d
  rw [serve_seq]
  refine support_then d ?_
  obtain ⟨key, hk⟩ : ∃ key : Party → PairKey, ∀ i, ∀ p ≠ i, (S.1 i).keys p = key p := by
    rcases ke with k | k | k | k
    exacts [absurd k.1 (by decide), absurd k.1 (by decide), absurd k.1 (by decide), ⟨_, k.2⟩]
  have en : Ended c expandA (across c (third i c)) (S.1 c) s :=
    ⟨S.1, key, ha, rfl, hk, fun i hi => ⟨(fi i).1, (t.inst i hi).imp fun r x => ⟨x.1, x.2.party⟩⟩⟩
  obtain ⟨u, v, hu, hv, ag, w, hw', kw, hp⟩ := Whole.Witness.agree_of c expandA ha
  have hc : ((S.1 (third i c)).kept.map (·.pieces c)).getD 0 = piecesOf c u v c := by
    have pc : piecesOf c u v c = u.pieces c := if_neg h1.symm
    rcases all i with rfl | rfl | rfl
    · exact absurd rfl hi
    · rw [t1, hv, pc]; exact ag.2.2.1.symm
    · rw [t2, hu, pc]; rfl
  have he : held c (S.1 c, S.1 (third i c)) = piecesOf c u v := funext fun p => by
    unfold held
    split
    · next y => rw [y]; exact hc
    · next y => rw [hw']; exact hp p y
  obtain ⟨u', w', hw'', kw', e₂⟩ := after_ended' c e e' Fw D nm Mac prf expandA dg H C strong (out (S.1 c, S.1 (third i c))) en
  obtain ⟨r, er, x⟩ := t.inst i hi
  have kx : u'.key = u.key := by
    obtain rfl : w' = w := Option.some.inj (hw''.symm.trans hw')
    exact kw'.symm.trans kw
  rw [serve_map, e₂]
  rw [k₁] at er
  refine ⟨?_, r.note, at_note er, k₀ ▸ x.passed, by simp [t.shut r (List.mem_of_getElem? er)]⟩
  simp only [out, kx]
  exact signHeld_valid c expandA H ag he
/-- **The game does not count this forgery**: under a random oracle the reviver's
chance is at most `2^-252`. -/
theorem reviver_uncounted {i : Party} (hi : i ≠ c) (ρ : Roles) :
    chance c e e' Fw D nm Mac prf expandA byOracle H C strong Set.univ
      (reviver (κ := κ) c D nm Mac prf expandA H i ρ) ≤ 1 / 2 ^ 252 := by
  have n₁ := (third_facts i c hi).1
  let K := pairAt c (across c (third i c))
  have e₁ : (across c (third i c), ·) <$> twoRuns ρ (revived (κ := κ) c D nm Mac prf expandA K (third i c) ρ) =
      opener ρ [third i c] (across c (third i c))
        (sample (unif Str32) >>= fun f => sample (unif (Party → κ.Coins)) >>= fun cs => pure (f, cs))
        (fun t => Bind.Witness.asks (.start ρ) >>= fun _ => pure t)
        (fun t shown =>
          let y := (shown.headD none).getD (.init c ρ t.1, t.2)
          (List.range 10).foldlM (fun u _ => shadowed c D nm Mac prf expandA K (third i c) t.2 y.2 u)
            (.init c ρ t.1, .init (third i c) ρ y.1.fresh, fun _ => (fun _ => none, none)) >>= fun u => pure (u.1, u.2.1)) := by
    simp only [opener, twoRuns, revived, List.mapM_cons, List.mapM_nil, LawfulMonad.bind_assoc, pure_bind, _root_.map_bind]
    rfl
  have calls {o : BindCall G κ L → Bool} {l b : ℕ} hl hb h := quiet_calls (F := F) (M := M) (W := .plain H expandA) c
    (out := fun u pk => ([], signHeld c H u pk))
    (Prog.Calls.map (f := (across c (third i c), ·)) (revive_calls c D nm Mac prf expandA (o := o) (l := l) (b := b) hl hb h K (third i c) ρ))
  have a := opened_one c e e' Fw D nm Mac prf expandA byOracle H C strong ρ n₁ ((across_at c _ n₁).trans (if_pos rfl)) _ _ _ _ 2
    (e₁ ▸ calls (l := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl) fun _ _ => rfl)
  rw [← e₁] at a
  have b := rare' H expandA G κ F M e e' L L' C D nm Mac Fw prf c strong (reviver (κ := κ) c D nm Mac prf expandA H i ρ) 20 4320
    ⟨calls (l := 0) (b := 1) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl) fun _ _ => rfl,
      calls (l := 1) (b := 0) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl) fun _ _ => rfl⟩
  exact a.trans ((add_le_add_left b _).trans (by norm_num))
end Nunatak.Whole.Bound.Witness
