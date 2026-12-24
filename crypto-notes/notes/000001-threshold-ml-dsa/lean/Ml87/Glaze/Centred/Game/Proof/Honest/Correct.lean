import Ml87.Glaze.Centred.Game.Proof.Honest.Block
import Ml87.Glaze.Centred.Game.Proof.Honest.Relay
import Ml87.Glaze.Centred.Game.Statement.HonestWhole
-- A copy of `Glaze.Centred.Game.Proof.Honest.Correct` at the constants of ML-DSA-87.
/-! # The honest run: the verifier accepts what Combine returns -/
noncomputable section
namespace Glaze.Game.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {σ α β : Type}

/-- The verdict of the stock verifier, for a fixed hash. -/
def accAt (H : Bytes → Out) (k : PK) (msg : Bytes) (s : Sig) : Prop :=
  (size (centred s.z) < 524288 - 120 ∧ s.ct = take 64 (H (muAt H k msg ++ w1Encode fun i =>
    useHint (s.h i) ((k.A.app s.z - scale (sampleInBall (H s.ct)) (scaleUp k.t1)) i)))) ∧ Common.weight s.h ≤ 75
theorem Reads.accepts {M : Type → Type 1} [Monad M] {D : ∀ {α : Type}, M α → α → Prop} (r : Reads M D) {H} {hash : Bytes → M Out}
    (h : ∀ x, D (hash x) (H x)) (k : PK) (msg : Bytes) (s : Sig) : D (accepts hash 75 k msg s) (accAt H k msg s) :=
  r.bind (r.bind (r.bind (r.digest h k msg) (r.bind (h _) (r.pure _))) (r.bind (h _) (r.pure _))) (r.pure _)
theorem combine_spec {k : Public} {p u z s} (hs : combine k u p z = some s) : s.ct = p.ct ∧ size (centred s.z) < 524288 - 120 ∧
    (fun i => useHint (s.h i) ((k.pk.A.app s.z - scale p.c (scaleUp k.pk.t1)) i)) = p.high ∧ Common.weight s.h ≤ 75 := by
  unfold combine at hs
  obtain ⟨ok, e⟩ := Option.ite_none_right_eq_some.1 hs
  cases e
  dsimp only [Public.pk, PK.of] at ok ⊢
  exact ⟨rfl, ok.1, funext ok.2.1, ok.2.2⟩
theorem combine_accepts {H R} {k : Public} {msg x p u z s} (hp : pickAt H R k (muAt H k.pk msg) x = some p) (hs : combine k u p z = some s) :
    accAt H k.pk msg s := by
  obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 hp
  obtain ⟨e, short, high, few⟩ := combine_spec hs
  have ct (o : Out) : take 64 o = List.ofFn (seedOf o) := List.ext_getElem
    (by rw [take, List.length_take, List.length_ofFn, List.length_ofFn]; rfl) fun i _ _ => by
      simp only [take, List.getElem_take, List.getElem_ofFn, seedOf]; rfl
  dsimp only at e high
  rw [← ct, ← e] at high
  exact ⟨⟨short, by rw [high, e]⟩, few⟩

variable {g : Table Γ} {J : Job Γ} {pub : Public × Pair}
theorem any (p : PMF α) : Cpl (fun _ _ => True) p (.pure ()) := Coupled.of_forall _ fun _ _ _ => trivial
/-- Each result is a valid signature or none. -/
def Valid (g : Table Γ) (J : Job Γ) (pub : Public × Pair) (p : PMF (Option Sig × σ)) : Prop :=
  Cpl (fun r _ => ∀ s ∈ r.1, accAt g.H pub.1.pk J.M s) p (.pure ())
theorem valid_round {O RO} {𝒮 : Scheme (types Γ) O RO} {h : (x : Act 𝒮) → σ → PMF (x.Ans × σ)} [Zero α] {x} {read : 𝒮.Out → Option α}
    {f : (Party Γ.ρ → α) → Lead 𝒮 Sig} {s} (rest : ∀ v s, Valid g J pub (lawWith h (f v).run s)) :
    Valid g J pub (lawWith h (J.round x read >>= f).run s) :=
  round_skip (any _) (fun _ _ _ _ _ => Coupled.pure fun _ e => by cases e) fun _ s v _ _ => rest v s
variable {h : (x : Act (scheme Γ)) → σ → PMF (x.Ans × σ)} (oracle : ∀ y s, h (.oracle y) s = .pure (g y, s))
include oracle
theorem valid_block (b s) : Valid g J pub (lawWith h (J.block pub b).run s) := by
  refine valid_round fun cm s => valid_round fun seeds s => valid_round fun os s => ?_
  have ro := reads_option h s
  have hash (x : Bytes) : lawWith h (act (𝒮 := scheme Γ) (.oracle (.inl x))).run s = .pure (some (g.H x), s) := by
    change (h _ s).bind _ = _; rw [oracle, PMF.pure_bind]; rfl
  rw [run_bind, lawWith_seq, ro.digest hash, PMF.pure_bind, Option.elim_some, run_bind, lawWith_seq,
    ro.each fun n => ro.bind (ro.members (v := fun j => g.G (.cellPad J.id j b (seeds j) n)) fun j _ => by
      change (h _ s).bind _ = _; rw [oracle, PMF.pure_bind]; rfl) (ro.steered hash ..), PMF.pure_bind, Option.elim_some]
  split
  · rename_i n p hf
    obtain ⟨m, -, hm⟩ := List.exists_of_findSome?_eq_some hf
    split_ifs at hm
    obtain ⟨p', hp, eq⟩ := Option.map_eq_some_iff.1 hm
    cases eq
    refine valid_round fun _ s => valid_round fun z s => ?_
    cases hc : combine pub.1 pub.2 p (∑ i ∈ J.S, z i) with
    | none => exact Coupled.pure fun _ e => by cases e
    | some x => exact Coupled.pure fun _ e => by cases e; exact combine_accepts hp hc
  · exact Coupled.pure fun _ e => by cases e
theorem valid_blocks (l : List ℕ) (s) : Valid g J pub (lawWith h (l.firstM (J.block pub)).run s) := by
  induction l generalizing s with
  | nil => exact Coupled.pure fun _ e => by cases e
  | cons b l ih =>
    change Cpl _ (lawWith h ((J.block _ b).run >>= _) s) _
    rw [lawWith_seq]
    refine Cpl.skip (valid_block oracle b s) ?_
    rintro ⟨_ | x, s⟩ e
    · exact ih s
    · exact Coupled.pure e
omit oracle

section Game
variable {O : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO} (G : (x : O) → RO x) (M : Model 𝒮)
theorem carried_oracle (code S y u) : under (game G M) (carry code S) (.oracle y) u = .pure (G y, u) := by
  simp only [under, carry, lawWith_map, game, Model.answer, fixed_map, call, fixed, lawWith, PMF.pure_map, PMF.pure_bind]
theorem game_pub (x) (c : Config 𝒮) : ∀ r ∈ (game G M x c).support, r.2.log.pub = c.log.pub := by
  cases x <;> simp only [game, Model.answer] <;> (try split_ifs) <;>
    simp only [fixed_map, fixed_bind, Pg.pure_eq, fixed_ret, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] <;>
    first | (rintro _ rfl; rfl) | (rintro _ ⟨_, -, rfl⟩; rfl) | (rintro _ ⟨_, -, _, -, rfl⟩; rfl)
/-- No valid run, no chance of a signature that the verifier refuses. -/
theorem never_refused (C S code) (K : Public × Pair → Prog (Act 𝒮) Act.Ans (Option Sig))
    (verify : ∀ pub s, fixed G (𝒮.verify pub pub.1.pk J.M s) = .pure (accAt g.H pub.1.pk J.M s))
    (valid : ∀ pub u, Valid g J pub (lawWith (under (game G M) (carry code S)) (K pub) u)) :
    fixed G (M.game C (returns J.M fun ok _ => ¬ ok) (carrying S K code)) True = 0 := by
  rw [PMF.apply_eq_zero_iff, Model.game, mem_support_fixed_bind]
  rintro ⟨⟨o, c⟩, hr, win⟩
  rw [Model.play, mem_support_fixed_bind] at hr
  obtain ⟨⟨pub, st, sh⟩, -, hr⟩ := hr
  simp only [fixed_serve] at hr
  obtain rfl : c.log.pub = pub := lawWith_inv (h := game G M) (Inv := fun c => c.log.pub = pub) (fun x c e r m => (game_pub G M x c r m).trans e) _ rfl _ hr
  change _ ∈ (lawWith (game G M) _ _).support at hr
  rw [carrying, lawWith_map, lawWith_serve', PMF.map_comp] at hr
  obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨_, ok⟩ := (valid _ _).support hr
  cases o with
  | none => simp [returns] at win
  | some s =>
    simp only [returns, Option.elim_some, fixed_map, verify, PMF.pure_map, PMF.mem_support_pure_iff, eq_iff_iff, true_iff] at win
    exact win (ok s (congrArg Prod.fst e))
end Game
/-- A result under random oracles is a result under some table. -/
theorem fixed_of_lazy {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) {a} (T) (h : a ∈ (lazy ν p T).support) :
    ∃ g, (∀ z v, T z = some v → g z = v) ∧ a ∈ (fixed g p).support := by
  induction p generalizing T with
  | ret b => exact ⟨fun z => (T z).getD (ν z).support_nonempty.some, fun z v e => by simp only [e]; rfl, h⟩
  | draw l k ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    exact (ih b T h).imp fun g e => ⟨e.1, (PMF.mem_support_bind_iff ..).2 ⟨b, hb, e.2⟩⟩
  | ask z k ih =>
    rw [lazy] at h
    split at h
    · rename_i v e
      exact (ih v T h).imp fun g e' => ⟨e'.1, by rw [fixed, e'.1 z v e]; exact e'.2⟩
    · rename_i e
      obtain ⟨v, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
      refine (ih v _ h).imp fun g e' => ⟨fun y w i => e'.1 y w ?_, by rw [fixed, e'.1 z v (update_self ..)]; exact e'.2⟩
      rwa [update_of_ne fun j => by subst j; cases e.symm.trans i]
theorem zero_of_fixed {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V Prop)
    (h : ∀ g, fixed g p True = 0) : (Env.random ν).Pr p = 0 ∧ ∀ g, (Env.fixed g).Pr p = 0 :=
  ⟨by rw [Env.Pr, Env.law_random, not_not.1 fun m => let ⟨g, _, m⟩ := fixed_of_lazy ν p _ m; m (h g)]; rfl,
    fun g => by rw [Env.Pr_fixed, h]; rfl⟩

theorem valid_lead {h : (x : Act (scheme Γ)) → σ → PMF (x.Ans × σ)} (oracle : ∀ y s, h (.oracle y) s = .pure (g y, s)) (s) :
    Valid g J pub (lawWith h (J.lead pub).run s) := valid_round fun _ u => valid_round fun _ u => by
  rw [run_bind, lawWith_seq]
  refine Cpl.skip (any _) ?_
  rintro ⟨_ | _, u⟩ -
  · exact Coupled.pure fun _ e => by cases e
  · exact valid_round fun _ u => valid_blocks oracle _ u
theorem correct : Correct := fun Γ Qa Qs C J => zero_of_fixed _ _ fun g => never_refused (g := g) g _ C _ _ _
  (fun _ _ => (reads_fixed g).accepts (fun _ => rfl) ..) fun _ u => valid_lead (carried_oracle g _ _ _) u

/-- The part of a table of the pool's world that the blocks read. -/
def lower (G : (y : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) → Hashes₂ Γ y) : Table Γ | .inl x => G (.inl x) | .inr z => G (.inr (.inl z))
theorem valid_lead₂ {step} {G} {h : (x : Act (pooled step)) → σ → PMF (x.Ans × σ)} (oracle : ∀ y s, h (.oracle y) s = .pure (G y, s)) (last s) :
    Valid (lower G) J pub (lawWith h (J.lead₂ pub last).run s) := valid_round fun _ u => by
  rw [run_bind, lawWith_seq]
  refine Cpl.skip (any _) ?_
  rintro ⟨_ | _, u⟩ -
  · exact Coupled.pure fun _ e => by cases e
  refine valid_round fun _ u => valid_round fun _ u => valid_round fun _ u => valid_round fun _ u => valid_round fun _ u =>
    valid_round fun _ u => valid_round fun _ u => ?_
  change Cpl _ (lawWith h (Prod.fst <$> Prog.serve _ _ _) u) _
  rw [lawWith_map, lawWith_serve', PMF.map_comp]
  refine Cpl.map_left (valid_blocks (h := under h boarded) (fun y s => ?_) _ _)
  rcases y with y | y <;> simp only [under, boarded, lawWith_map, lawWith_call, oracle, PMF.pure_map] <;> rfl
theorem correct₂ : Correct₂ := fun Γ Qa Qs Qr C J last => zero_of_fixed _ _ fun G => never_refused (g := lower G) G _ C _ _ _
  (fun _ _ => (reads_fixed G).accepts (fun _ => rfl) ..) fun _ u => valid_lead₂ (step := step₂) (carried_oracle G _ _ _) last u
/-- The part of a table of the whole protocol that the steps over the board read. -/
def middle (G : (y : Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) → Hashes₃ Γ y) : (y : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) → Hashes₂ Γ y
  | .inl x => G (.inl x) | .inr z => G (.inr (.inl z))
theorem opened_oracle {G} {h : (x : Act (scheme₃ Γ)) → σ → PMF (x.Ans × σ)} (oracle : ∀ y s, h (.oracle y) s = .pure (G y, s)) (y s) :
    under h opened (.oracle y) s = .pure (middle G y, s) := by
  rcases y with y | y
  · change PMF.map _ (lawWith h ((·, s.1) <$> call (Q := Act (scheme₃ Γ)) (.oracle (.inl y))) s.2) = _
    rw [lawWith_map, lawWith_call, oracle, PMF.pure_map, PMF.pure_map]; rfl
  · change PMF.map _ (lawWith h ((·, s.1) <$> call (Q := Act (scheme₃ Γ)) (.oracle (.inr (.inl y)))) s.2) = _
    rw [lawWith_map, lawWith_call, oracle, PMF.pure_map, PMF.pure_map]; rfl
theorem valid_lead₃ {G} {h : (x : Act (scheme₃ Γ)) → σ → PMF (x.Ans × σ)} (oracle : ∀ y s, h (.oracle y) s = .pure (G y, s)) (last m s) :
    Valid (lower (middle G)) J pub (lawWith h (Prod.fst <$> (J.lead₂ (step := step₂) pub last).run.serve opened m) s) := by
  have := valid_lead₂ (J := J) (pub := pub) (step := step₂) (G := middle G) (h := under h opened) (opened_oracle oracle) last (m, s)
  rw [Valid, lawWith_map, lawWith_serve', PMF.map_comp]
  exact Cpl.map_left this
theorem correct₃ : Correct₃ := fun Γ Qa Qs Qr C J last => zero_of_fixed _ _ fun G => never_refused (g := lower (middle G)) G _ C _ _ _
  (fun _ _ => (reads_fixed G).accepts (fun _ => rfl) ..) fun _ u => valid_lead₃ (carried_oracle G _ _ _) last _ u
theorem anyReplies : AnyReplies := fun _ _ last => by
  refine ⟨fun g _ _ _ s o r hr x hx => ?_, fun g _ _ _ s o r hr x hx => ?_, fun g _ _ _ s o r hr x hx => ?_⟩ <;>
    refine ((reads_fixed g).accepts (fun _ => rfl) ..).trans (congrArg PMF.pure (eq_true ?_))
  · exact ((valid_lead o s).support hr).choose_spec x hx
  · exact ((valid_lead₂ o last s).support hr).choose_spec x hx
  · exact ((valid_lead₃ o last _ s).support hr).choose_spec x hx

end Glaze.Game.Run
