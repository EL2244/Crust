import Nunatak.Whole.Late.Main
import Nunatak.Whole.Bound.Witness.Late
/-! # The forger for one instance keeps a win, and gains none

No forger here makes a signing request, so the simulated run is not shown under a batch. -/
noncomputable section
namespace Nunatak.Whole.Late.Witness
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
open Nunatak.Engine.Keygen.Bind (byOracle byFunction)
open Nunatak.Whole.Bytes (Both wired)
open Nunatak.Whole.Bound (BindCall BindReply paired pairAt Kept pairs collides binding)
open Nunatak.Whole.Bound.Witness (across follower win_single met pairs_one)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option exponentiation.threshold 1024
set_option maxRecDepth 8000
variable {G : FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} (c : Party) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
  (Fw : PairKey → Sid → Engine.Wire.Record F M L) (D : Keygen.Wire.Code G L') (nm : Str64 → Bytes → Str64)
  (Mac : Str32 → Bytes → Keygen.Wire.Tag) (prf : PairKey → Name → Both L L' × KRec G) (expandA : Rho → Mat)
  (dg : Bind.Digest G κ) (H : Bytes → Out) (C : Engine.Wire.Code F M L)
open Nunatak.Engine.Keygen.Bind (draws)
section Reach
variable (pk : Nunatak.Key) (j a : ℕ) (spare : Keygen.Run G κ (Both L L')) {α : Type}
/-- The instance of party `c + 1` in run `j` passed its check. -/
def Passed (s : Instances G κ L L') : Prop := ∃ r, s[j]? = some r ∧ (r.note.passed (c + 1)).isSome
/-- A delivery that could give that instance another partner than run `a`. -/
def stray : BindCall G κ L → Bool
  | .inr (.deliver k i _ _ _ src _) => decide ((i = c + 1 ∧ k = j ∧ src ≠ some a) ∨ (i = c + 2 ∧ src = some j ∧ k ≠ a))
  | _ => false
theorem partner_eq (s : Instances G κ L L') (x) (hx : stray c j a x = false) {b} (h : partner c j s x = some b) : b = a := by
  rcases x with x | ρ | ⟨k, i, bad, peer, d, src, xs⟩ | _ | _ | _ | _
  all_goals try (simp [partner] at h; done)
  simp only [partner] at h
  simp only [stray, decide_eq_false_iff_not, not_or] at hx
  split_ifs at h with h1 h2 h3
  · by_contra ne; exact hx.1 ⟨h2.1, h2.2, fun e => ne (Option.some.inj (h.symm.trans e))⟩
  · by_contra ne; exact hx.2 ⟨h3.1, h3.2, fun e => ne ((Option.some.inj h).symm.trans e)⟩
theorem mark_passed (s : Instances G κ L L') (r i bad peer d src o u) :
    Leaves (fun z => z.2.note.passed = r.note.passed ∨ ((r.run.party i).stage = 2 ∧ Bind.Checks c s r i d src ∧
      z.2.note.passed = update r.note.passed i src)) (Bind.mark c dg s r i bad peer d src o u) := by
  unfold Bind.mark
  dsimp only
  split
  · split
    · exact Whole.leaves_bind (P := fun _ => True) (Whole.leaves_all (fun _ => trivial) _) fun g _ => Or.inl rfl
    · exact Or.inl rfl
  · show _ ∨ _
    dsimp only
    split_ifs with h1 h2
    exacts [.inl rfl, .inr ⟨h2.1, h2.2, rfl⟩, .inl rfl]
theorem stays (s : Instances G κ L L') (x) (h : partner c j s x = none) (hs : ¬ Passed c j s) :
    Leaves (fun y => ¬ Passed c j y.2) (Bind.hostOn c D nm Mac prf expandA dg (fun _ => draws) x s) := by
  have set (k : ℕ) (r r' : Bind.Run G κ (Both L L')) (e : s[k]? = some r)
      (w : k = j → r'.note.passed (c + 1) = r.note.passed (c + 1)) : ¬ Passed c j (s.set k r') := by
    rintro ⟨t, et, pt⟩
    by_cases kj : k = j
    · subst kj
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1] at et
      obtain rfl := Option.some.inj et
      exact hs ⟨r, e, w rfl ▸ pt⟩
    · rw [List.getElem?_set_ne kj] at et
      exact hs ⟨t, et, pt⟩
  rcases x with x | ρ | ⟨k, i, bad, peer, d, src, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩
  · exact Whole.leaves_map _ (Whole.leaves_all (fun _ => hs) _)
  · refine Whole.leaves_map _ (Whole.leaves_all (fun w => ?_) _)
    rintro ⟨t, et, pt⟩
    rcases lt_or_ge j s.length with l | l
    · rw [List.getElem?_append_left l] at et
      exact hs ⟨t, et, pt⟩
    · rw [List.getElem?_append_right l] at et
      have := List.mem_of_getElem? et
      obtain rfl := List.mem_singleton.1 this
      simp [Bind.blank] at pt
  · simp only [Bind.hostOn]
    rcases e : s[k]? with _ | r
    · exact hs
    dsimp only
    split
    · exact hs
    next nd =>
    refine Whole.leaves_bind (P := fun _ => True) (Whole.leaves_all (fun _ => trivial) _) fun y _ =>
      Whole.leaves_map _ (Whole.leaves_mono (mark_passed c dg s r i bad peer d src _ _) fun z hz => set k r _ e fun kj => ?_)
    rcases hz with hz | ⟨st, ch, hz⟩
    · rw [hz]
    · rw [hz]
      by_cases ic : i = c + 1
      · exfalso
        simp only [partner] at h
        rw [if_pos ⟨r, e, fun x => nd (.inr x), st, ch⟩, if_pos ⟨ic, kj⟩] at h
        have := ch.2
        rw [h] at this
        simp [Bind.named] at this
      · exact update_of_ne (Ne.symm ic) _ _
  · exact hs
  · exact hs
  · exact hs
  · simp only [Bind.hostOn]
    rcases e : s[k]? with _ | r
    · exact hs
    dsimp only
    split
    · exact hs
    · exact set k r _ e fun _ => rfl
/-- If the instance passes its check in the real game, the reduction for it has fixed its partner. -/
theorem reach (p : Bind.Adversary G κ (Raw L) α) (hp : p.Calls (stray c j a) 0) (s : Instances G κ L L') (hs : ¬ Passed c j s) :
    ((fun y => Passed c j y.2) <$> p.serve (Bind.hostOn c D nm Mac prf expandA dg fun _ => draws) s).Below
      ((fun y => ∃ u, y.2 = .inr (Nat.pair j a, u)) <$>
        p.serve (waitingOn c D nm Mac prf expandA dg pk j spare fun _ => draws) (.inl s)) := by
  induction p using Prog.induction_do generalizing s with
  | hp b => exact Prog.Below.pure fun h => absurd h hs
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind]
    exact Prog.Below.right _ fun b => ih b (hp b) s hs
  | hc x k ih =>
    simp only [serve_seq, serve_call, _root_.map_bind]
    rcases e : partner c j s x with _ | b
    · simp only [waitingOn, e, bind_map_left]
      intro σ h u
      rw [mean_lawWith_seq, mean_lawWith_seq]
      exact mean_mono _ fun r hr => ih r.1.1 ((hp.2 _).mono (Nat.sub_le _ _)) r.1.2
        (lawWith_leaves (stays c D nm Mac prf expandA dg j s x e hs) u r hr) σ h r.2
    · obtain rfl := partner_eq c j a s x (by simpa using hp.1) e
      refine (Whole.below_true _).trans (Whole.below_of_leaves.1 ?_)
      refine Whole.leaves_bind (P := fun y => ∃ u, y.2 = Sum.inr (Nat.pair j b, u)) ?_ fun y hy =>
        Whole.leaves_map _ (Whole.leaves_serve (Inv := fun t : Waiting G κ L L' => ∃ u, t = Sum.inr (Nat.pair j b, u)) (fun x t ht => ?_) _ hy)
      · simp only [waitingOn, e]
        exact Whole.leaves_map _ (Whole.leaves_all (fun _ => ⟨_, rfl⟩) _)
      · obtain ⟨u, rfl⟩ := ht
        exact Whole.leaves_map _ (Whole.leaves_all (fun _ => ⟨_, rfl⟩) _)
end Reach

open Nunatak.Engine.Keygen.Bind.Witness (give plays carried twoRuns)
open Nunatak.Whole.Bound.Witness (follow follow_then fold_calls plays_calls twoRuns_calls via_guard follow_calls)
theorem at_one (k : ℕ) : pairAt c k (c + 1) = k.unpair.1 := if_pos rfl
theorem at_two (k : ℕ) : pairAt c k (c + 2) = k.unpair.2 := if_neg ((by decide : ∀ c : Party, c + 2 ≠ c + 1) c)
theorem follow_straight (a : Party) (ρ : Roles) : (follow (κ := κ) c D nm Mac prf expandA a ρ).Calls
    (stray c (across c a).unpair.1 (across c a).unpair.2) 0 := by
  have n : c + 1 ≠ c + 2 := (by decide : ∀ c : Party, c + 1 ≠ c + 2) c
  have one (cs : Party → κ.Coins) (u) : (Bind.Witness.carry (Yb := Raw L) c D nm Mac prf expandA (pairAt c (across c a)) cs u).Calls
      (stray c (across c a).unpair.1 (across c a).unpair.2) 0 := by
    refine Prog.Calls.bind_le (a := 0) (b := 0) (Prog.Calls.call_zero ?_ 0).map (fun _ => Prog.Calls.bind_le (a := 0) (b := 0)
      (Prog.Calls.call_zero ?_ 0).map (fun _ => ?_) le_rfl) le_rfl
    · simp [stray, at_one, at_two, n]
    · simp [stray, at_one, at_two, n.symm]
    · exact (plays_calls D nm Mac prf expandA (l := 0) (fun _ => le_rfl) ..).bind_le (b := 0) (fun _ => Prog.Calls.pure _ _) le_rfl
  exact twoRuns_calls (o := stray c (across c a).unpair.1 (across c a).unpair.2) (m := 0) ρ fun f cs =>
    Prog.Calls.map ((fold_calls (one cs) (List.range 10) _).mono (by simp))
theorem below_served {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {p p' : Prog Q R Prop} (h : p.Below p')
    (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : (Prod.fst <$> p.serve k s).Below (Prod.fst <$> p'.serve k s) := fun ω g u => by
  rw [mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve]
  exact h _ _ _
theorem step {Q Q' Q'' σ τ α β : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (p : Prog Q R α)
    (W : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) (V : (x : Q') → τ → Prog Q'' R'' (R' x × τ)) (t : τ) (f : α → β)
    (g : (β × σ) × τ → Prog Q'' R'' Prop) (In : σ → Prop) (hg : ∀ x s t, In s → Leaves id (g ((f x, s), t))) :
    (Prod.fst <$> ((fun y => In y.2) <$> p.serve W s).serve V t).Below (((f <$> p).serve W s).serve V t >>= g) := by
  rw [serve_map, serve_map, serve_map, Functor.map_map, bind_map_left, ← bind_pure_comp]
  refine Prog.Below.right _ fun y => ?_
  by_cases hy : In y.1.2
  · exact Whole.below_of_leaves.1 (hg _ _ _ hy)
  · exact (Prog.Below.pure (P' := False) hy).trans (Whole.false_below _)
variable [EarlyRule] (strong : Bool)
theorem second_pure (a s piece keys) (y : Bytes × Sig) : Whole.second c Fw H expandA C e e' strong a s piece keys (pure y) =
    pure (Whole.won H strong (.of a (image a.2 s)) ((y, [], False), False)) := by
  have e₁ := Whole.batches_shut (O := Empty) (RO := fun _ => Unit) c Fw H expandA C a s piece keys (pure y : Prog Empty (fun _ => Unit) (Bytes × Sig))
  unfold Whole.second
  refine (congrArg (fun p => aside _ (_ <$> Prog.serve _ p _)) e₁).trans ?_
  exact Whole.aside_pure ..
include e e' in
/-- **The forger for one instance keeps the win.** For the forger that follows key generation, on a pair from one run or two, `atRun` wins
the byte game with random records, but for the failures of ML-KEM. -/
theorem atRun_wins (hd : dg = byOracle ∨ ∃ f, dg = byFunction f) (a : Party) (ρ : Roles) : ∃ out, 1 - 3 * κ.fails ≤
    (World.plain H expandA).Pr (aside (fun _ => unif (Engine.Wire.Record F M L)) (Engine.Wire.openProg (.plain H expandA) (corrupt c) C Fw strong
      (atRun c D nm Mac prf expandA dg H (across c a).unpair.1 (follower (κ := κ) c D nm Mac prf expandA H a ρ out)))) := by
  let out (pk : Nunatak.Key) : Sig := epsilon fun σ => Whole.verdict H (.of pk.1 pk.2) [] σ
  refine ⟨out, ?_⟩
  let k := across c a
  let B := follower (κ := κ) (F := F) (M := M) c D nm Mac prf expandA H a ρ out
  have h0 := Whole.raw_le e e' (W := .plain H expandA) (corrupt c) C Fw strong (N := 0)
    (atRun_calls c D nm Mac prf expandA dg H B k.unpair.1 (fun _ _ _ => trivial))
  rw [Nat.cast_zero, zero_div, add_zero] at h0
  refine le_trans ?_ h0
  refine le_trans ?_ ((open_late c D nm Mac prf expandA dg e e' Fw H C strong B k.unpair.1).pr Env.closed).ge
  have r := follow_then c D nm Mac prf expandA dg hd a ρ (fun own => pure own)
    (fun _ N => ∃ n, N[k.unpair.1]? = some n ∧ (n.passed (c + 1)).isSome) fun own s _ w => by
      obtain ⟨r, er, x⟩ := w.2 _ (Control.parties c).1
      rw [at_one] at er
      exact ⟨r.note, Bind.at_note er, by rw [x]; rfl⟩
  rw [bind_pure, Bind.chance_eq, Whole.pr_random] at r
  refine r.trans (Prog.Below.pr (Q := Empty) (R := fun _ => Unit) (p' := sample (Whole.keyLaw expandA) >>= fun v =>
    opening c D nm Mac prf expandA dg H B v k.unpair.1 >>= finish c D nm Mac prf expandA dg e e' Fw H C strong B v k.unpair.1) ?_ Env.closed)
  refine (Prog.Below.of_same (Prog.Same.sample_const (Whole.keyLaw expandA) _).symm).trans (Whole.below_sample _ fun v hv => ?_)
  rw [opening, LawfulMonad.bind_assoc]
  refine Prog.Below.trans ?_ (Prog.Below.of_same (Keygen.Bind.draws_same _).symm)
  refine (Prog.Below.of_same (Prog.Same.sample_const (unif (Bind.Draws κ)) _).symm).trans (Prog.Below.right _ fun spare => ?_)
  refine (below_served ((Prog.Below.map _ (B := fun y => Passed c k.unpair.1 y.2) fun y ⟨n, en, x⟩ => by
      obtain ⟨r, er, rfl⟩ := Bind.note_at en
      exact ⟨r, er, x⟩).trans
    (reach c D nm Mac prf expandA dg (v.1, image v.1.2 v.2) k.unpair.1 k.unpair.2 (Bind.started 1 spare) _
      (follow_straight c D nm Mac prf expandA a ρ) [] (by rintro ⟨r, er, -⟩; simp at er))) _ _).trans ?_
  have h : B.one = (fun _ => ((k, ()), [])) <$> follow c D nm Mac prf expandA a ρ := by
    refine (serve_still Bound.guard B.first []).trans ?_
    have h' : Prog.via Bound.guard ((fun _ => (k, ())) <$> follow (κ := κ) c D nm Mac prf expandA a ρ) = (fun _ => (k, ())) <$> follow c D nm Mac prf expandA a ρ := by
      rw [via_map, via_guard (follow_calls c D nm Mac prf expandA (l := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl) a ρ)]
    exact (congrArg _ h').trans (Functor.map_map ..)
  erw [h]
  refine step _ _ _ _ _ _ _ (fun t : Waiting G κ L L' => ∃ u, t = Sum.inr (Nat.pair k.unpair.1 k.unpair.2, u)) ?_
  rintro x t T ⟨u, rfl⟩
  rw [Nat.pair_unpair]
  have ok : Whole.verdict H (.of v.1 (image v.1.2 v.2)) [] (out (v.1, image v.1.2 v.2)) := by
    obtain ⟨a', s⟩ := v
    obtain ⟨ρ', -, hρ⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
    obtain ⟨s', hs', e1⟩ := (PMF.mem_support_map_iff _ _ _).1 hρ
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
    obtain ⟨σ, hσ⟩ := Nunatak.Witness.valid_exists H (ρ', expandA ρ') (s := s') (Stock.key_short hs') []
    exact epsilon_spec (p := fun σ => Whole.verdict H (.of (ρ', expandA ρ') (image (expandA ρ') s')) [] σ)
      ⟨σ, of_eq_true (Prog.ret.inj ((Whole.accepts_pure H _ _ _).symm.trans hσ))⟩
  have er : (atRun c D nm Mac prf expandA dg H k.unpair.1 B).rest
      (some ⟨k, (v.1, image v.1.2 v.2), ((0, (k, ()), u.1), []), u.2.1, u.2.2, T⟩) = pure ([], out (v.1, image v.1.2 v.2)) := by
    simp only [atRun, Bytes.bytesAt, Whole.toBytes]
    split
    · rfl
    · refine congrArg (fun p => Prod.fst <$> Prog.serve _ p _) (a₂ := pure ([], out (v.1, image v.1.2 v.2))) ?_
      exact (congrArg (aside _) (Whole.aside_pure ..)).trans (Whole.aside_pure ..)
  simp only [finish]
  erw [if_pos trivial, er, second_pure]
  refine Or.inl ⟨ok, ?_⟩
  cases strong <;> simp

include e e' in
/-- **The term of `Realizes` for that instance carries the win**: the simulator on `atRun` wins the signing game. -/
theorem game_term (hd : dg = byOracle ∨ ∃ f, dg = byFunction f) (a : Party) (ρ : Roles) (b : Budget) : ∃ out,
    1 - 3 * κ.fails - slipBound F b ≤ (World.plain H expandA).Pr (Protocol.game _ M strong (corrupt c) (sim _ (corrupt c) (Engine.Wire.seeds Fw)
      (Engine.Wire.toLink (corrupt c) C Fw
        (atRun c D nm Mac prf expandA dg H (across c a).unpair.1 (follower (κ := κ) c D nm Mac prf expandA H a ρ out))))) := by
  obtain ⟨out, h⟩ := atRun_wins c e e' Fw D nm Mac prf expandA dg H C strong hd a ρ
  refine ⟨out, ?_⟩
  have t := fun {o m} y => atRun_calls c D nm Mac prf expandA dg H (follower (κ := κ) (F := F) (M := M) c D nm Mac prf expandA H a ρ out)
    (across c a).unpair.1 (o := o) (m := m) (fun _ _ _ => trivial) y
  have h2 := random_le Engine.wireBounded' C Fw c strong _ (m := 0) (r := 0) (b := b) (fun y => ⟨t y, t y⟩)
    fun y => ⟨t y, t y, t y, t y, t y, t y, t y, t y, t y, t y⟩
  have z : Engine.Wire.linkLoss 0 0 = 0 := by simp [Engine.Wire.linkLoss]
  linarith

include e e' in
/-- **The stock forger of `Unforgeable` for that instance forges.** -/
theorem stock_term (hd : dg = byOracle ∨ ∃ f, dg = byFunction f) (a : Party) (ρ : Roles) (b : Budget) (P : ℕ) (hP : 6 ≤ P) : ∃ out,
    1 - 3 * κ.fails - slipBound F b ≤ (World.plain H expandA).euf65 true P (toStock (.plain H expandA) P (toOnline (.plain H expandA) (corrupt c)
      (sim _ (corrupt c) (Engine.Wire.seeds Fw) (Engine.Wire.toLink (corrupt c) C Fw
        (atRun c D nm Mac prf expandA dg H (across c a).unpair.1 (follower (κ := κ) c D nm Mac prf expandA H a ρ out)))))) := by
  obtain ⟨out, h⟩ := game_term c e e' Fw D nm Mac prf expandA dg H C false hd a ρ b
  refine ⟨out, ?_⟩
  have rq : (sim (.plain H expandA) (corrupt c) (Engine.Wire.seeds Fw) (Engine.Wire.toLink (corrupt c) C Fw
      (atRun c D nm Mac prf expandA dg H (across c a).unpair.1 (follower (κ := κ) c D nm Mac prf expandA H a ρ out)))).Requests 0 :=
    sim_requests (Engine.Wire.toLink_requests fun y => atRun_calls c D nm Mac prf expandA dg H
      (follower (κ := κ) (F := F) (M := M) c D nm Mac prf expandA H a ρ out) _
      (met c D nm Mac prf expandA H (κ := κ) (F := F) (M := M) a ρ out 0 0 0 b).2.2.2.2 y)
  have h2 := protocolUnforgeable65' H expandA M (corrupt c) 0 P _ rq hP
  simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, zero_div, add_zero] at h2
  linarith
omit [EarlyRule] in
theorem own_first (pk : Nunatak.Key) (j spare x) (t : Waiting G κ L L') (ht : ∀ k u, t = .inr (k, u) → k.unpair.1 = j) :
    Leaves (fun y => ∀ k u, y.2 = .inr (k, u) → k.unpair.1 = j) (waiting c D nm Mac prf expandA dg pk j spare x t) := by
  rcases t with s | ⟨k, u⟩
  · simp only [waiting]
    split
    · exact Whole.leaves_map _ (Whole.leaves_all (fun _ => nofun) _)
    · exact Whole.leaves_map _ (Whole.leaves_all (fun _ k u h => by cases h; simp) _)
  · exact Whole.leaves_map _ (Whole.leaves_all (fun _ k' u' h => by cases h; exact ht _ _ rfl) _)
/-- **No win for another instance.** If the forger always names a pair whose instance of party `c + 1` is not that of run `j`, the term of
`atRun j` in `Merges` is 0. -/
theorem other_zero (B : Whole.Forger (paired G κ L c) F M (.plain H expandA)) (j : ℕ) (hB : Leaves (fun r => r.1.unpair.1 ≠ j) B.first) :
    (World.plain H expandA).Pr (aside (fun _ => unif (Engine.Wire.Record F M L)) (Engine.Wire.openProg (.plain H expandA) (corrupt c) C Fw strong
      (atRun c D nm Mac prf expandA dg H j B))) = 0 := by
  have h1 : Leaves (fun r => r.1.1.unpair.1 ≠ j) B.one := Whole.leaves_served (P := fun r : ℕ × B.σ => r.1.unpair.1 ≠ j) hB _ _
  have h2 (pk) : Leaves (fun r => r.2.2 = none) ((atRun c D nm Mac prf expandA dg H j B).first pk) := by
    refine Whole.leaves_bind (P := fun _ => True) (Whole.leaves_all (fun _ => trivial) _) fun spare _ => ?_
    refine Whole.leaves_bind (Whole.leaves_served (Bind.leaves_and (Whole.leaves_served h1 _ _)
      (Whole.leaves_serve (Inv := fun t : Waiting G κ L L' => ∀ k u, t = .inr (k, u) → k.unpair.1 = j)
        (fun x t ht => own_first c D nm Mac prf expandA dg pk j spare x t ht) _ (fun _ _ h => by cases h))) _ _) ?_
    rintro ⟨⟨r, _ | ⟨k, t, st, ks⟩⟩, T⟩ ⟨a, b⟩
    · rfl
    · refine Whole.leaves_bind (P := fun _ => True) (Whole.leaves_all (fun _ => trivial) _) fun y _ => ?_
      show ite _ _ _ = none
      exact if_neg fun h : r.1.1 = k => a (by rw [h]; exact b _ _ rfl)
  refine le_antisymm ((Prog.Below.pr (Whole.below_of_leaves (P := False).2 ?_) _).trans_eq
    (by show ((World.plain H expandA).env.law (pure False) True).toReal = 0; rw [Env.law_pure]; simp)) (Env.pr_nonneg _ _)
  refine Whole.leaves_map _ (Whole.leaves_served (Whole.leaves_map _ (Whole.leaves_served (Whole.leaves_map _ (Whole.leaves_served ?_ _ _)) _ _)) _ _)
  refine Whole.leaves_bind (P := fun _ => True) (Whole.leaves_all (fun _ => trivial) _) fun a _ => ?_
  refine Whole.leaves_bind (P := fun _ => True) (Whole.leaves_all (fun _ => trivial) _) fun s _ => ?_
  refine Whole.leaves_bind (Whole.leaves_via (h2 _) _) ?_
  rintro ⟨named, keys, x⟩ (rfl : x = none)
  show ¬ ((_ ∧ _) ∨ Engine.Bad (RState.init F M) ∨ False)
  rintro (⟨hp, -⟩ | hp | hp)
  · have := hp.2
    simp [weight] at this
  · simp [Engine.Bad, RState.init] at hp
  · exact hp
end Nunatak.Whole.Late.Witness
