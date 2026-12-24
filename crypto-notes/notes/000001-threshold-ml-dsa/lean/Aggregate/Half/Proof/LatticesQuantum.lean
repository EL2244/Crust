import Aggregate.Half.Proof.Lattices
import Fips204.Proof.LatticesQuantum

/-! # Relaxed unforgeability from the lattice problems, for quantum forgers -/

noncomputable section
namespace Aggregate.Half
open Classical Common Fips204 Fips204.Derived
open scoped ENNReal
set_option maxRecDepth 10000
variable {G : Bytes → ℕ → Fin 256} {b : Bound} {B : Caller} {v : Gains} {N : ℕ}

/-- Gains pass to a program that answers the adversary's calls by fixed routines and then goes on. -/
theorem bounds_via {I I' Q Q' α α' : Type} {R : Q ⊕ Bytes → Type} {R' : Q' → Type} {o' : Q' → Bool}
    {A : I → Prog (Q ⊕ Bytes) R α} (inp : I' → I) (g : ∀ x, Prog Q' R' (R x)) (fin : I' → α → Prog Q' R' α') (i₀ : I') {c n₀}
    (hw : ∀ y k, Hop.Weigh o' k ((g (.inl y)).via Hops.lift) (c k)) (hm : ∀ m, (g (.inr m)).Calls o' 0)
    (hf : ∀ i a, (fin i a).Calls o' n₀) (hS : Sends Sum.isLeft A N) (hv : v.Bounds Sum.isLeft A) :
    (v.under c n₀).Bounds o' fun i => (A (inp i)).via g >>= fin i := by
  let L : Layer I R α I' R' α' := ⟨I', Empty, Nothing, fun e => e.elim, fun i => (pure (inp i, i) : Prog Q' R' _).via Hops.lift,
    fun x s => ((·, s) <$> g x).via Hops.lift, fun a s => (fin s a).via Hops.lift⟩
  have run : L.run A = fun i => (A (inp i)).via g >>= fin i := funext fun i =>
    (congrArg (aside _) (Hop.via_play Hops.lift (pure (inp i, i)) (fun x s => (·, s) <$> g x) (fun a s => fin s a) A).symm).trans
      ((Hops.aside_lift _ _).trans ((congrArg (· >>= _) (Hops.serve_const (fun _ => rfl) _)).trans (Hops.seq_map ..)))
  refine run ▸ (Hop.passes _ _ _ _ _ _ _ _ L _ _ c ?_).1 ⟨i₀⟩ A v n₀ ((Hop.owns _ _ _ _ _ _ _ _ L _ _ A N hS).2.1 (fun _ _ => n₀) _
    ⟨fun _ => le_rfl, ?_, fun a s _ => (Hops.calls_lift (hf s a)).law⟩) hv
  · rintro (y | m) s hx
    exacts [⟨_, via_map .., hw y⟩, nomatch hx]
  · rintro (y | m) s n hx
    · exact absurd rfl hx
    · simpa only [Nat.zero_add] using spends_add (Hops.calls_lift (hm m).map) n₀
theorem law_seq {Q α β : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} (h : Law.Calls o p n)
    (h' : ∀ a, (f a).Calls o 0) : Law.Calls o (p >>= f) n := by
  induction p generalizing n with
  | ret a => exact law_mono (h' a).law (Nat.zero_le _)
  | draw l k ih => exact fun x hx => ih x (h x hx)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem sends_wrap (hB : Sends Sum.isLeft B N) : Sends Sum.isLeft (fun k : Bytes × Vector R 6 => (B k.1).via wrap) N := fun k => by
  have := law_via (g := wrap) (o := (!·.isLeft)) (o' := (!·.isLeft)) id
    (fun x => by rcases x with _ | _ <;> exact ⟨le_rfl, fun _ => trivial⟩) (hB k.1)
  rwa [id_map] at this
theorem told_near (ht : b.tries ≤ 13107) (hv : v.Bounds Sum.isLeft B) (hB : Sends Sum.isLeft B N)
    (h0 : ∀ μ, 0 ≤ μ → 0 ≤ (v.under id 4).hideX 1 (N + 2) μ ∧ 0 ≤ (v.under id 4).hideE 1 (N + 2) μ) :
    Common.Near (env0.Pr (told G b B call)) (env0.Pr (told G b B fresh)) (Hops.hopX (v.under id 4) N) (Hops.hopE (v.under id 4) N) := by
  have hS : Sends Sum.isLeft (teller G B) N := fun k => law_seq (sends_wrap hB k) fun _ =>
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
  rw [told_win hS, told_win hS, Hops.win_eq, Hops.win_eq]
  exact Hops.near_odd none true G (bounds_via (c := id) Prod.fst wrap (fun k f =>
    (check G k.1 f).via (fun y => call (R := Replies) (.inl y)) >>= fun w => pure (f.1, if w then [1] else [])) ([], default) (fun y k => ⟨rfl, le_rfl, fun _ => trivial⟩)
    (fun m => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => ⟨show 1 ≤ 4 by decide, fun _ => ⟨show 1 ≤ 3 by decide, fun _ =>
      ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩) hB hv) hS ht h0 id

theorem both_pure {α β : Type} {Rel : α → β → Prop} {p : PMF α} {c : β} (h : ∀ a ∈ p.support, Rel a c) : Both Rel 0 p (.pure c) :=
  ⟨fun _ _ _ hF => by rw [one_mul, add_zero, mean_pure]; exact mean_le _ fun a ha => hF _ _ (h a ha),
    fun _ _ _ hF => by rw [one_mul, add_zero, mean_pure]; exact le_mean _ fun a ha => hF _ _ (h a ha)⟩
/-- The last step of the game with fresh secrets. -/
def ending (G : Bytes → ℕ → Fin 256) (b : Bound) (f : Bytes × Loose) (s : Keys × RealLog) : LongProg Bool :=
  check G s.1.1.1 f >>= fun w => (decide ·) <$> judged G b s.1.1.1 ((f.1, if w then [1] else []), s.2)
theorem ending_until (hb : b.ball ≤ 256) {k : Key} (h : k.Fits G b) {K t u u'} (i : Agree true k K t u u')
    (f : Bytes × Loose) : Coupled (fun r r' => r.1.1 = true ∧ ¬ Bad b r.1.2 → r'.1) 1 0 (runL (ending G b f u.1.1) u.1.2 u.2)
      (Derived.run (Relaxed.accepts Derived.short (PK.of k.a (toVec k.t)) f.1 (algebraic f.2) >>= fun w =>
        pure (w ∧ f.1 ∉ u'.1.map Prod.fst)) u'.2) := by
  have told {w : Prop} {l T} : ∀ a ∈ (runL ((decide ·) <$> judged G b k.pk ((f.1, if w then [1] else []), u.1.1.2)) l T).support,
      a.1.1 = true → w ∧ f.1 ∉ u'.1.map Prod.fst := fun a ha e => by
    obtain ⟨x, hx, e'⟩ := mem_lawWith_map.1 (mem_runL ha)
    have := last_told x hx (of_decide_eq_true ((congrArg Prod.fst e').trans e))
    rwa [i.2.2.2.1, List.map_map] at this
  rw [ending, show u.1.1.1.1.1 = k.pk by rw [i.1]; rfl]
  by_cases l : f.2.1.length = 768
  swap
  · refine never _ (fun a ha c w => absurd ?_ l) _
    simp only [check, LawfulMonad.bind_assoc, pure_bind, runL_call, PMF.mem_support_bind_iff] at ha
    obtain ⟨_, -, _, -, _, -, o, -, ha⟩ := ha
    exact (told _ ha w.1).1.2.1
  simp only [check, Relaxed.accepts_eq, Ladder.digest_eq, LawfulMonad.bind_assoc, pure_bind, k.encode_eq, encode_algebraic l, ← i.2.1]
  refine (read_until (b := b) (Rel := fun a _ r' => a = true → r'.1) _ fun tr _ _ _ _ _ => ?_).1.mono
    (fun _ _ r w => r.elim (absurd · w.2) (· w.1)) le_rfl le_rfl
  rw [take_head _ (by norm_num)]
  refine read_until _ fun om _ _ _ _ _ => ?_
  rw [take_head _ (by norm_num)]
  refine read_until _ fun o _ _ _ _ _ => ?_
  rw [take_head _ (by norm_num)]
  refine read_until _ fun oc _ _ _ _ g => ?_
  exact both_pure fun a ha => .inr fun w => ⟨short_of hb h (g (first_length _ _)) (told a ha w).1, (told a ha w).2⟩
theorem fresh_search (hb : b.ball ≤ 256) (hs : b.bounded ≤ 1024) (hv : v.Bounds Sum.isLeft B)
    (hB : Sends Sum.isLeft B N) : env0.Pr (told G b B fresh) ≤ Relaxed.chance (world G b) b.tries (onIdeal B) +
      (matrixFails G b + keyFails b + max 0 (v.search 1 (N * (2 * b.tries + 1) + 9) (ballFails b))) := by
  let B₁ (k : Bytes × Vector R 6) := (B k.1).via wrap
  have hv₁ : (v.under id 0).Bounds Sum.isLeft B₁ := by
    simpa only [bind_pure] using bounds_via (c := id) (n₀ := 0) Prod.fst wrap (fun _ => pure) (([], default) : Bytes × Vector R 6)
      (fun y k => ⟨rfl, le_rfl, fun _ => trivial⟩) (fun m => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => trivial) hB hv
  have bad := bad_on b (f := firstG true G b) (h := hostG G b) (la := ending G b) (e := 8) (c := 2 * b.tries + 1) hv₁ (sends_wrap hB)
    (by rintro (y | M) s hx; exacts [⟨y, id, rfl⟩, nomatch hx]) (calls_firstG true G b)
    (by rintro (y | M) s hx; exacts [(hx rfl).elim, Prog.Calls.map (Prog.Calls.map (calls_realSign G b _ _))]) fun f s =>
      Prog.Calls.bind (a := 4) (b := 4) ⟨show 1 ≤ 4 by decide, fun _ => ⟨show 1 ≤ 3 by decide, fun _ =>
        ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩ fun w => Prog.Calls.map (by unfold judged; split; exacts [trivial, (calls_verifyP calls_pub _ _ _).map])
  have e : logHost Sum.isLeft (hostG G b) = hostL G b := funext fun x => funext fun s => by
    cases x <;> simp only [logHost, hostG, realOracle, hostL, serve_map, Functor.map_map, Sum.isLeft, if_true,
      Bool.false_eq_true, if_false]
  have play : env0.Pr (told G b B fresh) = (mean (Derived.run (Hop.play (firstG true G b) (hostG G b) (ending G b) B₁)
      fun _ => none) fun r => ind (r.1 = true)).toReal := by
    have : Hop.play (firstG true G b) (hostG G b) (ending G b) B₁ = (decide ·) <$> told G b B fresh := by
      rw [told_eq, Hop.play, firstG, bind_map_left, _root_.map_bind]
      refine congrArg _ (funext fun k => ?_)
      rw [← serve_abs (fun log => (k, log)) (h := realOracle G b k.2) (h' := hostG G b) (fun _ _ => rfl), bind_map_left,
        _root_.map_bind, host_fresh]
      exact congrArg _ (funext fun r => (_root_.map_bind ..).symm)
    rw [this, pr_run, Derived.run, Derived.run, mean_lawWith_map]
    simp only [decide_eq_true_eq]
  rw [show 1 + (N * (2 * b.tries + 1) + 8) = N * (2 * b.tries + 1) + 9 by omega] at bad
  rw [play, play_logged Sum.isLeft, ideal_run]
  refine of_back bad ?_
  simp only [onIdeal_eq]
  rw [logPlay, e, Hop.play, firstG, serve_map, Functor.map_map, bind_map_left, Derived.run, Derived.run, lawWith_seq, lawWith_seq,
    ← one_mul 1]
  refine (key_until hs).1.bind ?_
  rintro ⟨⟨_, l⟩, T⟩ _ ⟨k, K, t, h, hK, -, v, e, rfl⟩
  cases e
  dsimp only
  rw [k.image_eq, k.pkOf_eq, k.of_shown, serve_map, bind_map_left, serve_via fromIdeal, ← Derived.run, ← Derived.run, run_serve,
    run_serve, ← one_mul 1]
  refine (run_until (Inv := Agree true k K t) (B := fun u => Bad b u.1.2) (fun x s bad r hr => ?_) (fun x u u' i => ?_) _
    ⟨rfl, rfl, v, rfl, fun _ h => absurd h List.not_mem_nil⟩).1.bind fun r r' e => e.elim
      (fun bad => bad_back _ _ bad) fun ⟨e, i⟩ => e ▸ ending_until hb h i _
  · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact stay_host _ _ _ bad w hw
  unfold under
  rcases x with y | m <;> simp only [signer, fromIdeal, hostL, serve_map, serve_seq, serve_pure, serve_call, via_map, via_call,
    split, split_sign, Functor.map_map, bind_map_left]
  · have := twice (T := u'.2) y fun o o' => ((Fin.append (head o) (tail o') : Long), u'.1)
    simp only [append_head_tail, Derived.run] at this
    rw [this]
    exact hash_until i y id
  · exact sign_until' hb h hK i m id (Option.map encodeSig) fun s _ => rfl
theorem ideal_rules (hv : v.Bounds Sum.isLeft B) (hB : Sends Sum.isLeft B N) :
    Relaxed.chance (world G b) b.tries (onIdeal B) ≤ Ladder.stockBound (v.under (2 * ·) 0) b.tries N
      ((world G b).mlwe65 (Relaxed.toMlwe _ (simulated G b B)) + (world G b).stmsis65 (Relaxed.toStmsis _ (simulated G b B))) +
        irregular G b := by
  let g (x) := (wrap x).via fromIdeal
  have e : onIdeal B = fun k => (B (pkOf true k).1).via g >>= fun r => pure (r.1, algebraic r.2) :=
    funext fun k => (onIdeal_eq k).trans (congrArg (_ <$> ·) (via_via ..))
  refine Relaxed.byRules Bytes (fun _ => Tail) tails (matrixLaw G b) b.tries N (onIdeal B) _
    (e ▸ bounds_via (fun k => (pkOf true k).1) g (fun _ r => pure (r.1, algebraic r.2)) ((0, 0), 0)
      (fun y k => ⟨rfl, by omega, fun _ => ⟨rfl, by omega, fun _ => trivial⟩⟩) (fun m => ⟨le_rfl, fun _ => trivial⟩)
      (fun _ _ => trivial) hB hv) fun k => e ▸ law_via (g := g) _ (fun x => ?_) (hB _)
  rcases x with _ | _
  exacts [⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨le_rfl, fun _ => trivial⟩]

theorem Proof.fromLatticesQuantum (G) (b : Bound) : FromLatticesQuantum G b := fun q d h N 𝒜 hb hs ht u => by
  have hv := (Hop.meets _ _ _ _ _).2 𝒜 q d h u.1
  have n := told_near (G := G) ht hv u.2 fun μ hμ => by simp only [Gains.under, Gains.quantum]; constructor <;> positivity
  have i := fresh_search (G := G) hb hs hv u.2
  have j := ideal_rules (G := G) (b := b) (Quantum.Lifting.sharp_bounds u.1) u.2
  have x : Hops.hopX ((Gains.quantum q d h).under id 4) N = outer q d N := outer_eq (h := h)
  have e : Hops.hopE ((Gains.quantum q d h).under id 4) N + (matrixFails G b + keyFails b +
      max 0 ((Gains.quantum q d h).search 1 (N * (2 * b.tries + 1) + 9) (ballFails b))) = Fips204.inner G b q d (h + 4) N := by
    rw [← inner_eq]
    simp only [Hops.hopE, Gains.under, Gains.quantum, id]
    push_cast; ring_nf
  dsimp only
  rw [oracle_eq, ← x]
  exact chains.2.2.1 _ _ _ _ _ _ _ (by linarith) le_rfl n

section
open Common.Ladder _root_.Quantum Quantum.Lifting Function Fips204.Solver
theorem shadow_idealQ (𝒜 : Querier) : (onIdealQ 𝒜).shadow = onIdeal 𝒜.shadow :=
  (shadow_around ..).trans (funext fun k => congrArg (fun g => (fun r : Bytes × Loose => (r.1, algebraic r.2)) <$>
    (𝒜.shadow (pkOf true k).1).via g) (funext fun x => by cases x <;> rfl))
theorem counts_idealQ {𝒜 : Querier} {q d h N} (u : Fips204.Counts 𝒜 1 q d h N) : Fips204.Counts (onIdealQ 𝒜) 2 q d (2 * h) N := by
  refine counts_around _ ?_ ?_ ?_ _ u
  · rintro (y | m) hx
    exacts [⟨rfl, Nat.two_pos, fun _ => ⟨rfl, Nat.one_pos, fun _ => trivial⟩⟩, nomatch hx]
  · rintro (y | m)
    exacts [⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩,
      ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩]
  · rintro (y | m)
    exacts [⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩,
      ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩]
theorem solver_runs {β : Type} {𝒜 : Querier} {q d h N} (u₀ : Fips204.Counts 𝒜 1 q d h N)
    (last : Bytes × Relaxed.Forgery → Solver.Key → Prog _ Halves β) (stop : β) (m : ℕ) (hl : ∀ r s, Law.Calls (fun _ => true) (last r s) m) :
    (solver b last stop ((b.tries + 2) * N + 2 * h + m) 𝒜).Usual (fun _ => true) Solver.coded (4 * q) (4 * d) ((b.tries + 2) * N + 2 * h + m) ∧
    ∀ j, SameOnTables (fun _ => true) ((onIdeal 𝒜.shadow j).serve (simHost tails b.tries j) [] >>= fun r => last r.1 j)
      ((solver b last stop ((b.tries + 2) * N + 2 * h + m) 𝒜).shadow j) := by
  let c : Code Solver.Key IdealReplies (Bytes × Relaxed.Forgery) Solver.Key Halves β := ⟨Solver.Key × Written,
    fun k => pure (k, k, []), fun x s => (fun r => (r.1, s.1, r.2)) <$> simHost tails b.tries s.1 x s.2, fun r s => last r s.1⟩
  have u := counts_idealQ u₀
  have pw : Law.Pointwise Sum.isLeft (fun _ => true) 1 c.host := by
    rintro ((x | z) | m) s hx
    · cases e : s.2.lookup x with
      | none => exact ⟨.ask (.inl x) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, by
          simp only [c, simHost, Ladder.overlay, e]; rfl⟩
      | some y => exact ⟨.ret y.1, trivial, by simp only [c, simHost, Ladder.overlay, e]; rfl⟩
    · exact ⟨.ask (.inr z) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    · simp at hx
  have own (k : Solver.Key) : Law.Own Sum.isLeft (fun _ => true) c.host ((onIdealQ 𝒜).shadow k) (k, [])
      ((b.tries + 2) * N) := by
    refine own_of_calls (m := (!·.isLeft)) (fun x hx => by simpa using hx) ?_ (u.2 k) _
    rintro (x | m) s hx
    · simp at hx
    · exact Law.calls_map.2 (Nat.add_comm 2 b.tries ▸ calls_bind_add
        (law_calls (calls_digest (c := 1) _ _ (calls_overlay tails s.2))) fun _ => calls_attempts ..)
  obtain ⟨w, s₀⟩ := served_any (onIdealQ 𝒜) c (n₁ := 0) pw u.1
    (fun j => own j) (fun r s => hl r s.1)
  rw [show 0 + (b.tries + 2) * N + m + 1 * (2 * h) = (b.tries + 2) * N + 2 * h + m by omega] at w
  obtain ⟨c₁, s₁⟩ := trims _ _ _ _ _ _ _ _ _ _ stop w
  obtain ⟨c₂, s₂⟩ := unrolls _ _ _ _ _ _ (fun _ => true) _ Solver.coded 2 q d _ (fun y _ => Solver.coded_inj y) c₁
  refine ⟨c₂, fun j => ?_⟩
  have e : c.run (onIdealQ 𝒜).shadow j =
      ((onIdeal 𝒜.shadow j).serve (simHost tails b.tries j) [] >>= fun r => last r.1 j) := by
    rw [shadow_idealQ]
    exact (carried (simHost tails b.tries) j (onIdeal 𝒜.shadow j) [] fun r s => last r s.1).symm
  rw [← e]
  exact same_trans (fun τ g t _ => (s₀ j τ g t).trans (s₁ j τ g t)) (s₂ j)
theorem Proof.runs (G) (b : Bound) : Runs G b := fun q d h N 𝒜 u => by
  intro W F n M S
  have hk (y) : (W.hash y).Calls (fun _ => true) 1 := ⟨le_rfl, fun _ => trivial⟩
  obtain ⟨m1, m2⟩ := solver_runs (b := b) u (fun r k => Relaxed.accepts W.hash (.of k.1 k.2) r.1 r.2) False 4 fun r k =>
    law_calls ⟨show 1 ≤ 4 by decide, fun _ => ⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ =>
      ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
  obtain ⟨s1, s2⟩ := solver_runs (b := b) u (fun r k => (·, r.2) <$> digest W.hash (.of k.1 k.2) r.1) ([], 0, 0) 2
    fun r k => law_calls ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  exact ⟨⟨m1, fun k => (congrArg (SameOnTables _ · _) (Law.map_bind Prod.fst
      ((onIdeal 𝒜.shadow k).serve (simHost tails b.tries k) []) _)).mpr (m2 k)⟩,
    s1, fun k => (congrArg (SameOnTables _ · _) (Law.map_bind Prod.fst
      ((onIdeal 𝒜.shadow k).serve (simHost tails b.tries k) []) _)).mpr (s2 k)⟩
end

end Aggregate.Half
