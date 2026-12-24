import Sylvanite.Proof.Math.Final.Defined
import Sylvanite.Proof.Math.Final.Closed
import Sylvanite.Proof.Math.Final.SecureLeak
/-! What follows from liveness: POPRIV1 with each output shown, and few refusals by the simulator. -/
open ENNReal
namespace Sylvanite.Final
open Model Privacy
open _root_.Sylvanite.Comp hiding pure
namespace Scheme
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α : Type} {H : ∀ q, R q}
  (S : Scheme Q R Leak) (ok : Bytes → List Bytes → Prop)

/-- Blind refuses what is not admissible, and admissibility depends on lengths. -/
structure Refusing (H : ∀ q, R q) : Prop where
  blind : ∀ ck t xs, ¬ ok t xs → ∀ o, May H (S.blind ck t xs) o → o.2 = none
  lens : ∀ t xs ys, SameLengths xs ys → ok t xs → ok t ys

def apart : ∀ q : Pop1, q.Ans Leak → Pop1.Each Leak q
  | .srv _, r => r
  | .trans .., r => r.map fun o => (o.1, o.2.1, o.2.2.map Prod.fst, o.2.2.map Prod.snd)

noncomputable def minded (q : Srv) (s : Alive × S.Servers) : Comp Q R (q.Ans Leak × Alive × S.Servers) :=
  (fun o => (o.1, S.next ok s.1 q o.1, o.2)) <$> S.servers q s.2

theorem serve_watch (A : M.Adv Srv (Srv.Ans Leak) α) (s : Alive × S.Servers) :
    serve S.servers (wrap (S.watch ok) A s.1) s.2 =
      (fun o => ((o.1, o.2.1), o.2.2)) <$> serve (S.minded ok) A s :=
  serve_wrap_of _ _ _ (fun q s => by simp [watch, next, minded]) A _ _

theorem fst_watch (A : M.Adv Srv (Srv.Ans Leak) α) (a) :
    Prod.fst <$> wrap (S.watch ok) A a = A := by
  induction A generalizing a with
  | pure x => rfl
  | query q k ih =>
    rcases q with q | q <;> exact congrArg (Comp.query _) (funext fun _ => ih _ _)
  | sample p k ih => exact congrArg (Comp.sample _) (funext fun _ => ih _ _)

theorem real_minded (A : M.Adv Srv (Srv.Ans Leak) α) :
    S.real A = M.run (Prod.fst <$> serve (S.minded ok) A ({}, {})) := by
  conv_lhs => rw [← S.fst_watch ok A {}]
  rw [real, serve_map, S.serve_watch ok A ({}, {})]; simp

/-- A pair of sessions, with the answer `g`. -/
noncomputable def twice {F : Pop1 → Type} (f : ∀ q : Srv, q.Ans Leak → F (.srv q))
    (z : ∀ i t x y, F (.trans i t x y)) (g : ∀ i t x y, (Srv.session i t x true).Ans Leak →
      (Srv.session i t x true).Ans Leak → F (.trans i t x y)) (b : Bool) :
    ∀ q : Pop1, Unit × Alive × S.Servers → Comp Q R (F q × Unit × Alive × S.Servers)
  | .srv q, s => (fun o => (f q o.1, (), o.2)) <$> S.minded ok q s.2
  | .trans i t x₀ x₁, s => if ¬ SameLengths x₀ x₁ then pure (z .., s) else
    S.minded ok (.session i t (if b then x₁ else x₀) true) s.2 >>= fun r =>
      (fun r' => (g i t x₀ x₁ r.1 r'.1, (), r'.2)) <$>
        S.minded ok (.session i t (if b then x₀ else x₁) true) r.2

variable {S ok}

theorem minded_facts {q s o} (m : May H (S.minded ok q s) o) :
    (s.1.failed → o.2.1.failed) ∧ (S.Fails ok s.1 q o.1 → o.2.1.failed) ∧
    (s.1.live = s.2.keys.map Option.isSome → o.2.1.live = o.2.2.keys.map Option.isSome) := by
  obtain ⟨o, mo, rfl⟩ := may_map m
  refine ⟨fun h => by simp [next, h], fun h => by simp [next, h], fun i => ?_⟩
  cases q with
  | key src =>
    obtain ⟨⟨seed, s'⟩, h1, h2⟩ := may_bind mo
    have e : s'.keys = _ := (newSeed_keys h1).1
    rcases seed with _ | seed
    · cases may_pure h2; simp [next, Alive.grow, e, i]
    · obtain ⟨k, -, h4⟩ := may_bind h2
      cases may_pure h4; simp [next, Alive.grow, e, i]
  | _ =>
    rcases early_keys (ks := fun _ => none) (S.early_none ▸ mo) with c | c
    exacts [c.2 ▸ i, by cases c.1]

theorem session_facts (h : S.Refusing ok H) {i t xs s o}
    (l : s.1.live = s.2.keys.map Option.isSome) (m : May H (S.minded ok (.session i t xs true) s) o) :
    o.2.1.live = s.1.live ∧ (o.2.1.failed ∨ (o.1.2.2.2.isSome ↔ s.1.live.getD i false ∧ ok t xs)) := by
  refine ⟨by obtain ⟨_, -, rfl⟩ := may_map m; rfl, ?_⟩
  by_cases c : s.1.live.getD i false ∧ ok t xs
  · rcases e : o.1.2.2.2 with _ | y
    exacts [.inl ((minded_facts m).2.1 ⟨c.1, c.2, .inr ⟨rfl, e⟩⟩), .inr (iff_of_true rfl c)]
  refine .inr (iff_of_false (fun e => c ?_) c)
  obtain ⟨o, mo, rfl⟩ := may_map m
  simp only [servers, onKey] at mo
  split at mo
  swap; · cases may_pure mo; cases e
  rename_i k hk
  refine ⟨by simp [l, hk], by_contra fun n => ?_⟩
  obtain ⟨_, m1, rfl⟩ := may_map mo
  obtain ⟨r, m2, rfl⟩ := may_map m1
  obtain ⟨⟨_, w⟩, m3, m4⟩ := may_bind m2
  obtain ⟨⟨_, _ | ck⟩, -, m5⟩ := may_bind m3
  · cases may_pure m5; cases may_pure m4; cases e
  obtain ⟨y, m6, ⟨⟩⟩ := may_map m5
  rw [h.blind _ _ _ n y m6] at m4
  cases may_pure m4; cases e

variable (S ok) in
noncomputable def pairE (b : Bool) := S.twice ok (F := Pop1.Each Leak) (fun _ r => r)
  (fun _ _ _ _ => none) (fun _ _ _ _ r r' => some ((r.1, r.2.1, r.2.2.1), (r'.1, r'.2.1, r'.2.2.1),
    if b then (r'.2.2.2, r.2.2.2) else (r.2.2.2, r'.2.2.2))) b

variable (S ok) in
noncomputable def pairC (b : Bool) := S.twice ok (F := Pop1.Each Leak) (fun _ r => r)
  (fun _ _ _ _ => none) (fun i t x y r r' => apart (.trans i t x y) (some ((r.1, r.2.1, r.2.2.1),
    (r'.1, r'.2.1, r'.2.2.1), inOrder b r.2.2.2 r'.2.2.2))) b

theorem serve_each (b) (A : M.Adv Pop1 (Pop1.Each Leak) α) :
    serve (S.minded ok) (Prod.fst <$> wrap (transEach b) A ()) ({}, {}) =
      (fun o => (o.1, o.2.2)) <$> serve (S.pairE ok b) A ((), {}, {}) := by
  rw [serve_map, serve_wrap_of (transEach b) (S.minded ok) (S.pairE ok b) fun q s => by
    cases q <;> simp only [transEach, pairE, twice]
    · simp
    · split_ifs <;> simp <;> rfl]
  simp

theorem serve_both (b) (A : M.Adv Pop1 (Pop1.Each Leak) α) :
    serve (S.minded ok) (Prod.fst <$> wrap (trans b) (seeing apart A) ()) ({}, {}) =
      (fun o => (o.1, o.2.2)) <$> serve (S.pairC ok b) A ((), {}, {}) := by
  rw [serve_map, wrap_seeing, serve_wrap_of _ (S.minded ok) (S.pairC ok b) fun q s => by
    cases q <;> simp only [trans, pairC, twice]
    · simp [apart]
    · split_ifs <;> simp <;> rfl]
  simp

theorem pairE_failed {b q s} (f : s.2.1.failed) (x) (m : May H (S.pairE ok b q s) x) :
    x.2.2.1.failed := by
  cases q <;> simp only [pairE, twice] at m
  · obtain ⟨_, m', rfl⟩ := may_map m; exact (minded_facts m').1 f
  rename_i i t x₀ x₁
  by_cases c : SameLengths x₀ x₁ <;> simp only [c, not_true, not_false_iff, if_true, if_false] at m
  · obtain ⟨_, m1, m2⟩ := may_bind m
    obtain ⟨_, m3, rfl⟩ := may_map m2
    exact (minded_facts m3).1 ((minded_facts m1).1 f)
  · cases may_pure m; exact f

theorem pair_step (h : S.Refusing ok H) (b q) {s : Unit × Alive × S.Servers}
    (l : s.2.1.live = s.2.2.keys.map Option.isSome) : Lift (fun o o' => o.2.2.1.failed = true ∨ False ∨
      (o.1 = o'.1 ∧ o.2 = o'.2 ∧ o.2.2.1.live = o.2.2.2.keys.map Option.isSome)) 0
      ((S.pairE ok b q s).eval H) ((S.pairC ok b q s).eval H) := by
  cases q <;> simp only [pairE, pairC, twice]
  · rw [eval_map]
    exact Lift.of_map _ _ _ fun x m => .inr (.inr ⟨rfl, rfl, (minded_facts m).2.2 l⟩)
  rename_i i t x₀ x₁
  by_cases c : SameLengths x₀ x₁ <;> simp only [c, not_true, not_false_iff, if_true, if_false]
  swap; · exact Lift.pure (.inr (.inr ⟨rfl, rfl, l⟩))
  simp only [eval_bind, eval_map]
  refine Lift.bind_same _ fun r m => Lift.of_map _ _ _ fun r' m' => ?_
  have l' := (minded_facts m).2.2 l
  obtain ⟨a1, a2 | a2⟩ := session_facts h l m
  · exact .inl ((minded_facts m').1 a2)
  obtain ⟨-, a3 | a3⟩ := session_facts h l' m'
  · exact .inl a3
  refine .inr (.inr ⟨?_, rfl, (minded_facts m').2.2 l'⟩)
  have k : ok t x₀ ↔ ok t x₁ := ⟨h.lens _ _ _ c, h.lens _ _ _ (Eq.symm c)⟩
  have : r.1.2.2.2.isSome ↔ r'.1.2.2.2.isSome := by rw [a2, a3, a1]; cases b <;> simp [k]
  revert this
  rcases r.1.2.2.2 with _ | y <;> rcases r'.1.2.2.2 with _ | y' <;> cases b <;> simp [apart, inOrder]

theorem each_close {okH} (hM : M.Pointwise okH) (h : ∀ H, okH H → S.Refusing ok H) (b : Bool)
    (A : M.Adv Pop1 (Pop1.Each Leak) α) :
    Close (S.real (S.failing ok (Prod.fst <$> wrap (transEach b) A ())) true)
      (S.real (Prod.fst <$> wrap (transEach b) A ()))
      (S.real (Prod.fst <$> wrap (trans b) (seeing apart A) ())) := by
  have e : _ = Pr (M.run (serve (S.minded ok) (Prod.fst <$> wrap (transEach b) A ()) ({}, {})))
    (·.2.1.failed = true) := real_failing _
  rw [e, real_minded _ ok, real_minded _ ok, serve_each, serve_both, run_map', Pr_map,
    Functor.map_map, Functor.map_map]
  refine hM.close_bad fun H o _ e t => Close.of_le fun V => ?_
  have := serve_until_bad (H := H) e t (h := S.pairE ok b) (h' := S.pairC ok b)
    (fun s s' => s = s' ∧ s.2.1.live = s.2.2.keys.map Option.isSome) (·.2.1.failed = true)
    (fun _ => False) (fun _ _ => pairE_failed) (by simp)
    (fun q s s' p _ _ => p.1 ▸ pair_step (h H o) b q p.2) A (s := ((), {}, {})) ⟨rfl, rfl⟩
  rw [← at_serve H e t, ← at_serve H e t, run_map' (M := M.at H e t), run_map' (M := M.at H e t),
    Pr_map, Pr_map]
  refine (Pr_mono _ (F := fun o => (V o.1 ∧ ¬ o.2.2.1.failed = true) ∨ o.2.2.1.failed = true)
    fun _ _ v => (em _).elim .inr fun n => .inl ⟨v, n⟩).trans ((Pr_or ..).trans (add_le_add
      ((this.pr_le fun _ _ x v => ?_).trans_eq (add_zero _)) le_rfl))
  rcases x with x | x | x
  exacts [absurd x v.2, x.elim, x.1 ▸ v.1]

theorem within_failing {M : Model Bytes (Bridge.RB Bytes Block)}
    {S : Scheme Bytes (Bridge.RB Bytes Block) Leak} {A : M.Adv Srv (Srv.Ans Leak) α} {n}
    (a : AtServers A n) : AtServers (S.failing ok A) n := by
  have c : ∀ {w m}, Calls A w m → Calls (S.failing ok A) w m := fun h =>
    (Calls.wrap (fun q _ => (Calls.call _ q).map _) h _).map _
  exact ⟨(Hashes.wrap (w := fun _ => 0) (m := 0) (fun q _ => (Hashes.call q).map _) a.hash
    (Calls.zero A) _).map _, c a.key, c a.upkeep, c a.eval, c a.value, c a.check, c a.session,
    c a.close, c a.load, c a.start, c a.finish⟩

theorem within_each {M : Model Bytes (Bridge.RB Bytes Block)} {A : M.Adv Pop1 (Pop1.Each Leak) α} {n}
    (a : Final.Within A Final.Pop1.calls (fun _ => []) n) (b) : AtServers (wrap (transEach b) A ()) n := by
  have c : ∀ (w : Srv → ℕ), (∀ i t x y, w (.session i t x true) = w (.session i t y true)) → ∀ {m},
      Calls A (fun q => ((Final.Pop1.calls q).map w).sum) m →
      Calls (wrap (transEach b) A ()) (fun q => ([q].map w).sum) m := fun w hw _ h => by
    refine Calls.wrap (fun q _ => ?_) h _
    cases q <;> simp only [transEach]
    · exact (Calls.call _ _).map _
    split_ifs
    any_goals exact Calls.pure ..
    all_goals exact ((Calls.call _ _).bind fun _ => (Calls.call _ _).bind (m := 0) fun _ =>
      Calls.pure ..).mono (by simp [Final.Pop1.calls, add_comm, *])
  have z : Calls (wrap (transEach b) A ()) (fun _ => 0) 0 := Calls.zero _
  refine ⟨Hashes.wrap (w := fun _ => 0) (m := 0) (fun q _ => ?_) a.hash (Calls.zero A) _,
    c _ (fun _ _ _ _ => rfl) a.key, c _ (fun _ _ _ _ => rfl) a.upkeep, c _ (fun _ _ _ _ => rfl) a.eval,
    c _ (fun _ _ _ _ => rfl) a.value, c _ (fun _ _ _ _ => rfl) a.check,
    c _ (fun _ _ _ _ => rfl) a.session, c _ (fun _ _ _ _ => rfl) a.close, z.mono zero_le,
    z.mono zero_le, z.mono zero_le⟩
  cases q <;> simp only [transEach]
  · exact (Hashes.call _).map _
  split_ifs
  any_goals exact Hashes.pure ..
  all_goals exact (Hashes.call _).bind (m := 0) fun _ => (Hashes.call _).bind (m := 0) fun _ =>
    Hashes.pure ..

theorem failing_map {β} (f : α → β) (A : M.Adv Srv (Srv.Ans Leak) α) :
    S.failing ok (f <$> A) = S.failing ok A := by simp [failing]

end Scheme
open Scheme

theorem Within.map {M : Model Bytes (Bridge.RB Bytes Block)} {G α β} {RG : G → Type}
    {A : M.Adv G RG α} {s c n} (h : Within A s c n) (f : α → β) : Within (f <$> A) s c n :=
  ⟨h.hash.map f, h.key.map f, h.upkeep.map f, h.eval.map f, h.value.map f, h.check.map f,
    h.session.map f, h.close.map f, h.load.map f, h.start.map f, h.finish.map f⟩

theorem Defined.of {Leak : Type} {Z : Suite} [Nonempty (Fin Z.P.m)]
    {S : Scheme Bytes (Bridge.RB Bytes Block) Leak} {good X L Y} {C : Z.Setup} {red k ok f t}
    (s : Secure (S.play good Rom) S X L Y C red k) (h : ∀ H, S.Refusing ok H)
    (r : ∀ (A : Rom.Adv Srv _ Unit) n T, AtServers A n → n.work ≤ T →
      S.real (S.failing ok A) true ≤ failBound f t n T) :
    Defined (S.play good Rom) S Y C red k ok f t where
  real := r
  ideal A n T a u w := have p := s.poprf _ n T (within_failing a) u w
    ⟨(tsub_le_iff_left.1 (le_sup_right.trans p.1)).trans
      (add_le_add (r A n T a (by omega)) le_rfl), p.2⟩
  popriv1 A n T a w := by
    have c := fun b => (each_close Pointwise.rom (fun H _ => h H) b A).mono
      (show _ ≤ failBound f t n T by
        rw [failing_map, ← failing_map fun _ => ()]
        exact r _ n T ((within_each a b).map _) w)
    have p := s.popriv1 _ n T (a.seeing apart) w
    have a0 := c false (· = true)
    have a1 := c true (· = true)
    simp only [pr_true_eq] at a0 a1
    have p0 := tsub_le_iff_left.1 (le_sup_left.trans p)
    have p1 := tsub_le_iff_left.1 (le_sup_right.trans p)
    refine sup_le (tsub_le_iff_left.2 ?_) (tsub_le_iff_left.2 ?_)
    · exact a0.1.trans ((add_le_add (p0.trans (add_le_add a1.2 le_rfl)) le_rfl).trans_eq (by
        simp only [play]; ring))
    · exact a1.1.trans ((add_le_add (p1.trans (add_le_add a0.2 le_rfl)) le_rfl).trans_eq (by
        simp only [play]; ring))

end Sylvanite.Final
