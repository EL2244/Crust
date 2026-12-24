import MoulinUnaided.Proof.Played.LaterRounds
/-! # Rounds and checks of both honest parties, and the rounds that open the key -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.OneKey.Played
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Suite MoulinUnaided.Joined MoulinUnaided.Played Middle
open IdealSigner (Oracle)
open _root_.MoulinUnaided.Keyed (Fine)
open MoulinUnaided.Witness (Sent One set_set set_runs)
open _root_.MoulinUnaided.Joined.Path (two two_zero two_one two_set upto bump bump_two shift_eq)
variable {T : Tools G₃} {σ : Streams T} {α β : Type} {c : Cfg T} {cmd : ℕ → Command τ} {u : Rest T} {k : ℕ → ℕ} {notes : List (ℕ × ℕ × Note τ)}
  {M₀ M₁ m₀ m₁ : Machine} {l : ℕ → T.suite.Local} {b b₀ b₁ : Prep} {x : Command τ ⊕ In} {H : ℕ → T.suite.Hist} {j n old : ℕ} {p : Place}

/-! ## Both parties in turn -/
/-- The step starts the run `n` at both parties, or goes on in it. -/
def Due (cmd : ℕ → Command τ) (k : ℕ → ℕ) (n : ℕ) (x : Command τ ⊕ In) : Prop := x = .inl (cmd n) ∧ k = upto n ∨ x.isRight ∧ k = upto (n + 1)
/-- The log keeps its events, and both parties answered `x` in the run `n` with padded messages that sum to `v`. -/
def Grew (w w' : Log (Wired T)) (n : ℕ) (x : Command τ ⊕ In) (v : Val) : Prop :=
  w.events ⊆ w'.events ∧ ∃ a a', a + a' = v ∧ Sent w' 0 n x a ∧ Sent w' 1 n x a'
theorem last_padded {ms : List T.suite.Msg} {a} (h : padOf ms = some a) : ms.getLast? = some (.padded a) := by
  unfold padOf at h; split at h
  exacts [by cases h; assumption, nomatch h]
theorem pair_go {e e' : T.suite.Proof} {ok ok' l₀ l₁ l₂ l₃ o o' nt nt' acts acts' ms ms' P} {g : _ → _ → Net T β} (A : At cmd u c k notes (two M₀ M₁) l b)
    (one : One cmd) (due : Due cmd k n x) (he : x.isLeft → e = .none ∧ e' = .none) (ho : (asked x).elim True fun y => u.2.1 y.1 y.2)
    (h₁ : Cx σ 0 (hear 0 (l 0) e) (ok, l₀)) (h₂ : Runs σ.tab 0 ok e (M₀.step 0 n x) b [] (((o, nt), m₀), b₀, acts))
    (h₃ : Cx σ 0 (emitAll (emit 0 n e) acts l₀) (ms, l₁)) (g₁ : Cx σ 1 (hear 1 (l 1) e') (ok', l₂))
    (g₂ : Runs σ.tab 1 ok' e' (M₁.step 1 n x) b₀ [] (((o', nt'), m₁), b₁, acts')) (g₃ : Cx σ 1 (emitAll (emit 1 n e') acts' l₂) (ms', l₃))
    (fin : ∀ c' l', l' 0 = l₁ → l' 1 = l₃ → At cmd u c' (upto (n + 1)) (nt'.map (1, n, ·) ++ (nt.map (0, n, ·) ++ notes)) (two m₀ m₁) l' b₁ →
      (∀ a a', padOf ms = some a → padOf ms' = some a' → Grew c.log c'.log n x (a + a')) → Gets σ (g (o, ms) (o', ms')) c' P) :
    Gets σ (go 0 n x e >>= fun y => go 1 n x e' >>= fun y' => g y y') c P := by
  refine (can_go (by decide) A one (due.imp (fun q => ⟨q.1, by simp [q.2, upto], (he (by rw [And.left q]; rfl)).1⟩) fun q => ⟨q.1, by simp [q.2, upto]⟩)
    ho h₁ (by rw [two_zero]; exact h₂) h₃).then ?_
  rintro _ c₁ ⟨rfl, w₁, A⟩
  refine (can_go (by decide) A one (due.imp (fun q => ⟨q.1, by simp [q.1, q.2, upto, bump], (he (by rw [And.left q]; rfl)).2⟩) fun q => ⟨q.1, ?_⟩) ho
    (by rw [update_of_ne one_ne_zero]; exact g₁) (by rw [update_of_ne one_ne_zero, two_one]; exact g₂) g₃).then ?_
  · obtain ⟨y, rfl⟩ := Sum.isRight_iff.1 q.1; simp [q.2, upto, bump]
  rintro _ c₂ ⟨rfl, w₂, A⟩
  rw [two_set, show bump (bump k 0 x) 1 x = upto (n + 1) by
    rcases due with ⟨rfl, rfl⟩ | ⟨q, rfl⟩
    exacts [bump_two .., by obtain ⟨y, rfl⟩ := Sum.isRight_iff.1 q; rfl]] at A
  have back (e : T.suite.Proof) : (x.map id (·, e)).map id (·.1) = x := by cases x <;> rfl
  refine fin c₂ _ (by simp) (by simp) A fun a a' q q' => ?_
  rw [w₂, w₁]
  exact ⟨fun _ m => .tail _ (.tail _ m), a, a', rfl, ⟨_, _, _, .tail _ (.head _), back e, last_padded q⟩, _, _, _, .head _, back e', last_padded q'⟩
/-- Both parties hold the histories `H`, and nothing is done from level `k` on. -/
def Both (old : ℕ) (l : ℕ → T.suite.Local) (H : ℕ → T.suite.Hist) (k : ℕ) : Prop := ∀ i, i = 0 ∨ i = 1 → (l i).hist = H ∧ Idle old (l i) k
theorem Both.mono {k k'} (B : Both old l H k) (h : k ≤ k') : Both old l H k' := fun i hi => ⟨(B i hi).1, (B i hi).2.mono h⟩
theorem run_release {ω} {e : T.suite.Proof} {i ok a} {M N : Machine} (y : ok) (he : e.releases = some a) :
    Runs ω i ok e (M.given (act (.release a)) N.quiet) b [] (((none, []), N), b, [.release a]) := by
  have : Suite.answer ok e (.release a) [] = (True, [.release a]) := if_pos ⟨y, he, nofun⟩
  show On ω ((if (Suite.answer ok e (.release a) []).1 then N.quiet else M.quiet).serve _ (b, (Suite.answer ok e (.release a) []).2)) _
  rw [this, if_pos trivial]; exact .pure _
section
variable (A : At cmd u c k notes (two M₀ M₁) l b) (one : One cmd) {w v₂ : Val}
include A one
theorem can_round {o o' nt nt' v v'} (due : Due cmd k n x) (ho : (asked x).elim True fun y => u.2.1 y.1 y.2) (hp : Fits σ p) (r : level old p = j)
    (B : Both old l H j) (hw : w = part2 p.at.2 (v₂ + side (T := T) (·.1) .pad (p.at, H n)))
    (h₂ : Runs σ.tab 0 False (.none : T.suite.Proof) (M₀.step 0 n x) b [] (((o, nt), m₀), b₀, [.send p.at v]))
    (g₂ : Runs σ.tab 1 False (.none : T.suite.Proof) (M₁.step 1 n x) b₀ [] (((o', nt'), m₁), b₁, [.send p.at v'])) :
    Gets σ (round n x (fun _ => .none) w) c fun y c' => y = (o, o', v + v' + part2 p.at.2 v₂) ∧ ∃ l', Both old l' H (j + 1) ∧
      At cmd u c' (upto (n + 1)) (nt'.map (1, n, ·) ++ (nt.map (0, n, ·) ++ notes)) (two m₀ m₁) l' b₁ ∧ Grew c.log c'.log n x (y.2.2 - w) := by
  obtain ⟨s₀, t₀⟩ := emit_send (n := n) (e := .none) (.inl rfl) hp (B 0 (.inl rfl)).2 r v
  obtain ⟨s₁, t₁⟩ := emit_send (n := n) (e := .none) (.inr rfl) hp (B 1 (.inr rfl)).2 r v'
  refine pair_go A one due (fun _ => ⟨rfl, rfl⟩) ho (.ret _ _) h₂ (all_one s₀) (.ret _ _) g₂ (all_one s₁)
    fun c' l' e₀ e₁ A G => .need rfl (.need rfl (.pure ⟨?_, l', fun i hi => ?_, A, (add_sub_cancel_right _ w).symm ▸ G _ _ rfl rfl⟩))
  · simp only [(B 0 (.inl rfl)).1, (B 1 (.inr rfl)).1, hw]
    exact congrArg (o, o', ·) (zs_sum (·.1) .pad (p.at, H n) v v' v₂)
  · rcases hi with rfl | rfl
    exacts [e₀ ▸ ⟨(B 0 (.inl rfl)).1, t₀⟩, e₁ ▸ ⟨(B 1 (.inr rfl)).1, t₁⟩]
/-- A round of the two alone, in which each first takes over the history of its run `m`. -/
theorem can_follow {o o' nt nt' v v' m} (due : Due cmd k n x) (ho : (asked x).elim True fun y => u.2.1 y.1 y.2) (hp : Fits σ p)
    (hS : p.at.2 = {0, 1}) (r : level old p = j) (B : Both old l H j)
    (h₂ : Runs σ.tab 0 False (.none : T.suite.Proof) (M₀.step 0 n x) b [] (((o, nt), m₀), b₀, [.follow m, .send p.at v]))
    (g₂ : Runs σ.tab 1 False (.none : T.suite.Proof) (M₁.step 1 n x) b₀ [] (((o', nt'), m₁), b₁, [.follow m, .send p.at v'])) :
    Gets σ (round n x (fun _ => .none) 0) c fun y c' => y = (o, o', v + v') ∧ ∃ l' H', Both old l' H' (j + 1) ∧
      At cmd u c' (upto (n + 1)) (nt'.map (1, n, ·) ++ (nt.map (0, n, ·) ++ notes)) (two m₀ m₁) l' b₁ ∧ Grew c.log c'.log n x (y.2.2 - 0) := by
  let up (i : ℕ) := (l i).after i n .none (.follow m : Act rounds Val F)
  have same : (up 0).hist = (up 1).hist := by simp only [up, Local.after, (B 0 (.inl rfl)).1, (B 1 (.inr rfl)).1]
  obtain ⟨s₀, t₀⟩ := emit_send (n := n) (l := up 0) (e := .none) (.inl rfl) hp (B 0 (.inl rfl)).2 r v
  obtain ⟨s₁, t₁⟩ := emit_send (n := n) (l := up 1) (e := .none) (.inr rfl) hp (B 1 (.inr rfl)).2 r v'
  refine pair_go A one due (fun _ => ⟨rfl, rfl⟩) ho (.ret _ _) h₂ (all_two (r := (.none, up 0)) (.ret _ _) s₀) (.ret _ _) g₂
    (all_two (r := (.none, up 1)) (.ret _ _) s₁) fun c' l' e₀ e₁ A G => .need rfl (.need rfl (.pure ⟨?_, l', (up 1).hist, fun i hi => ?_, A,
      (add_sub_cancel_right _ (0 : Val)).symm ▸ G _ _ rfl rfl⟩))
  · simp only [same]
    have := zs_sum (σ := σ) (·.1) .pad (p.at, (up 1).hist n) v v' 0
    simp only [part2, third, hS, show 2 ∉ ({0, 1} : Finset ℕ) by decide, if_false, List.sum_nil, add_zero] at this
    rw [this, add_zero]
  · rcases hi with rfl | rfl
    exacts [e₀ ▸ ⟨same, t₀⟩, e₁ ▸ ⟨rfl, t₁⟩]
theorem can_round₂ {y : In} {e : ℕ → T.suite.Proof} {q o o' v v'} (hk : k = upto (n + 1)) (hp : Fits σ p) (r : level old p = j) {j'} (kj : j' ≤ j)
    (R : ∀ i, i = 0 ∨ i = 1 → Ready σ old i n q (l i) (e i) H j') (hw : w = part2 p.at.2 (v₂ + side (T := T) (·.1) .pad (p.at, H n)))
    (h₂ : ∀ ok : Prop, ok → (e 0).passes = some q.at → Runs σ.tab 0 ok (e 0) (M₀.step 0 n (.inr y)) b [] (((o, []), m₀), b, [.passes q.at, .send p.at v]))
    (g₂ : ∀ ok : Prop, ok → (e 1).passes = some q.at → Runs σ.tab 1 ok (e 1) (M₁.step 1 n (.inr y)) b [] (((o', []), m₁), b, [.passes q.at, .send p.at v'])) :
    Gets σ (round n (.inr y) e w) c fun y c' => y = (o, o', v + v' + part2 p.at.2 v₂) ∧ ∃ l', Both old l' H (j + 1) ∧
      At cmd u c' (upto (n + 1)) notes (two m₀ m₁) l' b := by
  obtain ⟨ps, i₀, ok, l₀, y₀, hr₀, q₀, U₀⟩ := R 0 (.inl rfl)
  obtain ⟨ps', -, ok', l₁, y₁, hr₁, q₁, U₁⟩ := R 1 (.inr rfl)
  obtain ⟨_, p₀⟩ := emit_passes (n := n) (l := l₀) (e := e 0) (.inl rfl) i₀
  obtain ⟨_, p₁⟩ := emit_passes (n := n) (l := l₁) (e := e 1) (.inr rfl) i₀
  obtain ⟨s₀, t₀⟩ := emit_send (n := n) (e := e 0) (.inl rfl) hp (U₀.mono kj) r v
  obtain ⟨s₁, t₁⟩ := emit_send (n := n) (e := e 1) (.inr rfl) hp (U₁.mono kj) r v'
  refine pair_go A one (.inr ⟨rfl, hk⟩) nofun trivial hr₀ (h₂ ok y₀ ps) (all_two p₀ s₀) hr₁ (g₂ ok' y₁ ps') (all_two p₁ s₁)
    fun c' l' e₀ e₁ A _ => .need rfl (.need rfl (.pure ⟨?_, l', fun i hi => ?_, A⟩))
  · simp only [q₀, q₁, hw]
    exact congrArg (o, o', ·) (zs_sum (·.1) .pad (p.at, H n) v v' v₂)
  · rcases hi with rfl | rfl
    exacts [e₀ ▸ ⟨q₀, t₀⟩, e₁ ▸ ⟨q₁, t₁⟩]
theorem can_vow {y : In} {δ δ' δ₂ h} {n₀ n₁ : Machine} (hk : k = upto (n + 1)) (hp : Fits σ p) (r : level old p = j) (a : p.attempt = none)
    (B : Both old l H j) (hh : H n = h) (sum : δ + δ' + part2 p.at.2 δ₂ = 0)
    (h₂ : Runs σ.tab 0 False (.none : T.suite.Proof) (M₀.step 0 n (.inr y)) b [] (((none, []), m₀), b, [.commit p.at δ]))
    (g₂ : Runs σ.tab 1 False (.none : T.suite.Proof) (M₁.step 1 n (.inr y)) b [] (((none, []), m₁), b, [.commit p.at δ']))
    (g : m₀.step 0 n (.inr .committed) = m₀.given (act (.release p.at)) n₀.quiet)
    (g' : m₁.step 1 n (.inr .committed) = m₁.given (act (.release p.at)) n₁.quiet) :
    Gets σ (vow n y (p.at, h) δ₂) c fun e c' => ∃ l' H', (∀ i, i = 0 ∨ i = 1 → Ready σ old i n p (l' i) (e.1 i) H' (j + 1)) ∧ H' n = e.2 ∧
      (∀ m ≠ n, H' m = H m) ∧ At cmd u c' (upto (n + 1)) notes (two n₀ n₁) l' b := by
  have q₀ := (congrFun (B 0 (.inl rfl)).1 n).trans hh
  have q₁ := (congrFun (B 1 (.inr rfl)).1 n).trans hh
  obtain ⟨ok, l₀, l₂, y₀, a₀, r₀, R₀⟩ := check (.inl rfl) hp (B 0 (.inl rfl)).2 r a q₀ sum
  obtain ⟨ok', l₁, l₃, y₁, a₁, r₁, R₁⟩ := check (.inr rfl) hp (B 1 (.inr rfl)).2 r a q₁ sum
  rw [(B 0 (.inl rfl)).1] at R₀
  rw [(B 1 (.inr rfl)).1] at R₁
  refine pair_go A one (.inr ⟨rfl, hk⟩) nofun trivial (.ret _ _) h₂ (all_one (emit_commit (.inl rfl) hp (B 0 (.inl rfl)).2 r a q₀ δ))
    (.ret _ _) g₂ (all_one (emit_commit (.inr rfl) hp (B 1 (.inr rfl)).2 r a q₁ δ')) fun c l' e₀ e₁ A _ =>
      .need rfl (.need rfl ((can_hash A _ _ _).then ?_))
  rintro _ c ⟨rfl, A⟩
  refine pair_go (m₀ := n₀) (m₁ := n₁) (nt := []) (nt' := []) A one (.inr ⟨rfl, rfl⟩) nofun trivial (by rw [e₀]; exact a₀)
    (by rw [g]; exact run_release y₀ rfl) (all_one r₀) (by rw [e₁]; exact a₁) (by rw [g']; exact run_release y₁ rfl) (all_one r₁)
    fun c l'' e₂ e₃ A _ => .need rfl (.need rfl (.pure ⟨l'', update H n _, fun i hi => ?_, update_self .., fun m hm => update_of_ne hm .., A⟩))
  simp only [pick_self, List.append_assoc, List.singleton_append]
  rcases hi with rfl | rfl
  · rw [e₂]; exact R₀
  · rw [e₃]; exact R₁
theorem can_end {y : In} {e : ℕ → T.suite.Proof} {nt nt'} (hk : k = upto (n + 1)) (R : ∀ i, i = 0 ∨ i = 1 → Ready σ old i n p (l i) (e i) H j)
    (h₂ : ∀ ok : Prop, ok → (e 0).passes = some p.at → Runs σ.tab 0 ok (e 0) (M₀.step 0 n (.inr y)) b [] (((none, nt), m₀), b, [.passes p.at]))
    (g₂ : ∀ ok : Prop, ok → (e 1).passes = some p.at → Runs σ.tab 1 ok (e 1) (M₁.step 1 n (.inr y)) b [] (((none, nt'), m₁), b, [.passes p.at])) :
    Gets σ (both n y e) c fun _ c' => ∃ l', Both old l' H j ∧
      At cmd u c' (upto (n + 1)) (nt'.map (1, n, ·) ++ (nt.map (0, n, ·) ++ notes)) (two m₀ m₁) l' b := by
  obtain ⟨ps, i₀, ok, l₀, y₀, hr₀, q₀⟩ := R 0 (.inl rfl)
  obtain ⟨ps', -, ok', l₁, y₁, hr₁, q₁⟩ := R 1 (.inr rfl)
  obtain ⟨_, p₀⟩ := emit_passes (n := n) (l := l₀) (e := e 0) (.inl rfl) i₀
  obtain ⟨_, p₁⟩ := emit_passes (n := n) (l := l₁) (e := e 1) (.inr rfl) i₀
  refine pair_go A one (.inr ⟨rfl, hk⟩) nofun trivial hr₀ (h₂ ok y₀ ps) (all_one p₀) hr₁ (g₂ ok' y₁ ps') (all_one p₁)
    fun _ l' e₀ e₁ A _ => .pure ⟨l', fun i hi => ?_, A⟩
  rcases hi with rfl | rfl
  exacts [e₀ ▸ q₀, e₁ ▸ q₁]
end

/-! ## The steps of a party -/
variable {g : ℕ → Fetched} {me : Fetched} {z : Draw} {ω : Table} {i : ℕ} {ok : Prop} {e : T.suite.Proof}
theorem run_passes {a t r} {M : Machine} {k} (y : ok) (he : e.passes = some a) (h : Runs ω i ok e k b (t ++ [.passes a]) r) :
    Runs ω i ok e (M.given (act (.passes a)) k) b t r := by
  have : Suite.answer ok e (.passes a) t = (True, t ++ [.passes a]) := if_pos ⟨y, he⟩
  show On ω ((if (Suite.answer ok e (.passes a) t).1 then k else M.quiet).serve _ (b, (Suite.answer ok e (.passes a) t).2)) _
  rw [this, if_pos trivial]; exact h
theorem Runs.of_eq {p : Party α} {t r r'} (e' : fixed ω (p.serve (own i ok e) (b, t)) = .pure r') (q : r' = r) : Runs ω i ok e p b t r := by
  rw [Runs, On, e', q]; exact Witness.mem_pure _
abbrev gen : Task := .keygen com
def km (old : ℕ) (f : ℕ → Fetched) (i : ℕ) (L : List In) : Machine := (fetched .init old false (f i)).set 0 (Run.keying old gen L)
def held (old : ℕ) (f : ℕ → Fetched) (x : Draw) (i : ℕ) : Machine := (fetched .init old false (f i)).store 0 old ⟨⟨keyOn x, com⟩, false, 0, x.s.1⟩
def Xi (W : Weights) (x : Draw) : Fin 21 → Fp := x.X W + MoulinUnaided.shift W 0 x.mb
abbrev view₁ (x : Draw) : List In := [.sums 0 (modP x.s).1 x.mb]
abbrev view₂ (x : Draw) : List In := .seed x.sd :: view₁ x
abbrev view₄ (x : Draw) : List In := .go :: .committed :: view₂ x
abbrev view₅ (W : Weights) (x : Draw) : List In := .opened (Xi W x) (bitsOf (true, true)) (maskedImage x.A x.s x.κ) :: view₄ x
theorem mid {x : ℤ} (h : |x| ≤ 2 ^ 20) : (x : Fp).valMinAbs = x := by
  refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
  rw [abs_le] at h
  rw [Set.mem_Ioc, show ((Moulin.P : ℕ) : ℤ) = 16476570255361 from rfl]
  omega
theorem Keyed.s1 (K : Keyed g me z) : z.M.1.s1 = (modP z.s).1 := by rw [K.key]; exact s1_keyVec _
theorem dq_eq (hs : size z.s.1 ≤ 4) : dqOf 0 (modP z.s).1 = z.s.1 := funext fun k => by
  rw [dqOf, Prod.fst_zero, KeyVec.s1_zero, Pi.zero_apply, add_zero]
  exact mid ((size_le_iff_abs.1 hs k).trans (by norm_num))
theorem km_got (L) : (km old g i L).got old false = g i := by simp [km, Machine.set, fetched_got]
theorem km_step (L y) : (km old g i L).step i 0 (.inr y) = (km old g i L).keying i 0 old gen (y :: L) := by simp only [Machine.step, km, set_runs]
theorem km_next (L L') : (km old g i L).set 0 (Run.keying old gen L') = km old g i L' := set_set ..
theorem k₃ (L) : (km old g i L).step i 0 (.inr .committed) =
    (km old g i L).given (act (.release (Place.at ⟨old, gen, none, L⟩))) (km old g i (.committed :: L)).quiet := by
  rw [km_step, ← km_next L (.committed :: L)]; rfl
theorem k₀ {N} (may : b.may bad i old gen false = some N) (was : b.drawn old = some g) :
    Runs ω i ok e (Machine.init.step i 0 (.inl (.keygen com (.keygen old)))) b []
    (((none, []), km old g i []), b.give i old false g, [.send (Place.at ⟨old, gen, none, []⟩) ((g i).keying.first true (g i).wide 0)]) := by
  refine On.bind (a := (some (g i), b.give i old false g, [])) (On.map (a := (some (g i), b.give i old false g, 0)) ?_ _) ?_
  · simp only [Prep.answer, may, was, Option.elim]; exact .pure _
  · refine Runs.of_eq (p := (fetched .init old false (g i)).keying i 0 old gen []) rfl ?_
    rw [show (fetched .init old false (g i)).got old false = g i by simp [fetched_got], show gen.weight Fp i = 0 from rfl, zero_smul]; rfl
theorem seed : Runs ω i ok e ((km old g i []).step i 0 (.inr (.sums 0 (modP z.s).1 z.mb))) b []
    (((none, []), km old g i (view₁ z)), b, [.send (Place.at ⟨old, gen, none, view₁ z⟩) (g i).keying.seed]) := by
  rw [km_step]; refine .of_eq rfl ?_; rw [km_got, km_next]; rfl
theorem chk : Runs ω i ok e ((km old g i (view₁ z)).step i 0 (.inr (.seed z.sd))) b []
    (((none, []), km old g i (view₂ z)), b, [.commit (Place.at ⟨old, gen, none, view₂ z⟩) ((g i).keying.seedCheck true z.sd 0)]) := by
  rw [km_step]; refine .of_eq rfl ?_; rw [km_got, km_next]; rfl
variable {W : Weights} (hW : ω (.weights (label old) z.sd) = W) (hA : ω (.expandA z.sd.rho) = z.A)
include hW hA in
theorem chk' : Runs ω i ok e ((km old g i (view₄ z)).step i 0 (.inr (.opened (Xi W z) (bitsOf (true, true)) (maskedImage z.A z.s z.κ)))) b []
    (((none, []), km old g i (view₅ W z)), b, [.commit (Place.at ⟨old, gen, none, view₅ W z⟩)
      ((g i).keying.openedCheck true W z.A (Xi W z - MoulinUnaided.shift W 0 z.mb) (bitsOf (true, true)) (maskedImage z.A z.s z.κ))]) := by
  rw [km_step]; refine .of_eq rfl ?_; rw [km_got, km_next, hW, hA]; rfl
include hW hA in
theorem opn (K : Keyed g me z) (hi : i = 0 ∨ i = 1) (y : ok) (he : e.passes = some (Place.at ⟨old, gen, none, view₂ z⟩)) :
    Runs ω i ok e ((km old g i (.committed :: view₂ z)).step i 0 (.inr .go)) b [] (((some (old, z.sd, 0), []), km old g i (view₄ z)), b,
      [.passes (Place.at ⟨old, gen, none, view₂ z⟩), .send (Place.at ⟨old, gen, none, view₄ z⟩) ((g i).keying.opened true W z.A +
        if gen.first i then Field.opened.of (fun ι => group (MoulinUnaided.shift W 0 z.mb) ι, 0) else 0)]) := by
  have l : listing W (g i).dealt.2 = 0 := funext fun _ => by simp [listing, (K.wide i (by omega)).2]
  rw [km_step]
  refine run_passes y he (.of_eq rfl ?_)
  simp only [Suite.answer, km_got, km_next, hW, hA, if_true, l]; rfl
include hW in
theorem fin {msg p} (F : Fine ω z.A z.s msg p) (K : Keyed g me z) (y : ok) (he : e.passes = some (Place.at ⟨old, gen, none, view₅ W z⟩)) {L} (hl : L = 0) :
    Runs ω i ok e ((km old g i (.committed :: view₅ W z)).step i 0 (.inr (.listed L))) b []
      (((none, [.key (keyOn z)]), held old g z i), b, [.passes (Place.at ⟨old, gen, none, view₅ W z⟩)]) := by
  have good : Accepted (bitsOf (true, true)) (maskedImage z.A z.s z.κ) ∧
      Conforms com (ω (.weights (label old) z.sd)) (Xi W z) (dqOf 0 (modP z.s).1) L := by
    refine ⟨⟨rfl, rfl, (F.kept _).1⟩, fun j => ⟨0, by simp, ?_, fun _ _ => Polynomial.eval_zero.trans (by rw [hl]; rfl)⟩⟩
    have e : Xi W z j = ((weigh W z.s.1 j : ℤ) : Fp) := by
      simp only [Xi, Pi.add_apply, Keying.X, shift_eq, weigh_cast, K.s1, Pi.neg_apply, add_neg_cancel_right]
    have b : |weigh W z.s.1 j| ≤ 2 ^ 20 := by
      refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (128 * 4) fun k _ => ?_).trans (by simp))
      have := (W j k).2
      rw [abs_mul]; exact mul_le_mul (by rw [abs_le]; omega) (size_le_iff_abs.1 F.short k) (abs_nonneg _) (by norm_num)
    rw [hW, e, mid b, dq_eq F.short, sub_self]; simp
  rw [km_step]
  refine run_passes y he (.of_eq (congrArg (fun p => fixed ω (Prog.serve (own i ok e) p _)) (if_pos good)) ?_)
  rw [dq_eq F.short, show (km old g i _).store 0 old _ = held old g z i by simp only [km, held, Machine.store, set_set]; rfl]; rfl
theorem can_keygen {msg p} (F : Fine σ.tab z.A z.s msg p) (K : Keyed g me z) (one : One cmd) (h₀ : cmd 0 = .keygen com (.keygen old)) {N} (hn : b.named old = some (gen, N))
    (hd : b.drawn old = some g) (hf : b.fetched = ∅) (ok : σ.ok' ((old, gen), 0, 1))
    (A : At cmd u c (upto 0) [] (fun _ => .init) (fun _ => .init _) b) :
    Gets σ (keygen old me) c fun r c' => r = keyOn z ∧ ∃ l H, Both old l H 16 ∧ H 1 = [] ∧ At cmd u c' (upto 1) [(1, 0, .key (keyOn z)), (0, 0, .key (keyOn z))]
      (two (held old g z 0) (held old g z 1)) l ((b.give 0 old false g).give 1 old false g) := by
  have fits (L) : Fits σ ⟨old, gen, none, L⟩ := ⟨.inr rfl, .inr (.inr rfl), ok⟩
  have in2 {M : Type} [AddCommGroup M] (L) (y : M) : part2 (Place.at ⟨old, gen, none, L⟩).2 y = y :=
    (congrArg List.sum (if_pos (show 2 ∈ ({0, 1, 2} : Finset ℕ) by decide))).trans (List.sum_singleton ..)
  obtain ⟨W, hW⟩ : ∃ W, σ.tab (.weights (label old) z.sd) = W := ⟨_, rfl⟩
  have hA := F.mat z.sd.rho
  have e₁ : (g 0).keying.first true (g 0).wide 0 + (g 1).keying.first true (g 1).wide 0 + me.keying.first true me.wide 0 =
      Field.conv.of ((modP z.s).1, z.mb) := by
    rw [← KeyingShare.first_add, ← KeyingShare.first_add, K.sum, (K.wide 0 (by omega)).1, (K.wide 1 le_rfl).1, K.own.1]
    simp only [add_zero]
    refine (Keying.first_total z.toKeying z.s true 0 0).trans ?_
    simp only [if_true, zero_add, K.s1]
    exact congrArg _ (by ext <;> simp)
  have e₂ : (g 0).keying.seed + (g 1).keying.seed + me.keying.seed = Field.seed.of fun ι => group z.sd ι := by
    rw [← KeyingShare.seed_add, ← KeyingShare.seed_add, K.sum]; exact Keying.seed_total z.toKeying z.s
  have e₃ : (g 0).keying.opened true W z.A + (if gen.first 0 then Field.opened.of (fun ι => group (MoulinUnaided.shift W 0 z.mb) ι, 0) else 0) +
      ((g 1).keying.opened true W z.A + if gen.first 1 then Field.opened.of (fun ι => group (MoulinUnaided.shift W 0 z.mb) ι, 0) else 0) +
      me.keying.opened true W z.A = Field.opened.of (fun ι => group (Xi W z) ι, bitsOf (true, true), slotsAt (maskedImage z.A z.s z.κ)) := by
    rw [if_pos (by decide), if_neg (by decide), add_zero, add_right_comm _ _ ((g 1).keying.opened true W z.A), add_right_comm,
      ← KeyingShare.opened_add, ← KeyingShare.opened_add, K.sum]
    refine (congrArg (· + _) (Keying.opened_total z.toKeying z.s true W z.A)).trans ((Field.of_add ..).symm.trans (congrArg _ ?_))
    simp only [if_true, F.bits, Prod.mk_add_mk, add_zero]
    exact Prod.ext (funext fun ι => (group_add ..).symm) rfl
  have c₁ : (g 0).keying.seedCheck true z.sd 0 + (g 1).keying.seedCheck true z.sd 0 + me.keying.seedCheck true z.sd 0 = 0 := by
    rw [← KeyingShare.seedCheck_add, ← KeyingShare.seedCheck_add, K.sum]
    refine Eq.trans ?_ ((Keying.seedCheck_total z.toKeying z.s true z.sd 0).trans (by simp))
    simp only [KeyingShare.seedCheck, if_true]
  have c₂ : (g 0).keying.openedCheck true W z.A (Xi W z - MoulinUnaided.shift W 0 z.mb) (bitsOf (true, true)) (maskedImage z.A z.s z.κ) +
      (g 1).keying.openedCheck true W z.A (Xi W z - MoulinUnaided.shift W 0 z.mb) (bitsOf (true, true)) (maskedImage z.A z.s z.κ) +
      me.keying.openedCheck true W z.A (Xi W z - MoulinUnaided.shift W 0 z.mb) (bitsOf (true, true)) (maskedImage z.A z.s z.κ) = 0 := by
    rw [← KeyingShare.openedCheck_add, ← KeyingShare.openedCheck_add, K.sum]
    refine Eq.trans ?_ ((Keying.openedCheck_total z.toKeying z.s true W z.A (Xi W z - MoulinUnaided.shift W 0 z.mb) (bitsOf (true, true))
      (maskedImage z.A z.s z.κ)).trans (by simp [Xi, F.bits]))
    simp only [KeyingShare.openedCheck, if_true]
  have l₂ : listing W me.dealt.2 = 0 := funext fun _ => by simp [listing, K.own.2]
  replace A : At cmd u c (upto 0) [] (two .init .init) (fun _ => .init _) b := by convert A using 1; simp [two]
  refine (can_round (old := old) (j := 0) (H := fun _ => []) A one (.inl ⟨by rw [h₀], rfl⟩) (by exact trivial) (fits _) (by simp [level])
    (fun _ _ => ⟨rfl, fun _ _ => ⟨id, rfl, rfl, id, fun _ => id⟩⟩) (in2 _ _).symm
    (k₀ (N := N) (by simp [Prep.may, hn, hf, Task.S, com]) hd)
    (k₀ (N := N) (g := g) (by simp [Prep.may, Prep.give, hn, hf, Task.S, com]) (by simp [Prep.give]))).then ?_
  rintro _ c ⟨rfl, l, B, A, -⟩
  simp only [in2, e₁, Field.of_self, Field.of_ne (show Field.load ≠ .conv by decide)]
  refine (can_round A one (.inr ⟨rfl, rfl⟩) (by exact trivial) (fits _) (by simp [level]) B (in2 _ _).symm seed seed).then ?_
  rintro _ c ⟨rfl, l, B, A, -⟩
  dsimp only
  rw [in2, e₂, Field.of_self, ungroup_group (show 12 ≤ 3 * 4 by decide)]
  refine (can_vow A one rfl (fits _) (by simp [level]) rfl B rfl (by rw [in2]; exact c₁) chk chk (k₃ _) (k₃ _)).then ?_
  rintro ⟨e, h⟩ c ⟨l, H, R, rfl, keep, A⟩
  refine (can_oracle _ c).lift.then ?_; rintro _ _ ⟨rfl, rfl⟩
  refine (can_oracle _ _).lift.then ?_; rintro _ _ ⟨rfl, rfl⟩
  rw [hW, hA]
  refine (can_round₂ (j := 4) A one rfl (fits _) (by simp [level]) (show 0 + 1 + 1 + 1 ≤ 4 by decide) R (in2 _ _).symm (fun _ => opn hW hA K (.inl rfl))
    fun _ => opn hW hA K (.inr rfl)).then ?_
  rintro _ c ⟨rfl, l, B, A⟩
  simp only [in2, e₃, Field.of_self, ungroup_group (show 21 ≤ 3 * 7 by decide), leftInverse_invFun slotsAt_injective (maskedImage z.A z.s z.κ)]
  refine (can_vow A one rfl (fits _) (by simp [level]) rfl B rfl (by rw [in2]; exact c₂) (chk' hW hA) (chk' hW hA) (k₃ _) (k₃ _)).then ?_
  rintro ⟨e, h⟩ c ⟨l, H', R, -, keep', A⟩
  refine .need rfl (.need rfl ((can_end A one rfl R (fun _ y he => fin hW F K y he (funext fun j => by simp [l₂, pick_self])) fun _ y he =>
    fin hW F K y he (funext fun j => by simp [l₂, pick_self])).then ?_))
  rintro _ c ⟨l, B, A⟩
  exact .pure ⟨rfl, l, _, B.mono (show 4 + 1 + 1 ≤ 16 by decide), (keep' 1 one_ne_zero).trans (keep 1 one_ne_zero), A⟩
end MoulinUnaided.OneKey.Played
