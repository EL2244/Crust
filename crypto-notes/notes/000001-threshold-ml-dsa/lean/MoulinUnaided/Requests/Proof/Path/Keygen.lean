import MoulinUnaided.Requests.Proof.Path.Rounds
/-! # Rounds and checks of both honest parties, and the rounds that open the key -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Requests.Played
open MoulinUnaided.Lists (τ' rounds' State wide)
open OneKey.Played
set_option linter.unusedSectionVars false
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Suite MoulinUnaided.Joined MoulinUnaided.Played Middle
open IdealSigner (Oracle)
open _root_.MoulinUnaided.Keyed (Fine)
open MoulinUnaided.Witness (set_set set_runs)
open _root_.MoulinUnaided.Joined.Path (upto shift_eq)
variable {T : Tools G₃} {σ : Streams T} {α β : Type} {c : Cfg T} {cmd : ℕ → Command τ'} {u : Rest T} {k : ℕ → ℕ} {notes : List (ℕ × ℕ × Note τ')}
  {M₀ M₁ m₀ m₁ : State} {l : ℕ → T.suite.Local} {b b₀ b₁ : Prep} {x : Command τ' ⊕ In ⊕ Lists.Reply} {H : ℕ → T.suite.Hist} {j n old : ℕ} {p : rounds'.Pl}

/-! ## Both parties in turn -/
def two (a b : State) : ℕ → State := update (update (fun _ => (.init, fun _ => none)) 0 a) 1 b
theorem two_zero (a b) : two a b 0 = a := by simp [two]
theorem two_one (a b) : two a b 1 = b := by simp [two]
theorem two_set (a b a' b') : update (update (two a b) 0 a') 1 b' = two a' b' := by
  rw [two, update_comm one_ne_zero, update_idem, update_idem]; rfl
theorem bump_two (n) (t : Command τ') : bump (bump (upto n) 0 (.inl t)) 1 (.inl t) = upto (n + 1) := by
  funext i; rcases i with _ | _ | i <;> simp [bump, upto]
/-- The step starts the run `n` at both parties, or goes on in it. -/
def Due (cmd : ℕ → Command τ') (k : ℕ → ℕ) (n : ℕ) (x : Command τ' ⊕ In ⊕ Lists.Reply) : Prop := x = .inl (cmd n) ∧ k = upto n ∨ x.isRight ∧ k = upto (n + 1)
theorem pair_go {e e' : T.suite.Proof} {ok ok' l₀ l₁ l₂ l₃ o o' nt nt' acts acts' ms ms' P} {g : _ → _ → Net T β} (A : At cmd u c k notes (two M₀ M₁) l b)
    (one : One cmd) (due : Due cmd k n x) (he : x.isLeft → e = .none ∧ e' = .none) (ho : (asked x).elim True fun y => ∀ a ∈ y.2, u.2.1 y.1 a)
    (h₁ : Cx σ 0 (hear 0 (l 0) e) (ok, l₀)) (h₂ : Runs σ.tab 0 ok e (Lists.step 0 n M₀ x) b [] (((o, nt), m₀), b₀, acts))
    (h₃ : Cx σ 0 (emitAll (emit 0 n e) acts l₀) (ms, l₁)) (g₁ : Cx σ 1 (hear 1 (l 1) e') (ok', l₂))
    (g₂ : Runs σ.tab 1 ok' e' (Lists.step 1 n M₁ x) b₀ [] (((o', nt'), m₁), b₁, acts')) (g₃ : Cx σ 1 (emitAll (emit 1 n e') acts' l₂) (ms', l₃))
    (fin : ∀ c' l', l' 0 = l₁ → l' 1 = l₃ → At cmd u c' (upto (n + 1)) (nt'.map (1, n, ·) ++ (nt.map (0, n, ·) ++ notes)) (two m₀ m₁) l' b₁ →
      Gets σ (g (o, ms) (o', ms')) c' P) :
    Gets σ (go 0 n x e >>= fun y => go 1 n x e' >>= fun y' => g y y') c P := by
  refine (can_go (by decide) A one (due.imp (fun q => ⟨q.1, by simp [q.2, upto], (he (by rw [And.left q]; rfl)).1⟩) fun q => ⟨q.1, by simp [q.2, upto]⟩)
    ho h₁ (by rw [two_zero]; exact h₂) h₃).then ?_
  rintro _ c₁ ⟨rfl, -, A⟩
  refine (can_go (by decide) A one (due.imp (fun q => ⟨q.1, by simp [q.1, q.2, upto, bump], (he (by rw [And.left q]; rfl)).2⟩) fun q => ⟨q.1, ?_⟩) ho
    (by rw [update_of_ne one_ne_zero]; exact g₁) (by rw [update_of_ne one_ne_zero, two_one]; exact g₂) g₃).then ?_
  · obtain ⟨y, rfl⟩ := Sum.isRight_iff.1 q.1; simp [q.2, upto, bump]
  rintro _ c₂ ⟨rfl, -, A⟩
  rw [two_set, show bump (bump k 0 x) 1 x = upto (n + 1) by
    rcases due with ⟨rfl, rfl⟩ | ⟨q, rfl⟩
    exacts [bump_two .., by obtain ⟨y, rfl⟩ := Sum.isRight_iff.1 q; rfl]] at A
  exact fin c₂ _ (by simp) (by simp) A
/-- Both parties hold the histories `H`, and nothing is done from level `k` on. -/
def Both (old : ℕ) (l : ℕ → T.suite.Local) (H : ℕ → T.suite.Hist) (k : ℕ) : Prop := ∀ i, i = 0 ∨ i = 1 → (l i).hist = H ∧ Idle old (l i) k
theorem Both.mono {k k'} (B : Both old l H k) (h : k ≤ k') : Both old l H k' := fun i hi => ⟨(B i hi).1, (B i hi).2.mono h⟩
theorem run_release {ω} {e : T.suite.Proof} {i ok} {q : Place} {M N : Machine} (y : ok) (he : e.releases = some (spot q)) :
    Does ω i ok e (M.given (act (.release q.at)) N.quiet) b [] (((none, []), N), b, [.release (spot q)]) := by
  have : Suite.answer ok e (.release (spot q)) [] = (True, [.release (spot q)]) := if_pos ⟨y, he, nofun⟩
  show On ω ((if (Suite.answer ok e (.release (spot q)) []).1 then N.quiet else M.quiet).serve _ (b, (Suite.answer ok e (.release (spot q)) []).2)) _
  rw [this, if_pos trivial]; exact .pure _
section
variable (A : At cmd u c k notes (two M₀ M₁) l b) (one : One cmd) {w v₂ : rounds'.V}
include A one
theorem can_round {o o' nt nt' v v'} (due : Due cmd k n x) (ho : (asked x).elim True fun y => ∀ a ∈ y.2, u.2.1 y.1 a) (hp : Fits σ p) (r : level old p = j)
    (B : Both old l H j) (hw : w = part2 (site p).2 (v₂ + side (T := T) (·.1) .pad ((site p), H n)))
    (h₂ : Runs σ.tab 0 False (.none : T.suite.Proof) (Lists.step 0 n M₀ x) b [] (((o, nt), m₀), b₀, [.send (site p) v]))
    (g₂ : Runs σ.tab 1 False (.none : T.suite.Proof) (Lists.step 1 n M₁ x) b₀ [] (((o', nt'), m₁), b₁, [.send (site p) v'])) :
    Gets σ (round n x (fun _ => .none) w) c fun y c' => y = (o, o', v + v' + part2 (site p).2 v₂) ∧ ∃ l', Both old l' H (j + 1) ∧
      At cmd u c' (upto (n + 1)) (nt'.map (1, n, ·) ++ (nt.map (0, n, ·) ++ notes)) (two m₀ m₁) l' b₁ := by
  obtain ⟨s₀, t₀⟩ := emit_send (n := n) (e := .none) (.inl rfl) hp (B 0 (.inl rfl)).2 r v
  obtain ⟨s₁, t₁⟩ := emit_send (n := n) (e := .none) (.inr rfl) hp (B 1 (.inr rfl)).2 r v'
  refine pair_go A one due (fun _ => ⟨rfl, rfl⟩) ho (.ret _ _) h₂ (all_one s₀) (.ret _ _) g₂ (all_one s₁)
    fun c' l' e₀ e₁ A => .need rfl (.need rfl (.pure ⟨?_, l', fun i hi => ?_, A⟩))
  · simp only [(B 0 (.inl rfl)).1, (B 1 (.inr rfl)).1, hw]
    exact congrArg (o, o', ·) (zs_sum (·.1) .pad ((site p), H n) v v' v₂)
  · rcases hi with rfl | rfl
    exacts [e₀ ▸ ⟨(B 0 (.inl rfl)).1, t₀⟩, e₁ ▸ ⟨(B 1 (.inr rfl)).1, t₁⟩]
/-- A round of the two alone, in which each first takes over the history of its run `m`. -/
theorem can_follow {o o' nt nt' v v' m} (due : Due cmd k n x) (ho : (asked x).elim True fun y => ∀ a ∈ y.2, u.2.1 y.1 a) (hp : Fits σ p)
    (hS : (site p).2 = {0, 1}) (r : level old p = j) (B : Both old l H j)
    (h₂ : Runs σ.tab 0 False (.none : T.suite.Proof) (Lists.step 0 n M₀ x) b [] (((o, nt), m₀), b₀, [.follow m, .send (site p) v]))
    (g₂ : Runs σ.tab 1 False (.none : T.suite.Proof) (Lists.step 1 n M₁ x) b₀ [] (((o', nt'), m₁), b₁, [.follow m, .send (site p) v'])) :
    Gets σ (round n x (fun _ => .none) 0) c fun y c' => y = (o, o', v + v') ∧ ∃ l' H', Both old l' H' (j + 1) ∧
      At cmd u c' (upto (n + 1)) (nt'.map (1, n, ·) ++ (nt.map (0, n, ·) ++ notes)) (two m₀ m₁) l' b₁ := by
  let up (i : ℕ) := (l i).after i n .none (.follow m : Act rounds' rounds'.V F)
  have same : (up 0).hist = (up 1).hist := by simp only [up, Local.after, (B 0 (.inl rfl)).1, (B 1 (.inr rfl)).1]
  obtain ⟨s₀, t₀⟩ := emit_send (n := n) (l := up 0) (e := .none) (.inl rfl) hp (B 0 (.inl rfl)).2 r v
  obtain ⟨s₁, t₁⟩ := emit_send (n := n) (l := up 1) (e := .none) (.inr rfl) hp (B 1 (.inr rfl)).2 r v'
  refine pair_go A one due (fun _ => ⟨rfl, rfl⟩) ho (.ret _ _) h₂ (all_two (r := (.none, up 0)) (.ret _ _) s₀) (.ret _ _) g₂
    (all_two (r := (.none, up 1)) (.ret _ _) s₁) fun c' l' e₀ e₁ A => .need rfl (.need rfl (.pure ⟨?_, l', (up 1).hist, fun i hi => ?_, A⟩))
  · simp only [same]
    have := zs_sum (σ := σ) (·.1) .pad ((site p), (up 1).hist n) v v' 0
    simp only [part2, third, hS, show 2 ∉ ({0, 1} : Finset ℕ) by decide, if_false, List.sum_nil, add_zero] at this
    rw [this, add_zero]
  · rcases hi with rfl | rfl
    exacts [e₀ ▸ ⟨same, t₀⟩, e₁ ▸ ⟨rfl, t₁⟩]
theorem can_round₂ {y : In} {e : ℕ → T.suite.Proof} {q o o' v v'} (hk : k = upto (n + 1)) (hp : Fits σ p) (r : level old p = j) {j'} (kj : j' ≤ j)
    (R : ∀ i, i = 0 ∨ i = 1 → Ready σ old i n q (l i) (e i) H j') (hw : w = part2 (site p).2 (v₂ + side (T := T) (·.1) .pad ((site p), H n)))
    (h₂ : ∀ ok : Prop, ok → (e 0).passes = some (site q) → Runs σ.tab 0 ok (e 0) (Lists.step 0 n M₀ (.inr (.inl y))) b [] (((o, []), m₀), b, [.passes (site q), .send (site p) v]))
    (g₂ : ∀ ok : Prop, ok → (e 1).passes = some (site q) → Runs σ.tab 1 ok (e 1) (Lists.step 1 n M₁ (.inr (.inl y))) b [] (((o', []), m₁), b, [.passes (site q), .send (site p) v'])) :
    Gets σ (round n (.inr (.inl y)) e w) c fun y c' => y = (o, o', v + v' + part2 (site p).2 v₂) ∧ ∃ l', Both old l' H (j + 1) ∧
      At cmd u c' (upto (n + 1)) notes (two m₀ m₁) l' b := by
  obtain ⟨ps, i₀, ok, l₀, y₀, hr₀, q₀, U₀⟩ := R 0 (.inl rfl)
  obtain ⟨ps', -, ok', l₁, y₁, hr₁, q₁, U₁⟩ := R 1 (.inr rfl)
  obtain ⟨_, p₀⟩ := emit_passes (n := n) (l := l₀) (e := e 0) (.inl rfl) i₀
  obtain ⟨_, p₁⟩ := emit_passes (n := n) (l := l₁) (e := e 1) (.inr rfl) i₀
  obtain ⟨s₀, t₀⟩ := emit_send (n := n) (e := e 0) (.inl rfl) hp (U₀.mono kj) r v
  obtain ⟨s₁, t₁⟩ := emit_send (n := n) (e := e 1) (.inr rfl) hp (U₁.mono kj) r v'
  refine pair_go A one (.inr ⟨rfl, hk⟩) nofun trivial hr₀ (h₂ ok y₀ ps) (all_two p₀ s₀) hr₁ (g₂ ok' y₁ ps') (all_two p₁ s₁)
    fun c' l' e₀ e₁ A => .need rfl (.need rfl (.pure ⟨?_, l', fun i hi => ?_, A⟩))
  · simp only [q₀, q₁, hw]
    exact congrArg (o, o', ·) (zs_sum (·.1) .pad ((site p), H n) v v' v₂)
  · rcases hi with rfl | rfl
    exacts [e₀ ▸ ⟨q₀, t₀⟩, e₁ ▸ ⟨q₁, t₁⟩]
theorem can_vow {y : In} {δ δ' δ₂ h} {n₀ n₁ : State} (hk : k = upto (n + 1)) (hp : Fits σ p) (r : level old p = j) (a : Outer p)
    (B : Both old l H j) (hh : H n = h) (sum : δ + δ' + part2 (site p).2 δ₂ = 0)
    (h₂ : Runs σ.tab 0 False (.none : T.suite.Proof) (Lists.step 0 n M₀ (.inr (.inl y))) b [] (((none, []), m₀), b, [.commit (site p) δ]))
    (g₂ : Runs σ.tab 1 False (.none : T.suite.Proof) (Lists.step 1 n M₁ (.inr (.inl y))) b [] (((none, []), m₁), b, [.commit (site p) δ']))
    (g : ∀ (ok : Prop) (e : T.suite.Proof), ok → e.releases = some (site p) →
      Runs σ.tab 0 ok e (Lists.step 0 n m₀ (.inr (.inl .committed))) b [] (((none, []), n₀), b, [.release (site p)]))
    (g' : ∀ (ok : Prop) (e : T.suite.Proof), ok → e.releases = some (site p) →
      Runs σ.tab 1 ok e (Lists.step 1 n m₁ (.inr (.inl .committed))) b [] (((none, []), n₁), b, [.release (site p)])) :
    Gets σ (vow n y ((site p), h) δ₂) c fun e c' => ∃ l' H', (∀ i, i = 0 ∨ i = 1 → Ready σ old i n p (l' i) (e.1 i) H' (j + 1)) ∧ H' n = e.2 ∧
      (∀ m ≠ n, H' m = H m) ∧ At cmd u c' (upto (n + 1)) notes (two n₀ n₁) l' b := by
  have q₀ := (congrFun (B 0 (.inl rfl)).1 n).trans hh
  have q₁ := (congrFun (B 1 (.inr rfl)).1 n).trans hh
  obtain ⟨ok, l₀, l₂, y₀, a₀, r₀, R₀⟩ := check (.inl rfl) hp (B 0 (.inl rfl)).2 r a q₀ sum
  obtain ⟨ok', l₁, l₃, y₁, a₁, r₁, R₁⟩ := check (.inr rfl) hp (B 1 (.inr rfl)).2 r a q₁ sum
  rw [(B 0 (.inl rfl)).1] at R₀
  rw [(B 1 (.inr rfl)).1] at R₁
  refine pair_go A one (.inr ⟨rfl, hk⟩) nofun trivial (.ret _ _) h₂ (all_one (emit_commit (.inl rfl) hp (B 0 (.inl rfl)).2 r a q₀ δ))
    (.ret _ _) g₂ (all_one (emit_commit (.inr rfl) hp (B 1 (.inr rfl)).2 r a q₁ δ')) fun c l' e₀ e₁ A =>
      .need rfl (.need rfl ((can_hash A _ _ _).then ?_))
  rintro _ c ⟨rfl, A⟩
  refine pair_go (m₀ := n₀) (m₁ := n₁) (nt := []) (nt' := []) A one (.inr ⟨rfl, rfl⟩) nofun trivial (by rw [e₀]; exact a₀)
    (g _ _ y₀ rfl) (all_one r₀) (by rw [e₁]; exact a₁) (g' _ _ y₁ rfl) (all_one r₁)
    fun c l'' e₂ e₃ A => .need rfl (.need rfl (.pure ⟨l'', update H n _, fun i hi => ?_, update_self .., fun m hm => update_of_ne hm .., A⟩))
  simp only [pick_self, List.append_assoc, List.singleton_append]
  rcases hi with rfl | rfl
  · rw [e₂]; exact R₀
  · rw [e₃]; exact R₁
theorem can_end {y : In} {e : ℕ → T.suite.Proof} {nt nt'} (hk : k = upto (n + 1)) (R : ∀ i, i = 0 ∨ i = 1 → Ready σ old i n p (l i) (e i) H j)
    (h₂ : ∀ ok : Prop, ok → (e 0).passes = some (site p) → Runs σ.tab 0 ok (e 0) (Lists.step 0 n M₀ (.inr (.inl y))) b [] (((none, nt), m₀), b, [.passes (site p)]))
    (g₂ : ∀ ok : Prop, ok → (e 1).passes = some (site p) → Runs σ.tab 1 ok (e 1) (Lists.step 1 n M₁ (.inr (.inl y))) b [] (((none, nt'), m₁), b, [.passes (site p)])) :
    Gets σ (both n y e) c fun _ c' => ∃ l', Both old l' H j ∧
      At cmd u c' (upto (n + 1)) (nt'.map (1, n, ·) ++ (nt.map (0, n, ·) ++ notes)) (two m₀ m₁) l' b := by
  obtain ⟨ps, i₀, ok, l₀, y₀, hr₀, q₀⟩ := R 0 (.inl rfl)
  obtain ⟨ps', -, ok', l₁, y₁, hr₁, q₁⟩ := R 1 (.inr rfl)
  obtain ⟨_, p₀⟩ := emit_passes (n := n) (l := l₀) (e := e 0) (.inl rfl) i₀
  obtain ⟨_, p₁⟩ := emit_passes (n := n) (l := l₁) (e := e 1) (.inr rfl) i₀
  refine pair_go A one (.inr ⟨rfl, hk⟩) nofun trivial hr₀ (h₂ ok y₀ ps) (all_one p₀) hr₁ (g₂ ok' y₁ ps') (all_one p₁)
    fun _ l' e₀ e₁ A => .pure ⟨l', fun i hi => ?_, A⟩
  rcases hi with rfl | rfl
  exacts [e₀ ▸ q₀, e₁ ▸ q₁]
end

/-! ## The steps of a party -/
variable {g : ℕ → Fetched} {me : Fetched} {z : Draw} {ω : Table} {i : ℕ} {ok : Prop} {e : T.suite.Proof}
theorem run_passes {q : Place} {t r} {M : Machine} {k} (y : ok) (he : e.passes = some (spot q)) (h : Does ω i ok e k b (t ++ [.passes (spot q)]) r) :
    Does ω i ok e (M.given (act (.passes q.at)) k) b t r := by
  have : Suite.answer ok e (.passes (spot q)) t = (True, t ++ [.passes (spot q)]) := if_pos ⟨y, he⟩
  show On ω ((if (Suite.answer ok e (.passes (spot q)) t).1 then k else M.quiet).serve _ (b, (Suite.answer ok e (.passes (spot q)) t).2)) _
  rw [this, if_pos trivial]; exact h
theorem Does.of_eq {p : Party α} {t r r'} (e' : fixed ω (p.serve (narrow i ok e) (b, t)) = .pure r') (q : r' = r) :
    Does ω i ok e p b t r := by rw [Does, OneKey.Played.On, e', q]; exact Witness.mem_pure _
theorem k₀ {N} (may : b.may bad i old gen false = some N) (was : b.drawn old = some g) :
    Does ω i ok e (Machine.init.step i 0 (.inl (.keygen com (.keygen old)))) b []
    (((none, []), km old g i []), b.give i old false g, [.send (spot ⟨old, gen, none, []⟩) ((g i).keying.first true (g i).wide 0, 0)]) := by
  refine On.bind (a := (some (g i), b.give i old false g, [])) (On.map (a := (some (g i), b.give i old false g, 0)) ?_ _) ?_
  · simp only [Prep.answer, may, was, Option.elim]; exact .pure _
  · refine Does.of_eq (p := (fetched .init old false (g i)).keying i 0 old gen []) rfl ?_
    rw [show (fetched .init old false (g i)).got old false = g i by simp [fetched_got], show gen.weight Fp i = 0 from rfl, zero_smul]; rfl
theorem seed : Does ω i ok e ((km old g i []).step i 0 (.inr (.sums 0 (modP z.s).1 z.mb))) b []
    (((none, []), km old g i (view₁ z)), b, [.send (spot ⟨old, gen, none, view₁ z⟩) ((g i).keying.seed, 0)]) := by
  rw [km_step]; refine .of_eq rfl ?_; rw [km_got, km_next]; rfl
theorem chk : Does ω i ok e ((km old g i (view₁ z)).step i 0 (.inr (.seed z.sd))) b []
    (((none, []), km old g i (view₂ z)), b, [.commit (spot ⟨old, gen, none, view₂ z⟩) ((g i).keying.seedCheck true z.sd 0)]) := by
  rw [km_step]; refine .of_eq rfl ?_; rw [km_got, km_next]; rfl
variable {W : Weights} (hW : ω (.weights (label old) z.sd) = W) (hA : ω (.expandA z.sd.rho) = z.A)
include hW hA in
theorem chk' : Does ω i ok e ((km old g i (view₄ z)).step i 0 (.inr (.opened (Xi W z) (bitsOf (true, true)) (maskedImage z.A z.s z.κ)))) b []
    (((none, []), km old g i (view₅ W z)), b, [.commit (spot ⟨old, gen, none, view₅ W z⟩)
      ((g i).keying.openedCheck true W z.A (Xi W z - MoulinUnaided.shift W 0 z.mb) (bitsOf (true, true)) (maskedImage z.A z.s z.κ))]) := by
  rw [km_step]; refine .of_eq rfl ?_; rw [km_got, km_next, hW, hA]; rfl
include hW hA in
theorem opn (K : OneKey.Played.Keyed g me z) (hi : i = 0 ∨ i = 1) (y : ok) (he : e.passes = some (spot ⟨old, gen, none, view₂ z⟩)) :
    Does ω i ok e ((km old g i (.committed :: view₂ z)).step i 0 (.inr .go)) b [] (((some (old, z.sd, 0), []), km old g i (view₄ z)), b,
      [.passes (spot ⟨old, gen, none, view₂ z⟩), .send (spot ⟨old, gen, none, view₄ z⟩) ((g i).keying.opened true W z.A +
        if gen.first i then Field.opened.of (fun ι => group (MoulinUnaided.shift W 0 z.mb) ι, 0) else 0, 0)]) := by
  have l : listing W (g i).dealt.2 = 0 := funext fun _ => by simp [listing, (K.wide i (by omega)).2]
  rw [km_step]
  refine run_passes y he (.of_eq rfl ?_)
  simp only [Suite.answer, km_got, km_next, hW, hA, if_true, l]; rfl
include hW in
theorem fin {msg p} (F : Fine ω z.A z.s msg p) (K : OneKey.Played.Keyed g me z) (y : ok) (he : e.passes = some (spot ⟨old, gen, none, view₅ W z⟩)) {L} (hl : L = 0) :
    Does ω i ok e ((km old g i (.committed :: view₅ W z)).step i 0 (.inr (.listed L))) b []
      (((none, [.key (keyOn z)]), OneKey.Played.held old g z i), b, [.passes (spot ⟨old, gen, none, view₅ W z⟩)]) := by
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
  refine run_passes y he (.of_eq (congrArg (fun p => fixed ω (Prog.serve (narrow i ok e) p _)) (if_pos good)) ?_)
  rw [dq_eq F.short, show (km old g i _).store 0 old _ = OneKey.Played.held old g z i by simp only [km, OneKey.Played.held, Machine.store, set_set]; rfl]; rfl
theorem can_keygen {msg p} (F : Fine σ.tab z.A z.s msg p) (K : OneKey.Played.Keyed g me z) (one : One cmd) (h₀ : cmd 0 = .keygen crew (.inl (.keygen old))) {N} (hn : b.named old = some (gen, N))
    (hd : b.drawn old = some g) (hf : b.fetched = ∅) (ok : σ.ok' ((old, gen), 0, 1))
    (A : At cmd u c (upto 0) [] (fun _ => (.init, fun _ => none)) (fun _ => .init _) b) :
    Gets σ (keygen old me) c fun r c' => r = keyOn z ∧ ∃ l H, Both old l H 16 ∧ H 1 = [] ∧ At cmd u c' (upto 1) [(1, 0, .key (keyOn z)), (0, 0, .key (keyOn z))]
      (two (OneKey.Played.held old g z 0, fun _ => none) (OneKey.Played.held old g z 1, fun _ => none)) l ((b.give 0 old false g).give 1 old false g) := by
  have fits (L) : Fits σ (.inl ⟨old, gen, none, L⟩) := ⟨.inr rfl, .inr (.inr rfl), ok⟩
  have in2 {M : Type} [AddCommGroup M] (L) (y : M) : part2 (site (.inl ⟨old, gen, none, L⟩)).2 y = y :=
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
  have rel {i L w b} (ok : Prop) (e : T.suite.Proof) (y : ok) (he : e.releases = some (site (.inl ⟨old, gen, none, L⟩))) : Runs σ.tab i ok e
      (Lists.step i 0 (km old g i L, w) (.inr (.inl .committed))) b [] (((none, []), km old g i (.committed :: L), w), b, [.release (site (.inl ⟨old, gen, none, L⟩))]) :=
    reply 0 0 rfl (nt := []) (by rw [k₃]; exact run_release y he)
  replace A : At cmd u c (upto 0) [] (two (.init, fun _ => none) (.init, fun _ => none)) (fun _ => .init _) b := by convert A using 1; simp [two]
  refine (can_round (old := old) (j := 0) (H := fun _ => []) A one (.inl ⟨by rw [h₀], rfl⟩) (by exact trivial) (fits _) (by simp [level])
    (fun _ _ => ⟨rfl, fun _ _ => ⟨id, rfl, rfl, id, fun _ => id⟩⟩) (in2 _ _).symm
    (command 0 0 rfl (k₀ (N := N) (by simp [Prep.may, hn, hf, Task.S, com]) hd) rfl)
    (command 0 0 rfl (k₀ (N := N) (g := g) (by simp [Prep.may, Prep.give, hn, hf, Task.S, com]) (by simp [Prep.give])) rfl)).then ?_
  rintro _ c ⟨rfl, l, B, A⟩
  simp only [in2, Prod.fst_add, e₁, Field.of_self, Field.of_ne (show Field.load ≠ .conv by decide)]
  refine (can_round A one (.inr ⟨rfl, rfl⟩) (by exact trivial) (fits _) (by simp [level]) B (in2 _ _).symm (reply 0 0 rfl (nt' := []) seed) (reply 0 0 rfl (nt' := []) seed)).then ?_
  rintro _ c ⟨rfl, l, B, A⟩
  dsimp only
  rw [in2, Prod.fst_add, Prod.fst_add, e₂, Field.of_self, ungroup_group (show 12 ≤ 3 * 4 by decide)]
  refine (can_vow A one rfl (fits _) (by simp [level]) rfl B rfl (by rw [in2]; exact c₁) (reply 0 0 rfl chk) (reply 0 0 rfl chk) rel rel).then ?_
  rintro ⟨e, h⟩ c ⟨l, H, R, rfl, keep, A⟩
  refine (can_oracle _ c).lift.then ?_; rintro _ _ ⟨rfl, rfl⟩
  refine (can_oracle _ _).lift.then ?_; rintro _ _ ⟨rfl, rfl⟩
  rw [hW, hA]
  refine (can_round₂ (j := 4) A one rfl (fits _) (by simp [level]) (show 0 + 1 + 1 + 1 ≤ 4 by decide) R (in2 _ _).symm (fun _ y he => reply 0 0 rfl (opn hW hA K (.inl rfl) y he))
    fun _ y he => reply 0 0 rfl (opn hW hA K (.inr rfl) y he)).then ?_
  rintro _ c ⟨rfl, l, B, A⟩
  simp only [in2, Prod.fst_add, e₃, Field.of_self, ungroup_group (show 21 ≤ 3 * 7 by decide), leftInverse_invFun slotsAt_injective (maskedImage z.A z.s z.κ)]
  refine (can_vow A one rfl (fits _) (by simp [level]) rfl B rfl (by rw [in2]; exact c₂) (reply 0 0 rfl (chk' hW hA)) (reply 0 0 rfl (chk' hW hA)) rel rel).then ?_
  rintro ⟨e, h⟩ c ⟨l, H', R, -, keep', A⟩
  refine .need rfl (.need rfl ((can_end A one rfl R (fun _ y he => reply 0 0 rfl (nt' := [.key (keyOn z)]) (fin hW F K y he (funext fun j => by simp [l₂, pick_self]))) fun _ y he =>
    reply 0 0 rfl (nt' := [.key (keyOn z)]) (fin hW F K y he (funext fun j => by simp [l₂, pick_self]))).then ?_))
  rintro _ c ⟨l, B, A⟩
  exact .pure ⟨rfl, l, _, B.mono (show 4 + 1 + 1 ≤ 16 by decide), (keep' 1 one_ne_zero).trans (keep 1 one_ne_zero), A⟩
end MoulinUnaided.Requests.Played
