import MoulinUnaided.Proof.Joined.WireRounds
import MoulinUnaided.Proof.Joined.PathKeygen
/-! # Key generation of two honest parties on real messages, on shares that sum to the true values -/
noncomputable section
namespace MoulinUnaided.Joined.WirePath
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Suite Middle
open IdealSigner (Oracle)
open MoulinUnaided.Witness (caps table Shown One rankOf com gen set_set dq_zero bits_zero)
open _root_.MoulinUnaided.Joined.Path (clean Pair01 two two_zero two_one two_set upto bump bump_two Keyed keyOn km km_got km_step km_next view₁ view₂ view₄ view₅
  pair0 k₃ X_eq shift_eq)
variable {f : Functions} {α β : Type} {c : Cfg f} {cmd : ℕ → Command τ} {u : Rest} {k : ℕ → ℕ} {notes : List (ℕ × ℕ × Note τ)} {M₀ M₁ m₀ m₁ : Machine}
  {l : ℕ → (suite f).Local} {b b₀ b₁ : Prep} {x : Command τ ⊕ In} {e : (suite f).Proof} {H : ℕ → (suite f).Hist} {j n : ℕ} {p : Place}

/-! ## Both parties in turn -/
/-- The step starts the run `n` at both parties, or goes on in it. -/
def Due (cmd : ℕ → Command τ) (k : ℕ → ℕ) (n : ℕ) (x : Command τ ⊕ In) : Prop := x = .inl (cmd n) ∧ k = upto n ∨ x.isRight ∧ k = upto (n + 1)
theorem pair_go {ok ok' l₀ l₁ l₂ l₃ o o' nt nt' acts acts' ms ms' P} {g : _ → _ → Stops f β} (A : At cmd u c k notes (two M₀ M₁) l b)
    (one : One cmd) (due : Due cmd k n x) (he : x.isLeft → e = .none) (ho : (asked x).elim True fun y => u.2.1 y.1 y.2)
    (h₁ : On (cx (hear 0 (l 0) e)) (ok, l₀)) (h₂ : Runs 0 ok e (M₀.step 0 n x) b [] (((o, nt), m₀), b₀, acts))
    (h₃ : On (cx (emitAll (emit 0 n e) acts l₀)) (ms, l₁)) (g₁ : On (cx (hear 1 (l 1) e)) (ok', l₂))
    (g₂ : Runs 1 ok' e (M₁.step 1 n x) b₀ [] (((o', nt'), m₁), b₁, acts')) (g₃ : On (cx (emitAll (emit 1 n e) acts' l₂)) (ms', l₃))
    (fin : ∀ c' l', l' 0 = l₁ → l' 1 = l₃ →
      c'.log = (c.log.add (.step 0 n (x.map id (·, e)) (o, ms) nt)).add (.step 1 n (x.map id (·, e)) (o', ms') nt') →
      At cmd u c' (upto (n + 1)) (nt'.map (1, n, ·) ++ (nt.map (0, n, ·) ++ notes)) (two m₀ m₁) l' b₁ →
      Goes (g (o, ms) (o', ms')) c' P) : Goes (go 0 n x e >>= fun y => go 1 n x e >>= fun y' => g y y') c P := by
  refine (can_go A one (due.imp (fun q => ⟨q.1, by simp [q.2, upto], he (by rw [And.left q]; rfl)⟩) fun q => ⟨q.1, by simp [q.2, upto]⟩) ho h₁
    (by rw [two_zero]; exact h₂) h₃).then ?_
  rintro _ c₁ ⟨rfl, lg, A⟩
  refine (can_go A one (due.imp (fun q => ⟨q.1, by simp [q.1, q.2, upto, bump], he (by rw [And.left q]; rfl)⟩) fun q => ⟨q.1, ?_⟩) ho
    (by rw [update_of_ne one_ne_zero]; exact g₁) (by rw [update_of_ne one_ne_zero, two_one]; exact g₂) g₃).then ?_
  · obtain ⟨y, rfl⟩ := Sum.isRight_iff.1 q.1; simp [q.2, upto, bump]
  rintro _ c₂ ⟨rfl, lg', A⟩
  rw [two_set, show bump (bump k 0 x) 1 x = upto (n + 1) by
    rcases due with ⟨rfl, rfl⟩ | ⟨q, rfl⟩
    exacts [bump_two .., by obtain ⟨y, rfl⟩ := Sum.isRight_iff.1 q; rfl]] at A
  exact fin c₂ _ (by simp) (by simp) (lg ▸ lg') A
/-- Both parties hold the histories `H`, and nothing is done from rank `k` on. -/
def Both (l : ℕ → (suite f).Local) (H : ℕ → (suite f).Hist) (k : ℕ) : Prop := ∀ i, i = 0 ∨ i = 1 → (l i).hist = H ∧ Idle (l i) k
theorem Both.mono {k k'} (B : Both l H k) (h : k ≤ k') : Both l H k' := fun i hi => ⟨(B i hi).1, (B i hi).2.mono h⟩
theorem pads (v v' z : Val) : v + sg 0 z + (v' + sg 1 z) = v + v' := by simp only [sg, if_true, one_ne_zero, if_false]; abel
theorem answered {w w' : Log (Real J (suite f))} {o o' ms ms' nt nt' v v' z}
    (lg : w' = (w.add (.step 0 n (x.map id (·, e)) (o, ms) nt)).add (.step 1 n (x.map id (·, e)) (o', ms') nt'))
    (h : ms.getLast? = some (.padded (v + sg 0 z))) (h' : ms'.getLast? = some (.padded (v' + sg 1 z))) :
    w.events ⊆ w'.events ∧ Answered w' n x (v + v') := by
  have q : (x.map id (·, e)).map id (·.1) = x := by cases x <;> rfl
  subst lg
  exact ⟨fun _ m => .tail _ (.tail _ m), _, _, (pads ..).symm, ⟨_, _, _, .tail _ (.head _), q, h⟩, _, _, _, .head _, q, h'⟩
variable (A : At cmd u c k notes (two M₀ M₁) l b) (one : One cmd)
include A one
theorem can_round {o o' nt nt' v v'} (due : Due cmd k n x) (ho : (asked x).elim True fun y => u.2.1 y.1 y.2) (hp : Pair01 p) (r : rankOf p = j)
    (B : Both l H j) (h₂ : Runs 0 False (.none : (suite f).Proof) (M₀.step 0 n x) b [] (((o, nt), m₀), b₀, [.send p.at v]))
    (g₂ : Runs 1 False (.none : (suite f).Proof) (M₁.step 1 n x) b₀ [] (((o', nt'), m₁), b₁, [.send p.at v'])) :
    Goes (round n x .none) c fun y c' => y = (o, o', v + v') ∧ (c.log.events ⊆ c'.log.events ∧ Answered c'.log n x (v + v')) ∧ ∃ l', Both l' H (j + 1) ∧
      At cmd u c' (upto (n + 1)) (nt'.map (1, n, ·) ++ (nt.map (0, n, ·) ++ notes)) (two m₀ m₁) l' b₁ := by
  obtain ⟨s₀, t₀⟩ := emit_send (n := n) (e := .none) (.inl rfl) hp (B 0 (.inl rfl)).2 r v
  obtain ⟨s₁, t₁⟩ := emit_send (n := n) (e := .none) (.inr rfl) hp (B 1 (.inr rfl)).2 r v'
  refine pair_go A one due (fun _ => rfl) ho (.pure _) h₂ (all_one s₀) (.pure _) g₂ (all_one s₁) fun c' l' e₀ e₁ lg A =>
    .need rfl (.need rfl (.pure ⟨?_, answered lg rfl (by rw [(B 0 (.inl rfl)).1, (B 1 (.inr rfl)).1]; rfl), l', fun i hi => ?_, A⟩))
  · simp only [(B 0 (.inl rfl)).1, (B 1 (.inr rfl)).1, pads]
  · rcases hi with rfl | rfl
    exacts [e₀ ▸ ⟨(B 0 (.inl rfl)).1, t₀⟩, e₁ ▸ ⟨(B 1 (.inr rfl)).1, t₁⟩]
/-- A round in which each party first takes over the history of its run `m`. -/
theorem can_follow {o o' nt nt' v v' m} (due : Due cmd k n x) (ho : (asked x).elim True fun y => u.2.1 y.1 y.2) (hp : Pair01 p) (r : rankOf p = j)
    (B : Both l H j) (h₂ : Runs 0 False (.none : (suite f).Proof) (M₀.step 0 n x) b [] (((o, nt), m₀), b₀, [.follow m, .send p.at v]))
    (g₂ : Runs 1 False (.none : (suite f).Proof) (M₁.step 1 n x) b₀ [] (((o', nt'), m₁), b₁, [.follow m, .send p.at v'])) :
    Goes (round n x .none) c fun y c' => y = (o, o', v + v') ∧ (c.log.events ⊆ c'.log.events ∧ Answered c'.log n x (v + v')) ∧ ∃ l' H', Both l' H' (j + 1) ∧
      At cmd u c' (upto (n + 1)) (nt'.map (1, n, ·) ++ (nt.map (0, n, ·) ++ notes)) (two m₀ m₁) l' b₁ := by
  let up (i : ℕ) := (l i).after i n .none (.follow m : Act rounds Val F)
  have same : (up 0).hist = (up 1).hist := by simp only [up, Local.after, (B 0 (.inl rfl)).1, (B 1 (.inr rfl)).1]
  obtain ⟨s₀, t₀⟩ := emit_send (n := n) (l := up 0) (e := .none) (.inl rfl) hp (B 0 (.inl rfl)).2 r v
  obtain ⟨s₁, t₁⟩ := emit_send (n := n) (l := up 1) (e := .none) (.inr rfl) hp (B 1 (.inr rfl)).2 r v'
  refine pair_go A one due (fun _ => rfl) ho (.pure _) h₂ (all_two (r := (.none, up 0)) (.pure _) s₀) (.pure _) g₂
    (all_two (r := (.none, up 1)) (.pure _) s₁) fun c' l' e₀ e₁ lg A =>
      .need rfl (.need rfl (.pure ⟨?_, answered lg rfl (by rw [same]; rfl), l', (up 1).hist, fun i hi => ?_, A⟩))
  · simp only [same, pads]
  · rcases hi with rfl | rfl
    exacts [e₀ ▸ ⟨same, t₀⟩, e₁ ▸ ⟨rfl, t₁⟩]
theorem can_round₂ {y : In} {a o o' v v'} (hk : k = upto (n + 1)) (hp : Pair01 p) (r : rankOf p = j) {j'} (kj : j' ≤ j)
    (R : ∀ i, i = 0 ∨ i = 1 → Ready i n a (l i) e H j')
    (h₂ : ∀ ok : Prop, ok → e.passes = some a → Runs 0 ok e (M₀.step 0 n (.inr y)) b [] (((o, []), m₀), b, [.passes a, .send p.at v]))
    (g₂ : ∀ ok : Prop, ok → e.passes = some a → Runs 1 ok e (M₁.step 1 n (.inr y)) b [] (((o', []), m₁), b, [.passes a, .send p.at v'])) :
    Goes (round n (.inr y) e) c fun y c' => y = (o, o', v + v') ∧ ∃ l', Both l' H (j + 1) ∧ At cmd u c' (upto (n + 1)) notes (two m₀ m₁) l' b := by
  obtain ⟨ps, i₀, ok, l₀, y₀, hr₀, q₀, U₀⟩ := R 0 (.inl rfl)
  obtain ⟨-, i₁, ok', l₁, y₁, hr₁, q₁, U₁⟩ := R 1 (.inr rfl)
  obtain ⟨_, p₀⟩ := emit_passes (n := n) (l := l₀) (e := e) i₀
  obtain ⟨_, p₁⟩ := emit_passes (n := n) (l := l₁) (e := e) i₁
  obtain ⟨s₀, t₀⟩ := emit_send (n := n) (e := e) (.inl rfl) hp (U₀.mono kj) r v
  obtain ⟨s₁, t₁⟩ := emit_send (n := n) (e := e) (.inr rfl) hp (U₁.mono kj) r v'
  refine pair_go A one (.inr ⟨rfl, hk⟩) nofun trivial hr₀ (h₂ ok y₀ ps) (all_two p₀ s₀) hr₁ (g₂ ok' y₁ ps) (all_two p₁ s₁)
    fun c' l' e₀ e₁ _ A => .need rfl (.need rfl (.pure ⟨?_, l', fun i hi => ?_, A⟩))
  · simp only [q₀, q₁, pads]
  · rcases hi with rfl | rfl
    exacts [e₀ ▸ ⟨q₀, t₀⟩, e₁ ▸ ⟨q₁, t₁⟩]
omit A one in
theorem run_release {i ok a} {M N : Machine} (y : ok) (he : e.releases = some a) :
    Runs i ok e (M.given (act (.release a)) N.quiet) b [] (((none, []), N), b, [.release a]) := by
  have : Suite.answer ok e (.release a) [] = (True, [.release a]) := if_pos ⟨y, he, nofun⟩
  show On ((if (Suite.answer ok e (.release a) []).1 then N.quiet else M.quiet).serve _ (b, (Suite.answer ok e (.release a) []).2)) _
  rw [this, if_pos trivial]; exact .pure _
theorem can_vow {y : In} {δ δ'} {n₀ n₁ : Machine} (hk : k = upto (n + 1)) (hp : Pair01 p) (r : rankOf p = j) (a : p.attempt = none)
    (B : Both l H j) (sum : δ + δ' = 0)
    (h₂ : Runs 0 False (.none : (suite f).Proof) (M₀.step 0 n (.inr y)) b [] (((none, []), m₀), b, [.commit p.at δ]))
    (g₂ : Runs 1 False (.none : (suite f).Proof) (M₁.step 1 n (.inr y)) b [] (((none, []), m₁), b, [.commit p.at δ']))
    (g : m₀.step 0 n (.inr .committed) = m₀.given (act (.release p.at)) n₀.quiet)
    (g' : m₁.step 1 n (.inr .committed) = m₁.given (act (.release p.at)) n₁.quiet) :
    Goes (vow n y p) c fun e c' => ∃ l' H', (∀ i, i = 0 ∨ i = 1 → Ready i n p.at (l' i) e H' (j + 1)) ∧
      At cmd u c' (upto (n + 1)) notes (two n₀ n₁) l' b := by
  have q₀ := congrFun (B 0 (.inl rfl)).1 n
  have q₁ := congrFun (B 1 (.inr rfl)).1 n
  obtain ⟨ok, l₀, l₂, y₀, a₀, r₀, R₀⟩ := check (.inl rfl) hp (B 0 (.inl rfl)).2 r a q₀ sum
  obtain ⟨ok', l₁, l₃, y₁, a₁, r₁, R₁⟩ := check (.inr rfl) hp (B 1 (.inr rfl)).2 r a q₁ sum
  rw [(B 0 (.inl rfl)).1] at R₀
  rw [(B 1 (.inr rfl)).1] at R₁
  refine pair_go A one (.inr ⟨rfl, hk⟩) nofun trivial (.pure _) h₂ (all_one (emit_commit (.inl rfl) hp (B 0 (.inl rfl)).2 r a q₀ δ))
    (.pure _) g₂ (all_one (emit_commit (.inr rfl) hp (B 1 (.inr rfl)).2 r a q₁ δ')) fun c l' e₀ e₁ _ A => .need rfl (.need rfl ?_)
  refine pair_go (m₀ := n₀) (m₁ := n₁) (nt := []) (nt' := []) A one (.inr ⟨rfl, rfl⟩) nofun trivial (by rw [e₀]; exact a₀)
    (by rw [g]; exact run_release y₀ rfl) (all_one r₀) (by rw [e₁]; exact a₁) (by rw [g']; exact run_release y₁ rfl) (all_one r₁)
    fun c l'' e₂ e₃ _ A => .need rfl (.need rfl (.pure ⟨l'', update H n (H n ++ [.inl (listOf p.at.2 (pick (sealed f p (H n) 0 δ) (sealed f p (H n) 1 δ'))),
      .inr (listOf p.at.2 fun _ => default)]), fun i hi => ?_, A⟩))
  simp only [pick_self]
  rcases hi with rfl | rfl
  · rw [e₂]; exact R₀
  · rw [e₃]; exact R₁
theorem can_end {y : In} {a nt nt'} (hk : k = upto (n + 1)) (R : ∀ i, i = 0 ∨ i = 1 → Ready i n a (l i) e H j)
    (h₂ : ∀ ok : Prop, ok → e.passes = some a → Runs 0 ok e (M₀.step 0 n (.inr y)) b [] (((none, nt), m₀), b, [.passes a]))
    (g₂ : ∀ ok : Prop, ok → e.passes = some a → Runs 1 ok e (M₁.step 1 n (.inr y)) b [] (((none, nt'), m₁), b, [.passes a])) :
    Goes (close n y e) c fun _ c' => ∃ l', Both l' H j ∧
      At cmd u c' (upto (n + 1)) (nt'.map (1, n, ·) ++ (nt.map (0, n, ·) ++ notes)) (two m₀ m₁) l' b := by
  obtain ⟨ps, i₀, ok, l₀, y₀, hr₀, q₀⟩ := R 0 (.inl rfl)
  obtain ⟨-, i₁, ok', l₁, y₁, hr₁, q₁⟩ := R 1 (.inr rfl)
  obtain ⟨_, p₀⟩ := emit_passes (n := n) (l := l₀) (e := e) i₀
  obtain ⟨_, p₁⟩ := emit_passes (n := n) (l := l₁) (e := e) i₁
  refine pair_go A one (.inr ⟨rfl, hk⟩) nofun trivial hr₀ (h₂ ok y₀ ps) (all_one p₀) hr₁ (g₂ ok' y₁ ps) (all_one p₁)
    fun _ l' e₀ e₁ _ A => .need rfl (Can.pure ⟨(), rfl, l', fun i hi => ?_, A⟩)
  rcases hi with rfl | rfl
  exacts [e₀ ▸ q₀, e₁ ▸ q₁]
omit A one

/-! ## The steps of a party -/
variable {g : ℕ → Fetched} {z : Keying} {i : ℕ} {ok : Prop}
theorem run_passes {a t r} {M : Machine} {k} (y : ok) (he : e.passes = some a) (h : Runs i ok e k b (t ++ [.passes a]) r) :
    Runs i ok e (M.given (act (.passes a)) k) b t r := by
  have : Suite.answer ok e (.passes a) t = (True, t ++ [.passes a]) := if_pos ⟨y, he⟩
  show On ((if (Suite.answer ok e (.passes a) t).1 then k else M.quiet).serve _ (b, (Suite.answer ok e (.passes a) t).2)) _
  rw [this, if_pos trivial]; exact h
theorem Runs.of_eq {p : Party α} {t r r'} (e' : fixed table (p.serve (host i ok e) (b, t)) = .pure r') (q : r' = r) : Runs i ok e p b t r := by
  rw [Runs, On, e', q]; exact Witness.mem_pure _
theorem first {N} (may : b.may clean i 0 gen false = some N) (old : b.drawn 0 = some g) : Runs i ok e (Machine.init.step i 0 (.inl (.keygen com (.keygen 0)))) b []
    (((none, []), km g i []), b.give i 0 false g, [.send (Place.at ⟨0, gen, none, []⟩) ((g i).keying.first true (g i).wide 0)]) := by
  refine On.bind (a := (some (g i), b.give i 0 false g, [])) (On.map (a := (some (g i), b.give i 0 false g, 0)) ?_ _) ?_
  · simp only [Prep.answer, may, old, Option.elim]; exact .pure _
  · refine Runs.of_eq (p := (fetched .init 0 false (g i)).keying i 0 0 gen []) rfl ?_
    rw [show (fetched .init 0 false (g i)).got 0 false = g i by simp [fetched_got]]; rfl
theorem seed : Runs i ok e ((km g i []).step i 0 (.inr (.sums 0 0 z.mb))) b []
    (((none, []), km g i (view₁ z)), b, [.send (Place.at ⟨0, gen, none, view₁ z⟩) (g i).keying.seed]) := by
  rw [km_step]; refine .of_eq rfl ?_; rw [km_got, km_next]; rfl
theorem chk : Runs i ok e ((km g i (view₁ z)).step i 0 (.inr (.seed z.sd))) b []
    (((none, []), km g i (view₂ z)), b, [.commit (Place.at ⟨0, gen, none, view₂ z⟩) ((g i).keying.seedCheck true z.sd 0)]) := by
  rw [km_step]; refine .of_eq rfl ?_; rw [km_got, km_next]; rfl
theorem chk' : Runs i ok e ((km g i (view₄ z)).step i 0 (.inr (.opened 0 (bitsOf (true, true)) (Path.image z)))) b []
    (((none, []), km g i (view₅ z)), b, [.commit (Place.at ⟨0, gen, none, view₅ z⟩)
      ((g i).keying.openedCheck true 0 0 (0 - MoulinUnaided.shift 0 0 z.mb) (bitsOf (true, true)) (Path.image z))]) := by
  rw [km_step]; refine .of_eq rfl ?_; rw [km_got, km_next]; rfl
theorem opn (K : Keyed g z) (hi : i = 0 ∨ i = 1) (y : ok) (he : e.passes = some (Place.at ⟨0, gen, none, view₂ z⟩)) :
    Runs i ok e ((km g i (.committed :: view₂ z)).step i 0 (.inr .go)) b [] (((some (0, z.sd, 0), []), km g i (view₄ z)), b,
      [.passes (Place.at ⟨0, gen, none, view₂ z⟩), .send (Place.at ⟨0, gen, none, view₄ z⟩) ((g i).keying.opened true 0 0 +
        if gen.first i then Field.opened.of (fun ι => group (MoulinUnaided.shift 0 0 z.mb) ι, 0) else 0)]) := by
  have l : listing 0 (g i).dealt.2 = 0 := funext fun _ => by simp [listing, (K.wide i (by omega)).2]
  rw [km_step]
  refine run_passes y he (.of_eq rfl ?_)
  simp only [km_got, km_next, table, if_true, l]; rfl
theorem fin (y : ok) (he : e.passes = some (Place.at ⟨0, gen, none, view₅ z⟩)) {L} (hl : L = 0) :
    Runs i ok e ((km g i (.committed :: view₅ z)).step i 0 (.inr (.listed L))) b []
      (((none, [.key (keyOn z)]), Path.held g z i), b, [.passes (Place.at ⟨0, gen, none, view₅ z⟩)]) := by
  have good : Accepted (bitsOf (true, true)) (Path.image z) ∧ Conforms com (table (.weights (label 0) z.sd)) 0 (dqOf 0 0) L :=
    ⟨⟨rfl, rfl, fun c => by rw [Path.image_val, mul_comm]; exact Nat.mul_lt_mul_of_pos_right (z.κ c).2 (by decide)⟩,
      fun j => ⟨0, by simp, by simp [weigh, dq_zero], by simp [hl]⟩⟩
  rw [km_step]
  refine run_passes y he (.of_eq (congrArg (fun p => fixed table (Prog.serve (host i ok e) p _)) (if_pos good)) ?_)
  rw [dq_zero, show (km g i _).store 0 0 _ = Path.held g z i by simp only [km, Path.held, Machine.store, set_set]; rfl]; rfl

/-! ## The relay -/
/-- The rounds that open the key. The relay adds the padded messages and returns each sum, and it passes the checks on. It stops where
a message or a listed value is missing. -/
def keygen : Stops f Key := do
  let (_, _, v) ← round 0 (.inl (.keygen com (.keygen 0))) .none
  let x₁ := In.sums (v .load) (v .conv).1 (v .conv).2
  let (_, _, s) ← round 0 (.inr x₁) .none
  let sd : LateSeed := ungroup (s .seed)
  let e ← vow 0 (.seed sd) ⟨0, gen, none, [.seed sd, x₁]⟩
  let (l, l', o) ← round 0 (.inr .go) e; let l ← need l; let l' ← need l'
  let t := invFun slotsAt (o .opened).2.2; let x₃ := In.opened (ungroup (o .opened).1) (o .opened).2.1 t
  let e ← vow 0 x₃ ⟨0, gen, none, [x₃, .go, .committed, .seed sd, x₁]⟩
  close 0 (.listed fun j => (if j = 0 then l else l').2.2) e
  pure (keyOf sd t)
theorem can_keygen (K : Keyed g z) (one : One cmd) (h₀ : cmd 0 = .keygen com (.keygen 0)) {N} (hn : b.named 0 = some (gen, N))
    (hd : b.drawn 0 = some g) (hf : b.fetched = ∅) (A : At cmd u c (upto 0) [] (fun _ => .init) (fun _ => .init _) b) :
    Goes keygen c fun r c' => r = keyOn z ∧ ∃ l H, Both l H 16 ∧ At cmd u c' (upto 1) [(1, 0, .key (keyOn z)), (0, 0, .key (keyOn z))]
      (two (Path.held g z 0) (Path.held g z 1)) l ((b.give 0 0 false g).give 1 0 false g) := by
  have e₁ : (g 0).keying.first true (g 0).wide 0 + (g 1).keying.first true (g 1).wide 0 = Field.conv.of (0, z.mb) := by
    rw [← KeyingShare.first_add, K.sum, (K.wide 0 (by omega)).1, (K.wide 1 le_rfl).1, add_zero, add_zero]
    refine (Keying.first_total z 0 true 0 0).trans ?_
    simp only [if_true, zero_add, K.key, KeyVec.s1_zero]
    exact congrArg _ (by ext <;> simp)
  have e₂ : (g 0).keying.seed + (g 1).keying.seed = Field.seed.of fun ι => group z.sd ι := by
    rw [← KeyingShare.seed_add, K.sum]; exact Keying.seed_total z 0
  have e₃ : (g 0).keying.opened true 0 0 + (if gen.first 0 then Field.opened.of (fun ι => group (MoulinUnaided.shift 0 0 z.mb) ι, 0) else 0) +
      ((g 1).keying.opened true 0 0 + if gen.first 1 then Field.opened.of (fun ι => group (MoulinUnaided.shift 0 0 z.mb) ι, 0) else 0) =
      Field.opened.of (0, bitsOf (true, true), slotsAt (Path.image z)) := by
    rw [if_pos (by decide), if_neg (by decide), add_zero, add_right_comm, ← KeyingShare.opened_add, K.sum]
    refine (congrArg (· + _) (Keying.opened_total z 0 true 0 0)).trans ((Field.of_add ..).symm.trans (congrArg _ ?_))
    simp only [if_true, X_eq K, shift_eq, bits_zero, Prod.mk_add_mk, add_zero]
    exact Prod.ext (funext fun ι => (group_add ..).symm.trans (by rw [add_neg_cancel, group_zero]; rfl)) rfl
  have c₁ : (g 0).keying.seedCheck true z.sd 0 + (g 1).keying.seedCheck true z.sd 0 = 0 := by
    rw [← KeyingShare.seedCheck_add, K.sum]
    refine Eq.trans ?_ ((Keying.seedCheck_total z 0 true z.sd 0).trans (by simp))
    simp only [KeyingShare.seedCheck, if_true]
  have c₂ : (g 0).keying.openedCheck true 0 0 (0 - MoulinUnaided.shift 0 0 z.mb) (bitsOf (true, true)) (Path.image z) +
      (g 1).keying.openedCheck true 0 0 (0 - MoulinUnaided.shift 0 0 z.mb) (bitsOf (true, true)) (Path.image z) = 0 := by
    rw [← KeyingShare.openedCheck_add, K.sum]
    refine Eq.trans ?_ ((Keying.openedCheck_total z 0 true 0 0 (0 - MoulinUnaided.shift 0 0 z.mb) (bitsOf (true, true)) (Path.image z)).trans
      (by simp [X_eq K, shift_eq, bits_zero, Path.image]))
    simp only [KeyingShare.openedCheck, if_true]
  replace A : At cmd u c (upto 0) [] (two .init .init) (fun _ => .init _) b := by convert A using 1; simp [two]
  refine (can_round (j := 0) (H := fun _ => []) A one (.inl ⟨by rw [h₀], rfl⟩) (by exact trivial) (pair0 _) rfl (fun _ _ => ⟨rfl, fun _ _ => ⟨id, rfl, rfl, id, fun _ => id⟩⟩)
    (first (N := N) (by simp [Prep.may, hn, hf, clean, Task.S, com]) hd)
    (first (N := N) (g := g) (by simp [Prep.may, Prep.give, hn, hf, clean, Task.S, com]) (by simp [Prep.give]))).then ?_
  rintro _ c ⟨rfl, -, l, B, A⟩
  simp only [e₁, Field.of_self, Field.of_ne (show Field.load ≠ .conv by decide)]
  refine (can_round A one (.inr ⟨rfl, rfl⟩) (by exact trivial) (pair0 _) rfl B seed seed).then ?_
  rintro _ c ⟨rfl, -, l, B, A⟩
  simp only [e₂, Field.of_self, ungroup_group (show 12 ≤ 3 * 4 by decide)]
  refine (can_vow A one rfl (pair0 _) rfl rfl B c₁ chk chk (k₃ _) (k₃ _)).then ?_
  rintro e c ⟨l, h, R, A⟩
  refine (can_round₂ (j := 4) A one rfl (pair0 _) rfl (show 2 + 1 ≤ 4 by decide) R (fun _ => opn K (.inl rfl)) fun _ => opn K (.inr rfl)).then ?_
  rintro _ c ⟨rfl, l, B, A⟩
  refine .need rfl (.need rfl ?_)
  simp only [e₃, Field.of_self, ungroup_zero, leftInverse_invFun slotsAt_injective (Path.image z)]
  refine (can_vow A one rfl (pair0 _) rfl rfl B c₂ chk' chk' (k₃ _) (k₃ _)).then ?_
  rintro e c ⟨l, h, R, A⟩
  refine (can_end A one rfl R (fun _ y he => fin y he (funext fun j => by simp)) fun _ y he => fin y he (funext fun j => by simp)).then ?_
  rintro _ c ⟨l, B, A⟩
  exact .pure ⟨rfl, l, _, B.mono (show 5 + 1 ≤ 16 by decide), A⟩
end MoulinUnaided.Joined.WirePath
