import MoulinUnaided.Carries.Proof.Active.ResharedPath
import MoulinUnaided.Proof.Active.ResharedLater
/-! # The later rounds of the key generation and of the resharing -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.OneKey.Reshared
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Suite MoulinUnaided.Joined MoulinUnaided.Played Middle
open IdealSigner (Oracle)
open MoulinUnaided.Witness (set_set set_runs mem_unif mem_pure)
open _root_.MoulinUnaided.Joined.Path (bump)
open MoulinUnaided.Active.Reshared
open MoulinUnaided.OneKey.Played (On On.pure On.bind On.map bad pick pick_self level com)
variable {T : Tools G₅} {σ : Streams T} {α β : Type} {c : CfgC T} {u : Rest T} {M M₁ M₂ : ℕ → Machine} {l : ℕ → T.suite.Local} {b : Prep}
  {x : Command τ ⊕ In} {H : ℕ → T.suite.Hist} {i j k n old sid : ℕ} {p : Place} {t : Task}

/-! ## Both old parties in turn -/
/-- Both old parties started `k` runs, and party 3 has done nothing. -/
def TwoC (u : Rest T) (c : CfgC T) (k : ℕ) (M : ℕ → Machine) (l : ℕ → T.suite.Local) (b : Prep) : Prop := ∃ k' M' l', AtC u c k' M' l' b ∧
  (∀ i, i = 0 ∨ i = 1 → k' i = k ∧ M' i = M i ∧ l' i = l i) ∧ k' 3 = 0 ∧ M' 3 = .init ∧ l' 3 = .init _
theorem can_bothC {e : ℕ → T.suite.Proof} {B : ℕ → Prep} {P : ℕ → List T.suite.Msg → T.suite.Local → Prop} (A : TwoC u c k M l (B 0))
    (due : (∃ t, x = .inl t ∧ (∀ r, t ≠ .sign r) ∧ k = n ∧ e = fun _ => .none) ∨ x.isRight ∧ k = n + 1)
    (h : ∀ i, i = 0 ∨ i = 1 → ∃ ok l₁ o nt acts ms l₂, Cx σ i (hear i (l i) (e i)) (ok, l₁) ∧
      Runs σ.tab i ok (e i) ((M i).step i n x) (B i) [] (((o, nt), M₁ i), B (i + 1), acts) ∧ Cx σ i (emitAll (emit i n (e i)) acts l₁) (ms, l₂) ∧ P i ms l₂) :
    GetsC σ (bothC n x e) c fun r c' => ∃ l', TwoC u c' (n + 1) M₁ l' (B 2) ∧ P 0 r.1 (l' 0) ∧ P 1 r.2 (l' 1) := by
  obtain ⟨k', M', l', A, S, k₃, M₃, l₃⟩ := A
  obtain ⟨a₀, a₁, a₂⟩ := S 0 (.inl rfl)
  obtain ⟨b₀, b₁, b₂⟩ := S 1 (.inr rfl)
  obtain ⟨_, _, _, _, _, ms, l₀, h₁, h₂, h₃, h₄⟩ := h 0 (.inl rfl)
  obtain ⟨_, _, _, _, _, ms', l₁, g₁, g₂, g₃, g₄⟩ := h 1 (.inr rfl)
  have d (i) : Due k n x (e i) := due.imp (fun ⟨t, q, no, q', q''⟩ => ⟨t, q, no, q'.symm, congrFun q'' i⟩) fun q => ⟨q.1, by omega⟩
  have other (k : ℕ → ℕ) {i j} (ne : j ≠ i) : bump k i x j = k j := by unfold bump; split_ifs; exacts [update_of_ne ne .., rfl]
  have self (f : ℕ → ℕ) (i) (q : f i = k) : bump f i x i = n + 1 := by
    rcases due with ⟨_, rfl, -, rfl, -⟩ | ⟨r, rfl⟩
    exacts [by simp [bump, q], by obtain ⟨y, rfl⟩ := Sum.isRight_iff.1 r; exact q]
  refine (can_goC (by decide) A (a₀ ▸ d 0) (a₂ ▸ h₁) (a₁ ▸ h₂) h₃).then ?_
  rintro _ c₁ ⟨rfl, A⟩
  refine (can_goC (by decide) A (by rw [other _ one_ne_zero, b₀]; exact d 1) (by rw [update_of_ne one_ne_zero, b₂]; exact g₁)
    (by rw [update_of_ne one_ne_zero, b₁]; exact g₂) g₃).then ?_
  rintro _ c₂ ⟨rfl, A⟩
  refine .pure ⟨pick l₀ l₁ l₁, ⟨_, _, _, A, fun i hi => ?_, ?_, by simpa using M₃, by simpa using l₃⟩, h₄, g₄⟩
  · rcases hi with rfl | rfl
    exacts [⟨(other _ zero_ne_one).trans (self _ _ a₀), by simp, by simp [OneKey.Played.pick]⟩,
      ⟨self _ _ ((other _ one_ne_zero).trans b₀), by simp, by simp [OneKey.Played.pick]⟩]
  · rw [other _ (by decide), other _ (by decide), k₃]
theorem TwoC.hash (A : TwoC u c k M l b) (a j r) :
    GetsC σ (.mk (resourceC (.inr (.G a j r)))) c fun y c' => y = (default, 0) ∧ TwoC u c' k M l b :=
  let ⟨_, _, _, A, S⟩ := A; (can_hashC A a j r).mono fun _ _ q => ⟨q.1, _, _, _, q.2, S⟩
variable {ω : Table} {ok : Prop} {e : T.suite.Proof}
theorem can_sendC {B : ℕ → Prep} (A : TwoC u c k M l (B 0)) (due : (∃ t, x = .inl t ∧ (∀ r, t ≠ .sign r) ∧ k = n) ∨ x.isRight ∧ k = n + 1) (hp : Fits σ p)
    (r : level old p = j) (U : Both old l H j) (h : ∀ i, i = 0 ∨ i = 1 → ∃ v,
      Runs σ.tab i False (.none : T.suite.Proof) ((M i).step i n x) (B i) [] (((none, []), M₁ i), B (i + 1), [.send p.at v])) :
    GetsC σ (bothC n x fun _ => .none) c fun _ c' => ∃ l', TwoC u c' (n + 1) M₁ l' (B 2) ∧ Both old l' H (j + 1) :=
  (can_bothC (P := fun _ _ l => l.hist = H ∧ Idle old l (j + 1)) A (due.imp_left fun ⟨t, a, b, c⟩ => ⟨t, a, b, c, rfl⟩) fun i hi =>
    let ⟨v, h⟩ := h i hi; let ⟨s, t⟩ := emit_send (n := n) (e := .none) hi hp (U i hi).2 r v
    ⟨_, _, _, _, _, _, _, .ret _ _, h, all_one s, (U i hi).1, t⟩).mono fun _ _ ⟨l', A, a, b⟩ =>
      ⟨l', A, Both.of (P := fun _ l => l.hist = H ∧ Idle old l (j + 1)) a b⟩
theorem can_vowC {y : In} {h} (A : TwoC u c (n + 1) M l b) (hp : Fits σ p) (r : level old p = j) (a : p.attempt = none) (U : Both old l H j) (hh : H n = h)
    (h₂ : ∀ i, ∃ δ, Runs σ.tab i False (.none : T.suite.Proof) ((M i).step i n (.inr y)) b [] (((none, []), M₁ i), b, [.commit p.at δ]))
    (g : ∀ i, (M₁ i).step i n (.inr .committed) = (M₁ i).given (act (.release p.at)) (M₂ i).quiet) :
    GetsC σ (vowC n y (p.at, h)) c fun e c' => ∃ l', TwoC u c' (n + 1) M₂ l' b ∧
      ∀ i, i = 0 ∨ i = 1 → Ready σ old i n p (l' i) (e.1 i) (update H n e.2) (j + 1) := by
  choose δ h₂ using h₂
  have q (i hi) := (congrFun (U i hi).1 n).trans hh
  let z := -(δ 0 + zs σ 0 (·.2.1) .check (p.at, h) + (δ 1 + zs σ 1 (·.2.1) .check (p.at, h)))
  refine (can_bothC (B := fun _ => b) (P := fun i ms l' => ms = [.commitment (sealed σ p h i (δ i)) (tg σ i (.commitment (sealed σ p h i (δ i))) (p.at, h) p.at.2)] ∧
    l' = (l i).vow n p.at (sealed σ p h i (δ i)) default) A (.inr ⟨rfl, rfl⟩) fun i hi =>
      ⟨_, _, _, _, _, _, _, .ret _ _, h₂ i, all_one (emit_commit hi hp (U i hi).2 r a (q i hi) (δ i)), rfl, rfl⟩).then ?_
  rintro ⟨_, _⟩ c ⟨l', A, ⟨rfl, e₀⟩, rfl, e₁⟩
  refine .need rfl (.need rfl ((A.hash _ _ _).then ?_))
  rintro _ c ⟨rfl, A⟩
  refine (can_drawC (a := z) (mem_unif _)).then ?_
  rintro _ _ ⟨rfl, rfl⟩
  let h' := h ++ [.inl (listOf p.at.2 (pick (sealed σ p h 0 (δ 0)) (sealed σ p h 1 (δ 1)) (default, 0 + shareBits z)))]
  refine (can_bothC (B := fun _ => b) (M₁ := M₂) (P := fun i ms l' => ms = [.opening default (tg σ i (.opening default) (p.at, h') p.at.2)] ∧
    Ready σ old i n p l' (.openings p.at (fun _ => default) (pick (pair σ (.opening default, 0, 1, p.at, h')).2.2
      (pair σ (.opening default, 1, 0, p.at, h')).2.2 (known (.opening default, 2, i, p.at, h')).2.2))
      (update H n (h' ++ [.inr (listOf p.at.2 fun _ => default)])) (j + 1)) A (.inr ⟨rfl, rfl⟩) fun i hi => ?_).then ?_
  · obtain ⟨ok, l₀, l₂, y₀, a₀, r₀, R₀⟩ := check hi hp (U i hi).2 r a (q i hi) (δ := δ 0) (δ' := δ 1) (y := z) (add_neg_cancel _)
    rw [(U i hi).1] at R₀
    refine ⟨ok, l₀, _, _, _, _, l₂, ?_, by rw [g]; exact run_release y₀ rfl, all_one r₀, rfl, by simpa only [h', List.append_assoc, List.singleton_append] using R₀⟩
    rcases hi with rfl | rfl
    exacts [by rw [e₀]; exact a₀, by rw [e₁]; exact a₀]
  rintro ⟨_, _⟩ c ⟨l'', A, ⟨rfl, R₀⟩, rfl, R₁⟩
  refine .need rfl (.need rfl (.pure ⟨l'', A, fun i hi => ?_⟩))
  simp only [pick_self]
  rcases hi with rfl | rfl; exacts [R₀, R₁]
/-- Both parties pass the check at `q`, and they may send at `p` in the same step. -/
theorem can_passC {y : In} {e : ℕ → T.suite.Proof} {q j'} (A : TwoC u c (n + 1) M l b) (hp : Fits σ p) (r : level old p = j) (kj : j' ≤ j)
    (R : ∀ i, i = 0 ∨ i = 1 → Ready σ old i n q (l i) (e i) H j') (h : ∀ i (ok : Prop), ok → (e i).passes = some q.at → ∃ o nt acts,
      Runs σ.tab i ok (e i) ((M i).step i n (.inr y)) b [] (((o, nt), M₁ i), b, .passes q.at :: acts) ∧ (acts = [] ∨ ∃ v, acts = [.send p.at v])) :
    GetsC σ (bothC n (.inr y) e) c fun m c' => ∃ l', TwoC u c' (n + 1) M₁ l' b ∧ Both old l' H (j + 1) ∧ Echoes σ q (m, H n) := by
  refine (can_bothC (B := fun _ => b) (P := fun i ms l => (l.hist = H ∧ Idle old l (j + 1)) ∧ (rounds.watchers q = {2, 3} →
    echoOf ms = some (toNew σ i (q.at, H n)))) A (.inr ⟨rfl, rfl⟩) fun i hi => ?_).mono fun _ _ ⟨l', A, a, b⟩ =>
      ⟨l', A, Both.of (P := fun _ l => l.hist = H ∧ Idle old l (j + 1)) a.1 b.1, fun w => ⟨a.2 w, b.2 w⟩⟩
  obtain ⟨ps, i₀, ok, l₀, y₀, hr₀, q₀, U₀⟩ := R i hi
  obtain ⟨ts, p₀, t₀⟩ := emit_passes (n := n) (l := l₀) (e := e i) hi i₀
  rw [q₀] at t₀
  obtain ⟨o, nt, _, h, rfl | ⟨v, rfl⟩⟩ := h i ok y₀ ps
  · exact ⟨_, _, _, _, _, _, _, hr₀, h, all_one p₀, ⟨q₀, U₀.mono (by omega)⟩, t₀⟩
  · obtain ⟨s₀, t₁⟩ := emit_send (n := n) (e := e i) hi hp (U₀.mono kj) r v
    exact ⟨_, _, _, _, _, _, _, hr₀, h, all_two p₀ s₀, ⟨q₀, t₁⟩, t₀⟩

/-! ## The steps of an old party -/
theorem can_dealingC {B : ℕ → Prep} {s : Command τ} (A : TwoC u c n M l (B 0)) (no : ∀ r, s ≠ .sign r) (fits : ∀ L, Fits σ ⟨sid, t, none, L⟩)
    (r : ∀ L, level old ⟨sid, t, none, L⟩ = j + L.length) (U : Both old l H j) (hh : H n = [])
    (first : ∀ i, i = 0 ∨ i = 1 → ∃ v, Runs σ.tab i False (.none : T.suite.Proof) ((M i).step i n (.inl s)) (B i) []
      (((none, []), km M₁ n sid t [] i), B (i + 1), [.send (Place.at ⟨sid, t, none, []⟩) v]))
    (last : ∀ i (ok : Prop) (e : T.suite.Proof), ok → e.passes = some (Place.at ⟨sid, t, none, shown⟩) → ∃ nt, Runs σ.tab i ok e
      ((km M₁ n sid t (.committed :: shown) i).keying i n sid t (.listed 0 :: .committed :: shown)) (B 2) []
      (((none, nt), M₂ i), B 2, [.passes (Place.at ⟨sid, t, none, shown⟩)])) :
    GetsC σ (dealingC n sid t s) c fun m c' => ∃ l' H', TwoC u c' (n + 1) M₂ l' (B 2) ∧ Both old l' H' (j + 7) ∧ (∀ k ≠ n, H' k = H k) ∧
      Echoes σ ⟨sid, t, none, seeded⟩ m.1 ∧ Echoes σ ⟨sid, t, none, shown⟩ m.2 := by
  refine (can_sendC A (.inl ⟨s, rfl, no, rfl⟩) (fits _) (r _) U first).then ?_
  rintro _ c ⟨l, A, U⟩
  refine (can_sendC (B := fun _ => B 2) (M₁ := km M₁ n sid t [.sums 0 0 0]) A (.inr ⟨rfl, rfl⟩) (fits [.sums 0 0 0]) (r _) U fun i _ =>
    ⟨_, by rw [km_step]; exact .of_eq rfl (by rw [km_next]; rfl)⟩).then ?_
  rintro _ c ⟨l, A, U⟩
  refine (can_vowC (M₁ := km M₁ n sid t seeded) A (fits seeded) (r _) rfl U hh
    (fun i => ⟨_, by rw [km_step]; exact .of_eq rfl (by rw [km_next]; rfl)⟩) (km_release _)).then ?_
  rintro ⟨e, h⟩ c ⟨l, A, R⟩
  refine (can_passC (M₁ := km M₁ n sid t (.go :: .committed :: seeded)) A (fits (.go :: .committed :: seeded)) (r _) (by simp) R fun i ok y he =>
    ⟨_, _, _, by rw [km_step]; exact run_passes y he (.of_eq rfl (by rw [km_next]; rfl)), .inr ⟨_, rfl⟩⟩).then ?_
  rintro m c ⟨l, A, U, E⟩
  refine (can_vowC (M₁ := km M₁ n sid t shown) A (fits shown) (r _) rfl U (update_self ..)
    (fun i => ⟨_, by rw [km_step]; exact .of_eq rfl (by rw [km_next]; rfl)⟩) (km_release _)).then ?_
  rintro ⟨e', h'⟩ c ⟨l, A, R⟩
  refine (can_passC (M₁ := M₂) A (fits (.committed :: shown)) (r _) (by simp) R fun i ok y he =>
    let ⟨_, q⟩ := last i ok _ y he; ⟨_, _, _, by rw [km_step]; exact q, .inl rfl⟩).then ?_
  rintro m' c ⟨l, A, U, E'⟩
  rw [update_self] at E E'
  exact .pure ⟨l, _, A, U, fun k ne => (update_of_ne ne ..).trans (update_of_ne ne ..), E, E'⟩

/-! ## The new party -/
theorem can_echoC {k' M' l' L m o nt m' b'} (A : AtC u c k' M' l' b) (hk : k' 3 = 1) (hp : Fits σ p) (q : rounds.watchers p = {2, 3}) (E : Echoes σ p m)
    (live : (l' 3).dead = fun _ => False) (h : ∀ e : T.suite.Proof, e.passes = some p.at →
      Runs σ.tab 3 True e ((M' 3).step 3 0 (.inr (.view L))) b [] (((o, nt), m'), b', [.passes p.at])) :
    GetsC σ (echoC L p m) c fun r c' => r = nt ∧ ∃ l'', AtC u c' k' (update M' 3 m') l'' b' ∧ (l'' 3).dead = fun _ => False := by
  obtain ⟨l₁, h₁, d⟩ := hear_passed (l := l' 3) (h := m.2) hp q (by rw [live]; exact id)
  refine .need (E q).1 (.need (E q).2 ((can_goC (by decide) A (.inr ⟨rfl, by omega⟩) h₁ (h _ rfl) (all_one (r := (.none, { l₁ with hist := update l₁.hist 0 m.2 })) ?_)).then ?_))
  · simp only [emit]
    rw [if_neg (by rw [show p.at.2 = _ from hp.1]; decide)]
    exact .ret _ _
  rintro _ c ⟨rfl, A⟩
  exact .pure ⟨rfl, _, A, by rw [update_self]; exact d.trans live⟩
end MoulinUnaided.OneKey.Reshared
