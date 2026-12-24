import Gyre.Engine.Proof.Carry
import Gyre.Engine.Proof.Reach
import Gyre.Engine.Proof.Invariant
/-! # The moves that read no hidden value get twin answers -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

theorem ite_rel {α β : Type 1} {R : α → β → Prop} {c c' : Prop} [Decidable c] [Decidable c'] {a b : α} {a' b' : β} (h : c ↔ c')
    (h1 : c → R a a') (h2 : ¬ c → R b b') : R (if c then a else b) (if c' then a' else b') := by
  by_cases hc : c
  · rw [if_pos hc, if_pos (h.1 hc)]; exact h1 hc
  · rw [if_neg hc, if_neg (mt h.2 hc)]; exact h2 hc
theorem ite_map_eq {α β : Type} {f : α → β} {c c' : Prop} [Decidable c] [Decidable c'] {a b : α} {a' b' : β} (h : c ↔ c')
    (h1 : c → a' = f a) (h2 : b' = f b) : (if c' then a' else b') = f (if c then a else b) := by
  by_cases hc : c
  · rw [if_pos hc, if_pos (h.1 hc)]; exact h1 hc
  · rw [if_neg hc, if_neg (mt h.2 hc)]; exact h2
section Twins
variable {α β γ : Type} {P : α → β → Prop}
  {θ : (x : Empty ⊕ Ask p) → Act p Empty (fun _ => Unit) (Two (fun _ : Empty => Unit) Ask.Reply x)}
theorem twin_hash (hθ : ∀ x, θ (.inr (.inl x)) = hashG x) (x : HashIn p) {f : Ext Fq → Act p Empty (fun _ => Unit) α}
    {g : Ext Fq → Act p Empty (fun _ => Unit) β} (h : ∀ r, Twin P ((f r).via θ) (g r)) :
    Twin P ((hashG x >>= f).via θ) (hashG x >>= g) := by
  change Twin P ((θ (.inr (.inl x))).bind fun r => (f r).via θ) _
  rw [hθ]
  exact .ask h
theorem twin_each (hθ : ∀ x, θ (.inr (.inl x)) = hashG x) (n : ℕ) (x : Fin n → HashIn p)
    {f : (Fin n → Ext Fq) → Act p Empty (fun _ => Unit) α} {g : (Fin n → Ext Fq) → Act p Empty (fun _ => Unit) β}
    (h : ∀ r, Twin P ((f r).via θ) (g r)) :
    Twin P (((each n fun i => hashG (x i)) >>= f).via θ) ((each n fun i => hashG (x i)) >>= g) := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    simp only [each, bind_assoc, pure_bind]
    exact twin_hash hθ _ fun r => ih _ fun v => h _
end Twins

/-- The state of the middle game: the disk holds the points of the other sharings. -/
def mirror (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (s : State p) : State p :=
  { s with disk := s.disk.map fun x => (x.1, x.2.1, fun i => (keyPoly Γ H E ω x.2.1 i).eval (point x.1)) }
variable {g N : ℕ} {π : Record p} {ω ω₁ ω₂ : Coins p} {s s' : State p}
theorem Hopeful.fair (h : Hopeful (Γ := Γ) H E g N π ω s) : ¬ Lucky Γ H E ω s := by
  obtain ⟨-, s', a, b, -⟩ := h
  exact fun l => b (a.extends.lucky l)
theorem name_unique (I : Inv Γ H E ω s) {i j} {name name' : Name p} (h : (s.stored i name).isSome) (h' : (s.stored j name').isSome)
    (hm : name.members = name'.members) : name = name' := by
  have key : ∀ {sid : Sid p} {V W : View p} {a b a' b'}, V <+: W → (skeleton Γ H E sid V).1 = .store a b 0 →
      (skeleton Γ H E sid W).1 = .store a' b' 0 → V = W := by
    rintro sid V _ a b a' b' ⟨U, rfl⟩ h1 h2
    rcases U with _ | ⟨e, U⟩
    · simp
    rcases V with _ | ⟨d, V⟩
    · cases h1
    cases d
    case dealt D h =>
      simp only [skeleton, List.cons_append, Plan.run_append, Plan.run_cons] at h1 h2
      rw [h1, Plan.after_eq] at h2
      cases e <;> simp [Plan.pre, Plan.settle, Plan.stop_run] at h2
    all_goals cases h1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 h'
  obtain ⟨-, -, -, x, hx, a, b⟩ := I.stored _ _ _ (stored_mem hv)
  obtain ⟨-, -, -, x', hx', a', b'⟩ := I.stored _ _ _ (stored_mem hv')
  obtain ⟨M, V, rho, t⟩ := name
  obtain ⟨M', V', rho', t'⟩ := name'
  dsimp only at *
  subst hm
  obtain rfl : V = V' := by
    rcases I.agree _ _ _ _ _ V V' hx hx' (by rw [a]) (by rw [a']) (by rw [b]; simp [Plan.front]) (by rw [b']; simp [Plan.front])
      with o | o
    · exact key o b b'
    · exact (key o b' b).symm
  rw [b] at b'
  cases b'
  rfl
theorem Beside.stays {z} (B : Beside (Γ := Γ) H E g ω₁ ω₂ s (mirror Γ H E ω₂ s) z) (e : Extends s s') (hf : s'.first = s.first)
    (I : Inv Γ H E ω₁ s') : Beside (Γ := Γ) H E g ω₁ ω₂ s' (mirror Γ H E ω₂ s') z := by
  have hb : s'.born = s.born := by unfold State.born; rw [hf]
  have hs : Signs g s' = Signs g s := by funext sid; unfold Signs; rw [hb]
  have hc : calls g s' = calls g s := by unfold calls; rw [hf, hs]
  refine ⟨rfl, by rw [hc]; exact B.count, by rw [hs, hf]; exact B.cache, ?_, ?_⟩
  · rintro m hm name h1 ⟨i, hi⟩
    obtain ⟨name', j, a, b⟩ := B.holder m hm
    rw [hb] at h1
    obtain rfl := name_unique I hi (e.isSome b) (Option.some.inj (h1.symm.trans a))
    obtain ⟨w, B', M, V, h⟩ := B.log m hm name h1 ⟨j, b⟩
    refine ⟨w, B', M, V, h.trans (Nat.add_le_add_left (card_le_card fun k => ?_) _)⟩
    simp only [mem_filter, mem_univ, true_and]
    exact fun o => e.said.subset o
  · intro m hm
    obtain ⟨name', j, a, b⟩ := B.holder m hm
    exact ⟨name', j, by rw [hb]; exact a, e.isSome b⟩

/-- A batch of the record has been used, and its transcript is a prefix of a member's. -/
theorem record_batch (hb : (s.born[g]?).isSome) {b : Used p} (h : b ∈ (record Γ H E g s).batches) :
    (∃ V k, (b.sid, V, k) ∈ s.first) ∧ (b.view ≠ [] → ∃ j x, s.member b.sid j = some x ∧ b.view <+: x.view) := by
  obtain ⟨sid, rfl, hs⟩ : ∃ sid, b = used Γ H E s sid ∧ ∃ V k, (sid, V, k) ∈ s.first := by
    rcases List.mem_cons.1 h with rfl | h
    · obtain ⟨M, hM⟩ := Option.isSome_iff_exists.1 hb
      refine ⟨_, rfl, ?_⟩
      rw [List.getD_eq_getElem?_getD, hM]
      exact mem_born.1 (List.mem_of_getElem? hM)
    · obtain ⟨sid, h1, rfl⟩ := List.mem_map.1 h
      obtain ⟨y, h2, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 h1)
      exact ⟨_, rfl, y.2.1, y.2.2, List.mem_reverse.1 (List.mem_filter.1 h2).1⟩
  refine ⟨hs, fun hne => ?_⟩
  change lockView Γ H E s sid ≠ [] at hne
  change ∃ j x, s.member sid j = some x ∧ lockView Γ H E s sid <+: x.view
  unfold lockView at hne ⊢
  rcases hf : List.findSome? _ (List.finRange p.N) with _ | V
  · rw [hf] at hne; exact absurd rfl hne
  · obtain ⟨j, -, hj⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨x, hx, hV⟩ := Option.bind_eq_some_iff.1 hj
    exact ⟨j, x, hx, (List.mem_inits _ _).1 (List.mem_of_find?_eq_some hV)⟩
/-- A process that deals in a batch of the record joined that batch, was not disclosed, and made the header of the record. -/
theorem Hopeful.deals (hI : Invariant) (G : Γ.Good) (hp : p.Ok) (h : Hopeful (Γ := Γ) H E g N π ω s) {n x M} (hA : Acts s n x M)
    {b : Used p} (hb : b ∈ π.batches) {i} (hd : b.Deals i n) :
    b.sid = (x.task, M) ∧ (∀ j, (j, b.sid) ∉ s.disclosed) ∧ ∃ D hd V, b.view = .dealt D hd :: V ∧ ∃ k ∈ hd i, x.own = some k := by
  obtain ⟨hr, f, a, c, rfl, d, -⟩ := h
  have I := (hI p Γ G H E ω hp).2 f (hr.trans a) c
  obtain ⟨⟨V₀, k₀, h0⟩, h1⟩ := record_batch d hb
  obtain ⟨D, hd, V, e1, e2, e3, e4⟩ := hd
  obtain ⟨j, y, hy, U, hU⟩ := h1 (by simp [e1])
  obtain ⟨D', hd', V', e5, -, -, ht⟩ := I.tested _ _ _ hy (by rw [← hU, e1]; simp)
  rw [← hU, e1] at e5
  obtain ⟨⟨rfl, rfl⟩, -⟩ : (D = D' ∧ hd = hd') ∧ V ++ U = V' := by simpa using e5
  have := ht i
  rw [if_pos e2] at this
  obtain ⟨-, k, hk, h2⟩ := this
  rw [if_neg e3] at h2
  obtain ⟨⟨w, hw, ho⟩, -⟩ := h2
  obtain ⟨n', q1, q2, -, q4, q5⟩ := member_iff.1 hw
  obtain rfl : n = n' := Option.some.inj (e4.symm.trans q1)
  obtain ⟨x', r1, -, r3, r4, -⟩ := a.extends.procs n x hA.proc
  cases q2.symm.trans r1
  obtain ⟨r5, r6⟩ := r4 M hA.joined
  refine ⟨Prod.ext (q4.symm.trans r3) (Option.some.inj (q5.symm.trans r5)), fun j hj => ?_, D, hd, V, e1, k, hk, r6 ▸ ho⟩
  exact (I.used _ _ _ h0).2.1 j (a.extends.disclosed.subset hj)
variable {G : Γ.Good} {k : KeyDraw} {δ : Fin N → G.Draw}
theorem Hopeful.own (hI : Invariant) (hp : p.Ok) (L : Linked G H E π ω₁ ω₂ k δ) (h : Hopeful (Γ := Γ) H E g N π ω₁ s) {n x M}
    (hA : Acts s n x M) {o : Header p} (ho : x.own = some o) :
    header (rowsOf (x.task, M)) (ω₁.of n) o.gamma = header (rowsOf (x.task, M)) (ω₂.of n) o.gamma := by
  by_cases hd : ∀ b ∈ π.batches, ∀ i, ¬ b.Deals i n
  · rw [L.same n hd]
  · push Not at hd
    obtain ⟨b, hb, i, hd⟩ := hd
    obtain ⟨e, -, D, h', V, e1, o', h1, h2⟩ := h.deals hI G hp hA hb hd
    cases ho.symm.trans h2
    exact e ▸ L.header b hb D h' V e1 i n hd o h1
theorem Hopeful.shown (hI : Invariant) (hp : p.Ok) (L : Linked G H E π ω₁ ω₂ k δ) (h : Hopeful (Γ := Γ) H E g N π ω₁ s) {n x M}
    (hA : Acts s n x M) {j} (hd : (j, (x.task, M)) ∈ s.disclosed) : ω₁.of n = ω₂.of n :=
  L.same n fun b hb i hi => by
    obtain ⟨e, a, -⟩ := h.deals hI G hp hA hb hi
    exact a j (e ▸ hd)
/-- An honest dealer's header passes the test at each point. -/
theorem header_passes (r : ℕ) (c : Rows p (Poly p)) (γ : Ext Fq) (j : Party p) :
    ∑ e, point j ^ e.val • (header r c γ).sigma e = total γ fun t => (trim r c t).at j := by
  have hn : ∀ u, nth (fun t => (trim r c t).at j) u = ∑ e : Fin (p.f + 1), point j ^ e.val * nth (fun t => trim r c t e) u := by
    intro u
    unfold nth
    split
    · simp [Poly.at, mul_comm]
    · simp
  funext a
  simp only [header, total, Ext.read, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hn, mul_add, sum_add_distrib,
    mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]
theorem test_same (hI : Invariant) (hp : p.Ok) (L : Linked G H E π ω₁ ω₂ k δ) (h : Hopeful (Γ := Γ) H E g N π ω₁ s)
    {M : Members p} {hd : Party p → Option (Header p)} {i j : Party p} {o : Header p} {γ : Ext Fq} (ho : hd i = some o)
    (ha : if i ∈ p.C then o.points.isSome = true ∧ o.gamma = γ else ∃ m ∈ M i, ∃ y ∈ s.procs[m]?, y.members = some M ∧ y.own = some o) :
    ∑ e, point j ^ e.val • o.sigma e = total o.gamma (pointsOf ω₁ M hd i j) ↔
      ∑ e, point j ^ e.val • o.sigma e = total o.gamma (pointsOf ω₂ M hd i j) := by
  by_cases hC : i ∈ p.C
  · rw [if_pos hC] at ha
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ha.1
    simp only [pointsOf, ho, Option.bind_some, hv]
  · rw [if_neg hC] at ha
    obtain ⟨m, hm, y, hy, y1, y2⟩ := ha
    have hm' : M i = some m := hm
    have e1 := ((h.1.both (skel_of_natural natural G)).1.honest m y hy).2.2.2.1 M y1 o y2
    have e2 := e1.trans (h.own hI hp L ⟨hy, y1⟩ y2)
    have one : ∀ ω : Coins p, o = header (rowsOf (y.task, M)) (ω.of m) o.gamma →
        ∑ e, point j ^ e.val • o.sigma e = total o.gamma (pointsOf ω M hd i j) := by
      intro ω e
      have a : o.points = none := by rw [e]; rfl
      have b : o.rows = rowsOf (y.task, M) := by rw [e]; rfl
      have c := header_passes (rowsOf (y.task, M)) (ω.of m) o.gamma j
      rw [← e] at c
      simp only [pointsOf, ho, Option.bind_some, a, hm', Option.getD_some, Option.elim, b]
      exact c
    exact iff_of_true (one _ e1) (one _ e2)

/-- The relation on replies and states that a move keeps. -/
def Even {σ : Type} (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (g N : ℕ) (π : Record p) (ω₁ ω₂ : Coins p) (s : State p) (z : σ)
    (y : List Fq × State p × Unit) (y' : List Fq × State p × σ) : Prop :=
  Hopeful (Γ := Γ) H E g N π ω₁ y.2.1 → y.1 = y'.1 ∧ y'.2.1 = mirror Γ H E ω₂ y.2.1 ∧ y'.2.2 = z ∧ y.2.1.first = s.first
theorem first_ite {c : Prop} [Decidable c] {a b : State p} {l} (ha : a.first = l) (hb : b.first = l) :
    (if c then a else b).first = l := by split <;> assumption
variable {σ : Type} {z : σ} {θ : (x : Empty ⊕ Ask p) → Act p Empty (fun _ => Unit) (Two (fun _ : Empty => Unit) Ask.Reply x)}
theorem even_pure {a a' : State p} (h : Hopeful (Γ := Γ) H E g N π ω₁ a → a' = mirror Γ H E ω₂ a) (hf : a.first = s.first) :
    Twin (Even Γ H E g N π ω₁ ω₂ s z) ((pure ([], a, ()) : Act p Empty (fun _ => Unit) _).via θ) (pure ([], a', z)) :=
  .ret fun o => ⟨rfl, h o, rfl, hf⟩
theorem step_even (hI : Invariant) (hp : p.Ok) (L : Linked G H E π ω₁ ω₂ k δ) (h : Hopeful (Γ := Γ) H E g N π ω₁ s)
    (hθ : ∀ x, θ (.inr (.inl x)) = hashG x) (hook : Hook p Empty (fun _ => Unit) σ) {n x M} (hA : Acts s n x M) (mv : Move p)
    (h1 : ∀ a b, mv ≠ .parts a b) (h2 : ∀ a, mv ≠ .release a) :
    Twin (Even Γ H E g N π ω₁ ω₂ s z)
      ((step (Q := Empty) (R := fun _ => Unit) Γ H E (fun _ _ _ _ _ v z => pure (v, z)) ω₁ n x (x.task, M) mv s ()).via θ)
      (step Γ H E hook ω₂ n x (x.task, M) mv (mirror Γ H E ω₂ s) z) := by
  have K : Skel p Γ H E := skel_of_natural natural G
  have k1 := K ω₁ s (x.task, M) x.party x.view
  have k2 := K ω₂ (mirror Γ H E ω₂ s) (x.task, M) x.party x.view
  have same : Twin (Even Γ H E g N π ω₁ ω₂ s z) ((pure ([], s, ()) : Act p Empty (fun _ => Unit) _).via θ)
      (pure ([], mirror Γ H E ω₂ s, z)) := even_pure (fun _ => rfl) rfl
  unfold step
  rcases hn1 : node Γ H E ω₁ s (x.task, M) x.party x.view with ⟨c, l⟩
  rcases hn2 : node Γ H E ω₂ (mirror Γ H E ω₂ s) (x.task, M) x.party x.view with ⟨c', l'⟩
  rw [hn1] at k1; rw [hn2, k1] at k2
  obtain ⟨hm, rfl⟩ : c.map (fun _ => ()) = c'.map (fun _ => ()) ∧ l = l' := by simpa using k2
  simp only [hn1, hn2]
  have gate : ∀ {a b}, Twin (Even Γ H E g N π ω₁ ω₂ s z) (Prog.via θ a) b →
      Twin (Even Γ H E g N π ω₁ ω₂ s z) (Prog.via θ (if x.halted = true then pure ([], s, ()) else a))
        (if x.halted = true then pure ([], mirror Γ H E ω₂ s, z) else b) := fun o =>
    ite_rel (R := fun a b => Twin (Even Γ H E g N π ω₁ ω₂ s z) (Prog.via θ a) b) Iff.rfl (fun _ => same) fun _ => o
  cases mv
  case parts => exact absurd rfl (h1 _ _)
  case release => exact absurd rfl (h2 _)
  case vote => exact even_pure (fun _ => ite_map_eq Iff.rfl (fun _ => rfl) rfl) (first_ite rfl rfl)
  case disclose =>
    dsimp only
    by_cases hc : (x.party, (x.task, M), Statement.vote) ∈ s.said ∧ p.T ≤ s.count (x.task, M) .vote
    · rw [if_pos hc, if_pos (show (x.party, (x.task, M), Statement.vote) ∈ (mirror Γ H E ω₂ s).said ∧
        p.T ≤ (mirror Γ H E ω₂ s).count (x.task, M) .vote from hc)]
      refine .ret fun o => ⟨?_, rfl, rfl, rfl⟩
      rw [o.shown hI hp L (n := n) (x := x) (M := M) ⟨hA.proc, hA.joined⟩ List.mem_cons_self]
    · rw [if_neg hc, if_neg (show ¬ ((x.party, (x.task, M), Statement.vote) ∈ (mirror Γ H E ω₂ s).said ∧
        p.T ≤ (mirror Γ H E ω₂ s).count (x.task, M) .vote) from hc)]
      exact same
  case test m D hd =>
    refine ite_rel (R := fun a b => Twin (Even Γ H E g N π ω₁ ω₂ s z) (Prog.via θ a) b) Iff.rfl (fun _ => same) fun _ => ?_
    refine twin_each hθ _ _ fun γ => even_pure (fun _ => ite_map_eq ?_ (fun _ => rfl) rfl) (first_ite rfl rfl)
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => ?_
    by_cases hi : i ∈ D
    · rw [if_pos hi, if_pos hi]
      exact and_congr_right fun _ => exists_congr fun o => and_congr_right fun ho => and_congr_right fun ha =>
        test_same hI hp L h ho ha
    · rw [if_neg hi, if_neg hi]
  case sums m o =>
    refine gate ?_
    cases c <;> cases c' <;> simp only [Plan.map, reduceCtorEq] at hm <;> try exact same
    have := congrArg List.length (Plan.sum.inj hm).1
    simp only [List.length_map] at this
    exact even_pure (fun _ => ite_map_eq (by rw [this]) (fun _ => rfl) rfl) (first_ite rfl rfl)
  case coin m =>
    refine gate ?_
    cases c <;> cases c' <;> simp only [Plan.map, reduceCtorEq] at hm <;> try exact same
    exact twin_hash hθ _ fun r => even_pure (fun _ => rfl) rfl
  case vouch m =>
    refine gate ?_
    cases c <;> cases c' <;> simp only [Plan.map, reduceCtorEq] at hm <;> try exact same
    exact even_pure (fun _ => rfl) rfl
  case pass m =>
    refine gate ?_
    cases c <;> cases c' <;> simp only [Plan.map, reduceCtorEq] at hm <;> try exact same
    exact even_pure (fun _ => ite_map_eq Iff.rfl (fun _ => rfl) rfl) (first_ite rfl rfl)
  case message m ms =>
    refine gate ?_
    cases c <;> cases c' <;> simp only [Plan.map, reduceCtorEq] at hm <;> try exact same
    exact even_pure (fun _ => rfl) rfl
  case take m P =>
    refine gate ?_
    cases c <;> cases c' <;> simp only [Plan.map, reduceCtorEq] at hm <;> try exact same
    rename_i v note c v' note' c'
    obtain ⟨e1, -, e3⟩ := Plan.show.inj hm
    have e4 := congrArg List.length e1
    simp only [List.length_map] at e4
    have e5 := congrFun e3 (P.map (· 0))
    refine even_pure (fun _ => ite_map_eq (by rw [e4]; rfl) (fun _ => ?_) rfl) (first_ite (by split <;> rfl) rfl)
    rcases hc : c (P.map (· 0)) with _ | _ | _ | _ | _ | _ | _ | ⟨rho, t, s1⟩ | _ <;>
      rcases hc' : c' (P.map (· 0)) with _ | _ | _ | _ | _ | _ | _ | ⟨rho', t', s1'⟩ | _ <;>
      simp only [hc, hc', Plan.map, reduceCtorEq] at e5 <;> simp only [hc, hc'] <;> try rfl
    obtain ⟨rfl, rfl, -⟩ := Plan.store.inj e5
    have ht : x.task = .keygen := (store_locked Γ H E ω₁ s _ _ _ (by rw [hn1]) hc).1
    have hne : x.view ≠ [] := fun h0 => by rw [h0] at hn1; cases hn1
    have hx := (h.1.both K).1.member hA
    have hh : (x.view ++ [Event.shown (P.map fun y : Poly p => y 0)]).head? = x.view.head? := by
      rcases hv : x.view with _ | _
      · exact absurd hv hne
      · rfl
    have a := (midOnPoly natural reaches G hp ω₂ h.1 h.fair rfl hx (V := x.view ++ [Event.shown (P.map fun y : Poly p => y 0)]) (by simp) hh).1
    have b := node_snoc (Γ := Γ) (H := H) (E := E) (ω := ω₂) (s := mirror Γ H E ω₂ s) (sid := (x.task, M)) (j := x.party) hne
      (.shown (P.map fun y : Poly p => y 0))
    rw [hn2, Plan.after_eq] at b
    simp only [Plan.pre, hc', Plan.settle] at b
    have d : s1' = fun i => (keyPoly Γ H E ω₂ ⟨M, x.view ++ [Event.shown (P.map fun y : Poly p => y 0)], rho, t⟩ i).eval (point x.party) := by
      have a1 := (congrArg Prod.fst a).symm.trans b
      rw [ht] at a1
      rcases hv : x.view with _ | ⟨e, V⟩
      · exact absurd hv hne
      rw [hv] at a1
      cases e
      case dealt D hd =>
        simp only [sharing, Task.keyPoly, List.cons_append] at a1
        simp only [keyPoly, List.cons_append]
        generalize (Plan.run _ _).1 = w at a1
        cases w <;> simp only [Plan.map, reduceCtorEq] at a1
        exact (Plan.store.inj a1).2.2.symm
      all_goals cases a1
    simp only [mirror, List.map_append, List.map_cons, List.map_nil, d]
  all_goals exact gate same

theorem stepOther_of (hI : Invariant) : StepOther := by
  intro p Γ G H E g N π ω₁ ω₂ k δ hp L mv hk s s' z h B
  obtain rfl : s' = mirror Γ H E ω₂ s := B.state
  refine Twin.with_leaves (P := Even Γ H E g N π ω₁ ω₂ s z) ?_ (hostReal_next π ω₁ ω₂ mv s) ?_
  swap
  · rintro a ⟨r, s', z'⟩ hn he ho
    obtain ⟨e1, e2, e3, e4⟩ := he ho
    dsimp only at e2 e3 ⊢
    subst e2 e3
    exact ⟨e1, B.stays (change_of_next _ _ _ _ hn).extends e4 ((hI p Γ G H E ω₁ hp).2 _ ho.1 ho.fair)⟩
  unfold hostReal hostMiddle
  generalize hθ' : (fun x : Empty ⊕ Ask p => _) = θ
  have hθ : ∀ x, θ (.inr (.inl x)) = hashG x := fun x => by rw [← hθ']; rfl
  clear hθ'
  generalize eager _ _ _ _ _ _ _ _ = hook
  have same : Twin (Even Γ H E g N π ω₁ ω₂ s z) ((pure ([], s, ()) : Act p Empty (fun _ => Unit) _).via θ)
      (pure ([], mirror Γ H E ω₂ s, z)) := even_pure (fun _ => rfl) rfl
  have rest : ∀ mv : Move p, (∀ a b, mv ≠ .parts a b) → (∀ a, mv ≠ .release a) → ∀ (n : ℕ) (x : Proc p), s.procs[n]? = some x →
      Twin (Even Γ H E g N π ω₁ ω₂ s z) (Prog.via θ (x.members.elim (pure ([], s, ())) fun M =>
        step (Q := Empty) (R := fun _ => Unit) Γ H E (fun _ _ _ _ _ v z => pure (v, z)) ω₁ n x (x.task, M) mv s ()))
        (x.members.elim (pure ([], mirror Γ H E ω₂ s, z)) fun M => step Γ H E hook ω₂ n x (x.task, M) mv (mirror Γ H E ω₂ s) z) := by
    intro mv h1 h2 n x hx
    rcases hm : x.members with _ | M
    · exact same
    · exact step_even hI hp L h hθ hook ⟨hx, hm⟩ mv h1 h2
  cases mv
  case parts => exact absurd (.inl rfl) hk
  case pad => exact absurd (.inr (.inl rfl)) hk
  case release => exact absurd (.inr (.inr rfl)) hk
  case hash x => exact twin_hash hθ _ fun r => .ret fun _ => ⟨rfl, rfl, rfl, rfl⟩
  case start i task =>
    refine even_pure (fun _ => ite_map_eq (and_congr_right fun _ => and_congr_right fun _ => ?_) (fun _ => rfl) rfl)
      (first_ite rfl rfl)
    rcases task with _ | ⟨name, w, B'⟩
    · rfl
    · have := congrArg Option.isSome (stored_map s (fun j name i => (keyPoly Γ H E ω₂ name i).eval (point j)) i name)
      rw [Option.isSome_map] at this
      exact iff_of_eq (congrArg (· = true) this.symm)
  case deal n M =>
    unfold answer
    change Twin _ (Prog.via θ (match s.procs[n]?, Move.deal n M with | none, _ => _ | some x, .deal n M => _ | some x, mv => _))
      (match s.procs[n]?, Move.deal n M with | none, _ => _ | some x, .deal n M => _ | some x, mv => _)
    rcases hx : s.procs[n]? with _ | x
    · exact same
    refine ite_rel (R := fun a b => Twin (Even Γ H E g N π ω₁ ω₂ s z) (Prog.via θ a) b) Iff.rfl (fun _ => ?_) fun _ => same
    refine twin_hash hθ _ fun γ => .ret fun o => ?_
    have e := o.own hI hp L (n := n) (x := { x with members := some M, own := some (header (rowsOf (x.task, M)) (ω₁.of n) γ) })
      (M := M) ⟨List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1, rfl⟩ rfl
    change header _ _ γ = header _ _ γ at e
    dsimp only at e
    refine ⟨?_, by rw [← e]; rfl, rfl, rfl⟩
    rw [← e]
    dsimp only
    congr 1
    refine List.flatMap_congr fun i hi => congrArg List.ofFn (funext fun t => ?_)
    unfold trim
    split
    · rfl
    · exact L.padded n t i ((padded_spec hp).1 (mem_toList.1 hi))
  all_goals
    unfold answer
    simp only [Move.proc, show (mirror Γ H E ω₂ s).procs = s.procs from rfl]
    split
    · exact same
    · rename_i hh; cases hh
    · exact rest _ (by simp) (by simp) _ _ ‹_›
theorem stepOther : StepOther := stepOther_of invariant
end Gyre.Engine
