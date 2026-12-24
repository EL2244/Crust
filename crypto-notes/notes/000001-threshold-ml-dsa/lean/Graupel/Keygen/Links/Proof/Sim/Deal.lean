import Graupel.Keygen.Links.Proof.Sim.Gather
/-! # The message of round 24: errors, dealt points and sealed points come from the values drawn before the run -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Whole
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {v : Early}

namespace Deal
open World
/-- A loop over peers in which each pass reads one new stream of a new class, or a known stream. -/
theorem planted_loop {β : Type} [Zero β] {i : Party} {κ : ℕ} {p : Party → Prop} {f : Party → Steps Λ β} (X : Party → Input Λ.Name Λ.Hist)
    (n : Party → Class) (e : ∀ j, (n j).Value ≃ Lines) (g : Party → Lines → β) (hX : Injective X) (hn : Injective n)
    (law : ∀ j o (m : Mid Λ), lawWith (lower N C v) (f j) (o, m) =
      (m.stream C v i j (X j) (some ⟨n j, e j⟩)).map fun r => (g j r.1, o, r.2))
    (due : ∀ j k, ReadAt (Λ := Λ) i κ (.inl (k, X j))) (spent : ∀ j, UsedAt i κ (n j)) {o : Answers} {m : Mid Λ}
    (new : ∀ j, m.read (.inl (m.t.at i j (X j))) = none ∧ ¬ m.used (n j)) :
    ∀ r ∈ (lawWith (lower N C v) (among p f) (o, m)).support, r.2.1 = o ∧ Mid.Drew i κ m r.2.2 ∧
      (∀ x, (∀ j, x ≠ .inl (m.t.at i j (X j))) → r.2.2.read x = m.read x) ∧ (∀ c, (∀ j, c ≠ n j) → r.2.2.used c = m.used c) ∧
      ∀ j, r.1 j = (if p j then g j (if j ∈ C then m.t.known i j (X j) else e j (v (n j))) else 0) ∧
        (p j → j ∉ C → r.2.2.read (.inl (m.t.at i j (X j))) = some (e j (v (n j)))) := by
  intro r hr
  unfold among at hr
  refine And.elim (fun a b => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2, b⟩) <| each_post
    (Le := fun s s' : Answers × Mid Λ => s'.1 = s.1 ∧ Mid.Drew i κ s.2 s'.2 ∧ (∀ x : Λ.Secret Λ.Name Λ.Hist,
      (∀ j : Party, x ≠ .inl (m.t.at i j (X j))) → s'.2.read x = s.2.read x) ∧ ∀ c, (∀ j, c ≠ n j) → s'.2.used c = s.2.used c)
    (Pre := fun j s => s.2.t = m.t ∧ s.2.read (.inl (m.t.at i j (X j))) = none ∧ ¬ s.2.used (n j))
    (Post := fun j y s => y = (if p j then g j (if j ∈ C then m.t.known i j (X j) else e j (v (n j))) else 0) ∧
      (p j → j ∉ C → s.2.read (.inl (m.t.at i j (X j))) = some (e j (v (n j)))))
    (fun s => ⟨rfl, .refl .., fun _ _ => rfl, fun _ _ => rfl⟩)
    (fun a b => ⟨b.1.trans a.1, a.2.1.trans b.2.1, fun x h => (b.2.2.1 x h).trans (a.2.2.1 x h),
      fun x h => (b.2.2.2 x h).trans (a.2.2.2 x h)⟩)
    (fun j y s t l q => ⟨q.1, fun a b => l.2.1.read _ _ (q.2 a b)⟩) (fun j s q r hr => ?_) (s := (o, m)) (fun j => ⟨rfl, new j⟩) r hr
  obtain ⟨o', m'⟩ := s
  obtain ⟨t, a, b⟩ := q
  dsimp only at t a b
  by_cases hp : p j
  swap
  · rw [if_neg hp] at hr ⊢
    rw [mem_lawWith_pure.1 hr]
    exact ⟨⟨rfl, .refl .., fun _ _ => rfl, fun _ _ => rfl⟩, ⟨rfl, fun x => absurd x hp⟩, fun _ _ => id⟩
  rw [if_pos hp] at hr ⊢
  rw [law, Mid.stream] at hr
  by_cases hj : j ∈ C
  · rw [if_pos hj, PMF.pure_map, PMF.mem_support_pure_iff] at hr
    rw [hr, if_pos hj, t]
    exact ⟨⟨rfl, .refl .., fun _ _ => rfl, fun _ _ => rfl⟩, ⟨rfl, fun _ x => absurd hj x⟩, fun _ _ => id⟩
  rw [if_neg hj, t] at hr
  have d := Mid.draw_new (v := v) (m := m') (x := .inl (m.t.at i j (X j))) (n := n j) (f := e j) a b
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain rfl := (PMF.mem_support_pure_iff ..).1 (d ▸ hy :)
  refine ⟨⟨rfl, Mid.drew_new a (due j _) (spent j), fun x h => update_of_ne (h j) .., fun x h => update_of_ne (h j) ..⟩,
    ⟨by rw [if_neg hj], fun _ _ => update_self ..⟩, fun k h q => ⟨q.1, ?_, ?_⟩⟩
  · exact (update_of_ne (fun c => h (hX (congrArg Prod.snd (Sum.inl.inj c)))) ..).trans q.2.1
  · exact fun u => q.2.2 ((update_of_ne (fun c => h (hn c)) ..).mp u)
theorem lower_errors (i h o) (m : Mid Λ) : lawWith (α := ErrorTape) (lower N C v) (prim (.errors i h)) (o, m) =
    (m.draw v ⟨.inr (.errors h.1 i h), some ⟨.errors i, .refl _⟩⟩).map fun r => (r.1.2.1, o, r.2) :=
  (lower_prim _ _ _).trans (PMF.map_comp ..)
theorem lower_give (i j h o) (m : Mid Λ) : lawWith (α := Point) (lower N C v) (prim (.point i j true h)) (o, m) =
    (m.stream C v i j (i, j, .point h.1 h) (some ⟨.stream i j, .refl _⟩)).map fun r => (r.1.2.1, o, r.2) :=
  (lower_prim _ _ _).trans (PMF.map_comp ..)
theorem lower_encrypt (i j h x o) (m : Mid Λ) : lawWith (α := Point) (lower N C v) (prim (.encrypt i j h x)) (o, m) =
    (m.stream C v i j (i, j, .encrypt h.1 h) (some ⟨.sealed i j, less x⟩)).map fun r => (x + r.1.2.1, o, r.2) :=
  (lower_prim _ _ _).trans (PMF.map_comp ..)
variable {W : World Λ} {i : Party} {a : Seat Λ} {w : View} {x : Padded} {m : Mid Λ}
theorem spoke_deal (c : W.Core T N C v) (d : Mid.Drew i 24 W.m m) (f : Draw) (y : Point) (hf : i.val < T → f = drawOf v i)
    (hy : y = if i.val < T then (W.noted T N C i 24 a).dealing T N C i i else 0)
    (deal : i.val < T → ∀ k ∈ (honest N C).erase i,
      if k ∈ follows T N i then m.read (.inl (W.m.t.at i k (i, k, .point a.hist.1 a.hist))) = some (v (.stream i k))
      else m.read (.inl (W.m.t.at i k (i, k, .encrypt a.hist.1 a.hist))) =
        some (less ((W.noted T N C i 24 a).dealing T N C i k) (v (.sealed i k)))) :
    W.Spoke T N C v i 24 a w x { a with round := 24, draw := f, points := y } m := by
  have e := d.rest
  refine ⟨rfl, ⟨fun n => absurd rfl n, fun _ => rfl⟩, fun _ => ⟨hf, hy⟩, by rw [e]; exact ⟨rfl, c.fine⟩, fun _ _ _ => by rw [e]; exact ⟨rfl, rfl, rfl⟩,
    fun _ _ _ => by rw [e], ⟨fun _ _ => by rw [e], by omega⟩, fun _ _ _ _ _ => by rw [e]; exact id, d.read, d.due, d.spent,
    fun n => by unfold PadRound at n; omega, fun _ => deal, by omega, by omega⟩
theorem unread (c : W.Core T N C v) (fresh : ¬ (W.log i 24).isSome) (x) (q : ReadAt i 24 x) : W.m.read x = none := by
  by_contra h
  have d := c.due x h
  unfold ReadAt at q; unfold Due at d
  split at q <;> first | exact q.elim | omega | (obtain ⟨rfl, -⟩ := q; exact fresh d)
theorem unused (c : W.Core T N C v) (fresh : ¬ (W.log i 24).isSome) (x) (q : UsedAt i 24 x) : ¬ W.m.used x := fun h => by
  have d := c.spent x h
  cases x <;> first | (obtain ⟨-, q⟩ := q; omega) | (obtain ⟨rfl, -⟩ := q; exact fresh d)
end Deal
open Deal

theorem speaks_deal : Speaks 24 := by
  intro Λ T N C loads E F v W i a w m n g l _ c r _ hm
  obtain rfl := hm (by omega)
  obtain rfl := r.me
  obtain rfl := r.view.1 (by omega)
  have fresh : ¬ (W.log a.me 24).isSome := by rw [r.fresh c le_rfl]; exact Bool.false_ne_true
  refine .of_support fun y hy y' hy' => ?_
  obtain ⟨u, -, hy'⟩ := (PMF.mem_support_bind_iff ..).1 hy'
  obtain rfl := mem_lawWith_pure.1 hy'
  have close : ∀ {z : Message} {f p m'}, W.Spoke T N C v a.me 24 a a.view (Order.padded T N C (W.noted T N C a.me 24 a) a.me 24 a.view u)
      { a with round := 24, draw := f, points := p } m' → m'.t = W.m.t → ∀ z', z = z' →
      Said T N C F v W a.me n g l ((z, { a with round := 24, draw := f, points := p }), W.o, m')
        ((z', { a.face with round := 24 }, W.m.t.bare), (n, ((W.noted T N C a.me 24 a).send T N C a.me 24 a.view u).2, g, l), W.o) :=
    fun s t _ e => ⟨e, by rw [← t]; rfl, rfl, _, _, rfl, c.send r s⟩
  by_cases hi : a.me.val < T
  swap
  · have e : a.speak T N 24 = pure ({}, { a with round := 24 }) := if_neg hi
    rw [e, mem_lawWith_pure] at hy
    subst hy
    refine close (spoke_deal c (.refl ..) a.draw a.points (absurd · hi) (by rw [r.points, if_pos le_rfl, if_neg hi])
      (absurd · hi)) rfl _ ?_
    have s : ((W.noted T N C a.me 24 a).send T N C a.me 24 a.view u).1.rows = 0 := by
      simp only [Run.send, hi, and_false, if_false, Nat.reduceEqDiff]
    rw [s]
    refine congrArg (fun z => ({ sealed := z } : Message)) (funext fun j => (if_neg fun q => hi q.1).symm)
  have e : a.speak T N 24 = (do
      let f : Draw := { a.draw with e := errors (← prim (.errors a.me a.hist)) }
      let deal := through T N a.me f.dealt (← among (· ∈ follows T N a.me) fun j => prim (.point a.me j true a.hist))
      let c ← among (fun j => Peer N a.me j ∧ j ∉ follows T N a.me) fun j => prim (.encrypt a.me j a.hist (deal j))
      pure ({ rows := f.rows a.view.table, sealed := c }, { a with round := 24, draw := f, points := deal a.me })) := if_pos hi
  have unread := unread c fresh
  have unused := unused c fresh
  rw [e] at hy
  obtain ⟨y₁, h₁, hy⟩ := mem_lawWith_seq.1 hy
  obtain ⟨m₁, e₁, d₁, k₁, u₁⟩ : ∃ m₁, W.m.draw v ⟨.inr (.errors a.hist.1 a.me a.hist), some ⟨.errors a.me, .refl _⟩⟩ =
      .pure (v (.errors a.me), m₁) ∧ Mid.Drew a.me 24 W.m m₁ ∧ (∀ x, m₁.read (.inl x) = W.m.read (.inl x)) ∧
      ∀ x, x ≠ .errors a.me → m₁.used x = W.m.used x := by
    have q : ReadAt (Λ := Λ) a.me 24 (.inr (.errors a.hist.1 a.me a.hist)) := ⟨rfl, rfl⟩
    exact ⟨_, Mid.draw_new (unread _ q) (unused (.errors a.me) ⟨rfl, rfl⟩), Mid.drew_new (unread _ q) q ⟨rfl, rfl⟩,
      fun x => by simp, fun x h => update_of_ne h ..⟩
  rw [lower_errors, e₁, PMF.pure_map, PMF.mem_support_pure_iff] at h₁
  subst h₁
  have t₁ : m₁.t = W.m.t := by rw [d₁.rest]
  obtain ⟨⟨st, o₂, m₂⟩, h₂, hy⟩ := mem_lawWith_seq.1 hy
  have x₂ := planted_loop (κ := 24) (fun j => (a.me, j, .point a.hist.1 a.hist)) (.stream a.me) (fun _ => .refl _)
    (fun _ y => y.2.1) (fun _ _ e => congrArg (·.2.1) e) (fun _ _ e => by cases e; rfl) (fun j o m => lower_give ..)
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) (fun j => ⟨(k₁ _).trans (unread _ ⟨rfl, rfl⟩),
      fun q => unused (.stream a.me j) ⟨rfl, rfl⟩ ((u₁ (.stream _ _) (by simp)).mp q)⟩) _ h₂
  dsimp only at x₂
  obtain ⟨rfl, d₂, k₂, u₂, v₂⟩ := x₂
  have t₂ : m₂.t = W.m.t := by rw [d₂.rest]; exact t₁
  rw [t₁] at v₂
  have draw : ({ a.draw with e := errors (v (.errors a.me)).2.1 } : Draw) = drawOf v a.me := by rw [r.draw hi, if_pos le_rfl]; rfl
  have deal : through T N a.me (drawOf v a.me).dealt st = (W.noted T N C a.me 24 a).dealing T N C a.me := by
    funext x
    rw [Run.dealing, show (W.noted T N C a.me 24 a).draws = drawOf v from c.first.1]
    refine congrFun (through_congr _ fun j hj => ((v₂ j).1.trans (if_pos hj)).trans ?_) x
    split_ifs
    · rw [World.noted]; dsimp only; rw [if_pos rfl, update_self]
    · exact (congrFun₂ c.first.2.1 a.me j).symm
  dsimp only at hy
  rw [draw, deal] at hy
  obtain ⟨⟨sl, o₃, m₃⟩, h₃, hy⟩ := mem_lawWith_seq.1 hy
  have x₃ := planted_loop (κ := 24) (fun j => (a.me, j, .encrypt a.hist.1 a.hist)) (.sealed a.me)
    (fun j => less ((W.noted T N C a.me 24 a).dealing T N C a.me j)) (fun j y => (W.noted T N C a.me 24 a).dealing T N C a.me j + y.2.1)
    (fun _ _ e => congrArg (·.2.1) e) (fun _ _ e => by cases e; rfl) (fun j o m => lower_encrypt ..)
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩)
    (fun j => ⟨(k₂ _ fun _ h => by simp [Tables.at] at h).trans ((k₁ _).trans (unread _ ⟨rfl, rfl⟩)),
      fun q => unused (.sealed a.me j) ⟨rfl, rfl⟩ ((u₁ (.sealed _ _) (by simp)).mp ((u₂ (.sealed _ _) (by simp)).mp q))⟩) _ h₃
  dsimp only at x₃
  obtain ⟨rfl, d₃, -, -, v₃⟩ := x₃
  obtain rfl := mem_lawWith_pure.1 hy
  rw [t₂] at v₃
  refine close (spoke_deal c ((d₁.trans d₂).trans d₃) _ _ (fun _ => rfl) (if_pos hi).symm fun _ k hk => ?_)
    (by rw [d₃.rest]; exact t₂) _ ?_
  · obtain ⟨ne, hk⟩ := mem_erase.1 hk
    obtain ⟨lt, hc⟩ := mem_honest.1 hk
    split_ifs with q
    · exact d₃.read _ _ ((v₂ k).2 q hc)
    · exact (v₃ k).2 ⟨⟨lt, ne⟩, q⟩ hc
  have s : ((W.noted T N C a.me 24 a).send T N C a.me 24 a.view u).1 =
      { padded := Order.padded T N C (W.noted T N C a.me 24 a) a.me 24 a.view u, rows := (W.s.draws a.me).rows a.view.table
        points := fun c => if c ∈ C ∧ c.val < N ∧ c ∉ follows T N a.me then (W.noted T N C a.me 24 a).dealing T N C a.me c else 0 } :=
    if_pos ⟨rfl, hi⟩
  rw [s, c.first.1]
  refine congrArg (fun z => ({ rows := _, sealed := z } : Message)) (funext fun j => (v₃ j).1.trans ?_)
  by_cases q : Peer N a.me j ∧ j ∉ follows T N a.me
  · refine (if_pos q).trans (Eq.trans ?_ (if_pos ⟨hi, q⟩).symm)
    by_cases hj : j ∈ C
    · rw [if_pos hj, if_pos hj]; dsimp only; rw [if_pos ⟨hj, q.1.1, q.2⟩]; rfl
    · rw [if_neg hj, if_neg hj]
      exact (add_sub_cancel _ (v (.sealed a.me j)).2.1).trans (congrFun₂ c.first.2.2.2 a.me j).symm
  · exact (if_neg q).trans (if_neg fun z => q z.2).symm
end Graupel.Keygen.Links
