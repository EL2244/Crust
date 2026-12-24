import Gyre.Late.Proof.ChainGame
import Gyre.Late.Proof.ChainDepth
import Gyre.Late.Proof.Steps
/-! # Luck is a clash or a witness among the calls of honest code -/
noncomputable section
namespace Gyre.Late.Chain
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators
variable {p : Setup} {κ : Kinds p} (F : Format κ)

/-- The points of an honest dealer come from the coins of one of its processes in the batch. -/
def Dealt (ω : Draws κ) (s : State κ) : Prop := ∀ x ∈ s.procs, ∀ b ∈ x.batch, ∀ V ∈ x.seen, ∀ i ∈ V.D, i ∉ p.C →
  ∃ (n : ℕ) (y : Proc κ), s.procs[n]? = some y ∧ y.party = i ∧ y.batch.map (·.1) = some b.1 ∧
    x.points i = fun t => (trim (rows x.job b.2) (ω.1.of n) t).at x.party
/-- Each entry of the list holds the values of the tables, and its calls are in the record. -/
def Backed (γ : Point κ → Val κ) (g : (z : Far κ) → z.Out) (D : Finset (Point κ × Val κ)) : Entry κ → Prop
  | .datum a d => d = value (fun n => (γ (.inl n)).1) (F.code a) ∧ ∀ n ∈ reads (fun n => (γ (.inl n)).1) (F.code a), (.inl n, γ (.inl n)) ∈ D
  | .read (.hash n) y => y = (γ (.inl n)).1
  | .read (.kappa k sid i l) y => y = (γ (.inr (.inl (k, sid, i, l)))).1 ∧ (.inr (.inl (k, sid, i, l)), γ (.inr (.inl (k, sid, i, l)))) ∈ D
  | .read (.challenge a) y => y = (γ (.inr (.inr a))).2 ∧ (.inr (.inr a), γ (.inr (.inr a))) ∈ D
  | .read (.stream k sid i l) y => y = g (.inl (k, sid, i, l))
  | .read (.pad k sid d u i l) y => y = g (.inr (k, sid, d, u, i, l))
variable {F} {names : κ.Node → Finset κ.Digest} {c ν : ℕ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
  {w : World κ} {γ : Point κ → Val κ} {D : Finset (Point κ × Val κ)} {s : State κ}

theorem batch_of {x : Proc κ} {sid} (h : x.batch.map (·.1) = some sid) : ∃ M, x.batch = some (sid, M) := by
  obtain ⟨⟨_, M⟩, h', rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨M, h'⟩
theorem member_mem {sid j x} (h : s.member sid j = some x) : x.1 ∈ s.procs ∧ x.1.party = j ∧ x.1.batch.map (·.1) = some sid := by
  have a := List.find?_some h
  have b := List.mem_of_find?_eq_some h
  simp only [decide_eq_true_eq] at a
  exact ⟨List.fst_mem_of_mem_zipIdx b, a⟩
/-- What a member holds from a corrupt dealer stands in the list. -/
theorem held (I : Inv w.1.2 s) (B : Bound s.log) (K : ∀ e ∈ s.log, Backed F γ w.2 D e) {sid job M obj key}
    (hl : .datum (.list job M obj key) sid ∈ s.log) {x : Proc κ} (hx : x ∈ s.procs) (hb : x.batch.map (·.1) = some sid) {V} (hV : x.seen = some V)
    {D' h u} (hf : .datum (.first sid D' h u) V.head ∈ s.log) :
    x.batch = some (sid, M) ∧ x.job = job ∧ V.D = D' ∧ x.party ∉ p.C ∧ (M x.party).isSome ∧ ∀ i, i ∈ p.C → ∀ k ∈ h i,
      ∃ y : κ.Parcel × κ.Key × κ.Digest, κ.pick (listed M) x.party k.digests = some y.2.2 ∧ .datum (.parcel y.1) y.2.2 ∈ s.log ∧
        .read (.kappa y.2.1 sid i x.party) (κ.kappa y.1) ∈ s.log ∧
        x.points i = κ.spread (rows job M) (w.2 (.inl (y.2.1, sid, i, x.party))) + κ.item (rows job M) y.1 := by
  obtain ⟨M', hb'⟩ := batch_of hb
  obtain ⟨obj', hl', -⟩ := I.joined x hx _ _ hb'
  cases B _ _ _ hl hl'
  obtain ⟨-, -, -, h', u', hf', ht⟩ := I.tested x hx _ hb' V hV
  cases B _ _ _ hf hf'
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hx
  refine ⟨hb', rfl, rfl, (I.honest n x hn).1, Option.isSome_iff_exists.2 ⟨_, I.listed x hx _ hb'⟩, fun i hi k hk => ?_⟩
  have := ht i
  split at this
  · obtain ⟨-, k', hk', a⟩ := this
    cases (Option.mem_def.1 hk).symm.trans hk'
    obtain ⟨u, key, _, _, z, ⟨d, a₁, a₂⟩, a₃, a₄, -, -, a₅, -⟩ := a
    exact ⟨(u, key, d), a₁, a₂, a₃, by rw [a₅, show z = _ from K _ a₄]⟩
  · rw [this] at hk; cases hk
theorem deal_wins (ok : F.Ok names c ν) (hν : Function.Injective w.1.2) (I : Inv w.1.2 s) (B : Bound s.log)
    (K : ∀ e ∈ s.log, Backed F γ w.2 D e) (h : DealLuck s) : (game F names Γ H E (sizes κ Γ c ν).l).Wins w D := by
  obtain ⟨sid, i, d, a, r, hi, h₁, h₂, J, v, h₃, h₄, h₅⟩ := h
  obtain ⟨j₀, hj₀⟩ : J.Nonempty := card_pos.1 (by omega)
  obtain ⟨x₀, hx₀, -⟩ := h₄ j₀ hj₀
  obtain ⟨b₁, -, b₂⟩ := member_mem hx₀
  obtain ⟨M, b₃⟩ := batch_of b₂
  obtain ⟨obj, hl, -⟩ := I.joined _ b₁ _ _ b₃
  generalize x₀.1.job = job at hl; generalize s.named x₀.1 = key at hl
  have all (j) (hj : j ∈ J) : j ∉ p.C ∧ (M j).isSome ∧ ∃ y : κ.Parcel × κ.Key × κ.Digest, κ.pick (listed M) j d = some y.2.2 ∧
      .datum (.parcel y.1) y.2.2 ∈ s.log ∧ .read (.kappa y.2.1 sid i j) (κ.kappa y.1) ∈ s.log ∧
      v j = κ.spread (rows job M) (w.2 (.inl (y.2.1, sid, i, j))) + κ.item (rows job M) y.1 := by
    obtain ⟨x, hx, h, ⟨sid', V, u, c₁, c₂, c₃⟩, c₄, c₅⟩ := h₄ j hj
    obtain ⟨e₁, rfl, e₂⟩ := member_mem hx
    cases c₁.symm.trans e₂
    obtain ⟨-, -, -, f₁, f₂, f₃⟩ := held I B K hl e₁ e₂ c₂ c₃
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 c₄
    exact ⟨f₁, f₂, c₅ ▸ f₃ i hi k hk⟩
  have : Nonempty κ.Parcel := ⟨(all j₀ hj₀).2.2.choose.1⟩
  choose! y hy using fun j hj => (all j hj).2.2
  let A := (Datum.dealt sid i d, a) :: (.list job M obj key, sid) :: J.toList.map fun j => (.parcel (y j).1, (y j).2.2)
  let B' := J.toList.map fun j => (((y j).2.1, sid, i, j), κ.kappa (y j).1)
  have inA {j} (hj : j ∈ J) : (Datum.parcel (y j).1, (y j).2.2) ∈ A := by simp only [A, List.mem_cons, List.mem_map, mem_toList]; exact .inr (.inr ⟨j, hj, rfl⟩)
  have tied {j} (hj : j ∈ J) : Tied A a (y j).2.2 := Tied.step List.mem_cons_self .base (.inr ⟨_, _, (hy j hj).1⟩)
  obtain ⟨rfl, hx⟩ := K _ h₂
  refine witness (A := A) (B := B') Γ H E ok w γ (fun u hu => ?_) (fun u hu => ?_) hx ?_ ⟨hν, .inl ⟨sid, i, d, job, M, obj, key,
    List.mem_cons_self, by simp [lists, A], (I.lists _ _ _ _ _ hl).2.2.1, J, v, h₃, fun j hj => ⟨(all j hj).1, (all j hj).2.1,
      _, _, _, (hy j hj).1, inA hj, List.mem_map.2 ⟨j, mem_toList.2 hj, rfl⟩, (hy j hj).2.2.2⟩, h₅⟩⟩
  · simp only [A, List.mem_cons, List.mem_map, mem_toList] at hu
    rcases hu with rfl | rfl | ⟨j, hj, rfl⟩
    exacts [⟨.base, K _ h₁⟩, ⟨Tied.step List.mem_cons_self .base (.inl rfl), K _ hl⟩, ⟨tied hj, K _ (hy j hj).2.1⟩]
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hu
    rw [mem_toList] at hj
    exact ⟨Tied.step (inA hj) (tied hj) rfl, K _ (hy j hj).2.2.1⟩
  · simp only [A, B', List.length_cons, List.length_map, length_toList, h₃, sizes]
    nlinarith [Nat.zero_le (c * Γ.rounds), Nat.zero_le (c * p.f), Nat.zero_le (c * p.f * p.f), Nat.zero_le (p.f * p.f)]
theorem links {l : List (Entry κ)} {head rest V} (h : Late.Chain l head rest V) : ∃ A : List (Datum κ × κ.Digest), A.length = rest.length ∧
    (∀ u ∈ A, .datum u.1 u.2 ∈ l) ∧ (∀ B, Link (lists A B) head rest V) ∧
    ∀ A' a, A ⊆ A' → Tied A' a V → Tied A' a head ∧ ∀ u ∈ A, Tied A' a u.2 := by
  induction h with
  | nil => exact ⟨[], rfl, by simp, fun _ => .nil, fun _ _ _ t => ⟨t, by simp⟩⟩
  | @snoc rest V e d _ b ih =>
    obtain ⟨A, h₁, h₂, h₃, h₄⟩ := ih
    refine ⟨(.next V e, d) :: A, by simp [h₁], List.forall_mem_cons.2 ⟨b, h₂⟩, fun B => ?_, fun A' a hA t => ?_⟩
    · exact (Link.mono (K := lists A B) (K' := lists (_ :: A) B) ⟨fun _ _ h => List.mem_cons_of_mem _ h, fun _ _ h => h⟩ (h₃ B)).snoc List.mem_cons_self
    · have := h₄ A' a (fun _ h => hA (List.mem_cons_of_mem _ h)) (Tied.step (hA List.mem_cons_self) t rfl)
      exact ⟨this.1, List.forall_mem_cons.2 ⟨t, this.2⟩⟩
theorem coin_wins (hp : p.Ok) (ok : F.Ok names c ν) (hν : Function.Injective w.1.2) (I : Inv w.1.2 s) (P : Dealt w.1 s) (B : Bound s.log)
    (K : ∀ e ∈ s.log, Backed F γ w.2 D e) (h : CoinLuck Γ H E s) : (game F names Γ H E (sizes κ Γ c ν).l).Wins w D := by
  obtain ⟨x, hx, ⟨sid, M⟩, hb, V, hV, -, J, z, h₁, h₂, V₀, r, h₃, h₄, h₅⟩ := h
  obtain ⟨obj, hl, -⟩ := I.joined _ hx _ _ hb
  obtain ⟨-, -, -, h, u, hf, ht⟩ := I.tested x hx _ hb V hV
  obtain ⟨a, hc, hr⟩ := I.coins x hx V hV V₀ r h₃
  obtain ⟨A₀, a₁, a₂, a₃, a₄⟩ := links hc
  have short : V₀.length < Γ.rounds + 17 :=
    Early.lt (by rw [show ∀ n a b t, program (p := p) Γ H E n a b t = programIn Γ H E n a b t from fun _ _ _ t => by cases t <;> rfl]; exact early_programIn ..) V₀ h₄
  have all (j) (hj : j ∈ J) : (M j).isSome ∧ (∀ i ∈ V.D, i ∉ p.C → ∃ n : Fin p.procs, (M i).map (·.1) = some (w.1.2 n) ∧
      (z j).points i = fun t => (trim (rows x.job M) (w.1.1.of n) t).at j) ∧ ∀ i ∈ V.D, i ∈ p.C →
      ∃ y : κ.Parcel × κ.Key × κ.Digest, ∃ k ∈ h i, κ.pick (listed M) j k.digests = some y.2.2 ∧ .datum (.parcel y.1) y.2.2 ∈ s.log ∧
        .read (.kappa y.2.1 sid i j) (κ.kappa y.1) ∈ s.log ∧
        (z j).points i = κ.spread (rows x.job M) (w.2 (.inl (y.2.1, sid, i, j))) + κ.item (rows x.job M) y.1 := by
    obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 (h₂ j hj).1
    obtain ⟨W, hW, eW⟩ := Option.map_eq_some_iff.1 (h₂ j hj).2
    obtain ⟨e₁, e₃, e₂⟩ := member_mem hy
    rw [e] at e₁ e₂ e₃
    obtain ⟨f₁, f₂, f₃, -, f₄, f₅⟩ := held I B K hl e₁ e₂ hW (eW ▸ hf)
    rw [e₃] at f₄ f₅
    refine ⟨f₄, fun i hi hC => ?_, fun i hi hC => ?_⟩
    · obtain ⟨n, y', g₁, g₂, g₃, g₄⟩ := P _ e₁ _ f₁ W hW i (f₃ ▸ hi) hC
      obtain ⟨hn, g₅⟩ := (I.honest n y' g₁).2.1
      obtain ⟨M', g₆⟩ := batch_of g₃
      obtain ⟨_, g₇, -⟩ := I.joined _ (List.mem_of_getElem? g₁) _ _ g₆
      have g₈ : M' y'.party = some y'.hello := I.listed _ (List.mem_of_getElem? g₁) _ g₆
      have := B _ _ _ hl g₇
      injection this with _ e' _ _
      subst e'
      exact ⟨⟨n, hn⟩, by rw [← g₂, g₈, ← g₅]; rfl, by rw [g₄, f₂, e₃]⟩
    · have := ht i
      rw [if_pos hi] at this
      obtain ⟨-, k, hk, -⟩ := this
      exact (f₅ i hC k hk).imp fun y b => ⟨k, hk, b⟩
  have ex (q : Party p × Party p) (hq : q ∈ J ×ˢ (V.D ∩ p.C)) :=
    (all q.1 (mem_product.1 hq).1).2.2 q.2 (mem_inter.1 (mem_product.1 hq).2).1 (mem_inter.1 (mem_product.1 hq).2).2
  set Q := J ×ˢ (V.D ∩ p.C)
  choose y hy using fun q : Q => ex q.1 q.2
  let A := (Datum.first sid V.D h u, V.head) :: (.list x.job M obj (s.named x), sid) ::
    (A₀ ++ Q.attach.toList.map fun q => (.parcel (y q).1, (y q).2.2))
  let B' := Q.attach.toList.map fun q => (((y q).2.1, sid, q.1.2, q.1.1), κ.kappa (y q).1)
  have sub : A₀ ⊆ A := fun _ h => by simp [A, h]
  have inA (q : Q) : (Datum.parcel (y q).1, (y q).2.2) ∈ A := by
    simp only [A, List.mem_cons, List.mem_append, List.mem_map, mem_toList]; exact .inr (.inr (.inr ⟨q, mem_attach _ _, rfl⟩))
  obtain ⟨t₁, t₂⟩ := a₄ A a sub .base
  have tied (q : Q) : Tied A a (y q).2.2 := by
    obtain ⟨k, hk, b, -⟩ := hy q
    exact Tied.step List.mem_cons_self t₁ (.inr ⟨_, q.1.2, q.1.1, by rw [Option.mem_def.1 hk]; exact b⟩)
  obtain ⟨rfl, hγ⟩ := K _ hr
  refine witness (A := A) (B := B') Γ H E ok w γ (fun u hu => ?_) (fun u hu => ?_) hγ ?_ ⟨hν, .inr ⟨V.head, V₀, sid, V.D, h, u, x.job, M, obj,
    s.named x, Link.mono (K := lists A₀ B') (K' := lists A B') ⟨fun _ _ h => sub h, fun _ _ h => h⟩ (a₃ B'), List.mem_cons_self, by simp [lists, A], (I.lists _ _ _ _ _ hl).2.2.1,
    J, fun j => (z j).points, h₁, fun j hj => ⟨(all j hj).1, fun i hi => ?_⟩, ?_⟩⟩
  · simp only [A, List.mem_cons, List.mem_append, List.mem_map, mem_toList] at hu
    rcases hu with rfl | rfl | hu | ⟨q, hq, rfl⟩
    exacts [⟨t₁, K _ hf⟩, ⟨Tied.step List.mem_cons_self t₁ (.inl rfl), K _ hl⟩, ⟨t₂ u hu, K _ (a₂ u hu)⟩,
      ⟨tied q, K _ (hy q).choose_spec.2.2.1⟩]
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hu
    exact ⟨Tied.step (inA q) (tied q) rfl, K _ (hy q).choose_spec.2.2.2.1⟩
  · have : #Q ≤ (p.f + 2) ^ 2 := by
      rw [card_product, h₁, sq]
      exact Nat.mul_le_mul (by omega) ((card_le_card inter_subset_right).trans (hp.2.2.2.trans (by omega)))
    simp only [A, B', List.length_cons, List.length_append, List.length_map, length_toList, card_attach, a₁, sizes]
    have := Nat.mul_le_mul_left c (show V₀.length + #Q + 1 + 1 ≤ Γ.rounds + 30 + (p.f + 2) ^ 2 by omega)
    nlinarith
  · split
    · have hq : (j, i) ∈ Q := mem_product.2 ⟨hj, mem_inter.2 ⟨hi, ‹_›⟩⟩
      obtain ⟨k, hk, b₁, -, -, b₂⟩ := hy ⟨_, hq⟩
      exact ⟨k, hk, _, _, _, b₁, inA ⟨_, hq⟩, List.mem_map.2 ⟨⟨_, hq⟩, mem_toList.2 (mem_attach _ _), rfl⟩, b₂⟩
    · exact (all j hj).2.1 i hi ‹_›
  · unfold badAt State.named
    cases hj : x.job <;> rw [hj] at h₅ <;> exact h₅
theorem luck_wins (hp : p.Ok) (ok : F.Ok names c ν) (hν : Function.Injective w.1.2) (I : Bound s.log → Inv w.1.2 s) (P : Bound s.log → Dealt w.1 s)
    (K : ∀ e ∈ s.log, Backed F γ w.2 D e) (h : Luck Γ H E s) : (game F names Γ H E (sizes κ Γ c ν).l).Wins w D := by
  by_cases B : Bound s.log
  · exact (h.resolve_left (not_not.2 B)).elim (deal_wins ok hν (I B) B K) (coin_wins hp ok hν (I B) (P B) B K)
  simp only [Bound, not_forall] at B
  obtain ⟨a, b, d, ha, hb, ne⟩ := B
  obtain ⟨a₁, a₂⟩ := K _ ha; obtain ⟨b₁, b₂⟩ := K _ hb
  obtain ⟨x, hx, y, hy, n, e⟩ := (ok.binds _ a b (a₁.symm.trans b₁)).resolve_left ne
  exact .inl ⟨_, a₂ x hx, _, b₂ y hy, fun h => n (Sum.inl.inj h), e⟩
end Gyre.Late.Chain
