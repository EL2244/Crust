import Gyre.Records.Late.Proof.ChainGame
import Gyre.Late.Proof.ChainDepth
import Gyre.Records.Late.Proof.KeepShape
/-! # Luck is a clash or a witness among the calls of honest code -/
noncomputable section
namespace Gyre.Records.Late.Chain
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Late (Early early_programIn)
open scoped BigOperators
variable {p : Setup} {κ : Kinds p} (F : Format κ)

/-- The points of an honest dealer come from the coins of one of its processes in the batch. -/
def Dealt (ω : Draws κ) (s : State κ) : Prop := ∀ x ∈ s.procs, ∀ b ∈ x.batch, ∀ V ∈ x.seen, ∀ i ∈ V.D, i ∉ p.C →
  ∃ (n : ℕ) (y : Proc κ), s.procs[n]? = some y ∧ y.party = i ∧ y.batch.map (·.1) = some b.1 ∧
    x.points i = fun t => x.job.com.at (trim (rows x.job b.2) (dealt ω.1 x.job.com n) t) x.party
/-- Each entry of the list holds the values of the tables, and its calls are in the record. -/
def Backed (γ : Point κ → Val κ) (g : (z : Far κ) → z.Out) (D : Finset (Point κ × Val κ)) : Entry κ → Prop
  | .datum a d => d = value (fun n => (γ (.inl n)).1) (F.code a) ∧ ∀ n ∈ reads (fun n => (γ (.inl n)).1) (F.code a), (.inl n, γ (.inl n)) ∈ D
  | .read (.hash n) y => y = (γ (.inl n)).1
  | .read (.kappa k sid i l) y => y = (γ (.inr (.inl (k, sid, i, l)))).1 ∧ (.inr (.inl (k, sid, i, l)), γ (.inr (.inl (k, sid, i, l)))) ∈ D
  | .read (.challenge a) y => y = (γ (.inr (.inr a))).2 ∧ (.inr (.inr a), γ (.inr (.inr a))) ∈ D
  | .read (.stream k sid i l) y => y = g (.inl (k, sid, i, l))
  | .read (.pad k sid d u i l) y => y = g (.inr (k, sid, d, u, i, l))
variable {F} {names : κ.Node → Finset κ.Digest} {c ν : ℕ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
  {g : (z : Far κ) → z.Out} {w : Draws κ} {γ : Point κ → Val κ} {D : Finset (Point κ × Val κ)} {s : State κ}

theorem batch_of {x : Proc κ} {sid} (h : x.batch.map (·.1) = some sid) : ∃ M, x.batch = some (sid, M) := by
  obtain ⟨⟨_, M⟩, h', rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨M, h'⟩
theorem member_mem {sid j x} (h : s.member sid j = some x) : x.1 ∈ s.procs ∧ x.1.party = j ∧ x.1.batch.map (·.1) = some sid := by
  have a := List.find?_some h
  have b := List.mem_of_find?_eq_some h
  simp only [decide_eq_true_eq] at a
  exact ⟨List.fst_mem_of_mem_zipIdx b, a⟩
/-- What a member holds from a corrupt dealer stands in the list. -/
theorem held (I : Inv w.2 s) (B : Bound s.log) (K : ∀ e ∈ s.log, Backed F γ g D e) {sid job M obj key}
    (hl : .datum (.list job M obj key) sid ∈ s.log) {x : Proc κ} (hx : x ∈ s.procs) (hb : x.batch.map (·.1) = some sid) {V} (hV : x.seen = some V)
    {c m D' h u} (hf : .datum (.first sid c m D' h u) V.head ∈ s.log) :
    x.batch = some (sid, M) ∧ x.job = job ∧ V.D = D' ∧ x.party ∈ job.com.members ∧ ∀ i, i ∈ p.C → ∀ k ∈ h i,
      ∃ y : κ.Parcel × κ.Key × κ.Digest, κ.pick job.com (listed M) x.party k.digests = some y.2.2 ∧ .datum (.parcel y.1) y.2.2 ∈ s.log ∧
        .read (.kappa y.2.1 sid (num job.com i) (num job.com x.party)) (κ.kappa y.1) ∈ s.log ∧
        x.points i = κ.spread (rows job M) (g (.inl (y.2.1, sid, num job.com i, num job.com x.party))) + κ.item (rows job M) y.1 := by
  obtain ⟨M', hb'⟩ := batch_of hb
  obtain ⟨obj', hl', -⟩ := I.joined x hx _ _ hb'
  cases B _ _ _ hl hl'
  obtain ⟨-, -, -, h', u', hf', ht⟩ := I.tested x hx _ hb' V hV
  cases B _ _ _ hf hf'
  refine ⟨hb', rfl, rfl, (I.sound x hx).2.2.1, fun i hi k hk => ?_⟩
  have := ht i
  split at this
  · obtain ⟨-, k', hk', a⟩ := this
    cases (Option.mem_def.1 hk).symm.trans hk'
    obtain ⟨u, key, _, _, z, ⟨d, a₁, a₂⟩, a₃, a₄, -, -, a₅, -⟩ := a
    exact ⟨(u, key, d), a₁, a₂, a₃, by rw [a₅, show z = _ from K _ a₄]⟩
  · rw [this] at hk; cases hk
/-- A witness from entries of the list. -/
theorem wins_of (ok : F.Ok names c ν) (S : Shaped F s) (K : ∀ e ∈ s.log, Backed F γ g D e) {A : List (Datum κ × κ.Digest)}
    {B : List (Place κ × κ.Digest)} {a r l} (hA : ∀ u ∈ A, Tied A a u.2 ∧ .datum u.1 u.2 ∈ s.log)
    (hB : ∀ u ∈ B, Tied A a u.2 ∧ .read (.kappa u.1.1 u.1.2.1 u.1.2.2.1 u.1.2.2.2) u.2 ∈ s.log) (hr : .read (.challenge a) r ∈ s.log)
    (hl : c * A.length + B.length ≤ l) (bad : Bad (fun z => g (.inl z)) w (lists A B) Γ H E a r) : (game F names Γ H E g l).Wins w D := by
  obtain ⟨rfl, hx⟩ := K _ hr
  exact witness Γ H E ok g w γ (fun u hu => S.1 _ _ (hA u hu).2) (fun u hu => ⟨(hA u hu).1, K _ (hA u hu).2⟩)
    (fun u hu => ⟨(hB u hu).1, K _ (hB u hu).2⟩) hx hl bad
theorem deal_wins (ok : F.Ok names c ν) (hν : Function.Injective w.2) (I : Inv w.2 s) (B : Bound s.log) (S : Shaped F s)
    (K : ∀ e ∈ s.log, Backed F γ g D e) (h : DealLuck s) : (game F names Γ H E g (sizes κ Γ c ν).l).Wins w D := by
  obtain ⟨x₀, b₁, ⟨sid, M⟩, b₃, i, d, a, r, hi, h₁, h₂, J, v, h₃, h₄, h₅⟩ := h
  obtain ⟨obj, hl, -⟩ := I.joined _ b₁ _ _ b₃
  have hc := (I.sound _ b₁).1
  generalize x₀.job = job at hl hc h₁ h₃ h₅; generalize x₀.named = key at hl
  obtain ⟨j₀, hj₀⟩ : J.Nonempty := card_pos.1 (by omega)
  have all (j) (hj : j ∈ J) : j ∈ job.com.members ∧ ∃ y : κ.Parcel × κ.Key × κ.Digest, κ.pick job.com (listed M) j d = some y.2.2 ∧
      .datum (.parcel y.1) y.2.2 ∈ s.log ∧ .read (.kappa y.2.1 sid (num job.com i) (num job.com j)) (κ.kappa y.1) ∈ s.log ∧
      v j = κ.spread (rows job M) (g (.inl (y.2.1, sid, num job.com i, num job.com j))) + κ.item (rows job M) y.1 := by
    obtain ⟨x, hx, h, ⟨b', V, u, c₁, c₂, c₃⟩, c₄, c₅⟩ := h₄ j hj
    obtain ⟨e₁, rfl, e₂⟩ := member_mem hx
    have e : b'.1 = sid := by rw [c₁] at e₂; exact Option.some.inj e₂
    obtain ⟨-, -, -, f₂, f₃⟩ := held I B K hl e₁ e₂ c₂ (e ▸ c₃)
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 c₄
    exact ⟨f₂, c₅ ▸ f₃ i hi k hk⟩
  have : Nonempty κ.Parcel := ⟨(all j₀ hj₀).2.choose.1⟩
  choose! y hy using fun j hj => (all j hj).2
  let A := (Datum.dealt sid (num job.com i) d, a) :: (.list job M obj key, sid) :: J.toList.map fun j => (.parcel (y j).1, (y j).2.2)
  let B' := J.toList.map fun j => (((y j).2.1, sid, num job.com i, num job.com j), κ.kappa (y j).1)
  have inA {j} (hj : j ∈ J) : (Datum.parcel (y j).1, (y j).2.2) ∈ A := by simp only [A, List.mem_cons, List.mem_map, mem_toList]; exact .inr (.inr ⟨j, hj, rfl⟩)
  have tied {j} (hj : j ∈ J) : Tied A a (y j).2.2 := Tied.step List.mem_cons_self .base (.inr ⟨_, _, _, (hy j hj).1⟩)
  refine wins_of (A := A) (B := B') ok S K (fun u hu => ?_) (fun u hu => ?_) h₂ ?_ ⟨hν, .inl ⟨sid, _, d, job, M, obj, key,
    List.mem_cons_self, by simp [lists, A], hc, J, v, fun j hj => (all j hj).1, h₃, fun j hj =>
      ⟨_, _, _, (hy j hj).1, inA hj, List.mem_map.2 ⟨j, mem_toList.2 hj, rfl⟩, (hy j hj).2.2.2⟩, h₅⟩⟩
  · simp only [A, List.mem_cons, List.mem_map, mem_toList] at hu
    rcases hu with rfl | rfl | ⟨j, hj, rfl⟩
    exacts [⟨.base, h₁⟩, ⟨Tied.step List.mem_cons_self .base (.inl rfl), hl⟩, ⟨tied hj, (hy j hj).2.1⟩]
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hu
    rw [mem_toList] at hj
    exact ⟨Tied.step (inA hj) (tied hj) rfl, (hy j hj).2.2.1⟩
  · have : #J ≤ (p.f + 2) ^ 2 := by have := hc.2.2.2.1; rw [h₃]; nlinarith
    simp only [A, B', List.length_cons, List.length_map, length_toList, sizes]
    have := Nat.mul_le_mul_left c (show #J + 1 + 1 ≤ Γ.rounds + 30 + (p.f + 2) ^ 2 by omega)
    nlinarith
theorem early_program (n : ℕ) (s1 : Vec 5 Fq) (τ : ℕ → Fq) (k : Reshare.Kind p) : Early (program Γ H E n s1 τ k) (Γ.rounds + 17) := by
  cases k with
  | keygen c => rw [Reshare.program_keygen]; exact early_programIn ..
  | sign name w B => rw [Reshare.program_sign]; exact early_programIn ..
  | reshare old new => rw [Reshare.program_reshare]; split <;> trivial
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
theorem coin_wins (ok : F.Ok names c ν) (hν : Function.Injective w.2) (I : Inv w.2 s) (P : Dealt w s) (B : Bound s.log) (S : Shaped F s)
    (K : ∀ e ∈ s.log, Backed F γ g D e) (h : CoinLuck Γ H E s) : (game F names Γ H E g (sizes κ Γ c ν).l).Wins w D := by
  obtain ⟨x, hx, ⟨sid, M⟩, hb, V, hV, -, fit, J, z, h₁, h₂, V₀, r, h₃, h₄, h₅⟩ := h
  obtain ⟨obj, hl, -⟩ := I.joined _ hx _ _ hb
  have ok' := (I.sound _ hx).1
  obtain ⟨-, -, -, h, u, hf, ht⟩ := I.tested x hx _ hb V hV
  obtain ⟨a, hc, hr⟩ := I.coins x hx V hV V₀ r h₃
  obtain ⟨A₀, a₁, a₂, a₃, a₄⟩ := links hc
  have short : V₀.length < Γ.rounds + 17 := Early.lt (early_program ..) V₀ h₄
  have all (j) (hj : j ∈ J) : j ∈ x.job.com.members ∧ (∀ i ∈ V.D, i ∉ p.C → ∃ n : Fin p.procs, (M i).map (·.1) = some (w.2 n) ∧
      (z j).points i = fun t => x.job.com.at (trim (rows x.job M) (dealt w.1 x.job.com n) t) j) ∧ ∀ i ∈ V.D, i ∈ p.C →
      ∃ y : κ.Parcel × κ.Key × κ.Digest, ∃ k ∈ h i, κ.pick x.job.com (listed M) j k.digests = some y.2.2 ∧ .datum (.parcel y.1) y.2.2 ∈ s.log ∧
        .read (.kappa y.2.1 sid (num x.job.com i) (num x.job.com j)) (κ.kappa y.1) ∈ s.log ∧
        (z j).points i = κ.spread (rows x.job M) (g (.inl (y.2.1, sid, num x.job.com i, num x.job.com j))) + κ.item (rows x.job M) y.1 := by
    obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 (h₂ j hj).1
    obtain ⟨W, hW, eW⟩ := Option.map_eq_some_iff.1 (h₂ j hj).2
    obtain ⟨e₁, e₃, e₂⟩ := member_mem hy
    rw [e] at e₁ e₂ e₃
    obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := held I B K hl e₁ e₂ hW (eW ▸ hf)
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
  let A := (Datum.first sid x.job.com (count M) V.D h u, V.head) :: (.list x.job M obj x.named, sid) ::
    (A₀ ++ Q.attach.toList.map fun q => (.parcel (y q).1, (y q).2.2))
  let B' := Q.attach.toList.map fun q => (((y q).2.1, sid, num x.job.com q.1.2, num x.job.com q.1.1), κ.kappa (y q).1)
  have sub : A₀ ⊆ A := fun _ h => by simp [A, h]
  have inA (q : Q) : (Datum.parcel (y q).1, (y q).2.2) ∈ A := by
    simp only [A, List.mem_cons, List.mem_append, List.mem_map, mem_toList]; exact .inr (.inr (.inr ⟨q, mem_attach _ _, rfl⟩))
  obtain ⟨t₁, t₂⟩ := a₄ A a sub .base
  have tied (q : Q) : Tied A a (y q).2.2 := by
    obtain ⟨k, hk, b, -⟩ := hy q
    exact Tied.step List.mem_cons_self t₁ (.inr ⟨_, _, q.1.2, q.1.1, by rw [Option.mem_def.1 hk]; exact b⟩)
  refine wins_of (A := A) (B := B') ok S K (fun u hu => ?_) (fun u hu => ?_) hr ?_ ⟨hν, .inr ⟨V.head, V₀, sid, V.D, h, u, x.job, M, obj,
    x.named, Link.mono (K := lists A₀ B') (K' := lists A B') ⟨fun _ _ h => sub h, fun _ _ h => h⟩ (a₃ B'), List.mem_cons_self, by simp [lists, A], ok',
    J, fun j => (z j).points, fun j hj => (all j hj).1, h₁, fun j hj i hi => ?_, h₅⟩⟩
  · simp only [A, List.mem_cons, List.mem_append, List.mem_map, mem_toList] at hu
    rcases hu with rfl | rfl | hu | ⟨q, hq, rfl⟩
    exacts [⟨t₁, hf⟩, ⟨Tied.step List.mem_cons_self t₁ (.inl rfl), hl⟩, ⟨t₂ u hu, a₂ u hu⟩, ⟨tied q, (hy q).choose_spec.2.2.1⟩]
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hu
    exact ⟨Tied.step (inA q) (tied q) rfl, (hy q).choose_spec.2.2.2.1⟩
  · have few : #(V.D ∩ p.C) ≤ x.job.com.f := by
      refine (card_le_card fun i hi => mem_inter.2 ⟨(mem_inter.1 hi).2, ?_⟩).trans fit
      have := ht i
      rw [if_pos (mem_inter.1 hi).1] at this
      exact (I.lists _ _ _ _ _ hl).2.2.2.1 i this.1
    have : #Q ≤ (p.f + 2) ^ 2 := by
      have := ok'.2.2.2.1
      rw [card_product, h₁, sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    simp only [A, B', List.length_cons, List.length_append, List.length_map, length_toList, card_attach, a₁, sizes]
    have := Nat.mul_le_mul_left c (show V₀.length + #Q + 1 + 1 ≤ Γ.rounds + 30 + (p.f + 2) ^ 2 by omega)
    nlinarith
  · split
    · have hq : (j, i) ∈ Q := mem_product.2 ⟨hj, mem_inter.2 ⟨hi, ‹_›⟩⟩
      obtain ⟨k, hk, b₁, -, -, b₂⟩ := hy ⟨_, hq⟩
      exact ⟨k, hk, _, _, _, b₁, inA ⟨_, hq⟩, List.mem_map.2 ⟨⟨_, hq⟩, mem_toList.2 (mem_attach _ _), rfl⟩, b₂⟩
    · exact (all j hj).2.1 i hi ‹_›
theorem luck_wins (ok : F.Ok names c ν) (hν : Function.Injective w.2) (I : Bound s.log → Inv w.2 s) (P : Bound s.log → Dealt w s) (S : Shaped F s)
    (K : ∀ e ∈ s.log, Backed F γ g D e) (h : Luck Γ H E s) : (game F names Γ H E g (sizes κ Γ c ν).l).Wins w D := by
  by_cases B : Bound s.log
  · exact (h.resolve_left (not_not.2 B)).elim (deal_wins ok hν (I B) B S K) (coin_wins ok hν (I B) (P B) B S K)
  refine by_contra fun no => B (bound_of_shaped F S fun a b d ha hb wa wb => ?_)
  obtain ⟨a₁, a₂⟩ := K _ ha; obtain ⟨b₁, b₂⟩ := K _ hb
  exact (ok.binds _ a b wa wb (a₁.symm.trans b₁)).resolve_right fun ⟨x, hx, y, hy, n, e⟩ =>
    no (.inl ⟨_, a₂ x hx, _, b₂ y hy, fun h => n (Sum.inl.inj h), e⟩)
end Gyre.Records.Late.Chain
