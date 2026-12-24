import Refine.GlazeDealer.Statement.Keys
import Refine.Glaze.Game
/-! # Keys that hold the values of whole members are ready -/
noncomputable section
namespace Refine.Glaze.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R Rq real)
open Refine.Mldsa (par Gives read)
open List (range Forall₂)
open Play (Keeps)

theorem mapM_ok {ε α β : Type} {f : α → Except ε β} {l y} (h : l.mapM f = .ok y) : Forall₂ (fun a b => f a = .ok b) l y := by
  induction l generalizing y with
  | nil => cases h; exact .nil
  | cons a l ih =>
    rw [List.mapM_cons] at h
    cases e : f a with
    | error x => rw [e] at h; cases h
    | ok b =>
      cases e' : l.mapM f with
      | error x => rw [e, e'] at h; cases h
      | ok z => rw [e, e'] at h; cases h; exact .cons e (ih e')
theorem checked_ok {v M κ} (h : checked v M = .ok κ) : Forall₂ (fun m x => ∃ g, v (restOf m) = .ok (x, g)) M κ :=
  (mapM_ok h).imp fun m x e => by
    cases e' : v (restOf m) with
    | error y => rw [e'] at e; cases e
    | ok y => rw [e'] at e; cases e; exact ⟨y.2, rfl⟩
theorem unzip {α β γ : Type} {V : β → γ → Prop} {S : α → β × γ → Prop} {K M κ} (h : Forall₂ V M κ) (h' : Forall₂ S K (M.zip κ)) :
    Forall₂ (fun k m => ∃ x, V m x ∧ S k (m, x)) K M := by
  induction h generalizing K with
  | nil => cases h'; exact .nil
  | cons a _ ih => cases h' with | cons b c => exact .cons ⟨_, a, b⟩ (ih c)
theorem between {α β γ : Type} {P : α → γ → Prop} {Q : γ → β → Prop} {E M} (h : Forall₂ (fun e m => ∃ k, P e k ∧ Q k m) E M) :
    ∃ K, Forall₂ P E K ∧ Forall₂ Q K M := by
  induction h with
  | nil => exact ⟨[], .nil, .nil⟩
  | cons a _ ih => obtain ⟨k, a, b⟩ := a; obtain ⟨K, c, d⟩ := ih; exact ⟨k :: K, .cons a c, .cons b d⟩
theorem within {α β : Type} {P : α → β → Prop} {K M} (h : Forall₂ P K M) : Forall₂ (fun k m => m ∈ M ∧ P k m) K M := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons ⟨List.mem_cons_self .., a⟩ (ih.imp fun _ _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩)
theorem left {α β : Type} {P : α → β → Prop} {K M} (h : Forall₂ P K M) {k} (m : k ∈ K) : ∃ x ∈ M, P k x := by
  induction h with
  | nil => cases m
  | cons a _ ih =>
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨_, List.mem_cons_self .., a⟩
    · obtain ⟨x, hx, b⟩ := ih m; exact ⟨x, List.mem_cons_of_mem _ hx, b⟩
theorem maps {α β γ : Type} {f : α → γ} {g : β → γ} {K M} (h : Forall₂ (fun k m => f k = g m) K M) : K.map f = M.map g := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons, List.map_cons, a, ih]

/-- Keys that are apart over all parties are apart in a set. -/
theorem apart_within {P : List Bytes} {S : List ℕ} {n me : ℕ} (h : S.Pairwise (· < ·) ∧ ∀ i ∈ S, i < n)
    (a : let x := others P (range n) me; .replicate 32 0 ∉ x ∧ x.Nodup) : let x := others P S me; .replicate 32 0 ∉ x ∧ x.Nodup := by
  have s : S.Sublist (range n) := List.sublist_of_subperm_of_pairwise
    (List.subperm_of_subset (h.1.imp Nat.ne_of_lt) fun i hi => List.mem_range.2 (h.2 i hi)) (h.1.imp Nat.le_of_lt) (List.pairwise_lt_range.imp Nat.le_of_lt)
  have t : (others P S me).Sublist (others P (range n) me) := (s.filter _).map _
  exact ⟨fun m => a.1 (t.subset m), a.2.sublist t⟩
/-- The key holds the member's values. -/
def Takes (k : session.Key) (m : dealer.Member) : Prop := k.id = m.id ∧ k.share = m.share ∧ k.scale = m.scale ∧ k.pairs = m.pairs
theorem ready_of {g : session.Group} {A K M} (W : Whole g.row g.public A (g.centre.map (·.val)) M) (n : M.length = g.row.signers.val)
    (h : Forall₂ (fun k m => Takes k m ∧ nats k.set.val = ids M ∧ Small 31 (ip k.tested.kappa) ∧
      Nonce.KeyIn (setting g).l (setting g).k (Nonce.restOf k.tested) ∧ ∀ O : Outside, O.H = cshake → (keyOf k).Fits O (setting g)) K M) :
    Ready g A K := by
  have e : K.map (·.id.val) = ids M := maps (h.imp fun k m a => by rw [a.1.1])
  refine ⟨?_, fun k hk => ?_, fun k hk => ?_, ?_⟩
  · rw [e]
    exact ⟨(List.length_map _).trans n, W.placed.1, W.placed.2, fun k hk => let ⟨_, _, a⟩ := left h hk; a.2.1⟩
  · obtain ⟨m, hm, ⟨t1, t2, t3, t4⟩, s, a, b, c⟩ := left h hk
    refine ⟨⟨fun x hx => ?_, a⟩, b, c, ?_, ?_⟩
    · simp only [keyOf, List.mem_map, t2] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact W.short m hm y hy
    · exact (congrArg (·.val) t3).trans (W.apart m hm).1
    · simp only [keyOf, t1, t4, s, decide_eq_true_eq]
      exact apart_within W.placed (W.apart m hm).2
  · obtain ⟨m, hm, ⟨t1, -, -, t4⟩, -⟩ := left h hk
    simp only [keyOf, t1, t4]; exact W.own m hm
  · have := W.adds
    rw [Option.map_map, ← maps (f := fun k => (keyOf k).share) (h.imp fun k m a => by simp only [keyOf, a.1.2.1])] at this
    exact this

theorem fitted_of {r p A u K M} (W : Whole r p A u M) (h : Forall₂ (fun k m => Takes k m ∧ k.tested.rest.x = m.rest) K M) :
    Fitted r K := by
  have ends : ∀ ⦃m⦄, m ∈ M → ∀ ⦃m'⦄, m' ∈ M → (strs m.pairs.val)[m'.id.val]! = (strs m'.pairs.val)[m.id.val]! := by
    have lt (m) (hm : m ∈ M) (m') (hm' : m' ∈ M) : m'.id.val < m.pairs.val.length :=
      (W.placed.2 _ (List.mem_map_of_mem hm')).trans_eq (W.sized m hm).2.2.symm
    have one : M.Pairwise fun a b => (strs a.pairs.val)[b.id.val]! = (strs b.pairs.val)[a.id.val]! :=
      W.paired.imp_of_mem fun {a b} ha hb c => (c _ (lt a ha b hb) _ (lt b hb a ha)).2 ⟨rfl, rfl⟩
    exact List.Pairwise.forall_of_forall_of_flip (fun _ _ => rfl) one (one.imp Eq.symm)
  refine ⟨fun a ha b hb => ?_, fun k hk => ?_⟩
  · obtain ⟨m, hm, ⟨a1, -, -, a2⟩, -⟩ := left h ha
    obtain ⟨m', hm', ⟨b1, -, -, b2⟩, -⟩ := left h hb
    simp only [keyOf, a1, a2, b1, b2, ends hm hm']
  · obtain ⟨m, hm, ⟨-, s, -⟩, x⟩ := left h hk
    unfold Tied
    rw [s, x]
    exact ⟨(W.sized m hm).1.trans (W.sized m hm).2.1.symm, W.short m hm, fun z => by rw [W.rests z m hm], W.filled m hm⟩

theorem keeps_same {a b r d rest κ T T'} (h : Keeps a b r d rest κ T) (h' : Keeps a b r d rest κ T') :
    Nonce.restOf T = Nonce.restOf T' := by
  have v := h.variances.trans h'.variances.symm
  obtain ⟨p, p', e⟩ := List.length_eq_two.1 (show T.variances.val.length = 2 by simp)
  obtain ⟨u, u', e'⟩ := List.length_eq_two.1 (show T'.variances.val.length = 2 by simp)
  simp only [e, e', pairs, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at v
  have s := h.steps
  have s' := h'.steps
  have c : (Nonce.restOf T).x = (Nonce.restOf T').x ∧ (Nonce.restOf T).scale = (Nonce.restOf T').scale ∧
      (Nonce.restOf T).v₁ = (Nonce.restOf T').v₁ ∧ (Nonce.restOf T).v₂ = (Nonce.restOf T').v₂ ∧ (Nonce.restOf T).v₀ = (Nonce.restOf T').v₀ := by
    simp only [Nonce.restOf, Nonce.fraction, h.copied.1, h'.copied.1, e, e', List.getElem!_cons_zero, List.getElem!_cons_succ, v, and_self]
  generalize Nonce.restOf T = t at s c
  generalize Nonce.restOf T' = t' at s' c
  obtain ⟨x, D, i, f, v1, v2, v0⟩ := t
  obtain ⟨x', D', i', f', v1', v2', v0'⟩ := t'
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := c
  simp only [Nonce.weighed, Nonce.cut, Nonce.part] at s s'
  have := Prod.mk.inj (s.trans s'.symm)
  rw [show i = i' from Vector.ext fun j hj => congrFun this.1 ⟨j, hj⟩, show f = f' from Vector.ext fun j hj => congrFun this.2 ⟨j, hj⟩]

theorem assembled_fitted [Ext] {r d π p} {u : Option (Vec Ints)} {M A y κ}
    (e : assembled r d π p A (u.map (·.val)) M = .ok κ) (h : AreKeys r d π p A u M y κ) : Fitted r y.2.val := by
  unfold assembled at e
  split_ifs at e with c
  refine fitted_of c.2.2.2 ((unzip (checked_ok e) h.2).imp ?_)
  rintro k m ⟨x, -, z⟩
  exact ⟨by simpa only [Takes, Prod.mk.injEq] using z.1, congrArg (·.x) z.2.2.2.2.2.copied.1⟩
/-- The keys of assemble. -/
theorem assembled_ready [Ext] {r d π p} {u : Option (Vec Ints)} {M A y κ} (hw : Words64) (hr : IsRow r) (ed : params.derive r = ok d)
    (e : assembled r d π p A (u.map (·.val)) M = .ok κ) (h : AreKeys r d π p A u M y κ) : Forall₂ Takes y.2.val M ∧
      ∃ t s L, y.1 = ⟨group r π p u d t s none⟩ ∧ Made (group r π p u d t s none) A L ∧ Ready (group r π p u d t s none) A y.2.val := by
  unfold assembled at e
  split_ifs at e with c
  obtain ⟨n, -, -, W⟩ := c
  obtain ⟨⟨t, s, L, e1, made⟩, h⟩ := h
  have h := within (unzip (checked_ok e) h)
  have takes {k m x} (h : IsKey r d p M k (m, x)) : Takes k m := by simpa only [Takes, Prod.mk.injEq] using h.1
  refine ⟨h.imp fun k m ⟨_, _, _, z⟩ => takes z, t, s, L, e1, made, ready_of W n (h.imp ?_)⟩
  rintro k m ⟨hm, x, ⟨γ, v⟩, z⟩
  obtain ⟨D, S⟩ := made.sized
  obtain ⟨-, z1, z2, z3, rfl, keeps⟩ := id z
  have sc : m.scale.val = scaleOf r := (W.apart m hm).1
  have small : ∀ k ≤ 9, 0 < (Finset.Icc 1 k).lcm id ∧ (Finset.Icc 1 k).lcm id ≤ 2520 := by decide
  have sl : 0 < scaleOf r ∧ scaleOf r ≤ 2520 := small _ (by have := S.spare; dsimp only at this; omega)
  have v' := v
  rw [Listed.designed] at v'
  split_ifs at v' with sz
  obtain ⟨T, -, keeps', sm, kin, -⟩ := shaped.2.1 r d (restOf m) k.tested.kappa γ hw hr D v
  have f : d.format = r.format := D.format.1
  refine ⟨takes z, z1, keeps'.copied.2.1 ▸ sm, ?_, fun O hO => ?_⟩
  · rw [keeps_same keeps keeps']
    simpa only [Listed.rowOf, KeyCheck.rowOf, setting, f] using kin
  · obtain ⟨c1, -, c3, c4, c5⟩ := keeps.copied
    obtain ⟨-, t2, t3, t4⟩ := takes z
    have vs := keeps.variances
    obtain ⟨w, w', ap⟩ := List.length_eq_two.1 (show k.tested.variances.val.length = 2 by simp)
    simp only [ap, pairs, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.cons.injEq, and_true] at vs
    obtain ⟨m1, m2, m3⟩ := W.sized m hm
    have n0 := (rows_plain hr).2.2
    refine ⟨by rw [hO]; exact z2, ?_, by simp only [keyOf, c4]; rfl, c5.trans (by rw [f]; rfl), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      congrArg (·.val) c3, by simp [setting, n0.2], vs.2.2⟩
    · simp only [keyOf, setting, ap, pairs, List.map_cons, List.map_nil, vs.1, vs.2.1]
    · simp only [keyOf, c1]; exact m2
    · simp only [keyOf, t2]; exact (List.length_map _).trans m1
    · simp only [keyOf, t4]; exact (List.length_map _).trans m3
    · simp only [keyOf, c1, t3, restOf]
    · simp only [keyOf, t3]; omega
    · simp only [keyOf, t3]; rw [Ans.q_eq]; omega
    · simp only [Key.Serves, keyOf, z3, Option.map_none]; exact n0.1

end Refine.Glaze.Dealer
