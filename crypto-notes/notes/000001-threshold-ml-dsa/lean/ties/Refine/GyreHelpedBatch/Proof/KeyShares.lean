import Refine.GyreHelpedBatch.Statement.KeyShares
import Refine.GyreHelpedBatch.Proof.KeyJoinMoves
import GyreHelped.Engine.Proof.Key.Products
/-! # The secret shares, and the take of the dealings -/
noncomputable section
namespace Refine.GyreHelpedBatch.KeyJoin
open Rust Classical Finset Common Polynomial Refine.GyreHelped _root_.GyreHelped _root_.GyreHelped.Engine
open List (ofFn)
open gyre_helped.wire (Abort)
set_option maxRecDepth 100000

section Linear
variable {g : Geometry} {Ch : Finset (Fin g.M)} {d : ℕ}
theorem through_congr {v v' : Fin g.M → Fq} (h : ∀ a ∉ Ch, v a = v' a) :
    Lagrange.interpolate (univ \ Ch) helperPt v = Lagrange.interpolate (univ \ Ch) helperPt v' :=
  Lagrange.interpolate_eq_of_values_eq_on _ _ fun a ha => h a (mem_sdiff.1 ha).2
theorem shares_congr {v v' : Fin g.M → Fq} {x} (h : ∀ a ∉ Ch, v a = v' a) (s : Shares Ch d v' x) : Shares Ch d v x := by
  unfold Shares; rwa [through_congr h]
theorem shares_sum {ι : Type} [Fintype ι] (c : ι → Fq) {v : ι → Fin g.M → Fq} {x : ι → Fin g.κ → Fq} (h : ∀ i, Shares Ch d (v i) (x i)) :
    Shares Ch d (fun a => ∑ i, c i • v i a) (∑ i, c i • x i) := by
  have e : (fun a => ∑ i, c i • v i a) = ∑ i, c i • v i := funext fun a => by rw [Finset.sum_apply]; rfl
  unfold Shares
  rw [e, map_sum]
  simp only [map_smul]
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_smul_le _ _).trans (h i).1, ?_⟩
  rw [map_sum]
  simp only [map_smul, fun i => (h i).2]
end Linear

variable {O : Oracles} {K : Kem} {raw : Bytes → List Bytes → ℕ → Fin 256} {w : Member} {j : Fin w.c.M} {y y' : Party w.c} {b : Bytes}
/-- After the last message nothing that a helper keeps changes. -/
structure Fixed (y y' : Party w.c) : Prop where
  (past : Past3 y') (kept : y'.kept = y.kept) (one : y'.one = y.one) (two : y'.two = y.two) (runKey : y'.runKey = y.runKey) (got : y'.got = y.got)
  (rho : y'.rho = y.rho)
theorem Turn.fixed {z} (t : Turn O w j y b z) (h : Past3 y) : Fixed y z.2 := by
  cases t with
  | same e hp => exact ⟨h, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | fails e => exact ⟨.inr (.inr rfl), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ends hp => exact ⟨.inr (.inl rfl), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | early _ _ _ _ _ hp => rcases hp with hp | hp | hp <;> simp [Past3, hp] at h
  | deals _ _ hp | one _ hp | drawn _ _ _ hp | middle _ _ _ hp | two _ hp | finish hp => simp [Past3, hp] at h
theorem fixed (hj : j.val = w.me) {m l : List Bytes} (h : m <+: l) (p : Past3 (w.after O K raw m)) : Fixed (w.after O K raw m) (w.after O K raw l) := by
  obtain ⟨Z, rfl⟩ := h
  induction Z using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact ⟨p, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | append_singleton Z b ih =>
    rw [← List.append_assoc, after_snoc']
    have t := (turn (O := O) hj K (w.after O K raw (m ++ Z)) b).fixed ih.past
    exact ⟨t.1, t.2.trans ih.2, t.3.trans ih.3, t.4.trans ih.4, t.5.trans ih.5, t.6.trans ih.6, t.7.trans ih.7⟩
theorem Fixed.second (h : Fixed y y') : y'.second O w j = y.second O w j := by
  unfold Party.second Party.batch Party.forms Party.stream
  rw [drawn_eq h.runKey h.one, h.runKey, h.got, h.rho]
/-- What a helper keeps, from the results of its two batches. -/
theorem kept_eq (hj : j.val = w.me) {m l : List Bytes} (h : m <+: l) (p : (w.after O K raw m).phase = .final) {o x}
    (h1 : (w.after O K raw l).one.Keeps O ((w.after O K raw l).first O w j) (some o))
    (h2 : (w.after O K raw l).two.Keeps O ((w.after O K raw l).second O w j) x) : (w.after O K raw l).drawn O w j = some o ∧
    (w.after O K raw l).kept = fun v => if h : v < 5 * 256 then o.s1 ⟨v, h⟩ else Key.flat x (v - 5 * 256) := by
  have f := fixed (O := O) (K := K) (raw := raw) hj h (.inl p)
  have g := after_good (O := O) K raw hj m
  unfold Good at g
  rw [p] at g
  obtain ⟨⟨a, n1⟩, -, x', n2, k⟩ := g
  rw [first_eq f.runKey, f.one] at h1
  rw [f.second, f.two] at h2
  obtain rfl : a = some o := by rcases h1 with e | e <;> rw [n1] at e <;> cases e; rfl
  obtain rfl : x' = x := by rcases h2 with e | e <;> rw [n2] at e <;> cases e; rfl
  have d : (w.after O K raw m).drawn O w j = some o := by rw [Party.drawn, n1]
  exact ⟨(drawn_eq f.runKey f.one).trans d, by rw [f.kept, k, d]; rfl⟩
theorem weigh_at {N : ℕ} (s : Vec 5 Fq) (x : Fin N → Fin 256 → Fin 11 → Fq) (i : Fin N) (e : Fin 256) (d : Fin 11) :
    weigh N (fun v => if h : v < 5 * 256 then s ⟨v, h⟩ else Key.flat x (v - 5 * 256)) (5 * 256 + (i.val * 256 + e.val) * 11 + d.val) =
      ∑ p, slots.weight e p • x i p d := by
  rw [weigh, if_neg (by omega), Nat.add_assoc, Nat.add_sub_cancel_left, flat_at]
  refine sum_congr rfl fun p _ => ?_
  beta_reduce
  rw [dif_neg (by omega), Nat.add_assoc, Nat.add_sub_cancel_left, flat_at]

theorem slots_coords (y : F11) : slots.coords y = coords y := rfl
theorem tags_true {M h N : ℕ} {Ch : Finset (Fin M)} (k : Fin M → Fin N × Fin 284 × Fin 11 → Fq) (base : Fin M → Fin 256 × Fin 11 → Fq) (A : Mat) (s : Pair)
    (v : Fin M → Vec 5 Fq) (x : Vec 5 (Fin 1 → Fq)) (σ : Fin M → Fin N → Fin 256 → Fin 11 → Fq) (τ : ℕ → Fin 1 → Fq)
    (hb : ∀ a ∉ Ch, ∀ p d, slots.baseAt A (v a) p d = base a (p, d)) (es : modq s.1 = (x · 0))
    (s₁ : ∀ i, Shares (g := Key.geo M h) Ch h (fun a => v a i) (x i))
    (s₂ : ∀ i p d, Shares (g := Key.geo M h) Ch h (fun a => σ a i p d) ((Key.products LinearMap.id slots N
      (fun i e d => lanesThrough (g := Key.geo M h) Ch k (i, e, d)) (fun p d => lanesThrough (g := Key.geo M h) Ch base (p, d)) τ).run.2 i p d)) (i e d) :
    Shares (g := Key.geo M h) Ch h (fun a => ∑ p, slots.weight e p • σ a i p d) fun _ =>
      coords (Layer.sigma lock A s (fun e' => elem fun d' => lanesThrough (g := Key.geo M h) Ch k (i, e', d') (0 : Fin 1)) e) d := by
  have lanes (f : Fin 1 → Fq) : f = fun _ => f 0 := funext fun t => by rw [Subsingleton.elim t 0]
  have eb : (fun p d => lanesThrough (g := Key.geo M h) Ch base (p, d)) = slots.baseAt A fun v (_ : Fin 1) => modq s.1 v := by
    funext p d
    unfold Key.Slots.baseAt at hb ⊢
    generalize hc : (fun v => slots.basis.equivFun (slots.base A (Pi.single v 1) p) d) = cf
    have := shares_congr (v := fun a => base a (p, d)) (fun a ha => by rw [← hb a ha p d, ← hc]) (shares_sum cf s₁)
    refine this.2.trans ?_
    rw [es, ← hc]
    exact sum_congr rfl fun v _ => congrArg _ (lanes (x v))
  have ek : (fun i e d => lanesThrough (g := Key.geo M h) Ch k (i, e, d)) = fun i e d (_ : Fin 1) =>
      slots.coords (elem fun d' => lanesThrough (g := Key.geo M h) Ch k (i, e, d') (0 : Fin 1)) d := by
    funext i e d
    exact (lanes _).trans (funext fun _ => (congrFun (coords_elem fun d' => lanesThrough (g := Key.geo M h) Ch k (i, e, d') (0 : Fin 1)) d).symm)
  have z := Key.sigma_of_products lock slots N A s (fun i e => elem fun d' => lanesThrough (g := Key.geo M h) Ch k (i, e, d') (0 : Fin 1)) τ i e d
  rw [← eb, ← ek] at z
  generalize (Key.products LinearMap.id slots N _ _ τ).run.2 = X at s₂ z
  have := shares_sum (slots.weight e) fun p => s₂ i p d
  rw [Key.sigmaOf, slots_coords] at z
  rwa [z] at this
theorem secretsTrue_holds : SecretsTrue := by
  intro c Ch hC τ₁ τ₁'
  obtain ⟨bad₁, b₁, h₁⟩ := key_core c Ch hC τ₁ τ₁'
  refine ⟨bad₁, b₁, fun τ₂ τ₂' k base => ?_⟩
  obtain ⟨bad₂, b₂, h₂⟩ := productsTrue_holds c Ch hC τ₂ τ₂' k base
  refine ⟨bad₂, b₂, fun O K raw u l m₁ m₂ j hj => ?_⟩
  intro y hk f₁ f₂ hs he hd
  obtain ⟨x, ex, ⟨A, hA, key⟩, o, k₁, s₁⟩ := h₁ O K raw u l m₁ j hj f₁ hs he hd
  obtain ⟨σ, k₂, s₂⟩ := h₂ O K raw u l m₂ j hj hk f₂ (.inr hd)
  have hr (a) (ha : a ∉ Ch) : expand (y a).rho = some A := (congrArg expand (key a ha).2.1).trans hA
  have kp (a) (ha : a ∉ Ch) : (y a).drawn O (u.member a) a = some (o a) ∧
      (y a).kept = fun v => if h : v < 5 * 256 then (o a).s1 ⟨v, h⟩ else Key.flat (σ a) (v - 5 * 256) := by
    obtain ⟨m, pm, p, -⟩ := he j hj hd a ha
    exact kept_eq (w := u.member a) rfl pm p (k₁ a ha) (k₂ a ha)
  have hb (a) (ha : a ∉ Ch) (p d) : slots.baseAt A (o a).s1 p d = base a (p, d) := by
    have := (hk a ha).2 p d
    rwa [hr a ha, (kp a ha).1] at this
  exact ⟨x, A, ex, hr j hj, fun a ha => ⟨(key a ha).2.1.trans (key j hj).2.1.symm, (key a ha).2.2⟩,
    fun i => shares_congr (fun a ha => (congrFun (kp a ha).2 _).trans (dif_pos i.2)) (s₁ i), fun s es i e d =>
    shares_congr (fun a ha => (congrArg (weigh c.N · _) (kp a ha).2).trans (weigh_at ..)) (tags_true k base A s _ _ σ _ hb es s₁ s₂ i e d)⟩

theorem share_is_weigh (O : Oracles) (w : Member) (y : Party w.c) (i a : Fin w.c.N) (k : Fin 256) :
    (y.holderKey O w i).share.2 a k = elem fun d => weigh w.c.N y.kept (5 * 256 + (a.val * 256 + k.val) * 11 + d.val) := by
  refine (share_eq y.kept (fun a p c => y.kept (5 * 256 + (a.val * 256 + p.val) * 11 + c.val)) (fun _ _ _ => rfl) a k).trans ?_
  refine (slots_elt _).trans (congrArg elem (funext fun d => Eq.symm ?_))
  rw [weigh, if_neg (by omega), Nat.add_assoc, Nat.add_sub_cancel_left, flat_at]
theorem keptShare_holds : KeptShare := fun O w y i => ⟨fun _ => rfl, share_is_weigh O w y i⟩

theorem formTaken_congr {M : ℕ} (l n : ℕ) (S self v v') (st st' : Fin M → ℕ → Fq) (b got c f) (hc : c < n) (hf : f ∈ Deal.forms [l])
    (hv : self = some b → v c = v' c) (h : ∀ a, self = some b ∨ a = b → ∀ x ∈ Deal.formPlaces [l] n, st a x = st' a x) :
    Deal.formTaken [l] S self v st b got c f = Deal.formTaken [l] S self v' st' b got c f := by
  have own : Deal.place f.use c ∈ Deal.formPlaces [l] n :=
    mem_union_left _ (mem_image.2 ⟨(c, f), mem_product.2 ⟨mem_range.2 hc, List.mem_toFinset.2 hf⟩, rfl⟩)
  unfold Deal.formTaken
  split_ifs with c1 c2
  · have e (a) := h a (.inl c1) _ own
    cases f <;> simp only [Deal.Form.use] at e <;> simp only [Deal.formPoly, Deal.sharePoly, Deal.levelPoly, hv c1, e]
  · exact h b (.inr rfl) _ own
  · rw [h b (.inr rfl) _ (mem_union_right _ (mem_image_of_mem _ (mem_range.2 ?_)))]
    have := List.idxOf_lt_length_of_mem hf
    simp only [Deal.forms, List.map_cons, List.map_nil, List.length_cons, List.length_nil] at this
    simp only [Deal.formIndex, Deal.forms, List.map_cons, List.map_nil, List.length_singleton]
    omega
theorem takesForms_holds : TakesForms := by
  intro O w Ch Cs runs procs groups len p ω x y j V hj hx hV hv hs
  have v4 := w.valid.2.2.2
  rw [hx] at hv
  have form (a : Role p) (c f) (hc : c < dealtCount slots a) (hf : f ∈ Deal.forms [w.c.l]) :
      Deal.formTaken [w.c.l] (formSeedsOf a) a.helper (dealtValues slots ω x.run a) (fun b' => x.stream ω (.inr ()) 0 a (.inl b')) j
        ((x.got.getD 0 fun _ => []) a) c f = Deal.formTaken [w.c.l] (w.c.seeds (w.c.number a)) (w.c.helper (w.c.number a)) (w.values O)
        (fun b => y.stream O w (w.c.number a) b) j (y.got (w.c.number a)) c f := by
    have e : w.c.seeds (w.c.number a) = formSeedsOf a ∧ w.c.helper (w.c.number a) = a.helper := by
      rcases a with a | i
      · exact ⟨by rw [Committee.number, Committee.seeds, if_pos a.2]; rfl, (helper_iff ..).2 rfl⟩
      · exact ⟨by rw [Committee.number, Committee.seeds, if_neg (by omega), Nat.add_sub_cancel_left]; rfl,
          by rw [Committee.number, Committee.helper, dif_neg (by omega)]; rfl⟩
    have own (h : a.helper = some j) : a = .inl j := by rcases a with a | i <;> cases h; rfl
    rw [e.1, e.2, (hs a).1]
    exact formTaken_congr _ _ _ _ _ _ _ _ _ _ _ _ hc hf (fun h => by rw [own h] at hc ⊢; exact hv c hc) fun b h => (hs a).2 b (h.imp_left own)
  have holder (i : Fin w.c.N) : w.c.number (keyDealer (p := p) i) = w.c.holder i ∧ 3124 ≤ dealtCount slots (keyDealer (p := p) i) := by
    unfold keyDealer Committee.holder
    by_cases s : w.c.shared = true
    · rw [dif_pos ⟨s, lt_of_lt_of_eq i.2 (v4 s).2.1.symm⟩, if_pos s]
      exact ⟨rfl, by rw [dealtCount, if_pos s]; exact Nat.le_add_right ..⟩
    · rw [dif_neg fun h => s h.1, if_neg s]
      exact ⟨rfl, le_rfl⟩
  unfold Proc.forms Party.forms
  rw [hx]
  dsimp only
  rw [if_pos hV]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i e c
    exact (form _ _ _ (lt_of_lt_of_le (by have := e.2; have := c.2; show e.val * 11 + c.val < 3124; omega) (holder i).2) (by simp [Deal.forms])).trans
      (by rw [(holder i).1])
  · funext i e c
    exact (form _ _ _ (lt_of_lt_of_le (by have := e.2; have := c.2; show e.val * 11 + c.val < 3124; omega) (holder i).2) (by simp [Deal.forms])).trans
      (by rw [(holder i).1])
  · funext a e
    exact form (.inl a) _ _ (Nat.add_lt_add_left e.2 _) (by simp [Deal.forms])
  · funext a e
    exact form (.inl a) _ _ (Nat.add_lt_add_left e.2 _) (by simp [Deal.forms])
end Refine.GyreHelpedBatch.KeyJoin
