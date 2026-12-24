import MoulinMajority.Sealed.OnBytes.Moves.Fresh.Collide
import MoulinMajority.Sealed.OnBytes.Moves.RealKem.Proof.More
import MoulinMajority.Sealed.OnBytes.Moves.Main
import Moulin.Proof.Gauss.Four.Base
/-! # Programs that copy nothing and repeat no draw, on bytes and behind the relay -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Fresh
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions (types)
open Shared.Games Moulin.Proof
open scoped ENNReal
open RealKem (real)
variable {G : Setup} {α β : Type} {W : Wire G} {K : MoulinMajority.Kem} {T : Making.Site}

section Walk
variable {Q σ : Type} {R : Q → Type} (ok : Q → σ → Prop) (nx : Q → σ → σ)
/-- On each path each call passes the test ok on the state, which nx moves, and the end meets P. -/
def Walk : Prog Q R α → σ → (α → σ → Prop) → Prop
  | .ret a, s, P => P a s
  | .draw p k, s, P => ∀ b ∈ p.support, Walk (k b) s P
  | .ask x k, s, P => ok x s ∧ ∀ y, Walk (k y) (nx x s) P
variable {ok nx}
theorem Walk.bind {p : Prog Q R α} {f : α → Prog Q R β} {s P P'} (h : Walk ok nx p s P) (h' : ∀ a s, P a s → Walk ok nx (f a) s P') : Walk ok nx (p >>= f) s P' := by
  show Walk ok nx (p.bind f) s P'
  induction p generalizing s with
  | ret a => exact h' _ _ h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem Walk.quiet {Z : Type} {V : Z → Type} {p : Prog Z V α} {P} (h : Leaves P p) {r : (z : Z) → Prog Q R (V z)} {s} (hr : ∀ z, Walk ok nx (r z) s fun _ s' => s' = s) :
    Walk ok nx (p.via r) s fun a s' => P a ∧ s' = s := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact (hr x).bind fun y _ e => e ▸ ih y (h y)
theorem Walk.aside {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} : ∀ {s} U,
    Walk (Sum.elim ok fun _ _ => True) (Sum.elim nx fun _ => id) p s (fun _ _ => True) → Walk ok nx (Prod.fst <$> p.serve (Common.keeps ν) U) s fun _ _ => True := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun U h b m => ih b U (h b m)
  | ask x k ih =>
    intro s U h
    rcases x with x | z
    · exact ⟨h.1, fun y => ih y U (h.2 y)⟩
    · simp only [Prog.serve, Common.keeps]
      cases U z
      exacts [fun b _ => ih b _ (h.2 b), ih _ _ (h.2 _)]
end Walk
abbrev Used (G : Setup) := List (Party G × Source)
/-- An order copies nothing, hands over no input that is read, and repeats no draw. -/
def fair : Threshold.Move (real K W) → Used G → Prop
  | .step i _ o, L => (∀ p p', o = .inr (.copy p p') → p = p') ∧ (∀ p x, o ≠ .inr (.give p x)) ∧ ∀ s ∈ drawn o, (i, s) ∉ L
  | _, _ => True
def adds : Threshold.Move (real K W) → Used G → Used G | .step i _ o, L => (drawn o).map (i, ·) ++ L | _, L => L
theorem clean_serve (g) (p : Prog (Threshold.Move (real K W)) Threshold.Move.Reply α) : ∀ L n (c : Config (real K W)), Walk fair adds p L (fun _ _ => True) → Law.Calls RealKem.keyStart p n →
    let w := (RealKem.plain c).log; Fed w → Unhit w → (∀ i, ∀ s ∈ sources w i, (i, s) ∈ L) → (made w).length + n ≤ min G.maxKeys G.maxReshares →
    ∀ r ∈ (fixed g (p.serve (Model.static fun c => c.T - 1 : Model (real K W)).answer c)).support, Fed (RealKem.plain r.2).log ∧ Unhit (RealKem.plain r.2).log := by
  induction p with
  | ret a => exact fun _ _ c _ _ f o _ _ r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨f, o⟩
  | draw q k ih => exact fun L n c s v f o u l r m => let ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b L n c (s b mb) (v b mb) f o u l r m
  | ask x k ih =>
    intro L n c s v w f o u l r m
    obtain ⟨y, my, m⟩ := (PMF.mem_support_bind_iff ..).1 (Hop.fixed_bind .. ▸ m :)
    have moved : Leaves (fun y => y.2.log = c.log ∨ ∃ i run o z, x = .step i run o ∧ y.2.log = c.log.add (.step i run o z []))
        ((Model.static fun c => c.T - 1 : Model (real K W)).answer x c) := by
      cases x with
      | oracle z => exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => .inl rfl
      | corrupt i => rw [Model.answer, if_neg fun u => u.1]; exact .inl rfl
      | ideal b j => rw [Model.answer]; split_ifs; exacts [Rule.leaves_bind (Rule.leaves_true _) fun _ _ => .inl rfl, .inl rfl]
      | step i run o =>
        rw [Model.answer]; split_ifs
        swap; · exact .inl rfl
        refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Making.leaves_first (P := fun y : ((real K W).Out × List (Note (types G Unit))) × (real K W).State => y.1.2 = []) _ ?_ _)
          fun ⟨⟨⟨z, _⟩, _⟩, _⟩ e => ?_
        · exact leaves_via (Rule.leaves_bind (Rule.leaves_true _) fun _ _ => by exact rfl) _
        · cases e; exact .inr ⟨_, _, _, _, rfl, rfl⟩
    have up : L ⊆ adds x L := by cases x <;> first | exact List.subset_append_right .. | exact List.Subset.refl _
    rcases leaves_at moved y my with e | ⟨i, run, z, a, rfl, e⟩
    · have e : (RealKem.plain y.2).log = w := by simp only [w, RealKem.plain, e]
      exact ih _ _ _ y.2 (s.2 _) (v.2 _) (e ▸ f) (e ▸ o) (e ▸ fun i b mb => up (u i b mb)) (by rw [e]; omega) r m
    have e : (RealKem.plain y.2).log = w.add (.step i run z a []) := by simp only [w, RealKem.plain, e]; rfl
    have b (j) : sources (w.add (.step i run z a [])) j = (if i = j then drawn z else []) ++ sources w j := rfl
    have d : (made (w.add (.step i run z a []))).length = (RealKem.keyStart (K := K) (.step i run z)).toNat + (made w).length := by
      refine (List.length_append ..).trans (congrArg (· + _) ?_)
      rcases z with _ | ⟨_, t, _, _⟩ | _ | _ | _ <;> first | rfl | (cases t <;> rfl)
    have v₁ := v.1
    refine ih _ _ _ y.2 (s.2 _) (v.2 _) (e ▸ fun j k p x y n m => (List.mem_cons.1 m).elim (fun q => by cases q; exact s.1.2.1 _ _ rfl) (f _ _ _ _ _ _))
      (e ▸ ⟨fun j k p p' y n m => (List.mem_cons.1 m).elim (fun q => by cases q; exact s.1.1 _ _ rfl) (o.1 _ _ _ _ _ _), fun j => ?_, by rw [d]; omega⟩) (e ▸ fun j x mx => ?_) (by rw [e, d]; omega) r m
    · rw [b]; split_ifs with q
      · subst q
        exact List.nodup_append.2 ⟨by rcases z with _ | _ | _ | _ | _ <;> simp [drawn], o.2.1 _, fun x mx x' mx' v => s.1.2.2 x mx (u _ _ (v ▸ mx'))⟩
      · exact o.2.1 j
    · rw [b] at mx
      refine (List.mem_append.1 mx).elim (fun v => ?_) fun v => up (u j x v)
      split_ifs at v with q
      exacts [q ▸ List.mem_append_left _ (List.mem_map_of_mem v), nomatch v]
/-- For such a program a goal is reached within the budget and the caps, or by a break. -/
theorem within (hG : G.Ok) (p : α → Config (layered W) → Prog (Oracle G) (Oracle.Ans G) Prop) (P : α → Log (layered W) → Prop) {A : Threshold.Adversary (real K W) α} {S}
    (h : ∀ i, Walk fair adds (A i) [] fun _ _ => True) (c : ∀ i, Law.Calls RealKem.keyStart (A i) S) (l : S ≤ min G.maxKeys G.maxReshares) :
    RealKem.reach K W (fun a g => p a g >>= fun v => pure (v ∧ P a g.log ∧ Trusted g.log)) A ≤
      RealKem.reach K W (fun a g => p a g >>= fun v => pure (v ∧ P a g.log ∧ Budget g.log ∧ Capped g.log)) A + breaks K W A := by
  have := countable_oracle (G := G)
  have one : RealKem.reach K W (fun a g => p a g >>= fun v => pure (v ∧ P a g.log ∧ Trusted g.log)) A ≤ (Game.on (Oracle.law G) (RealKem.start'' K W) (Model.static fun c => c.T - 1 : Model (real K W)).answer
      fun a g => (fun b => @decide ((b ∧ P a (RealKem.plain g).log ∧ Trusted (RealKem.plain g).log ∧ Fed (RealKem.plain g).log ∧ Unhit (RealKem.plain g).log) ∨ RealKem.Twice K W g) (propDecidable _)) <$>
        p a (RealKem.plain g)).chance A := by
    rw [RealKem.reach_eq, chance_on, chance_on]
    have cut (a b : ℝ≥0∞) (u : a ≤ 1 * b + lazy (Oracle.law G) (pure false) (fun _ => none) true + 0) : a ≤ b := by
      simpa [show lazy (Oracle.law G) (pure false) (fun _ => none) = .pure false from rfl] using u
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (cut _ _ (lazy_le _ _ _ _ 1 0 fun g => ?_))
    rw [one_mul, add_zero, Hop.play, Hop.play, fixed_bind, fixed_bind, bind_true, bind_true]
    refine le_add_right (avg_le_avg fun y my => ?_)
    rw [fixed_bind, fixed_bind, bind_true, bind_true]
    refine avg_le_avg fun r mr => le_of_eq ?_
    rw [RealKem.start'', fixed_map] at my
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 my
    have none' {γ : Type} (f : Event (layered W) → List γ) (e : ∀ i, f (.corrupt i) = []) :
        (RealKem.plain (K := K) ⟨⟨z.1, G.corrupt.toList.map .corrupt⟩, z.2.1, z.2.2⟩).log.events.flatMap f = [] :=
      List.flatMap_eq_nil_iff.2 fun x m => by simp only [RealKem.plain, List.map_map] at m; obtain ⟨_, _, rfl⟩ := List.mem_map.1 m; exact e _
    have s₀ (i) : sources (RealKem.plain (K := K) ⟨⟨z.1, G.corrupt.toList.map .corrupt⟩, z.2.1, z.2.2⟩).log i = [] := none' _ fun _ => rfl
    have m₀ : made (RealKem.plain (K := K) ⟨⟨z.1, G.corrupt.toList.map .corrupt⟩, z.2.1, z.2.2⟩).log = [] := none' _ fun _ => rfl
    have e := clean_serve g _ [] S _ (h _) (c _) (fun _ _ _ _ _ _ v => by simp [RealKem.plain] at v)
      ⟨fun _ _ _ _ _ _ v => by simp [RealKem.plain] at v, fun i => s₀ i ▸ List.nodup_nil, m₀ ▸ Nat.zero_le _⟩ (fun i x v => nomatch s₀ i ▸ v) (by rw [m₀]; simpa using l) r mr
    simp only [eq_true e.1, eq_true e.2, and_true, bind_pure_comp, Functor.map_map]
    congr!
  refine one.trans ?_
  rw [RealKem.reach_eq, breaks]
  refine Shared.Gauss.Four.last_le _ (fun _ c => Steady (RealKem.plain c)) (fun g y m => RealKem.steady_start'.support g y m) (fun g x c s y m => (RealKem.steady_step' hG x s).support g y m)
    (fun g a c s => ?_) A
  by_cases f : Unhit (RealKem.plain c).log ∧ Broken (RealKem.plain c).log
  · exact le_add_left ((PMF.coe_le_one _ _).trans_eq (by rw [fixed_pure, @decide_eq_true _ (propDecidable _) f]; exact (PMF.pure_apply_self _).symm))
  refine le_add_right ?_
  simp only [← bind_pure_comp, fixed_bind, fixed_pure, PMF.bind_apply, pure_bind, LawfulMonad.bind_assoc]
  refine ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl (pure_mono fun v => v.imp_left fun v => ⟨v.1, v.2.1, ?_, not_not.1 fun u => f ⟨v.2.2.2.2, .inr u⟩, v.2.2.2.1, v.2.2.1⟩)
  refine budget_of hG (e := fun _ => 0) (fun ρ u => ?_) s fun t rid _ => (card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ u => f ⟨v.2.2.2.2, .inl ⟨j, rid, u⟩⟩)).le
  have := ((hG.2 ρ).2.2.resolve_left u.ne_empty).1
  unfold Setup.f; omega

/-! ## The relay -/
open Making
/-- The draw that a bid names. -/
def bidden : Command (types G Unit) ⊕ Making.Bid → List Source
  | .inr (.open _ task period seed joins) => [(period + 2 ^ 64 * ((((decodeParts task).getD []).getD 1 []).headD 0).val + 2 ^ 72 * joins.isSome.toNat, seed)] | _ => []
def fairBid : Threshold.Move (Making.onBytes T K G) → Used G → Prop
  | .step i _ x, L => (∀ p p', x ≠ .inr (.copy p p')) ∧ ∀ s ∈ bidden x, (i, s) ∉ L
  | _, _ => True
def addsBid : Threshold.Move (Making.onBytes T K G) → Used G → Used G | .step i _ x, L => (bidden x).map (i, ·) ++ L | _, L => L
/-- The order copies only where the bid does, hands over nothing that is read, and draws what the bid names. -/
def Carries (b : Making.Bid) (o : Order G) : Prop := (∀ p p', o = .copy p p' → p = p' ∨ b = .copy p p') ∧ (∀ p x, o ≠ .give p x) ∧ drawn (.inr o) ⊆ bidden (G := G) (.inr b)
theorem leaves_order (pk cx i l) (b : Making.Bid) : Leaves (Carries b) (order (G := G) pk cx i l b) := by
  have refused (p) : Carries b (Order.copy (G := G) p p) := ⟨fun _ _ e => by cases e; exact .inl rfl, nofun, List.nil_subset _⟩
  have either {c : Prop} [Decidable c] {o : Order G} {p} (u : Carries b o) : Carries b (if c then o else .copy p p) := by split_ifs; exacts [u, refused p]
  cases b with
  | copy => exact ⟨fun _ _ e => by cases e; exact .inr rfl, nofun, List.nil_subset _⟩
  | feed p y =>
    cases y with
    | sign => show Carries _ (ite _ _ _); split_ifs; exacts [refused p, ⟨nofun, nofun, List.nil_subset _⟩]
    | _ => exact ⟨nofun, nofun, List.nil_subset _⟩
  | file p =>
    refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ?_
    show Carries _ (ite _ _ _)
    exact either ⟨nofun, nofun, List.nil_subset _⟩
  | «open» p task period seed joins =>
    suffices ∀ key ρ ρ', Leaves (Carries (.open p task period seed joins)) (startOn pk i p ((decodeParts task).getD [])
      (period + 2 ^ 64 * ((((decodeParts task).getD []).getD 1 []).headD 0).val + 2 ^ 72 * joins.isSome.toNat, seed) key joins.isSome ρ ρ') from this _ _ _
    intro key ρ ρ'
    unfold startOn
    refine (apply_ite (Leaves _) ..).mpr ?_
    split_ifs
    swap; · exact refused p
    split
    · exact ⟨nofun, nofun, List.Subset.refl _⟩
    iterate 2
      refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ?_
      show Carries _ (ite _ _ _)
      exact either ⟨nofun, nofun, List.Subset.refl _⟩
    exact refused p
theorem relay_fair {A : Threshold.Adversary (Making.onBytes T K G) α} (h : ∀ i, Walk fairBid addsBid (A i) [] fun _ _ => True) (i) :
    Walk fair adds ((Making.relay T K G α).run A i) [] fun _ _ => True := by
  have calm (L : Used G) (z) : Walk (Sum.elim fair fun _ _ => True) (Sum.elim adds fun _ => id) (Making.asMove K z) L fun _ L' => L' = L := by
    cases z <;> exact ⟨trivial, fun _ => rfl⟩
  have all {γ : Type} (L : Used G) {n} {f : Fin n → Making.Relayed K G γ} (u : ∀ j, Walk (Sum.elim fair fun _ _ => True) (Sum.elim adds fun _ => id) (f j) L fun _ L' => L' = L) :
      Walk (Sum.elim fair fun _ _ => True) (Sum.elim adds fun _ => id) (each n f) L fun _ L' => L' = L := by
    induction n with
    | zero => exact rfl
    | succ n ih => refine (u 0).bind fun _ _ e => ?_; rw [e]; exact (ih fun j => u j.succ).bind fun _ _ e => by exact e
  have go (p : Prog (Threshold.Move (Making.onBytes T K G)) Threshold.Move.Reply α) : ∀ L L' s, Walk fairBid addsBid p L (fun _ _ => True) → L' ⊆ L →
      Walk (Sum.elim fair fun _ _ => True) (Sum.elim adds fun _ => id) (p.serve (Making.relay T K G α).host s) L' fun _ _ => True := by
    induction p with
    | ret a => exact fun _ _ _ _ _ => trivial
    | draw q k ih => exact fun L L' s u v b m => ih b L L' s (u b m) v
    | ask x k ih =>
      intro L L' s u v
      refine Walk.bind (P := fun _ L'' => L'' ⊆ addsBid x L) ?_ fun r L'' e => ih r.1 _ _ r.2 (u.2 _) e
      cases x with
      | oracle z => exact (Walk.quiet (Rule.leaves_true _) (calm L')).bind fun _ _ e => e.2 ▸ v
      | corrupt j => exact ⟨trivial, fun _ => v⟩
      | ideal c j => exact ⟨trivial, fun _ => v⟩
      | step j run x =>
        rcases x with c | b
        · exact ⟨⟨nofun, nofun, nofun⟩, fun _ => v⟩
        refine Walk.bind (Walk.bind (Walk.quiet (leaves_via (leaves_order _ _ j _ b) _) (calm L')) (P' := fun o L'' => ∃ o', o = .inr o' ∧ Carries b o' ∧ L'' = L') fun o _ e => ⟨o, rfl, e⟩) ?_
        rintro _ _ ⟨o, rfl, e, rfl⟩
        refine ⟨⟨fun p p' q => (e.1 p p' (Sum.inr.inj q)).resolve_right fun c => u.1.1 p p' (congrArg _ c), fun p x q => e.2.1 p x (Sum.inr.inj q), fun x m c => u.1.2 x (e.2.2 m) (v c)⟩,
          fun _ => List.append_subset.2 ⟨List.subset_append_of_subset_left _ (List.map_subset _ e.2.2), List.subset_append_of_subset_right _ v⟩⟩
  refine Walk.aside _ _ (Walk.bind (P := fun y L => L = []) ?_ fun y _ e => e ▸ (go _ _ _ _ (h _) (List.Subset.refl _)).bind fun _ _ _ => trivial)
  refine (all [] fun _ => by exact ⟨trivial, fun _ => rfl⟩).bind fun _ _ e => ?_
  rw [e]; exact (all [] fun _ => by exact calm _ _).bind fun _ _ e => by exact e
end MoulinMajority.Sealed.OnBytes.Moves.Fresh
