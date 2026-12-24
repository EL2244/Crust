import GyreHelped.Links.Proof.Follow.FactsLocal
/-! # Views with the same inputs but for coins, and the last echo -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Polynomial GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {k : ℕ} {S α : Type}

/-- A plan that stands neither at a coin nor at a stop. -/
def Firm : Plan k S α → Prop | .coin .. | .stop => False | _ => True
theorem coin_of_after {c : Plan k S α} {r : Ext Fq} {V} (h : Firm (c.run (.coin r :: V))) : ∃ t f, c = .coin t f := by
  cases c <;> first | exact ⟨_, _, rfl⟩ | (simp [Plan.after, Firm] at h)
theorem not_coin {c : Plan k S α} {t f e V} (hc : c = .coin t f) (h : Firm (c.run (e :: V))) : ∃ r, e = .coin r := by
  subst hc; cases e <;> first | exact ⟨_, rfl⟩ | (simp [Plan.after, Firm] at h)
theorem hashed_cons' {e : Input k} (he : ∀ r, e ≠ .coin r) (V : List (Input k)) : Input.hashed (e :: V) = e :: Input.hashed V := by
  cases e <;> first | rfl | exact absurd rfl (he _)
theorem hashed_snoc (V : List (Input k)) (e : Input k) : Input.hashed (V ++ [e]) = Input.hashed V ++ Input.hashed [e] :=
  List.filter_append ..
/-- The coins in `U ++ V` after `U` are those of `cv`. -/
def Tossed (c : Plan k S α) (cv : List (Input k) → Tag → Ext Fq) (W : List (Input k)) : Prop :=
  ∀ V r, V ++ [.coin r] <+: W → ∃ t f, c.run V = .coin t f ∧ r = cv (Input.hashed V) t
theorem same_view (c : Plan k S α) (cv : List (Input k) → Tag → Ext Fq) : ∀ (V W U : List (Input k)), Tossed c cv (U ++ V) →
    Tossed c cv (U ++ W) → Input.hashed V = Input.hashed W → Firm ((c.run U).run V) → Firm ((c.run U).run W) → V = W
  | [], [], _, _, _, _, _, _ => rfl
  | [], e :: W, U, _, _, h, f, f' => by
    by_cases he : ∃ r, e = .coin r
    · obtain ⟨r, rfl⟩ := he
      obtain ⟨t, g, e⟩ := coin_of_after f'
      rw [e] at f; exact f.elim
    · rw [hashed_cons' (by simpa using he)] at h; cases h
  | e :: V, [], U, _, _, h, f, f' => by
    by_cases he : ∃ r, e = .coin r
    · obtain ⟨r, rfl⟩ := he
      obtain ⟨t, g, e⟩ := coin_of_after f
      rw [e] at f'; exact f'.elim
    · rw [hashed_cons' (by simpa using he)] at h; cases h
  | e :: V, e' :: W, U, t, t', h, f, f' => by
    have key : e = e' ∧ Input.hashed V = Input.hashed W := by
      by_cases he : ∃ r, e = .coin r
      · obtain ⟨r, rfl⟩ := he
        obtain ⟨_, _, hc⟩ := coin_of_after f
        obtain ⟨r', rfl⟩ := not_coin hc f'
        obtain ⟨a, _, h1, h2⟩ := t U r (by simp)
        obtain ⟨a', _, h1', h2'⟩ := t' U r' (by simp)
        rw [h1] at h1'
        obtain ⟨rfl, -⟩ := Plan.coin.inj h1'
        exact ⟨by rw [h2, h2'], h⟩
      · by_cases he' : ∃ r, e' = .coin r
        · obtain ⟨r, rfl⟩ := he'
          obtain ⟨_, _, hc⟩ := coin_of_after f'
          exact (he (not_coin hc f)).elim
        · rw [hashed_cons' (by simpa using he), hashed_cons' (by simpa using he')] at h
          exact List.cons.inj h
    obtain ⟨rfl, h2⟩ := key
    have r : c.run (U ++ [e]) = (c.run U).after e := by rw [Plan.run_append]; rfl
    exact congrArg _ (same_view c cv V W (U ++ [e]) (by simpa using t) (by simpa using t') h2 (r ▸ f) (r ▸ f'))
theorem Tossed.mono {c : Plan k S α} {cv W W'} (h : Tossed c cv W) (e : W' <+: W) : Tossed c cv W' := fun V r hV => h V r (hV.trans e)
theorem firm_map {S' β : Type} {f : S → S'} {g : α → β} {c : Plan k S α} (h : Firm c) : Firm (c.map f g) := by
  cases c <;> first | exact h | trivial

variable (E : Rho → Mat) (sl : Key.Slots L) (ω : Table p L)
/-- Key generation passes after five takes and two sealed lists. -/
theorem shape_end (x : Engine.Proc p 1) (V : List (Input 1)) :
    Shape 5 keyNeed (fun _ m => m.takes = 5 ∧ m.sealed = 2) (x.keyAt E sl ω V) (markOf V) := by
  refine Shape.run (c := x.keyPlan E sl ω V) ?_ V
  unfold Engine.Proc.keyPlan
  split
  · unfold Key.plan
    refine ⟨⟨Nat.zero_lt_one, by decide⟩,
      Shape.bind (shape_batch (Key.geo p.M p.h) _ _ _ _ _ _ 1 false 0 (by omega) (by simp [keyNeed]) fun o => ?_)⟩
    cases o with
    | none => trivial
    | some o =>
      unfold Key.rest Key.formPlan
      refine fun _ => ⟨rfl, by simp [keyNeed], fun δ ps => ?_⟩
      dsimp only
      split_ifs
      · intro pr
        dsimp only
        split_ifs
        · exact fun pt => Shape.bind (shape_batch (Key.geo p.M p.h) _ _ _ _ _ _ 3 true 2 (by omega) (by simp [keyNeed])
            fun _ => ⟨rfl, rfl⟩)
        · trivial
      · trivial
  · trivial
variable {E sl ω}
theorem last_counts {x : Engine.Proc p 1} {V o} (h : x.keyAt E sl ω V = .echo (.pass o) ∨ x.keyAt E sl ω V = .pass o) :
    takesIn V = 5 ∧ sealedIn V = 2 := by
  have s := shape_end E sl ω x V
  obtain ⟨h1, -, h3, -⟩ := markOf_spec V
  rcases h with h | h <;> rw [h] at s <;> exact ⟨h1 ▸ s.1, h3 ▸ s.2⟩
theorem sealed_prefix {V : List (Input k)} (h : 0 < sealedIn V) : ∃ U ps, U ++ [.sealed ps] <+: V := by
  induction V using List.reverseRecOn with
  | nil => simp [sealedIn] at h
  | append_singleton V i ih =>
    by_cases e : ∃ ps, i = .sealed ps
    · obtain ⟨ps, rfl⟩ := e; exact ⟨V, ps, List.prefix_rfl⟩
    · rw [sealedIn_snoc] at h
      obtain ⟨U, ps, hU⟩ := ih (by cases i <;> simp_all)
      exact ⟨U, ps, hU.trans (List.prefix_append _ _)⟩
theorem keyPlan_takes (x : Engine.Proc p 1) {V W : List (Input 1)} (h : takesIn V = takesIn W) :
    x.keyPlan E sl ω V = x.keyPlan E sl ω W := by
  unfold Engine.Proc.keyPlan Engine.Proc.forms Engine.Proc.held
  rw [h]
theorem last_echo (x : Engine.Proc p 1) (V W o) (h : x.keyAt E sl ω V = .echo (.pass o)) (hW : V <+: W) :
    W = V ∨ x.keyAt E sl ω W = .pass o ∨ x.keyAt E sl ω W = .stop := by
  obtain ⟨U, rfl⟩ := hW
  cases hp : x.party with
  | inr i => unfold Engine.Proc.keyAt Engine.Proc.keyPlan at h; rw [hp] at h; simp at h
  | inl j =>
    have sk := fun V => Luck.keyAt_skel E sl ω hp V
    have stop (e : ((Luck.keySkel p E sl).run V).run U = .stop) : x.keyAt E sl ω (V ++ U) = .stop :=
      Plan.map_eq_stop (by rw [sk, Plan.run_append, e])
    rw [← sk V, h] at stop
    match U with
    | [] => exact .inl (by simp)
    | [e] =>
      by_cases he : e = .echoed
      · subst he
        refine .inr (.inl ?_)
        unfold Engine.Proc.keyAt at h ⊢
        rw [keyPlan_takes x (W := V) (by simp [takesIn_snoc]), Plan.run_append, h]; rfl
      · exact .inr (.inr (stop (by cases e <;> first | rfl | exact absurd rfl he)))
    | e :: e' :: U => exact .inr (.inr (stop (by cases e <;> cases e' <;> simp [Plan.map, Plan.after])))
end GyreHelped.Links
