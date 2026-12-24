import Graupel.Proof.Resharing.KeyKeeps
import Graupel.Proof.Resharing.NumCosts
import Graupel.Proof.TwoSignCoreFlag
/-! # Graupel across resharing: the keys that each reduction to the PRF names -/
noncomputable section
namespace Graupel.Reshare.Keys
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Reshare.Out
open Graupel.Reshare.Solver (keysAt)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT Q Z κ α β σ : Type} {R : Q → Type} {V : Z → Type}

/-! ## Programs that name few keys -/
/-- The calls name keys of K alone, and each result meets P. -/
def Held (key : Q → Option κ) (K : Finset κ) : Prog Q R α → (α → Prop) → Prop
  | .ret a, P => P a
  | .draw p k, P => ∀ b ∈ p.support, Held key K (k b) P
  | .ask x k, P => (∀ n ∈ key x, n ∈ K) ∧ ∀ r, Held key K (k r) P
def Few (key : Q → Option κ) : Prog Q R α → Finset κ → ℕ → Prop
  | .ret _, _, _ => True
  | .draw p k, S, N => ∀ b ∈ p.support, Few key (k b) S N
  | .ask x k, S, N => #(S ∪ (key x).toFinset) ≤ N ∧ ∀ r, Few key (k r) (S ∪ (key x).toFinset) N
variable {key : Q → Option κ} {K S : Finset κ} {N : ℕ}
theorem Held.bind {p : Prog Q R α} {f : α → Prog Q R β} {P P'} (h : Held key K p P) (h' : ∀ a, P a → Held key K (f a) P') :
    Held key K (p >>= f) P' := by
  induction p with
  | ret a => exact h' a h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Held.map {p : Prog Q R α} {f : α → β} {P P'} (h : Held key K p P) (h' : ∀ a, P a → P' (f a)) : Held key K (f <$> p) P' :=
  h.bind h'
theorem held_ite {p q : Prog Q R α} {P} {c : Prop} [Decidable c] (h : c → Held key K p P) (h' : ¬ c → Held key K q P) :
    Held key K (if c then p else q) P := by split_ifs with u; exacts [h u, h' u]
theorem held_each {n : ℕ} {f : Fin n → Prog Q R α} {P : Fin n → α → Prop} (h : ∀ i, Held key K (f i) (P i)) :
    Held key K (each n f) fun v => ∀ i, P i (v i) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih => exact (h 0).bind fun _ a => (ih fun i => h i.succ).bind fun _ b => Fin.cases a b
theorem Few.mono {p : Prog Q R α} : ∀ {S K}, S ⊆ K → Few key p K N → Few key p S N := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun s h b m => ih b s (h b m)
  | ask x k ih => exact fun s h => ⟨(card_le_card (union_subset_union_left s)).trans h.1, fun r => ih r (union_subset_union_left s) (h.2 r)⟩
theorem Held.few {p : Prog Q R α} {f : α → Prog Q R β} {P} (h : Held key K p P) (l : #K ≤ N) (h' : ∀ a, P a → Few key (f a) K N) :
    Few key (p >>= f) K N := by
  induction p with
  | ret a => exact h' a h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih =>
    have e : K ∪ (key x).toFinset = K := union_eq_left.2 fun n m => h.1 n (Option.mem_toFinset.1 m)
    exact ⟨e.symm ▸ l, fun r => e.symm ▸ ih r (h.2 r)⟩
theorem few_aside (ν : (z : Z) → PMF (V z)) (name : Q → κ) (p : Prog (Q ⊕ Z) (Two R V) α) : ∀ T S,
    Few (Sum.elim (some ∘ name) fun _ => none) p S N → Solver.Names name (Prod.fst <$> p.serve (_root_.Common.keeps ν) T) S N := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw q k ih => exact fun T S h b m => ih b T S (h b m)
  | ask x k ih =>
    intro T S h
    rcases x with x | z
    · have e : S ∪ (some (name x)).toFinset = insert (name x) S := by ext; simp [or_comm]
      exact ⟨e ▸ h.1, fun r => ih r T _ (e ▸ h.2 r)⟩
    · have h' (r T') := ih r T' S ((union_empty S) ▸ h.2 r)
      show Solver.Names name (Prod.fst <$> (_root_.Common.keeps ν (.inr z) T >>= fun r => (k r.1).serve (_root_.Common.keeps ν) r.2)) S N
      cases e : T z <;> simp only [_root_.Common.keeps, e]
      exacts [fun b _ => h' b _, h' _ _]
/-- A host whose calls name keys that earlier calls made, where marked calls make few. -/
theorem few_serve {Q' : Type} {R' : Q' → Type} {h : (x : Q') → σ → Prog Q R (R' x × σ)} (Inv : σ → Finset κ → Prop) (Φ : σ → ℕ)
    {w w' : Q' → Bool} {a a' : ℕ} (step : ∀ x t K, Inv t K → Held key K (h x t) fun r =>
      ∃ K', K ⊆ K' ∧ Inv r.2 K' ∧ #K' + Φ r.2 ≤ #K + Φ t + a * (w x).toNat + a' * (w' x).toNat) (fin : α × σ → β) (p : Prog Q' R' α) :
    ∀ t K n n', Law.Calls w p n → Law.Calls w' p n' → Inv t K → #K + Φ t + a * n + a' * n' ≤ N →
      Few key (p.serve h t >>= fun r => pure (fin r)) K N := by
  induction p with
  | ret y => exact fun _ _ _ _ _ _ _ _ => trivial
  | draw q k ih => exact fun t K n n' u u' i l b m => ih b t K n n' (u b m) (u' b m) i l
  | ask x k ih =>
    intro t K n n' u u' i l
    refine (Proof.Text.then_assoc ..).symm ▸ (step x t K i).few (by omega) fun r ⟨K', s, i', l'⟩ =>
      .mono s (ih r.1 r.2 K' _ _ (u.2 r.1) (u'.2 r.1) i' ?_)
    have := Nat.mul_le_mul_left a u.1; have := Nat.mul_le_mul_left a' u'.1
    rw [Nat.mul_sub, Nat.mul_sub]; omega

/-! ## The stores -/
variable (level : ℕ) (C : Finset (Seat L))
/-- If the key is a name of this level, it is in K. -/
def Within (K : Finset (Name L CT)) (k : Hidden L CT) : Prop := ∀ n, k = .inr n → n.level = level → n ∈ K
structure Inside (K : Finset (Name L CT)) (g : Named L CT) : Prop where
  (hk : Within level K g.hk) (held : ∀ j, Within level K (g.held j)) (made : ∀ r k, Within level K (g.made r k))
  sent : ∀ r k, ∀ y ∈ g.sent r k, Within level K y.2.1
structure Known (v : Vault L CT) (K : Finset (Name L CT)) : Prop where
  (ring : ∀ s, Inside level K (v.ring s)) (caps : ∀ e ∈ v.caps, Within level K (.inr (.capsule e.2))) (fin : (filled C v).Finite)
variable {level C} {K K' : Finset (Name L CT)} {v v' : Vault L CT}
theorem Within.mono {k} (h : Within level K k) (s : K ⊆ K') : Within level K' k := fun n a b => s (h n a b)
theorem Inside.mono {g} (h : Inside level K g) (s : K ⊆ K') : Inside level K' g :=
  ⟨h.hk.mono s, fun j => (h.held j).mono s, fun r k => (h.made r k).mono s, fun r k y m => (h.sent r k y m).mono s⟩
theorem ring_update (h : Known level C v K) (sub : K ⊆ K') {s g} (new : Inside level K' g) (d) : Inside level K' (update v.ring s g d) := by
  by_cases e : d = s
  · rw [e, update_self]; exact new
  · rw [update_of_ne e]; exact (h.ring d).mono sub
theorem put_all {γ : Type} {P : γ → Prop} {f : ℕ → Number → γ} {r k y} (h : ∀ r k, P (f r k)) (n : P y) (r' k') : P (put f r k y r' k') := by
  unfold put
  by_cases a : r' = r
  · rw [a, update_self]
    by_cases b : k' = k
    · rwa [b, update_self]
    · rw [update_of_ne b]; exact h _ _
  · rw [update_of_ne a]; exact h _ _
/-- The names of this level among the keys. -/
def fresh (level : ℕ) {ι : Type} [Fintype ι] (f : ι → Hidden L CT) : Finset (Name L CT) :=
  (univ.biUnion fun i => (f i).getRight?.toFinset).filter (·.level = level)
theorem within_fresh {ι : Type} [Fintype ι] (f : ι → Hidden L CT) (i) : Within level (K ∪ fresh level f) (f i) := fun n a b =>
  mem_union_right _ (mem_filter.2 ⟨mem_biUnion.2 ⟨i, mem_univ _, by simp [a]⟩, b⟩)
theorem fresh_le {ι : Type} [Fintype ι] (f : ι → Hidden L CT) : #(fresh level f) ≤ Fintype.card ι :=
  (card_filter_le ..).trans ((card_biUnion_le_card_mul _ _ 1 fun i _ => by cases f i <;> simp).trans (by simp))
theorem fresh_sub {ι : Type} [Fintype ι] {f : ι → Hidden L CT} {T} (h : ∀ i n, f i = .inr n → n.level = level → n ∈ T) :
    fresh level f ⊆ T := fun n m => by
  obtain ⟨a, b⟩ := mem_filter.1 m
  obtain ⟨i, -, c⟩ := mem_biUnion.1 a
  exact h i n (by simpa using c) b
variable (F : Prims E L kem.CT) (level C)
abbrev nameOf : PrfAsk L CT ⊕ PrfAsk L CT → Option (Name L CT) := Sum.elim (some ∘ Prod.fst) fun _ => none
def asked : Use L CT (Two (PrfAsk.Ans (L := L) (CT := CT)) (PrfAsk.Ans (L := L) (CT := CT))) :=
  fun n _ x => if n.level = level then call (Sum.inl (n, x)) else call (Sum.inr (n, x))
def slots (v : Vault L CT) : ℕ := if level = 5 then (filled C v).ncard else 0
def perSend : ℕ := if level = 4 ∨ level = 5 then 1 else 0
def perKeep : ℕ := if level = 2 then 1 else if level = 6 then 128 else 0
theorem vault_names (k) (x) (v : Vault L kem.CT) (K) (h : Known level C v K) :
    Held nameOf K (vault F C level false (means k (asked level)) x v) fun r => ∃ K', K ⊆ K' ∧ Known level C r.2 K' ∧
      #K' + slots level C r.2 ≤ #K + slots level C v + perSend level * (sendFrom C x).toNat + perKeep level * (keepCall x).toNat := by
  have one {y o z} (w : Within level K y) : Held nameOf K (ev F (means k (asked level)).use y o z) fun _ => True := by
    cases y with
    | inl => trivial
    | inr n => exact held_ite (fun e => ⟨fun _ m => by cases m; exact w n rfl e, fun _ => trivial⟩) fun _ => ⟨nofun, fun _ => trivial⟩
  obtain ⟨s, x⟩ := x
  have g := h.ring s
  have coin (me) : Within level K (coinOf (v.ring s) s.2 me) := by unfold coinOf; split_ifs; exacts [g.held _, g.hk]
  have ref (y : Ref) : Within level K ((v.ring s).key y) := by cases y; exacts [g.held _, g.made _ _]
  have same {n m : ℕ} : ∃ K', K ⊆ K' ∧ Known level C v K' ∧ #K' + slots level C v ≤ #K + slots level C v + n + m :=
    ⟨K, subset_rfl, h, by omega⟩
  cases x
  case sign => rw [vault_sign]; exact (one (g.held _)).map fun _ _ => same
  case draw => rw [vault_draw]; exact (one (coin _)).map fun _ _ => same
  case point => rw [vault_point]; exact (one (g.made _ _)).map fun _ _ => same
  case tag => rw [vault_tag]; exact (one (ref _)).map fun _ _ => same.imp fun _ ⟨a, b, c⟩ => ⟨a, ⟨b.ring, b.caps, b.fin⟩, c⟩
  case test => rw [vault_test]; exact held_ite (fun _ => same) fun _ => (one (ref _)).map fun _ _ => same
  case send r me seed j tid dest =>
    rw [vault_send]
    refine Held.map (P := fun _ => True) (held_ite (fun _ _ _ => trivial) fun _ => (one (coin _)).map fun _ _ => trivial) fun y _ => ?_
    let f (_ : Unit) : Hidden L kem.CT := if s ∉ C ∧ dest ∉ C then .inr (.capsule y.1) else .inl y.2
    have sub : K ⊆ K ∪ fresh level f := subset_union_left
    have new (a : s ∉ C ∧ dest ∉ C) : Within level (K ∪ fresh level f) (.inr (.capsule y.1)) := by
      have := within_fresh (level := level) (K := K) f (); rwa [show f () = _ from if_pos a] at this
    have fill := filled_afterSend C v s r j (y.1, if 4 ≤ level ∧ s ∉ C ∧ dest ∉ C then .inr (.capsule y.1) else .inl y.2, dest)
      (.capsule me seed j tid)
    refine ⟨_, sub, ⟨ring_update h sub ⟨g.hk.mono sub, fun _ => (g.held _).mono sub, fun _ _ => (g.made _ _).mono sub,
      put_all (P := fun o : Option (Slot L kem.CT) => ∀ y ∈ o, Within level (K ∪ fresh level f) y.2.1) (g.mono sub).sent ?_⟩, fun e m => ?_, (h.fin.insert _).subset fill⟩, ?_⟩
    · rintro _ ⟨⟩; dsimp only; split_ifs with a; exacts [new a.2, nofun]
    · simp only [afterSend] at m
      split_ifs at m with a
      · exact (List.mem_cons.1 m).elim (fun z => z ▸ new a) fun z => (h.caps e z).mono sub
      · exact (h.caps e m).mono sub
    have few : #(fresh level f) ≤ if level = 4 ∧ s ∉ C then 1 else 0 := by
      split_ifs with a
      · exact fresh_le f
      · refine (card_le_card (fresh_sub (T := ∅) fun _ n e l => (a ?_).elim)).trans_eq rfl
        simp only [f] at e; split_ifs at e with b; cases e; exact ⟨l.symm, b.1⟩
    have more := (Set.ncard_le_ncard fill (h.fin.insert _)).trans (Set.ncard_insert_le ..)
    have less (c : s ∈ C) := Set.ncard_le_ncard (fun z m => (fill m).elim (fun e => (m.1 (e ▸ c)).elim) id) h.fin
    have := card_union_le K (fresh level f)
    dsimp only
    generalize afterSend C v s r j _ _ = v' at more less ⊢
    clear fill new
    by_cases c : s ∈ C
    · have := less c; simp only [slots, c, not_true, and_false, if_false] at *; split_ifs <;> omega
    · simp only [slots, perSend, sendFrom, c, not_false_iff, and_true, decide_true, Bool.toNat_true] at *; split_ifs at * <;> omega
  case link r me j tid got =>
    rw [vault_link]
    cases e : ((v.ring s).sent r j).filter fun _ => s ∉ C with
    | none => exact same
    | some y =>
      obtain ⟨e1, e2⟩ := Option.filter_eq_some_iff.1 e
      have mem : (s, r, j) ∈ filled C v := ⟨by simpa using e2, by simp [e1]⟩
      refine Held.map (P := fun key => ∀ n, key = .inr n → n.level = 5) (held_ite (fun _ => by rintro _ ⟨⟩; rfl) fun _ =>
        Held.bind (P := Within level K) (held_ite (fun a => h.caps _ a.2) fun _ => nofun) fun _ w =>
          (one (g.sent _ _ _ e1)).bind fun _ _ => (one w).bind fun _ _ => nofun) fun key five => ?_
      let f (_ : Unit) := key
      have sub : K ⊆ K ∪ fresh level f := subset_union_left
      have gone := filled_afterLink C v s r me j tid y.2.2 key
      refine ⟨_, sub, ⟨ring_update h sub ⟨g.hk.mono sub, fun _ => (g.held _).mono sub, put_all (g.mono sub).made (within_fresh f ()),
        put_all (P := fun o : Option (Slot L kem.CT) => ∀ y ∈ o, Within level (K ∪ fresh level f) y.2.1) (g.mono sub).sent nofun⟩, fun e m => (h.caps e m).mono sub,
        gone ▸ h.fin.diff⟩, ?_⟩
      have := card_union_le K (fresh level f)
      have pos := (Set.ncard_pos h.fin).2 ⟨_, mem⟩
      simp only [slots, gone, Set.ncard_diff_singleton_of_mem mem]
      split_ifs with a
      · have : #(fresh level f) ≤ 1 := fresh_le f
        omega
      · have : #(fresh level f) ≤ 0 := card_le_card (fresh_sub (T := ∅) fun _ n e l => (a (l.symm.trans (five n e))).elim)
        omega
  case keep r rid handle share n =>
    rw [vault_keep]
    refine Held.map (held_each (P := fun _ key => ∀ n, key = .inr n → n = .coin s handle ∨ n.level = 6) fun j => ?_) fun f new => ?_
    · refine held_ite (fun _ => held_ite (fun _ => by rintro _ ⟨⟩; exact .inl rfl) fun _ => (one g.hk).map fun _ _ => nofun) fun _ => ?_
      split
      · rintro _ ⟨⟩; exact .inr rfl
      · exact (one (g.made _ _)).map fun _ _ => nofun
    have sub : K ⊆ K ∪ fresh level f := subset_union_left
    have still : filled C (afterKeep v s rid f) = filled C v := Set.ext fun z => by
      simp only [filled, afterKeep, Set.mem_setOf_eq]
      by_cases e : z.1 = s
      · rw [e, update_self]
      · rw [update_of_ne e]
    refine ⟨_, sub, ⟨ring_update h sub ⟨g.hk.mono sub, within_fresh f, (g.mono sub).made, (g.mono sub).sent⟩,
      fun e m => (h.caps e m).mono sub, still ▸ h.fin⟩, ?_⟩
    have := card_union_le K (fresh level f)
    have few : #(fresh level f) ≤ perKeep level := by
      unfold perKeep; split_ifs with a b
      · exact card_le_card (fresh_sub (T := {.coin s handle}) fun j n e l => mem_singleton.2 ((new j n e).resolve_right (by omega)))
      · exact fresh_le f
      · exact card_le_card (fresh_sub (T := ∅) fun j n e l => ((new j n e).elim (c := False) (fun z => a (by rw [← l, z]; rfl)) fun z => b (l.symm.trans z)).elim)
    simp only [slots, still, keepCall, Bool.toNat_true]; omega
/-- The keys of the set-up. -/
def setUp : Finset (Name L CT) :=
  if level = 1 then univ.image (fun p : Party × Party => .dealt p.1 p.2) ∪ univ.image .hk else ∅
theorem known_start (g : Seat L → Ring kem) : Known level C (Vault.start C level g) (setUp level) := by
  have hk (s : Seat L) : Within level (setUp level) (.inr (.hk s) : Hidden L kem.CT) := by
    rintro _ ⟨⟩ e; rw [setUp, if_pos (show level = 1 from e.symm)]; simp
  refine ⟨fun s => ⟨?_, fun j => ?_, fun _ _ => nofun, fun _ _ => nofun⟩, nofun, ?_⟩
  · simp only [Vault.start]; split_ifs; exacts [nofun, hk s]
  · simp only [Vault.start]; split_ifs; exacts [nofun, by rintro _ ⟨⟩ e; rw [setUp, if_pos (show level = 1 from e.symm)]; simp, hk s]
  · exact Set.finite_empty.subset fun z m => by simp [filled, Vault.start] at m
attribute [local irreducible] rings Law.Calls Few Solver.Names
theorem keyRows : Solver.KeyRows := fun E L kem F C moment A level => by
  rw [Solver.run_prf]
  have sends := caller_sendFrom F C moment A; have keeps := caller_keeps F C moment A
  generalize caller F C moment A = B at sends keeps
  refine few_aside _ _ _ _ _ (.mono (empty_subset (setUp level)) ?_)
  have room : #(setUp (L := L) (CT := kem.CT) level) + 0 + perSend level * (255 * 2 ^ 32) + perKeep level * 2 ^ 32 ≤ keysAt L level := by
    unfold setUp perSend perKeep
    rcases level with _ | _ | _ | _ | _ | _ | _ | n
    case succ.zero =>
      have := (card_union_le (univ.image fun p : Party × Party => (.dealt p.1 p.2 : Name L kem.CT)) (univ.image .hk)).trans
        (add_le_add card_image_le card_image_le)
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at this
      show #(_ ∪ _) + 0 + 0 * _ + 0 * _ ≤ 2 ^ 14 + 128 * (L.last + 1)
      omega
    all_goals simp [keysAt]
  refine Held.few (P := fun y => ∃ k, y = (issued C k, k, .start C level k.2)) (Held.map (P := fun _ => True) ?_ fun k _ => ⟨k, rfl⟩)
    (by omega) ?_
  · unfold closed
    induction rings L kem with
    | ret => trivial
    | draw q f ih => exact fun b _ => ih b
    | ask e => exact e.elim
  rintro _ ⟨k, rfl⟩
  refine few_serve (a := perSend level) (a' := perKeep level) (fun t K => Known level C t.2 K) (fun t => slots level C t.2) (fun x t K i =>
    (vault_names level C F t.1 x t.2 K i).map (f := fun y => (y.1, t.1, y.2)) fun _ z => z) _ _ _ _ _ _ (sends _) (keeps _) (known_start level C _) (le_of_eq_of_le ?_ room)
  simp [slots, filled, Vault.start]
end Graupel.Reshare.Keys
