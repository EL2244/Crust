import Gyre.Records.Proof.RareCode
import Common.Tools.OracleTable
/-! # A logic for code of the simulator in game 4: invariants, and the chance that a hashed key meets another value -/
noncomputable section
namespace Gyre.Records.Rare
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay closed_calls calls_bind0 calls_bindL calls_each0 calls_elim)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}

abbrev Table (p : Setup) (π : Primitives) := Tab (Z := Index p π) Index.Out
abbrev World (p : Setup) (π : Primitives) := Full p π × Table p π
/-- A run of the simulator's code on the random tables. -/
def den (c : Sim p π α) (u : World p π) : PMF (α × World p π) :=
  (lawWith (ro Index.law) (deep c u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
theorem den_pure (a : α) (u : World p π) : den (pure a) u = .pure (a, u) := by
  simp [den, deep, StateT.pure, pure, lawWith, Prog.serve, Functor.map, Prog.bind, PMF.pure_map]
theorem deep_bind (c : Sim p π α) (f : α → Sim p π β) (m : Full p π) :
    deep (c >>= f) m = deep c m >>= fun y => deep (f y.1) y.2 := by
  have e : (c >>= f) m.shadow = c m.shadow >>= fun r => f r.1 r.2 := rfl
  simp only [deep, e, serve_seq, map_bind, bind_map_left]
theorem den_bind (c : Sim p π α) (f : α → Sim p π β) (u : World p π) :
    den (c >>= f) u = (den c u).bind fun r => den (f r.1) r.2 := by
  simp only [den, deep_bind, lawWith_seq, PMF.map_bind, PMF.bind_map]; rfl
theorem den_get (f : Shadow p π → Sim p π β) (u : World p π) : den (get >>= f) u = den (f u.1.shadow) u := rfl
theorem den_modify (f : Shadow p π → Shadow p π) (u : World p π) :
    den (modify f : Sim p π Unit) u = .pure ((), { u.1 with shadow := f u.1.shadow }, u.2) := by
  simp [den, deep, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, lawWith, Prog.serve, Functor.map, Prog.bind,
    PMF.pure_map]
theorem den_draw (l : PMF β) (k : β → Sim p π α) (u : World p π) :
    den (fun s => Prog.draw l fun b => k b s) u = l.bind fun b => den (k b) u := by
  simp only [den, ← PMF.map_bind]; rfl
theorem den_hidden (x : In p π) (u : World p π) :
    den (hidden x) u = (ro Index.law (.inl (.inr x)) u.2).map fun r =>
      (r.1, { u.1 with loose := if x.isPad then x :: u.1.loose else u.1.loose }, r.2) := by
  simp only [den, deep, hidden, StateT.lift, bind_pure_comp, serve_map, serve_call, Functor.map_map, lawWith_map, lawWith_call,
    PMF.map_comp]; rfl
theorem den_pub (x : In p π) (u : World p π) :
    den (StateT.lift (call (R := Two (fun _ => List Fq) (Two In.Out In.Out)) (.inr (.inl x)))) u =
      (ro Index.law (.inl (.inl x)) u.2).map fun r => (r.1, { u.1 with loose := x :: u.1.loose }, r.2) := by
  simp only [den, deep, StateT.lift, bind_pure_comp, serve_map, serve_call, Functor.map_map, lawWith_map, lawWith_call,
    PMF.map_comp]; rfl
theorem den_ideal (mv : Reshare.Move p) (u : World p π) : ∀ r ∈ (den (ideal mv) u).support,
    r.2.1 = u.1 ∧ ∀ x, r.2.2 (.inl x) = u.2 (.inl x) := by
  intro r hr
  simp only [den, deep, ideal, StateT.lift, bind_pure_comp, serve_map, serve_call, Functor.map_map, lawWith_map,
    PMF.map_comp, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  cases mv
  case hash x | pad x =>
    rw [lawWith_map, lawWith_call, PMF.mem_support_map_iff] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    exact ⟨rfl, fun x => by simp [(mem_ro _ hw).1]⟩
  all_goals obtain rfl := mem_lawWith_pure.1 hy; exact ⟨rfl, fun _ => rfl⟩
/-- The log after a read. -/
def logged (s : Shadow p π) : (x : In p π) → x.Out → Shadow p π
  | .kappa k sid i l, y => { s with hashed := s.hashed ++ [(k, sid, i, l, y)] }
  | _, _ => s
theorem den_table (x : In p π) (u : World p π) : den (table x) u = (ro Index.law (.inl (.inl x)) u.2).map fun r =>
    (r.1, { u.1 with loose := x :: u.1.loose, shadow := logged u.1.shadow x r.1 }, r.2) := by
  rw [table, den_bind]
  refine (congrArg (PMF.bind · _) (den_pub x u)).trans ?_
  rw [PMF.bind_map, PMF.map]
  refine congrArg _ (funext fun r => ?_)
  cases x <;> simp only [comp_def, den_bind, den_pure, den_modify, PMF.pure_bind] <;> rfl

/-- Two keys have one hash at one address, or a named hash found its key late. -/
def Met (s : Shadow p π) : Prop := (∃ a ∈ s.hashed, ∃ b ∈ s.hashed, a.2 = b.2 ∧ a.1 ≠ b.1) ∨
  ∃ e ∈ s.entries, ∃ l ∉ p.C, ∃ w ∈ e.wires l, e.keys l = none ∧ ∃ k, (k, e.sid, e.i, l, w.kappa) ∈ s.hashed
def Entry.key (e : Entry p π) : Dealing p π := (e.sid, e.i, e.wires)
/-- The state is `t`, hashed keys are logged, private hashes lie at the addresses in `D`, and all named dealings lie in `U`. -/
structure Inv (t : State p π) (D : Set (Batch p π × Party p)) (U : Set (Dealing p π)) (u : World p π) : Prop where
  state : u.1.shadow.state = t
  logged : ∀ k sid i l y, u.2 (.inl (.inl (.kappa k sid i l))) = some y → (k, sid, i, l, y) ∈ u.1.shadow.hashed
  priv : ∀ k sid i l, u.2 (.inl (.inr (.kappa k sid i l))) ≠ none → (sid, i) ∈ D
  keys : ∀ e ∈ u.1.shadow.entries, Entry.key e ∈ U
  nodup : (u.1.shadow.entries.map Entry.key).Nodup
  loose : ∀ x ∈ u.1.loose, x.dealt ⊆ U
structure Ctx (p : Setup) (π : Primitives) where
  (t : State p π) (D : Set (Batch p π × Party p)) (U : Set (Dealing p π)) (L : ℕ) (δ : ℝ≥0∞)
  dealt : ∀ sid i, (t.dealer sid i).isSome → (sid, i) ∈ D
  small : ∀ S : Set Digest, S.encard ≤ L + U.encard → mean (unif Digest) (fun y => ind (y ∈ S)) ≤ δ
abbrev Ctx.Inv (X : Ctx p π) := Rare.Inv X.t X.D X.U
abbrev len (u : World p π) : ℕ := u.1.shadow.hashed.length
/-- The code keeps the invariant, hashes `n` keys at most, and each of them meets another value with chance `δ` at most. -/
structure Good (X : Ctx p π) (c : Sim p π α) (n : ℕ) (P : α → Prop := fun _ => True) : Prop where
  out : ∀ u, X.Inv u → len u + n ≤ X.L →
    (∀ r ∈ (den c u).support, X.Inv r.2 ∧ len r.2 ≤ len u + n ∧ r.2.1.clash = u.1.clash ∧ P r.1) ∧
    mean (den c u) (fun r => ind (Met r.2.1.shadow)) ≤ ind (Met u.1.shadow) + n * X.δ
namespace Good
variable {X : Ctx p π} {n a b : ℕ} {P : α → Prop} {P' : β → Prop}
theorem still {c : Sim p π α} (h : ∀ u, X.Inv u → ∀ r ∈ (den c u).support, X.Inv r.2 ∧ len r.2 = len u ∧
    r.2.1.clash = u.1.clash ∧ P r.1 ∧ (Met r.2.1.shadow → Met u.1.shadow)) : Good X c n P := ⟨fun u i _ =>
  ⟨fun r hr => ⟨(h u i r hr).1, by rw [(h u i r hr).2.1]; omega, (h u i r hr).2.2.1, (h u i r hr).2.2.2.1⟩,
    (mean_le _ fun r hr => ind_mono (h u i r hr).2.2.2.2).trans le_self_add⟩⟩
theorem pure' {x : α} (h : P x) : Good X (Pure.pure x) n P := still fun u i r hr => by
  rw [den_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨i, rfl, rfl, h, id⟩
theorem pure (x : α) (n) : Good X (Pure.pure x) n := pure' trivial
theorem mono {c : Sim p π α} (h : Good X c a P) (l : a ≤ b) : Good X c b P := ⟨fun u i e =>
  ⟨fun r hr => by have := (h.out u i (by omega)).1 r hr; exact ⟨this.1, by omega, this.2.2⟩,
    (h.out u i (by omega)).2.trans (by gcongr)⟩⟩
theorem bind {c : Sim p π α} {f : α → Sim p π β} (h : Good X c a P) (hf : ∀ x, P x → Good X (f x) b P') :
    Good X (c >>= f) (a + b) P' := ⟨fun u i e => by
  obtain ⟨h1, h2⟩ := h.out u i (by omega)
  have h3 (r) (hr : r ∈ (den c u).support) := (hf r.1 (h1 r hr).2.2.2).out r.2 (h1 r hr).1 (by have := (h1 r hr).2.1; omega)
  rw [den_bind]
  refine ⟨fun r hr => ?_, ?_⟩
  · obtain ⟨w, hw, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have := (h3 w hw).1 r hr; have h1 := h1 w hw
    exact ⟨this.1, by omega, this.2.2.1.trans h1.2.2.1, this.2.2.2⟩
  · rw [mean_bind]
    refine (mean_mono _ fun r hr => (h3 r hr).2).trans ?_
    rw [mean_add_const, Nat.cast_add, add_mul, ← add_assoc]; gcongr⟩
theorem bind0 {c : Sim p π α} {f : α → Sim p π β} (h : Good X c 0) (hf : ∀ x, Good X (f x) n P') : Good X (c >>= f) n P' :=
  (h.bind fun x _ => hf x).mono (by omega)
theorem bindL {c : Sim p π α} {f : α → Sim p π β} (h : Good X c n) (hf : ∀ x, Good X (f x) 0 P') : Good X (c >>= f) n P' :=
  h.bind fun x _ => hf x
theorem map {c : Sim p π α} {f : α → β} (h : Good X c n) : Good X (f <$> c) n := by
  rw [← bind_pure_comp]; exact h.bindL fun _ => pure ..
theorem each {m : ℕ} {f : Fin m → Sim p π α} (h : ∀ i, Good X (f i) 0) : Good X (Common.each m f) n := by
  induction m generalizing n with
  | zero => exact pure ..
  | succ m ih => exact bind0 (h 0) fun _ => bind0 (ih fun _ => h _) fun _ => pure ..
theorem get {f : Shadow p π → Sim p π β} (h : ∀ s, s.state = X.t → Good X (f s) n P') : Good X (MonadState.get >>= f) n P' :=
  ⟨fun u i e => (h _ i.state).out u i e⟩
theorem elim {c : Sim p π β} {f : α → Sim p π β} (x : Option α) (h : Good X c n) (hf : ∀ a, Good X (f a) n) :
    Good X (x.elim c f) n := by cases x; exact h; exact hf _
theorem draw {l : PMF β} {k : β → Sim p π α} (h : ∀ b, Good X (k b) n P) : Good X (fun s => Prog.draw l fun b => k b s) n P :=
  ⟨fun u i e => by
    rw [den_draw, mean_bind]
    refine ⟨fun r hr => ?_, mean_le _ fun b _ => ((h b).out u i e).2⟩
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ((h b).out u i e).1 r hr⟩
theorem sample (l : PMF α) : Good X (StateT.lift (Common.sample l)) n := draw (k := fun b => Pure.pure b) fun _ => pure ..
theorem book (b : Book p.N π) : Good X (modify fun s => { s with book := b }) n := still fun u i r hr => by
  rw [den_modify, PMF.mem_support_pure_iff] at hr; subst hr
  exact ⟨⟨i.state, i.logged, i.priv, i.keys, i.nodup, i.loose⟩, rfl, rfl, trivial, id⟩
theorem ideal (mv) : Good X (ideal mv) n := still fun u i r hr => by
  obtain ⟨e, e'⟩ := den_ideal mv u r hr
  exact ⟨⟨e ▸ i.state, by simpa only [e, e'] using i.logged, by simpa only [e'] using i.priv, e ▸ i.keys, e ▸ i.nodup,
    e ▸ i.loose⟩, by simp only [len, e], by rw [e], trivial, by rw [e]; exact id⟩
theorem hidden (x : In p π) (h : ∀ k sid i l, x = .kappa k sid i l → (sid, i) ∈ X.D)
    (hx : x.dealt ⊆ X.U := by exact Set.empty_subset _) : Good X (hidden x) n := still fun u i r hr => by
  rw [den_hidden, PMF.mem_support_map_iff] at hr
  obtain ⟨w, hw, rfl⟩ := hr
  refine ⟨⟨i.state, fun k s j l y e => i.logged k s j l y (by simpa [(mem_ro _ hw).1] using e), fun k s j l e => ?_, i.keys, i.nodup,
    fun y hy => ?_⟩, rfl, rfl, trivial, id⟩
  swap
  · dsimp only at hy; split_ifs at hy
    · exact (List.mem_cons.1 hy).elim (· ▸ hx) (i.loose y)
    · exact i.loose y hy
  by_cases c : x = .kappa k s j l
  · exact h _ _ _ _ c
  · exact i.priv k s j l (by simpa [(mem_ro _ hw).1, update_of_ne, Ne.symm c] using e)
theorem table_inv {x : In p π} (h : x.dealt ⊆ X.U) {u} (i : X.Inv u) {w} (hw : w ∈ (ro Index.law (.inl (.inl x)) u.2).support) :
    X.Inv ({ u.1 with loose := x :: u.1.loose, shadow := logged u.1.shadow x w.1 }, w.2) := by
  have s1 : (logged u.1.shadow x w.1).state = u.1.shadow.state := by cases x <;> rfl
  have s2 : (logged u.1.shadow x w.1).entries = u.1.shadow.entries := by cases x <;> rfl
  have s3 : u.1.shadow.hashed ⊆ (logged u.1.shadow x w.1).hashed := by cases x <;> simp [logged]
  refine ⟨s1.trans i.state, fun k s j l y e => ?_, fun k s j l e => i.priv k s j l (by simpa [(mem_ro _ hw).1] using e),
    by simpa only [s2] using i.keys, by simpa only [s2] using i.nodup, fun y hy => (List.mem_cons.1 hy).elim (· ▸ h) (i.loose y)⟩
  by_cases c : x = .kappa k s j l
  · subst c
    have : w.1 = y := by simpa [(mem_ro _ hw).1] using e
    simp [logged, this]
  · exact s3 (i.logged k s j l y (by simpa [(mem_ro _ hw).1, update_of_ne, Ne.symm c] using e))
theorem table0 {x : In p π} (h : x.dealt ⊆ X.U) (k : isK (.inr x) = false) : Good X (table x) n := still fun u i r hr => by
  rw [den_table, PMF.mem_support_map_iff] at hr
  obtain ⟨w, hw, rfl⟩ := hr
  have e : logged u.1.shadow x w.1 = u.1.shadow := by cases x <;> first | rfl | cases k
  exact ⟨table_inv h i hw, by simp only [len, e], rfl, trivial, by simp only [e]; exact id⟩
theorem table1 (k sid j l) : Good X (table (.kappa k sid j l)) 1 := ⟨fun u i e => by
  rw [den_table, mean_map]
  refine ⟨fun r hr => ?_, ?_⟩
  · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨table_inv (Set.empty_subset _) i hw, by simp [len, logged], rfl, trivial⟩
  have met (y : Digest) (h : Met (logged u.1.shadow (.kappa k sid j l) y)) : Met u.1.shadow ∨
      (k, sid, j, l, y) ∉ u.1.shadow.hashed ∧ y ∈ (fun a => a.2.2.2.2) '' {a | a ∈ u.1.shadow.hashed} ∪
        (fun d : Dealing p π => ((d.2.2 l).map (·.kappa)).getD 0) '' X.U := by
    by_cases old : (k, sid, j, l, y) ∈ u.1.shadow.hashed
    · have sub (a) (ha : a ∈ (logged u.1.shadow (.kappa k sid j l) y).hashed) : a ∈ u.1.shadow.hashed := by
        simp only [logged, List.mem_append, List.mem_singleton] at ha; exact ha.elim id (· ▸ old)
      exact .inl (h.imp (fun ⟨a, ha, b, hb, e⟩ => ⟨a, sub a ha, b, sub b hb, e⟩)
        fun ⟨e, he, l, hl, w, hw, e', k, hk⟩ => ⟨e, he, l, hl, w, hw, e', k, sub _ hk⟩)
    simp only [Met, logged, List.mem_append, List.mem_singleton] at h
    rcases h with ⟨a, ha | rfl, b, hb | rfl, e1, e2⟩ | ⟨e, he, l', hl, w, hw, e', k', hk | hk⟩
    · exact .inl (.inl ⟨a, ha, b, hb, e1, e2⟩)
    · exact .inr ⟨old, .inl ⟨a, ha, by simp [e1]⟩⟩
    · exact .inr ⟨old, .inl ⟨b, hb, by simp [← e1]⟩⟩
    · exact absurd rfl e2
    · exact .inl (.inr ⟨e, he, l', hl, w, hw, e', k', hk⟩)
    · simp only [Prod.mk.injEq] at hk
      obtain ⟨-, -, -, rfl, rfl⟩ := hk
      exact .inr ⟨old, .inr ⟨_, i.keys e he, by simp [Entry.key, Option.mem_def.1 hw]⟩⟩
  cases hT : u.2 (.inl (.inl (.kappa k sid j l))) with
  | some y =>
    rw [ro_some _ hT, mean_pure]
    exact (ind_mono fun h => (met y h).resolve_right fun h => h.1 (i.logged _ _ _ _ _ hT)).trans le_self_add
  | none =>
    rw [ro_none _ hT, mean_map, Nat.cast_one, one_mul]
    refine (mean_mono _ fun y _ => (ind_mono fun h => (met y h).imp_right And.right).trans (ind_or_le _ _)).trans ?_
    rw [mean_add, mean_const]
    refine add_le_add le_rfl (X.small _ ((Set.encard_union_le _ _).trans (add_le_add ((Set.encard_image_le _ _).trans ?_)
      (Set.encard_image_le _ _))))
    rw [show {a | a ∈ u.1.shadow.hashed} = ↑u.1.shadow.hashed.toFinset by ext; simp, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (List.toFinset_card_le _).trans (by simp only [len] at e; omega)⟩
theorem table {x : In p π} (h : x.dealt ⊆ X.U) : Good X (table x) (isK (.inr x)).toNat := by
  cases x <;> first | exact table1 .. | exact table0 h rfl
end Good
end Gyre.Records.Rare
