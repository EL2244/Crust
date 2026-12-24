import Graupel.Moves.Witness.LimitCca
/-! # The term on collisions for the raider after one move -/
noncomputable section
namespace Graupel.Reshare.Moves.Control.Paths
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.AfterKeygen (title)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {S : Source} {α : Type}

theorem mark_inj {a b : ℕ} (ha : a < 256) (hb : b < 256) (e : mark a = mark b) : a = b := by
  have := congrArg Fin.val (congrFun e 0)
  simp only [Fin.ofNat] at this; omega
theorem twins_none {l : List (Hashed E L)} (h : ∀ x ∈ l, ∀ y ∈ l, F.hash x = F.hash y → x = y) : twins F l = none :=
  List.find?_eq_none.2 fun x m e => by
    have := List.mem_product.1 (show (x.1, x.2) ∈ _ from m)
    exact (of_decide_eq_true e).1 (h _ this.1 _ this.2 (of_decide_eq_true e).2)

/-! ## The records -/
def nonzero : (x : PrfIn kem.CT) → ℕ → x.Ans → ℕ → Prop
  | .stored .. => fun m u m' => m' = m - 1 ∧ (0 < m → u ≠ 0)
  | _ => fun m _ m' => m' = m
def keySpot : Key × PrfIn kem.CT → Prop | (_, .stored ..) => True | _ => False
def zeroSpot : (z : Key × PrfIn kem.CT) → z.2.Ans → Prop | (_, .stored ..) => fun u => u = 0 | _ => fun _ => False
abbrev bottom (kem : Kem) := sparing Nothing keySpot (zeroSpot (kem := kem))
abbrev direct : Means L kem (Two Nothing fun z : Key × PrfIn kem.CT => z.2.Ans) :=
  means (fun k x => call (Sum.inr (k, x))) fun _ _ k x => call (Sum.inr (k, x))
theorem walk_table (k x m) : Walk (bottom kem) (call (Sum.inr (k, x))) m fun z => nonzero x m z.1 z.2 :=
  ⟨trivial, fun _ _ e => by cases x <;> first | exact (if_neg id).mp e | exact (if_pos trivial).mp e⟩
/-- The parties that stored a share, and the number of stored keys that may still be read. -/
def keeping : Rule (Door.Reply (L := L) (kem := kem)) (Finset Party × ℕ) :=
  ⟨fun | .key d _ (.keep _ _ _ _ N) => fun a => d.2 ∉ a.1 ∧ d.2.val < N ∧ 128 ≤ a.2 | _ => fun _ => True,
   fun | .key d _ (.keep ..) => fun a _ a' => a' = (insert d.2 a.1, a.2 - 128) | .ask .. => fun a _ a' => a' = (a.1, 0) | _ => fun a _ a' => a' = a⟩
variable (E) in
/-- Each record is named by the party that stored it. -/
def Kept (D : Finset Party) (l : List (Event L kem.CT)) : Prop :=
  (∀ x ∈ records (E := E) l, ∃ i ∈ D, kinds x = mark i.val) ∧ (records (E := E) l).Pairwise fun x y => kinds x ≠ kinds y
def Unread : Event L kem.CT → Prop | .recorded _ => False | _ => True
theorem Ext.records {v v' : Vault L kem} (h : Ext Unread v v') : records (E := E) v'.log = records v.log := by
  obtain ⟨l, rfl, a⟩ := h
  simp only [Moves.records, List.filterMap_append]
  rw [List.filterMap_eq_nil_iff.2 fun e m => by have := a e m; cases e <;> first | rfl | exact this.elim, List.nil_append]
def reading : Rule (Need.Ans (L := L) (CT := kem.CT)) ℕ := ⟨fun _ _ => True, fun | .prf _ _ x => nonzero x | _ => fun m _ m' => m' = m⟩
theorem walk_supply {β : Type} {p : Prog (Need L kem.CT) Need.Ans β} {m P d ek'} (v : Vault L kem) (h : Walk reading p m P) :
    Walk (bottom kem) (p.serve (supply direct d ek') v) m fun z => P (z.1.1, z.2) ∧ records (E := E) z.1.2.log = records v.log := by
  refine (Walk.serve' (Sim := fun m v' m' => m' = m ∧ records (E := E) v'.log = records v.log) ?_ h ⟨rfl, rfl⟩).mono fun z ⟨_, a, e, b⟩ => ⟨e ▸ a, b⟩
  rintro (⟨u, k, x⟩ | _ | _) m v' _ ⟨rfl, e⟩ -
  · exact (walk_read (M := direct) walk_table (fun _ _ => walk_table) (ok := Unread) v' d u k x _ (fun _ _ _ _ => trivial) (.inl trivial)).mono
      fun z a => ⟨z.2, a.1, rfl, a.2.records.trans e⟩
  all_goals exact ⟨_, rfl, rfl, e⟩
theorem walk_real {β : Type} {p : Prog (Door L kem) Door.Reply β} {a P} {v : Vault L kem} (h : Walk keeping p a P) (kept : Kept E a.1 v.log) :
    Walk (bottom kem) (p.serve (stores F direct) v) a.2 fun z => ∃ a', P (z.1.1, a') ∧ Kept E a'.1 z.1.2.log := by
  refine (Walk.serve' (Sim := fun a (v : Vault L kem) m => a.2 ≤ m ∧ Kept E a.1 v.log) ?_ h ⟨le_rfl, kept⟩).mono fun z ⟨a', u, v⟩ => ⟨a', u, v.2⟩
  have same {D} {l l' : List (Event L kem.CT)} (e : records (E := E) l' = records l) (k : Kept E D l) : Kept E D l' := by unfold Kept; rwa [e]
  rintro (⟨d, ek', x⟩ | ⟨k, x⟩ | ⟨d, _⟩ | _ | _) ⟨D, n⟩ v m ⟨room, kept⟩ pre
  · by_cases keep : ∃ ρ rid handle share N, x = .keep ρ rid handle share N
    · obtain ⟨ρ, rid, handle, share, N, rfl⟩ := keep
      obtain ⟨new, member, many⟩ := pre
      have store : Walk reading (store F d.2 (.keep ρ rid handle share N) (v.ring d)) m fun z => n - 128 ≤ z.2 ∧ ∀ j, j ≠ d.2 → z.1.2.held j ≠ 0 := by
        refine Walk.bind (walk_each (I := fun k m => k ≤ m) (G := fun j c => j ≠ d.2 → c ≠ 0) (m := n - 128) (fun j k m i => ?_) (by omega))
          fun z a => ⟨trivial, fun _ _ e => ⟨a.1.trans (Eq.ge e), fun j ne => by simpa [ne] using a.2 j ne⟩⟩
        exact walk_ite (fun e => ⟨by omega, fun ne => (ne e).elim⟩) fun _ => ⟨trivial, fun _ _ e => ⟨by have := e.1; omega, fun _ => e.2 (by omega)⟩⟩
      refine Walk.map ((walk_supply (E := E) v store).mono fun z ⟨⟨a, b⟩, e⟩ => ⟨_, rfl, a, ?_⟩)
      have name : kinds (E := E) (L := L) (.inr (.record share fun j => if j.val < N then some (if j = d.2 then 0 else z.1.1.2.held j) else none)) = mark d.2.val := by
        refine congrArg mark ((sum_congr (s₂ := {d.2}) (ext fun j => ?_) fun _ _ => rfl).trans (sum_singleton ..))
        by_cases c : j = d.2
        · simp [c, member]
        · simpa [c] using fun _ => b j c
      have old := same e kept
      refine ⟨fun x m => (List.mem_cons.1 m).elim (fun e => ⟨d.2, mem_insert_self .., e ▸ name⟩) fun m => (old.1 x m).imp fun _ u =>
        ⟨mem_insert_of_mem u.1, u.2⟩, List.Pairwise.cons (fun x m c => ?_) old.2⟩
      obtain ⟨i, m, u⟩ := old.1 x m
      exact new (Fin.ext (mark_inj (by omega) (by omega) (name.symm.trans (c.trans u))) ▸ m)
    have only : Only (fun n => ∀ u k a b c, n ≠ .prf u k (.stored a b c)) (store F d.2 x (v.ring d)) := by
      rcases x with _ | _ | _ | _ | _ | ⟨_ | _, _⟩ | ⟨_ | _, _⟩ | _
      case keep => exact (keep ⟨_, _, _, _, _, rfl⟩).elim
      case draw => obtain ⟨_, _, e⟩ := store_draw (F := F) d.2 _ _ _ _ (v.ring d); rw [e]; exact ⟨nofun, fun _ _ _ => trivial⟩
      case send => obtain ⟨_, _, e⟩ := store_coins (F := F) d.2 _ _ _ _ _ _ (v.ring d); rw [e]; exact ⟨nofun, fun _ _ _ => ⟨nofun, fun _ _ _ => trivial⟩⟩
      case link =>
        unfold store; dsimp only
        cases (v.ring d).sent _ _
        exacts [trivial, ⟨nofun, fun _ _ _ => ⟨nofun, fun _ _ _ => ⟨nofun, fun _ _ _ => trivial⟩⟩⟩]
      all_goals exact ⟨nofun, fun _ _ _ => trivial⟩
    refine Walk.map ((walk_supply (E := E) v (only.keeps (I := (· = m)) (fun n _ c e => ⟨trivial, fun _ _ u => Eq.trans ?_ e⟩) rfl)).mono fun z ⟨a, e⟩ => ?_)
    · rcases n with ⟨_, _, x⟩ | _ | _
      · cases x <;> first | exact u | exact (c _ _ _ _ _ rfl).elim
      all_goals exact u
    refine ⟨(D, n), ?_, room.trans (Eq.ge a), same (Eq.trans ?_ e) kept⟩
    · cases x <;> first | exact rfl | exact (keep ⟨_, _, _, _, _, rfl⟩).elim
    · cases x
      case keep => exact (keep ⟨_, _, _, _, _, rfl⟩).elim
      case link => unfold Vault.after; dsimp only; split <;> rfl
      all_goals rfl
  · exact (walk_asked (M := direct) walk_table (fun _ _ => walk_table) v k x m).mono fun z a => ⟨_, rfl, Nat.zero_le _, a.2 ▸ kept⟩
  · refine ⟨_, rfl, room, ?_⟩
    dsimp only; cases v.origin d <;> exact kept
  all_goals exact ⟨_, rfl, room, kept⟩

/-! ## The hashed inputs -/
variable (q : Request L) (y : Given L kem)
variable (F) in
abbrev names (c : L.Place) : Digest := F.hash (.inr (roster y.2 c))
variable (F) in
/-- The state holds the inputs that may have been hashed, beside the state of keeping. -/
def listing : Rule (Move.Reply (S := scheme F)) ((Hashed E L → Prop) × Finset Party × ℕ) := ⟨fun
    | .step i run x => fun a => run = runTo q.new ∧ ((∃ pk, x = order pk q) ∨ ∃ m, x = .inr (.inr m)) ∧
        ((∃ l, x = .inr (.inr (.lists l))) → i.2 ∉ a.2.1 ∧ i.2.val < L.n q.new ∧ 128 ≤ a.2.2)
    | .ideal .. => fun _ => False
    | _ => fun _ => True, fun
    | .step i _ x => fun a _ a' => a' = (fun z => a.1 z ∨ Needs y.1 q (names F y) x z ∨ z = .inr (roster y.2 q.old) ∨ z = .inr (roster y.2 q.new),
        if ∃ l, x = .inr (.inr (.lists l)) then (insert i.2 a.2.1, a.2.2 - 128) else a.2)
    | _ => fun a _ a' => a' = (a.1, a.2.1, 0)⟩
variable {q y}
theorem walk_traced (hash : F.hash = kinds) {test} {p : Player F α} {a P} {g : Players F} (h : Walk (listing F q y) p a P)
    (trace : ∀ z ∈ g.trace.hashed, a.1 z) (roll : g.roll.1 = y.2) (core : ∀ s, (g.core s).table = y.1 ∧ Named' q ((g.core s).runs (runTo q.new))) :
    Walk (keeping.beside Oracles.Ans) (p.serve (playing F test) g) a.2 fun z => ∃ a', P (z.1.1, a') ∧ ∀ x ∈ z.1.2.trace.hashed, a'.1 x := by
  refine (Walk.serve' (Sim := fun a (g : Players F) (b : Finset Party × ℕ) => (b.1 ⊆ a.2.1 ∧ a.2.2 ≤ b.2) ∧ (∀ z ∈ g.trace.hashed, a.1 z) ∧ g.roll.1 = y.2 ∧
    ∀ s, (g.core s).table = y.1 ∧ Named' q ((g.core s).runs (runTo q.new))) ?_ h ⟨⟨Subset.rfl, le_rfl⟩, trace, roll, core⟩).mono
    fun z ⟨a', u, v⟩ => ⟨a', u, v.2.1⟩
  have asks {β : Type} (p : Prog (Query kem.CT) Query.Ans β) (b) : Walk ((keeping (L := L)).beside Oracles.Ans) (p.via oracles) b fun z => z.2.1 = b.1 :=
    (only_via (c := fun x : Door L kem ⊕ Oracles => x.isRight ∨ ∃ k z, x = .inl (.ask k z)) (by rintro (_ | _); exacts [only_call (.inl rfl), only_call (.inr ⟨_, _, rfl⟩)]) p).keeps
      (I := fun a : Finset Party × ℕ => a.1 = b.1) (by
        rintro (_ | _) _ (c | ⟨_, _, c⟩) e <;> cases c
        exacts [⟨trivial, fun _ _ u => u ▸ e⟩, ⟨trivial, fun _ _ u => u ▸ e⟩]) rfl
  rintro (z | ⟨i, run, x⟩ | i | _) ⟨K, D, n⟩ g b ⟨⟨sub, room⟩, trace, roll, core⟩ pre
  · exact Walk.map ((via_call oracles z ▸ asks (call z) b).mono fun _ e => ⟨_, rfl, ⟨e ▸ sub, Nat.zero_le _⟩, trace, roll, core⟩)
  · obtain ⟨rfl, fine, keep⟩ := pre
    have less : b.1 ⊆ (if ∃ l, x = .inr (.inr (.lists l)) then (insert i.2 D, n - 128) else (D, n)).1 ∧
        (if ∃ l, x = .inr (.inr (.lists l)) then (insert i.2 D, n - 128) else (D, n)).2 ≤ b.2 := by
      split_ifs
      exacts [⟨sub.trans (subset_insert ..), (Nat.sub_le ..).trans room⟩, ⟨sub, room⟩]
    refine walk_ite (fun _ => walk_sample fun string => ?_) fun _ =>
      walk_pure ⟨_, rfl, by dsimp only; exact less, fun z m => .inl (trace z m), roll, core⟩
    let c := knowing F y.2 (g.core i)
    have code : Walk (hashing (Needs y.1 q (names F y) x) (∃ l, x = .inr (.inr (.lists l))) (L.n q.new)) (c.step (runTo q.new) x) false fun z =>
        z.1.2.table = y.1 ∧ Named' q (z.1.2.runs (runTo q.new)) := by
      rw [← (core i).1]
      rcases fine with ⟨pk, rfl⟩ | ⟨m, rfl⟩
      · exact order_hashing (c := c) (core i).2
      · exact Walk.map (f := Prod.map Sum.inr id) (advance_hashing (c := c) (m := m) (core i).2)
    let H (z : Hashed E L) := K z ∨ Needs y.1 q (names F y) x z ∨ z = .inr (roster y.2 q.old) ∨ z = .inr (roster y.2 q.new)
    rw [show (g.roll.after g.log.Corrupt (.inr (told x))).1 = y.2 from roll]
    refine Walk.bind (Walk.serve' (Sim := fun (kept : Bool) (l : Trace E L) (b' : Finset Party × ℕ) => (∀ z ∈ l.hashed, H z) ∧
      if kept then (∃ l, x = .inr (.inr (.lists l))) ∧ b'.1 ⊆ insert i.2 D ∧ n - 128 ≤ b'.2 else b'.1 ⊆ D ∧ n ≤ b'.2) ?_ (code.fed string)
      ⟨fun z m => (List.mem_append.1 m).elim (fun m => ?_) fun m => .inl (trace z m), sub, room⟩) ?_
    · rintro (z | z | k) kept l b' ⟨seen, now⟩ pre
      · exact ⟨trivial, fun _ _ e => ⟨kept, rfl, seen, e ▸ now⟩⟩
      · exact ⟨kept, ⟨congrFun hash z, rfl⟩, fun w m => (List.mem_cons.1 m).elim (fun e => .inr (.inl (e ▸ pre))) (seen w), now⟩
      refine Walk.map (Walk.mono (P := fun z => ∃ kept', (hashing (Needs y.1 q (names F y) x) (∃ l, x = .inr (.inr (.lists l))) (L.n q.new)).rel
        (.key k) kept z.1 kept' ∧ if kept' then (∃ l, x = .inr (.inr (.lists l))) ∧ z.2.1 ⊆ insert i.2 D ∧ n - 128 ≤ z.2.2 else z.2.1 ⊆ D ∧ n ≤ z.2.2)
        (walk_ite (fun _ => Walk.bind (P := fun z => z.2 = b') ?_ ?_) fun _ => ?_) fun z ⟨k', u, v⟩ => ⟨k', u, ?_, v⟩)
      · cases k <;> first | exact rfl | exact ⟨trivial, fun _ _ => id⟩
      · rintro ⟨_, _⟩ rfl
        cases k
        case keep =>
          obtain ⟨may, rfl, rfl⟩ := pre
          obtain ⟨a, b, c⟩ := keep may
          exact ⟨⟨fun m => a (now.1 m), b, c.trans now.2⟩, fun _ _ e => ⟨true, rfl, may, e ▸ insert_subset_insert _ now.1, e ▸ Nat.sub_le_sub_right now.2 _⟩⟩
        all_goals exact ⟨trivial, fun _ _ e => ⟨kept, rfl, e ▸ now⟩⟩
      · cases k
        case keep => obtain ⟨may, -, rfl⟩ := pre; exact ⟨true, rfl, may, now.1.trans (subset_insert ..), (Nat.sub_le ..).trans now.2⟩
        all_goals exact ⟨kept, rfl, now⟩
      · dsimp only; split <;> exact seen
    · obtain ⟨c, m', rfl⟩ := List.mem_map.1 m
      rcases fine with ⟨pk, rfl⟩ | ⟨_, rfl⟩
      · rw [told_order, mem_toList, mem_insert, mem_singleton] at m'
        exact .inr (.inr (m'.imp (fun e => by rw [e]) fun e => by rw [e]))
      · simp [told] at m'
    rintro z ⟨kept, u, seen, now⟩
    refine ⟨_, rfl, ?_, seen, roll, fun j => ?_⟩
    · cases kept
      · split_ifs
        exacts [⟨now.1.trans (subset_insert ..), (Nat.sub_le ..).trans now.2⟩, now]
      · rw [if_pos now.1]; exact now.2
    · by_cases e : j = i
      · subst e; simp only [update_self]; exact u
      · simp only [update_of_ne e]; exact core j
  · refine walk_ite (fun _ => ⟨trivial, ?_⟩) fun _ => ⟨_, rfl, ⟨sub, Nat.zero_le _⟩, trace, roll, core⟩
    rintro ring _ rfl
    exact Walk.map ((asks _ _).mono fun _ e => ⟨_, rfl, ⟨e ▸ sub, Nat.zero_le _⟩, trace, roll, core⟩)
  · cases pre
variable (F q y) in
/-- The eight inputs of an honest move, for the nonces, the bytes and the lists in p. -/
def inputs (p : (Number → Option Digest) × ByParty Digest × ByParty Values) : Fin 8 → Hashed E L :=
  ![title none y.1, .inr (roster y.2 q.old), .inr (roster y.2 q.new), .inr (q.task (names F y)), .inr (.run (mark 3) p.1), .inr (.view (mark 4) p.2.1),
    .inr (.handle (mark 5) p.2.2), .inr (.group y.1.toPublished (L.t q.new) (L.n q.new) (mark 6))]
theorem kinds_inputs (old : q.old = 0) (new : 0 < q.new) (p n) : kinds (inputs F q y p n) = mark n.val := by
  have a : ((q.old : ℕ) = 0) = True := by simp [old]
  have b : ((q.new : ℕ) = 0) = False := eq_false (Nat.ne_of_gt new)
  fin_cases n
  any_goals rfl
  · exact congrArg mark (if_pos (of_eq_true a))
  · exact congrArg mark (if_neg (of_eq_false b))
theorem listing_still {i run} {x : Input' L kem} {a o a'} (no : ∀ l, x ≠ .inr (.inr (.lists l))) (e : (listing F q y).rel (.step i run x) a o a') :
    a'.2 = a.2 := by
  simp only [listing] at e
  rw [e, if_neg fun ⟨l, e⟩ => no l e]
attribute [local irreducible] round Walk in
theorem raider_listed {name P₀ r P msg} : let q : Request L := ⟨0, name, P₀, r⟩
    Walk (listing F q y) (wary F y (moving F y 0 name ⟨P₀, r, fun _ => ∅⟩ (fun _ => none) >>= fun v => takes F (P.toList.map (r, ·)) v.2 >>= fun z =>
      signWith F y msg (∑ i ∈ P, lagrange P i • (z (r, i)).elim 0 (shareOf ·.1)))) ((· = title none y.1), ∅, 2 ^ 15) fun z =>
      ∃ p, ∀ x, z.2.1 x → ∃ n, x = inputs F q y p n := by
  intro q
  let I (T : _ → Prop) (K : Hashed E L → Prop) := ∀ p, T p → ∀ x, K x → ∃ n, x = inputs F q y p n
  have grow {T K} {x : Input' L kem} (h : I T K) (more : ∀ p, T p → ∀ z, Needs y.1 q (names F y) x z → ∃ n, z = inputs F q y p n) :
      I T fun z => K z ∨ Needs y.1 q (names F y) x z ∨ z = .inr (roster y.2 q.old) ∨ z = .inr (roster y.2 q.new) := fun p t z u =>
    u.elim (h p t z) fun u => u.elim (more p t z) fun u => u.elim (⟨1, ·⟩) (⟨2, ·⟩)
  have go {x : Number → Input' L kem} {M : Number → Prop} [DecidablePred M] {T} {a : _ × Finset Party × ℕ} (fine : ∀ k, (∃ pk, x k = order pk q) ∨ ∃ m, x k = .inr (.inr m))
      (no : ∀ k l, x k ≠ .inr (.inr (.lists l))) (more : ∀ k p, T p → ∀ z, Needs y.1 q (names F y) (x k) z → ∃ n, z = inputs F q y p n)
      (i : I T a.1 ∧ a.2 = (∅, 2 ^ 15)) :=
    walk_plain (u := listing F q y) (ek := y.2) (q := q) (run := runTo r) (x := x) (P := M) (I := fun _ a => I T a.1 ∧ a.2 = (∅, 2 ^ 15)) (w := 0) (n := 0)
      (G := fun _ => True) trivial (fun _ _ _ _ => id) (fun k n a _ i => Walk.map (walk_call ⟨rfl, fine k, fun ⟨l, e⟩ => (no k l e).elim⟩
        fun _ a' e => ⟨⟨(congrArg (I T ·.1) e).mpr (grow i.1 (more k)), (listing_still (no k) e).trans i.2⟩, trivial⟩)) i
  refine Walk.wary (P := fun a : (Hashed E L → Prop) × _ => ∃ p, ∀ x, a.1 x → ∃ n, x = inputs F q y p n) ?_
  refine Walk.bind (P := fun v => ∃ p, I (· = p) v.2.1) ?_ fun v ⟨p, i⟩ => Walk.bind (walk_takes (I := fun _ a => I (· = p) a.1)
    (fun _ _ _ i => walk_call trivial fun _ _ e => e ▸ i) _ _ i) fun _ i =>
    (walk_signs (I := fun a => I (· = p) a.1) (fun _ _ i => walk_call trivial fun _ _ e => e ▸ i) _ _ _ i).mono fun _ i => ⟨p, i p rfl⟩
  unfold moving
  simp only [toList_empty, takes, pure_bind]
  refine (go (T := fun _ => True) (fun _ => .inl ⟨_, rfl⟩) (by exact nofun) (fun _ _ _ _ e => ⟨3, e⟩) ⟨fun _ _ _ e => ⟨0, e⟩, rfl⟩).bind ?_
  rintro ⟨⟨v, _⟩, _⟩ ⟨i, rfl, -⟩
  dsimp only
  generalize (fun k => Reshare.Control.nonceIn (v k)) = u
  refine (go (T := (·.1 = u)) (fun _ => .inr ⟨_, rfl⟩) (by exact nofun) (fun _ _ t _ e => ⟨4, by subst t; exact e⟩) ⟨fun p _ => i.1 p trivial, i.2⟩).bind ?_
  rintro ⟨⟨_, _⟩, _⟩ ⟨i, rfl, -⟩
  refine (go (fun _ => .inr ⟨_, rfl⟩) (by exact nofun) (fun _ _ _ _ => False.elim) i).bind ?_
  rintro ⟨⟨_, _⟩, _⟩ ⟨i, rfl, -⟩
  refine (go (fun _ => .inr ⟨_, rfl⟩) (by exact nofun) (fun _ _ _ _ => False.elim) i).bind ?_
  rintro ⟨⟨v, _⟩, _⟩ ⟨i, rfl, -⟩
  dsimp only
  generalize (fun i => Reshare.Control.bytesIn (v (newNo i))) = b
  refine (go (T := fun p => p.1 = u ∧ p.2.1 = b) (fun _ => .inr ⟨_, rfl⟩) (by exact nofun) (fun _ _ t _ e => ⟨5, by obtain ⟨-, rfl⟩ := t; exact e⟩) ⟨fun p t => i.1 p t.1, i.2⟩).bind ?_
  rintro ⟨⟨_, _⟩, _⟩ ⟨i, rfl, -⟩
  refine (go (fun _ => .inr ⟨_, rfl⟩) (by exact nofun) (fun _ _ _ _ => False.elim) i).bind ?_
  rintro ⟨⟨v, _⟩, a⟩ ⟨i, rfl, -⟩
  dsimp only
  generalize (fun i => Reshare.Control.listIn (v (newNo i))) = l
  refine (walk_round (G := fun _ _ => True) (I := fun ks a => ks.Nodup ∧ (∀ k ∈ ks, q.New k ∧ k.party ∉ a.2.1) ∧ 128 * ks.length ≤ a.2.2 ∧ I (· = (u, b, l)) a.1)
    (fun _ => trivial) (fun k ks a u => ?_) _ ⟨nodup_toList _, fun k m => ⟨(mem_filter.1 (mem_toList.1 m)).2, i.2 ▸ notMem_empty _⟩, ?_,
      fun p t => i.1 p (t ▸ ⟨rfl, rfl⟩)⟩).bind fun _ i => walk_pure ⟨_, i.1.2.2.2⟩
  · obtain ⟨nd, new, room, i⟩ := u
    rw [List.length_cons] at room
    refine Walk.map (walk_call ⟨rfl, .inr ⟨_, rfl⟩, fun _ => ⟨(new k (.head _)).2, (new k (.head _)).1.2, by omega⟩⟩ ?_)
    rintro _ _ rfl
    rw [if_pos ⟨_, rfl⟩]
    refine ⟨⟨nd.of_cons, fun j m => ⟨(new j (.tail _ m)).1, fun c => (mem_insert.1 c).elim (fun e => nd.notMem ?_) (new j (.tail _ m)).2⟩,
      Nat.le_sub_of_add_le (by omega), grow i fun _ t _ e => by subst t; exact e.elim (⟨6, ·⟩) (⟨7, ·⟩)⟩, trivial⟩
    rwa [← Reshare.Control.new_party (new k (.head _)).1.1, ← show j.party = k.party from e, Reshare.Control.new_party (new j (.tail _ m)).1.1]
  · have := (card_le_univ (univ.filter q.New)).trans_eq (Fintype.card_fin _)
    rw [i.2, length_toList]; omega
attribute [local irreducible] Walk moving takes signWith around wary in
theorem walk_twins (hash : F.hash = kinds) {c} {d : Change} (none' : d.handle = none) {P₀ r P msg} (later : 0 < r) (ek) :
    Walk keeping ((players F S (fun _ _ _ _ _ => True) (fun _ => true) (fun _ g => pure (twins F g.trace.hashed)) none).run
      (raider F S c d (calm P₀ r) P msg) ek) (∅, 2 ^ 15) fun z => z.1 = none := by
  rw [raider_calm]
  unfold players
  refine walk_around (J := fun y g a => y = (fill 0 g.κ.table, g.roll.1) ∧ a = (∅, 2 ^ 15)) (Walk.map ((walk_right (right_dealing _)).mono fun _ e => ⟨rfl, e⟩))
    (fun _ _ _ _ m => (notMem_empty _ m).elim) ?_
  rintro _ g _ ⟨rfl, rfl⟩
  refine Walk.map (walk_drawn fun b => Walk.map (walk_call trivial ?_))
  rintro _ _ rfl
  refine (walk_traced hash raider_listed (fun _ m => none' ▸ List.mem_singleton.1 m) rfl fun _ => ⟨rfl, by exact trivial⟩).mono
    fun z ⟨_, ⟨p, u⟩, v⟩ => ⟨rfl, walk_pure (twins_none fun x m x' m' e => ?_)⟩
  obtain ⟨n, rfl⟩ := u x (v x m); obtain ⟨n', rfl⟩ := u x' (v x' m')
  rw [hash, kinds_inputs rfl later, kinds_inputs rfl later] at e
  rw [Fin.ext (mark_inj (by omega) (by omega) e)]
set_option exponentiation.threshold 300 in
attribute [local irreducible] players raider rings in
theorem apart : Apart := fun E L kem F S c d P₀ r P msg hash none' later => by
  have map {Z α β : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} (f : α → β) (p : Prog (Empty ⊕ Z) (Two Nothing V) α) :
      f <$> aside ν p = (aside ν (f <$> p)).via call := by simp only [aside, serve_map, Functor.map_map, via_self]
  unfold advCollision collision odds toCollision
  rw [Hop.composes, Layer.run, map]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (b := ((2 ^ 15 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 256)) ?_ (le_of_eq ?_))
  · refine rare (mark := keySpot) (W := zeroSpot) ?_ call (Walk.map (Walk.bind (P := fun y : (_ × Vault L kem) × ℕ => y.2 = 2 ^ 15 ∧ y.1.2.log = []) (Walk.map ?_) ?_))
    · rintro ⟨k, x⟩ c
      cases x
      all_goals first | exact False.elim c | skip
      exact ((mean_ind_eq (unif Key) 0).trans (unif_key 0)).le
    · exact ((only_via (c := fun _ => False) (·.elim) _).keeps (I := (· = 2 ^ 15)) nofun rfl).mono fun _ e => ⟨e, rfl⟩
    rintro ⟨⟨ek, v⟩, _⟩ ⟨rfl, e⟩
    refine (walk_real (walk_twins hash none' later ek) (E := E) (v := v) (by rw [e]; exact ⟨nofun, .nil⟩)).bind fun z ⟨_, u, _, pairs⟩ => ?_
    have : twins F (records z.1.2.log) = none := twins_none fun x m x' m' e => by_contra fun ne =>
      haveI : Std.Symm fun x y : Hashed E L => kinds x ≠ kinds y := ⟨fun _ _ => Ne.symm⟩
      pairs.forall m m' ne (hash ▸ e)
    exact decide_eq_false fun ⟨_, m, _⟩ => by simp [show z.1.1 = none from u, this] at m
  · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, mul_one_div]
    norm_num
end Graupel.Reshare.Moves.Control.Paths
