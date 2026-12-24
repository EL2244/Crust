import Graupel.Moves.Proof.MirrorTop
/-! # What each call keeps of the stores on hidden keys -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Falls Graupel.Proof
variable {E : Evaluator} {L : Line} {kem : Kem} {Z α : Type} {R : Z → Type}

namespace Vault
/-- The log, the corrupted machines and the marks grow, and each new hidden read of signing is under a key that was hidden. -/
structure Later (v v' : Vault L kem) : Prop where
  (log : v.log ⊆ v'.log) (fallen : v.fallen ⊆ v'.fallen) (inner : ∀ d b, v.inner d = some b → v'.inner d = some b)
  new : ∀ h k y, .used h k (.base y) true ∈ v'.log → .used h k (.base y) true ∈ v.log ∨ v.Hidden h
variable {v w u : Vault L kem}
theorem Later.refl (v : Vault L kem) : v.Later v := ⟨List.Subset.refl _, subset_rfl, fun _ _ => id, fun _ _ _ => .inl⟩
theorem Later.shown (a : v.Later w) {h} (n : ¬ v.Hidden h) : ¬ w.Hidden h :=
  fun q => n ⟨fun e => q.1 (a.fallen e), fun e => q.2 (a.fallen e)⟩
theorem Later.trans (a : v.Later w) (b : w.Later u) : v.Later u :=
  ⟨List.Subset.trans a.log b.log, a.fallen.trans b.fallen, fun d x e => b.inner d x (a.inner d x e),
    fun h k y e => (b.new h k y e).elim (a.new h k y) fun q => .inr (by_contra fun n => a.shown n q)⟩
theorem Later.note (a : v.Later w) {e} (n : ∀ h k y, e = .used h k (.base y) true → w.Hidden h) : v.Later (w.note e) :=
  a.trans ⟨List.subset_cons_self .., subset_rfl, fun _ _ => id, fun h k y m => (List.mem_cons.1 m).symm.imp_right fun q => n h k y q.symm⟩
theorem Later.ask (a : v.Later w) (m : Means L kem R) (k x) : Leaves (fun r => v.Later r.2) (w.ask m k x) :=
  leaves_map _ fun _ => a.note nofun
end Vault
theorem later_stores (F : Prims E L kem.CT) (m : Means L kem R) (x v) : Leaves (fun r => v.Later r.2) (stores F m x v) := by
  have same := Vault.Later.refl v
  cases x with
  | key s ek x =>
    refine Falls.Mirror.leaves_fmap (Mirror.Aid.leaves_host (I := v.Later) (fun y w a => ?_) _ v same) fun y a => ?_
    · rcases y with ⟨u, k, y⟩ | _ | _
      · simp only [supply, Vault.read]; split
        · split_ifs with c
          exacts [leaves_map _ fun _ => a, leaves_map _ fun _ => a.note fun _ _ _ e => by cases e; exact c,
            Falls.Mirror.leaves_fmap ((a.note (e := .used _ k y false) (by rintro _ _ _ ⟨⟩)).ask m k y) fun _ => id]
        · exact Falls.Mirror.leaves_fmap (a.ask m k y) fun _ => id
      exacts [a.note nofun, leaves_map _ fun _ => a]
    · cases x
      case link => simp only [Vault.after]; split <;> exact { a with }
      case keep => exact { a.note (e := .recorded _) nofun with }
      all_goals exact { a with }
  | ask k x => exact same.ask m k x
  | fall s share =>
    show v.Later _
    cases v.origin s
    · exact { same with fallen := Finset.subset_insert .. }
    · exact { same.note (e := .used (.hk s) _ (.coinKey ..) true) (by rintro _ _ _ ⟨⟩) with fallen := Finset.subset_insert .. }
  | join rid b =>
    refine { same with inner := fun d x e => ?_ }
    by_cases q : d = rid
    · simp [Vault.join, ← q, e]
    · simp [Vault.join, q, e]
  | pick => exact { same with }
namespace Mirror
variable {F : Prims E L kem.CT} {T : (z : Spot L kem.CT) → z.Ans} {O : (z : Oracles) → z.Ans}
/-- Each run that the ledger names has its mark. -/
def Joined (s : Shelf L kem) : Prop := ∀ rid, .joined rid ∈ s.2 → (s.1.inner rid).isSome
theorem shelf_later (x) (s : Shelf L kem) : s.1.Later (shelf F T x s).2.1 ∧ (Joined s → Joined (shelf F T x s).2) := by
  have all {β : Type} {q : β → Prop} {p : Prog (Spot L kem.CT) Spot.Ans β} (h : Leaves q p) : q (eval T p) := by
    induction p with
    | ret a => exact h
    | draw d k ih => exact ih _ (h _)
    | ask z k ih => exact ih _ (h _)
  have a := all (later_stores F (tabled call) x s.1)
  refine ⟨a, fun j rid m => ?_⟩
  simp only [shelf, ledger, List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false, or_false] at m
  rcases m with (m | m) | m
  · unfold noted at m
    split at m
    case h_6 => obtain rfl : rid = _ := by simpa using m
                simp [shelf, stores, Vault.join]
    all_goals simp at m
  · unfold warned at m
    split at m
    · rcases List.mem_append.1 m with m | m <;> split at m <;> simp at m
    · cases m
  · obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 (j rid m)
    exact Option.isSome_of_mem (a.inner rid b e)
theorem law_later (p : Over L kem α) : ∀ s : Shelf L kem, ∀ r ∈ (lawWith (fun y t => .pure (beneath F T O y t)) p s).support,
    s.1.Later r.2.1 ∧ (Joined s → Joined r.2) := by
  induction p with
  | ret a => intro s b u; obtain rfl := (PMF.mem_support_pure_iff ..).1 u; exact ⟨.refl _, id⟩
  | draw d k ih => intro s b u; obtain ⟨c, -, u⟩ := (PMF.mem_support_bind_iff ..).1 u; exact ih c s b u
  | ask z k ih =>
    intro s b u; obtain ⟨c, v, u⟩ := (PMF.mem_support_bind_iff ..).1 u
    obtain rfl := (PMF.mem_support_pure_iff ..).1 v
    rcases z with z | z
    exacts [⟨(shelf_later z s).1.trans (ih _ _ b u).1, (ih _ _ b u).2 ∘ (shelf_later z s).2⟩, ih _ _ b u]
/-- One move of the players. Only a corruption adds a corrupted machine to the log. -/
theorem left_later {x} {s : Left F} {y} (u : y ∈ (left F T O x s).support) : s.v.Later y.2.v ∧ (Joined (s.v, s.l) → Joined (y.2.v, y.2.l)) ∧
    ((∀ i, x ≠ .corrupt i) → ∀ j, y.2.g.log.Corrupt j → s.g.log.Corrupt j) := by
  obtain ⟨y, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
  refine ⟨(law_later _ _ y v).1, (law_later _ _ y v).2, fun n => After.Mirror.leaves_law
    (P := fun r : _ × Players F => ∀ j, r.2.log.Corrupt j → s.g.log.Corrupt j) ?_ _ y v⟩
  cases x <;> simp only [playing]
  · exact leaves_map _ fun _ _ => id
  · split_ifs
    exacts [leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ _ e => (List.mem_cons.1 e).resolve_left nofun, fun _ => id]
  · exact (n _ rfl).elim
  · exact fun _ => id
end Mirror
end Graupel.Reshare.Moves
