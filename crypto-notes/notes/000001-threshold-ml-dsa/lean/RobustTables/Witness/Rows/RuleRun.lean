import RobustTables.Witness.Rows.Rule
import RobustTables.Witness.Rows.SilentEnds

/-! # The rule along a run

In each run under the rule, all active parties have prepared all stock, and no item stands twice. So its lists take the oldest items. A batch with no event gives 35 attempts. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm Silent Rows
variable {p : Profile} {X : Firm p} {α β : Type} {P : α → Prop} {P' : β → Prop}

theorem Laid.apart (h : Laid X) (b : Name) : (X.attempts b).Nodup ∧ #(X.attempts b).toFinset = 36 := by
  have : (X.attempts b).Nodup := h.attempts b ▸ List.nodup_range' (step := 1)
  exact ⟨this, by rw [List.toFinset_card_of_nodup this, h.attempts, List.length_range']⟩

namespace Rows
/-- Each value with which the code ends meets `P`. -/
def Gives (P : α → Prop) (w : X.Work α) : Prop := Holds free (fun | .ok a => P a | .error _ => True) w.run
theorem Gives.bind {w : X.Work α} {f : α → X.Work β} (h : Gives P w) (hf : ∀ a, P a → Gives P' (f a)) : Gives P' (w >>= f) :=
  Holds.bind h fun | .ok a, ha => hf a ha | .error _, he => he
theorem Gives.seq (w : X.Work α) {f : α → X.Work β} (hf : ∀ a, Gives P' (f a)) : Gives P' (w >>= f) :=
  Gives.bind (P := fun _ => True) (Holds.any _ fun | .ok _ => trivial | .error _ => trivial) fun a _ => hf a
theorem Gives.does {x : X.Office α} (h : Holds free P x) : Gives P (does x) := Holds.map h
theorem Gives.mapM {f : Name → X.Work Stock} (h : ∀ a, Gives (·.attempt = a) (f a)) (l : List Name) : Gives (·.map (·.attempt) = l) (l.mapM f) := by
  induction l with
  | nil => rw [List.mapM_nil]; exact rfl
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun x hx => ih.bind fun y hy => congrArg₂ List.cons hx hy
/-- A batch with no event gives its attempts outside a set of `size` of them. -/
theorem prepare_gives (A : Mat) {b size : ℕ} (h : size ≤ #(X.attempts b).toFinset) : Gives (fun x => ∃ K ⊆ (X.attempts b).toFinset, #K = size ∧
    x.map (·.attempt) = (X.attempts b).filter (· ∉ K)) (prepare (X := X) A b size) := by
  unfold prepare
  refine .seq _ fun _ => .seq _ fun _ => .seq _ fun _ => .seq _ fun _ => (Gives.does (Holds.sample _)).bind fun K hK =>
    .seq _ fun _ => .seq _ fun _ => .seq _ fun _ => .seq _ fun _ => .seq _ fun _ => .seq _ fun _ => .seq _ fun _ => ?_
  rw [subsets, dif_pos (powersetCard_nonempty.2 h), PMF.mem_support_uniformOfFinset_iff, mem_powersetCard] at hK
  refine Holds.mono (Gives.mapM (fun a => .seq _ fun _ => Holds.pure rfl) _) fun | .ok x, e => ⟨K, hK.1, hK.2, e⟩ | .error _, _ => trivial

/-- The items with the names `l` are distinct, come from batches that have begun, and were prepared by all active parties. -/
def Served (X : Firm p) (B : Books p) (g : Name → Item) (l : List Name) : Prop :=
  l.Nodup ∧ ∀ n ∈ l, X.batch (g n) ∈ B.batches.map (·.1) ∧ B.active ⊆ X.makers (g n)
theorem Served.serving {B : Books p} {g l} (h : Served X B g l) : serving X B g l = l := by
  rw [Rows.serving, List.filter_eq_self.2 fun n hn => decide_eq_true (h.2 n hn).2, h.1.dedup]
theorem Served.less {B B' : Books p} {g l l'} (h : Served X B g l) (a : l'.Sublist l) (b : B'.active ⊆ B.active) (c : B.batches ⊆ B'.batches) :
    Served X B' g l' := ⟨h.1.sublist a, fun n hn => ⟨List.map_subset _ c (h.2 n (a.subset hn)).1, b.trans (h.2 n (a.subset hn)).2⟩⟩
theorem Served.more {B B' : Books p} {g l l' b} (h : Served X B g l) (a : B'.active = B.active) (c : B'.batches.map (·.1) = b :: B.batches.map (·.1))
    (new : b ∉ B.batches.map (·.1)) (all : B.active ⊆ X.crew b) (d : l'.Nodup) (e : ∀ n ∈ l', X.batch (g n) = b) : Served X B' g (l ++ l') := by
  refine ⟨h.1.append d fun n x y => new (e n y ▸ (h.2 n x).1), fun n hn => ?_⟩
  rw [a, c, makers]
  rcases List.mem_append.1 hn with x | y
  exacts [⟨List.mem_cons_of_mem _ (h.2 n x).1, (h.2 n x).2⟩, ⟨e n y ▸ List.mem_cons_self, e n y ▸ all⟩]
/-- All stock is served. -/
def Stocked (X : Firm p) (B : Books p) : Prop :=
  Served X B .attempt (B.attempts.map (·.attempt)) ∧ Served X B .kit B.kits ∧ Served X B .coin B.coins
theorem suffer_active (B : Books p) (e : Event p) : (B.suffer e).active ⊆ B.active := fun j hj => by
  simp only [Books.active, Books.suffer, mem_sdiff, mem_union, mem_univ, true_and] at hj ⊢
  tauto
theorem Stocked.afterList {B : Books p} (h : Stocked X B) (l r) : Stocked X (B.afterList l r) := by
  have a : (B.afterList l r).active ⊆ B.active := by
    cases r
    case event e _ => exact suffer_active { B with attempts := _, kits := _, coins := _, lists := _ } e
    all_goals exact Subset.rfl
  have c : B.batches ⊆ (B.afterList l r).batches := by cases r <;> exact List.Subset.refl _
  refine ⟨h.1.less ?_ a c, h.2.1.less ?_ a c, h.2.2.less ?_ a c⟩ <;> cases r <;>
    first | exact List.filter_sublist.map _ | exact List.filter_sublist

attribute [local irreducible] Holds in
theorem session_stocked {ε : ℝ} (h : Laid X) (ok : X.Ok ε) (key Q k msg) (n : ℕ) {B : Books p} (hB : Stocked X B) :
    Holds free (Stocked X) (session (X := X) key Q (rule X k msg) n B) := by
  induction n generalizing B with
  | zero => exact Holds.pure hB
  | succ n ih =>
    unfold session
    dsimp only
    split
    · next a =>
      split
      · next b size e =>
        rw [e] at a
        obtain ⟨-, rfl, all, -⟩ := rule_batches h msg B b size e
        replace all := (all ((ok.crews b).trans (card_le_card a.2.1))).ge
        have own {y} (hy : y ∈ X.items b) := ((ok.items b).2 y).1 hy
        refine (Holds.map (P' := Stocked X) (Holds.mono (prepare_gives _ (by rw [(h.apart b).2]; decide)) ?_)).bind
          fun _ => ih
        rintro (e | x) hx
        · have c : B.batches ⊆ (B.afterBatch X b (.error e)).batches := List.subset_cons_self ..
          exact ⟨hB.1.less (.refl _) (suffer_active B e) c, hB.2.1.less (.refl _) (suffer_active B e) c, hB.2.2.less (.refl _) (suffer_active B e) c⟩
        · obtain ⟨K, -, -, e⟩ := hx
          refine ⟨?_, hB.2.1.more rfl rfl a.1 all ?_ fun n hn => own ?_, hB.2.2.more rfl rfl a.1 all ?_ fun n hn => own ?_⟩
          · rw [show (B.afterBatch X b (.ok x)).attempts = B.attempts ++ x from rfl, List.map_append, e]
            refine hB.1.more rfl rfl a.1 all ((h.apart b).1.filter _) fun n hn => own ?_
            simpa [h.items, h.attempts] using (List.mem_filter.1 hn).1
          all_goals first | simpa [h.items, List.filterMap_map, comp_def] using hn | simp [h.items, List.filterMap_map, List.nodup_range']
      · exact (Holds.map (P' := Stocked X) (Holds.any _ fun r => hB.afterList _ r)).bind fun _ => ih
      · exact (Holds.pure hB).bind fun _ => ih
    · exact (Holds.pure hB).bind fun _ => ih
end Rows

/-- **A batch that audits one attempt and ends with no event gives 35 distinct attempts of its own,** whatever the orders are answered with. These are the premises of
`rule_lists`. -/
theorem batch_gives (h : Laid X) (A : Mat) (b : Name) (g : (z : Bytes ⊕ X.Order) → Two (fun _ => Out) Order.Reply z) :
    ∀ x, .ok x ∈ (fixed g (prepare (X := X) A b 1).run).support → (x.map (·.attempt)).Nodup ∧ (∀ y ∈ x, y.attempt ∈ X.attempts b) ∧ x.length = 35 := by
  have c := (h.apart b).2
  intro x hx
  obtain ⟨K, sub, one, e⟩ := Holds.fixed g (prepare_gives A (size := 1) (by omega)) _ hx
  have d : (x.map (·.attempt)).Nodup := e ▸ (h.apart b).1.filter _
  refine ⟨d, fun y hy => (List.mem_filter.1 (e ▸ List.mem_map_of_mem hy)).1, ?_⟩
  rw [← List.length_map (·.attempt), ← List.toFinset_card_of_nodup d, e, List.toFinset_filter, show ({a ∈ _ | decide (a ∉ K) = true} : Finset ℕ) =
    (X.attempts b).toFinset \ K by ext; simp, card_sdiff_of_subset sub, c, one]
/-- **The lists of the rule take the oldest items.** At each end of each run under the rule, no item in stock is passed over. -/
theorem rule_oldest {ε : ℝ} (h : Laid X) (ok : X.Ok ε) (C C' : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (H : Bytes → Out) (ν : Shares → PMF Pair) (key : Key)
    (k : ℕ) (msg : Books p → Bytes) (n : ℕ) : ∀ r ∈ (ends C Z C' Q H ν key (rule X k msg) n).support, let B := r.1.1
      serving X B .attempt (B.attempts.map (·.attempt)) = B.attempts.map (·.attempt) ∧ serving X B .kit B.kits = B.kits ∧ serving X B .coin B.coins = B.coins := by
  have start : Stocked X {} := ⟨⟨List.nodup_nil, nofun⟩, ⟨List.nodup_nil, nofun⟩, List.nodup_nil, nofun⟩
  have office : Holds free (Stocked X) (coordinator X Q (rule X k msg) n) :=
    Holds.seq _ fun | Option.none => Holds.pure start | Option.some _ => session_stocked h ok _ _ _ _ _ start
  have both : Holds free (fun r => Stocked X r.1) (together C Z Q (rule X k msg) n) := Holds.served _ office _
  have run : Holds free (fun r => Stocked X r.1.1) (played C C' Q key (together C Z Q (rule X k msg) n)) := Holds.served _ both _
  intro r hr
  have : Stocked X r.1.1 := by
    refine Holds.fixed (P := fun r : (Books p × X.Net Z.σ) × X.State × (Name → p.Party → Sent) => Stocked X r.1.1) _
      (Holds.aside _ (Holds.aside _ (Holds.aside _ (run.bind fun r hr => Holds.seq _ fun _ => ?_)))) r hr
    exact hr
  exact ⟨this.1.serving, this.2.1.serving, this.2.2.serving⟩

end RobustTables.Witness
