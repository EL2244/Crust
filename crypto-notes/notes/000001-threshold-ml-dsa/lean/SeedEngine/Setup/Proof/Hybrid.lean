import SeedEngine.Setup.Proof.HybridCore
/-! The keys in use are few, and the hybrid over them. -/
noncomputable section
namespace SeedEngine.Setup.Proof
open Finset Classical Common Common.Hop Setting
open Function hiding eval
open Common.Channels (wins)
open GyreHelped.Links (eachOf Nil)
open scoped ENNReal

/-! ## Properties of all paths -/
section Paths
variable {Q Q' α β ι : Type} {R : Q → Type} {R' : Q' → Type}
/-- Each call on each path meets `P`. -/
def Asks (P : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Asks P (k b)
  | .ask x k => P x ∧ ∀ r, Asks P (k r)
variable {P : Q → Prop}
theorem Asks.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Asks P p) (h' : ∀ a, Asks P (f a)) : Asks P (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Asks.map {p : Prog Q R α} (f : α → β) (h : Asks P p) : Asks P (f <$> p) := h.bind fun _ => trivial
theorem Asks.each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Asks P (f i)) : Asks P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem Asks.eachOf [Fintype ι] {f : ι → Prog Q R α} (h : ∀ i, Asks P (f i)) : Asks P (eachOf f) := (Asks.each fun _ => h _).map _
theorem Asks.ite {c : Prop} [Decidable c] {p p' : Prog Q R α} (h : c → Asks P p) (h' : Asks P p') : Asks P (if c then p else p') := by
  split_ifs with k; exacts [h k, h']
theorem Asks.via {P' : Q' → Prop} {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, P x → Asks P' (g x)) {p : Prog Q R α}
    (h : Asks P p) : Asks P' (p.via g) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact (hg x h.1).bind fun r => ih r (h.2 r)
theorem leaves_seq {E : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves E (f a)) : Leaves E (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_bind {E : α → Prop} {E' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Leaves E p)
    (h' : ∀ a, E a → Leaves E' (f a)) : Leaves E' (p >>= f) := by
  induction p with
  | ret a => exact h' a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_via {E : α → Prop} {p : Prog Q R α} (h : Leaves E p) (g : (x : Q) → Prog Q' R' (R x)) : Leaves E (p.via g) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_seq (g x) fun b => ih b (h b)

theorem handles_bind {H X : Type} {Y : X → Type} {n : ℕ} {W : Finset H} (hW : #W ≤ n) {E : α → Prop} {p : Many.Caller H Y α}
    {f : α → Many.Caller H Y β} (a : Asks (·.1 ∈ W) p) (l : Leaves E p) (hf : ∀ x, E x → ∀ S ⊆ W, Many.Handles n (f x) S)
    {S : Finset H} (hS : S ⊆ W) : Many.Handles n (p >>= f) S := by
  induction p generalizing S with
  | ret x => exact hf x l S hS
  | draw μ k ih => exact fun b => ih b (a b) (l b) hS
  | ask y k ih =>
    have : insert y.1 S ⊆ W := insert_subset a.1 hS
    exact ⟨(card_le_card this).trans hW, fun r => ih r (a.2 r) (l r) this⟩
end Paths

variable {G : Setting} {L O α : Type}

/-! ## The links of runs -/

/-- Party and links of a run that has links. -/
def linked : G.Run L → Option (G.H × (G.H → L))
  | .dealt r | .echoed r | .stored r | .failed r => some (r.party, r.links)
  | _ => none
/-- The links of all runs after a call. -/
def linkedAfter (c : G.Call L) (s : G.State L) : G.Id → Option (G.H × (G.H → L)) :=
  match c with
  | .inl (.deal m links) =>
    match s m with
    | .named i _ => update (fun n => linked (s n)) m (some (i, links))
    | _ => fun n => linked (s n)
  | _ => fun n => linked (s n)
theorem linkedAfter_keeps (c : G.Call L) (s : G.State L) {m p} (h : linked (s m) = some p) : linkedAfter c s m = some p := by
  unfold linkedAfter
  split
  · rename_i n _
    cases e : s n <;> dsimp only <;> first | exact h | rwa [update_of_ne fun k => by rw [k, e] at h; cases h]
  · exact h
theorem linked_update (s : G.State L) (m) (r : G.Run L) :
    (fun n => linked (update s m r n)) = update (fun n => linked (s n)) m (linked r) := comp_update linked s m r
theorem linked_same {s : G.State L} {m} {r : G.Run L} (h : linked r = linked (s m)) :
    (fun n => linked (update s m r n)) = fun n => linked (s n) := by rw [linked_update, h]; exact update_eq_self ..

theorem honest_leaves (c : G.Call L) (s : G.State L) :
    Leaves (fun r => (fun n => linked (r.2 n)) = linkedAfter c s) (honest c s) := by
  by_cases h : Acts s c
  swap
  · rw [honest_idle h]
    show _ = _
    unfold linkedAfter
    split
    · split
      · rename_i e; exact (h ⟨_, _, e⟩).elim
      · rfl
    · rfl
  rcases c with (⟨m, i, τ⟩ | ⟨m, salts⟩ | ⟨m, links⟩ | ⟨m, got⟩ | ⟨m, macs⟩) | (m | ⟨m, l, y⟩)
  · rw [honest_start h.1 h.2.1 h.2.2]; exact fun _ => linked_same (by rw [h.1]; rfl)
  · obtain ⟨i, τ, e⟩ := h
    simp only [honest, steps, e, if_true]; exact linked_same (by rw [e]; rfl)
  · obtain ⟨i, x, e⟩ := h
    simp only [honest, steps, e, linkedAfter]
    exact leaves_seq _ fun _ => leaves_seq _ fun _ => linked_update ..
  · obtain ⟨u, e⟩ := h
    simp only [honest, steps, e]
    exact leaves_seq _ fun _ => leaves_seq _ fun _ => linked_same (by rw [e]; rfl)
  · obtain ⟨u, e⟩ := h
    simp only [honest, steps, e]
    exact leaves_seq _ fun _ => linked_same (by rw [e]; split_ifs <;> rfl)
  · exact leaves_seq _ fun _ => rfl
  · exact leaves_seq _ fun _ => rfl

/-- The input is read under a link of a run toward another party. -/
def Under (t : G.Id → Option (G.H × (G.H → L))) (y : L × G.Plain) : Prop :=
  ∃ m i k l, t m = some (i, k) ∧ l ≠ i ∧ y.1 = k l ∧ y.2.2.1 = s(i, l)

theorem asks_ask {t : G.Id → Option (G.H × (G.H → L))} {r : G.Live L} {m l} (w) (h : t m = some (r.party, r.links))
    (ne : l ≠ r.party) : Asks (Under t) (r.ask l w) := ⟨⟨m, _, _, l, h, ne, rfl, rfl⟩, fun _ => trivial⟩

theorem honest_asks (ok : G.Ok) (c : G.Call L) (s : G.State L) : Asks (Under (linkedAfter c s)) (honest c s) := by
  by_cases h : Acts s c
  swap
  · rw [honest_idle h]; trivial
  rcases c with (⟨m, i, τ⟩ | ⟨m, salts⟩ | ⟨m, links⟩ | ⟨m, got⟩ | ⟨m, macs⟩) | (m | ⟨m, l, y⟩)
  · rw [honest_start h.1 h.2.1 h.2.2]; exact fun _ => trivial
  · obtain ⟨i, τ, e⟩ := h
    simp only [honest, steps, e]; trivial
  · obtain ⟨i, x, e⟩ := h
    simp only [honest, steps, e, linkedAfter]
    refine Asks.bind (.eachOf fun U => ?_) fun _ => Asks.bind (.eachOf fun v => .eachOf fun U => ?_) fun _ => trivial
    · refine .ite (fun d => asks_ask (m := m) _ (update_self ..) ?_) trivial
      have k := ((ok x.1 U).2 ⟨i, d.1⟩).2.2
      dsimp only
      split_ifs with q
      · exact fun z => k (q.symm.trans z.symm)
      · exact fun z => q z.symm
    · exact .ite (fun d => .map _ (asks_ask (m := m) _ (update_self ..) fun z => d.2.2.1 (z.trans d.1))) trivial
  · obtain ⟨u, e⟩ := h
    have k : linkedAfter (.inl (.echo m got)) s m = some (u.party, u.links) := linkedAfter_keeps _ _ (by rw [e]; rfl)
    simp only [honest, steps, e]
    refine Asks.bind (.eachOf fun U => ?_) fun _ => Asks.bind (.eachOf fun l => ?_) fun _ => trivial
    · exact .ite (fun d => .map _ (asks_ask _ k d.2.1.symm)) trivial
    · exact .ite (fun d => asks_ask _ k (ne_of_mem_erase d)) trivial
  · obtain ⟨u, e⟩ := h
    have k : linkedAfter (.inl (.finish m macs)) s m = some (u.party, u.links) := linkedAfter_keeps _ _ (by rw [e]; rfl)
    simp only [honest, steps, e]
    refine Asks.bind (.eachOf fun l => ?_) fun _ => trivial
    exact .ite (fun d => asks_ask _ k (ne_of_mem_erase d)) trivial
  · obtain ⟨u, e⟩ := h
    simp only [honest, looks, e]; trivial
  · obtain ⟨u, e, hl⟩ := h
    have k : linkedAfter (.inr (.read m l y)) s m = some (u.party, u.links) := linkedAfter_keeps _ _ (by rw [e]; rfl)
    simp only [honest, looks, e, if_pos hl]
    exact ⟨⟨m, _, _, l, k, ne_of_mem_erase hl, rfl, rfl⟩, fun _ => trivial⟩

/-! ## The keys in use -/

/-- The names of keys of honest pairs under the links of runs. -/
def inUse (t : G.Id → Option (G.H × (G.H → G.Link O))) : Finset (O × Sym2 G.H) :=
  (univ.biUnion fun p : G.Id × G.H => ((t p.1).map fun q => ((q.2 p.2).1, s(q.1, p.2))).toFinset).filter
    fun h => Quiet h.2 ∧ ¬ h.2.IsDiag
theorem mem_inUse {t : G.Id → Option (G.H × (G.H → G.Link O))} {h} :
    h ∈ inUse t ↔ (∃ m l i k, t m = some (i, k) ∧ h = ((k l).1, s(i, l))) ∧ Quiet h.2 ∧ ¬ h.2.IsDiag := by
  simp only [inUse, mem_filter, mem_biUnion, mem_univ, true_and, Option.mem_toFinset, Option.mem_def, Option.map_eq_some_iff,
    Prod.exists, eq_comm (a := h)]
theorem inUse_runs (t : G.Id → Option (G.H × (G.H → G.Link O))) : #(inUse t) ≤ Fintype.card G.Id * Fintype.card G.H := by
  refine (card_filter_le ..).trans (card_biUnion_le.trans ((sum_le_sum (g := fun _ => 1) fun p _ => ?_).trans (by simp)))
  cases t p.1 <;> simp
theorem inUse_pairs [Finite O] (t : G.Id → Option (G.H × (G.H → G.Link O))) : #(inUse t) ≤ Nat.card O * G.pairs := by
  have := Fintype.ofFinite O
  rw [Nat.card_eq_fintype_card, pairs, ← card_univ, ← card_product]
  exact card_le_card fun h k => mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, (mem_inUse.1 k).2⟩⟩

theorem handles_play (ok : G.Ok) {n : ℕ} (hn : ∀ t : G.Id → Option (G.H × (G.H → G.Link O)), #(inUse t) ≤ n)
    (A : Player G O α) (out : α × G.State (G.Link O) → Prop) (s : G.State (G.Link O)) {S}
    (hS : S ⊆ inUse fun m => linked (s m)) : Many.Handles n (out <$> (A.serve honest s).via hashed) S := by
  induction A generalizing s S with
  | ret a => trivial
  | draw μ k ih => exact fun b => ih b s hS
  | ask c k ih =>
    have e : out <$> ((Prog.ask c k).serve honest s).via hashed =
        (honest c s).via hashed >>= fun r => out <$> ((k r.1).serve honest r.2).via hashed := by
      rw [show (Prog.ask c k).serve honest s = honest c s >>= fun r => (k r.1).serve honest r.2 from rfl, via_bind, _root_.map_bind]
    rw [e]
    refine handles_bind (hn (linkedAfter c s)) (Asks.via ?_ (honest_asks ok c s)) (leaves_via (honest_leaves c s) _)
      (fun r h S hS => ih r.1 r.2 (h ▸ hS)) (hS.trans fun h k => ?_)
    · rintro y ⟨m, i, k, l, a, ne, b, d⟩
      refine .ite (fun q => ⟨mem_inUse.2 ⟨⟨m, l, i, k, a, by rw [b, d]⟩, q, ?_⟩, fun _ => trivial⟩) trivial
      show ¬ y.2.2.1.IsDiag
      rw [d, Sym2.mk_isDiag_iff]; exact ne.symm
    · obtain ⟨⟨m, l, i, k, a, b⟩, d⟩ := mem_inUse.1 k
      exact mem_inUse.2 ⟨⟨m, l, i, k, linkedAfter_keeps c s a, b⟩, d⟩

theorem terms_eq {N K Λ : Type} {Y : Λ → Type} [Fintype K] [Nonempty K] [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)] [BEq N] [LawfulBEq N]
    (F : K → (l : Λ) → Y l) (k : ℕ) (D : Many.Caller N Y Prop) :
    ∑ m ∈ range k, Keyed.prf Env.closed F (Prod.fst <$> D.serve (Many.one F m) ([], fun _ => none, fun _ => none)) = prfTerms F k D := by
  refine sum_congr rfl fun n _ => congrArg _ ?_
  unfold solver
  congr 2
  funext y s
  unfold Many.one around Many.seen
  congr!

/-- The hybrid over the keys in use. -/
theorem hybrid (ok : G.Ok) : Hybrid G O := fun F α A out k hk => by
  have hn (t : G.Id → Option (G.H × (G.H → G.Link O))) : #(inUse t) ≤ k :=
    hk.elim (inUse_runs t).trans fun ⟨a, _⟩ => (inUse_pairs t).trans a
  refine (Many.many (F := F) _ (handles_play ok hn A out (blank G _) (empty_subset _))).trans ?_
  congr 1
  · rw [wins, mean_lawWith_map, via_serve]
    exact congrArg _ (mean_lawWith_serve _ _ _ _ _ fun r => ind (out r.1))
  · exact terms_eq F k _

end SeedEngine.Setup.Proof
