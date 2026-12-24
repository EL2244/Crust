import Gyre.Async.Quantum.Proof.Attackers.LazyRealAct
open Common Common.Coin Quantum
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Quantum.Lazy.RealD
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Ctx Classical
open Gyre.Async.Hashed hiding Call Adv Inputs
variable {L : Type} [Field L] [Algebra Fq L] {ι : Type} {X : ι → Type}
abbrev Tag (L : Type) := Fact ℕ (V L) × Option (ℕ × Share (V L))
abbrev Ent (L : Type) := Option (List ℕ × List (List (V L)))
abbrev Store (L : Type) := Tag L → Option (Ent L)
def tagOf (x : Proc ℕ (V L)) (y : Fact ℕ (V L)) : Tag L := (y, (sees y).bind x.joinedAt)
def entryAt (D : Digs ℕ (V L)) (c : C L) (k : Tag L) : Ent L := entryOf D c (fun _ => k.2) k.1
def Present (σ : State ℕ (V L)) (k : Tag L) : Prop := ∃ x ∈ σ.procs, k.1 ∈ x.mem ∧ ∃ s, sees k.1 = some s ∧ k.2 = x.joinedAt s
def fresh (D : Digs ℕ (V L)) (c : C L) (K : Store L) (σ : State ℕ (V L)) : Store L :=
  fun k => if Present σ k then some ((K k).getD (entryAt D c k)) else none
def viewOf (K : Store L) (σ : State ℕ (V L)) : List (List ℕ × List (List (V L))) :=
  σ.procs.flatMap fun x => x.mem.filterMap fun y => (K (tagOf x y)).join
def Good (D : Digs ℕ (V L)) (c : C L) (K : Store L) : Prop := ∀ k e, K k = some e → e = entryAt D c k
def Full (K : Store L) (σ : State ℕ (V L)) : Prop := ∀ k, Present σ k → (K k).isSome
variable {D D' : Digs ℕ (V L)} {c c' : C L} {K : Store L} {σ σ' : State ℕ (V L)}
theorem Good.getD (h : Good D c K) (k) : (K k).getD (entryAt D c k) = entryAt D c k := by
  cases e : K k
  exacts [rfl, h k _ e]
theorem Good.fresh (h : Good D c K) : Good D c (RealD.fresh D c K σ) := fun k e u => by
  unfold RealD.fresh at u
  split at u
  · cases u; exact h.getD k
  · cases u
theorem full_fresh : Full (fresh D c K σ) σ := fun k hk => by simp [fresh, hk]
theorem entryOf_tag (x : Proc ℕ (V L)) (y) : entryOf D c x.joinedAt y = if (sees y).isSome then entryAt D c (tagOf x y) else none := by
  cases y <;> try rfl
  rename_i pay
  cases pay <;> rfl
theorem Good.view (h : Good D c K) : viewOf (RealD.fresh D c K σ) σ = σ.procs.flatMap fun x => x.mem.filterMap (entryOf D c x.joinedAt) := by
  refine List.flatMap_congr fun x hx => List.filterMap_congr fun y hy => ?_
  rw [entryOf_tag]
  unfold RealD.fresh
  cases e : sees y
  · rw [if_neg fun ⟨_, _, _, _, u, _⟩ => by simp [tagOf, e] at u]; rfl
  · rw [if_pos ⟨x, hx, hy, _, e, by simp [tagOf, e]⟩, h.getD]; rfl
theorem fresh_congr (hK : Full K σ) (e : ∀ k, Present σ' k → ¬ Present σ k → entryAt D c k = entryAt D' c' k) :
    fresh D c K σ' = fresh D' c' K σ' := funext fun k => by
  unfold fresh
  split
  · rename_i hk
    by_cases u : Present σ k
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (hK k u)
      rw [hz]; rfl
    · rw [e k hk u]
  · rfl
theorem rd_fresh {D : ((i : ι) → X i) → Digs ℕ (V L)} {ok : Sd L → Prop} {o : ((i : ι) → X i) → C L} {u w μ₀ μ : ℕ}
    (hD : RdD D) (hR : Rds ok c μ₀ μ o) (hS : ∀ s, ok s → Sized c u w s) (hσ : ∀ x ∈ σ'.procs, Held ok x) (hK : Full K σ)
    {new : List (Tag L)} (hl : new.length ≤ 129) (hd : new.countP (·.1 matches .dealt ..) ≤ 1)
    (hn : ∀ k, Present σ' k → k ∈ new ∨ Present σ k) :
    Rd (1 * (256 * u + μ₀ + 2 ^ 12) + 129 * 2 ^ 12) fun t => fresh (D t) (tab c (o t)) K σ' := by
  have one (k) (hk : Present σ' k) : Rd (if k.1 matches .dealt .. then 256 * u + μ₀ + 2 ^ 12 else 2 ^ 12) fun t =>
      entryAt (D t) (tab c (o t)) k := let ⟨x, hx, hy, _⟩ := hk; rd_entryOf hD hR hS (hσ x hx) hy _
  have a := Rd.map (n := 256 * u + μ₀ + 2 ^ 12) (k := 1) (L := (new.filter (·.1 matches .dealt ..)).filter (Present σ' ·))
    (f := fun t k => entryAt (D t) (tab c (o t)) k)
    (fun k hk => by
      have := one k (by simpa using (List.mem_filter.1 hk).2)
      rwa [if_pos (List.mem_filter.1 (List.mem_filter.1 hk).1).2] at this)
    ((List.length_filter_le _ _).trans (List.countP_eq_length_filter ▸ hd))
  have b := Rd.map (n := 2 ^ 12) (k := 129) (L := new.filter fun k => Present σ' k ∧ ¬ (k.1 matches .dealt ..))
    (f := fun t k => entryAt (D t) (tab c (o t)) k) (fun k hk => by
      have := of_decide_eq_true (List.mem_filter.1 hk).2
      simpa only [if_neg this.2] using one k this.1) ((List.length_filter_le _ _).trans hl)
  refine (a.pair b).factor fun t t' e => fresh_congr hK fun k hk u => ?_
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have m := (hn k hk).resolve_right u
  by_cases d : (k.1 matches .dealt ..) = true
  · exact List.map_inj_left.1 e1 k (List.mem_filter.2 ⟨List.mem_filter.2 ⟨m, d⟩, decide_eq_true hk⟩)
  · exact List.map_inj_left.1 e2 k (List.mem_filter.2 ⟨m, decide_eq_true ⟨hk, d⟩⟩)
theorem bind_on {Q α β : Type} {R : Q → Type} {f f' : α → Coin.Prog Q R β} {P : α → Prop} (e : ∀ a, P a → f a = f' a) :
    ∀ {p : Coin.Prog Q R α} {n}, Cost p n P → p >>= f = p >>= f'
  | .ret a, _, h => e a h
  | .coin _ _, _, h => congrArg (Prog.coin _) (funext fun i => bind_on e (h i (by simp [Common.unif])))
  | .ask _ _, _, h => congrArg (Coin.Prog.ask _) (funext fun r => bind_on e (h.2 r))
end Gyre.Async.Quantum.Lazy.RealD
