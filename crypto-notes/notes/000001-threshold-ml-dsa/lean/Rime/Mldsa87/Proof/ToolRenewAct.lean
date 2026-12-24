import Common.Hops.Proof.BoxFill
import Rime.Mldsa87.Proof.ToolRenewBase
import Rime.Mldsa87.Proof.ToolSpec
open Common.Hop.Rule Common.ReprogramMany
noncomputable section
namespace Rime.Kit.Renew.Act
open Classical Function Common
open scoped ENNReal
variable {T P N W : Type} {U : W → Type}

abbrev Log (T P N : Type) := List (T × N × List P)
def addr (new : Bool) (l : Log T P N) (p : P) (d : N) : P × N ⊕ T × P :=
  (l.find? fun r => new ∧ r.2.1 = d ∧ p ∈ r.2.2).elim (.inl (p, d)) fun r => .inr (r.1, p)
theorem addr_cases (new : Bool) (l : Log T P N) (p : P) (d : N) :
    addr new l p d = .inl (p, d) ∨ ∃ r ∈ l, r.2.1 = d ∧ addr new l p d = .inr (r.1, p) := by
  unfold addr
  cases h : l.find? fun r => new ∧ r.2.1 = d ∧ p ∈ r.2.2 with
  | none => exact .inl rfl
  | some r =>
    have m := List.find?_some h
    simp only [decide_eq_true_eq] at m
    exact .inr ⟨r, List.mem_of_find?_eq_some h, m.2.1, rfl⟩
theorem addr_inj {new : Bool} {l : Log T P N} (tags : (l.map (·.1)).Nodup) {p p' : P} {d d' : N}
    (e : addr new l p d = addr new l p' d') : p = p' ∧ d = d' := by
  rcases addr_cases new l p d with a | ⟨r, m, rd, a⟩ <;> rcases addr_cases new l p' d' with a' | ⟨r', m', rd', a'⟩ <;>
    rw [a, a'] at e
  · simpa using e
  · cases e
  · cases e
  · simp only [Sum.inr.injEq, Prod.mk.injEq] at e
    exact ⟨e.2, by rw [← rd, ← rd', List.inj_on_of_nodup_map tags m m' e.1]⟩
theorem addr_cons (new : Bool) (l : Log T P N) (r : T × N × List P) (p : P) (d : N) :
    addr new (r :: l) p d = if new ∧ r.2.1 = d ∧ p ∈ r.2.2 then .inr (r.1, p) else addr new l p d := by
  unfold addr
  split_ifs with h
  · rw [List.find?_cons_of_pos (by simpa using h)]; rfl
  · rw [List.find?_cons_of_neg (by simpa using h)]
structure Rel (new : Bool) (l l' : Log T P N) (A : P × N × W → Option ((w : W) → U w))
    (A' : Tab fun z : (P × N ⊕ T × P) × W => U z.2) : Prop where
  same : l = l'
  tags : (l.map (·.1)).Nodup
  cells : ∀ p d w, (A (p, d, w)).map (· w) = A' (addr new l p d, w)
  fresh : ∀ t ∉ l.map (·.1), ∀ p w, A' (.inr (t, p), w) = none
theorem Rel.put {new : Bool} {l : Log T P N} {A : P × N × W → Option ((w : W) → U w)} {A'} (r : Rel new l l A A') (p d w f)
    {i i'} : Rel new l l (@update _ _ i A (p, d, w) (some f)) (@update _ _ i' A' (addr new l p d, w) (some (f w))) := by
  refine ⟨rfl, r.tags, fun p' d' w' => ?_, fun t ht p' w' => ?_⟩
  · by_cases e : (p', d', w') = (p, d, w)
    · cases e; rw [update_self, update_self]; rfl
    · rw [update_of_ne e, update_of_ne fun c => e ?_, r.cells]
      simp only [Prod.mk.injEq] at c ⊢
      exact ⟨(addr_inj r.tags c.1).1, (addr_inj r.tags c.1).2, c.2⟩
  · rw [update_of_ne fun c => ?_, r.fresh t ht]
    rcases addr_cases new l p d with a | ⟨q, m, -, a⟩ <;> rw [a] at c
    · cases c
    · cases c; exact ht (List.mem_map_of_mem m)
variable [Fintype W]
variable (W) in
def points (ps : List P) (d : N) : List (P × N × W) := ps.flatMap fun p => Finset.univ.toList.map fun w => (p, d, w)
theorem mem_points {ps : List P} {d d' : N} {p : P} {w : W} : (p, d', w) ∈ points W ps d ↔ d = d' ∧ p ∈ ps := by
  simp only [points, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, Prod.mk.injEq]
  exact ⟨fun ⟨_, m, _, a, b, _⟩ => ⟨b, a ▸ m⟩, fun ⟨a, m⟩ => ⟨p, m, w, rfl, a, rfl⟩⟩
theorem Rel.open {new : Bool} {l : Log T P N} {A : P × N × W → Option ((w : W) → U w)} {A'} (r : Rel new l l A A') {t : T}
    (ht : t ∉ l.map (·.1)) (ps d) :
    Rel new ((t, d, ps) :: l) ((t, d, ps) :: l) (if new then forget (points W ps d) A else A) A' := by
  refine ⟨rfl, List.nodup_cons.2 ⟨ht, r.tags⟩, fun p d' w => ?_, fun t' ht' => r.fresh t' fun m => ht' (List.mem_cons_of_mem _ m)⟩
  rw [addr_cons]
  cases new
  · simpa using r.cells p d' w
  · by_cases h : d = d' ∧ p ∈ ps
    · rw [if_pos rfl, forget, if_pos (mem_points.2 h), if_pos ⟨rfl, h⟩, r.fresh t ht]; rfl
    · rw [if_pos rfl, forget, if_neg fun c => h (mem_points.1 c), if_neg fun c => h c.2, r.cells]
variable [Fintype N] [Nonempty N] [∀ w, Fintype (U w)] [∀ w, Nonempty (U w)]
def relay : (c : Activate.Call T P N W) → Log T P N → Player (P × N × W) N ((w : W) → U w) (c.Reply U × Log T P N)
  | .ask p d w, l => .ask (.ask (p, d, w)) fun f => .ret (f w, l)
  | .open t ps, l => if t ∈ l.map (·.1) then .ret (none, l) else
      .ask (.set ((unif N).map fun d => (points W ps d, d))) fun z => .ret (some z.2, (t, z.2, ps) :: l)
def host (new : Bool) : (c : Activate.Call T P N W) → Log T P N →
    Prog ((P × N ⊕ T × P) × W) (fun z => U z.2) (c.Reply U × Log T P N)
  | .ask p d w, l => .ask (addr new l p d, w) fun y => .ret (y, l)
  | .open t ps, l => if t ∈ l.map (·.1) then .ret (none, l) else .draw (unif N) fun d => .ret (some d, (t, d, ps) :: l)
theorem step (new : Bool) : Step (fun z : (P × N ⊕ T × P) × W => unif (U z.2)) new relay (host new) (Rel new) := by
  intro c l l' A A' k k' r ih
  obtain rfl := r.same
  rcases c with ⟨p, d, w⟩ | ⟨t, ps⟩
  · change ReprogramMany.law new (.ask (.ask (p, d, w)) fun f => k (f w, l)) A = lazy _ (.ask (addr new l p d, w) fun y => k' (y, l)) A'
    have e := r.cells p d w
    cases h : A (p, d, w) with
    | some f => rw [h] at e; rw [law_some new _ h, lazy_ask_some _ e.symm]; exact ih _ _ _ _ _ r
    | none =>
      rw [h] at e
      rw [law_none new _ h, lazy_ask_none _ e.symm, ← unif_eval w]
      exact congrArg _ (funext fun f => ih _ _ _ _ _ (r.put p d w f))
  · rw [relay, host]
    split_ifs with ht
    · exact ih _ _ _ _ _ r
    · refine (law_set new _ _ A).trans ((PMF.bind_map ..).trans ?_)
      exact congrArg (PMF.bind _) (funext fun d => ih _ _ _ _ _ (r.open ht ps d))
theorem mass (ps : List P) (x : P × N × W) :
    (((unif N).map fun d => (points W ps d, d)).map fun z => x ∈ z.1) True ≤ .ofReal (1 / Fintype.card N) := by
  obtain ⟨p, d', w⟩ := x
  rw [PMF.map_comp, PMF.map_apply, tsum_eq_single d' fun d e => ?_,
    one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast]
  · split_ifs
    · exact (PMF.uniformOfFintype_apply _).le
    · exact zero_le
  · exact if_neg fun c => e (mem_points.1 (of_eq_true c.symm)).1
theorem _root_.Rime.Kit.activates : Activates := fun T P N W U _ _ _ _ _ B v m new bounds opens => by
  intro ε
  have e (b : Bool) : Activate.game T P N U b = Hop.box (fun z : (P × N ⊕ T × P) × W => unif (U z.2)) [] (host b) fun _ => True := by
    unfold Activate.game; congr 1
  rw [e, e]
  refine near_boxes _ relay host Rel [] [] (fun b => ⟨rfl, List.nodup_nil, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩)
    step ?_ ?_ ?_ B v m new (by positivity) bounds opens
  · rintro (⟨p, d, w⟩ | _) l h
    · exact ⟨.ask (.ask (p, d, w)) fun f => .ret (f w), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
    · cases h
  · rintro (_ | ⟨t, ps⟩) l h
    · exact absurd rfl h
    · rw [relay]; split_ifs
      exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  · rintro (_ | ⟨t, ps⟩) l
    · exact fun _ => trivial
    · rw [relay]; split_ifs
      exacts [trivial, ⟨Nat.one_pos, mass ps, fun _ _ => trivial⟩]
end Rime.Kit.Renew.Act
