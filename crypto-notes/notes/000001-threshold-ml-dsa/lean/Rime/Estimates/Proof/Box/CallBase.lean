import Common.Hops.Proof.LawVia
import Common.Hops.Statement.Boxes
import Rime.Estimates.Proof.Box.Base
import Rime.Proof.Figures.SampBase
open Common.Hop
noncomputable section
namespace Rime.Estimates.Rest.Core.Anew
open Classical Function Shared.Games Shared.GamesRime Common
variable {S I Q α β σ : Type} {R : Q → Type}
inductive Ask (S : Type) | ask (y : Bytes) | set (p : PMF S) (pts : S → Fin 8 → Bytes) (keep : Fin 8 → Prop)
abbrev Ask.Reply : Ask S → Type | .ask _ => Out | .set .. => Option (S × (Fin 8 → Out))
abbrev C (S : Type) := Prog (Ask S) Ask.Reply
def listOf (y : Fin 8 → Bytes) (keep : Fin 8 → Prop) : List Bytes := ((List.finRange 8).filter fun j => keep j).map y
def mask (keep : Fin 8 → Prop) (o : Fin 8 → Out) : Fin 8 → Out := fun j => if keep j then o j else 0
variable (m : ℕ) (ε : ℝ)
def Room (c : ℕ) (p : PMF S) (pts : S → Fin 8 → Bytes) (keep : Fin 8 → Prop) : Prop := (∀ z, Injective (pts z)) ∧ c < m ∧
  ∀ y, ((p.map fun z => (listOf (pts z) keep, z)).map fun z => y ∈ z.1) True ≤ .ofReal ε
def peek (T : Cover) (y : Bytes) : P Out := (T y).elim (call y) pure
def host (new : Bool) : (x : Ask S) → ℕ × Cover → P (x.Reply × ℕ × Cover)
  | .ask y, s => (·, s) <$> peek s.2 y
  | .set p pts keep, s => if Room m ε s.1 p pts keep then sample p >>= fun z =>
      if new then (fun o => (some (z, mask keep o), s.1 + 1, s.2.put (pts z) (some <| o ·) keep)) <$> sample (unif _)
      else (fun o => (some (z, o), s.1 + 1, s.2)) <$> each 8 fun j => if keep j then peek s.2 (pts z j) else pure 0
    else pure (none, s)
def world (new : Bool) (f : PMF (I × σ)) (h : (x : Q) → σ → C S (R x × σ)) (l : α → σ → C S Bool) : Game I R α :=
  .on (fun _ : Bytes => unif Out) ((fun y => (y.1, y.2, 0, fun _ => none)) <$> sample f) (Law.nest h (host m ε new))
    fun a s => Prod.fst <$> (l a s.1).serve (host m ε new) s.2

variable (g : Bytes → Out) (new : Bool)
def run (p : C S α) (t : ℕ × Cover) : PMF (α × ℕ × Cover) := fixed g (p.serve (host m ε new) t)
def look (T : Cover) (y : Bytes) : Out := (T y).getD (g y)
theorem fixed_peek (T : Cover) (y : Bytes) : fixed g (peek T y) = .pure (look g T y) := by
  unfold peek look; cases T y <;> rfl
theorem fixed_sample {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p : PMF α) : fixed g (sample p) = p := PMF.bind_pure p
theorem fixed_each {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α}
    (h : ∀ i, fixed g (f i) = .pure (v i)) : fixed g (each n f) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [each, fixed_bind, h, PMF.pure_bind, ih (v := fun i => v i.succ) fun i => h i.succ, fixed_pure]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
theorem run_pure (a : α) (t) : run m ε g new (pure a : C S α) t = .pure (a, t) := rfl
theorem run_bind (p : C S α) (f : α → C S β) (t) :
    run m ε g new (p >>= f) t = (run m ε g new p t).bind fun r => run m ε g new (f r.1) r.2 :=
  (congrArg (fixed g) (Law.serve_bind p f t)).trans (fixed_bind ..)
theorem run_map (f : α → β) (p : C S α) (t) : run m ε g new (f <$> p) t = (run m ε g new p t).map fun r => (f r.1, r.2) :=
  run_bind m ε g new p _ t
theorem run_sample (p : PMF α) (t) : run m ε g new (sample p : C S α) t = p.map (·, t) := rfl
theorem run_call (x : Ask S) (t) : run m ε g new (call x) t = fixed g (host m ε new x t) :=
  (fixed_bind ..).trans (PMF.bind_pure _)
theorem run_ask (y : Bytes) (t) : run m ε g new (call (Ask.ask y) : C S Out) t = .pure (look g t.2 y, t) := by
  rw [run_call, host, fixed_map, fixed_peek, PMF.pure_map]
variable {m ε} {p : PMF S} {pts : S → Fin 8 → Bytes} {keep : Fin 8 → Prop} {t : ℕ × Cover}
theorem run_new (h : Room m ε t.1 p pts keep) : run m ε g true (call (.set p pts keep)) t = p.bind fun z =>
    (unif _).map fun o => (some (z, mask keep o), t.1 + 1, t.2.put (pts z) (some <| o ·) keep) := by
  rw [run_call, host, if_pos h, fixed_bind, fixed_sample]
  simp only [if_true, fixed_map, fixed_sample]
theorem run_old (h : Room m ε t.1 p pts keep) : run m ε g false (call (.set p pts keep)) t =
    p.map fun z => (some (z, mask keep fun j => look g t.2 (pts z j)), t.1 + 1, t.2) := by
  rw [run_call, host, if_pos h, fixed_bind, fixed_sample]
  refine congrArg p.bind (funext fun z => ?_)
  rw [if_neg Bool.false_ne_true, fixed_map, fixed_each g (v := mask keep fun j => look g t.2 (pts z j)), PMF.pure_map]; · rfl
  intro j; unfold mask; split_ifs; exacts [fixed_peek .., rfl]
theorem fixed_nest {h : (x : Q) → σ → C S (R x × σ)} (x : Q) (s : σ × ℕ × Cover) :
    fixed g (Law.nest h (host m ε new) x s) = (run m ε g new (h x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2) := fixed_map ..
theorem run_via {r : Bytes → C S Out} {v : Bytes → Out} (h : ∀ y, run m ε g new (r y) t = .pure (v y, t)) (p : P α) :
    run m ε g new (p.via r) t = (fixed v p).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, t) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask y k ih => exact (run_bind ..).trans (by rw [h, PMF.pure_bind]; exact ih _)

theorem write_off {X Y : Type} (l : List X) (T : X → Option Y) (y : Fin l.length → Y) {x : X} (h : x ∉ l) :
    Redraw.write T l y x = T x := by
  induction l generalizing T with
  | nil => rfl
  | cons a l ih =>
    rw [Redraw.write, ih _ _ fun e => h (List.mem_cons_of_mem _ e), update_of_ne fun e : x = a => h (e ▸ List.mem_cons_self)]
theorem write_at {ι X Y : Type} {y : ι → X} (hy : Injective y) (o : ι → Y) (L : List ι) (T : X → Option Y) {j : ι} (h : j ∈ L) :
    Redraw.write T (L.map y) (fun i => o (L[i.val]'(by simpa using i.2))) (y j) = some (o j) := by
  induction L generalizing T with
  | nil => cases h
  | cons a L ih =>
    by_cases e : j ∈ L
    · exact ih _ e
    · obtain rfl : j = a := (List.mem_cons.1 h).resolve_right e
      refine (write_off (L.map y) (update T (y j) _) _ fun u => e ?_).trans (update_self ..)
      obtain ⟨b, hb, u⟩ := List.mem_map.1 u; exact hy u ▸ hb
theorem unif_fin {a b : ℕ} {Y : Type} [Fintype Y] [Nonempty Y] {e : Fin a → Fin b} (he : Injective e) :
    (unif (Fin b → Y)).map (· ∘ e) = unif (Fin a → Y) := by convert Constants.unif_restrict (β := Y) he
theorem unif_write (T : Cover) {y : Fin 8 → Bytes} (hy : Injective y) (keep : Fin 8 → Prop) :
    (unif (Fin (listOf y keep).length → Out)).map (Redraw.write T (listOf y keep)) =
      (unif (Fin 8 → Out)).map fun o => T.put y (some <| o ·) keep := by
  let L := (List.finRange 8).filter fun j => keep j
  let e : Fin (L.map y).length → Fin 8 := fun i => L[i.val]'(by simpa using i.2)
  have he : Injective e := fun i j h => Fin.ext (((List.nodup_finRange 8).filter _).getElem_inj_iff.1 h)
  refine (congrArg (PMF.map _) (unif_fin he).symm).trans ((PMF.map_comp ..).trans ?_)
  refine congrArg (PMF.map · _) (funext fun o => funext fun x => ?_)
  by_cases h : ∃ j, keep j ∧ y j = x
  · obtain ⟨j, hj, rfl⟩ := h
    rw [put_at hy hj]; exact write_at hy o L T (by simp [L, hj])
  · rw [put_off fun j hj e => h ⟨j, hj, e⟩]
    refine write_off _ _ _ fun u => h ?_
    obtain ⟨b, hb, u⟩ := List.mem_map.1 u; exact ⟨b, by simpa using hb, u⟩
end Rime.Estimates.Rest.Core.Anew
