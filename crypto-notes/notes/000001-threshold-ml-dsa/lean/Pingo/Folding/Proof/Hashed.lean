import Pingo.Folding.Proof.Views
import Pingo.Folding.Proof.Hiding

/-! # The programs of prover and checker on random oracles -/
noncomputable section
namespace Pingo.Folding
open Finset Function Classical Common
open scoped ENNReal

section General
variable {Z Z' α σ : Type} {V : Z → Type} {V' : Z' → Type} {P P' : α → Prop}
theorem leaves_mono {p : Prog Z V α} (hp : Leaves P p) (h : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact h a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r)
theorem leaves_and {p : Prog Z V α} (hp : Leaves P p) (hp' : Leaves P' p) : Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨hp, hp'⟩
  | draw l k ih => exact fun b => ih b (hp b) (hp' b)
  | ask x k ih => exact fun r => ih r (hp r) (hp' r)
theorem leaves_serve {p : Prog Z V α} (hp : Leaves P p) (h : (x : Z) → σ → Prog Z' V' (V x × σ)) (s : σ) :
    Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact leaves_bind (leaves_true (h x s)) fun r _ => ih r.1 (hp r.1) r.2
end General

variable {S : Shape} {F α β : Type}

theorem logs_seq (p : Prog (Call S F) (Ans S F) α) (f : α → Prog (Call S F) (Ans S F) β) (L : Log S F) :
    logs (p >>= f) L = logs p L >>= fun r => logs (f r.1) r.2 := serve_seq ..

/-- The log holds the calls of `r` levels from level `l` on. -/
def Links (L : Log S F) {r : ℕ} (l : ℕ) (h : Fin (r + 1) → S.Digest) (v : Fin r → F × F) (s : Fin r → F) : Prop :=
  ∀ i : Fin r, lev (l + i) (h i.castSucc) (v i) (h i.succ) (s i) ∈ L

theorem links_cons {L : Log S F} {r l : ℕ} {h : Fin (r + 1) → S.Digest} {v : Fin r → F × F} {s : Fin r → F} {h₀ v₀ s₀}
    (a : lev l h₀ v₀ (h 0) s₀ ∈ L) (b : Links L (l + 1) h v s) : Links L l (Fin.cons h₀ h) (Fin.cons v₀ v) (Fin.cons s₀ s) := by
  intro i
  refine Fin.cases a (fun i => ?_) i
  have := b i
  rwa [add_right_comm, add_assoc, ← Fin.val_succ] at this

theorem links_unique {L : Log S F} (hS : Single L) : ∀ {r l : ℕ} {h h' : Fin (r + 1) → S.Digest} {v : Fin r → F × F}
    {s s' : Fin r → F}, h 0 = h' 0 → Links L l h v s → Links L l h' v s' → s = s'
  | 0, _, _, _, _, _, _, _, _, _ => Subsingleton.elim _ _
  | r + 1, l, h, h', v, s, s', e, a, b => by
    have a₀ : lev l (h 0) (v 0) (h 1) (s 0) ∈ L := a 0
    have b₀ : lev l (h' 0) (v 0) (h' 1) (s' 0) ∈ L := b 0
    rw [← e] at b₀
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj (hS _ _ _ a₀ b₀)
    have t : ∀ {h s}, Links L l h v s → Links L (l + 1) (Fin.tail h) (Fin.tail v) (Fin.tail s) := fun a i => by
      have := a i.succ
      rwa [Fin.val_succ, ← add_assoc, add_right_comm] at this
    rw [← Fin.cons_self_tail s, ← Fin.cons_self_tail s', e₂, links_unique hS (h := Fin.tail h) (h' := Fin.tail h') e₁ (t a) (t b)]

theorem logs_levels : ∀ (r l : ℕ) (h : S.Digest) (v : Fin r → F × F) (L : Log S F),
    Leaves (fun t => L <:+ t.2 ∧ t.1.1 0 = h ∧ Links t.2 l t.1.1 v t.1.2) (logs (levels r l h v) L)
  | 0, _, _, _, _ => ⟨List.suffix_rfl, rfl, fun i => i.elim0⟩
  | r + 1, l, h, v, L => fun a => by
    show Leaves _ (logs (levels r (l + 1) a.1 (Fin.tail v) >>= _) _)
    rw [logs_seq]
    refine leaves_bind (logs_levels r _ _ _ _) fun t ⟨x, y, z⟩ => ⟨(List.suffix_cons _ _).trans x, rfl, ?_⟩
    have := links_cons (h₀ := h) (v₀ := v 0) (s₀ := a.2) (by rw [y]; exact x.subset List.mem_cons_self) z
    rwa [Fin.cons_self_tail] at this

theorem logs_coins (π : Proof S F) (L : Log S F) : Leaves (fun r => L <:+ r.2 ∧ Chain r.2 π r.1) (logs (coins π) L) := by
  intro a
  show Leaves _ (logs (levels S.n 0 a.1 π.v >>= _) _)
  rw [logs_seq]
  refine leaves_bind (logs_levels S.n _ _ _ _) fun t ⟨x, y, z⟩ γ =>
    ⟨((List.suffix_cons _ _).trans x).trans (List.suffix_cons _ _), List.mem_cons_of_mem _ ?_, fun i => List.mem_cons_of_mem _ ?_,
      List.mem_cons_self⟩
  · show ⟨.first π.y, (t.1.1 0, a.2)⟩ ∈ t.2
    rw [y]; exact x.subset List.mem_cons_self
  · have := z i
    rwa [zero_add] at this

variable [Field F]

theorem calls_fold : ∀ (n : ℕ) (X Y : ℕ → F) (μ : Fin n → F × F), (fold n X Y μ).Calls (fun _ => true) n
  | 0, _, _, _ => trivial
  | n + 1, _, _, _ => Prog.Calls.bind_le (Prog.Calls.call_one _)
      (fun _ => Prog.Calls.bind (calls_fold n _ _ _) fun _ => Prog.Calls.pure _ 0) (by omega)

theorem logsClaim : Logs := by
  intro S F _
  refine ⟨fun π L => ⟨?_, logs_coins π L⟩, fun y E => ?_, fun D ν O P => ?_⟩
  · simpa using calls_coins (o := Call.counts) (t := 1) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl) π
  · exact Prog.Calls.bind_le (Prog.Calls.call_one _) (fun _ => Prog.Calls.bind
      (Prog.Calls.serve (k := 1) (fun _ _ => (Prog.Calls.call_one _).map) (calls_fold _ _ _ _) _) fun _ => Prog.Calls.pure _ 0)
      (by omega)
  · exact le_antisymm ((chance_mono (E' := fun _ => False) fun L hS n => n hS).trans (by simp [chance])) zero_le

theorem logs_fold : ∀ (n : ℕ) (X Y : ℕ → F) (μ : Fin n → F × F) (l : ℕ) (h : S.Digest) (L : Log S F),
    Leaves (fun t => L <:+ t.2 ∧ ∃ g : Fin (n + 1) → S.Digest, g 0 = h ∧ Links t.2 l g t.1.1.v t.1.1.s)
      (logs ((fold n X Y μ).serve chain (l, h)) L)
  | 0, _, _, _, _, h, _ => ⟨List.suffix_rfl, fun _ => h, rfl, fun i => i.elim0⟩
  | n + 1, X, Y, μ, l, h, L => fun a => by
    show Leaves _ (logs ((fold n _ _ _ >>= _).serve chain (l + 1, a.1)) _)
    rw [serve_seq, logs_seq]
    exact leaves_bind (logs_fold n _ _ _ _ _ _) fun t ⟨x, g, y, z⟩ => ⟨(List.suffix_cons _ _).trans x, Fin.cons h g, rfl,
      links_cons (by rw [y]; exact x.subset List.mem_cons_self) z⟩

theorem completeHashed : CompleteHashed := by
  intro S F _ two y E hE L a
  show Leaves _ (logs ((fold S.n _ _ _).serve chain (0, a.1) >>= _) _)
  rw [logs_seq]
  refine leaves_bind (leaves_and (logs_fold S.n _ _ _ _ _ _)
    (leaves_serve (leaves_serve (complete two S.n (E.claim a.2) E.mask ((weights E).1 hE _)) _ _) _ _))
    fun t ⟨⟨x, g, e, z⟩, zero⟩ L' l hS c ch => ?_
  have e₀ : a = (c.h 0, c.w) := hS _ _ _ (l.subset (x.subset List.mem_cons_self)) ch.1
  have e₁ : t.1.1.s = c.s := links_unique hS (e.trans (congrArg Prod.fst e₀)) (fun i => l.subset (z i))
    fun i => by rw [zero_add]; exact ch.2.1 i
  have := zero c.γ
  rwa [e₁, show a.2 = c.w from congrArg Prod.snd e₀] at this

theorem hidesHashed : HidesHashed := by
  intro S F _ _ D ν O ε h0 h1 X Y p hp M h₀ L T Q hQ
  let H := under (host (answers D ν O)) chain
  have run : ∀ P : Prog (F × F) (fun _ => F) (Shown F S.n), lawWith (ro (answers D ν O)) (logs (P.serve chain (0, h₀)) L) T =
      (lawWith H P ((0, h₀), L, T)).map fun r => (((r.1, r.2.1), r.2.2.1), r.2.2.2) := fun P =>
    ext_mean fun φ => by rw [mean_logs, mean_lawWith_serve, mean_map]
  have hH : ∀ v u, H v u = (ro (answers D ν O) (.level u.1.1 u.1.2 v) u.2.2).map fun r =>
      (r.1.2, (u.1.1 + 1, r.1.1), ⟨.level u.1.1 u.1.2 v, r.1⟩ :: u.2.1, r.2) := fun v u => by
    refine ext_mean fun φ => (mean_map ..).trans ((mean_bind ..).trans ?_)
    simp only [host, mean_map]
    exact congrArg _ (funext fun _ => mean_pure ..)
  rw [run, run, ofReal_statDist, ofReal_statDist]
  refine (excess_map ..).trans ((excess_real H hp X Y M _).trans (add_le_add le_rfl ?_))
  refine ideal_bad H (B := fun s => s = 0 ∨ s = 1) (Inv := fun m u => Tab.size u.2.2 + m ≤ Q) (fun m u v hu r hr => ?_)
    (fun m u hu => ?_) S.n _ hQ
  · rw [hH, PMF.mem_support_map_iff] at hr
    obtain ⟨t, ht, rfl⟩ := hr
    refine le_trans ?_ hu
    rw [Nat.cast_add, Nat.cast_one, add_comm (m : ℕ∞), ← add_assoc]
    gcongr
    exact ro_size _ ht
  · obtain ⟨⟨l, h⟩, L, T⟩ := u
    calc _ ≤ mean (unif (F × F)) fun v => 2 * ε + ind (v ∈ {v | T (.level l h v) ≠ none}) := by
          refine mean_mono _ fun v _ => ?_
          by_cases e : T (.level l h v) = none
          · rw [hH, mean_map, ro_none _ e, mean_map]
            refine le_trans ((mean_level D ν O l h v _).le.trans (mean_le _ fun d _ => ?_)) le_self_add
            refine (mean_ind_or_le ..).trans ?_
            rw [two_mul]
            exact add_le_add ((mean_ind_eq ..).le.trans h0) ((mean_ind_eq ..).le.trans h1)
          · rw [ind_pos (show v ∈ {v | T (.level l h v) ≠ none} from e)]
            exact (mean_ind_le_one ..).trans le_add_self
      _ ≤ _ := by
          rw [mean_add, mean_const]
          gcongr
          refine (mean_unif_set _ Q (le_trans ?_ (le_self_add.trans hu))).trans_eq (by rw [Fintype.card_prod, Nat.cast_mul, sq])
          exact Set.encard_le_encard_of_injOn (f := Call.level l h) (fun v e => e) fun _ _ _ _ e => by cases e; rfl

end Pingo.Folding
