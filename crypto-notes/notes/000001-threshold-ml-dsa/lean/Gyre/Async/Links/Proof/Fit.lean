import Gyre.Async.Links.Proof.Carry
import Common.OracleGames.Proof.CountLaw
/-! # Counts of the translation, and one code for all runs of a bounded number of lawful actions -/
open Gyre.Async.Game Common Adaptive.Records Adaptive.Records.Net
noncomputable section
namespace Gyre.Async.Links
open Gyre.Async.Arith Gyre.Async.Base Classical
open scoped ENNReal
variable {L : Type} {G : Arena L} {κ : Code G}

theorem law_calls_serve {Q Q' σ β : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {c : Q → Bool}
    {o : Q' → Bool} (hh : ∀ x s, (h x s).Calls o (c x).toNat) {B : Prog Q R β} {n} (hB : Law.Calls c B n) (s) :
    Law.Calls o (B.serve h s) n := by
  induction B generalizing n s with
  | ret a => trivial
  | draw l k ih => exact fun b m => ih b (hB b m) s
  | ask x k ih => exact Law.calls_bind.2 (Law.spends_of_calls (hh x s).law hB.1 fun r m l => Law.calls_mono (ih r.1 (hB.2 _) r.2) l)
theorem coin_of_le {Q β : Type} {R : Q → Type} {o o' : Q → Bool} {c : Coin.Prog Q R β} {n} (h : c.Calls o' n) (e : ∀ x, o x → o' x) :
    c.Calls o n := by
  have mono {c : Coin.Prog Q R β} {a b} (h : c.Calls o a) (l : a ≤ b) : c.Calls o b := by
    induction c generalizing a b with
    | ret => trivial
    | coin _ k ih => exact fun i => ih i (h i) l
    | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
  induction c generalizing n with
  | ret => trivial
  | coin _ k ih => exact fun i => ih i (h i)
  | ask x k ih =>
    have l : (o x).toNat ≤ (o' x).toNat := by have := e x; revert this; cases o x <;> cases o' x <;> simp
    exact ⟨l.trans h.1, fun r => mono (ih r (h.2 r)) (Nat.sub_le_sub_left l _)⟩
theorem remark {Q β : Type} {R : Q → Type} {o o' : Q → Bool} {B : Prog Q R β} {n} (h : Law.Calls o B n) (e : ∀ x, o x = o' x) :
    Law.Calls o' B n := funext e ▸ h
theorem calls_relay (o : G.Q → Bool) (c : (net κ).Ideal → Bool) (ask : ∀ x, G.refusal x = none → o x → c (.pub (.ask x)))
    (mv : (∀ a, κ.admits a ∨ (∃ i j, a = G.lift (.arrive i j)) → o (G.name a) = false) ∨
      (∀ a, c (.pub (.act a))) ∧ (∀ i q m, c (.pub (.inject i q m))) ∧ ∀ i j, c (.arrive i j))
    (x) (k : Kept L) : (relay x k).Calls o (c x).toNat := by
  have le {a b : Bool} (h : a → b) : a.toNat ≤ b.toNat := by cases a <;> cases b <;> simp_all
  have one (a k) (l : κ.admits a ∨ ∃ i j, a = G.lift (.arrive i j)) {b : Bool}
      (h : (∀ a, κ.admits a ∨ (∃ i j, a = G.lift (.arrive i j)) → o (G.name a) = false) ∨ b) : (move a k).Calls o b.toNat :=
    ⟨le fun e => h.resolve_left fun n => by simp [n a l] at e, fun _ => trivial⟩
  have inj (i q) (m : (h : κ.Hd) × κ.Body h) (k) {b : Bool}
      (h : (∀ a, κ.admits a ∨ (∃ i j, a = G.lift (.arrive i j)) → o (G.name a) = false) ∨ b) : (inject i q m k).Calls o b.toNat := by
    refine .map ?_
    rcases κ.dec m.1 m.2 with _ | m'
    · exact .pure _ _
    · simp only [Option.elim]; split
      exacts [one _ _ (.inl ‹_›) h, .pure _ _]
  rcases x with (x | a | ⟨i, q, m⟩ | _) | ⟨i, j⟩ | ⟨i, j⟩
  · refine .map ?_
    rcases e : G.refusal x with _ | r
    exacts [(Prog.Calls.call x).mono (le (ask x e)), .pure _ _]
  · simp only [relay]; split
    exacts [.pure _ _, one _ _ (.inl (by_contra fun n => ‹¬ (wired _ ∨ _)› (.inr n))) (mv.imp id fun h => h.1 a)]
  · exact .ite (inj _ _ _ _ (mv.imp id fun h => h.2.1 i q m)) (.pure _ _)
  · trivial
  · simp only [relay]; split
    · exact .ite (.ite (inj _ _ _ _ (mv.imp id fun h => h.2.2 i j)) (.map (one _ _ (.inr ⟨_, _, rfl⟩) (mv.imp id fun h => h.2.2 i j))))
        (.pure _ _)
    · trivial
  · trivial
theorem translated_calls (s : Sound G) {B : Prog (net κ).Ideal (Ideal.Reply _) Forgery} {k : Kept L} : (∀ n, Law.Calls asks B n →
      Law.Calls (queries G) (B.serve relay k) n) ∧ (∀ n, Law.Calls moves B n → Law.Calls (!queries G ·) (B.serve relay k) n) ∧
    Law.Calls (strange κ) (B.serve relay k) 0 := by
  refine ⟨fun n h => law_calls_serve (calls_relay _ _ (fun _ _ _ => rfl) (.inl fun a _ => ?_)) h _, fun n h => law_calls_serve
    (calls_relay _ _ (fun x n e => by simp [queries, n] at e) (.inr ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩)) h _,
    law_calls_serve (calls_relay _ (fun _ => false) (fun x n e => ?_) (.inl fun a l => ?_)) (Prog.Calls.none _ 0).law _⟩
  · simpa [queries, Option.isSome_iff_ne_none] using (s.named _).2 ⟨a, rfl⟩
  · obtain ⟨a, rfl, -⟩ := of_decide_eq_true e
    exact absurd n ((s.named _).2 ⟨a, rfl⟩)
  · refine decide_eq_false fun ⟨b, e, n, m⟩ => ?_
    obtain rfl := s.inj e
    exact l.elim n fun ⟨i, j, e⟩ => m i j e
theorem played (s : Sound G) : Played G := by
  intro κ B n a η hη hn ha
  choose 𝒜 calls close using fun v => dense _ _ _ (translate B v) η hη
  exact ⟨𝒜, close, fun v => ⟨calls v _ _ (Law.calls_map.2 ((translated_calls s).1 n (hn v))),
    calls v _ _ (Law.calls_map.2 ((translated_calls s).2.1 a (ha v))), calls v _ _ (Law.calls_map.2 (translated_calls s).2.2)⟩⟩

theorem unif_first {X : Type} [Fintype X] [Nonempty X] {m n : ℕ} (l : m ≤ n) (g : (Fin m → X) → ℝ≥0∞) :
    mean (unif (Fin n → X)) (fun y => g fun i => y (i.castLE l)) = mean (unif (Fin m → X)) g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [← unif_map_equiv (Fin.appendEquiv (α := X) m k), mean_map, mean_unif_prod]
  exact mean_congr _ fun a _ => (mean_congr _ fun b _ => congrArg g (funext fun i => Fin.append_left a b i)).trans (mean_const ..)
theorem sized : Sized G := by
  refine fun φ len B ok => ⟨fun m h l => ?_, fun C T _ _ => ?_⟩
  · have e : List.ofFn (fun i : Fin (h + 1) => (φ.write m ++ [1]).getD i 0) = φ.write m ++ [1] ++ List.replicate (h - (φ.write m).length) 0 := by
      refine List.ext_getElem (by simp; omega) fun i a b => ?_
      rw [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem_append]
      split
      · next c => rw [List.getElem?_eq_getElem c]; rfl
      · next c => rw [List.getElem?_eq_none (not_lt.1 c), List.getElem_replicate]; rfl
    dsimp only
    rw [e, List.reverse_append, List.reverse_replicate, List.dropWhile_append_of_pos (by simp +contextual [List.mem_replicate]),
      List.reverse_append, List.reverse_singleton, List.singleton_append, List.dropWhile_cons_of_neg (by decide), List.tail_cons,
      List.reverse_reverse, φ.reads]
  · rintro (_ | ⟨k, _⟩) <;> refine ext_mean fun g => ?_
    · simp only [mean_map, mean_unif_prod, mean_const, Cell.law]
    · simp only [mean_map, mean_unif_prod, mean_const, Cell.law]
      exact unif_first _ g
variable (G) (F : Finset G.A)
/-- The states after n actions at most, each from F or an arrival, on any tables. -/
def Reach : ℕ → Set (State ℕ (V L))
  | 0 => {.init}
  | n + 1 => Reach n ∪ ⋃ σ ∈ Reach n, ⋃ a ∈ (F : Set G.A) ∪ (fun y : ℕ × ℕ => G.lift (.arrive y.1 y.2)) ''
      (Set.Iio σ.procs.length ×ˢ Set.Iio σ.net.length), {σ' | ∃ S, ∃ t ∈ (G.tables S).support, (acts G t a σ).2 = σ'}
variable {G F}
theorem reach_finite (s : Sound G) : ∀ n, (Reach G F n).Finite
  | 0 => Set.finite_singleton _
  | n + 1 => (reach_finite s n).union ((reach_finite s n).biUnion fun _ _ => (F.finite_toSet.union
      (((Set.finite_Iio _).prod (Set.finite_Iio _)).image _)).biUnion fun _ _ => s.finite ..)
theorem reach_mono {m n} (l : m ≤ n) : Reach G F m ⊆ Reach G F n := by
  induction l with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans Set.subset_union_left
theorem reach_run (s : Sound G) (ok : ∀ b, κ.admits b ↔ b ∈ F) {S t} (ht : t ∈ (G.tables S).support)
    (c : Coin.Prog G.Q G.R Forgery) {n m σ} (hc : c.Calls (!queries G ·) n) (hs : c.Calls (strange κ) 0)
    (h : σ ∈ Reach G F m) : ∀ r ∈ (lawWith (host G t) (ofCoins c) σ).support, r.2 ∈ Reach G F (m + n) := by
  induction c generalizing n m σ with
  | ret a => intro r hr; rw [(PMF.mem_support_pure_iff ..).1 hr]; exact reach_mono (Nat.le_add_right ..) h
  | coin k f ih =>
    intro r hr
    obtain ⟨i, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih i (hc i) (hs i) h r hr
  | ask x f ih =>
    intro r hr
    simp only [ofCoins, lawWith, host, PMF.pure_bind] at hr
    have hs' := (by simpa using hs.2 (G.answer t x σ).1 : (f _).Calls (strange κ) 0)
    by_cases e : G.refusal x = none
    · rw [s.query t x σ e] at hr
      exact reach_mono (Nat.add_le_add_left (Nat.sub_le ..) _) (ih _ (hc.2 _) hs' h r hr)
    · obtain ⟨a, rfl⟩ := (s.named x).1 e
      have q : queries G (G.name a) = false := by simpa [queries, Option.isSome_iff_ne_none] using e
      have l := hc.1; have hc' := hc.2 (G.answer t _ σ).1
      simp only [q, Bool.not_false, Bool.toNat_true] at l hc'
      have go (m') : (acts G t a σ).2 ∈ Reach G F (m + 1) := .inr (Set.mem_biUnion h (Set.mem_biUnion m' ⟨S, t, ht, rfl⟩))
      have next : (acts G t a σ).2 ∈ Reach G F (m + 1) := by
        by_cases z : a ∈ F
        · exact go (.inl z)
        · obtain ⟨i, j, rfl⟩ : ∃ i j, a = G.lift (.arrive i j) := by
            by_contra n
            have : strange κ (G.name a) = true := decide_eq_true ⟨a, rfl, mt (ok a).1 z, fun i j e => n ⟨i, j, e⟩⟩
            simpa [this] using hs.1
          by_cases b : i < σ.procs.length ∧ j < σ.net.length
          exacts [go (.inr ⟨(i, j), b, rfl⟩), by rw [s.absent t σ i j b]; exact .inl h]
      exact reach_mono (by omega) (ih _ hc' hs' next r hr)
theorem fitting (s : Sound G) : Fitting G := by
  intro φ F a
  let sent : Act ℕ (V L) → Option (Msg ℕ (V L)) := fun | .inject _ _ m => some m | _ => none
  let all := (reach_finite (F := F) s a).toFinset.toList.flatMap (·.net.map (·.x.2)) ++ F.toList.filterMap fun b => sent (G.base b)
  have le {m} (h : m ∈ all) : (φ.write m).length ≤ (all.map fun m => (φ.write m).length).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem h)
  refine ⟨_, fun b h pid q m e => le (List.mem_append_right _ (List.mem_filterMap.2 ⟨_, Finset.mem_toList.2 h, by rw [e]⟩)),
    fun S 𝒜 h => ?_⟩
  rw [chance_eq, ENNReal.toReal_eq_zero_iff]
  refine .inl (le_zero_iff.1 (mean_le _ fun t ht => mean_le _ fun r hr => (ind_neg fun ⟨y, m, _, _, n⟩ =>
    n ((sized φ _ _ _).1 _ _ (le_min (le ?_) (le ?_)))).le))
  all_goals
    have := reach_run (F := F) s (by simp) ht _ (h _).1 (h _).2 (m := 0) rfl r hr
    rw [Nat.zero_add] at this
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨r.2, by simpa using this, List.mem_map_of_mem m⟩)
theorem framed (s : Sound G) : Framed G := ⟨grows, carries s, played s, sized, fitting s⟩
end Gyre.Async.Links
