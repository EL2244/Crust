import MoulinHelped.Sealed.OnBytes.Keys.Witness.StoresTable
import MoulinHelped.Sealed.OnBytes.Keys.Witness.StoresForms
/-! # The network makes the machines store -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send pairOf)
open MoulinHelped.ByteMove.Two (Tri Sit tb zeros commonOf privateOf listOf handOf sumOf Plain ownOf outOf)
open MoulinHelped.Fast.Witness (mk0D_ok)
open MoulinHelped.ByteMove.Two (trio_on0 trio_ok)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)

/-- The state after the bids l. -/
def after (o : (z : Octet Tri) → Octet.Ans Tri z) (l : List (Sit × Bid)) (c : Board) : Board := (eval o ((sending site kem l).serve rule.answer c)).2
theorem after_cons (o x l) (c : Board) : after o (x :: l) c = after o l (eval o (rule.answer (.step x.1 0 (.inr x.2)) c)).2 :=
  congrArg Prod.snd (eval_bind o (rule.answer (.step x.1 0 (.inr x.2)) c) fun r => (sending site kem l).serve rule.answer r.2)
theorem after_snoc (o l x) (c : Board) : after o (l ++ [x]) c = (eval o (rule.answer (.step x.1 0 (.inr x.2)) (after o l c))).2 := by
  induction l generalizing c with
  | nil => exact after_cons ..
  | cons y l ih => rw [List.cons_append, after_cons, ih, after_cons]
abbrev seen (c : Board) : Log (layered W) := (RealKem.plain (asRead c)).log
theorem seen_add (c : Board) (i b y st sh) : seen ⟨c.log.add (.step i 0 (.inr b) y []), st, sh⟩ = (seen c).add (.step i 0 (.inr (.copy 0 0)) y []) := rfl
/-- Each party stands at its level. -/
structure Stands (S : Plot) (n : ℕ) (D : Finset Sit) (c : Board) : Prop where
  (clear : Clear c) (desk : ∀ j, Desked S (lvl n D j) j (c.state j).1.2)
  marks : ∀ i run x y l, .step i run x y l ∈ (seen c).events → x = .inr (.copy 0 0) ∧ ∀ z ∈ y.mark, z.1 = tK ∧ z.2.1 = 0
  line : ∀ j, (ages (seen c) j 0).Nodup ∧ ∀ k ∈ ages (seen c) j 0, k + 1 < lvl n D j
  stored : (∃ j, lvl n D j = 32) → Stored (seen c) S.key
theorem ages_add (w : Log (layered W)) (i x) (y : Said Tri) (j) {k : Option ℕ} (h : y.mark = k.map (tK, 0, ·)) :
    ages (w.add (.step i 0 x y [])) j 0 = (if i = j then k.toList else []) ++ ages w j 0 := by
  obtain ⟨_, _, _, _, _⟩ := y
  dsimp only at h; subst h
  cases k <;> by_cases u : i = j <;> simp [ages, Log.add, u]
theorem Stands.step {S : Plot} {n D c j} (h : Stands S n D c) (hj : j ∉ D) {b} {y : Said Tri} {d u} (cl : Clear ⟨c.log.add (.step j 0 (.inr b) y []), update c.state j (((0, 0), d), u), c.shared⟩)
    (d₁ : Desked S (n + 1) j d) (d₂ : y.mark = if n = 0 then none else some (tK, 0, n - 1)) (d₃ : n = 31 → y.stored = some S.key) :
    Stands S n (insert j D) ⟨c.log.add (.step j 0 (.inr b) y []), update c.state j (((0, 0), d), u), c.shared⟩ := by
  have ag (i) := ages_add (seen c) j (.inr (.copy 0 0)) y i (k := if n = 0 then none else some (n - 1)) (by rw [d₂]; split_ifs <;> rfl)
  refine ⟨cl, fun i => ?_, fun i run x y l v => ?_, fun i => ?_, fun ⟨i, v⟩ => ?_⟩
  · by_cases v : i = j
    · subst v; dsimp only; rw [lvl_self, update_self]; exact d₁
    · dsimp only; rw [lvl_other v, update_of_ne v]; exact h.desk i
  · rcases List.mem_cons.1 v with v | v
    · cases v; refine ⟨rfl, fun z w => ?_⟩
      rw [d₂] at w; split_ifs at w <;> cases w; exact ⟨rfl, rfl⟩
    · exact h.marks _ _ _ _ _ v
  · rw [seen_add, ag]
    obtain ⟨l₁, l₂⟩ := h.line i
    by_cases v : j = i
    · subst v
      rw [lvl_out hj] at l₂; rw [if_pos rfl, lvl_self]
      split_ifs with w
      · exact ⟨l₁, fun k x => by have := l₂ k x; omega⟩
      · exact ⟨List.nodup_cons.2 ⟨fun x => by have := l₂ _ x; omega, l₁⟩, fun k x => (List.mem_cons.1 x).elim (fun _ => by omega) fun x => by have := l₂ k x; omega⟩
    · rw [if_neg v, lvl_other (Ne.symm v)]; exact ⟨l₁, l₂⟩
  · by_cases w : i = j
    · subst w; rw [lvl_self] at v
      exact ⟨i, 0, _, _, [], .head _, d₃ (by omega)⟩
    · rw [lvl_other w] at v
      obtain ⟨k, run, x, y, l, t, t'⟩ := h.stored ⟨i, v⟩
      exact ⟨k, run, x, y, l, .tail _ t, t'⟩
theorem stands_start (S : Plot) : Stands S 0 ∅ start := by
  have lv (j) : lvl 0 ∅ j = 0 := lvl_out (notMem_empty j)
  refine ⟨⟨fun _ h => (nomatch h), fun _ => rfl, fun _ => rfl, fun _ _ h => (nomatch h)⟩, fun j => ?_, fun _ _ _ _ _ h => (nomatch h),
    fun _ => ⟨List.nodup_nil, fun _ h => (nomatch h)⟩, fun ⟨j, h⟩ => by rw [lv] at h; cases h⟩
  rw [lv]; exact ⟨rfl, fun _ => rfl, rfl, fun _ h => by omega, (if_pos (by omega)).mpr rfl⟩
theorem Stands.ends {S : Plot} {c : Board} (h : Stands S 32 ∅ c) : Budget (seen c) ∧ Capped (seen c) ∧ Stored (seen c) S.key ∧ ¬ RealKem.Twice kem W (asRead c) ∧
    ∀ i, ∃ r ∈ ((RealKem.plain (asRead c)).state i).2.records, r.1 = S.key := by
  let j₀ : Sit := ⟨0, by decide⟩
  have lv (j) : lvl 32 ∅ j = 32 := lvl_out (notMem_empty j)
  have ran {t rid} (v : Ran (seen c) t rid) : t = tK ∧ rid = 0 := let ⟨_, _, _, _, _, _, m, e⟩ := v; (h.marks _ _ _ _ _ m).2 _ e
  refine ⟨fun t rid v => ?_, ⟨⟨?_, ?_⟩, fun _ _ _ _ _ _ v => nomatch (h.marks _ _ _ _ _ v).1⟩, h.stored ⟨j₀, lv _⟩, fun ⟨i, _, x, u, y, v, _, w⟩ => ?_, fun i => ?_⟩
  · obtain ⟨rfl, rfl⟩ := ran v
    refine ⟨j₀, mem_union_left _ (by rw [show tK.parties = univ from trio_on0]; exact mem_univ _), fun u => ?_, (h.line _).1⟩
    obtain ⟨e, u, w⟩ := List.mem_map.1 u
    obtain ⟨e', u', rfl⟩ := List.mem_map.1 u
    cases e' with
    | step => cases w
    | corrupt => cases w; exact h.clear.clean _ u'
  · exact (Set.ncard_le_ncard (t := {0}) fun rid v => by obtain ⟨_, v⟩ := v; exact (ran v).2).trans (by rw [Set.ncard_singleton]; decide)
  · exact (Set.ncard_le_ncard (t := ∅) fun rid v => by obtain ⟨_, _, _, v⟩ := v; exact nomatch (ran v).1).trans (by rw [Set.ncard_empty]; exact Nat.zero_le _)
  · exact w ((h.clear.made i x u).trans (h.clear.made i y v).symm)
  · obtain ⟨r, e⟩ := (if_neg (by rw [lv]; omega)).mp (h.desk i).2.2.2.2
    exact ⟨(S.key, _, r), List.mem_map.2 ⟨_, e ▸ List.mem_singleton_self _, rfl⟩, rfl⟩
theorem bid_may (S : Plot) (n j c) : May S.key c j (.inr (bid S n j)) := by unfold bid; split_ifs; exacts [.inl rfl, .inr (.inl ⟨_, _, rfl⟩)]
theorem order_bid (S : Plot) (n j) : orderBy S.key (.inr (bid S n j)) = .inr (orderOf (bid S n j)) := by unfold bid; split_ifs <;> rfl
/-- The bids up to level N, three for each level, at a table that answers calmly. -/
theorem stands_len {S : Plot} (ok : S.Ok) {T' : Table Tri} {ι : Type} {o : ι → (z : Octet Tri) → Octet.Ans Tri z}
    (tb : ∀ m, ∃ γ, ∃ a : (i : Sit) → (x : Wish Tri) → x.Ans, Valued γ S.g S.T T' ∧ (∀ i, Calm γ S.T i (a i)) ∧
      ∀ (c : Board) i x, Clear c → May S.key c i x → let y := eval (a i) ((c.state i).1.2.step i W (orderBy S.key x))
        ∃ u, let c' : Board := ⟨c.log.add (.step i 0 x y.1 []), update c.state i (((0, 0), y.2), u), c.shared⟩
          eval (o m) (rule.answer (.step i 0 x) c) = (some (y.1, []), c') ∧ Clear c') :
    ∀ N ≤ 32, ∃ l : List (Sit × Bid), l.length ≤ 3 * N + #(∅ : Finset Sit) ∧ (∀ x ∈ l, ∃ n < 32, x.2 = bid S n x.1) ∧ ∀ m, Stands S N ∅ (after (o m) l start) :=
  all_rounds (N := 32) (P := fun n D => ∃ l : List (Sit × Bid), l.length ≤ 3 * n + #D ∧ (∀ x ∈ l, ∃ n < 32, x.2 = bid S n x.1) ∧ ∀ m, Stands S n D (after (o m) l start))
    (fun n hn D j hj ⟨l, ln, s, h⟩ => ⟨l ++ [(j, bid S n j)], (by rw [List.length_append, List.length_singleton, card_insert_of_notMem hj]; omega), fun x u => (List.mem_append.1 u).elim (s x) fun u => ⟨n, hn, by rw [List.mem_singleton.1 u]⟩, fun m => by
      obtain ⟨γ, a, v, q, st⟩ := tb m
      have h := h m
      rw [after_snoc]
      generalize after (o m) l start = c at h ⊢
      obtain ⟨u, e, cl⟩ := st c j (.inr (bid S n j)) h.clear (bid_may ..)
      have dk := h.desk j; rw [lvl_out hj] at dk
      obtain ⟨d₁, d₂, d₃⟩ := steps ok formPart v (q j) hn dk
      rw [order_bid] at e cl
      dsimp only
      rw [e]
      exact h.step hj cl d₁ d₂ d₃⟩)
    (fun n _ ⟨l, ln, s, h⟩ => ⟨l, (by have c : #(univ : Finset Sit) = 3 := (by decide); rw [c] at ln; rw [card_empty]; omega), s, fun m => ⟨(h m).clear, fun j => lvl_next n j ▸ (h m).desk j, (h m).marks, fun j => lvl_next n j ▸ (h m).line j,
      fun ⟨j, v⟩ => (h m).stored ⟨j, lvl_next n j ▸ v⟩⟩⟩)
    ⟨[], Nat.zero_le _, nofun, fun _ => stands_start S⟩
theorem stands_at {S : Plot} (ok : S.Ok) {T' : Table Tri} {ι : Type} {o : ι → (z : Octet Tri) → Octet.Ans Tri z}
    (tb : ∀ m, ∃ γ, ∃ a : (i : Sit) → (x : Wish Tri) → x.Ans, Valued γ S.g S.T T' ∧ (∀ i, Calm γ S.T i (a i)) ∧
      ∀ (c : Board) i x, Clear c → May S.key c i x → let y := eval (a i) ((c.state i).1.2.step i W (orderBy S.key x))
        ∃ u, let c' : Board := ⟨c.log.add (.step i 0 x y.1 []), update c.state i (((0, 0), y.2), u), c.shared⟩
          eval (o m) (rule.answer (.step i 0 x) c) = (some (y.1, []), c') ∧ Clear c') :
    ∀ N ≤ 32, ∃ l : List (Sit × Bid), (∀ x ∈ l, ∃ n < 32, x.2 = bid S n x.1) ∧ ∀ m, Stands S N ∅ (after (o m) l start) := fun N h =>
  let ⟨l, _, a, b⟩ := stands_len ok tb N h; ⟨l, a, b⟩
set_option exponentiation.threshold 2100 in
theorem tri_fits : Fits Tri (2 ^ 128 + 4 * (2 ^ 59 - 3)) ((2 ^ 59 - 3) + Tri.n) :=
  ⟨⟨trio_ok, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [Keys.moves, ByteMove.Two.trio]⟩, by norm_num [Keys.own, ByteMove.Two.trio]⟩
theorem kem_sized : RealKem.Sized kem := fun _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate])
theorem stores : Stores := by
  obtain ⟨S, ok⟩ := plot
  obtain ⟨f, e, tb⟩ := tablePart S.g S.T S.T S.key
  obtain ⟨l, ln, -, h⟩ := stands_len ok (o := tableAt S.g f e) (fun m => let ⟨γ, a, v, q, _, st⟩ := tb m; ⟨γ, a, v, q, st⟩) 32 le_rfl
  refine ⟨Tri, site, kem, S.g, f, e, l, S.key, trio_ok, kem_sized, MoulinHelped.ByteMove.Wit.plain_fail, trio_on0, rfl, rfl, tri_fits, ln, fun m => ?_⟩
  obtain ⟨_, a, -, -, mem, -⟩ := tb m
  exact ⟨_, mem _, (h m).ends⟩
end MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
