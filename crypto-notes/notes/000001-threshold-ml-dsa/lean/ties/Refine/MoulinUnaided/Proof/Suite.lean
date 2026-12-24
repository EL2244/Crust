import Refine.MoulinUnaided.Statement.Suite
import Refine.MoulinUnaided.Proof.Cut
import Common.Laws
/-! # The primitives of Common.Channels on the code's bytes -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Common Common.Channels _root_.Moulin _root_.MoulinUnaided Classical

variable {O : Calls} {Γ : Suite rounds} {K : ℕ → Γ.K} {G : ℕ × ℕ → ℕ → Γ.Rnd → Γ.Fp × Γ.W} {α β : Type}
theorem run_bind (p : Γ.Code α) (k : α → Γ.Code β) : run K G (p >>= k) = (run K G p).bind fun a => run K G (k a) := by
  show run K G (p.bind k) = _
  induction p with
  | ret a => rfl
  | draw p k _ => rfl
  | ask x k ih => cases x <;> first | exact ih _ | rfl
theorem run_map (f : α → β) (p : Γ.Code α) : run K G (f <$> p) = (run K G p).map f := by
  rw [map_eq_pure_bind, run_bind]; cases run K G p <;> rfl
theorem run_mapM (f : ℕ → Γ.Code α) (g : ℕ → α) (h : ∀ j, run K G (f j) = some (g j)) (l : List ℕ) :
    run K G (l.mapM f) = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.mapM_cons, run_bind, h, Option.bind_some, run_bind, ih]; rfl

variable {B : Built O Γ} {ch i S v}
theorem Built.Sees.lt (h : B.Sees ch K i S v) : ch.place < (S.sort (· ≤ ·)).length := (List.getElem?_eq_some_iff.1 h.place).1
theorem Built.Sees.others (h : B.Sees ch K i S v) : (S.erase i).sort (· ≤ ·) =
    (ch.parties.others .signers ch.place).map fun p => (S.sort (· ≤ ·)).getD p 0 := by
  have nd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup _
  obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.1 h.place
  have e1 : (S.erase i).sort (· ≤ ·) = (S.sort (· ≤ ·)).erase i := by
    refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm) (Finset.pairwise_sort ..)
      ((Finset.pairwise_sort S _).sublist List.erase_sublist) ?_
    rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup ..) (nd.erase _)]
    intro a; simp [nd.mem_erase_iff]
  have n : ch.parties.signers.length = (S.sort (· ≤ ·)).length := by simp [h.count]
  have e2 : (List.range ch.parties.signers.length).erase ch.place = (List.range ch.parties.signers.length).eraseIdx ch.place := by
    have := (List.nodup_range (n := ch.parties.signers.length)).erase_getElem ch.place (by simpa [n] using hl)
    simpa using this
  rw [e1, ← e, nd.erase_getElem, Parties.others, Parties.places, e2, ← List.eraseIdx_map, n]
  congr 1
  exact List.ext_getElem (by simp) fun j h1 _ => by simp [List.getElem?_eq_getElem h1]
theorem Built.Sees.peer (h : B.Sees ch K i S v) {p} (hp : p ∈ ch.parties.others .signers ch.place) :
    (S.sort (· ≤ ·))[p]? = some ((S.sort (· ≤ ·)).getD p 0) ∧ p ≠ ch.place ∧
      (ch.place < p ↔ i < (S.sort (· ≤ ·)).getD p 0) ∧ (p < ch.place ↔ (S.sort (· ≤ ·)).getD p 0 < i) := by
  obtain ⟨ne, hp⟩ := (List.nodup_range.mem_erase_iff).1 hp
  have hp : p < (S.sort (· ≤ ·)).length := by simpa [← h.count] using List.mem_range.1 hp
  obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.1 h.place
  have m := (S.sortedLT_sort).strictMono_get
  rw [List.getD_eq_getElem _ _ hp, ← e]
  exact ⟨List.getElem?_eq_getElem hp, ne, (m.lt_iff_lt (a := ⟨_, hl⟩) (b := ⟨_, hp⟩)).symm,
    (m.lt_iff_lt (a := ⟨_, hp⟩) (b := ⟨_, hl⟩)).symm⟩
theorem zero_wired {M : Type} [AddCommGroup M] (h : B.Sees ch K i S v) {n} (f : M →+ (Fin n → Fp)) (read : Γ.Stream → M) (l)
    {s input} (law : ∀ k a b, f (read (Γ.F k (l, a, b, Γ.digest v))) = filled P n (O.prf (B.key k) (purpose s)
      ([(B.seen (Γ.digest v)).number a, (B.seen (Γ.digest v)).number b] ++ input))) :
    ∃ y, run K G (Suite.zeroShare i read l v S) = some y ∧ f y = ch.zero O s input P n := by
  refine ⟨_, by rw [Suite.zeroShare, run_map, run_mapM _ _ fun j => by rw [run_map]; rfl]; rfl, ?_⟩
  simp only [Chan.zero, h.party, if_true]
  rw [h.others, map_list_sum, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  obtain ⟨h1, ne, h2, h3⟩ := h.peer hp
  obtain ⟨k1, n1⟩ := h.peers _ _ h1
  obtain ⟨-, n2⟩ := h.peers _ _ h.place
  simp only [Function.comp, Suite.hashed]
  rw [Chan.shared, k1]
  by_cases c : ch.place < p
  · have c' := h2.1 c
    rw [min_eq_left c.le, max_eq_right c.le, ← n1, ← n2, if_pos c, if_pos c', min_eq_left c'.le, max_eq_right c'.le, law]
  · have c1 : p < ch.place := by omega
    have c' := h3.1 c1
    rw [min_eq_right c1.le, max_eq_left c1.le, ← n1, ← n2, if_neg c, if_neg c'.not_gt, min_eq_right c'.le, max_eq_left c'.le,
      map_neg, law]
theorem tags_wired (h : B.Sees ch K i S v) (l) {title x} (law : ∀ k a b, B.tag (Γ.F k (l, a, b, Γ.digest v)).2.2 =
      (O.prf (B.key k) (purpose "echo") [title, (B.seen (Γ.digest v)).number a, (B.seen (Γ.digest v)).number b,
        (B.seen (Γ.digest v)).dg, x]).first 32) :
    ∃ ts, run K G (Suite.tagsTo i l v S) = some ts ∧
      ts.map B.tag = (ch.parties.others .signers ch.place).map fun p => ch.tag O title ch.place p x := by
  refine ⟨_, by rw [Suite.tagsTo, run_mapM _ _ fun j => by rw [run_map]; rfl], ?_⟩
  rw [h.others, List.map_map, List.map_map]
  refine List.map_congr_left fun p hp => ?_
  obtain ⟨h1, -⟩ := h.peer hp
  obtain ⟨k1, n1⟩ := h.peers _ _ h1
  simp only [Function.comp, Suite.hashed, law, Chan.tag, if_true, k1, n1, (h.peers _ _ h.place).2, h.dg]
theorem tagged_wired (h : B.Sees ch K i S v) (hS : v.1.2 = S) (l tags) {title} {x : ℕ → Bytes}
    (law : ∀ k j a b, B.tag (Γ.F k (l j, a, b, Γ.digest v)).2.2 = (O.prf (B.key k) (purpose "echo") [title,
      (B.seen (Γ.digest v)).number a, (B.seen (Γ.digest v)).number b, (B.seen (Γ.digest v)).dg, x j]).first 32) :
    run K G (Suite.tagged i l v tags) = some (∀ p ∈ ch.parties.others .signers ch.place,
      B.tag (tags ((S.sort (· ≤ ·)).getD p 0)) = ch.tag O title p ch.place (x ((S.sort (· ≤ ·)).getD p 0))) := by
  rw [Suite.tagged, run_map, run_mapM _ (fun j => (Γ.F (K j) (l j, j, i, Γ.digest v)).2.2) fun j => by rw [run_map]; rfl, hS,
    Option.map_some, Suite.listOf, h.others, List.map_map, List.map_map, List.map_inj_left]
  refine congrArg some (propext (forall₂_congr fun p hp => ?_))
  obtain ⟨a, b, -⟩ := h.peer hp
  rw [Function.comp_apply, Function.comp_apply, ← B.tag_inj.eq_iff, law, Chan.tag, if_neg b, (h.peers _ _ a).1, (h.peers _ _ a).2,
    (h.peers _ _ h.place).2, h.dg, eq_comm]
theorem wired : Wired := by
  intro O Γ B K G ch i S v hG h s
  refine ⟨zero_wired h s.write _ _ fun k a b => B.pad k a b _, ?_,
    fun c => tags_wired h _ fun k a b => B.commitment k c a b _, fun r => tags_wired h _ fun k a b => B.opening k r a b _,
    fun c r tags hS => ⟨tagged_wired h hS _ _ fun k j a b => B.commitment k (c j) a b _,
      tagged_wired h hS _ _ fun k j a b => B.opening k (r j) a b _⟩, fun p j r hp => ?_⟩
  · exact zero_wired h coords.toLinearMap.toAddMonoidHom _ _ fun k a b => h.dg ▸ B.check k a b _
  · have e := hG (rounds.ctx v.1.1) j r
    simp only [h.context, (h.peers p j hp).2] at e
    simp only [s]
    refine ⟨fun δ => ?_, fun c => ?_⟩
    · have l : (packMod (List.ofFn (coords δ))).length = 17 := by rw [← B.enc, B.w_len]
      simp only [commit, l, ← e, B.add, B.enc]
    · rw [Suite.opened, run_map]
      show some _ = _
      have l : (B.fp c.1 ++ B.w c.2).length = 64 + 17 := by simp [B.fp_len, B.w_len]
      simp only [uncommit, ← e, l, true_and, List.take_left' (B.fp_len _), List.drop_left' (B.fp_len _), B.fp_inj.eq_iff]
      split_ifs
      · simp only [B.dec, B.sub]; rfl
      · rfl
end Refine.MoulinUnaided.Wire
