import Gyre.Party.Many.Proof.Couple
import Gyre.Party.Bridge.Proof.Win
/-! # The relation at the end -/
noncomputable section
namespace Gyre.Party.Many
variable [Width]
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup nodup_eraseDups)
open Gyre.Records.Typed (In Held Mark)
open Gyre.Party.Bridge (forall₂_left forall₂_sum)

omit [Width] in
theorem forall₂_find {α β : Type} {R : α → β → Prop} {P : α → Bool} {Q : β → Bool} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    (e : ∀ a b, R a b → P a = Q b) {a} (ha : l.find? P = some a) : ∃ b, l'.find? Q = some b ∧ R a b := by
  induction h with
  | nil => cases ha
  | cons r _ ih =>
    rw [List.find?_cons] at ha ⊢
    rw [← e _ _ r]
    split at ha
    · cases ha; exact ⟨_, rfl, r⟩
    · exact ih ha
omit [Width] in
theorem digest_back (e : Keyed.Digest) : digestOf (digestBytes e) = e := by
  funext i; exact (List.getD_eq_getElem _ _ (i.isLt.trans_eq (length_digestBytes e).symm)).trans (List.getElem_ofFn _)
variable {p : Setup} {κ : Fixed} {K : ℕ} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop}
  {gt : (x : In p (primitives p κ K)) → x.Out} {gp v z} {x : Drawn.State p} {d s b}
/-- Typed shares with one name have one key. -/
theorem Titled.key {l} {a a' : Held p (primitives p κ K)} (h : Titled gt gp l a) (h' : Titled gt gp l a') (D : Distinct l) (e : a.name = a'.name) :
    a.rho = a'.rho ∧ a.t = a'.t := by
  obtain ⟨k, u, len, n⟩ := h; obtain ⟨k', u', len', n'⟩ := h'
  have := (List.append_inj (D _ n _ n' (congrArg digestBytes e)) (by simp [len, len'])).2
  obtain ⟨r, t⟩ := List.append_inj (List.cons.inj (D _ k _ k' this)).2 (by simp only [List.length_ofFn])
  exact ⟨List.ofFn_injective r, List.ofFn_injective (pack_inj.1 t)⟩
theorem born_le (hm : Mirror H E Ends gt gp v z x d s b) : s.born.length ≤ (x.born Drawn.log).length := by
  obtain ⟨l, nd, sub, rel⟩ := hm.first
  unfold Gyre.Records.Typed.State.born
  rw [← List.toFinset_card_of_nodup (nodup_eraseDups _), State.born, ← List.toFinset_card_of_nodup (List.nodup_dedup _)]
  refine (Finset.card_le_card (t := (((x.opened Drawn.log).filterMap fun e => match e.1 with | .keygen _ => some e.2.1 | _ => none).dedup.toFinset).image
    digestOf) fun a ha => ?_).trans Finset.card_image_le
  simp only [List.mem_toFinset, List.mem_eraseDups, List.mem_filterMap, List.mem_reverse] at ha
  obtain ⟨e, he, ea⟩ := ha
  obtain ⟨n, hk⟩ : ∃ n, e.job = .keygen n := by revert ea; cases e.job <;> simp
  obtain ⟨e', he', k, sid, -, -⟩ := forall₂_left rel e (List.mem_filter.2 ⟨he, by rw [hk]; rfl⟩)
  rw [hk] at ea k; cases ea
  obtain ⟨n', hk'⟩ : ∃ n, e'.1 = .keygen n := by revert k; cases e'.1 <;> simp [jobOf]
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_dedup, List.mem_filterMap]
  exact ⟨e'.2.1, ⟨e', sub e' he', by rw [hk']⟩, sid.symm⟩
theorem sum_le (hm : Mirror H E Ends gt gp v z x d s b) : (s.first.map (·.count)).sum ≤ ((x.opened Drawn.log).map (·.2.2.2)).sum := by
  obtain ⟨l, nd, sub, rel⟩ := hm.first
  have zero (P : Mark → Bool) (L : List Mark) (h : ∀ e ∈ L, ¬ P e → e.count = 0) : (L.map (·.count)).sum = ((L.filter P).map (·.count)).sum := by
    induction L with
    | nil => rfl
    | cons e L ih =>
      have := ih fun e he => h e (.tail _ he)
      by_cases c : P e
      · rw [List.filter_cons_of_pos c, List.map_cons, List.sum_cons, this, List.map_cons, List.sum_cons]
      · rw [List.filter_cons_of_neg c, List.map_cons, List.sum_cons, h e (.head _) c, this, Nat.zero_add]
  refine ((zero _ _ fun e he c => (hm.counts e he).1 ?_).trans (forall₂_sum rel fun a b r => r.2.2.2)).trans_le ?_
  · revert c; cases e.job <;> simp
  obtain ⟨l', perm, sl⟩ := List.subperm_of_subset nd sub
  rw [← (perm.map fun b : Job × Bytes × Bytes × ℕ => b.2.2.2).sum_eq]
  exact (sl.map _).sum_le_sum fun _ _ => Nat.zero_le _
/-- An excuse among the typed parties is an excuse on bytes. -/
theorem excused {z : Ring p (primitives p κ K)} (r : Rooted gt gp v z) (hm : Mirror H E Ends gt gp v z.toSeeds x d s b) {root m}
    (h : s.Excused root m) : x.Excused κ v.ids (seen κ gt gp) (·.sharing) (digestBytes root) m := by
  obtain ⟨k, hk, rfl, fit, many⟩ := h
  by_cases en : Ends k.1.rho
  swap
  · have none : #{j ∈ k.1.record.com.members | (j, k.1.committee, (k.1.rho, k.1.t), m) ∈ s.approved} = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ a => en (hm.approved _ _ _ _ a).2.1)
    have := (hm.sound k hk).1.2.1
    have := (hm.sound k hk).2 fit
    rw [Reshare.Committee.Fit] at this
    omega
  obtain ⟨h, hh, M⟩ := forall₂_left hm.shares.flip k (List.mem_filter.2 ⟨hk, decide_eq_true en⟩)
  refine ⟨h, hh, M.root.1, M.root.2.2 fit, ?_⟩
  have pub (j) (_ : j ∉ p.C) : z.public j = (identity κ v.ids j []).vk := congrArg Prod.fst (r.id j)
  rw [← M.record.T, ← rec_foreign M.record.seatable pub, ← M.record.eq]
  refine many.trans (Nat.add_le_add_left (card_le_card fun j hj => ?_) _)
  obtain ⟨mem, a⟩ := mem_filter.1 hj
  obtain ⟨hC, -, a⟩ := hm.approved _ _ _ _ a
  refine mem_filter.2 ⟨mem_univ _, hC, ?_, by dsimp only; rw [M.names.2.1, M.key.1]; exact a⟩
  have := mem_all.1 (M.record.mem.1 mem)
  rw [← pub j hC, ← M.record.honest mem hC, List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _
theorem wins : Wins := by
  intro p κ K H E Ends gt gp v z x d s b NG N y r hm hw
  by_cases ht : d.twin = true
  · exact .inr (.inr ht)
  rcases hw with hc | ⟨h, hh, acc, fit, whole, fresh, born, sum⟩
  · exact .inr (.inl (hm.twin hc))
  have D := hm.kept.2 (by simpa using ht)
  obtain ⟨k', hk', M'⟩ := forall₂_left hm.shares h (List.mem_of_find?_eq_some hh)
  have name : y.1 = digestBytes k'.1.name := by
    have := List.find?_some (Option.mem_def.1 hh)
    rw [M'.key.1] at this; exact (of_decide_eq_true this).symm
  obtain ⟨k, hk, M⟩ := forall₂_find (Q := fun k => k.1.name = digestOf y.1) hm.shares (fun a b R => by
    rw [R.key.1, name, digest_back]; exact decide_eq_decide.2 digestBytes_inj) hh
  have first : s.disk.find? (·.1.name = digestOf y.1) = some k := by
    rw [← hk, List.find?_filter]
    refine List.find?_congr fun a ha => ?_
    by_cases e : a.1.name = digestOf y.1
    · have := ((hm.kept.1 a ha).key (hm.kept.1 k' (List.mem_filter.1 hk').1) D (by rw [e, name, digest_back])).1
      simpa [e, this] using (List.mem_filter.1 hk').2
    · simp [e]
  refine .inl ⟨k, first, by rw [M.key.1] at acc; exact acc, M.root.2.1 fit, fun e he root brk => whole ?_,
    fun ex => fresh (M.root.1 ▸ excused r hm ex), (born_le hm).trans born, (sum_le hm).trans sum⟩
  rw [M.root.1, ← root]
  exact (hm.counts e he).2 brk
end Gyre.Party.Many
