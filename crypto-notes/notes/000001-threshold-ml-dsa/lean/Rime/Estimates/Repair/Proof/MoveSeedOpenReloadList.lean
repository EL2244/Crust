import Rime.Estimates.Repair.Proof.KeyGeneration.ShellFourBytes
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellRunList
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Moves.Seed.Open
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {α β ι : Type}
theorem nodup_held (q : Party G) : (held q).Nodup := (Still.Keygen.Shell.On.nodup_parts G).filter _
theorem not_mem_of_held {q : Party G} {C : PieceSet G} (h : C ∈ held q) : q ∉ C.1 := by
  simp only [held, List.mem_filter, decide_eq_true_eq] at h; exact h.2
theorem zip_idx [BEq α] [LawfulBEq α] : ∀ {l : List α} {ys : List β}, l.Nodup → ∀ {a : α} {y : β}, (a, y) ∈ l.zip ys →
    ys[l.idxOf a]? = some y
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | b :: l, z :: ys, nl, a, y, h => by
    rw [List.zip_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp
    · have ha : a ∈ l := (List.of_mem_zip h).1
      have hne : ¬ b = a := fun e => (List.nodup_cons.1 nl).1 (e ▸ ha)
      rw [List.idxOf_cons_ne _ hne]; simpa using zip_idx (List.nodup_cons.1 nl).2 h
theorem map_idx [BEq α] [LawfulBEq α] (d : β) : ∀ {l : List α} {ys : List β}, l.Nodup → ys.length = l.length →
    l.map (fun a => ys.getD (l.idxOf a) d) = ys
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | b :: l, z :: ys, nl, h => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nl
    simp only [List.map_cons, List.idxOf_cons_self, List.getD_cons_zero, List.cons.injEq, true_and]
    refine (List.map_congr_left fun a ha => ?_).trans (map_idx d n2 (by simpa using h))
    have hne : ¬ b = a := fun e => n1 (e ▸ ha)
    rw [List.idxOf_cons_ne _ hne, List.getD_cons_succ]
theorem mapM_congr' {l : List ι} {F F' : ι → Option β} (h : ∀ i ∈ l, F i = F' i) : l.mapM F = l.mapM F' := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.mapM_cons, List.mapM_cons, h i (List.mem_cons_self ..), ih fun j hj => h j (List.mem_cons_of_mem _ hj)]
theorem found_sub {q : Party G} {ys : List Key} (hy : ys.length = (held q).length) {L : List (PieceSet G × Key)}
    (hL : ∀ p ∈ L, p ∈ (held q).zip ys) {xs : List Key} (h : found q L = some xs) : xs = ys := by
  obtain ⟨len, at'⟩ := Still.Keygen.Shell.Four.mapM_at h
  have e : (held q).map (fun C => xs.getD ((held q).idxOf C) 0) = (held q).map (fun C => ys.getD ((held q).idxOf C) 0) := by
    refine List.map_congr_left fun C hC => ?_
    obtain ⟨y, hf, hx⟩ := at' C hC
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hf
    have pm := List.mem_reverse.1 (List.mem_of_find?_eq_some hp)
    have pC : p.1 = C := by simpa using List.find?_some hp
    have hz := zip_idx (nodup_held q) (pC ▸ hL p pm : (C, p.2) ∈ (held q).zip ys)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hx, hz]
  rwa [map_idx 0 (nodup_held q) len, map_idx 0 (nodup_held q) hy] at e
theorem found_zip {q : Party G} {ys : List Key} (hy : ys.length = (held q).length) : found q ((held q).zip ys) = some ys := by
  unfold found
  rw [mapM_congr' (F' := fun C => some (ys.getD ((held q).idxOf C) 0)) fun C hC => ?_, Still.Keygen.Shell.mapM_some,
    map_idx 0 (nodup_held q) hy]
  have hi : (held q).idxOf C < (held q).length := List.idxOf_lt_length_iff.2 hC
  have hi' : (held q).idxOf C < ((held q).zip ys).length := by simp [hy, hi]
  have mem : ((held q).zip ys)[(held q).idxOf C] ∈ ((held q).zip ys).reverse := List.mem_reverse.2 (List.getElem_mem hi')
  have e1 : (((held q).zip ys)[(held q).idxOf C]).1 = C := by simp [List.getElem_zip, List.getElem_idxOf hi]
  have hs : ((((held q).zip ys).reverse).find? fun x => decide (x.1 = C)).isSome := List.find?_isSome.2 ⟨_, mem, by simp [e1]⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hs
  have pm := List.mem_reverse.1 (List.mem_of_find?_eq_some hp)
  have pC : p.1 = C := by simpa using List.find?_some hp
  have pm' : (C, p.2) ∈ (held q).zip ys := by rw [← pC]; exact pm
  rw [hp, Option.map_some, List.getD_eq_getElem?_getD, zip_idx (nodup_held q) pm']; rfl
theorem passed_sub {l : List (PieceSet G × Key)} {ok : List Bool} : ∀ p ∈ passed l ok, p ∈ l := fun p h => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  exact (List.of_mem_zip (List.mem_filter.1 hx).1).1
theorem passed_all {l : List (PieceSet G × Key)} {f : PieceSet G × Key → Bool} (hf : ∀ p ∈ l, f p = true) : passed l (l.map f) = l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have e := ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
    unfold passed at e ⊢
    simp only [List.map_cons, List.zip_cons_cons, List.filter_cons, hf p (List.mem_cons_self ..), ite_true, e]
end Rime.Estimates.Repair.Moves.Seed.Open
