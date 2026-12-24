import Refine.Frazil.Proof.Garble.Pure.Walk
/-! # True seeds open the keys -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.Mldsa (read Gives)
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.small (Modulus)
open seed_engine (Abort)
variable {p : Profile}

theorem zipIdx_flatMap {α β : Type} (l : List α) (F : α × ℕ → List β) (G : α → List β) (h : ∀ i (hi : i < l.length), F (l[i], i) = G l[i]) :
    l.zipIdx.flatMap F = l.flatMap G := by
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  exact List.ext_getElem (by simp) fun i h1 _ => by simpa using h i (by simpa using h1)
theorem erase_range_get {n g l : ℕ} (hg : g < n) (hl : l < n) (ne : l ≠ g) :
    ∃ h : (if g < l then l - 1 else l) < ((List.range n).erase g).length, ((List.range n).erase g)[if g < l then l - 1 else l] = l := by
  have e : (List.range n).erase g = (List.range n).eraseIdx g := by
    rw [List.erase_eq_eraseIdx_of_idxOf (i := g)]
    have := (List.nodup_range (n := n)).idxOf_getElem g (by simpa)
    rwa [List.getElem_range] at this
  rw [e]
  refine ⟨by rw [List.length_eraseIdx_of_lt (by simpa), List.length_range]; split <;> omega, ?_⟩
  rw [List.getElem_eraseIdx]
  split <;> split <;> rw [List.getElem_range] <;> omega
@[simp] theorem partOf_len (nm : Bytes) (g l b : ℕ) (key : Bytes) : (partOf nm g l b key).length = 32 := by simp [partOf, short]
@[simp] theorem seed_len (x : Garbling) (a b : ℕ) : (x.seed a b).length = 32 := by simp [Garbling.seed]
theorem bundle_len (x : Garbling) (a b : ℕ) (h : x.me < x.p.n.val) : (x.bundle a b).length = 32 * (x.p.n.val - 1) := by
  rw [Garbling.bundle, bundled, under_len, flatMap_len (n := 32) fun _ _ => by simp, List.length_erase_of_mem (List.mem_range.2 h),
    List.length_range]
/-- Bundle b in what a garbler has sent. -/
theorem bundle_in (x : Garbling) (h : InTwo x.p) {a b : ℕ} {y : Bytes} (hb : b < 2) (hm : x.me < x.p.n.val) (hg : (x.garblers a).testBit x.me)
    (e : x.sent a = some y) : chunk (32 * (x.p.n.val - 1)) ((y.take (garbledBytes x.p)).drop (tableBytes x.p)) b = x.bundle a b := by
  rw [Garbling.sent, if_pos hg, Option.map_eq_some_iff] at e
  obtain ⟨⟨T, keys⟩, e, rfl⟩ := e
  have l := (tables_sizes h e).1
  have l0 := bundle_len x a 0 hm
  have l1 := bundle_len x a 1 hm
  rw [List.take_left' (by simp only [List.length_append, l, l0, l1, garbledBytes]; omega), List.append_assoc, List.drop_left' l]
  interval_cases b
  · rw [chunk_left _ (by omega), chunk_self l0]
  · rw [← Nat.add_zero 1, chunk_right _ _ (by omega), chunk_self l1]

theorem seedsOpen_holds : SeedsOpen := by
  intro p h x parts τ a nm L b hb hx e
  unfold keepParts at e
  dsimp only at e
  split at e
  case isFalse => cases e
  rename_i c
  obtain rfl := Except.ok.inj e
  have hG := h.garblers τ a
  have gx : ∀ j < p.n.val, (x j).garblers a = garblers p τ a := fun j hj => by
    obtain ⟨e1, -, -, e4, -⟩ := hx j hj
    rw [Garbling.garblers, e1, e4]
  refine List.map_congr_left fun l hl => ?_
  have hl := List.mem_range.1 hl
  obtain ⟨-, m, n, -, -, s⟩ := hx l hl
  rw [Garbling.key, n, m, gx l hl]
  refine congrArg _ (zipIdx_flatMap _ _ _ fun i hi => ?_)
  have sd := chunk_flatMap (n := 32) (fun g => (x g).seed a b) [] _ i hi fun _ _ => seed_len ..
  have mem := List.getElem_mem hi
  have gl : ((rising (garblers p τ a)).map (parts[·]!.take (garbledBytes p)))[i]! = parts[(rising (garblers p τ a))[i]]!.take (garbledBytes p) := by
    simp [hi]
  rw [List.append_nil] at sd
  dsimp only
  rw [sd, gl]
  generalize (rising (garblers p τ a))[i] = g at mem ⊢
  have hg := rising_lt hG.1 mem
  by_cases d : l = g
  · rw [if_pos d, if_pos d.symm, d]
  · obtain ⟨e1, e2, e3, -, e5, -⟩ := hx g hg
    have pg : parts[g]? = some parts[g]! := by simp [show g < parts.length by omega]
    have := bundle_in (x g) (e1 ▸ h) hb (by rw [e1, e2]; exact hg) (by rw [gx g hg, e2]; exact (mem_rising.1 mem).2) (e5.trans pg)
    rw [e1] at this
    obtain ⟨lt, get⟩ := erase_range_get hg hl d
    have cf := chunk_flatMap (n := 32) (fun l => partOf nm g l b (x g).layer[l]!) [] _ _ lt fun _ _ => partOf_len ..
    rw [List.append_nil, get] at cf
    rw [if_neg d, if_neg (Ne.symm d), this, Garbling.bundle, e1, e2, e3, bundled, bundled, under_under, cf, s g hg]

end Refine.Frazil.Proof
