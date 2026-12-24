import Refine.GlazeNamed.Proof.Game.Base
/-! # Lists over the members of a set, and the game's field values -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape

variable {G : Game} {α β : Type} {S : Finset (Party G.ρ)}

/-- The members in order. -/
def members (S : Finset (Party G.ρ)) : List (Party G.ρ) := (List.finRange _).filter (· ∈ S)
theorem across_eq (f : Party G.ρ → α) : across S f = (members S).map f := rfl
theorem mem_members {j} : j ∈ members S ↔ j ∈ S := by simp [members]
theorem members_nodup : (members S).Nodup := (List.nodup_finRange _).filter _
theorem members_toFinset : (members S).toFinset = S := by ext; simp [mem_members]
theorem members_length : (members S).length = S.card := by
  rw [← List.toFinset_card_of_nodup members_nodup, members_toFinset]
@[simp] theorem across_length (f : Party G.ρ → α) : (across S f).length = S.card := by rw [across_eq, List.length_map, members_length]
theorem across_congr {f g : Party G.ρ → α} (h : ∀ j ∈ S, f j = g j) : across S f = across S g :=
  List.map_congr_left fun j hj => h j (mem_members.1 hj)
theorem across_map (f : Party G.ρ → α) (g : α → β) : (across S f).map g = across S fun j => g (f j) := List.map_map
theorem across_sum [AddCommMonoid α] (f : Party G.ρ → α) : (across S f).sum = ∑ j ∈ S, f j := by
  rw [across_eq, ← List.sum_toFinset _ members_nodup, members_toFinset]
theorem mem_across {f : Party G.ρ → α} {x} : x ∈ across S f ↔ ∃ j ∈ S, f j = x := by simp [across_eq, mem_members]

/-- Member j stands at place l. -/
def At (S : Finset (Party G.ρ)) (l : ℕ) (j : Party G.ρ) : Prop := (members S)[l]? = some j
theorem At.get [Inhabited α] {l j} (h : At S l j) (f : Party G.ρ → α) : (across S f)[l]! = f j := by
  rw [List.getElem!_eq_getElem?_getD, across_eq, List.getElem?_map, h]; rfl
theorem At.lt {l j} (h : At S l j) : l < S.card := members_length ▸ (List.getElem?_eq_some_iff.1 h).1
theorem At.mem {l j} (h : At S l j) : j ∈ S := mem_members.1 (List.mem_of_getElem? h)
theorem at_of_mem {j} (h : j ∈ S) : ∃ l, At S l j := List.getElem?_of_mem (mem_members.2 h)
theorem at_of_lt {l} (h : l < S.card) : ∃ j, At S l j := ⟨_, List.getElem?_eq_getElem (members_length ▸ h)⟩
theorem at_of_val {l} {j : Party G.ρ} (h : l < S.card) (e : (across S (·.val))[l]! = j.val) : At S l j := by
  obtain ⟨k, hk⟩ := at_of_lt h
  rw [hk.get] at e
  exact Fin.ext e ▸ hk
theorem range_across {F : ℕ → α} {g : Party G.ρ → α} (h : ∀ l j, At S l j → F l = g j) : (List.range S.card).map F = across S g := by
  refine List.ext_getElem (by simp) fun l h1 h2 => ?_
  have hl : l < (members S).length := by rw [members_length]; simpa using h1
  simp only [List.getElem_map, List.getElem_range, across_eq]
  exact h l _ (List.getElem?_eq_getElem hl)
theorem eq_across [Inhabited α] {x : List α} {g : Party G.ρ → α} (n : x.length = S.card) (h : ∀ l j, At S l j → x[l]! = g j) :
    x = across S g := by
  rw [← range_across h, ← n]
  exact List.ext_getElem (by simp) fun l h1 _ => by simp [h1]
/-- Values for the places give values for the members. -/
theorem exists_at [Nonempty α] (P : ℕ → α → Prop) (h : ∀ l < S.card, ∃ a, P l a) :
    ∃ f : Party G.ρ → α, ∀ l j, At S l j → P l (f j) := by
  refine ⟨fun j => if e : (members S).idxOf j < S.card then (h _ e).choose else Classical.arbitrary α, fun l j a => ?_⟩
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 a
  have e : (members S).idxOf (members S)[l] = l := members_nodup.idxOf_getElem l hl
  simp only [e, dif_pos a.lt]
  exact (h l a.lt).choose_spec
theorem exists_strs {n} {x : List Bytes} (hl : x.length = S.card) (hw : ∀ b ∈ x, b.length = n) :
    ∃ f : Party G.ρ → Fin n → Fin 256, x = across S fun j => str (f j) := by
  obtain ⟨f, hf⟩ := exists_at (S := S) (fun l (a : Fin n → Fin 256) => str a = x[l]!) fun l h =>
    exists_str (hw _ (by rw [getElem!_pos x l (hl ▸ h)]; exact List.getElem_mem _))
  exact ⟨f, eq_across hl fun l j a => (hf l j a).symm⟩
theorem given_onSet (f : Party G.ρ → α) : given (onSet S f) = across S fun j => (j.val, f j) := by
  unfold given across onSet
  induction List.finRange G.ρ.N with
  | nil => rfl
  | cons a l ih => by_cases h : a ∈ S <;> simp [h, ← ih]
/-- A rising list of numbers below N lists the members of a set. -/
theorem exists_set {set : List ℕ} (h1 : set.Pairwise (· < ·)) (h2 : ∀ j ∈ set, j < G.ρ.N) :
    ∃ S : Finset (Party G.ρ), across S (·.val) = set := by
  refine ⟨Finset.univ.filter (·.val ∈ set), List.Pairwise.eq_of_mem_iff ?_ h1 fun a => ?_⟩
  · exact List.pairwise_map.2 ((List.pairwise_lt_finRange _).filter _)
  · rw [mem_across]
    exact ⟨fun ⟨j, hj, e⟩ => e ▸ (Finset.mem_filter.1 hj).2, fun h => ⟨⟨a, h2 a h⟩, by simpa using h, rfl⟩⟩

/-! ## Field values -/
/-- ext as a map of groups. -/
def extHom : Glaze.Game.Ext ≃+ F3 := (AddEquiv.piCongrRight fun _ => field.toAddEquiv).trans Moulin.coords.symm.toAddEquiv
theorem ext_eq (x) : ext x = extHom x := rfl
theorem ext_smul (a : Score) (x) : ext (a • x) = field a • ext x := by
  unfold ext; rw [← map_smul]; congr 1
theorem ext_mul (x y) : ext (x.mul y) = ext x * ext y := by
  unfold ext; rw [symm_mul]; congr 1
theorem exists_ext (x : F3) : ∃ y, ext y = x := extHom.surjective x
theorem exists_four (x : Four) : ∃ y, four y = x := ⟨fun j => field.symm (x j), funext fun j => by simp [four]⟩
theorem exists_coin (c : Coin) : ∃ x, coin x = c := by
  obtain ⟨m, hm⟩ := exists_four c.mu
  obtain ⟨k, hk⟩ := exists_ext c.key
  choose f hf using fun j => exists_ext (c.macs j)
  refine ⟨(field.symm c.e, m, k, f 0, fun j => f j.succ), ?_⟩
  simp only [coin, hm, hk, hf, RingEquiv.apply_symm_apply]
  congr 1
  exact Fin.cons_self_tail _
theorem coin_link (x) (lam) : (coin x).link (four lam) = four (x.link lam) := by
  funext j; simp [coin, Glaze.Coin.link, four, Glaze.Game.Coin.link]
theorem coin_check (x) (lam l) (r : Fin 4 → Glaze.Game.Ext) : ext (x.check lam l r) =
    ∑ j : Fin 4, ext (r j) * ((coin x).macs j.succ + four lam j • (coin x).macs 0 - four l j • (coin x).key) := by
  rw [Glaze.Game.Coin.check, ext_eq, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← ext_eq, ext_mul, ext_eq (_ - _), map_sub, map_add, ← ext_eq, ← ext_eq, ← ext_eq, ext_smul, ext_smul]
  rfl

end Refine.Glaze.Play
