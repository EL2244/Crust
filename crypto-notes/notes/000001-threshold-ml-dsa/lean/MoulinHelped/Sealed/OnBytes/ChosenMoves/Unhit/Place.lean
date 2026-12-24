import MoulinHelped.Sealed.OnBytes.ChosenMoves.Unhit.Statement
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Tables.Spell
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CountsStep
/-! # One task gives a machine one place, and inputs name their points -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.NoHit
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Shared.Games Moulin.Proof
open MoulinHelped.Byte
variable {G : Setup} {K : MoulinHelped.Kem} {pk : Party G → Bytes}
set_option exponentiation.threshold 2100

def oct (pk : Party G → Bytes) (x : Spot G) : Octet G := (input pk x).elim (.inr (.inr (.inl x))) fun f => .inr (.inl f)
def cohortAt (y : Bytes) : Octet G := .inr (.inl (hashIn "cohort" [y]))
theorem hash_inj {w : String} (hw : (label w).length < 2 ^ 64) {l l' : List Bytes} (h : Brief l) (e : hashIn w l = hashIn w l') : l = l' :=
  (List.cons.inj (encode_inj _ _ (encode_short (by have := h.1; simp only [List.length_cons]; omega) fun p m => (List.mem_cons.1 m).elim (· ▸ hw) (h.2 p)) (Fun.hash.inj e))).2
theorem rid_eq {p p' r r'} (e : oct pk (.hash (.rid p r)) = oct pk (.hash (.rid p' r'))) : p = p' ∧ r = r' := by
  simp only [oct, input] at e
  split_ifs at e with a b b <;> simp only [Option.elim, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq] at e
  · exact rid_inj a.2 b.2 (hash_inj (by decide +kernel) a.1 e)
  · exact Raw.rid.inj (Spot.hash.inj e)
theorem nonce_eq {u u' i p p'} (e : oct pk (.nonce u i p) = oct pk (.nonce u' i p')) : u = u' := by
  simp only [oct, input] at e
  split_ifs at e with a b b <;> simp only [Option.elim, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq] at e
  · exact List.ofFn_injective (Fun.prf.inj e).1
  · exact (Spot.nonce.inj e).1
theorem draw_eq {h s s'} (e : oct pk (.draw h s) = oct pk (.draw h s')) : s = s' := by
  simp only [oct, input] at e
  split_ifs at e with a b b <;> simp only [Option.elim, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq] at e
  · have := Brief.inj ⟨by simp, by simp [le_length]⟩ (Fun.prf.inj e).2.2
    simp only [List.cons.injEq, and_true] at this
    exact Prod.ext (purpose_inj a b this.1.1 this.1.2 this.2.1) (List.ofFn_injective this.2.2)
  · exact (Spot.draw.inj e).2
theorem cohort_eq {y y' : Bytes} (h : y.length < 2 ^ 64) (e : cohortAt (G := G) y = cohortAt y') : y = y' :=
  (List.cons.inj (hash_inj (by decide +kernel) ⟨by simp, by simpa using h⟩ (Sum.inl.inj (Sum.inr.inj e)))).1
theorem shape_parties {parts : List Bytes} {ρ ρ' t name} (h : shape (G := G) parts ρ ρ' = some (t, name)) :
    t.parties = (G.members ρ).filter (fun j => (parts.getD 4 []).tail.contains (.ofNat 256 (G.point j))) ∧ (kindIn parts = 3 → (parts.getD 4 []).length = 1 + 2 * #t.parties) := by
  rcases parts with _ | ⟨a, _ | ⟨_ | ⟨kind, _ | _⟩, _ | ⟨_ | ⟨K, _ | _⟩, _ | ⟨c, _ | ⟨l, _ | ⟨nm, more⟩⟩⟩⟩⟩⟩ <;> try cases h
  simp only [shape] at h
  have k : kindIn (a :: [kind] :: [K] :: c :: l :: nm :: more) = kind.val := rfl
  obtain ⟨⟨-, u⟩, h⟩ := Option.ite_none_right_eq_some.1 h
  have two (x : List ℕ) : (x.flatMap (le 2)).length = 2 * x.length := by
    induction x with
    | nil => rfl
    | cons y x ih => rw [List.flatMap_cons, List.length_append, ih, le_length, List.length_cons]; omega
  have len (v : kind.val = 3) : l.length = 1 + 2 * #((G.members ρ).filter fun j => l.tail.contains (.ofNat 256 (G.point j))) := by
    rw [if_pos v] at u
    have := congrArg List.length u
    rwa [List.length_append, le_length, two, List.length_map, length_sort] at this
  split at h <;> (try split at h) <;> cases h
  · rename_i v; exact ⟨v.2.2.1.symm, fun x => by rw [k] at x; omega⟩
  all_goals exact ⟨rfl, fun x => len (k ▸ x)⟩
/-- What a start tests on the task t and the bytes of its committees. -/
def Seated (pk : Party G → Bytes) (K : MoulinHelped.Kem) (i : Party G) (t : Task G) (parts : List Bytes) (about : Bytes × Bytes) : Prop :=
  i ∈ everyone t ∧ t.Ok ∧ (∃ name, shape parts t.committee (target t) = some (bare t, name)) ∧ Takes pk K i t about
theorem bare_parties (t : Task G) : (bare t).parties = t.parties ∧ (bare t).receivers = t.receivers := by cases t <;> exact ⟨rfl, rfl⟩
theorem apart_sides {t : Task G} (h : t.Ok) : t.parties \ t.receivers = t.parties ∧ everyone t \ t.receivers = t.parties ∧ everyone t ∩ t.receivers = t.receivers := by
  have d : Disjoint t.parties t.receivers := by
    cases t with
    | reshare S key ρ => exact disjoint_left.2 fun j a b => h.2.2.2.1 ((mem_filter.1 b).2.symm.trans (mem_filter.1 (h.1 a)).2)
    | _ => exact disjoint_empty_right _
  exact ⟨sdiff_eq_self_of_disjoint d, by rw [everyone, union_sdiff_right, sdiff_eq_self_of_disjoint d], by rw [everyone, union_inter_cancel_right]⟩
theorem receives {t : Task G} {i} (h : i ∈ t.receivers) : t.receivers = G.members (G.committee i) ∧ target t = G.committee i ∧ ∃ S key ρ, t = .reshare S key ρ := by
  cases t with
  | reshare S key ρ => have := (mem_filter.1 h).2; exact ⟨this ▸ rfl, this.symm, _, _, _, rfl⟩
  | _ => cases h
theorem not_mixed (dense : ∀ ρ, (G.members ρ).image G.point = Icc 1 #(G.members ρ)) {i t t' parts about about'} (h : Seated pk K i t parts about)
    (h' : Seated pk K i t' parts about') (c : i ∉ G.corrupt) (e : about.1 = about'.1) (old : i ∉ t.receivers) (new : i ∈ t'.receivers) : False := by
  have mi : i ∈ G.members t.committee := h.2.1.1 ((mem_union.1 h.1).resolve_right old)
  obtain ⟨-, tg, S, key, ρ, rfl⟩ := receives new
  have l₁ := h.2.2.2.1; have l₂ := h'.2.2.2.1; have l₃ := h'.2.2.2.2.1
  rw [e] at l₁
  have ne : G.committee i ≠ key.committee := tg ▸ h'.2.1.2.2.2.1
  have n : #(G.members key.committee) = #(G.members t.committee) := by have := l₁.2.1; have := l₂.2.1; simp only [Task.committee] at *; omega
  obtain ⟨j, mj, pj⟩ := mem_image.1 (show G.point i ∈ (G.members key.committee).image G.point by rw [dense, n, ← dense]; exact mem_image_of_mem _ mi)
  have k₁ := l₁.2.2.2.2 i (mem_sdiff.2 ⟨mi, c⟩); have k₃ := l₃.2.2.2.2 i (mem_sdiff.2 ⟨new, c⟩)
  have : j = i := h'.2.2.2.2.2.1 (mem_coe.2 (mem_union_left _ mj)) (mem_coe.2 (mem_union_right _ new)) (by
    refine (congrArg (keyAt · j) (if_pos (mem_filter.1 mj).2)).trans (Eq.trans ?_ (congrArg (keyAt · i) (if_neg ne)).symm)
    rw [k₃, ← k₁, keyAt, keyAt, pj])
  exact ne (this ▸ (mem_filter.1 mj).2)
theorem one_place (dense : ∀ ρ, (G.members ρ).image G.point = Icc 1 #(G.members ρ)) {i t t' parts about about'} (h : Seated pk K i t parts about)
    (h' : Seated pk K i t' parts about') (c : i ∉ G.corrupt) (e : about.1 = about'.1) : (placed t (everyone t)).idxOf i = (placed t' (everyone t')).idxOf i := by
  obtain ⟨name, s⟩ := h.2.2.1; obtain ⟨name', s'⟩ := h'.2.2.1
  have p := shape_parties s; have p' := shape_parties s'
  rw [(bare_parties _).1] at p p'
  simp only [placed, (apart_sides h.2.1).2, (apart_sides h'.2.1).2]
  by_cases r : i ∈ t.receivers <;> by_cases r' : i ∈ t'.receivers
  · have out {t : Task G} (ok : t.Ok) (r : i ∈ t.receivers) : i ∉ t.parties.sort (· ≤ ·) := fun m => (mem_sdiff.1 ((apart_sides ok).1 ▸ (mem_sort _).1 m)).2 r
    have k : kindIn parts = 3 := ((shape_sort s).2.resolve_right fun v => by rw [(bare_parties _).2] at v; rw [v.2] at r; cases r).1
    rw [List.idxOf_append_of_notMem (out h.2.1 r), List.idxOf_append_of_notMem (out h'.2.1 r'), (receives r).1, (receives r').1, length_sort, length_sort]
    have := p.2 k; have := p'.2 k; omega
  · exact (not_mixed dense h' h c e.symm r' r).elim
  · exact (not_mixed dense h h' c e r r').elim
  · have m := (mem_union.1 h.1).resolve_right r; have m' := (mem_union.1 h'.1).resolve_right r'
    have d : t.committee = t'.committee := (mem_filter.1 (h.2.1.1 m)).2.symm.trans (mem_filter.1 (h'.2.1.1 m')).2
    rw [List.idxOf_append_of_mem ((mem_sort _).2 m), List.idxOf_append_of_mem ((mem_sort _).2 m'), p.1, p'.1, d]
theorem at_place {β : Type} {l l' : List (Party G)} {u u' : Party G → β} {i} (m : i ∈ l) (m' : i ∈ l') (p : l.idxOf i = l'.idxOf i) (e : l.map u = l'.map u') : u i = u' i := by
  have a : (l.map u)[l.idxOf i]? = some (u i) := by rw [List.getElem?_map, List.getElem?_idxOf m]; rfl
  have b : (l'.map u')[l'.idxOf i]? = some (u' i) := by rw [List.getElem?_map, List.getElem?_idxOf m']; rfl
  rw [e, p, b] at a; exact (Option.some.inj a).symm
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.NoHit
