import LargeTables.Witness.Supply.Build
import LargeTables.Witness.Supply.Retract
import LargeTables.Witness.Supply.Parts
import LargeTables.Proof.Supply.Mix

/-! # Each good program has a supply on pair keys -/
noncomputable section
namespace LargeTables.Witness
open Finset Function Classical LargeTables.Setting LargeTables.Setting.Program Ring LargeTables.Proof
variable {G : Setting} {ρ : G.Rg} {P : G.Program} (g : P.Good) (B : Finset G.H) (π : (ρ : G.Rg) → G.Held ρ → (G.σ → G.P ρ) →+ G.σ → G.P ρ)
  (hπ : ∀ ρ x, (∀ m, π ρ x m ∈ (P.held x).domain) ∧ ∀ m ∈ (P.held x).domain, π ρ x m = m) (dl : Fin 1 ⊕ Fin G.f ↪ G.H)
  (el : (c : Option G.Rg) → Fin 1 ⊕ Fin G.f ↪ GaloisField (prime c) 8)

variable (P) in
abbrev Part (c : Option G.Rg) := (cut P c).range
def up (c : Option G.Rg) : (G.H → Part P c) →+ All G := .mk' (fun y j => (y j).1) fun _ _ => rfl
def down (c : Option G.Rg) : All G →+ G.H → Part P c := .mk' (fun d j => (cut P c).rangeRestrict (d j)) fun _ _ => by funext j; simp
theorem down_up (c) (y : G.H → Part P c) : down c (up c y) = y := by
  funext j
  obtain ⟨d, e⟩ := (y j).2
  exact Subtype.ext (by simp only [down, up, AddMonoidHom.mk'_apply, AddMonoidHom.coe_rangeRestrict, ← e, cut_cut, if_true])
/-- The drawn words of a class: one row of eight groups from f + 1 dealers, under the Cauchy mix. -/
@[reducible] def drawnPool (c : Option G.Rg) : Pool G.H := ⟨Part P c, Unit, (Fin 1 ⊕ Fin G.f) × Fin 8, Fin 1 × Fin 8, (free P).comap (up c), 0, fun k => dl k.1,
  fun _ => ((down c).comp ((retract P B π).comp (up c))).comp (AddMonoidHom.fst _ _),
  cauchy (Module.finBasisOfFinrankEq (ZMod (prime c)) _ (GaloisField.finrank (prime c) (by norm_num))) (el c <| .inl ·) (el c <| .inr ·)⟩
def Fed.feed (z : Fed P) : G.H → G.Priv →+ G.σ → G.P z.1.1 := z.2.choose_spec.choose
theorem Fed.role (z : Fed P) : P.role z.1.1 z.1.2 = .chosen z.feed := by
  have := z.2.choose_spec.choose_spec
  rw [Held.prog.inj this.1]; exact this.2
include g in
theorem Fed.mem (z : Fed P) (j a) : z.feed j a ∈ (P.shape z.1.1 z.1.2).domain := by
  have := (g.wires z.1.1 z.1.2).2.2
  rw [z.role] at this; exact this j a
/-- A chosen wire, dealt by those who feed it. -/
@[reducible] def fedPool (z : Fed P) : Pool G.H := let h := P.shape z.1.1 z.1.2
  ⟨G.P z.1.1, h.domain, {p // z.feed p ≠ 0}, Unit, wireCode h, ((π _ (.prog z.1.2)).comp (valuesH h)).codRestrict _ fun _ => (hπ _ (.prog z.1.2)).1 _, (·.1),
    fun _ => (fillH h.used B).comp ((h.domain.subtype.comp (AddMonoidHom.snd _ _)).prod (AddMonoidHom.fst _ _)), fun _ _ => 1⟩
@[reducible] def pools : Option G.Rg ⊕ Fed P → Pool G.H | .inl c => drawnPool (P := P) B π dl el c | .inr z => fedPool B π hπ z
@[reducible] def side : Side G where
  I := Option G.Rg ⊕ Fed P
  pool := pools B π hπ dl el
  emb | .inl c => (cut P c).range.subtype | .inr z => lone z.1.2
  prj | .inl c => (cut P c).rangeRestrict | .inr z => spot z.1.2
  same | .inl c, w => congrFun (down_up c fun _ : G.H => w) (dl (.inl 0)) | .inr _, _ => spot_lone ..
  apart
    | .inl c, .inl c', w, h => by
      obtain ⟨_, d, rfl⟩ := w
      exact Subtype.ext ((cut_cut P c c' d).trans (if_neg fun e => h (by rw [e])))
    | .inl c, .inr z, w, _ => Subtype.ext (cut_lone z.2 c w)
    | .inr z, .inl c, w, _ => by obtain ⟨_, d, rfl⟩ := w; exact spot_cut z.2 c d
    | .inr z, .inr z', w, h => lone_apply _ _ _ _ fun e => h (by
      obtain ⟨⟨_, _⟩, _⟩ := z; obtain ⟨⟨_, _⟩, _⟩ := z'
      cases e; rfl)
  idx | .inl _, k => k.2.castLE (by norm_num) | .inr _, _ => 0
  once
    | .inl _, _, _, h, h' => Prod.ext (dl.injective h') (Fin.castLE_injective _ h)
    | .inr _, _, _, _, h' => Subtype.ext h'
  value | .inl _, _ => 0 | .inr z, p => (z.feed p.1).codRestrict _ (z.mem g p.1)
  row | .inl _ => (0, 0) | .inr _ => ()

variable {B π} (ok : G.Ok) (hB : #B = G.f)
theorem chosen_eq (z : Fed P) {y} (hy : y ∈ wireCode (P.shape z.1.1 z.1.2)) : ((fedPool B π hπ z).chosen y).1 = valuesH (P.shape z.1.1 z.1.2) y :=
  (hπ _ (.prog z.1.2)).2 _ hy.2
include g ok hB in
theorem pools_meet (i) : (pools B π hπ dl el i).Meets := by
  rcases i with c | z
  · refine fun _ => ⟨fun s _ => ⟨cut_mem g (retract_mem ok g hB hπ (up c s)) c, rfl⟩, fun y hy => ?_⟩
    show down c (retract P B π (up c y)) = y
    rw [retract_fix ok g hB hπ hy, down_up]
  · refine fun _ => ⟨fun s v => ?_, fun y hy => ?_⟩
    · have := fill_code ok hB _ v.2 s
      exact ⟨this.1, Subtype.ext ((chosen_eq hπ z this.1).trans this.2)⟩
    · show fillH _ B (((fedPool B π hπ z).chosen y).1, y) = y
      rw [chosen_eq hπ z hy]
      exact fill_self ok hB (g.wires _ _).1 hy
include g ok in
theorem pools_onto (rings : ∀ ρ, (∃ n, (G.kind ρ).N = 2 ^ n) ∨ (G.kind ρ).N.Prime) {C' : Finset G.H} (hC : #C' = G.f) (i) : (pools B π hπ dl el i).Onto C' := by
  rcases i with c | z
  · obtain ⟨n, hn⟩ := cut_killed (P := P) rings c
    refine mixOnto _ _ (prime c) 8 1 G.f n _ _ _ _ _ dl _ C' ?_ dl.injective (fun y => ?_) hC.le
    · rw [show Sum.elim (fun i => el c (.inl i)) (fun i => el c (.inr i)) = el c from funext fun | .inl _ | .inr _ => rfl]
      exact (el c).injective
    · obtain ⟨_, d, rfl⟩ := y
      exact Subtype.ext (hn d)
  · intro y v zero quiet sums
    let h := P.shape z.1.1 z.1.2
    have each (c) := fill_code ok hC h (v c).2 0
    refine ⟨fun c => fillH h.used C' ((v c).1, 0), fun c => ⟨⟨(each c).1, fun j hj => fill_mem _ _ _ hj⟩,
      Subtype.ext ((chosen_eq hπ z (each c).1).trans (each c).2), fun hc => ?_⟩, fun r => ?_⟩
    · simp only [zero c hc]; exact map_zero _
    · have a := (chosen_eq (B := B) hπ z (quiet r).1).symm.trans (congrArg Subtype.val (sums r))
      simp only [one_smul, AddSubgroup.val_finsetSum] at a ⊢
      rw [← map_sum, ← fill_self ok hC (g.wires _ _).1 (quiet r).1, a]
      exact fill_congr (fun _ _ => by rw [Prod.fst_sum]) fun l hl => by rw [Prod.snd_sum]; simpa using (quiet r).2 l hl
theorem sum_feed (z : Fed P) (δ : G.H → G.Priv) : ∑ c : {p // z.feed p ≠ 0}, z.feed c.1 (δ c.1) = ∑ p, z.feed p (δ p) := by
  rw [← sum_subtype (univ.filter fun p => z.feed p ≠ 0) (by simp) fun p => z.feed p (δ p)]
  exact sum_filter_of_ne fun p _ h e => h (by rw [e]; rfl)
theorem place_eq (y : (i : Option G.Rg ⊕ Fed P) → (pools B π hπ dl el i).Row → (pools B π hπ dl el i).W) :
    (side g B π hπ dl el).place y = ∑ c, (y (.inl c) (0, 0)).1 + ∑ z : Fed P, lone z.1.2 (y (.inr z) ()) := Fintype.sum_sum_type _
theorem side_codes (key read pack) : ((side g B π hπ dl el).dealing key read pack).Codes ((side g B π hπ dl el).supplied key read pack P) := by
  refine ⟨fun C' d δ zero words => ?_, fun y δ hy => (words_iff P _ δ).2 ⟨?_, fun ρ x feed k => ?_⟩⟩
  · obtain ⟨fr, ch⟩ := (words_iff P d δ).1 words
    refine ⟨fun | .inl c => fun r => if r = (0, 0) then down c d else 0 | .inr z => fun _ => onWire (.prog z.1.2) d, ?_, fun j => ?_⟩
    · rintro (c | z) r
      · refine ⟨?_, rfl⟩
        dsimp only
        split_ifs
        · exact ⟨cut_mem g fr c, fun j hj => by simp [down, zero j hj]⟩
        · exact ⟨zero_mem _, fun _ _ => rfl⟩
      · have code := fr.wire _ (.prog z.1.2) ⟨by simp [Program.slice, z.role], by simp, by simp⟩
        refine ⟨⟨code, fun j hj => by simp [onWire, zero j hj]⟩, Subtype.ext ((chosen_eq hπ z code).trans ((ch _ _ _ z.role).trans ?_))⟩
        simp only [one_smul, AddSubgroup.val_finsetSum]
        exact (sum_feed z δ).symm
    · have same {a b : G.Drafts} (e : a = b) : ((side g B π hπ dl el).supplied key read pack P).Agree a b :=
        e ▸ fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      exact same ((place_eq ..).trans (sum_parts (d j)))
  · have : (fun j => ((side g B π hπ dl el).dealing key read pack).place fun i r => y i r j) =
        ∑ c, up c (y (.inl c) (0, 0)) + ∑ z : Fed P, fun j => lone z.1.2 (y (.inr z) () j) := by
      funext j; simp only [Pi.add_apply, Finset.sum_apply]; exact place_eq ..
    rw [this]
    exact add_mem (s := free P) (sum_mem fun c _ => (hy (.inl c) _).1) (sum_mem fun z _ => lone_mem g z.2 (hy (.inr z) _).1)
  · let z : Fed P := ⟨⟨ρ, x⟩, x, feed, rfl, k⟩
    have e : onWire (.prog x) (fun j => ((side g B π hπ dl el).dealing key read pack).place fun i r => y i r j) = y (.inr z) () := by
      funext j
      show (side g B π hπ dl el).prj (.inr z) (∑ i, (side g B π hπ dl el).emb i _) = _
      rw [map_sum, sum_eq_single (.inr z) (fun i _ h => (side g B π hπ dl el).apart _ i _ h) (by simp)]
      exact spot_lone ..
    have f : z.feed = feed := (Role.chosen.inj (z.role.symm.trans k))
    rw [e, ← f, ← sum_feed z δ]
    have a := (chosen_eq (B := B) hπ z (hy (.inr z) ()).1).symm.trans (congrArg Subtype.val (hy (.inr z) ()).2)
    simp only [one_smul, AddSubgroup.val_finsetSum] at a
    exact a

/-- **Each good program has a supply on pair keys:** drawn words under the Cauchy mix from the dealers that the digest picks, chosen words from those who feed them,
the shift property for each set of f holders, own keys only, and additive corrections. -/
theorem supplyExists : SupplyExists := by
  intro G P key read pack unpack ok g size hk onto back splits rings dl
  choose π hπ using splits
  have big : G.f + 1 ≤ Fintype.card G.H := by simpa [add_comm] using Fintype.card_le_of_embedding (dl (Classical.arbitrary _))
  obtain ⟨B, -, hB⟩ := exists_subset_card_eq (s := (univ : Finset G.H)) (n := G.f) (by rw [card_univ]; omega)
  have room (c : Option G.Rg) : Nonempty (Fin 1 ⊕ Fin G.f ↪ GaloisField (prime c) 8) := by
    letI := Fintype.ofFinite (GaloisField (prime c) 8)
    refine Embedding.nonempty_of_card_le ?_
    rw [← Nat.card_eq_fintype_card (α := GaloisField _ _), GaloisField.card _ _ (by norm_num)]
    have := Nat.pow_le_pow_left (Fact.out : (prime c).Prime).two_le 8
    simp; omega
  let S (d) := side g B π hπ (dl d) fun c => (room c).some
  have meets (d) := pools_meet g hπ (dl d) (fun c => (room c).some) ok hB
  have codes (d) := side_codes (B := B) g hπ (dl d) (fun c => (room c).some) key read pack
  have onto' (d) {C' : Finset G.H} (hC : #C' = G.f) := pools_onto (B := B) g hπ (dl d) (fun c => (room c).some) ok rings hC
  have all := dealt G (fun d => (S d).dealing key read pack) { P with draft := fun d => (S d).draft key read pack, list := fun d => (S d).list key read pack }
    fun d => ⟨fun _ _ _ => ⟨rfl, rfl⟩, (S d).apart' key read pack hk onto, codes d, meets d⟩
  refine ⟨_, _, ⟨⟨fun d => (S d).dealing key read pack, fun d => ⟨fun _ _ _ => ⟨rfl, rfl⟩, (S d).apart' key read pack hk onto, codes d, meets d, fun _ => onto' d, ?_⟩⟩,
    all.2.1, fun d => (S d).fix unpack, fun d => (S d).corrects key read pack unpack P back (codes d) (meets d) d⟩, fun C' hC => all.1 C' fun d => onto' d hC⟩
  rintro (_ | z) c
  exacts [.inl ⟨_, rfl⟩, .inr ⟨_, _, _, z.role, c.2⟩]

end LargeTables.Witness
