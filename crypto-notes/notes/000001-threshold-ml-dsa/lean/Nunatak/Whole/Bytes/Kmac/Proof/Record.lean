import Nunatak.Whole.Bytes.Kmac.Statement
import Nunatak.Whole.Kmac.Proof.Transfer
/-! # The records over bytes from uniform bytes -/
noncomputable section
namespace Nunatak.Whole.Bytes.Kmac
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
open Nunatak.Engine.Labels hiding Label input Streams Within Place streamsOf design answer Item Gave Src unpack pack only
open Nunatak.Whole.Kmac (frame_inj key_text_length key_items_le recordOf streamsOf Within recordOf_same)
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : Keygen.FieldQ} {L L' : ℕ} (d : (Fin 11 → Fq) ≃ G.E)

theorem link_text_length : ∀ b, 0 < (ascii (text b)).length ∧ (ascii (text b)).length < 256 := by decide +kernel
theorem link_text_inj : ∀ b b', ascii (text b) = ascii (text b') → b = b' := by decide +kernel
theorem link_apart_key : ∀ b (l : Whole.Kmac.Label), ascii (text b) ≠ ascii l.text := by decide +kernel
theorem link_apart_batch : ∀ b (l : Labels.Label), ascii (text b) ≠ ascii l.text := by decide +kernel
theorem item_lt (p : Keygen.Wire.Place) : 3 * p.1.val + p.2.val < 2 ^ 32 := by have := p.1.isLt; have := p.2.isLt; omega
theorem link_inj {s s' b b' p p'} (h : input s b p = input s' b' p') : s = s' ∧ b = b' ∧ p = p' := by
  obtain ⟨a, x, y⟩ := frame_inj (link_text_length b) (link_text_length b') (item_lt p) (item_lt p') h
  have := p.2.isLt; have := p'.2.isLt
  exact ⟨a, link_text_inj _ _ x, Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩
/-- The address of a byte of the links. -/
theorem link_address (s : Keygen.Str64) (u : Keygen.Wire.Place × (Fin 32 ⊕ Fin L')) :
    (addressAt (L := L) (.inr s) (.inr u)).1 = input s u.2.isRight u.1 := by
  obtain ⟨p, t | t⟩ := u <;> rfl
theorem link_old (s : Keygen.Str64) (u : Keygen.Wire.Place × (Fin 32 ⊕ Fin L')) (x : Keygen.Name) (v : Whole.Kmac.Places L x) :
    addressAt (L := L) (.inr s) (.inr u) ≠ Whole.Kmac.addressAt x v := fun h => by
  have e := (link_address (L := L) s u).symm.trans (congrArg Prod.fst h)
  rcases x with s' | s'
  · rcases v with v | ⟨i, j, t⟩
    · have := items_le v.1
      exact link_apart_batch _ _ (frame_inj (link_text_length _) (text_length _) (item_lt _) (by omega) e).2.1
    · exact link_apart_batch _ _ (frame_inj (link_text_length _) (text_length _) (item_lt _) (by omega) e).2.1
  · have := key_items_le v.1
    exact link_apart_key _ _ (frame_inj (link_text_length _) (key_text_length _) (item_lt _) (by omega) e).2.1
theorem address_inj : Injective fun x : Σ x : Keygen.Name, Places L L' x => addressAt x.1 x.2 := by
  have old := Whole.Kmac.address_inj (L := L)
  rintro ⟨s | s, u⟩ ⟨s' | s', u'⟩ h
  · cases old (a₁ := ⟨.inl s, u⟩) (a₂ := ⟨.inl s', u'⟩) h; rfl
  · rcases u' with u' | u'
    · cases old (a₁ := ⟨.inl s, u⟩) (a₂ := ⟨.inr s', u'⟩) h
    · exact absurd h.symm (link_old s' u' (.inl s) u)
  · rcases u with u | u
    · cases old (a₁ := ⟨.inr s, u⟩) (a₂ := ⟨.inl s', u'⟩) h
    · exact absurd h (link_old s u (.inl s') u')
  · rcases u with u | u <;> rcases u' with u' | u'
    · cases old (a₁ := ⟨.inr s, u⟩) (a₂ := ⟨.inr s', u'⟩) h; rfl
    · exact absurd h.symm (link_old s' u' (.inr s) u)
    · exact absurd h (link_old s u (.inr s') u')
    · obtain ⟨rfl, b, e⟩ := link_inj ((link_address (L := L) s u).symm.trans ((congrArg Prod.fst h).trans (link_address s' u')))
      obtain ⟨p, t | t⟩ := u <;> obtain ⟨p', t' | t'⟩ := u' <;> cases b <;> cases e <;>
        rw [Fin.ext (congrArg Prod.snd h : t.val = t'.val)]
theorem readAt_design (K : PairKey → Bytes × ℕ → Fin 256) (k : PairKey) (x : Keygen.Name)
    (h : FitsAt (L := L) (L' := L') x fun u => K k (addressAt x u)) :
    readAt d x (fun u => K k (addressAt x u)) = joint L K (design L' d K) k x := by
  rcases x with s | s
  · rfl
  · refine Prod.ext (Prod.ext rfl (Prod.ext (funext fun p => ?_) (funext fun p => funext fun t => dif_pos t.isLt)))
      (recordOf_same d (str' := fun l n i => K k (Whole.Kmac.input s l n, i)) (fun l n hn i hi => dif_pos (And.intro hn hi)) h)
    exact Same.bitsAt (L := 32) (f := linkStreams (fun u => K k (addressAt (L := L) (L' := L') (.inr s) (.inr u))) false p)
      (f' := fun i => K k (input s false p, i)) (n := 256) (fun i hi => dif_pos hi) 32 le_rfl le_rfl
theorem push_links : Push fun b : Keygen.Wire.Place × (Fin 32 ⊕ Fin L') → Fin 256 => linksOf L' (linkStreams b) := by
  let e : (Keygen.Wire.Place × (Fin 32 ⊕ Fin L') → Fin 256) ≃ (Keygen.Wire.Place → Fin 32 → Fin 256) × (Keygen.Wire.Place → Fin L' → Fin 256) :=
    ⟨fun b => (fun p t => b (p, .inl t), fun p t => b (p, .inr t)), fun y u => u.2.elim (y.1 u.1) (y.2 u.1),
      fun b => funext fun ⟨_, t⟩ => by cases t <;> rfl, fun _ => rfl⟩
  have bij : Bijective (bitsOf (m := 32)) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b h => funext fun j => byte_ext fun t ht => ?_, by simp⟩
    have := congrFun h ⟨8 * j.val + t, by omega⟩
    simp only [bitsOf] at this
    rwa [show (⟨(8 * j.val + t) / 8, by omega⟩ : Fin 32) = j from Fin.ext (by simp only; omega),
      show (8 * j.val + t) % 8 = t by omega] at this
  have := (push_equiv e).comp (push_bij (g := Prod.map (fun x p => bitsOf (m := 32) (x p)) id)
    ((Function.Bijective.comp_left bij).prodMap bijective_id))
  convert this using 2 with b
  refine Prod.ext (funext fun p => funext fun j => ?_) (funext fun p => funext fun t => dif_pos t.isLt)
  have := j.isLt
  show Adder.bit (linkStreams b false p (0 + j.val / 8)).val _ = _
  rw [Nat.zero_add, linkStreams, dif_pos (by omega)]; rfl
instance (x : Keygen.Name) : Nonempty (Places L L' x) := by
  cases x
  exacts [⟨.inl ⟨.salt, Labels.only, ⟨0, by decide⟩⟩⟩, ⟨.inr (default, .inl 0)⟩]
theorem near_read (x : Keygen.Name) : Near (fun (b : Places L L' x → Fin 256) (y : Both L L' × Keygen.KRec G) =>
    FitsAt x b ∧ readAt d x b = maskAt x y) (x.isRight.toNat * (6 * Rd.eps)) := by
  rcases x with s | s
  · have p : Push fun b : Places L L' (.inl s) → Fin 256 => ((fun u => b (.inl u), fun i j t => b (.inr (i, j, t))) : Raw L) :=
      push_equiv ⟨fun b => (fun u => b (.inl u), fun i j t => b (.inr (i, j, t))),
        fun y => Sum.elim y.1 fun z => y.2 z.1 z.2.1 z.2.2, fun b => funext fun u => by rcases u with u | ⟨i, j, t⟩ <;> rfl, fun _ => rfl⟩
    exact (near_pull p.near (push_fst.comp push_fst)).mono (fun b y r => ⟨trivial, Prod.ext (Prod.ext r.symm rfl) rfl⟩) le_rfl (by simp)
  · have a := near_from (near_prod (Whole.Kmac.near_record d) (push_links (L' := L')).near)
      (push_equiv (Equiv.sumArrowEquivProdArrow Whole.Kmac.Place (Keygen.Wire.Place × (Fin 32 ⊕ Fin L')) (Fin 256)))
    have p : Push fun y : Both L L' × Keygen.KRec G => (y.2, y.1.2) :=
      (push_equiv ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)))).comp push_snd
    exact (near_pull a p).mono (fun b y r => ⟨r.1.1, Prod.ext (Prod.ext rfl r.2.symm) r.1.2⟩) le_rfl (by simp)
end Nunatak.Whole.Bytes.Kmac
