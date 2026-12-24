import Refine.Serac.Proof.Terms.Open
import Refine.Serac.Proof.Terms.Draws
/-! # Top, stages, Mask and tags in the first kind, and the whole claim -/
noncomputable section
namespace Refine.Serac.Terms.Proof
open Aeneas.Std Rust serac Refine.SeedEngine Classical Finset
open Refine.NunatakCores (block)
open Refine.SeedEngine.Batch (listed)
open Refine.Serac.Terms.First
open Common (Bytes Vec scale)
open Fips204 (Rq ntt)
open _root_.SeedEngine (signed)
open _root_.MoulinCores (Name View Place)
open _root_.MoulinCores.Wire (Rings)
open _root_.MoulinCores.Wire.First (Table Named Label tagOf tagKey)
open _root_.MoulinCores.Run.First (ownSend ownTerm)
variable {π : Model} {sh : key.Share} {c : π.Crew} {S : ℕ} {j : π.Party} {M : Tools sh.group.profile π}
  {T : (z : Table (R sh M)) → z.Val} {C' : Finset π.Party} {m : Named (R sh M)} {layer : List Bytes} {d : Bytes}
  {a : attempts.Attempt} {x : Vec 6 Fq} {u : List Fp} {κ : items.Kit} {α ν : Name} {y₀ : Vec 5 Fq} {s₂ : Vec 6 F} {ζ : π.Party → F × K}

theorem first_top (h : At π sh c S j) (hs : InSlots sh M atRoots m.holds κ) (msg : Bytes)
    (hp : Padded c j (T (.pads (.top α msg))) (TopPad sh layer S d)) :
    ∃ y, Returns T (ownSend (fun _ => univ) ∅ C' c m s₂ (points sh M atRoots a x u κ) ζ y₀ ν j (.top α msg)) y ∧
      topMessage sh layer S d a = writeTop sh S y := by
  refine ⟨_, fun H => rfl, ?_⟩
  rw [top_core layer d h M a _ hp]
  congr 1
  funext e
  simp only [Label.gather, ownTerm, Rings.Outputs.zip, points, sdiff_empty, Pi.add_apply, Finset.sum_apply, hs.1 e]
  split_ifs
  · congr 1
    exact sum_congr rfl fun l _ => by unfold signed; split_ifs <;> rfl
  · rfl

/-! ## Tags -/
theorem dot_vector {n : ℕ} (σ : List F) (w : Vector Fq n) : dot σ (w.toList.map inF) = ∑ i : Fin n, σ.getD i.val 0 * inF w[i] := by
  induction n generalizing σ with
  | zero => simp [dot, show w.toList = [] from List.eq_nil_of_length_eq_zero (by simp)]
  | succ n ih =>
    obtain ⟨⟨_ | ⟨b, l⟩⟩, hl⟩ := w
    · cases hl
    · cases σ with
      | nil => simp [dot]
      | cons s σ =>
        have := ih σ ⟨⟨l⟩, Nat.succ_injective hl⟩
        rw [Fin.sum_univ_succ]
        exact congrArg (s * inF b + ·) this
/-- The transform is linear in the challenge. -/
theorem dot_ntt (σ : List F) (w : Rq) :
    ∑ k, ((chal w k : ℤ) : F) * dot σ ((ntt (power k.val)).toList.map inF) = dot σ ((ntt w).toList.map inF) := by
  simp only [dot_vector, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have e (k : Fin 256) : (ntt (power k.val))[i] = (1753 ^ (2 * Fips204.bitRev8 i + 1)) ^ (k : ℕ) := by
    rw [Fips204.ntt_eval, sum_eq_single k (fun l _ ne => by simp [power, Fin.val_ne_of_ne ne]) (by simp)]
    simp [power]
  simp only [e, Fips204.ntt_eval w i, ← inF_int, cast_chal, inF, map_sum, map_mul, mul_sum]
  exact sum_congr rfl fun k _ => by ring
theorem mapM_some {ι β : Type} (l : List ι) (g : ι → Option β) (g' : ι → β) (h : ∀ i ∈ l, g i = some (g' i)) : l.mapM g = some (l.map g') := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [List.mapM_cons, h i (by simp), ih fun i hi => h i (List.mem_cons_of_mem _ hi)]
/-- The term of the tags toward i. -/
def tagTerm (T : (z : Table (R sh M)) → z.Val) (C' : Finset π.Party) (m : Named (R sh M)) (s₂ : Vec 6 F) (ζ : π.Party → F × K) (j : π.Party)
    (v : View) (O : Finset π.Party) (i : π.Party) : F × K :=
  (wt (R sh M) j O .low 0 * (ζ i).1 + ∑ k, v.chal k * (wt (R sh M) j O .low (m.sigma i k).1 * (R sh M).pointOf C' j .low (m.sigma i k)
    (-16 * (tagOf (tagKey C' m.tagKey (T .tagKeys) i) 0 (scale (n := 6) (Pi.single k 1) s₂)).1)), wt (R sh M) j O .top 0 * (ζ i).2)
theorem tag_terms (h : At π sh c S j) (ht : Tagged sh M S j T C' m s₂ ζ a) {v : View} {w : Rq} (hc : v.chal = chal w) (y : Sym2 π.Party → π.Party → F × K)
    (hp : Padded c j y (TagPad sh layer S d)) {i : π.Party} (hi : i ∈ π.signers c) : tagTerms sh layer S d w a i.val =
      some (tagTerm T C' m s₂ ζ j v (π.signers c) i + ∑ l ∈ (π.signers c \ ∅).erase j, signed j l (y s(j, l) i)) := by
  have bit := (h.signers.2.2 i).1 hi
  have mem : i.val ∈ listed S := (h.signers.lists.2 _).2 ⟨i.2, hi⟩
  have lt := List.idxOf_lt_length_of_mem mem
  have len := congrArg List.length ht.1
  simp only [toward, List.length_map] at len
  have z := congrArg (·[(listed S).idxOf i.val]!) ht.1
  simp only [toward_get _ lt, map_get _ _ (len ▸ lt)] at z
  rw [getElem!_pos (listed S) _ lt, List.getElem_idxOf, entry_val] at z
  have e : tagTerm T C' m s₂ ζ j v (π.signers c) i = ((elF a.zeta.val[(listed S).idxOf i.val]!.1 +
      dot (elsF ((sh.sigmas.val.drop (256 * i.val)).take 256)) ((ntt w).toList.map inF)) * inF (weight pointQ 0 S sh.me.val),
      elK a.zeta.val[(listed S).idxOf i.val]!.2 * weight (pointE (NunatakCores.deg sh.group.profile.cores)) 0 S sh.me.val) := by
    have wF : wt (R sh M) j (π.signers c) .low 0 = inF (weight pointQ 0 S sh.me.val) := h.me ▸ weightF M h.signers j
    have wK : wt (R sh M) j (π.signers c) .top 0 = weight (pointE (NunatakCores.deg sh.group.profile.cores)) 0 S sh.me.val :=
      h.me ▸ weightK M h.signers 0 j
    refine Prod.ext ?_ ?_
    · refine (congrArg₂ (· + ·) (congrArg₂ (· * ·) wF (congrArg Prod.fst z)) (sum_congr rfl fun k _ =>
        congrArg (_ * ·) (congrArg₂ (· * ·) ((congrArg (wt (R sh M) j _ .low) (ht.2 i bit k).1).trans wF) (ht.2 i bit k).2))).trans ?_
      rw [← dot_ntt, add_mul, sum_mul, hc]
      exact congrArg₂ (· + ·) (mul_comm ..) (sum_congr rfl fun k _ => by ring)
    · exact (congrArg₂ (· * ·) wK (congrArg Prod.snd z)).trans (mul_comm ..)
  rw [e]
  refine (h.others (layer := layer) d).fold _ id (fun l => signed j l (y s(j, l) i)) (fun l hl x => ?_) _
  have p := hp l (by simpa using (mem_erase.1 hl).2) (mem_erase.1 hl).1 i bit
  simp only [run_at, bind_at, pure_at, Option.map_eq_some_iff, Option.bind_eq_some_iff] at p
  obtain ⟨_, ⟨f, hf, g, hg, e⟩, e'⟩ := p
  cases e
  simp only [run_at, bind_at, pure_at, hf, hg, Option.bind_some, Option.map_some, ← e', id]
  refine congrArg some (Prod.ext ?_ ?_)
  · rw [Prod.fst_add, signed_fst, ← sign_smul (layer := layer) h d, zsmul_eq_mul]
  · rw [Prod.snd_add, signed_snd, signed_K]

theorem first_stage (h : At π sh c S j) (me : S.testBit j.val) (hs : InSlots sh M atRoots m.holds κ) (μ : Vec 6 Fq) {v : View} {w : Rq} (hc : v.chal = chal w)
    (s : ℕ) (rest : List Fq) (point : Fp) (hs' : s < stages sh.group.profile) (hr : rest.length = block sh.group.profile.cores)
    (hm : (points sh M atRoots a x u κ).masked v.chal = inSix point)
    (hl : ∀ i : Place, i.val / block sh.group.profile.cores = s →
      (points sh M atRoots a x u κ).low v.chal i = inF (rest[i.val % block sh.group.profile.cores]! + μ i)) (ht : Tagged sh M S j T C' m s₂ ζ a)
    (hp : Padded c j (T (.pads (.stage α s v))) fun l y => StagePad sh layer S d s l y.1 ∧
      (s + 1 = stages sh.group.profile → MaskPad sh layer S d l y.2.1 ∧ TagPad sh layer S d l y.2.2)) :
    ∃ y, Returns T (ownSend (fun _ => univ) ∅ C' c m s₂ (points sh M atRoots a x u κ) ζ y₀ ν j (.stage α s v)) y ∧
      stageMessage sh layer S d s rest = some (writeStage sh S s (y.1 - weighted sh S μ)) ∧
      (s + 1 = stages sh.group.profile → maskMessage sh layer S d point = some (pBytes [y.2.1]) ∧ tagsMessage sh layer S d w a =
        some (((padsOf sh layer S d).others.map (entry y.2.2)).flatMap fun z => fBytes z.1 ++ kBytes z.2, y.2.2 j + (elF a.shown.1, elK a.shown.2))) := by
  let t (O : Finset π.Party) : Vec 6 Fq × MoulinCores.Fp × (π.Party → F × K) :=
    (fun i => M.prF (wt (R sh M) j O .low 0 * (points sh M atRoots a x u κ).low v.chal i),
      M.prSix (wt (R sh M) j O .mask 0 * (points sh M atRoots a x u κ).masked v.chal), tagTerm T C' m s₂ ζ j v O)
  have term : ∀ z hand ξ O, ownTerm (fun _ => univ) C' c m (hiddenOf M T z) s₂ (points sh M atRoots a x u κ) ζ y₀ hand ξ j (.stage α s v) O = t O :=
    fun z hand ξ O => Prod.ext (funext fun i => congrArg M.prF (low_zip _ (wt (R sh M) j O) v.chal (lies_of hs) i))
      (Prod.ext (congrArg M.prSix (masked_zip _ (wt (R sh M) j O) v.chal (lies_of hs))) rfl)
  refine ⟨Label.gather c j (.stage α s v) fun O => t O + ∑ l ∈ (O \ ∅).erase j, signed j l (T (.pads (.stage α s v)) s(j, l)),
    fun H => ?_, ?_, fun last => ?_⟩
  · simp only [← term v.kit (handOf T c j v.kit ν) 0]; rfl
  · refine stage_core layer d h s hs' rest hr (fun z => (T (.pads (.stage α s v)) z).1) (fun l hl ne => (hp l hl ne).1) _ fun i hi hj => ?_
    have st : π.stage (π.slot i) = s := (h.models.places i).1.trans hi
    have w := weightF M (is_openers h.row h.models h.crew i) j
    simp only [Label.gather, t, st, hj, and_self, if_true, sdiff_empty, Pi.sub_apply, Prod.fst_add,
      Pi.add_apply, Prod.fst_sum, Finset.sum_apply, signed_fst, signed_apply, weighted, hl i hi]
    change M.prF (M.ptsF.weight (inF (-((0 : ℕ) : Fq))) _ j * _) + _ - _ = _
    rw [w, show ∀ a b, inF a * inF b = inF (a * b) from fun a b => (map_mul _ a b).symm, M.back.2.1, h.me]
    ring
  · have e : s = π.last := by have := h.models.sizes.2.2.2.2.1; omega
    simp only [Label.gather, if_pos e]
    constructor
    · have w := weightSix M h.signers j
      rw [mask_core layer d h point (fun z => (T (.pads (.stage α s v)) z).2.1) fun l hl ne => ((hp l hl ne).2 last).1]
      refine congrArg (fun z => some (pBytes [z])) ?_
      simp only [t, sdiff_empty, Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum, signed_snd, signed_fst, hm]
      change _ = M.prSix (M.ptsSix.weight (inSix (-((0 : ℕ) : Fp))) _ j * _) + _
      rw [w, show ∀ a b, inSix a * inSix b = inSix (a * b) from fun a b => (map_mul _ a b).symm, M.back.2.2, h.me]
      rfl
    · have g : ∀ i ∈ π.signers c, tagTerms sh layer S d w a i.val = some (if i ∈ π.signers c then
          (t (π.signers c) + ∑ l ∈ (π.signers c \ ∅).erase j, signed j l (T (.pads (.stage α s v)) s(j, l))).2.2 i else 0) := fun i hi => by
        rw [tag_terms h ht hc (fun z => (T (.pads (.stage α s v)) z).2.2) (fun l hl ne => ((hp l hl ne).2 last).2) hi, if_pos hi]
        simp only [t, Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply, signed_snd, signed_apply]
      have hj : j ∈ π.signers c := (h.signers.2.2 j).2 me
      have O := h.others (layer := layer) d
      rw [tagsMessage, mapM_some _ _ (entry fun i => if i ∈ π.signers c then
          (t (π.signers c) + ∑ l ∈ (π.signers c \ ∅).erase j, signed j l (T (.pads (.stage α s v)) s(j, l))).2.2 i else 0) fun l hl => by
        obtain ⟨lt, hl⟩ := (O.2 l).1 hl
        rw [entry_of_lt _ lt]
        exact g ⟨l, lt⟩ (by simpa using (mem_erase.1 hl).2), ← h.me, g j hj]
      rfl

theorem first_holds : First.Sends := by
  intro π sh M layer S d j T C' c m s₂ ζ a x u κ α ν p h me k ha hκ hS hs values send
  exact ⟨fun msg hp => first_top h hs msg hp, fun s μ v hc =>
    ⟨fun i rest point h1 h2 h3 h4 h5 h6 => first_stage h me hs μ hc i rest point h1 h2 h3 h4 h5 h6, fun _ kit hv h1 h2 =>
      ⟨fun nonce β hu hb hn hp => open_core h k hS s₂ ζ a x _ u α ν d hv hκ.one h1 h2 nonce β hu hb hn hp,
        fun reply e hp hw => answer_core h k hS s₂ ζ x ha.y.1 u α ν d hc h1 h2 reply e hp hw⟩⟩⟩

end Refine.Serac.Terms.Proof
