import MoulinHelped.Proof.AlgZero
import MoulinHelped.Proof.KeyConsistency.AboveInvLast
import MoulinHelped.Proof.KeyConsistency.AboveReveal
import MoulinHelped.Proof.KeyConsistency.Test
open Moulin MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles}

def RevealShape (G : Setup) (g : Oracles) : Prop := ∀ (x : Move G) (z : Upst G) m, Upst.Inv g z → z.2.2 = false →
  RevealsAt g x z m → ∃ no I v d, z.1.committed[no]? = some (I, v) ∧ z.keyNo no = m ∧ I.1 matches .keygen _ ∧
    d.sid = some I ∧ ∀ a, ∀ y ∈ (upStep g x (z.plant a)).support, y.2.1 = (z.plant a).1 ∧
      ∀ d', y.2.2.1.firstTag I = some d' → d' = d

namespace Key
theorem lookup_zipIdx {K V : Type} [BEq K] [LawfulBEq K] [Add V] (l : List (K × V)) (h : ℕ → V) (k : K) (n : ℕ) :
    ((l.zipIdx n).map fun y => (y.1.1, y.1.2 + h y.2)).lookup k =
      (l.lookup k).map (· + h (n + (l.map (·.1)).idxOf k)) := by
  induction l generalizing n with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨k', v'⟩
    by_cases e : k = k'
    · subst e; simp [List.zipIdx_cons, List.lookup]
    · have e' : (k == k') = false := by simp [e]
      have e'' : (k' == k) = false := by simp [Ne.symm e]
      simp only [List.zipIdx_cons, List.map_cons, List.lookup, e', ih, List.idxOf_cons, e'', Bool.false_eq_true, ↓reduceIte]
      rw [Nat.add_assoc, Nat.add_comm 1]
theorem lookup_idx {K V : Type} [BEq K] [LawfulBEq K] (l : List (K × V)) (k : K) :
    l.lookup k = (l[(l.map (·.1)).idxOf k]?).map (·.2) := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨k', v'⟩
    by_cases e : k = k'
    · subst e; simp [List.lookup]
    · have e' : (k == k') = false := by simp [e]
      have e'' : (k' == k) = false := by simp [Ne.symm e]
      simp only [List.lookup, e', List.map_cons, List.idxOf_cons, e'', Bool.false_eq_true, ↓reduceIte, ih, List.getElem?_cons_succ]
theorem lookup_plant (z : Upst G) (a : ℕ → Omega) {no : ℕ} {I : SessionId G} {v : Party G → OutputShares}
    (nd : (z.1.committed.map (·.1)).Nodup) (h : z.1.committed[no]? = some (I, v)) :
    (z.plant a).1.committed.lookup I = some (v + z.shift a no) ∧ z.1.committed.lookup I = some v := by
  have hl : no < z.1.committed.length := (List.getElem?_eq_some_iff.1 h).1
  have hI : (z.1.committed.map (·.1))[no]'(by simpa using hl) = I := by
    simp [List.getElem_map, (List.getElem?_eq_some_iff.1 h).2]
  have idx : (z.1.committed.map (·.1)).idxOf I = no := hI ▸ nd.idxOf_getElem no (by simpa using hl)
  have lv : z.1.committed.lookup I = some v := by rw [lookup_idx, idx, h]; rfl
  refine ⟨?_, lv⟩
  rw [passed_plant, lookup_zipIdx, lv, idx, zero_add]
  rfl

theorem sane_task {w : World G} (sane : w.Sane Task.plan) {I : SessionId G} (hI : I ∈ w.committed.map (·.1)) : I.1.Ok := by
  obtain ⟨b, hb, hr, -⟩ := (sane.passed.2 I).1 hI
  obtain ⟨c, hc, e⟩ := List.mem_iff_getElem.1 hb
  have f := (sane.runs c b (by rw [List.getElem?_eq_getElem hc, e])).task.1
  unfold Transcript.sid at hr
  cases hd : b.transcript.past.getLast? <;> simp [hd] at hr
  rw [← hr]; exact f
private theorem rid_task {d : Transcript G} {I : SessionId G} (hd : d.sid = some I) : I.1 = d.task := by
  unfold Transcript.sid at hd
  cases h : d.past.getLast? <;> simp [h] at hd
  rw [← hd]
theorem keepAt_plant (z : Upst G) (sane : z.1.Sane Task.plan) (a : ℕ → Omega) {no : ℕ} {I : SessionId G} {v : Party G → OutputShares}
    (h : z.1.committed[no]? = some (I, v)) {d : Transcript G} (hd : d.sid = some I) (j : Party G) :
    (z.plant a).1.keepAt d j = z.1.keepAt d j + z.shift a no j := by
  obtain ⟨l1, l2⟩ := lookup_plant z a sane.passed.1 h
  have hI : I ∈ z.1.committed.map (·.1) := List.mem_map.2 ⟨(I, v), List.mem_of_getElem? h, rfl⟩
  obtain ⟨b, hb, hr, hk⟩ := (sane.passed.2 I).1 hI
  obtain ⟨b', hf⟩ : ∃ b', z.1.runs.find? (fun b => b.transcript.sid = some I ∧ b.result.isSome) = some b' := by
    refine Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨b, hb, ?_⟩)
    simp [hr, hk]
  have hk' : b'.result.isSome := by
    have := List.find?_some hf
    simp only [decide_eq_true_eq] at this
    exact this.2
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 hk'
  have hf' : (z.plant a).1.runs.find? (fun b => b.transcript.sid = some I ∧ b.result.isSome) = some b' := hf
  simp only [World.keepAt, hd, hf, hf', Option.bind_some, hκ, Option.elim_some, l1, l2, Option.getD_some, Pi.add_apply]
  rw [add_assoc]
  rfl
theorem total_Z (ok : G.Ok) {ρ : ℕ} (ht : (Task.keygen ρ : Task G).Ok) (c : Vals) :
    secretOf (G.members ρ) (G.f ρ) (fun j => Pi.single Output.seedCoin (vanishing ρ j • c)) = Pi.single Output.seedCoin c := by
  set S := (((G.members ρ \ G.corrupt).sort (· ≤ ·)).take (G.f ρ + 1)).toFinset with hSdef
  have hS : S ⊆ G.members ρ := fun j hj => by
    rw [hSdef, List.mem_toFinset] at hj
    exact (Finset.mem_sdiff.1 ((Finset.mem_sort _).1 (List.mem_of_mem_take hj))).1
  have hcard : G.f ρ + 1 ≤ #S := by
    have fb := f_bounds ok ht rfl
    have cl := corrupt_le ok ht
    simp only [Task.f, Task.committee, Task.parties] at fb cl
    have hsd : G.f ρ + 1 ≤ #(G.members ρ \ G.corrupt) := by
      have := Finset.card_sdiff_add_card_inter (G.members ρ) G.corrupt
      omega
    rw [hSdef, List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).sublist (List.take_sublist _ _)),
      List.length_take, Finset.length_sort]
    omega
  have hz : through G.point S (fun j => vanishing ρ j) 0 = 1 := by
    have := through_deg (x := G.point) ((point_injOn ok ρ).mono hS) (fun a _ => (point_le ok a).2) hcard (zAt_deg ok ρ) 0
    simpa [Z_eq, zAt_zero] using this
  unfold secretOf
  rw [← hSdef]
  funext x
  by_cases e : x = .seedCoin
  · subst e
    simp only [through, Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same, smul_smul, ← Finset.sum_smul]
    simp only [through, smul_eq_mul] at hz
    rw [hz, one_smul]
  · simp [through, Finset.sum_apply, Pi.single_eq_of_ne e]
theorem total_add (s : Finset (Party G)) (f : ℕ) (v w : Party G → OutputShares) :
    secretOf s f (fun j => v j + w j) = secretOf s f v + secretOf s f w := by
  simp only [secretOf, through, smul_add, Finset.sum_add_distrib]
theorem tots_plant (z : Upst G) (hz : Upst.Inv g z) (ok : G.Ok) (a : ℕ → Omega) {no : ℕ} {I : SessionId G}
    {v : Party G → OutputShares} {ρ : ℕ} (h : z.1.committed[no]? = some (I, v)) (hm : I.1 = .keygen ρ) (hp : z.Pending no)
    {d : Transcript G} (hd : d.sid = some I) :
    (z.plant a).1.tots d = z.1.tots d + Pi.single .seedCoin (ofP (nth (a (z.keyNo no)))) := by
  have sane := hz.1
  have hI : I ∈ z.1.committed.map (·.1) := List.mem_map.2 ⟨(I, v), List.mem_of_getElem? h, rfl⟩
  have ht : (Task.keygen ρ : Task G).Ok := hm ▸ sane_task sane hI
  have hdt : d.task = .keygen ρ := (rid_task hd).symm.trans hm
  have hsh : ∀ j, z.shift a no j = Pi.single .seedCoin (vanishing ρ j • ofP (nth (a (z.keyNo no)))) := fun j => by
    simp only [Upst.shift, h, hm, if_pos hp]
  have e : (z.plant a).1.keepAt d = fun j => z.1.keepAt d j + Pi.single .seedCoin (vanishing ρ j • ofP (nth (a (z.keyNo no)))) :=
    funext fun j => by rw [keepAt_plant z sane a h hd j, hsh]
  unfold World.tots
  rw [e, hdt]
  simp only [Task.parties, Task.f, Task.committee]
  rw [total_add, total_Z ok ht]

theorem key_fst (c : Proof.Class) (s : Pair) (k : Fin (5 * 256)) : (cut (2944, 0) (keyAndGram c.row s) k).1 = (s.1 k : Fp) := by
  have := k.2
  simp [cut, keyAndGram, flat, nth, show (k : ℕ) < 2944 by omega, show (k : ℕ) < 2816 by omega,
    show (k : ℕ) < 1280 by omega]
theorem valMinAbs_small {z : ℤ} (h : z.natAbs ≤ 15) : ((z : Fp)).valMinAbs = z := by
  refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
  rw [Set.mem_Ioc]
  constructor <;> norm_num [Moulin.P] <;> omega
end Key
open MoulinHelped.Key

theorem revealRare_of (ok : G.Ok) (shape : RevealShape G g) : RevealRare G g (Upst.Inv g) := by
  intro x z m hz hl hrev
  obtain ⟨no, I, v, d, hp0, hk, hmk, hd, hy⟩ := shape x z m hz hl hrev
  have cl : z.Clauses g := hz.2.2.resolve_left (by simp [hl])
  obtain ⟨ρ, hm⟩ : ∃ ρ, I.1 = .keygen ρ := by
    revert hmk; cases I.1 <;> simp
  have hpend : z.Pending no := by
    intro I' v' e
    rw [hp0] at e
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
    cases e' : z.2.1.firstTag I with
    | none => rfl
    | some d' => exact absurd ⟨no, I, v, hp0, hk, hmk, by simp [e']⟩ hrev.1
  have hzero := cl.zero no I v hp0 hmk hpend d hd
  obtain ⟨s, hs, qm, hkey, -, -⟩ := cl.tots no I v hp0 ρ hm d hd
  set X := z.1.tots d with hX
  have rng := (keyTested (G.params ρ) 0 s qm hs).1
  have s1e : (fun k : Fin (5 * 256) => (X .key k).1.valMinAbs) = s.1 := funext fun k => by
    rw [hkey, key_fst]
    exact valMinAbs_small ((Finset.le_sup (f := fun i => (s.1 i).natAbs) (Finset.mem_univ k)).trans (rng.1.trans (by norm_num)))
  refine ⟨I.2.2, fun k => (X .key k).1.valMinAbs, fun l => (X .tieMask l).1, fun k => (X .tieMask k).2,
    fun l => (X .tieMask (1280 + l)).2, (d.past.headD {}).sum, by rw [s1e]; exact rng.1.trans (by norm_num), fun ω y hy' hF => ?_⟩
  obtain ⟨hw, ht⟩ := hy (onlyAt m ω) y hy'
  obtain ⟨no', I', v', d', e1, e2, e3, e4, rest⟩ := hF
  have e1' : (z.plant (onlyAt m ω)).1.committed[no']? = some (I', v') := hw ▸ e1
  rw [passed_plant_get] at e1'
  obtain ⟨⟨I'', v''⟩, e1'', e1'''⟩ := Option.map_eq_some_iff.1 e1'
  simp only [Prod.mk.injEq] at e1'''
  obtain ⟨rfl, -⟩ := e1'''
  have e2' : z.keyNo no' = m := by
    rw [← keyNo_plant z (onlyAt m ω)]
    have : y.2.keyNo no' = (z.plant (onlyAt m ω)).keyNo no' := by unfold Upst.keyNo; rw [hw]
    rw [← this]; exact e2
  have eno : no = no' := keyNo_inj hp0 e1'' hmk e3 (hk.trans e2'.symm)
  subst eno
  rw [hp0] at e1''
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e1'')
  have ed : d' = d := ht d' e4
  subst ed
  have xt : y.2.1.tots d' = X + Pi.single .seedCoin (ofP (nth ω)) := by
    rw [hw, tots_plant z hz ok (onlyAt m ω) hp0 hm hpend hd, hk]
    simp [onlyAt, hX]
  have om : (fun c : Fin 12 => (y.2.1.tots d' Output.seedCoin c).1) = ω := funext fun c => by
    rw [xt]; simp [hzero, ofP, nth]
  dsimp only at rest
  rw [om] at rest
  simp only [xt] at rest
  simpa using rest
theorem revealBelow : RevealBelow G (Upst.Inv (G := G) g) := by
  rintro z m hz ⟨no, I, v, h, hk, hm, -⟩
  have hl : no < z.1.committed.length := (List.getElem?_eq_some_iff.1 h).1
  have a := keyNo_succ (z := z) h hm
  have b := keyNo_mono (z := z) (show no + 1 ≤ z.1.committed.length by omega)
  have c : z.keyNo z.1.committed.length = z.makes := by
    unfold Upst.keyNo Upst.makes
    rw [List.take_length, List.countP_map]
    rfl
  have := hz.2.1
  omega
theorem famReveal (ok : G.Ok) (good : G.maxKeys = 0 ∨ Up.Good g) (lost : UpLost G g) (mk : MovesKeep G g (Upst.Inv g))
    (shape : RevealShape G g) : FamReveal G g (Upst.Inv g) :=
  famReveal_of g good lost mk revealBelow (revealRare_of ok shape)
end MoulinHelped
