import Signer.MasksA
import Signer.Hide
import Signer.Laws
import Problems.Filter.Filter
import Signer.BackMass
/-! The seeds of the calls are hidden: the streams of ExpandMask are fresh. -/
namespace MlDsa.Signer.Sd.Mk
open Skel Skel.Q Skel.Dist Classical
open Problems (Y bytesOf)
open Problems.PF (bytesOf_length bytesOf_inj E_one)
open Orc (octets chunk)
variable {P I : Type} {G : Reg XQ Y}

theorem fullY : Full (FinSum.univ Y) := ⟨FinSum.nodup_univ, FinSum.mem_univ⟩
theorem neY : FinSum.univ Y ≠ [] := List.ne_nil_of_mem (FinSum.mem_univ fun _ => 0)
noncomputable def seedLaw (u : List I) : Dist (I → Y) := prodF (fun _ => unif (FinSum.univ Y)) (fun _ _ => 0) u
noncomputable def blockLaw (K : List (I × Nat)) : Dist (I × Nat → Bytes) := prodF (fun _ => octets 4480) (fun _ => []) K
theorem seed_places {u : List I} (hn : u.Nodup) : ∃ set, Places (seedLaw u) (unif (FinSum.univ Y)) (· ∈ u) (fun Φ j => Φ j) set :=
  ⟨_, places_prod (mass_unif neY) _ hn⟩
theorem block_places {K : List (I × Nat)} (hn : K.Nodup) : ∃ set, Places (blockLaw K) (octets 4480) (· ∈ K) (fun Φ j => Φ j) set :=
  ⟨_, places_prod (Orc.octets_mass _) _ hn⟩
theorem seed_mass (u : List I) : (seedLaw u).mass = 1 := prodF_mass _ (fun _ => mass_unif neY) _

/-- Chunk a of the 70 chunks of attempt j under the seed y. -/
def mpt (y : Y) (j a : Nat) : XQ := (.shake256, bytesOf y ++ [(7 * j + a / 10) % 256, (7 * j + a / 10) / 256], a % 10)
theorem mpt_inj {y y' : Y} {j j' a a' : Nat} (ha : a < 70) (ha' : a' < 70) (e : mpt y j a = mpt y' j' a') :
    y = y' ∧ j = j' ∧ a = a' := by
  simp only [mpt, Prod.mk.injEq, true_and] at e
  obtain ⟨e1, e2⟩ := List.append_inj e.1 (by rw [bytesOf_length, bytesOf_length])
  simp only [List.cons.injEq, and_true] at e2
  have := e.2
  exact ⟨bytesOf_inj e1, by omega, by omega⟩
def tblD (K : List (I × Nat)) (σ : I → Y) (Ψ : I × Nat → Bytes) : Table XQ Y :=
  K.flatMap fun k => (List.range 70).map fun a => (mpt (σ k.1) k.2 a, chunk (Ψ k) a)
theorem mem_tblD {K : List (I × Nat)} {σ Ψ e} : e ∈ tblD K σ Ψ ↔ ∃ k ∈ K, ∃ a, a < 70 ∧ (mpt (σ k.1) k.2 a, chunk (Ψ k) a) = e := by
  simp only [tblD, List.mem_flatMap, List.mem_map, List.mem_range]
theorem chunk_block (b : Bytes) {d o n a : Nat} (hd : d = 64 * o) (h : 64 * a + 64 ≤ n) :
    chunk ((b.drop d).take n) a = chunk b (o + a) := funext fun j => by
  have := j.isLt
  simp only [chunk, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  rw [if_pos (by omega), show d + (64 * a + j.val) = 64 * (o + a) + j.val by omega]
theorem hash_chunks {h : XQ → Y} {d : Dom} {x b : Bytes} {k : Nat} (hl : b.length = 64 * k) (hb : ∀ v ∈ b, v < 256)
    (e : ∀ a < k, h (d, x, a) = chunk b a) : Gives h (hash d x (64 * k)) b := by
  have g := Lang.hash_gives h d x (64 * k)
  rwa [stream_chunks h d x b k hl hb e] at g
theorem mask_gives {h : XQ → Y} {y : Y} {j : Nat} {b : Bytes} (hb : (octets 4480).Supp b) (e : ∀ a < 70, h (mpt y j a) = chunk b a) :
    Gives h (mskS y (7 * j)) (cut (Spec.unpacked 20 524288 b 0)) := by
  obtain ⟨hl, hv⟩ := Orc.octets_supp hb
  have g : Gives h ((List.range 7).mapM fun r => hash .shake256 (bytesOf y ++ [(7 * j + r) % 256, (7 * j + r) / 256]) 640)
      ((List.range 7).map fun r => (b.drop (r * 640)).take 640) := Orc.gives_mapM _ fun r hr => by
    have hr := List.mem_range.1 hr
    refine hash_chunks (k := 10) (by rw [List.length_take, List.length_drop, hl]; omega)
      (fun v m => hv v (List.mem_of_mem_drop (List.mem_of_mem_take m))) fun a ha => ?_
    rw [chunk_block b (o := 10 * r) (by omega) (by omega), ← e (10 * r + a) (by omega), mpt, show (10 * r + a) / 10 = r by omega,
      show (10 * r + a) % 10 = a by omega]
  have f : ((List.range 7).map fun r => (b.drop (r * 640)).take 640).flatten = b := by
    rw [← List.flatMap_def]; exact Sig.Encode.flatMap_blocks 640 7 b (by omega)
  have := (g.bind (f := fun v => Prog.ret (Spec.unpacked 20 524288 v.flatten 0)) rfl).map cut
  rw [f] at this
  exact this

theorem hop_masks {u : List I} (hu : u.Nodup) (all : ∀ i, i ∈ u) {K : List (I × Nat)} (hK : K.Nodup)
    (inK : ∀ i j, j < 1024 → (i, j) ∈ K) (ix : Nat → I) {B : QP G (MQ P) MA Bool} {q s m : Nat} (hq : B.Budget MQ.isXof 0 q)
    (hs : B.Budget (fun _ => 0) 1 s) (hm : B.Budget MQ.isNext 0 m) {η : Rat} (hη : 0 < η) :
    (seedLaw u).E (fun σ => val (FinSum.univ Y) [] (served (fun i _ => .ret (σ (ix i))) mskS B)) ≤
      (1 + η) * ((blockLaw K).E (fun Ψ => val (FinSum.univ Y) [] (served (fun i _ => .ret (ix i))
        (fun i κ => .ret (cut (Spec.unpacked 20 524288 (Ψ (i, κ / 7)) 0))) B)) + q * (u.length * (1 / 2 ^ 512))) +
      (1 + η⁻¹) * (4 * s * s * (u.length * (1 / 2 ^ 512))) + u.length * (u.length * (1 / 2 ^ 512)) := by
  have hp : ∀ y : Y, (unif (FinSum.univ Y)).Pr (fun y' => @decide (y' = y) (propDecidable _)) ≤ 1 / 2 ^ 512 := fun y =>
    Rat.le_trans (le_of_eq' (E_congr _ fun _ => congrArg (fun i => ind (@decide _ i)) (Subsingleton.elim _ _))) (Problems.PF.y_point y)
  have mD : (blockLaw K).mass = 1 := prodF_mass _ (fun _ => Orc.octets_mass _) _
  rw [← val_coin]
  refine hide_val fullY (seed_mass u) mD (u := fun σ Ψ => tblD K σ Ψ) hη (fun Ψ x => ?_)
    (fun Ψ => (served_cl (a := 0) (fun _ _ => by exact trivial) (fun _ _ => by exact trivial) hq hm).mono (by omega)) (fun _ => served_q hs)
    (K.flatMap fun k => (FinSum.univ Y).flatMap fun y => (List.range 70).map (mpt y k.2)) fun zs hn hz => ?_
  · refine Rat.le_trans (E_mono _ fun σ => ?_) (Cover.Hid.guess_le (y₀ := fun _ => 0) neY hu all hp (chunk x.2.1 0))
    dsimp only
    cases e : look (tblD K σ Ψ) x with
    | none => show ind false ≤ _; split <;> decide +kernel
    | some y =>
      obtain ⟨k, _, a, _, z⟩ := mem_tblD.1 (look_in e)
      have z1 : mpt (σ k.1) k.2 a = x := congrArg Prod.fst z
      rw [if_pos ⟨k.1, by rw [← z1]; exact (Orc.chunk_zero _ _).symm⟩]
      exact ind_le_one _
  have mμ := tabs_mass fullY G.y0 zs
  have re : ∀ (σ : I → Y) F, (tabs (FinSum.univ Y) G.y0 zs).E F =
      (blockLaw K).E fun Ψ => (tabs (FinSum.univ Y) G.y0 zs).E fun h => F (over (tblD K σ Ψ) h) := fun σ F =>
    layer' _ (fun k b => (List.range 70).map fun a => (mpt (σ k.1) k.2 a, chunk b a)) hK (fun k hk F => by
      have := again_chunks G.y0 hn 70 (mpt (σ k.1) k.2) (fun a ha => hz _ (List.mem_flatMap.2 ⟨k, hk, List.mem_flatMap.2
        ⟨_, FinSum.mem_univ _, List.mem_map.2 ⟨a, List.mem_range.2 ha, rfl⟩⟩⟩)) F
      rwa [show 64 * 70 = 4480 from rfl] at this) F
  have same : ∀ σ Ψ h, (blockLaw K).Supp Ψ →
      ev (over (tblD K σ Ψ) h) ind (served (fun i _ => .ret (σ (ix i))) mskS B) G.v0 ≤
      ev (over (tblD K σ Ψ) h) ind (served (fun i _ => .ret (ix i))
        (fun i κ => .ret (cut (Spec.unpacked 20 524288 (Ψ (i, κ / 7)) 0))) B) G.v0 + if Cover.Hid.Inj σ then 0 else 1 :=
    fun σ Ψ h hΨ => by
      split
      · next hσ =>
        rw [Rat.add_zero]
        refine served_le _ (pre := fun i _ => .ret (σ (ix i))) (pre' := fun i _ => .ret (ix i)) (msk := mskS)
          (msk' := fun i κ => .ret (cut (Spec.unpacked 20 524288 (Ψ (i, κ / 7)) 0))) (fun y i => y = σ i)
          (fun i p g g' hg => hg _ (ix i) rfl) (fun b i j g r hj => ?_) B _
        subst r
        rw [pv_of_gives g (mask_gives (prodF_supp hΨ _ (inK i j hj)) fun a ha =>
          over_mem (mem_tblD.2 ⟨(i, j), inK i j hj, a, ha, rfl⟩) (fun y' m => ?_) h)]
        · show _ ≤ g (cut (Spec.unpacked 20 524288 (Ψ (i, 7 * j / 7)) 0))
          exact le_of_eq' (by rw [Nat.mul_div_cancel_left j (show 0 < 7 by decide)])
        · obtain ⟨⟨i', j'⟩, _, a', ha', z⟩ := mem_tblD.1 m
          obtain ⟨x1, x2, x3⟩ := mpt_inj ha' ha (congrArg Prod.fst z)
          cases hσ _ _ x1
          cases x2
          cases x3
          exact (congrArg Prod.snd z).symm
      · have a := ev_le (R := G) (over (tblD K σ Ψ) h) (test_ind id) (served (fun i _ => .ret (σ (ix i))) mskS B) G.v0
        have b := ev_nonneg (R := G) (over (tblD K σ Ψ) h) ind_nonneg (served (fun i _ => .ret (ix i))
          (fun i κ => .ret (cut (Spec.unpacked 20 524288 (Ψ (i, κ / 7)) 0))) B) G.v0
        rw [Reg.nrm_v0] at a
        have a' : ev (over (tblD K σ Ψ) h) ind (served (fun i _ => .ret (σ (ix i))) mskS B) G.v0 ≤ 1 := a
        grind
  have clash := Cover.Hid.clash_le (y₀ := fun _ => 0) neY hu all hp
  refine Rat.le_trans ?_ (Rat.add_le_add_left.2 clash)
  show (tabs (FinSum.univ Y) G.y0 zs).E (fun h => (seedLaw u).E fun σ => _) ≤ _ + (seedLaw u).E _
  rw [E_comm, E_congr (blockLaw K) fun Ψ => E_comm (tabs (FinSum.univ Y) G.y0 zs) (seedLaw u) _, E_comm (blockLaw K) (seedLaw u), ← E_add]
  refine E_mono _ fun σ => ?_
  rw [re σ]
  refine Rat.le_trans (E_mono_supp fun Ψ hΨ => E_mono _ fun h => same σ Ψ h hΨ) (le_of_eq' ?_)
  simp only [E_add, E_one mμ, E_one mD]
end MlDsa.Signer.Sd.Mk
