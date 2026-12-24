import MoulinUnaided.Proof.Box.NatBase
open Common Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games
open MoulinUnaided.Box.Program (Image)
variable {G : Setup} {S S' ι κ : Type} {n : ℕ} [Fintype ι] [Fintype κ]

def Dealt.map (φ : S → S') (d : Dealt G S) : Dealt G S' := ⟨d.Y, fun o p => φ (d.point o p)⟩
def KeygenOut.map (φ : S → S') (o : KeygenOut G S) : KeygenOut G S' := ⟨o.deal.map φ, o.Δ, o.move.map φ, o.tee.map φ⟩
def ReshareOut.map (φ : S → S') (o : ReshareOut G S) : ReshareOut G S' := ⟨o.deal.map φ, o.entry.map φ, o.move.map φ⟩
theorem image_rows {φ : S → S'} (tie : κ → ι → Fp) {mask : κ → ι → S} {mask' : κ → ι → S'}
    (hm : (fun b i => φ (mask b i)) = mask') : Program.Image φ (Row.map φ ∘ ·) (rows tie mask) (rows tie mask') :=
  hm ▸ image_bind (image_fresh _) fun _ => image_bind (image_mul rfl rfl) fun _ => image_pure rfl
theorem image_untied {φ : S → S'} (κ ι : Type) [Fintype κ] [Fintype ι] :
    Program.Image φ (Row.map φ ∘ ·) (untied κ ι) (untied κ ι) := image_bind (image_fresh _) fun _ => image_rows _ rfl

variable [AddCommGroup S] [Module Fp S] [AddCommGroup S'] [Module Fp S'] (φ : S →ₗ[Fp] S')
theorem image_ties {v : κ → ι → S} {v' : κ → ι → S'} (hv : (fun b i => φ (v b i)) = v') :
    Program.Image φ (fun r => (r.1, fun b i => φ (r.2 b i))) (ties v) (ties v') :=
  hv ▸ image_bind (image_fresh _) fun _ => image_open (image_tell (comp_sub φ _ _)) fun _ => image_pure rfl
theorem image_tied {v : κ → ι → S} {v' : κ → ι → S'} (hv : (fun b i => φ (v b i)) = v') :
    Program.Image φ (Row.map φ ∘ ·) (tied v) (tied v') := image_bind (image_ties φ hv) fun _ => image_rows _ rfl
theorem image_tiedBeside {v : κ → ι → S} {v' : κ → ι → S'} (hv : (fun b i => φ (v b i)) = v') {a : κ → Fin 3 → S}
    {a' : κ → Fin 3 → S'} (ha : (fun b i => φ (a b i)) = a') :
    Program.Image φ (Row.map φ ∘ ·) (tiedBeside v a) (tiedBeside v' a') :=
  ha ▸ image_bind (image_ties φ hv) fun _ => image_rows _ (funext fun _ => funext fun i => by cases i <;> rfl)

theorem map_at (v : KeyVec S) (i : ℕ) : φ (v.at i) = KeyVec.«at» (fun b a => φ (v b a)) i := by
  unfold KeyVec.«at» nth; split
  · rfl
  · exact map_zero φ
theorem map_s (v : KeyVec S) : Prod.map (φ ∘ ·) (φ ∘ ·) v.s = KeyVec.s fun b a => φ (v b a) :=
  Prod.ext (funext fun _ => map_at φ v _) (funext fun _ => map_at φ v _)
theorem map_of (s : Both S) (gm : Fin 128 → S) :
    (fun b a => φ (KeyVec.of s gm b a)) = KeyVec.of (Prod.map (φ ∘ ·) (φ ∘ ·) s) (φ ∘ gm) := by
  funext b a
  simp only [KeyVec.of, apply_ite φ, map_nth, Prod.map]
theorem image_tags {tk : Fin 3 → S} {tk' : Fin 3 → S'} (ht : φ ∘ tk = tk') {v : KeyVec S} {v' : KeyVec S'}
    (hv : (fun b a => φ (v b a)) = v') : Program.Image φ (fun w b a => φ (w b a)) (tags tk v) (tags tk' v') :=
  ht ▸ hv ▸ image_bind (image_mul rfl rfl) fun _ =>
    image_pure (funext fun _ => funext fun _ => by simp only [map_sum, map_smul, comp_apply])
theorem image_pairing (a b : Fp) {x y : Both S} {x' y' : Both S'} (hx : Prod.map (φ ∘ ·) (φ ∘ ·) x = x')
    (hy : Prod.map (φ ∘ ·) (φ ∘ ·) y = y') : Program.Image φ (φ ∘ ·) (pairing a b x y) (pairing a b x' y') := by
  subst hx hy
  have turn {n} (v : Vec n S) : φ ∘ turned (ntts v) = turned (ntts (φ ∘ v)) := by rw [← comp_ntts]; rfl
  refine image_bind (image_mul (comp_ntts φ _) (turn _)) fun _ => image_bind (image_mul (comp_ntts φ _) (turn _))
    fun _ => image_pure (funext fun k => ?_)
  simp only [comp_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, map_add, map_smul, map_sum, poly]
theorem map_keyOn (e : Trit → S) : Prod.map (φ ∘ ·) (φ ∘ ·) (keyOn e) = keyOn (φ ∘ e) :=
  Prod.ext (funext fun _ => by simp only [keyOn, Prod.map, comp_apply, map_smul, map_add])
    (funext fun _ => by simp only [keyOn, Prod.map, comp_apply, map_smul, map_add])
theorem comp_said (g : Toss) (v : Place → S) : φ ∘ said g v = said g (φ ∘ v) := funext fun _ => by
  simp only [said, comp_apply, map_add, map_sum, map_smul]
theorem image_dealing (t : ℕ) (g : Toss) {k : Auth S} {k' : Auth S'} (hk : φ ∘ k = k') :
    Program.Image φ (Dealt.map φ) (dealing G t g k) (dealing G t g k') := by
  subst hk
  refine image_bind (image_fresh _) fun β => image_bind (image_fresh _) fun co => ?_
  have e (o : Option (Party G)) : (φ ∘ fun p : Place => p.elim k β + ∑ e, node Fp o ^ (e.val + 1) • co (e, p)) =
      fun p => p.elim (φ ∘ k) (φ ∘ β) + ∑ e, node Fp o ^ (e.val + 1) • (φ ∘ co) (e, p) :=
    funext fun p => by cases p <;> simp only [comp_apply, map_add, map_sum, map_smul, Sum.elim_inl, Sum.elim_inr]
  exact image_open (image_tell (by rw [comp_said, e])) fun _ => image_pure (congrArg (Dealt.mk _) (funext e))
theorem image_moving {base : Vec 5 S} {base' : Vec 5 S'} (hb : φ ∘ base = base') :
    Program.Image φ (Conversion.map φ) (conversion base) (conversion base') :=
  hb ▸ image_bind (image_fresh _) fun _ => image_bind (image_tiedBeside φ rfl rfl) fun _ =>
    image_bind (image_untied _ _) fun _ => image_pure rfl
theorem map_meet (s1 : Vec 5 S) (rest : Vec 6 S) : (fun x i => φ (meet s1 rest x i)) = meet (φ ∘ s1) (φ ∘ rest) :=
  funext fun _ => funext fun i => by cases i <;> exact congrFun (comp_ntt φ _) _
theorem image_entering : Program.Image φ (Loading.map φ) loading loading :=
  image_bind (image_fresh _) fun _ => image_bind (image_tags φ rfl rfl) fun _ => image_bind
    (image_tiedBeside φ (funext fun _ => funext fun i => by cases i; exacts [rfl, map_sub φ _ _]) rfl) fun _ => image_pure rfl
theorem image_handing (ρ : ℕ) (g : Toss) : Program.Image φ (ReshareOut.map φ) (reshare G ρ g) (reshare G ρ g) :=
  image_bind (image_entering φ) fun e => image_bind (image_dealing φ _ g rfl) fun _ =>
    image_bind (image_moving φ (congrArg Prod.fst (map_s φ e.k.v))) fun _ => image_pure rfl
theorem map_ext (a : Fin 3 → S) (x : Fp) : φ (ext a x) = ext (φ ∘ a) x := by
  simp only [ext, map_sum, map_smul, comp_apply]
theorem image_covering : Program.Image φ (Row.map φ ∘ ·) covering covering :=
  image_bind (image_fresh _) fun _ => image_bind (image_ties φ (funext fun _ => funext fun _ => map_ext φ _ _))
    fun _ => image_rows _ (funext fun b => by
      refine Fin.addCases (m := 3) (n := 426) (fun l => ?_) (fun l => ?_) b <;> simp only [Fin.append_left, Fin.append_right]
      rfl)

variable [One S] [One S'] {φ} (h : φ 1 = 1)
include h
attribute [local irreducible] trits signs bits Num.less num candidate pairing tied Num.hot untied covering conversion dealing tags
  Num.atMost each mul fresh open' need loading
theorem image_making (ρ : ℕ) (g : Toss) : Program.Image φ (KeygenOut.map φ) (keygen G ρ g) (keygen G ρ g) := by
  unfold keygen
  refine image_bind (image_fresh _) fun k => image_bind (image_dealing φ _ g rfl) fun deal =>
    image_bind (image_trits φ _) fun e => ?_
  have hs := map_keyOn φ e
  refine image_bind (image_moving φ (congrArg Prod.fst hs)) fun move => image_bind (image_pairing φ _ _ hs hs) fun sl => ?_
  have hg (i : ℕ) : φ (nth (intt sl) i) = nth (intt (φ ∘ sl)) i := by rw [map_nth, comp_intt]
  have hv := map_of φ (keyOn e) fun i : Fin 128 => nth (intt sl) i
  rw [hs, show (φ ∘ fun i : Fin 128 => nth (intt sl) i) = _ from funext fun i => hg i] at hv
  refine image_bind (image_fresh _) fun tk => image_bind (image_tags φ rfl hv) fun tg =>
    image_bind (image_each fun _ => image_candidate h) fun cs => ?_
  have hc : (List.ofFn (Option.map (Num.map φ) ∘ cs)).reduceOption = (List.ofFn cs).reduceOption.map (Num.map φ) := by
    rw [← List.map_ofFn, List.reduceOption_map]
  have hd (i : ℕ) : ((List.ofFn cs).reduceOption.map (Num.map φ)).getD i ⟨0, 0⟩ =
      ((List.ofFn cs).reduceOption.getD i ⟨0, 0⟩).map φ := by
    rw [← List.getD_map (f := Num.map φ)]
    exact congrArg _ (congrArg₂ Num.mk (funext fun _ => (map_zero φ).symm) (funext fun _ => (map_zero φ).symm))
  simp only [hc, hd, List.length_map]
  have hm (i : Fin 127) := hg i.succ
  refine image_open (image_need _) fun _ => image_bind (image_mul (funext hm) (funext hm)) fun sq =>
    image_bind (image_atMost h _ (hg _) _) fun b0 => image_bind (image_atMost h _ (map_sum φ _ _) _)
    fun b1 => image_bind (image_tied φ (funext fun _ => funext fun i => by fin_cases i <;> rfl)) fun row =>
    image_bind (image_bits h _) fun qb => image_bind (image_tied φ ?_) fun tz =>
    image_open (image_tell ?_) fun _ => image_pure rfl
  · rw [map_meet, ← hs]
    exact congrArg _ (funext fun c => by simp only [comp_apply, map_add, map_smul, map_sum, Prod.map])
  · rw [comp_sub, ← hv]
    exact congrArg (· - _) (funext fun p => by rcases p with p | p | p <;> rfl)
theorem image_block : Program.Image φ (φ ∘ ·) block block :=
  image_bind (image_signs φ _) fun _ => image_bind (image_bits h _) fun _ => image_bind (image_signs φ _) fun _ =>
    image_bind (image_mul (funext fun _ => by simp only [comp_apply, map_smul, map_sum])
      (funext fun _ => by simp only [comp_apply, map_sum])) fun _ =>
    image_mul rfl (funext fun _ => by simp only [comp_apply, map_smul, map_sum, map_add])
theorem image_noise : Program.Image φ φ noise noise :=
  image_bind (image_each fun _ => image_num h _) fun _ => image_bind (image_bits h _) fun _ =>
    image_bind (image_each fun _ => image_less h _ _) fun _ =>
    image_pure (by simp only [comp_apply, map_smul, map_sum, map_add])
attribute [local irreducible] noise block
theorem image_trying (r : Proof.Row) {m : KeyVec S} {m' : KeyVec S'} (hm : (fun b a => φ (m b a)) = m') {x : Both S} {x' : Both S'}
    (hx : Prod.map (φ ∘ ·) (φ ∘ ·) x = x') : Program.Image φ (Option.map (Attempt.map φ)) (attempt r m x) (attempt r m' x') := by
  subst hm hx
  unfold attempt
  refine image_bind (image_noise h) fun gn => image_bind (image_candidate h) fun a =>
    image_bind (image_candidate h) fun b => ?_
  rw [← Option.map_or]
  rcases a.or b with _ | c
  · exact image_pure rfl
  refine image_bind (image_pairing φ _ _ rfl (map_s φ m)) fun u => image_bind (image_tied φ ?_) fun _ =>
    image_bind (image_hot h c) fun _ => image_bind (image_tied φ rfl) fun _ => image_bind (image_untied _ _) fun _ =>
    image_bind (image_covering φ) fun _ => image_pure rfl
  funext _ p
  rcases p with (p | p) | p | p | p
  exacts [congrFun (comp_ntts φ _) p, congrFun (comp_ntts φ _) p, rfl, map_at φ m _, by rw [← map_val, ← map_add]; rfl]
attribute [local irreducible] attempt
theorem image_batching (r : Proof.Row) (nb : ℕ) : Program.Image φ (Batch.map φ) (batch r nb) (batch r nb) := by
  unfold batch
  refine image_bind (image_entering φ) fun e => image_bind (image_each (ψ := (Option.map (Attempt.map φ) ∘ ·)) fun b => ?_)
    fun _ => image_pure rfl
  split_ifs
  · exact image_bind (image_block h) fun x => image_each fun i => image_trying h r rfl rfl
  · exact image_pure rfl
end MoulinUnaided.Box
