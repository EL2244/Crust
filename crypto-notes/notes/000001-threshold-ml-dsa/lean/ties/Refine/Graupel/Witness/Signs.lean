import Refine.Graupel.Proof.Deliver
import Refine.Graupel.Witness.Joint
import Refine.Graupel.Witness.Quiet
import Refine.Graupel.Witness.Challenge
import Fips204.Proof.HintPack
/-! # A deployment on which the honest run is lucky and signs -/
noncomputable section
namespace Refine.Graupel.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset Result
namespace Signs
open _root_.Graupel.Live (inClear silentCoins silentPrimitives)

/-- The use that a label names. -/
def useOf (word : Bytes) : Use := if h : ∃ u, word = ascii (useName u) then h.choose else .unlock
theorem useOf_eq (u : Use) : useOf (ascii (useName u)) = u := by
  have h : ∃ u', ascii (useName u) = ascii (useName u') := ⟨u, rfl⟩
  rw [useOf, dif_pos h]; exact (Hash.useName_inj _ _ h.choose_spec).symm
theorem coins_fit (u : Use) (n : ℕ) : ((coinBytes u (silentCoins u)).take n).length ≤ Usize.max :=
  fits (by rw [List.length_take, coinBytes_length]; cases u <;> simp only <;> omega)
/-- The hashes X, with the PRF that gives no pads and no noise. -/
@[reducible] def silent (X : Ext) : Ext :=
  { X with
    hash_draw _ _ _ word _ _ _ length := let u := useOf (bytes word.val); ok ⟨vec _ (coins_fit u length.val)⟩
    hash_pad _ _ _ _ _ _ _ count _ := Hash.wide (List.replicate count.val 0)
    hash_view_key _ _ _ _ _ := ok (arr 32#usize 0) }
theorem padValues_zero (m : Masked) : ∃ n ≤ 2 ^ 24, padValues m 0 = List.replicate n 0 := by
  have v {n k : ℕ} : vals (0 : Fin n → ZMod k) = List.replicate n 0 := by
    rw [vals, ← List.ofFn_const]; exact congrArg _ (funext fun _ => ZMod.val_zero)
  cases m
  · exact ⟨_, by norm_num, v⟩
  · exact ⟨1, by norm_num, congrArg (fun x => [x]) ZMod.val_zero⟩
  · exact ⟨_, by norm_num, v⟩
  · exact ⟨_, by norm_num, v⟩
theorem prfs (E : Evaluator) (X : Ext) : Prfs (silent X) (silentPrimitives E).prf where
  draw k i fresh word n view source length key j string u c _ _ _ hw _ _ := by
    refine (spec_ok _).2 ?_
    refine (bytes_vec _ (coins_fit _ _)).trans ?_
    rw [hw, useOf_eq]; rfl
  pad k word low high view n source count modulus key i j m c _ _ _ _ _ _ hc := by
    obtain ⟨l, hl, e⟩ := padValues_zero m
    change count.val ≤ (padValues m 0).length at hc
    rw [e, List.length_replicate] at hc
    refine spec_mono (Hash.wide_spec _ (by rw [List.length_replicate]; omega) fun x hx => by
      rw [List.eq_of_mem_replicate hx]; norm_num) fun v hv => ?_
    change _ = (padValues m 0).take _
    rw [hv, e, List.take_replicate, min_eq_left hc]
  view_key _ _ _ _ _ _ _ _ _ _ _ _ _ := (spec_ok _).2 (bytes_arr _ _)

/-! ## The last call, read on a table -/
section
variable (O : Table')
def Passes (key μ : Bytes) (ct : Seed) (z : Vec 5 ℤ) (w₁ : Vec 6 (ZMod 16)) (pk : PK) : Prop :=
  pk.A = O (.expandA pk.rho) ∧ pk.encode = key ∧ ∃ msg, take 64 (O (.H (take 64 (O (.H pk.encode)) ++ msg))) = μ ∧
    Valid O pk msg (candidate pk (ct, sampleInBall (O (.H (List.ofFn ct)))) w₁ (modq z))
/-- The encoding of the candidate, if the verifier accepts it on the table. -/
def stockOn (key μ : Bytes) (ct : Seed) (z : Vec 5 ℤ) (w₁ : Vec 6 (ZMod 16)) : Option Bytes :=
  if h : ∃ pk, Passes O key μ ct z w₁ pk then
    some (Fips204.encodeSig (candidate h.choose (ct, sampleInBall (O (.H (List.ofFn ct)))) w₁ (modq z))) else none
theorem encode_fits (pk : PK) (y : Pick) (w₁ z) : (Fips204.encodeSig (candidate pk y w₁ z)).length ≤ Usize.max := by
  refine fits ?_
  rw [Fips204.encodeSig, Fips204.sigEncode, List.length_append, List.length_append, Fips204.hintBitPack_length,
    Hash.flatMap_length _ _ _ fun _ _ => Fips204.bitPack_length .., Vector.length_toList, candidate, List.length_ofFn]
  decide
theorem stock_fits {key μ ct z w₁} : ∀ y ∈ stockOn O key μ ct z w₁, y.length ≤ Usize.max := by
  unfold stockOn
  split
  · intro _ e; cases e; exact encode_fits ..
  · nofun
/-- The hashes X, with that last call. -/
@[reducible] def stocked (X : Ext) : Ext :=
  { X with ext_signature key μ c z w := ok (if h : ∃ p : Vec 5 ℤ × Vec 6 (ZMod 16), IntsAre z.val p.1 ∧
      IntsAre w.val (fun i => ((p.2 i).val : ℤ)) then
    (stockOn O (bytes key.val) (bytes μ.val) (Rust.fixed 48 c.val) h.choose.1 h.choose.2).pmap vec (stock_fits O) else none) }
theorem stocks (X : Ext) (pk : PK) (msg : Bytes) (hA : pk.A = O (.expandA pk.rho)) : Stocks (stocked O X) O pk msg := by
  refine ⟨stockOn O, fun key μ c z w z' w₁ hz hw => (spec_ok _).2 ?_, fun ct w₁ z valid _ _ => ?_⟩
  · have h : ∃ p : Vec 5 ℤ × Vec 6 (ZMod 16), IntsAre z.val p.1 ∧ IntsAre w.val (fun i => ((p.2 i).val : ℤ)) :=
      ⟨(centred z', w₁), hz, hw⟩
    have e1 : h.choose.1 = centred z' := List.ofFn_injective (h.choose_spec.1.symm.trans hz)
    have e2 : h.choose.2 = w₁ := funext fun i => ZMod.val_injective _
      (Int.ofNat_injective (congrFun (List.ofFn_injective (h.choose_spec.2.symm.trans hw)) i))
    rw [dif_pos h, Option.map_pmap, ← e1, ← e2]
    simp only [bytes_vec, Option.pmap_eq_map, Option.map_id']
  · have h : ∃ k, Passes O pk.encode (take 64 (O (.H (take 64 (O (.H pk.encode)) ++ msg)))) ct (centred z) w₁ k :=
      ⟨pk, hA, rfl, msg, rfl, by rw [Match.modq_centred]; exact valid⟩
    obtain ⟨e1, e2⟩ := PK.encode_inj h.choose_spec.2.1
    have e : h.choose = pk := by
      have a := h.choose_spec.1
      generalize h.choose = k at *
      cases k; cases pk
      dsimp only at *
      rw [a, hA, e1, e2]
    rw [stockOn, dif_pos h, e, Match.modq_centred]
end

/-! ## Answers with one challenge and many starts -/
theorem ball_update (o : Out) (b : Fin 256) : sampleInBall (Function.update o 7 b) = sampleInBall o := by
  have drop : (List.ofFn (Function.update o 7 b)).drop 8 = (List.ofFn o).drop 8 := by
    refine List.ext_getElem (by simp only [List.length_drop, List.length_ofFn]) fun k _ _ => ?_
    simp only [List.getElem_drop, List.getElem_ofFn]
    exact Function.update_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega) ..
  unfold sampleInBall
  rw [drop]
  generalize (List.ofFn o).drop 8 = l
  refine funext fun k => congrArg (fun f => (l.foldl f (fun _ : ℕ => (0 : ℤ), 207)).1 k.val) ?_
  funext ⟨c, i⟩ j
  dsimp only
  split
  · rename_i h
    rw [Function.update_of_ne (a := Fin.ofNat 256 ((i - 207) / 8)) fun e => by
      have := congrArg Fin.val e; simp at this; omega]
  · rfl
theorem free_byte (l : List Bytes) (h : l.length < 256) : ∃ b : Fin 256, b ∉ l.map (·.getD 7 0) := by
  by_contra! all
  have := (List.toFinset_card_le (l.map (·.getD 7 0))).trans_lt (by rwa [List.length_map])
  rw [eq_univ_of_forall fun b => List.mem_toFinset.2 (all b)] at this
  simp at this
theorem not_accepted {o : Out} {l : List Bytes} (h : o 7 ∉ l.map (·.getD 7 0)) (pk msg) : ¬ Accepted (Live.answers o) pk msg l := by
  rintro ⟨s, m, ⟨-, e⟩, -⟩
  refine h (List.mem_map.2 ⟨_, m, ?_⟩)
  have e : s.ct = take 48 o := e
  rw [Fips204.encodeSig, Fips204.sigEncode, List.append_assoc, List.getD_eq_getElem?_getD, e,
    List.getElem?_append_left (by rw [take, List.length_take, List.length_ofFn]; decide), take,
    List.getElem?_take_of_lt (by decide), List.getElem?_ofFn, dif_pos (by decide)]
  rfl
theorem mem_of_may {Z α : Type} {R : Z → Type} {g : (z : Z) → R z} {p : Prog Z R α} {a} (h : Control.May g p (· = a)) :
    a ∈ (Common.fixed g p).support := by
  induction p with
  | ret b => exact (PMF.mem_support_pure_iff ..).2 h.symm
  | draw q k ih => obtain ⟨b, m, h⟩ := h; exact (PMF.mem_support_bind_iff ..).2 ⟨b, m, ih b h⟩
  | ask z k ih => exact ih _ h

variable (D : Deployment)
/-- The deployment D with that PRF and that last call. -/
def quiet : Deployment :=
  { D with
    F := Quiet.silentWith D.F.hash
    X O := silent (stocked O (D.X O))
    oracles O := by obtain h := D.oracles O; cases h; constructor <;> assumption
    hashes O := by obtain h := D.hashes O; cases h; constructor <;> assumption
    prfs O := prfs D.E _
    reports O := D.reports O
    stored O p hT hN hi hA hh := D.stored O p hT hN hi hA hh }

theorem scaled_zero (k m : ℕ) : scaledOf k m 0 = 0 := by
  unfold scaledOf
  split
  · have : fraction 0 = 0 := by simp [fraction, partFraction]
    simp [this, centre]
  · simp
theorem nonce_zero (b : (Joint.copy inClear).Block) (g : Fin 8) : (Joint.copy inClear).ctNonce b g = 0 := by
  cases b with
  | none =>
    have : (Joint.copy inClear).ctNonce none = 0 := dif_neg fun ⟨_, _, _, e, _⟩ => nomatch e
    rw [this]; rfl
  | some β => rw [Joint.nonce_eq]; rfl
theorem passes (T : Table) (h : T.ρ = 0) : (Joint.copy inClear).passes ((Joint.copy inClear).eval T Live.streams) := by
  rw [Joint.eval_eq, Joint.passes_iff]; exact ⟨h, rfl⟩
end Signs

/-- The first T parties sign the M' that is the single byte 0, on attempt 0. -/
theorem honest_first (D : Deployment) : ∃ t I msg, D.Honest t ∅ I msg := by
  obtain ⟨h1, h2, h3⟩ := D.sizes
  refine ⟨⟨{j | j.val < D.T}, 0⟩, {0}, [0], by simp; omega, ?_, fun j hj => ⟨?_, by simp⟩, by simp, by simp [Task.Has],
    by simp, by simp⟩
  · show D.T ≤ Finset.card ({j | j.val < D.T} : Finset (Fin 128))
    rw [Fin.card_filter_val_lt]; omega
  · have : j.val < D.T := by simpa using hj
    omega
theorem reached (hD : Delivers) : Reached := fun T N sizes => by
  let D := Signs.quiet (deploymentOf (Joint.circuit Live.inClear) id reading (Joint.returns _) T N sizes)
  have st (O) (pk : PK) (msg) (hA : pk.A = O (.expandA pk.rho)) : Stocks (D.X O) O pk msg :=
    let ⟨V, a, b⟩ := Signs.stocks O (ext reading O) pk msg hA; ⟨V, a, b⟩
  refine ⟨D, rfl, rfl, ⟨_, _, _, _, id, HEq.rfl, fun tb => ?_⟩, hashOf_standard _ _ _, st, honest_first _, fun t C I msg h l hl => ?_⟩
  · obtain ⟨l, hl, e⟩ := (engine_exists (Joint.circuit Live.inClear) id reading (Joint.returns _) tb).choose_spec.1
    exact ⟨l, _, hl, e, HEq.rfl⟩
  obtain ⟨b, hb⟩ := Signs.free_byte l hl
  obtain ⟨few, many, good', any, has, -⟩ := id h
  obtain ⟨κ, draw, right, exact, luck⟩ := Quiet.lucky_at (E := Joint.copy Live.inClear)
    (hashOf (Joint.circuit Live.inClear) id reading) (fun _ => Joint.right Live.inClear Live.inClear_alike) Signs.passes Signs.scaled_zero
    Signs.nonce_zero (o := Function.update goodAnswer 7 b) (msg := msg) (by rw [Signs.ball_update]; exact good) few many good' any has
  have mem : κ ∈ ((Env.fixed (Live.answers (Function.update goodAnswer 7 b))).law keyGen).support := by
    rw [Env.law_fixed]; exact Signs.mem_of_may draw
  have one : (Env.fixed (Live.answers (Function.update goodAnswer 7 b))).Pr (D.lucky t C I msg ⟨κ, 0, 0⟩) = 1 := by
    rw [Env.Pr, Env.law_fixed, Live.fixed_one, ENNReal.toReal_one]
    exact Control.sure_bind.2 (luck.mono fun r u => (Live.sure_some κ r.1 r.2).mono fun _ v => v.2 u)
  have hA := (D.dealt_of _ (Deliver.deal_mem D _ ⟨κ, 0, 0⟩ (Signs.mem_of_may draw)) 0).1.A
  refine ⟨_, ⟨κ, 0, 0⟩, mem, right, exact, one, le_antisymm (Env.pr_le_one _ _) ?_,
    Signs.not_accepted (by rwa [Function.update_self]) _ _⟩
  exact one ▸ (hD.1 D t C I msg h).1 _ ⟨κ, 0, 0⟩ mem exact (st _ _ _ hA)
end Refine.Graupel.Witness
