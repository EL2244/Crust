import Refine.MoulinBlock.Statement.Game
import Refine.MoulinBlock.Proof.Online
import Refine.MoulinUnaided.Proof.Attempts
/-! # The messages on code are the model's -/
noncomputable section
namespace Refine.MoulinBlock
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Common.Threshold _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open _root_.MoulinUnaided (Auth KeyVec assemble)
open Refine.MoulinUnaided hiding ParamsAre LoadedIs settingOf OpenV OpenCheck Lifting rowOf openV openCheck lifting Fits exists_params
open Refine.MoulinUnaided.Code (sliceP sliceQ wordP wordQ ints_are key_is values_take load_eq kept_is take_all)
open _root_.Block (Fetched Val Field packed pubDigits)
open MoulinTracked.Signer (Slot row)

/-! ## Fields by name -/
section
variable [g : Grade]
theorem renamed_add (x y) : renamed (x + y) = renamed x + renamed y := by funext f; cases f <;> rfl
theorem renamed_zero : renamed 0 = 0 := by funext f; cases f <;> rfl
theorem renamed_load (x) : renamed (_root_.MoulinUnaided.Field.load.of x) = Field.load.of x := by funext f; cases f <;> rfl
theorem renamed_conv (x) : renamed (_root_.MoulinUnaided.Field.conv.of x) = Field.conv.of x := by funext f; cases f <;> rfl
theorem renamed_seed (x) : renamed (_root_.MoulinUnaided.Field.seed.of x) = Field.seed.of x := by funext f; cases f <;> rfl
theorem renamed_opened (x) : renamed (_root_.MoulinUnaided.Field.opened.of x) = Field.opened.of x := by funext f; cases f <;> rfl
theorem renamed_first (x : Block.KeyingShare) (gen w h) :
    renamed (_root_.MoulinUnaided.KeyingShare.first x gen w h) = x.first gen w h := by
  unfold _root_.MoulinUnaided.KeyingShare.first Block.KeyingShare.first
  rw [renamed_add, renamed_conv]
  cases gen
  · exact congrArg₂ _ (renamed_load _) rfl
  · exact congrArg₂ _ renamed_zero rfl
end

namespace Code
variable [g : Grade] (σ : Setup) {me : Fetched} (first : Bool) (pk : PK) (i : Slot) (D : Auth) (dw : Fin 768 → Fp)
theorem params_are : ParamsAre (params σ) g.size := σ.holds (fun p => ParamsAre p g.size) (exists_params g.size)
theorem rows_are (d : KeyVec) : RowsAre (settingOf me true first pk d dw i) (me.pub i) (rows σ me first pk i) :=
  have h := σ.holds _ (exists_rows (settingOf me true first pk 0 0 i) (me.pub i))
  ⟨h.digits, h.test, h.ties, h.cells, h.cover⟩
variable [X : Ext]
variable (fit : Fits me)
include fit
theorem hidden_is : hidden σ me first pk i ⦃ r => Below q r.1.val (me.lifted first i).1 ∧
    Below P r.2.val (packed pk.A (me.lifted first i) - (me.batch.2.2 i).2.2) ⦄ :=
  (lifting me true first pk 0 0 i _ (params_are σ)).1 _ _ _ _ _ (key_is σ pk).1 (rows_are σ first pk i 0 0) (sliceP σ _)
    (ints_are σ _ (fit i).1) (ints_are σ _ (fit i).2) (fit i).1 (fit i).2
theorem batchFirst_eq (l : Fp) (dealt D₀ : Auth) : batchFirst σ me first pk l dealt D₀ ⦃ v =>
    v = me.batch.first (l • (dealt + D₀)) fun a => packed pk.A (me.lifted first a) ⦄ := by
  refine spec_bind (load_eq σ first (kept_is σ first (keyed me)) l dealt D₀) ?_
  rintro _ rfl
  refine spec_bind (mapM_eq (g := fun a => Field.dw.of (Pi.single a (packed pk.A (me.lifted first a) - (me.batch.2.2 a).2.2)))
    (fun a => spec_bind (hidden_is σ first pk a fit) fun r hr => spec.ret (by rw [readAs_eq hr.2])) _) ?_
  rintro _ rfl
  refine spec.ret (congrArg₂ _ (renamed_load _) ?_)
  rw [Finset.sum_map_toList]
  exact (map_sum (AddMonoidHom.single Field.T .dw) _ _).symm.trans (congrArg _ (Finset.univ_sum_single _))
theorem sentW_is (d : KeyVec) : sentW σ me first pk i dw ⦃ r => SentWIs (settingOf me true first pk d dw i) r.1 ∧
    Below P r.2.val ((me.attempt first pk.A i).openW first dw) ⦄ :=
  spec_bind (hidden_is σ first pk i fit) fun _ hr =>
    spec_bind ((lifting me true first pk d dw i _ (params_are σ)).2.1 _ _ _ (rows_are σ first pk i dw d) (fun _ => hr.1)
      (sliceP σ dw)) fun t ht => MoulinUnaided.openW _ t ht
theorem openW_eq : openW σ me first pk i dw ⦃ v => v = Field.W.of ((me.attempt first pk.A i).openW first dw) ⦄ :=
  spec_bind (sentW_is σ first pk i dw fit 0) fun _ hr => spec.ret (by rw [readAs_eq hr.2])
theorem openV_is {H} (hH : Reads H) {msg : Bytes} (hm : msg.length ≤ Usize.max) (W' : Fin 768 → Fp) :
    openV σ me first pk i dw D msg W' ⦃ r => ∃ mu m, Gives H (digest call pk msg) mu ∧
      Gives H ((me.attempt first pk.A i).openV first call row D.1 pk.A mu W') m ∧
      Option.Rel (fun r m => SentVIs (settingOf me true first pk D.1 dw i) H mu W' m.1 r.1 ∧ Word r.2 m.2) r m ⦄ := by
  refine spec_bind (sentW_is σ first pk i dw fit D.1) fun r hr => ?_
  refine spec_bind ((lifting me true first pk D.1 dw i _ (params_are σ)).2.2 _ _ (key_is σ pk) (values_take σ D)) fun l hl => ?_
  refine spec_bind (mu_spec hH (key_is σ pk) _) fun mu hmu => ?_
  rw [σ.holds (fun s : Slice U8 => bytes s.val = msg) (exists_message hm)] at hmu
  have hw := σ.holds (fun w : Array U64 768#usize => Below P w.val W') (exists_array p_fits W' rfl)
  exact spec_mono (MoulinBlock.openV H hH _ _ l mu _ W' hr.1 hl hw) fun _ ⟨m, h1, h2⟩ => ⟨_, m, hmu, h1, h2⟩
omit fit
theorem gather_is {H} (hH : Reads H) {msg : Bytes} (hm : msg.length ≤ Usize.max) (pub W' Z) : gather σ pk pub msg W' Z ⦃ r =>
    Gives H (do
      let mu ← digest call pk msg
      let p ← pick call pk.A mu (unpack W' + pubDigits pk.A pub)
      p.mapM fun p => assemble call pk msg p W' (pubDigits pk.A pub) (liftVec g.size.lift₁ pub.1 0) Z) r ⦄ := by
  let me : Fetched := { (default : Fetched) with pub := fun _ => pub }
  have lifts := lifting me false false pk 0 0 (0 : Fin 238) _ (params_are σ)
  have rows := rows_are (me := me) σ false pk (0 : Fin 238) 0 0
  refine spec_bind (lifts.2.1 _ _ _ ⟨rows.digits, rows.test, rows.ties, rows.cells, rows.cover⟩ (by simp) (sliceP σ 0)) fun t ht => ?_
  refine spec_bind (MoulinUnaided.openW _ t ht) fun r hr => ?_
  refine spec_bind (lifts.2.2 _ _ (key_is σ pk) (values_take σ 0)) fun l hl => ?_
  refine spec_bind (mu_spec hH (key_is σ pk) _) fun mu hmu => ?_
  rw [σ.holds (fun s : Slice U8 => bytes s.val = msg) (exists_message hm)] at hmu
  have hw := σ.holds (fun w : Array U64 768#usize => Below P w.val W') (exists_array p_fits W' rfl)
  refine spec_bind (MoulinBlock.openV H hH _ _ l mu _ W' hr.1 hl hw) ?_
  rintro o ⟨m, h1, h2⟩
  cases h2 with
  | none =>
    have g := gives_pick (H := H) pk.A (bytes mu.val) (unpack W' + pubDigits pk.A pub)
    have e := Option.map_eq_none_iff.1 (h1.unique (g.bind (.pure _))).symm
    rw [e] at g
    exact spec.ret (hmu.bind (g.bind (.pure _)))
  | @some r' m h =>
    obtain ⟨s, v⟩ := r'
    refine spec_bind (MoulinBlock.openCheck _ H _ W' m.1 s _ v m.2 h.1 (params_are σ) h.2) fun c hc => ?_
    refine spec_bind (assembles H hH _ msg W' m.1 c.1 _ mu _ Z hc.1 (key_is σ pk) hmu
      (σ.holds (fun z : Array U64 1280#usize => Below P z.val Z) (exists_array p_fits Z rfl))) ?_
    rintro y ⟨y', g, e⟩
    refine spec.ret (hmu.bind (h.1.pick.gives.bind ?_))
    have : (y.map fun y => readSig (bytes y.val)) = y' := by
      rw [show (y.map fun y => readSig (bytes y.val)) = (y.map fun b => bytes b.val).map readSig by cases y <;> rfl, e]
      cases y' with
      | none => rfl
      | some σ' => exact congrArg some (readSig_assembled g)
    rw [this]
    exact g.map some
variable {c : Setting} {H mu W' p} {s : online.SentV} (h : SentVIs c H mu W' p s) (hc : c.k = g.size)
include h hc
theorem openCheck_eq (v' : Fp) :
    openCheck σ s v' ⦃ y => y = Field.masked.of (c.a.openCheck (rowOf c.k) c.d p.c c.dw W' v') ⦄ :=
  spec_bind (MoulinBlock.openCheck c H mu W' p s _ _ v' h (hc ▸ params_are σ) (wordP σ v')) fun _ hr => spec.ret (by rw [readF_one hr.2])
theorem respond_eq (party : c.party) (me : Fetched) (v' : Fp) (σ' : F) (l : Fq) (dealt : Vec 5 Fq) (dq : Vec 5 ℤ) :
    respond σ me s v' σ' l dealt dq ⦃ y => y = Field.z.of (c.a.respond p.c (l • (dealt + modq dq) + me.pads.2) σ') ⦄ := by
  refine spec_bind (sharings.2.1 _ _ _ _ _ (take_all (sliceQ σ dealt)) (sliceQ σ (modq dq))) fun sq hq => ?_
  refine spec_bind (loads.2.1 _ l sq.deref _ (wordQ σ l) (by simpa using hq)) fun ks hk => ?_
  refine spec_bind (MoulinBlock.openCheck c H mu W' p s _ _ v' h (hc ▸ params_are σ) (wordP σ v')) fun r hr => ?_
  rw [readAs_eq hk]
  refine spec_bind (MoulinUnaided.respond c H mu W' p r.1 _ σ' _ _ hr.1 party (σ.holds _ (exists_elt σ'))
    (σ.holds (fun x : Array U32 1280#usize => Below q x.val _) (exists_array q_fits _ rfl))) fun z hz => ?_
  exact spec.ret (by rw [readAs_eq hz])
end Code
end Refine.MoulinBlock
