import MoulinTables.Witness.Engine.When.Meets
import MoulinTables.Witness.Engine.When.Points
import MoulinTables.Witness.Engine.When.Law
import MoulinTables.Witness.Engine.Honest

/-! # A run on the functionality signs whenever the tests pass: the join -/
noncomputable section
namespace MoulinTables.Run.When
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Wire.Witness Wire.Clerk Frame Over Honest
open MoulinCores (commitment)
open MoulinCores.Run.Honest (Meet host)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {k N r : ℕ} {ε : ℝ} {S : Finset p.Party} {d : F.Dg} {msg : Bytes}
  {H g hash} {key : Key} {υ t} {a : F.Index} {terms : List (Vec 6 Fq)}

/-- After the batch the run has the distribution of the run in the game on messages, on the true values. -/
theorem after_batch (fit : Fit X k N ε S key a) {n s} (pre : Prepared X key υ hash t d a n s) (f) : ∃ salt,
    let rid : F.Dg := hash (.name (.inl (Honest.order salt))); let u := streamsOf C' (t rid) (υ rid)
    n = F.name rid a ∧ lawWith (step X N H g key υ hash) ((ending terms n F.R C'.1 N r S key.pub msg).via (lateOn _ _)) (s, f) =
      (lawWith (wire H (keysOf g u a n) key ∅ C'.1 N) (ending terms n F.R C'.1 N r S key.pub msg)
        ({ book := filled n p key.pub }, vaultOf C' u key a n fun _ => none)).map fun r => (r.1, { s with desk := r.2.1, shifts := r.2.2.shifts }, f) := by
  obtain ⟨salt, h, named, rfl, fair, str, sf, desk, mine⟩ := pre
  obtain ⟨J, ha, sl, -⟩ := fit
  refine ⟨salt, rfl, ?_⟩
  have desk' : s.desk = { book := filled _ p key.pub } := desk
  rw [← desk']
  exact sameLaw p F C' N ε H g _ _ _ _ _ _ _ _ _ _ key υ s f _ _ _ J.profile J.rings (fun _ => rfl) (fun _ => rfl) desk' sf (fun j hj => by
    rw [mine j hj, show streamsOf C' _ _ = h.t from str.symm]
    exact gives valuesOut p F C' _ salt key h named _ d j a g _ _ _ J.frame fair ha sl str) (ending_after _)
theorem other_masks {u : F.Streams} {n sh} (b : Name) (hb : b ≠ n) : ((vaultOf C' u key a n sh).nonces b).mask = 0 := by
  simp only [vaultOf, update_of_ne hb]

/-- **The run signs whenever the tests pass.** -/
theorem signsWhenOnRuns : SignsWhenOnRuns := by
  intro p F C' X k N r ε S d msg H g hash key υ t a terms fit len e he
  obtain ⟨⟨o, s, f⟩, hx, he⟩ := mem_lawWith_seq.1 he
  obtain ⟨n, eo, pre⟩ := meet_prepare (all := true) programGood fit.1.frame fit.1.rules fit.2.2.2.2.2.2 d t fit.2.1 _ hx
  dsimp only at eo pre he
  subst eo
  obtain ⟨salt, rfl, law⟩ := after_batch (H := H) (g := g) (r := r) (msg := msg) (terms := terms) fit pre f
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 he
  rw [law] at hy
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  exact ⟨_, _, rfl, fun ok => serving p F.R C'.1 S N r ε H _ key msg _ _ terms fit.1.profile fit.1.rings C'.2 fit.1.frame.panels fit.2.2.2.1 fit.2.2.2.2.1
    fit.2.2.2.2.2.1 other_masks rfl len z hz ok.1 ok.2⟩
/-- **After the batch the run is that of the game on messages.** -/
theorem afterBatch : AfterBatch := by
  intro p F C' X k N r ε S d msg H g hash key υ t a terms fit ⟨o, s, f⟩ hx
  obtain ⟨n, eo, pre⟩ := meet_prepare (all := true) programGood fit.1.frame fit.1.rules fit.2.2.2.2.2.2 d t fit.2.1 _ hx
  dsimp only at eo pre
  obtain ⟨salt, rfl, law⟩ := after_batch (H := H) (g := g) (r := r) (msg := msg) (terms := terms) fit pre f
  refine ⟨_, eo, ?_⟩
  dsimp only
  rw [law, PMF.map_comp]
  refine ⟨rfl, ?_⟩
  rw [PMF.map_comp]
  exact commit_law fit.1.profile fit.1.rings C'.2 fit.1.frame.panels fit.2.2.2.2.1 fit.2.2.2.2.2.1

/-- **All tests can pass together.** -/
theorem testsMet : TestsMet := by
  intro p F C' X k N r ε S d msg key a terms rid H fit len h2 rk hr hT hc
  have J := fit.1
  have h1 := fit.2.2.2.2.2.1
  have ht := fit.2.2.2.2.2.2
  have ft := fit_sampleInBall _ hc
  let g : (z : Wire.Table F.R) → z.Val := fun
    | .hash (.lock _ _ j k) => if k = 1 then response (R := F.R) C'.1 {} {} 0 (fun _ => 2 ^ 21) 0 j else 0 | .kitKeys _ => fun _ => ((0, 1), 0, 0)
    | .hash (.body ..) => 0 | .pads _ => 0 | .coinKeys _ => 0
  have hn := MoulinTables.Honest.nonce_reaches key 0 0 ({} : Vault p)
  obtain ⟨eo, κ, hw, pass⟩ := MoulinTables.Honest.kit_reaches (verdict coinTail knownErrors) knownErrors J.profile key ft (shifts _ _ h1 h2 ht ft)
    (MoulinTables.Honest.calm key 0) rfl rfl 0 0
    ⟨update ({} : Vault p).nonces 0 (MoulinTables.Honest.calm key 0), ({} : Vault p).kits, ({} : Vault p).coins, ({} : Vault p).shifts⟩ True
  obtain ⟨t, υ, vn, vk, -, keys, -⟩ := exists_streams (C' := C') lawTouch J.frame key a (g (.coinKeys 0)) (g (.kitKeys 0)) hn hw
  simp only [update_self] at vn vk
  let hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z := fun | .name _ => rid | z => (Setting.Hash.law _ z).support_nonempty.some
  obtain ⟨⟨o, s, f⟩, hx, n, eo, pre⟩ := meet_prepare (all := false) (N := N) (H := H) (g := g) (υ := fun _ => υ) (hash := hash) programGood J.frame J.rules ht d
    (fun _ => t) fit.2.1
  dsimp only at eo pre
  subst eo
  obtain ⟨salt, en, law⟩ := after_batch (H := H) (g := g) (r := r) (msg := msg) (terms := terms) fit pre f
  replace en : n = F.name rid a := en
  let u := streamsOf C' t υ
  have wide (B : Book p) (inv : Inv n B) : Wide ∅ C'.1 (keysOf g u a n) B := by
    intro l v hv i hi hS
    have kn := inv.kit hv hi
    have sd (j) (hj : j ∉ C'.1) : ((keysOf g u a n (.kitKeys n) : KitKeys F.R) j).1 = (0, 1) := by
      rw [keysOf, if_pos rfl]
      exact Prod.ext ((keys j).1 hj).1 ((keys j).1 hj).2.1
    have lk (z) : keysOf g u a n (.hash z) = g (.hash z) := rfl
    dsimp only
    rw [decode_congr (Z' := response (R := F.R) C'.1 {} {} 0 (fun _ => 2 ^ 21) 0) fun j _ => by
      by_cases c : j ∈ C'.1
      · have s0 : Named.seeds (R := F.R) C'.1 {} (keysOf g u a n (.kitKeys (position v i).kit)) j = 0 := if_pos c
        rw [Named.accept, response_zero J.rings c]
        erw [s0]
        exact sub_eq_zero.2 (congrArg (fun k : F.R.K => (g (.hash (.lock v i j k)) : Vec 5 Fq)) (add_zero (0 : F.R.K)))
      · have s1 : Named.seeds (R := F.R) C'.1 {} (keysOf g u a n (.kitKeys n)) j = (0, 1) := (if_neg c).trans (sd j c)
        rw [kn]
        simp [Named.accept, s1, lk, g], decode_response J.rings (empty_subset _) C'.2 hS, scale_zero, add_zero]
    exact le_trans (by decide +kernel) (natAbs_le_size _ 0)
  have en' : (vaultOf C' u key a n fun _ => none).nonces n = MoulinTables.Honest.calm key 0 := by
    simp only [vaultOf, update_self]; exact vn.symm
  have ek' : (vaultOf C' u key a n fun _ => none).kits n = κ := by simp only [vaultOf, update_self]; exact vk.symm
  obtain ⟨z, hz, tame, met⟩ := meets (r := r) (msg := msg) (V := vaultOf C' u key a n fun _ => none) len J.profile J.rings C'.2 J.frame.panels fit.2.2.2.1
    fit.2.2.2.2.1 rk hr hT h1 h2 hc wide (fun b => by
      by_cases c : b = n
      · rw [c, en']; rfl
      · exact other_masks b c) rfl fun w => by
    unfold Vault.Passes
    dsimp only
    rw [en', ek']; exact pass.2 trivial
  refine ⟨g, hash, fun _ => υ, fun _ => t, (some (n, z.1), { s with desk := z.2.1, shifts := z.2.2.shifts }, f), mem_lawWith_seq.2 ⟨_, hx,
    mem_lawWith_map.2 ⟨(z.1, { s with desk := z.2.1, shifts := z.2.2.shifts }, f), by
      erw [law]; exact (PMF.mem_support_map_iff ..).2 ⟨z, hz, rfl⟩, rfl⟩⟩, ⟨_, by rw [en]⟩, rid, z.1, by rw [en], ?_⟩
  rw [← en]
  exact ⟨tame, met⟩
/-- **The premises are met on the row 17 of 25 beside 8,** on one slot with counted circuits and the sizes of `Run.Witness.Sized` (at most 128 kits in a batch,
where specs/frazil.md admits 512), by one plan for all sets `C⁺`, for each
reader of replies (also one that refuses all) and each set of 17 signers. -/
theorem row_fits : ∃ F : Frame MoulinTables.Witness.large, Run.Witness.Sized F ∧ Fintype.card F.R.Slot = 1 ∧
    (F.wide.Counted 55 70 60 ∧ F.narrow.Counted 63 95 70 ∧ F.kit.Counted) ∧
    ∃ key : Key, size key.2.2 ≤ 4 ∧ ∀ read, ∃ plan, ∀ C', ∃ a : F.Index, ∀ S : Finset MoulinTables.Witness.large.Party, #S = 17 →
      Fit (Deployment.rules (F := F) ∅ C' ⟨plan, read⟩) (2 ^ 256) 1 (MoulinCores.bits 256) S key a := by
  obtain ⟨F, cnt, sz, one, h⟩ := Run.Witness.joined_rows 1 (by simp)
  obtain ⟨key, -, h1, h2, ht⟩ := exists_key
  have := Fintype.card_le_one_iff_subsingleton.1 one.le
  refine ⟨F, sz, one, cnt, key, h2, fun read => ?_⟩
  obtain ⟨plan, -, J⟩ := h read
  exact ⟨plan, fun C' => ⟨⟨0, sz.most ▸ by norm_num⟩, fun S hS => ⟨J ∅ C' (empty_subset _), rfl,
    ⟨Subsingleton.elim .., Subsingleton.elim ..⟩, ⟨subset_univ _, hS⟩, le_rfl, h1, ht⟩⟩⟩
/-- On this row an end meets all tests at 12 digits, for each reader and all terms. -/
theorem row_meets : ∃ F : Frame MoulinTables.Witness.large, Run.Witness.Sized F ∧ Fintype.card F.R.Slot = 1 ∧ ∃ key : Key, ∀ read, ∃ plan, ∀ C', ∃ a : F.Index,
    let X := Deployment.rules (F := F) ∅ C' ⟨plan, read⟩
    ∀ S : Finset MoulinTables.Witness.large.Party, #S = 17 → ∀ (terms : List (Vec 6 Fq)) d msg, terms.length = 16 → ∃ H g hash υ t,
      ∃ e ∈ (lawWith (step X 1 H g key υ hash) (whole terms X 1 12 S d msg) ({}, start t)).support,
        Ends (C' := C') g key υ t a S msg e.1 e.2.1 fun ok V l sums o => ok ∧ ∃ x ∈ o, Met H key V l (digitError 12 17) sums x := by
  obtain ⟨F, sz, one, -, key, h2, h⟩ := row_fits
  refine ⟨F, sz, one, key, fun read => ?_⟩
  obtain ⟨plan, h⟩ := h read
  refine ⟨plan, fun C' => ?_⟩
  obtain ⟨a, h⟩ := h C'
  refine ⟨a, fun S hS terms d msg len => ?_⟩
  obtain ⟨g, hash, υ, t, e, he, -, met⟩ := testsMet _ F C' _ _ 1 12 _ S d msg key a terms d (fun _ => MoulinTables.Witness.answer) (h S hS)
    (by rw [len]; rfl) h2 (by rw [MoulinTables.Witness.large, MoulinTables.Witness.row]) (by norm_num) (by decide) MoulinTables.Witness.answer_admitted.2
  exact ⟨_, g, hash, υ, t, e, he, met⟩

end MoulinTables.Run.When
