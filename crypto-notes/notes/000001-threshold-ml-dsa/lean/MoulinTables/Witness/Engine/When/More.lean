import MoulinTables.Witness.Engine.When.Whole

/-! # A refusal can occur, the row with its premises, and the state after the batch -/
noncomputable section
namespace MoulinTables.Run.When
open Common Common.KeyOnly Finset Function Classical Wire Wire.Witness Wire.Clerk MoulinTables.Honest
open MoulinCores (Valid commitment)
open MoulinCores.Wire.Witness.Run (Joint)
open Run.Honest (filled After only_serve clerk_after steered_ideal)
variable {p : Profile} {R : Rings p} {C' S : Finset p.Party} {Q r : ℕ} {ε : ℝ} {H : Bytes → Out} {key : Key} {msg : Bytes} {n : Name}
  {g : (z : Wire.Table R) → z.Val} {V : Vault p} {terms : List (Vec 6 Fq)}
/-- From secrets with zero masks whose verdict refuses, some end has short noise, shut locks, a pick and a refused verdict. -/
theorem refuses (len' : terms.length + 1 = p.T₂) (hp : p.Ok) (hR : R.Ok ε) (hf : #C' = p.f) (pan : ∀ a, (∀ i, p.wide a i ⊆ p.preparers) ∧ ∀ i, p.narrow a i ⊆ p.preparers)
    (hS : S ⊆ p.preparers ∧ #S = p.T) (hQ : 1 ≤ Q) (rk : p.rank = Moulin.ranked) (hr : 11 ≤ r) (h₂ : p.T₂ ≤ 25) (h1 : size key.2.1 ≤ 4)
    (h2 : size key.2.2 ≤ 4) (hc : Admitted (sampleInBall (H (commitment H key.pub.pk msg 0)))) (wide : ∀ B, Inv n B → Wide ∅ C' g B)
    (zero : ∀ a, (V.nonces a).mask = 0) (none' : V.shifts = fun _ => none)
    (pass : ∀ w, ¬ V.Passes key ⟨n, w, n⟩ (sampleInBall (H (commitment H key.pub.pk msg 0)))) :
    ∃ e ∈ (lawWith (wire H g key ∅ C' Q) (ending terms n R C' Q r S key.pub msg) ({ book := filled n p key.pub }, V)).support,
      (size (centred (e.1.1.1.1 + (V.nonces n).mask)) < 2 ^ 20 - 196 ∧ Wide ∅ C' g e.2.1.book) ∧
        AllPicked H key { V with shifts := e.2.2.shifts } (listAt n S msg e.1.1.2) ∧
        (∃ x y j, Picked H key { V with shifts := e.2.2.shifts } (listAt n S msg e.1.1.2) 0 x y j) ∧
        ∀ x y j, Picked H key { V with shifts := e.2.2.shifts } (listAt n S msg e.1.1.2) 0 x y j →
          ¬ Vault.Passes key { V with shifts := e.2.2.shifts } x (chalAt H key (listAt n S msg e.1.1.2) x y j) := by
  let sp := Named.split (R := R) C' {} n
  obtain ⟨law, post⟩ := opening_run (w := beside H key) (C' := C') (r := r) (terms := terms) hQ (split_sums hp hR (empty_subset _) hf {} n) _ V level_filled
  obtain ⟨s, ms, qs⟩ := commit_quiet hp (C := ∅) (by simp) key n sp V 0
  replace qs : s = quiet key.1.2 (V.nonces n).mask := by
    rw [← qs, show (modq (0 : Pair).1, modq (0 : Pair).2) = (0 : Sums) from Prod.ext (funext fun _ => Int.cast_zero) (funext fun _ => Int.cast_zero), add_zero]
  have one : ((s, commitOf terms r key.pub s), V) ∈ ((lawWith (idealHost H key ∅ C' Q) (starting terms n sp r key.pub) (filled n p key.pub, V)).map
      fun r => (r.1, r.2.2)).support := by
    rw [idealHost, law]
    exact mem_lawWith_seq.2 ⟨(some s, V), mem_lawWith_map.2 ⟨(s, V), by rw [lawWith_call]; exact ms, rfl⟩, mem_lawWith_pure.2 rfl⟩
  obtain ⟨⟨o, B, V'⟩, hx, ex⟩ := (PMF.mem_support_map_iff ..).1 one
  obtain ⟨rfl, rfl⟩ : o = (s, commitOf terms r key.pub s) ∧ V' = V := Prod.mk.inj ex
  obtain ⟨⟨o', t⟩, ht, eo, st⟩ := joint_left (both_opening (H := H) (g := g) (Q := Q) (r := r) (n := n) (V := V') (terms := terms) hp hR hf pan h1) hx
  dsimp only at eo
  subst eo
  have tame : size (centred (s.1 + (V'.nonces n).mask)) < 2 ^ 20 - 196 := by
    have := Rate.size_offset 0
    rw [qs, zero, show (quiet key.1.2 0).1 + 0 = -offset 0 by simp [quiet], size_neg]
    omega
  let G : Guide p := fun _ => still
  let x₀ : Position := ⟨n, commitOf terms r key.pub s, n⟩
  let l := listAt n S msg (commitOf terms r key.pub s)
  obtain ⟨y, hy⟩ := (lawWith (host H key ∅ C' Q G (Vault.answer key)) (serveList ∅ key.pub (List.replicate (n + 1) s) l [1]) (B, V')).support_nonempty
  obtain ⟨e, tidy, -, tl⟩ := told (ready hp hS (post _ hx)) rfl none' hy
  obtain ⟨z, hz, end'⟩ := joint_left (joint_list (g := g) (Q := Q) hp hR hf h1 (fun a _ => zero a) tame (st.1.tied st.2.1))
    (steered_ideal (fun _ _ e => by simp [none'] at e) hy)
  have i0 : Inv n B := ⟨fun j hj κ e => by
      have a := ((post _ hx).mark j (by simpa using hj)).1
      dsimp only at a
      rw [a] at e
      by_contra c
      simp [held, c] at e, fun j v hv => by have := st.1.none.2.1 j; dsimp only at this; simp [this] at hv,
    fun j m o e => by have := st.1.none.1 j m; dsimp only at this; simp [this] at e⟩
  have wy : Wide ∅ C' g y.2.1 := wide _ (run_inv (serve_late ..) (B, V') i0 y (steered_ideal (fun _ _ e => by simp [none'] at e) hy))
  obtain ⟨ez, tz⟩ := end'.resolve_right fun x => x.1 wy
  refine ⟨(((s, commitOf terms r key.pub s), z.1), z.2.2), mem_lawWith_seq.2 ⟨((_, t.1), t.2), by rw [served]; exact (PMF.mem_support_map_iff ..).2 ⟨_, ht, rfl⟩,
    mem_lawWith_map.2 ⟨((z.1, z.2.1), z.2.2), by rw [served]; exact (PMF.mem_support_map_iff ..).2 ⟨z, hz, rfl⟩, rfl⟩⟩, ⟨tame, tz.twin.wide.2 wy⟩, ?_⟩
  dsimp only
  rw [tz.vault, ← tz.secrets]
  have nn : y.2.2.nonces = V'.nonces := by rw [tz.secrets]
  have kk : y.2.2.kits = V'.kits := by rw [tz.secrets]
  obtain ⟨d, len, sum, w⟩ := form (n := n) (S := S) (msg := msg) (r := r) (key := key) len' s x₀ (by simp [listAt, x₀])
  have get : (List.replicate (n + 1) s).getD x₀.attempt 0 = quiet key.1.2 (y.2.2.nonces x₀.attempt).mask := by rw [nn, ← qs]; simp [List.getD, x₀]
  rw [get] at sum w
  have rank : firstRank (chalAt H key l x₀ still) = some 0 := quiet_rank rk hr (len ▸ h₂) sum w hc
  have ch : Chosen H key G y.2.2 l 0 x₀ 0 := ⟨rfl, rank⟩
  have ps : ¬ PassAt H key G y.2.2 l 0 := fun h => by
    have h := ch.pass.1 h
    rw [show plusAt G y.2.2 l 0 = still from rfl, quiet_chal rk hr (len ▸ h₂) sum w] at h
    have := pass (commitOf terms r key.pub s)
    unfold Vault.Passes at this h
    rw [nn, kk] at h; exact this h
  rcases tl with ⟨i, hi, -, b⟩ | ⟨-, t⟩ | ⟨i, done, x, j, a, b, -, lt, dr, eq⟩
  · obtain rfl : i = 0 := by simpa [l, listAt] using hi
    change pickAt H key G y.2.2 l 0 = none at b
    simp [pickAt, ch.1, firstAdmitted_eq, ch.2] at b
  · have dr := (t 0 (by simp [listAt])).2.1
    refine ⟨fun i u hu => ?_, ⟨_, _, _, (picked_iff e).2 ⟨dr, rfl, ch⟩⟩, fun x u j pk pa => ?_⟩
    · have d : Drawn y.2.2 l y.2.2 i := fun x => by simp [Vault.shift, l, x] at hu
      obtain rfl : i = 0 := by simpa [l, listAt] using tidy _ _ _ d
      exact ⟨_, 0, (picked_iff e).2 ⟨d, (e _ u hu).symm, ch⟩⟩
    · obtain ⟨-, rfl, c⟩ := (picked_iff e).1 pk
      exact ps (c.pass.2 pa)
  · obtain rfl : i = 0 := by
      have := (List.getElem?_eq_some_iff.1 a.1).1
      simpa [l, listAt] using this
    exact absurd b ps

end MoulinTables.Run.When
namespace MoulinTables.Run.When
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Wire.Witness Wire.Clerk Frame Over Honest
open MoulinCores (commitment)
open MoulinCores.Run.Honest (Meet host)
/-- The premises of the clause on a refusal in `SignsWhenOnRuns` can hold together. -/
theorem refusal_met : ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (k N r : ℕ) (ε : ℝ) (S : Finset p.Party) (d : F.Dg)
  (msg : Bytes) (key : Key) (a : F.Index) (terms : List (Vec 6 Fq)) (rid : F.Dg) (H : Bytes → Out), Fit X k N ε S key a → terms.length + 1 = p.T₂ →
  size key.2.2 ≤ 4 → p.rank = Moulin.ranked → 11 ≤ r → p.T₂ ≤ 25 → Admitted (sampleInBall (H (MoulinCores.commitment H key.pub.pk msg 0))) → ∃ g hash υ t,
  ∃ e ∈ (lawWith (step X N H g key υ hash) (whole terms X N r S d msg) ({}, start t)).support, (∃ o, e.1 = some (F.name rid a, o)) ∧
    Ends (C' := C') g key υ t a S msg e.1 e.2.1 fun ok V l _ _ => ok ∧ AllPicked H key V l ∧ (∃ x y j, Picked H key V l 0 x y j) ∧
      ∀ x y j, Picked H key V l 0 x y j → ¬ V.Passes key x (chalAt H key l x y j) := by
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
    ⟨update ({} : Vault p).nonces 0 (MoulinTables.Honest.calm key 0), ({} : Vault p).kits, ({} : Vault p).coins, ({} : Vault p).shifts⟩ False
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
  obtain ⟨z, hz, tame, met⟩ := refuses (r := r) (msg := msg) (V := vaultOf C' u key a n fun _ => none) len J.profile J.rings C'.2 J.frame.panels fit.2.2.2.1
    fit.2.2.2.2.1 rk hr hT h1 h2 hc wide (fun b => by
      by_cases c : b = n
      · rw [c, en']; rfl
      · exact other_masks b c) rfl fun w => by
    unfold Vault.Passes
    dsimp only
    rw [en', ek']; exact pass.1
  refine ⟨g, hash, fun _ => υ, fun _ => t, (some (n, z.1), { s with desk := z.2.1, shifts := z.2.2.shifts }, f), mem_lawWith_seq.2 ⟨_, hx,
    mem_lawWith_map.2 ⟨(z.1, { s with desk := z.2.1, shifts := z.2.2.shifts }, f), by
      erw [law]; exact (PMF.mem_support_map_iff ..).2 ⟨z, hz, rfl⟩, rfl⟩⟩, ⟨_, by rw [en]⟩, rid, z.1, by rw [en], ?_⟩
  rw [← en]
  exact ⟨tame, met⟩
end MoulinTables.Run.When
namespace MoulinTables.Run.When
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Wire.Witness Wire.Clerk Frame Over Honest
open MoulinCores (commitment)
open MoulinCores.Run.Honest (Meet host)
/-- On this row the premises hold for each short key that passes its test, and an end meets all tests under each name and each hash with an admitted challenge. -/
theorem row_meets_fit : ∃ F : Frame MoulinTables.Witness.large, Run.Witness.Sized F ∧ Fintype.card F.R.Slot = 1 ∧
    (F.wide.Counted 55 70 60 ∧ F.narrow.Counted 63 95 70 ∧ F.kit.Counted) ∧ ∀ read, ∃ plan, ∀ C', ∃ a : F.Index,
    ∀ key : Key, size key.2.1 ≤ 4 → size key.2.2 ≤ 4 → KeyTest key.2 → let X := Deployment.rules (F := F) ∅ C' ⟨plan, read⟩
    ∀ S : Finset MoulinTables.Witness.large.Party, #S = 17 → Fit X (2 ^ 256) 1 (MoulinCores.bits 256) S key a ∧
      ∀ (terms : List (Vec 6 Fq)) d msg rid H, terms.length = 16 → Admitted (sampleInBall (H (commitment H key.pub.pk msg 0))) → ∃ g hash υ t,
      ∃ e ∈ (lawWith (step X 1 H g key υ hash) (whole terms X 1 12 S d msg) ({}, start t)).support, (∃ o, e.1 = some (F.name rid a, o)) ∧
        Ends (C' := C') g key υ t a S msg e.1 e.2.1 fun ok V l sums o => ok ∧ ∃ x ∈ o, Met H key V l (digitError 12 17) sums x := by
  obtain ⟨F, cnt, sz, one, h⟩ := Run.Witness.joined_rows 1 (by simp)
  have := Fintype.card_le_one_iff_subsingleton.1 one.le
  refine ⟨F, sz, one, cnt, fun read => ?_⟩
  obtain ⟨plan, -, J⟩ := h read
  refine ⟨plan, fun C' => ⟨⟨0, sz.most ▸ by norm_num⟩, fun key h1 h2 ht => ?_⟩⟩
  intro X S hS
  have fit : Fit X (2 ^ 256) 1 (MoulinCores.bits 256) S key ⟨0, sz.most ▸ by norm_num⟩ :=
    ⟨J ∅ C' (empty_subset _), rfl, ⟨Subsingleton.elim .., Subsingleton.elim ..⟩, ⟨subset_univ _, hS⟩, le_rfl, h1, ht⟩
  exact ⟨fit, fun terms d msg rid H len hc => testsMet _ F C' _ _ 1 12 _ S d msg key _ terms rid H fit
    (by rw [len]; rfl) h2 (by rw [MoulinTables.Witness.large, MoulinTables.Witness.row]) (by norm_num) (by decide) hc⟩
/-- The records of the parties and the shifts also have the distribution of the game on messages. -/
theorem after_batch_state : ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (k N r : ℕ) (ε : ℝ) (S : Finset p.Party) (d : F.Dg)
  (msg : Bytes) H g hash (key : Key) υ t (a : F.Index) (terms : List (Vec 6 Fq)), Fit X k N ε S key a →
  ∀ e ∈ (lawWith (step X N H g key υ hash) (prepare X d) ({}, start t)).support, ∃ rid, let n := F.name rid a; let u := streamsOf C' (t rid) (υ rid)
    let V := vaultOf C' u key a n fun _ => none; let P := ending terms n F.R C'.1 N r S key.pub msg
    e.1 = some (key.pub, n) ∧ (lawWith (step X N H g key υ hash) (P.via (lateOn _ _)) e.2).map (fun z => (z.1, z.2.1.desk.book, z.2.1.shifts)) =
      (lawWith (wire H (keysOf g u a n) key ∅ C'.1 N) P ({ book := filled n p key.pub }, V)).map fun z => (z.1, z.2.1.book, z.2.2.shifts) := by
  intro p F C' X k N r ε S d msg H g hash key υ t a terms fit ⟨o, s, f⟩ hx
  obtain ⟨n, eo, pre⟩ := meet_prepare (all := true) programGood fit.1.frame fit.1.rules fit.2.2.2.2.2.2 d t fit.2.1 _ hx
  dsimp only at eo pre
  obtain ⟨salt, rfl, law⟩ := after_batch (H := H) (g := g) (r := r) (msg := msg) (terms := terms) fit pre f
  refine ⟨_, eo, ?_⟩
  dsimp only
  rw [law, PMF.map_comp]
  rfl
end MoulinTables.Run.When
