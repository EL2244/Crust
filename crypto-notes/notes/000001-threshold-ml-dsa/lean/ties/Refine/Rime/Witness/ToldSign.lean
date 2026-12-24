import Refine.Rime.Witness.Told
/-! # A reason at Sign -/
noncomputable section
namespace Rime.Tie.Witness.Whole.AtSign
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Masked Finset
open Common hiding fixed
attribute [local irreducible] gaussianSample keyCheck cells choose Wide.intt
/-- At 2 of 2 in suite 1 and toy functions there is a state of the host at which Sign refuses and names the coordinator.
The proof fills the state with the results of Recover, Offer, Commit and Reveal on the code, and the claim does not say so. -/
def Blamed : Prop := let _ : Form := { mode := .plain }
  ∃ (O : Oracles (fns (rowAt 12)) (caps (toyAt 12))) (_ : rime.Ext) (s : State (fns (rowAt 12)) _) (q : Slice U8), Computes _ O ∧
    Told.reason (κ := caps (toyAt 12)) 0 0 (.sign 0 q) s = ok (some .coordinator)
section
variable [Form]
omit [Form] in
theorem text (b : Bytes) (h : b.length < 2 ^ 20) : ∃ v : alloc.vec.Vec U8, bytes v.val = b := by
  have := usize_big
  obtain ⟨v, -, hv⟩ := spec_imp_exists (vec_spec b (by omega)); exact ⟨v, hv⟩

theorem named (h : Refines) (hB : Told.Blames) {ρ : Row} {a b w v} (toy : Toy ρ a b w v) (hρ : ρ ∈ served)
    (S : SignerSet (G (fns ρ) (caps toy))) (i j : Fin ρ.n) (hi : i ∈ S.1) (hj : j ∈ S.1) (ne : j ≠ i) (md : Form.mode = .plain) :
    ∃ (_ : rime.Ext) (s : State (fns ρ) (caps toy)) (q : Slice U8), Computes (fns ρ) (oracles toy) ∧
      Told.reason 0 0 (.sign 0 q) s = ok (some .coordinator) := by
  let X := outside (fns ρ) (oracles toy)
  have hX : Computes (fns ρ) (oracles toy) := outside_computes ..
  obtain ⟨d, ed, hd⟩ := slice_ok (paramsBytes (wire (fns ρ) (caps toy)) (description toy)) (description_room hρ (names toy))
  obtain ⟨R, K, Sg, blame⟩ := hB _ ρ hρ _ _ hX _ d (names toy) hd
  obtain ⟨-, -, L', K', Y, -⟩ := (h _ ρ hρ _ _ hX).2.2.2 _ d (names toy) hd
  obtain ⟨fresh, data, -, hdata⟩ := made toy hρ K' Y
  have rec' : IsRecord (description toy) (bytes data.deref.val) (record toy fresh) := by rw [deref_val, hdata]; exact isRecord toy fresh
  obtain ⟨r, e, -, -, hr⟩ := spec_imp_exists (K.recover (arr 32#usize (seedOf i)) data.deref)
  have k : key (arr 32#usize (seedOf i)) = seedOf i := fixed_arr 32#usize _
  obtain ⟨s, es, si, -⟩ := recovers toy fresh hρ i
  have hr := (hr _ rec').2 i (by rw [k]; exact lists toy i)
  rw [k] at hr
  obtain ⟨x, rfl, hx, -⟩ := gives hr es
  have Sx := fun st => Sg _ _ _ st hx
  let f := Array.repeat 48#usize 0#u8
  obtain ⟨z, eo, hd₀, -, -, ho⟩ := spec_imp_exists ((Sx ⟨fun _ => true, fun _ => none, fun _ => none⟩).offer f)
  obtain ⟨q₁, hq₁⟩ := text (B.bytes hd₀ ++ B.bytes (0 : Key)) (by simp)
  obtain ⟨c, -, -, -, hc, -⟩ := commit_step Sx ho q₁ 0 hq₁ f fun k => by rw [values_nonce]; rfl
  generalize valuesAt (oracles toy) (group toy fresh) s hd₀ 0 = u at hc
  obtain ⟨other, bad⟩ : ∃ o : Dig, (hs (oracles toy) (.commit (group toy fresh).gid j 0)).1 ≠ o := by
    generalize (hs (oracles toy) (.commit (group toy fresh).gid j 0)).1 = g
    by_cases c : g = 0
    · exact ⟨1, by rw [c]; exact fun e => absurd (congrFun e 0) (by decide)⟩
    · exact ⟨0, c⟩
  let cms : Fin ρ.n → Dig := fun l => if l = i then u.commit else other
  have cj : cms j = other := if_neg ne
  have five : #S.1 ≤ 5 := (card_le_univ _).trans (by simpa using toy.small)
  have Kb := (masked_facts ρ hρ).1
  have lr : (revealBytes hd₀ S cms 0 [] []).length < 2 ^ 20 := by
    have := congrArg List.length (members_eq S.1 cms)
    rw [row_length, listOf_length] at this
    simp only [revealBytes, this, wraps_length, le16, List.length_append, List.length_cons, List.length_nil, length_B]
    omega
  have lt : setNo S.1 < 2 ^ 16 := (setNo_lt _).trans_le (Nat.pow_le_pow_right two_pos (show ρ.n ≤ 16 by have := toy.small; omega))
  obtain ⟨r₂, hr₂⟩ := text _ lr
  obtain ⟨nil, hn⟩ := some_slice [] (by decide)
  obtain ⟨-, z', -, -, -, -, hz⟩ := reveal_step Sx (S := S) (cms := cms) (sum := 0) (by rw [si]; exact hi) (n := ⟨.ofNatLT _ lt⟩) rfl hc
    (by rw [si]; exact if_pos rfl) r₂ hr₂ hn (Tie.dig_arr _)
  generalize hses : sessionAt (oracles toy) (group toy fresh) S cms 0 [] [] = ses at hz
  have sS : ses.S = S := by rw [← hses]; rfl
  have sC : ses.commits = cms := by rw [← hses]; rfl
  obtain ⟨q, hq⟩ := text (signBytes hd₀ S 0) (by
    rw [signBytes, List.length_append, row_length, listOf_length, length_B]; omega)
  have hh : handle q.deref = hd₀ := by rw [handle, fixed, deref_val, hq, signBytes, fix_append]
  let st : Model.Store ρ ((fns ρ).world (caps toy)) := ⟨fun _ => true, fun _ => none, fun _ => some (u, ses)⟩
  let σ : State (fns ρ) (caps toy) := ⟨seedOf, fun _ => none, some (description toy), [], [(x, i, group toy fresh)],
    fun _ => ⟨fun _ => none, fun _ => none, fun _ => some (z', ses), fun _ => none⟩, [], false⟩
  have dead : (step (oracles toy) (group toy fresh) s () (.sign hd₀ 0) st).1 = none := by
    refine (session_sign _ _ _ () st _ hd₀ u 0 rfl).trans (if_neg fun c => ?_)
    have := c.1 j
    rw [opensAt, if_pos (by rw [sS]; exact hj), sC, cj] at this
    exact bad this
  have why := (blame σ 0 0 0 q.deref).2.2 (x, i, group toy fresh) _ s st (z', ses) (u, ses) (0, fun _ => true) rfl rfl hx (by rw [hh]; exact hz) rfl
    (by rw [IsSign, hh, deref_val, hq]; simp [md, sS]) (by rw [hh]; exact dead)
  refine ⟨X, σ, q.deref, hX, why.trans (congrArg (fun w => ok (some w)) ?_)⟩
  unfold signBlame
  dsimp only
  cases e : List.find? _ (listOf ses.S.1) with
  | none =>
    have := List.find?_eq_none.1 e j ((mem_listOf ..).2 (by rw [sS]; exact hj))
    rw [sC, cj] at this
    exact absurd (@decide_eq_true _ _ bad) this
  | some l => rfl
end
theorem blamed (h : ∀ [Form], Form.bound = false → Refines ∧ Told.Blames) : Blamed := by
  let _ : Form := { mode := .plain }
  obtain ⟨X, s, q, c, r⟩ := named (h rfl).1 (h rfl).2 (toyAt 12) (List.mem_append_left _ (.head _))
    ⟨Finset.univ, rfl⟩ (0 : Fin 2) (1 : Fin 2) (Finset.mem_univ _) (Finset.mem_univ _) (by decide) rfl
  exact ⟨_, X, s, q, c, r⟩
end Rime.Tie.Witness.Whole.AtSign
