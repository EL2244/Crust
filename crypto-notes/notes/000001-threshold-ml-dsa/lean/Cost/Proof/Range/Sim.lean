import Cost.Proof.Range.Opens
import Cost.Proof.Range.Held
import Cost.Proof.StepPick
/-! # The simulation as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open Cost.Nilas (ex_if ex_then ex_opt ex_pure pad loadPad loadPair storePair dig_size vec_size pad_size code_pair code_some code_of_sized wd_pad)
open Cost.Nilas.Core (table_put ev_put code_fst code_snd code_maybe ev_in sized_pair loadMod)
open Cost.Short (ev_fst ev_up ev_both ev_at ev_ff ev_sf)
open Circuit Shape
variable {F : Form} {V : View F} {K : Keying V.G} {α β : Type} {X : Fixed K} {v : Val} {r : Rep α} {r' : Rep β} {c c' c'' : Code} {n n' n'' j j' b : ℕ}
variable [Roomy F]
omit [Roomy F] in
theorem cells_blank : cellsBy K ((fun _ => none, fun _ => none) : Both V) (num 0) :=
  ⟨fun _ => get_zero _, fun _ => by rw [get_zero]; exact Nat.zero_le _, fun _ h => absurd rfl h, ∅, fun _ _ _ => rfl, by simp [apart_self]⟩
theorem weights_made (E : Fin V.G.f ↪ Party V.G) : Made 150000 fun c => ∀ v, Ev lib v (weights E) (table (weighed V.G.f)) c 1000000 := by
  have hN := (ranges (F := F)).2.1
  have s : (code (weights E)).size ≤ 140000 := (Nilas.size_fn (b := 1080) fun l => by
    have a : (code (weights E l).1).size ≤ 24 := (Small.out _).trans (by decide +kernel)
    have b := Nilas.size_fn (f := (weights E l).2) (b := 24) fun _ => (Small.out _).trans (by decide +kernel)
    have : V.G.f ≤ 42 := few (F := F)
    change (code (weights E l).1).size + (code (weights E l).2).size + 1 ≤ _; omega).trans (by change F.N * _ + 1 ≤ _; omega)
  have : Sized (quote (code (weights E))) 140000 := ⟨(size_quote _).trans_le s⟩
  refine ⟨_, fun v => (((⟨_, _, run_quote lib v (code (weights E)), listed_code (r := asCode) (fun _ => rfl) _, s⟩ :
    Ev lib v (weights E) (Cost.listed asCode) _ 140000).load (hn := up_of hN _ _) (r' := weighed V.G.f) fun z =>
      ev_both (Nilas.sized_of_code (code_fst (ev_id z.ok)) (Small.out _)) (ev_code (code_snd (ev_id z.ok)) ((loadNums _ 42 (few (F := F)) (by decide)).spec lib _)))).le
    (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- The session that a need opens or answers in. -/
def session {G : Setting} : Need G → Option (Fin G.U) | .openings κ .. | .response κ .. => some κ | _ => none
theorem need_head (y : Need V.G) : ∃ tag u, needed y = pair (num tag) u ∧ tag ≤ 7 ∧ u.fst.size ≤ 540 ∧ ∀ κ ∈ session y, u.fst = code κ := by
  have s (κ : Fin F.U) : (code κ).size ≤ 540 := (size_session κ).trans (by decide)
  rcases y with y | ⟨e, op⟩ | ⟨e, op⟩ | e | e | ⟨e, l⟩ | ⟨κ, π, w, l⟩ | ⟨κ, π, j, l, c⟩
  exacts [⟨0, _, rfl, by decide, (by decide : (num 0).size ≤ 540), nofun⟩, ⟨1, _, rfl, by decide, size_label e, nofun⟩, ⟨2, _, rfl, by decide, size_label e, nofun⟩,
    ⟨3, _, rfl, by decide, s e.1, nofun⟩, ⟨4, _, rfl, by decide, s e.1, nofun⟩, ⟨5, _, rfl, by decide, size_label e, nofun⟩,
    ⟨6, _, rfl, by decide, s κ, fun _ h => by cases h; rfl⟩, ⟨7, _, rfl, by decide, s κ, fun _ h => by cases h; rfl⟩]
variable (K) in
/-- On ((the code of a need, the bit that tells the guessed session), the desk). -/
theorem needCode : Made (2 ^ 20) fun c => ∀ (X : Fixed K) W Γ τ (y : Need V.G) g s t i, Ready W y → (∀ κ ∈ session y, sized 2 (τ = some κ) g) → At X i s t →
    ∃ j n, Ex lib 0 (J X) (pair (pair (needed y) g) t) (lift' (simulated X.E X.A τ y) s) (fun a z => (z.fst = code a.1 ∧ Met y a.1) ∧ At X (i + j) a.2 z.snd) c n ∧
      n + 2000 + (session y).elim 0 (fun _ => 9000) + j * Γ ≤ (stepPort V.G W (simFees F X.γ X.m W Γ)).fee y := by
  let rest : Code := .pair (.comp .snd (.comp .fst .fst)) .snd
  let both : Code := .pair (.pair (.comp .snd (.comp .fst .fst)) (.comp .snd .fst)) .snd
  let cs : List Code := [.comp (.comp (.pair (.comp .ask .fst) .snd) (.pair (.comp (.pair (.num 0) .id) .fst) .snd)) (.pair (.comp .fst .fst) .snd),
    .comp (answer_made' (K := K)).code rest, .comp (test_made (K := K)).code rest, .comp (keptCode 0 (sealed_made' (F := F)).code) rest, .comp (points_need (K := K)).code rest,
    .comp (spare_need (K := K)).code rest, .comp (openings_need (K := K)).code both, .comp (response_need (K := K)).code both]
  refine ⟨pick (.comp .fst (.comp .fst .fst)) cs 0, fun X W Γ τ y g s t i sure bit at' => ?_, Sized.out.trans (by decide +kernel)⟩
  have close {tag : ℕ} {c c' : Code} {n j k : ℕ} {u : Val} {r : Rep y.Ans} (ht : (needed y).fst = num tag) (hc : cs[tag]? = some (.comp c c')) (h8 : tag ≤ 7)
      (h : Acts X u (simulated X.E X.A τ y) r c n j) (e : run lib c' (pair (pair (needed y) g) t) = pure (pair u t, k)) (hk : k ≤ 20) (hr : ∀ a w, r a w → w = code a ∧ Met y a)
      (fee : n + 2300 + (session y).elim 0 (fun _ => 9000) + j * Γ ≤ (stepPort V.G W (simFees F X.γ X.m W Γ)).fee y) : ∃ j n, Ex lib 0 (J X) (pair (pair (needed y) g) t) (lift' (simulated X.E X.A τ y) s)
        (fun a z => (z.fst = code a.1 ∧ Met y a.1) ∧ At X (i + j) a.2 z.snd) (pick (.comp .fst (.comp .fst .fst)) cs 0) n ∧ n + 2000 + (session y).elim 0 (fun _ => 9000) + j * Γ ≤ (stepPort V.G W (simFees F X.γ X.m W Γ)).fee y := by
    have st : tag.size ≤ 3 := Nat.size_le.2 (by omega)
    have := Nat.mul_le_mul (show tag + 1 ≤ 8 by omega) (show 5 + 3 * tag.size + 6 ≤ 20 by omega)
    exact ⟨j, _, Ex.pick (k := tag) (m := 5) (by rw [← ht]; rfl) hc (((h s t i at').after e).mono (fun _ _ p => ⟨hr _ _ p.1, p.2.1⟩) le_rfl), by omega⟩
  rcases y with y | ⟨e, op⟩ | ⟨e, op⟩ | e | e | ⟨e, l⟩ | ⟨κ, π, w, l⟩ | ⟨κ, π, j, l, c⟩
  · refine close (tag := 0) rfl rfl (by decide) (acts_hash y) rfl (by decide) (fun _ _ p => ⟨p, trivial⟩) ?_
    have := toll_over' X.γ (1 + (code y).size + 1); have := toll_mono X.γ (show (code y).size ≤ 1 + (code y).size + 1 by omega)
    change toll X.γ _ + _ + _ + _ + 0 + _ ≤ toll (3 * X.γ + 2 ^ 14) (1 + (code y).size + 1); omega
  · exact close (tag := 1) rfl rfl (by decide) (answer_made'.spec X e op) rfl (by decide) (fun _ _ p => ⟨p, trivial⟩) (by change _ + 0 + _ ≤ 2 ^ 32 + 2 ^ 8 * X.γ + Γ; omega)
  · exact close (tag := 2) rfl rfl (by decide) (test_made.spec X _ e op) rfl (by decide) (fun _ _ p => ⟨p, trivial⟩) (by change _ + 0 + _ ≤ 2 ^ 32 + 2 ^ 8 * X.γ + Γ; omega)
  · exact close (tag := 3) rfl rfl (by decide) (acts_sealed e) rfl (by decide) (fun _ _ p => ⟨p, trivial⟩) (by change _ + 0 + _ ≤ 2 ^ 32 + 2 ^ 8 * X.γ + Γ; omega)
  · exact close (tag := 4) rfl rfl (by decide) (points_need.spec X _ e) rfl (by decide) (fun _ _ p => ⟨p, trivial⟩) (by change _ + 0 + _ ≤ 2 ^ 35; omega)
  · exact close (tag := 5) rfl rfl (by decide) (spare_need.spec X _ e l) rfl (by decide) (fun _ _ p => p) (by change _ + 0 + _ ≤ 2 ^ 32 + 2 ^ 8 * X.γ + Γ; omega)
  · exact close (tag := 6) rfl rfl (by decide) (openings_need.spec X W τ κ π w l g sure.1 sure.2 (bit κ rfl)) rfl (by decide) (fun _ _ p => ⟨p, trivial⟩)
      (by change _ + 9000 + _ ≤ 2 ^ 38 + X.m + 2 ^ 13 * X.γ + 2 * toll X.γ (W + 2 ^ 19) + 2 ^ 4 * W + 2 ^ 6 * Γ; omega)
  · exact close (tag := 7) rfl rfl (by decide) (response_need.spec X τ κ π j l c g sure.1 sure.2.1 sure.2.2 (bit κ rfl)) rfl (by decide) (fun _ _ p => ⟨p, trivial⟩)
      (by change _ + 9000 + _ ≤ 2 ^ 38 + X.m + 2 ^ 13 * X.γ + 2 * toll X.γ (W + 2 ^ 19) + 2 ^ 4 * W + 2 ^ 6 * Γ; omega)
/-- The empty desk, from (the world, the value for the caller). -/
abbrev deskCode (E : Fin V.G.f ↪ Party V.G) : Code := .pair (.num 0) (.pair (.num 0) (.pair (.num 0) (.pair (weights_made E).code
  (.pair .snd (.pair (.comp .snd (.comp .fst .fst)) (.comp .snd .fst))))))
theorem desk_start (E : Fin V.G.f ↪ Party V.G) (a : Rho × Mat) (u v : Val) (hu : world a u) : Ev lib (pair u v) (fun _ => none, fun _ => none)
    (fun s z => desk' (K := K) ⟨E, a.2, v, 0, 0, num 0⟩ s z ∧ z.fst = num 0) (deskCode E) (2 ^ 24) := by
  obtain ⟨t, j, e₁, e₂, e₃⟩ := ((weights_made E).spec (pair u v)).out
  exact ⟨pair (num 0) (pair (num 0) (pair (num 0) (pair t (pair v (pair u.fst.snd u.snd))))), 1 + (1 + (1 + (j + (1 + (5 + 3 + 1) + 1) + 1) + 1) + 1) + 1,
    by simp only [run, e₁]; rfl, ⟨⟨rfl, cells_blank, fun _ => get_zero _, fun _ => ⟨get_zero _, get_zero _, get_zero _, nofun⟩, e₂, rfl, by rw [hu.1]; rfl, hu.2⟩, rfl⟩, by omega⟩
omit [Roomy F]
theorem simCode [Fine F] : SimCode F := fun E τ => by
  have : Sized (.num τ) 65 := ⟨Nilas.size_nat (k := 64) (τ.isLt.trans (Fine.out (F := F)).2.2.2.1)⟩
  let bit : Code := ap .eq (.num τ) (.comp .fst (.comp .snd .fst))
  refine ⟨fun A k s w => ∃ v, table keyPair k v ∧ desk' (K := .plain F.view) ⟨E, A, v, 0, 0, num 0⟩ s w, deskCode (V := F.view) E,
    .ite (Short.tagIs 8) (.comp (sign_need (K := .plain F.view)).code (.pair (.comp .snd .fst) .snd)) (.comp (needCode (.plain F.view)).code (.pair (.pair .fst bit) .snd)),
    Sized.out.trans (by decide +kernel), by unfold bit Short.tagIs; exact Sized.out.trans (by decide +kernel), fun A k s w ⟨_, _, h⟩ => ⟨_, _, h.1, h.2.1⟩,
    fun a k u v hu hv => (desk_start (K := .plain F.view) E a u v hu).as fun _ p => ⟨⟨v, hv, p.1⟩, p.2⟩, fun γ m W Γ A k t₀ => ⟨?_, fun x z s h => nomatch h.1⟩⟩
  rintro x v s t _ ⟨same, sure⟩ ⟨⟨ks, hk, hd⟩, i, rfl, wr⟩
  obtain rfl : v = asked x := Sum.inl.inj same
  let X : Fixed (.plain F.view) := ⟨E, A, ks, γ, m, t₀⟩
  have at' : At X i s t := ⟨hd, wr⟩
  have close {n j : ℕ} {c : Code} (h : Ex lib 0 (J X) (pair (asked x) t) (simHost E τ A k x s) (fun y z => (z.fst = code y.1 ∧ Good x y.1) ∧ At X (i + j) y.2 z.snd) c n)
      (fee : n + 1 + j * Γ ≤ (needPort F W (simFees F γ m W Γ)).fee x) := h.out.mono fun y z g ⟨p, p'⟩ => (⟨p.1, (i + j) * Γ, ⟨⟨ks, hk, p.2.1⟩, i + j, rfl, p.2.2⟩, by rw [Nat.add_mul]; omega⟩ :
      (needPort F W (simFees F γ m W Γ)).reply x y.1 z.1.fst ∧ ∃ k', ((∃ v, table keyPair k v ∧ desk' (K := .plain F.view) ⟨E, A, v, 0, 0, num 0⟩ y.2 z.1.snd) ∧
        ∃ i, k' = i * Γ ∧ (cellTable F.r.b).Writes keyBits t₀ z.1.snd.fst (i * 2 ^ 19)) ∧ z.2 + 1 + g + k' ≤ (needPort F W (simFees F γ m W Γ)).fee x + i * Γ)
  rcases x with y | y
  · obtain ⟨tag, u, e₀, t₁, l⟩ := need_head (V := F.view) y
    have e₁ : asked (.inl y) = pair (num tag) u := by rw [← e₀]; cases y <;> rfl
    have sτ : (code τ).size ≤ 65 := Nilas.size_nat (k := 64) (τ.isLt.trans (Fine.out (F := F)).2.2.2.1)
    obtain ⟨j, n, h, fee⟩ := (needCode (.plain F.view)).spec X W Γ (some τ) y (num (if code τ = u.fst then 1 else 0)) s t i (by cases y <;> exact sure) (fun κ hκ => by
      rw [l.2 κ hκ]; exact ⟨by simp only [code, Option.some.injEq, num.injEq, Fin.val_inj], by split_ifs <;> decide⟩) at'
    have st := Nat.size_le.2 (show tag < 2 ^ 3 by omega)
    have r := Short.run_tag (E := lib) tag 8 u t
    rw [if_neg (by omega), ← e₁] at r
    refine close (j := j) (ex_zero r ((h.after (k := 1 + ((code τ).size + 5 + 1 + ((code τ).size + u.fst.size) + 1) + 1 + 1 + 1) (by rw [e₁, e₀]; rfl)).mono
      (fun _ _ p => ⟨by cases y <;> exact p.1, p.2⟩) le_rfl)) ?_
    have this_fee : (needPort F W (simFees F γ m W Γ)).fee (.inl y) = (stepPort F.view.G W (simFees F X.γ X.m W Γ)).fee y := by cases y <;> rfl
    have := l.1; rw [show Nat.size 8 = 4 by decide, this_fee]; omega
  · exact close (j := 0) (ex_pos (Short.run_tag 8 8 _ t) (by simp) (((sign_need.spec X k τ W y s t i hk sure at').after (c' := .pair (.comp .snd .fst) .snd) (k := 5) rfl).mono
      (fun _ _ p => ⟨⟨p.1.1, (congrArg Val.size p.1.1).symm.trans_le (p.1.2.trans (le_trans (by decide) (wide_min (F := F))))⟩, p.2⟩) le_rfl))
      (by change _ + (signFee (3 * γ + 2 ^ 14) F.L W + _ + _ + _) + _ + _ + _ ≤ signFee (3 * γ + 2 ^ 14) F.L W + 2 ^ 10; rw [show Nat.size 8 = 4 by decide]; omega)
end Cost.Range
