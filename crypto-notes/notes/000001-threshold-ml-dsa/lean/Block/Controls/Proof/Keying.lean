import Block.Controls.Proof.Moves
/-! # Key generation and resharing at party 0, for all draws -/
noncomputable section
namespace Block.Controls
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Middle
open MoulinTracked.Signer (Kit Slot row noise lines18)
set_option linter.unusedSectionVars false
variable [kit : Kit] [NeZero kit.m]
open IdealSigner (Oracle)

theorem set_set (m : Machine) (n r r') : (m.set n r).set n r' = m.set n r' := by simp [Machine.set]
theorem set_runs (m : Machine) (n r) : (m.set n r).runs n = r := update_self ..
theorem slotsAt_zero : slotsAt 0 = 0 := funext fun g => by
  have : (fun a : Fin 3 => slotOf (0 : Vec 6 Fp) (finProdFinEquiv (g.2, a)) g.1) = 0 := funext fun _ => by simp [slotOf, slot]
  rw [slotsAt, this, map_zero]; rfl
variable (g : Table) (sid : ℕ) (t : Task) (s : Pair) (x : Keying) (D : Auth) (m₀ : Machine)
def W0 : Weights := g (.weights (label sid) x.sd)
def A0 : Mat := g (.expandA x.sd.rho)
def conv : Wide Fp := (fun k => x.M.1.s1 k - x.wide.1 k, fun l => x.mb l - x.wide.2 l)
def Xi : Fin 21 → Fp := x.X (W0 g sid x) + Block.shift (W0 g sid x) D (conv x).2
def bb : F := if t.gen then bitsOf (testBits s) else 0
def tt : Vec 6 Fp := if t.gen then maskedImage (A0 g x) s x.κ else 0
def km (L : List In) : Machine := m₀.set sid (Run.keying sid t L)
abbrev x₁ : In := .sums D (conv x).1 (conv x).2
abbrev view₂ : List In := [.seed x.sd, x₁ x D]
abbrev x₃ : In := .opened (Xi g sid x D) (bb t s) (tt g t s x)
abbrev view₅ : List In := x₃ g sid t s x D :: .go :: .committed :: view₂ x D
abbrev place (L : List In) : Place := ⟨sid, t, none, L⟩
/-- What party 0 lists itself. -/
def own : Fin 21 → Fq := if t.gen then listing (W0 g sid x) (m₀.got sid false).dealt.2 else 0
/-- Party 0 holds the true values, and `D` is the true load. -/
structure Holds : Prop where
  keying : (m₀.got sid false).keying = x.total s
  wide : (m₀.got sid false).wide = x.wide
  gen : t.gen → D = 0
  load : ¬ t.gen → D = t.weight Fp 0 • m₀.sh (t.old.getD 0) - x.M ∧ ∀ j, keyError x.M D j = 0
  owns : ∀ L, Owns 0 (place sid t L)
variable {g sid t s x D m₀} {e : Fetched → Fetched}
theorem km_step (L y) : (km sid t m₀ L).step 0 sid (.inr y) = (km sid t m₀ L).keying 0 sid sid t (y :: L) := by
  simp only [Machine.step, km, set_runs]
theorem km_next (L L') : (km sid t m₀ L).set sid (Run.keying sid t L') = km sid t m₀ L' := set_set ..
theorem km_got (L) : (km sid t m₀ L).got = m₀.got := rfl
section
variable (H : Holds sid t s x D m₀) (z : Prep × Pair) {σ : Type} {A : Acts σ} (B : σ)
include H
theorem Holds.ite : (if t.gen then 0 else D) = D := by split_ifs with h; exacts [(H.gen h).symm, rfl]
theorem k₀ : RunOn e g 0 A (m₀.keying 0 sid sid t []) z B = .pure (((none, []), km sid t m₀ []), z,
    (A (.send (place sid t []).at (Field.load.of D + Field.conv.of (conv x))) B).2) := by
  refine run_send _ ?_ _
  rw [H.keying, H.wide]
  refine (Keying.first_total ..).trans (congrArg (· + _) ?_)
  by_cases h : t.gen
  · rw [H.gen h, Field.of_zero]; exact if_pos h
  · rw [(H.load h).1]; exact if_neg h
theorem k₁ : RunOn e g 0 A ((km sid t m₀ []).step 0 sid (.inr (x₁ x D))) z B = .pure (((none, []), km sid t m₀ [x₁ x D]), z,
    (A (.send (place sid t [x₁ x D]).at (Field.seed.of fun ι => group x.sd ι)) B).2) := by
  rw [km_step, ← km_next [] [x₁ x D]]; exact run_send _ (by rw [km_got, H.keying]; exact Keying.seed_total ..) _
theorem k₂ : RunOn e g 0 A ((km sid t m₀ [x₁ x D]).step 0 sid (.inr (.seed x.sd))) z B =
    RunOn e g 0 A (km sid t m₀ (view₂ x D)).quiet z (A (.commit (place sid t (view₂ x D)).at 0) B).2 := by
  rw [km_step, ← km_next [x₁ x D] (view₂ x D)]
  refine run_commit _ ?_ _
  rw [km_got, H.keying]
  refine (Keying.seedCheck_total (gen := t.gen) ..).trans ?_
  by_cases h : t.gen
  · simp [h]
  · simp [h, (H.load h).2]
omit H in
theorem k₃ (L) : (km sid t m₀ L).step 0 sid (.inr .committed) =
    (km sid t m₀ L).given (act (.release (place sid t L).at)) (km sid t m₀ (.committed :: L)).quiet := by
  rw [km_step, ← km_next L (.committed :: L)]; rfl
theorem k₄ (p : (A (.passes (place sid t (view₂ x D)).at) B).1) :
    RunOn e g 0 A ((km sid t m₀ (.committed :: view₂ x D)).step 0 sid (.inr .go)) z B =
      .pure (((if t.gen then some (sid, x.sd, own g sid t x m₀) else none, []), km sid t m₀ (.go :: .committed :: view₂ x D)), z,
      (A (.send (place sid t (.go :: .committed :: view₂ x D)).at (Field.opened.of (fun ι => group (Xi g sid x D) ι, bb t s,
        slotsAt (tt g t s x)))) (A (.passes (place sid t (view₂ x D)).at) B).2).2) := by
  rw [km_step]
  refine (run_passes p).trans ((run_ora ..).trans ((run_ora ..).trans ((run_send
    (Field.opened.of (fun ι => group (Xi g sid x D) ι, bb t s, slotsAt (tt g t s x))) ?_ _).trans ?_)))
  · rw [km_got, H.keying, if_pos (show t.first 0 = true from decide_eq_true fun _ _ => Nat.zero_le _)]
    refine (congrArg (· + _) (Keying.opened_total (gen := t.gen) ..)).trans ((Field.of_add ..).symm.trans (congrArg _ ?_))
    refine Prod.ext (funext fun ι => (group_add ..).symm.trans ?_) ((add_zero _).trans ?_)
    · exact congrArg (fun d => group (x.X _ + Block.shift _ d _) ι) H.ite
    · unfold bb tt; split_ifs; exacts [rfl, by rw [slotsAt_zero]; rfl]
  · rw [km_next, km_got]
    refine congrArg (fun o => PMF.pure (((o, []), _), _)) ?_
    show (if t.gen then _ else _) = _
    unfold own; split_ifs <;> rfl
theorem k₅ : RunOn e g 0 A ((km sid t m₀ (.go :: .committed :: view₂ x D)).step 0 sid (.inr (x₃ g sid t s x D))) z B =
    RunOn e g 0 A (km sid t m₀ (view₅ g sid t s x D)).quiet z (A (.commit (place sid t (view₅ g sid t s x D)).at 0) B).2 := by
  rw [km_step]
  refine (run_ora ..).trans ((run_ora ..).trans ((run_commit 0 ?_ _).trans (by rw [km_next])))
  rw [km_got, H.keying]
  refine (Keying.openedCheck_total (gen := t.gen) (Y := Xi g sid x D - Block.shift _ (if t.gen then 0 else D) _) ..).trans ?_
  have : Xi g sid x D - Block.shift (W0 g sid x) D (conv x).2 = x.X (W0 g sid x) := add_sub_cancel_right ..
  simp only [W0] at this
  rw [H.ite, this]
  by_cases h : t.gen <;> simp [h, bb, tt, A0]
end
variable {c : Cfg e} {cmds notes} {w w' m' : Machine} {z z' : Prep × Pair} {B : Board rounds}
variable (sid t) in
/-- The session after its first round. -/
def rest (list : List In → Relay e (Fin 21 → Fq)) (v : Val) : Relay e (List In × Auth × Vec 5 ℤ × Key) := do
  let x₁ := In.sums (v .load) (v .conv).1 (v .conv).2
  let (_, u) ← round 0 sid (.inr x₁) (place sid t [x₁]); let sd : LateSeed := ungroup (u .seed)
  vow 0 sid (.seed sd) (place sid t [.seed sd, x₁]); let l ← list [.seed sd, x₁]
  let (l', o) ← round 0 sid (.inr .go) (place sid t [.go, .committed, .seed sd, x₁])
  let t' := invFun slotsAt (o .opened).2.2; let x₃ := In.opened (ungroup (o .opened).1) (o .opened).2.1 t'
  let L := [x₃, .go, .committed, .seed sd, x₁]; let y := In.listed fun j => if j = 0 then l + l' else 0
  vow 0 sid x₃ (place sid t L); let _ ← go 0 sid (.inr y)
  pure (y :: L, v .load, dqOf (v .load) (v .conv).1, keyOf sd t')
theorem keying_eq (start list) : keying (R := edited caps e) sid t start list =
    round 0 sid (.inl start) (place sid t []) >>= fun r => rest sid t list r.2 := rfl
theorem yields_keying (H : Holds sid t s x D m₀) {list : List In → Relay e (Fin 21 → Fq)} {l nt}
    {P : Option (List In × Auth × Vec 5 ℤ × Key) → Cfg e → Prop}
    (A : At c cmds notes 0 (km sid t m₀ []) w (z, B)) (F : Fresh B (16 * sid + 1))
    (hl : ∀ c m B j, At c cmds notes 0 m w (z, B) → B.leave 0 = some (place sid t (view₂ x D)).at → B.Passes bad (place sid t (view₂ x D)).at →
      Fresh B j → Yields g (list (view₂ x D)) c (some l) fun c' => ∃ B', B'.leave 0 = some (place sid t (view₂ x D)).at ∧
        B'.Passes bad (place sid t (view₂ x D)).at ∧ Fresh B' j ∧ At c' cmds notes 0 m w' (z', B'))
    (last : ∀ B, B.leave 0 = some (place sid t (view₅ g sid t s x D)).at ∧ B.Passes bad (place sid t (view₅ g sid t s x D)).at →
      Run0 e g 0 ((km sid t m₀ (.committed :: view₅ g sid t s x D)).keying 0 sid sid t
        (.listed (fun j => if j = 0 then l + own g sid t x m₀ else 0) :: .committed :: view₅ g sid t s x D)) z' B =
      .pure (((none, nt), m'), z', seen B (place sid t (view₅ g sid t s x D)).at))
    (fin : ∀ c' B', B'.Passes bad (place sid t (view₅ g sid t s x D)).at → Fresh B' (16 * sid + 16) →
      At c' cmds (nt.map (0, sid, ·) ++ notes) 0 m' w' (z', B') →
      P (some (.listed (fun j => if j = 0 then l + own g sid t x m₀ else 0) :: view₅ g sid t s x D, D, dqOf D (conv x).1,
        keyOf x.sd (tt g t s x))) c') :
    Must g (rest sid t list (Field.load.of D + Field.conv.of (conv x))) c P := by
  have e₁ : (Field.load.of D + Field.conv.of (conv x)) .load = D := by
    rw [Pi.add_apply, Field.of_self, show Field.conv.of (conv x) .load = 0 from Pi.single_eq_of_ne (by decide) _, add_zero]
  have e₂ : (Field.load.of D + Field.conv.of (conv x)) .conv = conv x := by
    rw [Pi.add_apply, Field.of_self, show Field.load.of D .conv = 0 from Pi.single_eq_of_ne (by decide) _, zero_add]
  simp only [rest, e₁, e₂]
  refine (yields_round A .inr (H.owns _) F rfl (k₁ H ..)).bind ?_
  rintro _ ⟨B, F, A⟩
  simp only [Field.of_self, ungroup_group (n := 4) (m := 12) le_rfl]
  refine (yields_vow A (H.owns _) F rfl rfl (k₂ H ..) (k₃ _)).bind ?_
  rintro _ ⟨B, p, p', F, A⟩
  refine (hl _ _ _ _ A p (p'.2 rfl) F).bind ?_
  rintro _ ⟨B, p, p', F, A⟩
  refine (yields_round A .inr (H.owns _) (B₀ := seen B _) (F.mono (j' := 16 * sid + 4) (by omega)) rfl
    ((seen_of ⟨p, p'⟩).2 ▸ k₄ H _ _ (seen_of ⟨p, p'⟩).1)).bind ?_
  rintro _ ⟨B, F, A⟩
  have o : ((if t.gen then some (sid, x.sd, own g sid t x m₀) else none).map (·.2.2)).getD 0 = own g sid t x m₀ := by
    unfold own; split_ifs <;> rfl
  simp only [Field.of_self, ungroup_group (n := 7) (m := 21) le_rfl, leftInverse_invFun slotsAt_injective _, o]
  refine (yields_vow A (H.owns _) F rfl rfl (k₅ H ..) (k₃ _)).bind ?_
  rintro _ ⟨B, p, p', F, A⟩
  refine (yields_go A .inr ((congrArg (Run0 e g 0 · _ _) (km_step ..)).trans (last _ ⟨p, p'.2 rfl⟩))).bind fun _ A => .pure ?_
  exact fin _ (seen B _) (p'.2 rfl) (F.mono (by omega)) A
end Block.Controls
