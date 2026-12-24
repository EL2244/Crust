import GyreHelped.Links.Proof.Hide.Seldom
import GyreHelped.Links.Proof.Hide.Erase
/-! # Witnesses and controls for the link service

Controls on one honest party alone, where there is no link: a guessed MAC, a call of the oracle at a guessed seed, and a
repeated seed of a nonce each make the real service return true more often than the ideal one, so the terms in `Q` and in
`N_n` are needed, and so does one input in two runs, so the clash is needed. A witness on two honest parties: under a courier that delivers each message as it was sent, they link, read one
value under their pair key and one under their run key, and a MAC passes. -/
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Finset Function Common Common.Channels Net Hide
open scoped BigOperators ENNReal

section General
variable {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type} (h : (q : Z) → Prog Empty Nil (V q)) (ν : (x : Z') → PMF (V' x))
/-- The host of no calls. -/
def shut : (x : Empty) → Unit → PMF (Nil x × Unit) := Env.closed.answer
/-- A service with no state beside a random oracle. -/
def joint : (x : Z ⊕ Z') → Tab V' → PMF (Two V V' x × Tab V')
  | .inl q, T => (lawWith shut (h q) ()).map fun r => (r.1, T)
  | .inr x, T => ro ν x T
theorem mean_aside_via (c : Prog (Z ⊕ Z') (Two V V') α) (T : Tab V') (φ : α → ℝ≥0∞) :
    mean (lawWith shut ((c.serve (keeps ν) T).via h) ()) (fun r => φ r.1.1) =
      mean (lawWith (joint h ν) c T) fun r => φ r.1 := by
  rw [via_serve, mean_lawWith_serve]
  have := lawWith_abs (h := under shut fun x T => (keeps ν x T).via h) (h' := joint h ν) (fun u : Tab V' × Unit => u.1)
    (fun x u => by
      rcases x with q | x
      · simp only [under, keeps, joint, via_map, via_call, lawWith_map, PMF.map_comp]; rfl
      · simp only [under, keeps, joint]
        cases e : u.1 x with
        | some v => rw [ro_some _ e]; simp only [via_pure, lawWith_pure, PMF.pure_map]
        | none => rw [ro_none _ e]; simp only [via_map, via_sample, lawWith_map, lawWith_sample, PMF.map_comp]; rfl) c (T, ())
  rw [← this, mean_map]
end General
variable {N : Net} {κ : Capsule Key} {S : ℕ}
local instance : Hide.Slots := ⟨1⟩
/-- The chance that a client returns true on the real links with at most `S` runs, over the ideal KEM service (`true`) or the
real one. -/
def onReal (S : ℕ) (i : Bool) (B : N.Client κ) : ℝ := Kem.chance N.host i (onKem S B)
/-- The state of the real service at the start. -/
def start (N : Net) (κ : Capsule Key) : N.Ends κ × List N.R := (fun _ _ => .idle, [])
theorem chance_real (i : Bool) (B : N.Client κ) : onReal S i B = (mean (Kem.seeds κ (N.host (S := S))) fun z =>
    mean (unif (N.R → N.P → Key × Key)) fun own => mean (lawWith (joint (if i then Kem.ideal N.host z else Kem.real z) Raw.law)
      ((B fun a => (z.keys (none, a)).1).serve (real (fun k => (z.keys k).1) own) (start N κ)) fun _ => none)
        fun r => ind r.1.1).toReal := by
  rw [onReal, Kem.chance, Env.pr_eq_mean]
  refine congrArg _ ((mean_pure (α := Unit) () _).trans ((mean_lawWith_sample_seq (h := shut) (φ := fun r : Prop × Unit => ind r.1) ..).trans (mean_congr _ fun z _ => ?_)))
  simp only [onKem, via_bind, via_sample]
  refine (mean_lawWith_sample_seq ..).trans (mean_congr _ fun own _ => ?_)
  rw [aside, via_map, mean_lawWith_map]
  exact (mean_aside_via _ _ _ _ ind).trans (mean_lawWith_map ..)
theorem chance_ideal (B : N.Client κ) : Net.chance S B = (mean (Kem.seeds κ (N.host (S := S))) fun z =>
    mean (lawWith (ro Cell.law) ((B fun a => (z.keys (none, a)).1).serve (ideal z) .empty) fun _ => none)
      fun r => ind (r.1.1 ∨ r.1.2.Clash)).toReal := by
  rw [Net.chance, Env.pr_eq_mean]
  refine congrArg _ ((mean_pure (α := Tab (Cell.Out (N := N) (κ := κ))) (fun _ => none) _).trans
    ((mean_lawWith_sample_seq (h := ro Cell.law) ..).trans (mean_congr _ fun z _ => ?_)))
  exact (mean_lawWith_seq (h := ro Cell.law) (φ := fun r : Prop × Tab (Cell.Out (N := N) (κ := κ)) => ind r.1) ..).trans
    (mean_congr _ fun _ _ => mean_pure ..)

/-- A KEM whose ciphertext is its secret. It never fails. -/
abbrev plain : Capsule Key := ⟨Unit, Unit, Key, .pure ((), ()), fun _ => (unif Key).map fun k => (k, k), fun _ c => c⟩
/-- One run and one honest party, with values of 64 bytes. -/
abbrev solo : Net :=
  { R := Unit, P := Unit, Y := Unit, Z := Unit, A := Unit, members := univ, honest := univ, Out := fun _ => Digest
    lasting := fun _ => true }
abbrev Client₀ := Prog (Ask solo plain) Ask.Reply
def ask (x : Ask solo plain) : Client₀ x.Reply := call x
/-- The three steps of the links, and then `c`. -/
def linkedThen (c : Client₀ Prop) : solo.Client plain := fun _ => do
  let _ ← ask (.first () () fun _ => ()); let _ ← ask (.second () () (fun _ => ()) 0); let _ ← ask (.third () () 0 0); c
theorem each_one {Q α : Type} {R : Q → Type} (f : Unit → Prog Q R α) : eachOf f = (fun a _ => a) <$> f () := by
  have e (n : ℕ) (h : n = 1) : each n (fun _ => f ()) = (fun a _ => a) <$> f () := by
    subst h; simp only [each_succ, each_zero, pure_bind, ← bind_pure_comp]
    exact congrArg _ (funext fun a => congrArg pure (funext fun i => by cases i using Fin.cases; exacts [rfl, Fin.elim0 ‹_›]))
  rw [eachOf, e _ (by simp), Functor.map_map]
theorem peers_solo {Q α : Type} {R : Q → Type} (f : Unit → Prog Q R α) : peers (N := solo) () f = pure fun _ => none := by
  rw [peers, each_one]; simp
theorem slot_one {N : Net} (r : N.R) : N.slot 1 [r] r = some 0 := by simp [Net.slot]
theorem enter_nil {N : Net} (r : N.R) : N.enter [] r = [r] := by simp [Net.enter]
theorem enter_self {N : Net} (r : N.R) : N.enter [r] r = [r] := by simp [Net.enter]
theorem real_linked (c : Client₀ Prop) (e pub own) : no_index ((linkedThen c e).serve (real (S := 1) pub own) (start solo plain)) =
    c.serve (real pub own) (fun _ _ => .linked (fun _ => (own () ()).1) fun _ => (own () ()).2, [()]) := by
  simp only [linkedThen, ask, serve_seq, serve_call, real, start, enter_nil (N := solo), slot_one (N := solo), mem_univ, if_true, peers_solo, pure_bind, Ends.put, update_self,
    Option.mem_def, reduceCtorEq, false_imp_iff, implies_true]
  congr 2; funext ⟨⟩ ⟨⟩; simp only [update_self]; congr 1
theorem ideal_linked (c : Client₀ Prop) (e z) : (linkedThen c e).serve (ideal (S := 1) z) .empty =
    c.serve (ideal z) ⟨fun _ _ => .linked 0 0, [], [], 0, [()]⟩ := by
  simp only [linkedThen, ask, serve_seq, serve_call, ideal, enter_nil (N := solo), slot_one (N := solo), Book.empty, mem_univ, if_true, peers_solo, pure_bind, Ends.put,
    update_self, Option.mem_def, reduceCtorEq, false_imp_iff, implies_true, Option.map_none, List.filterMap_eq_nil_iff.2]
  congr 2; funext ⟨⟩ ⟨⟩; simp only [update_self]; rfl
theorem no_clash (b : Book solo plain) : ¬ b.Clash := fun ⟨_, _, _, _, _, h⟩ => h rfl
theorem digest_apply (k : Digest) : unif Digest k = (2 ^ 512)⁻¹ := by
  rw [unif_apply]; simp only [Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
theorem gap : ((2 : ℝ≥0∞) ^ 512)⁻¹ < ε := ENNReal.inv_lt_inv.2 (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by norm_num : 256 < 512))
/-- The client tests the MAC 0 of the party to itself, which was never made. -/
def forge : solo.Client plain := linkedThen (ask (.test () () {()} (fun _ => ()) 0))
/-- **A guessed MAC** passes in the real service with chance `2^-256`, and never in the ideal one. -/
theorem guessed_mac : onReal 1 true forge = 1 / 2 ^ 256 ∧ Net.chance 1 forge = 0 ∧
    ∀ e, (forge e).Calls Ask.guesses 1 ∧ ∀ a, (forge e).Calls (Ask.draws a) 0 := by
  refine ⟨?_, ?_, fun e => ⟨?_, fun a => ?_⟩⟩
  · rw [chance_real]
    simp only [forge, real_linked, ask, serve_call, real, if_true, each_one, Ends.key, mem_singleton, mem_univ,
      Option.elim, oracle, bind_map_left, mean_lawWith_call_seq, joint, mean_lawWith_pure, univ_unique, sum_singleton]
    have (k : Key) : mean (ro (Raw.law (N := solo) (κ := plain)) (.tag k () () ()) fun _ => none) (fun r => ind (0 = r.1)) = ε := by
      rw [ro_none _ rfl, mean_map]
      exact (mean_congr _ fun v _ => ind_congr eq_comm).trans ((mean_ind_eq _ _).trans (key_apply 0))
    simp only [this, mean_const]; simp
  · rw [chance_ideal]
    simp only [forge, ideal_linked, ask, serve_call, ideal, if_true, each_one, Ends.key, mem_singleton, mem_univ,
      Option.elim, List.not_mem_nil, if_false, map_pure, pure_bind, mean_lawWith_pure, no_clash, or_false]
    simp
  · exact ⟨by decide, fun _ => ⟨by decide, fun _ => ⟨by decide, fun _ => ⟨by decide, fun _ => trivial⟩⟩⟩⟩
  · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
theorem two_cells (x y : Cell solo plain) (ne : y ≠ x) (hx : x.Out = Digest) (hy : y.Out = Digest) (lx : HEq (Cell.law y) (unif Digest)) :
    mean (ro Cell.law x fun _ => none) (fun r => mean (ro Cell.law y r.2) fun r' => ind (cast hx r.1 = cast hy r'.1)) = (2 ^ 512)⁻¹ := by
  refine (mean_congr _ fun r hr => ?_).trans (mean_const ..)
  rw [ro_none _ (by rw [(mem_ro _ hr).1]; exact @update_of_ne _ _ (fun _ _ => propDecidable _) _ _ ne _ _), mean_map]
  dsimp only
  generalize Cell.law y = l at lx
  generalize y.Out = D at hy l lx
  subst hy; cases lx
  exact (mean_congr _ fun v _ => ind_congr eq_comm).trans ((mean_ind_eq _ _).trans (digest_apply _))
/-- The client reads a value of the party under its private seed, and the oracle at the seed 0. -/
def probe : solo.Client plain := linkedThen do
  let v ← ask (.use () () () true ()); let w ← ask (.raw (.use 0 () () ())); pure (v = w)
/-- **A guessed seed**: one call of the oracle tells the real service from the ideal one. -/
theorem guessed_seed : Net.chance 1 probe < onReal 1 true probe ∧ ∀ e, (probe e).Calls Ask.guesses 1 ∧ ∀ a, (probe e).Calls (Ask.draws a) 0 := by
  refine ⟨?_, fun e => ⟨?_, fun a => ?_⟩⟩
  · rw [chance_real, chance_ideal]
    refine (ENNReal.toReal_lt_toReal (mean_ne_top _ fun _ => mean_ind_le_one _ _)
      (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_ind_le_one _ _)).2 (lt_of_eq_of_lt ?_ (gap.trans_le ?_))
    · simp only [probe, ideal_linked, ask, serve_seq, serve_call, serve_pure, ideal, if_true, Ends.key, mem_univ, Option.elim,
        bind_map_left, pub, priv, mean_lawWith_call_seq, mean_lawWith_pure, no_clash, or_false]
      exact (mean_congr _ fun _ _ => two_cells (.inr (.use () () () ())) (.inl (.use 0 () () ())) (by simp) rfl rfl .rfl).trans (mean_const ..)
    · simp only [probe, real_linked, ask, serve_seq, serve_call, serve_pure, real, if_true, Ends.key, mem_univ, Option.elim,
        bind_map_left, oracle, mean_lawWith_call_seq, mean_lawWith_pure, joint]
      refine le_mean _ fun _ _ => le_trans ?_ (mean_mono _ (g := fun own => ind ((own () ()).1 = 0)) fun own _ => ?_)
      · suffices ∀ i : Fintype (Unit → Unit → Key × Key), ε ≤ mean (@unif _ i _) fun own => ind ((own () ()).1 = 0) from this _
        intro i
        rw [← mean_unif_congr (α := Key × Key) (β := Unit → Unit → Key × Key) ⟨fun k _ _ => k, fun f => f () (), fun _ => rfl, fun _ => rfl⟩]
        exact ((mean_unif_prod fun k : Key × Key => ind (k.1 = 0)).trans (by
          simp only [mean_const]; exact (mean_ind_eq _ _).trans (key_apply 0))).ge
      · by_cases c : (own () ()).1 = 0
        · rw [c]
          refine (ind_le_one _).trans (le_mean _ fun r hr => le_mean _ fun r' hr' => (ind_pos ?_).ge)
          exact ((mem_ro _ hr').2 r.1 (by rw [(mem_ro _ hr).1]; exact @update_self _ _ (fun _ _ => propDecidable _) _ _ _)).symm
        · simp [ind_neg c]
  · exact ⟨by decide, fun _ => ⟨by decide, fun _ => ⟨by decide, fun _ => ⟨by decide, fun _ => ⟨by decide, fun _ => trivial⟩⟩⟩⟩⟩
  · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩
/-- The client has the party draw two nonces. -/
def twice : solo.Client plain := linkedThen do
  let v ← ask (.nonce () () ()); let w ← ask (.nonce () () ()); pure (v = w)
/-- **A repeated seed**: two nonces meet more often in the real service, with no call of the oracle by the adversary. -/
theorem repeated_seed : Net.chance 1 twice < onReal 1 true twice ∧ ∀ e, (twice e).Calls Ask.guesses 0 ∧ ∀ a, (twice e).Calls (Ask.draws a) 2 := by
  refine ⟨?_, fun e => ⟨?_, fun a => ?_⟩⟩
  · rw [chance_real, chance_ideal]
    refine (ENNReal.toReal_lt_toReal (mean_ne_top _ fun _ => mean_ind_le_one _ _)
      (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_ind_le_one _ _)).2 (lt_of_eq_of_lt ?_ (gap.trans_le ?_))
    · simp only [twice, ideal_linked, ask, serve_seq, serve_call, serve_pure, ideal, if_true, bind_map_left, priv,
        mean_lawWith_call_seq, mean_lawWith_pure, no_clash, or_false]
      exact (mean_congr _ fun _ _ => two_cells (.inr (.nonce () 0)) (.inr (.nonce () 1)) (by simp) rfl rfl .rfl).trans (mean_const ..)
    · simp only [twice, real_linked, ask, serve_seq, serve_call, serve_pure, real, bind_assoc, bind_map_left, oracle,
        mean_lawWith_sample_seq, mean_lawWith_call_seq, mean_lawWith_pure, joint]
      refine le_mean _ fun _ _ => le_mean _ fun own _ => le_mean _ fun s _ => le_mean _ fun r hr =>
        le_trans ((mean_ind_eq _ s).trans (key_apply s)).ge (mean_mono _ fun s' _ => ?_)
      by_cases c : s' = s
      · subst c
        refine (ind_le_one _).trans (le_mean _ fun r' hr' => (ind_pos ?_).ge)
        exact ((mem_ro _ hr').2 r.1 (by rw [(mem_ro _ hr).1]; exact @update_self _ _ (fun _ _ => propDecidable _) _ _ _)).symm
      · simp [ind_neg c]
  · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩
  · exact ⟨by simp [Ask.draws], fun _ => ⟨by simp [Ask.draws], fun _ => ⟨by simp [Ask.draws], fun _ =>
      ⟨by simp [Ask.draws], fun _ => ⟨by simp [Ask.draws], fun _ => trivial⟩⟩⟩⟩⟩

/-! ## One input in two runs -/
/-- Two runs and one honest party. -/
abbrev both : Net :=
  { R := Bool, P := Unit, Y := Unit, Z := Unit, A := Unit, members := univ, honest := univ, Out := fun _ => Digest
    lasting := fun _ => true }
def ask₃ (x : Ask both plain) : Prog (Ask both plain) Ask.Reply x.Reply := call x
/-- The party links in both runs and reads one input in each, under its private seed. -/
def again : both.Client plain := fun _ => do
  let _ ← ask₃ (.first false () fun _ => ()); let _ ← ask₃ (.second false () (fun _ => ()) 0); let _ ← ask₃ (.third false () 0 0)
  let _ ← ask₃ (.first true () fun _ => ()); let _ ← ask₃ (.second true () (fun _ => ()) 0); let _ ← ask₃ (.third true () 0 0)
  let v ← ask₃ (.use false () () true ()); let w ← ask₃ (.use true () () true ()); pure (v = w)
/-- The chance that a client returns true on the ideal links, where a clash is not counted. -/
def unclashed (S : ℕ) (B : N.Client κ) : ℝ := (mean (Kem.seeds κ (N.host (S := S))) fun z =>
  mean (lawWith (ro Cell.law) ((B fun a => (z.keys (none, a)).1).serve (ideal z) .empty) fun _ => none) fun r => ind r.1.1).toReal
theorem peers_both {Q α : Type} {R : Q → Type} (f : Unit → Prog Q R α) : peers (N := both) () f = pure fun _ => none := by
  rw [peers, each_one]; simp
theorem enter_two {N : Net} {r r' : N.R} (h : r' ≠ r) : N.enter [r] r' = [r, r'] := by simp [Net.enter, h]
theorem slot_entered {N : Net} (r : N.R) : N.slot 2 [r] r = some 0 := by simp [Net.slot]
theorem slot_second {N : Net} {r r' : N.R} (h : r' ≠ r) : N.slot 2 [r, r'] r' = some 1 := by
  simp [Net.slot, List.idxOf_cons, h.symm]
/-- **One input in two runs**: with no link, no call of the oracle, no test and no nonce, the two values meet more often in the
real service, where the seeds of the two runs may be equal, than in the ideal one. So the clash has to be counted. -/
theorem clash_needed : unclashed 2 again < onReal 2 true again ∧ Fintype.card (both.Link 2) = 0 ∧
    ∀ e, (again e).Calls Ask.guesses 0 ∧ ∀ a, (again e).Calls (Ask.draws a) 0 := by
  have ne {β : Type} (i) (f : Bool → β) (v) : @update _ _ i f true v false = f false := @update_of_ne _ _ i _ _ (by decide) _ _
  have ne' {β : Type} (i) (f : Bool → β) (v) : @update _ _ i f false v true = f true := @update_of_ne _ _ i _ _ (by decide) _ _
  have e₁ := enter_nil (N := both); have e₂ := enter_two (N := both) (r := false) (r' := true) (by decide)
  have e₃ := slot_entered (N := both); have e₄ := slot_second (N := both) (r := false) (r' := true) (by decide)
  refine ⟨?_, Fintype.card_eq_zero_iff.2 ⟨fun x => x.2.2.2 rfl⟩, fun e => ⟨?_, fun a => ?_⟩⟩
  · rw [chance_real, unclashed]
    refine (ENNReal.toReal_lt_toReal (mean_ne_top _ fun _ => mean_ind_le_one _ _)
      (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_ind_le_one _ _)).2 (lt_of_eq_of_lt ?_ (gap.trans_le ?_))
    · simp only [again, ask₃, serve_seq, serve_call, serve_pure, ideal, Book.empty, e₁, e₂, e₃, e₄, mem_univ, if_true, peers_both,
        pure_bind, Ends.put, update_self, ne, ne', Option.mem_def, reduceCtorEq, false_imp_iff, implies_true, Ends.key, Option.elim,
        bind_map_left, priv, mean_lawWith_call_seq, mean_lawWith_pure]
      refine (mean_congr _ fun _ _ => (mean_congr _ fun r hr => ?_).trans (mean_const ..)).trans (mean_const ..)
      rw [ro_none _ (by rw [(mem_ro _ hr).1]; exact @update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by simp) _ _), mean_map]
      exact (mean_congr _ fun v _ => ind_congr eq_comm).trans ((mean_ind_eq _ _).trans (digest_apply _))
    · simp only [again, ask₃, serve_seq, serve_call, serve_pure, real, start, e₁, e₂, e₃, e₄, mem_univ, if_true, peers_both,
        pure_bind, Ends.put, update_self, ne, ne', Option.mem_def, reduceCtorEq, false_imp_iff, implies_true, Ends.key, Option.elim,
        bind_map_left, oracle, mean_lawWith_call_seq, mean_lawWith_pure, joint]
      refine le_mean _ fun _ _ => le_trans ?_ (mean_mono _ (g := fun own => ind ((own true ()).1 = (own false ()).1)) fun own _ => ?_)
      · suffices ∀ i : Fintype (Bool → Unit → Key × Key), ε ≤ mean (@unif _ i _) fun own => ind ((own true ()).1 = (own false ()).1)
          from this _
        intro i
        rw [← mean_unif_congr (α := (Key × Key) × Key × Key) (β := Bool → Unit → Key × Key)
          ⟨fun k r _ => if r then k.2 else k.1, fun f => (f false (), f true ()), fun _ => rfl, fun f => by funext r; cases r <;> rfl⟩]
        refine ge_of_eq ((mean_unif_prod fun k : (Key × Key) × Key × Key => ind (k.2.1 = k.1.1)).trans
          ((mean_congr _ fun k _ => ?_).trans (mean_const ..)))
        exact (mean_unif_prod fun k' : Key × Key => ind (k'.1 = k.1)).trans (by
          simp only [mean_const]; exact (mean_ind_eq _ _).trans (key_apply _))
      · by_cases c : (own true ()).1 = (own false ()).1
        · rw [c]
          refine (ind_le_one _).trans (le_mean _ fun r hr => le_mean _ fun r' hr' => (ind_pos ?_).ge)
          exact ((mem_ro _ hr').2 r.1 (by rw [(mem_ro _ hr).1]; exact @update_self _ _ (fun _ _ => propDecidable _) _ _ _)).symm
        · simp [ind_neg c]
  all_goals exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ =>
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩

/-! ## Two honest parties link and agree -/
section Whole
variable {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type} [∀ x, Nonempty (V' x)] (a : (q : Z) → V q) (ν : (x : Z') → PMF (V' x))
/-- The answers of a service that draws nothing and of a whole table. -/
def whole (g : (x : Z') → V' x) : (x : Z ⊕ Z') → Prog Empty Nil (Two V V' x) | .inl q => pure (a q) | .inr x => pure (g x)
theorem holds_of_whole {P : α → Prop} (c : Prog (Z ⊕ Z') (Two V V') α) (T : Tab V')
    (h : ∀ g, (∀ x v, T x = some v → g x = v) → Leaves P (c.via (whole a g))) :
    ∀ r ∈ (lawWith (joint (fun q => pure (a q)) ν) c T).support, P r.1 := by
  induction c generalizing T with
  | ret b =>
    intro r hr; rw [show Prog.ret b = pure b from rfl, mem_lawWith_pure] at hr; subst hr
    exact h (fun x => (T x).getD (Classical.arbitrary _)) fun x v e => by simp [e]
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b T (fun g e => h g e b) r hb
  | ask x k ih =>
    intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rcases x with q | x
    · simp only [joint, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hy; subst hy
      exact ih _ T h r hb
    · obtain ⟨e, e'⟩ := mem_ro _ hy
      have here : y.2 x = some y.1 := by rw [e]; exact @update_self _ _ (fun _ _ => propDecidable _) _ _ _
      refine ih y.1 y.2 (fun g hg => ?_) r hb
      have := h g fun w v hw => hg w v (by
        by_cases c : w = x
        · subst c; rw [here, e' v hw]
        · rw [e, @update_of_ne _ _ (fun _ _ => propDecidable _) _ _ c]; exact hw)
      rw [← hg x _ here]; exact this
end Whole
theorem each_at {Q α : Type} {R : Q → Type} {n : ℕ} (i : Fin n) (f : Prog Q R α) :
    each n (fun k => if k = i then some <$> f else pure none) = (fun y k => if k = i then some y else none) <$> f := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [each_succ, if_true, Fin.succ_ne_zero, if_false, each_pure, pure_bind, bind_map_left]
      rw [← bind_pure_comp]
      congr 1; funext y; congr 1; funext k; cases k using Fin.cases <;> simp
    | succ i =>
      simp only [each_succ, (Fin.succ_ne_zero i).symm, if_false, pure_bind, Fin.succ_inj, ih, bind_map_left]
      rw [← bind_pure_comp]
      congr 1; funext y; congr 1; funext k; cases k using Fin.cases <;> simp [(Fin.succ_ne_zero i).symm]
theorem eachOf_at {Q α ι : Type} {R : Q → Type} [Fintype ι] [DecidableEq ι] (i : ι) (f : ι → Prog Q R α) :
    eachOf (fun k => if k = i then some <$> f k else pure none) = (fun y k => if k = i then some y else none) <$> f i := by
  rw [eachOf, show (fun k => if (Fintype.equivFin ι).symm k = i then some <$> f ((Fintype.equivFin ι).symm k) else pure none) =
    fun k => if k = Fintype.equivFin ι i then some <$> f i else pure none from funext fun k => by
      by_cases c : k = Fintype.equivFin ι i
      · simp [c]
      · rw [if_neg c, if_neg fun e => c (by rw [← e]; simp)], each_at, Functor.map_map]
  simp
/-- One run and two honest parties. A value goes under the pair key (`true`) or the run key. -/
abbrev duo : Net :=
  { R := Unit, P := Fin 2, Y := Bool, Z := Unit, A := Unit, members := univ, honest := univ, Out := fun _ => Digest
    lasting := Sum.elim id fun _ => true }
theorem peers_zero {Q α : Type} {R : Q → Type} (f : Fin 2 → Prog Q R α) :
    peers (N := duo) 0 f = (fun y k => if k = 1 then some y else none) <$> f 1 := by
  rw [← eachOf_at, peers]; congr 1; funext k; fin_cases k <;> simp
theorem peers_one {Q α : Type} {R : Q → Type} (f : Fin 2 → Prog Q R α) :
    peers (N := duo) 1 f = (fun y k => if k = 0 then some y else none) <$> f 0 := by
  rw [← eachOf_at, peers]; congr 1; funext k; fin_cases k <;> simp
def ask₂ (x : Ask duo plain) : Prog (Ask duo plain) Ask.Reply x.Reply := call x
/-- A courier that delivers each message as it was sent, and then compares the values that both parties read under their pair
key and their run key, and has party 1 test a MAC of party 0. -/
def courier : duo.Client plain := fun _ => do
  let f₀ ← ask₂ (.first () 0 fun _ => ()); let f₁ ← ask₂ (.first () 1 fun _ => ())
  let s₀ ← ask₂ (.second () 0 (fun _ => ()) fun _ => (f₁.bind (·.2 0)).getD 0)
  let s₁ ← ask₂ (.second () 1 (fun _ => ()) fun _ => (f₀.bind (·.2 1)).getD 0)
  let m₀ := (s₀.bind (· 1)).getD 0; let m₁ := (s₁.bind (· 0)).getD 0
  let a ← ask₂ (.third () 0 (fun _ => m₁.1) fun _ => m₁.2); let b ← ask₂ (.third () 1 (fun _ => m₀.1) fun _ => m₀.2)
  let v ← ask₂ (.use () 0 1 true true); let w ← ask₂ (.use () 1 0 false true)
  let v' ← ask₂ (.use () 0 1 true false); let w' ← ask₂ (.use () 1 0 false false)
  let τ ← ask₂ (.tag () 0 1 ()); let ok ← ask₂ (.test () 1 {0} (fun _ => ()) τ)
  pure (a = true ∧ b = true ∧ v = w ∧ v' = w' ∧ ok)
instance : (x : Raw N κ) → Nonempty x.Out
  | .pair .. | .link .. | .tag .. | .nonce .. => ⟨0⟩ | .use .. => ⟨default⟩
theorem plain_links {K X : Type} [Fintype K] [Fintype X] (host : X → K) {z} (hz : z ∈ (Kem.seeds plain host).support) (x : X) :
    (z.links x).2 = (z.links x).1 := by
  by_contra ne
  refine (mean_ind_eq_zero _ fun z : Kem.Seeds plain K X => (z.links x).2 ≠ (z.links x).1).1 ?_ z hz ne
  simp only [Kem.seeds, mean_bind', mean_pure', mean_const, eachOf, mean_map']
  rw [mean_each_update _ (Fintype.equivFin X x)]
  simp
theorem eachOf_pure {Q α ι : Type} {R : Q → Type} [Fintype ι] (v : ι → α) : eachOf (fun i => (pure (v i) : Prog Q R α)) = pure v := by
  rw [eachOf, each_pure, map_pure]; simp
/-- **Two honest parties link and agree**: on a KEM that never fails, the courier returns true with chance 1 in the real service
on the real KEM. -/
theorem agree : onReal 1 false courier = 1 := by
  rw [chance_real]
  refine (congrArg _ ((mean_congr _ fun z hz => (mean_congr _ fun own _ => ?_).trans (mean_const _ 1)).trans (mean_const _ 1))).trans
    ENNReal.toReal_one
  have e : (if false = true then Kem.ideal duo.host z else Kem.real z) = fun q => pure (match q with
      | .link x => z.links x | .open _ c => c) := by funext q; cases q <;> rfl
  rw [e]
  refine (mean_congr _ fun r hr => ind_pos (holds_of_whole _ _ (P := fun y => y.1) _ _ (fun g _ => ?_) r hr)).trans (mean_const _ 1)
  have l (f) (a b : Fin 2) (h : a ≠ b) : duo.link (0 : Fin 1) f a b = some ⟨(0, f, a, b), mem_univ _, mem_univ _, h⟩ :=
    dif_pos ⟨mem_univ _, mem_univ _, h⟩
  have l₀ (f) := l f 0 1 (by decide); have l₁ (f) := l f 1 0 (by decide)
  have u₀ {β : Type} (i) (f : Fin 2 → β) (v) : @update _ _ i f 0 v 1 = f 1 := @update_of_ne _ _ i _ _ (by decide) _ _
  have u₁ {β : Type} (i) (f : Fin 2 → β) (v) : @update _ _ i f 1 v 0 = f 0 := @update_of_ne _ _ i _ _ (by decide) _ _
  have t := eachOf_pure (Q := Empty) (R := Nil) (α := Key) (ι := Fin 2)
  generalize hw : whole (V := Kem.Ask.Reply) (V' := Raw.Out) (fun q : Kem.Ask plain (duo.Pair 1) (duo.Link 1) => match q with
      | .link x => z.links x | .open _ c => c) g = W
  have w₁ (x) : W (.inl (.link x)) = pure (z.links x) := by rw [← hw]; rfl
  have w₂ (k c) : W (.inl (.open k c)) = pure c := by rw [← hw]; rfl
  obtain ⟨g₁, w₃⟩ : ∃ g₁ : Bool → Fin 2 → Fin 2 → Key → Key → Key, ∀ f r a b s t, W (.inr (.pair f r a b s t)) = pure (g₁ f a b s t) :=
    ⟨fun f a b s t => g (.pair f () a b s t), fun _ _ _ _ _ _ => by rw [← hw]; rfl⟩
  obtain ⟨g₂, w₄⟩ : ∃ g₂ : Key → Fin 2 → Fin 2 → Key → Key, ∀ k r a b e e' c, W (.inr (.link k r a b e e' c)) = pure (g₂ k a b c) :=
    ⟨fun k a b c => g (.link k () a b () () c), fun _ _ _ _ _ _ _ => by rw [← hw]; rfl⟩
  obtain ⟨g₃, w₅⟩ : ∃ g₃ : Key → Fin 2 → Fin 2 → Bool → Digest, ∀ k a b y, W (.inr (.use k a b y)) = pure (g₃ k a b y) :=
    ⟨fun k a b y => g (.use k a b y), fun _ _ _ _ => by rw [← hw]; rfl⟩
  obtain ⟨g₄, w₆⟩ : ∃ g₄ : Key → Fin 2 → Fin 2 → Key, ∀ k a b y, W (.inr (.tag k a b y)) = pure (g₄ k a b) :=
    ⟨fun k a b => g (.tag k a b ()), fun _ _ _ _ => by rw [← hw]; rfl⟩
  simp only [courier, ask₂, serve_seq, serve_call, serve_pure, via_bind, real, start, enter_nil (N := duo), enter_self (N := duo), slot_one (N := duo), mem_univ, if_true, peers_zero, peers_one, l₀, l₁,
    encapsulate, Option.elim, kem, oracle, via_map, via_call, via_pure, w₁, w₂, w₃, w₄, w₅, w₆, map_pure, pure_bind, Ends.put, update_self,
    u₀, u₁, Option.bind_some, Option.map_some, Option.getD_some, eq_iff_true_of_subsingleton, plain_links _ hz, Fin.forall_fin_two,
    Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, Nat.reduceEqDiff, if_false, Option.mem_def, reduceCtorEq, false_imp_iff, implies_true,
    Option.some.injEq, forall_eq', via_ite, true_and, and_true, ordered, Fin.zero_lt_one, Fin.not_lt_zero, min_comm (1 : Fin 2) 0,
    max_comm (1 : Fin 2) 0, Ends.key, Sum.elim_inl, Sum.elim_inr, id, Bool.false_eq_true]
  have pi (c : Prop) [Decidable c] (a b : Key) : (if c then pure a else pure b : Prog Empty Nil Key) = pure (if c then a else b) := by
    split <;> rfl
  simp only [via_eachOf, via_ite, via_call, via_pure, w₆, pi, t, pure_bind]
  simp [Leaves, Prog.pure_eq, u₁]
end GyreHelped.Links.Witness
