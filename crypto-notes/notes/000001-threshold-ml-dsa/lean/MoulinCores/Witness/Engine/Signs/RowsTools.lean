import MoulinCores.Witness.Engine.Signs.Plan
import MoulinCores.Witness.Engine.Supply.Layer

/-! # A supply in the form with Keccak meets the premises of the signing runs

The three hashes of its set-up are constant, it has 31 runs, and its keyed function repeats streams across batches. So, by reading, the bounds are void on it. -/
noncomputable section
namespace MoulinCores.Run.Signs
open Common Finset Function Classical SeedEngine SeedEngine.Setting Run.Frame Bytewise
open SeedEngine.Specified (Intake Dealing spared)
open SeedEngine.Setup.Setting (Hedging)
open GyreHelped.Links (Key Digest)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f}

/-! ## Readers that miss no value -/
theorem readAt_onto {V Raw T : Type} (c : Bytewise.Code V) (bits : Raw ≃ (T → Fin 2)) (pos : Bits c ↪ T) : Surjective (readAt c bits pos) := fun v => by
  let x := c.C.e.symm (v, Classical.arbitrary _)
  have lt (i) : (x i).val < 2 ^ (rule (c.C.kind i)).bits := (ZMod.val_lt _).trans_le (rule_ok _).1.2.2.2
  refine ⟨bits.symm (extend pos (fun y => finFunctionFinEquiv.symm ⟨_, lt y.1⟩ y.2.2) 0), ?_⟩
  have e (i) : spared 1 (rule (c.C.kind i)).m (b := (rule (c.C.kind i)).bits) (n := spares (c.C.kind i)) (fun _ => ⟨_, lt i⟩) = x i := by
    rw [spared, List.ofFn_succ, List.find?_cons_of_pos (by simpa using ZMod.val_lt (x i))]
    exact ZMod.natCast_zmod_val _
  simp only [readAt, Equiv.apply_symm_apply, pos.injective.extend_apply]
  exact congrArg Prod.fst ((congrArg c.C.e (funext fun i => Eq.trans (congrArg _ (funext fun _ => Equiv.apply_symm_apply ..)) (e i))).trans
    (c.C.e.apply_symm_apply _))
theorem onto_supply (h : Narrow F) {R : Readers F ∅ C'} (s : BySpares R.seed R.refused) (I n H F₀) : Onto (supply h R I n H F₀) := by
  obtain ⟨_, _, _, pos, -, e, -⟩ := s
  intro P rid U plain v
  obtain ⟨t, ht⟩ := readAt_onto _ (pageBits 3 (2 ^ 40)) pos v
  exact ⟨t, (congrFun e t).trans ht⟩

/-! ## A keyed function whose keys of pages differ -/
/-- Some keyed function meets `Apart`. The one in the proof gives one stream under each seed for all names of batches outside three, and it ignores its key under all
other labels. No other function is shown to meet `Apart`. -/
theorem apart_supply (h : Narrow F) (R : Readers F ∅ C') (I n H) (dg : Fintype.card F.Dg = 2 ^ 512) : ∃ F₀, Apart (supply h R I n H F₀) := by
  have := h.plain.1
  have sets : Fintype.card (Sets p.Party p.f) ≤ 2 ^ 31 := ((Fintype.card_subtype_le _).trans_eq (by rw [Fintype.card_finset, Fintype.card_fin])).trans
    (Nat.pow_le_pow_right two_pos h.parties)
  have keys : Fintype.card Key = 2 ^ 256 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  obtain ⟨rid⟩ : Nonempty (Fin 3 ↪ F.Dg) := Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, dg]; exact le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (show 2 ≤ 512 by norm_num)))
  obtain ⟨e⟩ : Nonempty (Key × Fin 3 × Sets p.Party p.f × Fin 3 ↪ F.Dg) := Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_prod, Fintype.card_fin, keys, dg]
    calc 2 ^ 256 * (3 * (Fintype.card (Sets p.Party p.f) * 3)) ≤ 2 ^ 256 * (2 ^ 2 * (2 ^ 31 * 2 ^ 2)) := by gcongr <;> norm_num
      _ ≤ 2 ^ 512 := by rw [← pow_add, ← pow_add, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by norm_num))
  refine ⟨fun k b => match b with
    | ((_, .inl (.seed d U)), i) => e (k, invFun rid d, U, i)
    | _ => Classical.arbitrary _, fun _ κ => ⟨rid, ?_⟩⟩
  rintro ⟨i, U, k⟩ ⟨i', U', k'⟩ y
  have z := e.injective y
  have a : invFun rid (rid i) = invFun rid (rid i') := congrArg (·.2.1) z
  obtain rfl : U = U' := congrArg (·.2.2.1) z
  rw [leftInverse_invFun rid.injective, leftInverse_invFun rid.injective] at a
  subst a
  obtain rfl : k = k' := Fin.ext (congrArg (·.2.2.2.val) z)
  rfl

/-! ## Strings -/
/-- The string for a party reads neither its own lists nor the private replies of others. -/
def Sparse (wrap : (F.setting ∅ C').Program → p.Party → ℕ → (F.setting ∅ C').Msg → F.Str) : Prop := ∀ (P : (F.setting ∅ C').Program) j r m m',
  (∀ x, ¬ (P.when x = r ∧ P.owner x = some j) → (∀ y, x = .prog y → P.target y = none ∨ P.target y = some j) → m x = m' x) → wrap P j r m = wrap P j r m'
theorem exists_strings (write : (F.setting ∅ C').Msg → F.Str) (inj : Injective write) : ∃ (I : Intake (F.setting ∅ C'))
    (wrap : (F.setting ∅ C').Program → p.Party → ℕ → (F.setting ∅ C').Msg → F.Str), Sparse wrap ∧ ∀ (P : (F.setting ∅ C').Program) j r m,
    (∀ sent, (∀ x, P.when x = r → P.owner x = some j → P.keep r m x = sent x) → I.fill P j r sent (wrap P j r m) = write (P.keep r m)) ∧
    ((I.split P j r (wrap P j r m)).map Sigma.fst).Nodup ∧
    ∀ y, y ∈ I.split P j r (wrap P j r m) ↔ P.round y.1 = r ∧ P.target y.1 = some j ∧ y.2 = m (.prog y.1) := by
  let part (P : (F.setting ∅ C').Program) (j : p.Party) (r : ℕ) (m : (F.setting ∅ C').Msg) : (F.setting ∅ C').Msg := fun x =>
    if P.when x = r ∧ P.owner x = some j then 0 else if ∃ y, x = .prog y ∧ P.target y = some j then m x else P.keep r m x
  have back := leftInverse_invFun inj
  refine ⟨⟨fun P j r s => ({y | P.round y = r ∧ P.target y = some j} : Finset F.Spot).toList.map fun y => ⟨y, invFun write s (.prog y)⟩,
    fun P j r sent s => write fun x => if P.when x = r ∧ P.owner x = some j then sent x else P.keep r (invFun write s) x⟩,
    fun P j r m => write (part P j r m), fun P j r m m' e => congrArg write (funext fun x => ?_), fun P j r m => ⟨fun sent hs => ?_, ?_, fun y => ?_⟩⟩
  · simp only [part, Program.keep]
    split_ifs with a b c
    · rfl
    · obtain ⟨y, rfl, b⟩ := b
      exact e _ a fun _ z => by cases z; exact .inr b
    · exact e x a fun y z => .inl (c.2.2.2 y z)
    · rfl
  · refine congrArg write (funext fun x => ?_)
    rw [back]
    split_ifs with a
    · exact (hs x a.1 a.2).symm
    · simp only [part, Program.keep, if_neg a]
      split_ifs with c b
      · obtain ⟨y, rfl, b⟩ := b
        cases (c.2.2.2 y rfl).symm.trans b
      all_goals rfl
  · rw [List.map_map]; exact (List.map_id _).symm ▸ nodup_toList _
  · have own {x : F.Spot} (t : P.target x = some j) : part P j r m (.prog x) = m (.prog x) := by
      refine (if_neg fun a => ?_).trans (if_pos ⟨x, rfl, t⟩)
      have o := a.2
      unfold Program.target at t
      simp only [Program.owner] at o
      split at t
      · next e => rw [e] at o; cases o
      · cases t
    simp only [back _, List.mem_map, mem_toList, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨x, ⟨a, b⟩, rfl⟩; exact ⟨a, b, own b⟩
    · rintro ⟨a, b, e⟩; exact ⟨y.1, ⟨a, b⟩, by rw [own b, ← e]⟩

/-! ## Layouts that do not read the salts -/
/-- The rules, where each request takes the layout of the request with fixed salts. -/
def unsalted {C : Finset p.Party} (X : F.Rules C C') : F.Rules C C' := ⟨fun o => X.layout { o with salt := fun _ => Classical.arbitrary _ }, X.read⟩
theorem unsalted_parse {C : Finset p.Party} {X : F.Rules C C'} {x y} (h : (unsalted X).profile.parse x = some y) : ∃ x' y', X.profile.parse x' = some y' ∧ y'.prog = y.prog := by
  rcases x with o | _
  · obtain ⟨ho, rfl⟩ := Option.ite_none_right_eq_some.1 h |>.imp_right Option.some.inj
    exact ⟨.inl { o with salt := fun _ => Classical.arbitrary _ }, _, if_pos ho, rfl⟩
  · cases h
theorem Met.unsalted {C : Finset p.Party} {K : F.Supply C C'} {X z u m} (h : Met K X z u m) (one : z.apart = 1) : Met K (unsalted X) z u m := by
  obtain ⟨s, few, same⟩ := h.ok.enough
  exact { h with
    joined := { h.joined with rules := fun o ho => h.joined.rules { o with salt := fun _ => Classical.arbitrary _ } ho }
    ok := ⟨h.ok.setup, h.ok.link,
      ⟨h.ok.reads.pos, fun _ _ e => let ⟨x, y, a, b⟩ := unsalted_parse e; b ▸ h.ok.reads.near x y a, .inl one⟩,
      ⟨fun _ _ e => let ⟨x, y, a, b⟩ := unsalted_parse e; b ▸ h.ok.timed.near x y a, .inl one⟩,
      ⟨s, few, fun _ _ e => let ⟨x, y, a, b⟩ := unsalted_parse e; b ▸ same x y a⟩, h.ok.most⟩ }

theorem Met.loss {K : F.Supply ∅ C'} {X z u m} (h : Met K X z u m) : ∃ (W : K.setup.Wiring) (D : Hedging W), loss K D < 1 := by
  obtain ⟨W, D, -, a, b⟩ := h.ready.2.1 (Classical.arbitrary _)
  refine ⟨W, D, ?_⟩
  have ids : (Fintype.card K.setup.Id : ℝ) ≤ 2 ^ 64 := by exact_mod_cast h.types.2.2.2.2.2
  have slots : (Fintype.card K.setup.Slot : ℝ) ≤ 2 ^ 64 * 32 := by
    have : (Fintype.card {j : K.setup.H // j ∉ K.setup.corrupt} : ℝ) ≤ 32 := by exact_mod_cast (Fintype.card_subtype_le _).trans h.types.1
    rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul ids this (Nat.cast_nonneg _) (by positivity)
  have f : 0 ≤ W.κ.failure := ENNReal.toReal_nonneg
  rw [Join.bits_ofNat 174] at a
  rw [Signs.loss, b, Nat.cast_pow, Nat.cast_ofNat]
  calc _ ≤ (2 : ℝ) ^ 64 * 32 * (1 / 2 ^ 174) + 2 ^ 64 * 2 ^ 64 / 2 ^ 512 :=
        add_le_add (mul_le_mul slots a f (by positivity)) (div_le_div_of_nonneg_right (mul_le_mul ids ids (Nat.cast_nonneg _) (by positivity)) (by positivity))
    _ < 1 := by
      have a : (2 : ℝ) ^ 64 * 2 ^ 64 / 2 ^ 512 ≤ 2 ^ 64 * 2 ^ 64 / 2 ^ 200 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
      exact (add_le_add le_rfl a).trans_lt (by norm_num)

/-! ## All premises -/
variable (F) in
/-- For each set `C⁺` and no corrupt party, some supply and rules meet the premises of the bounds for `2^127` calls of `H'` and `2^113` moves, and those of the
runs for each crew and all caps in range. Strings are sparse. A dealer exists, a KEM exists whose bound `loss` is under 1, and keys after the message
exist for both kinds. -/
def Furnished (d : Chains) : Prop := ∀ C' : Sets p.Party p.f, ∃ (K : F.Supply ∅ C') (X : F.Rules ∅ C') (write wrap back a₀ τ run : _),
  Met K X sizes (2 ^ 127) (2 ^ 113) ∧ Sparse wrap ∧
  (∀ c lead (N : Counts), 1 ≤ N.tries → N.tries ≤ 2 ^ 67 → 1 ≤ N.tests → N.tests ≤ 2 ^ 65 → Fits K X c write wrap lead back sizes N d a₀ τ run) ∧
  Nonempty (Dealing K.setup) ∧ (∃ (W : K.setup.Wiring) (D : Hedging W), loss K D < 1) ∧
  (∃ L : Keyed.Later K, L.Ok (1 / 2 ^ 261)) ∧ ∃ L : First.Keyed.Later K, Fintype.card L.Key = 2 ^ 256 ∧ (unif _).map L.cut = unif L.Key

set_option exponentiation.threshold 400 in
theorem furnished {d : Chains} (serve : d.Serve p ⟨2 ^ 67, 2 ^ 65⟩) (wide : Wide p) (most : 0 < F.most) (c₀ : p.Crew) (e : F.Str ≃ ℕ) (all : Supplied F) :
    Furnished F d := by
  intro C'
  obtain ⟨h, all⟩ := all
  have := h.plain.1
  obtain ⟨read, reads⟩ := Witness.deployed_reads F e
  obtain ⟨D, rfl, all⟩ := all read
  obtain ⟨write, hw⟩ := reads D.plan ∅ C'
  let P := prog (D.rules ∅ C') c₀ .kits (Classical.arbitrary _)
  obtain ⟨-, R, spare, met⟩ := all ∅ C' (empty_subset _)
  obtain ⟨I, wrap, sparse, str⟩ := exists_strings write fun m m' z => Option.some.inj ((hw P 0 m).symm.trans (by rw [z]; exact hw P 0 m'))
  have any := met I 31 (0, 0, 0) (fun _ _ => Classical.arbitrary _) (by norm_num)
  obtain ⟨F₀, apart⟩ := apart_supply h R I 31 (0, 0, 0) any.sized.1.digest
  have ok := Met.unsalted (met I 31 (0, 0, 0) F₀ (by norm_num)) rfl
  obtain ⟨τ, hτ⟩ := ok.ready.1
  obtain ⟨⟨_, pieces, -, late⟩, -⟩ := later_met h R
  refine ⟨_, _, fun _ => write, wrap, fun _ _ b => isEmptyElim b, ⟨0, most⟩, τ, id, ok, sparse, fun c lead N a₁ a₂ a₃ a₄ =>
    ⟨⟨serve.1, serve.2.1, serve.2.2.1, a₂, a₄⟩, ok.joined, ok.ok, ?_, ⟨rfl, a₁, a₃⟩, wide, fun _ _ _ => rfl, ⟨fun P r m => hw P r m, str⟩,
      fun _ _ _ b => isEmptyElim b, apart, onto_supply h spare _ _ _ _, hτ, injective_id⟩,
    ⟨(ok.ready.2.2 (Classical.arbitrary _) (Classical.arbitrary _)).choose⟩, Met.loss ok,
    ⟨_, late I 31 _ F₀ (fun _ _ => Classical.arbitrary _) (fun _ => Classical.arbitrary _) fun _ => Classical.arbitrary _⟩,
    ⟨layer h R I 31 _ F₀, fun _ _ => Classical.arbitrary _, fun _ => Classical.arbitrary _⟩, layer_even h R I 31 _ F₀ _ rfl⟩
  have top : (F.top : ℝ) ≤ 16 := by exact_mod_cast h.levels.1
  calc _ ≤ (60 * 16 / (Common.q ^ 11 : ℕ) + 1 / 2 ^ 260 : ℝ) := by simp only [Bytewise.sizes]; gcongr
    _ < 1 := by norm_num [Common.q]

end MoulinCores.Run.Signs
