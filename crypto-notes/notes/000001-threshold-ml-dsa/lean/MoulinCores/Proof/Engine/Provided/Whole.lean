import MoulinCores.Statement.Engine.Provided
import MoulinCores.Proof.Engine.Deployed
import SeedEngine.Specified.Proof.StringsTimedTools
import SeedEngine.Keyed.Proof.Streams

/-! # A provision in bounds gives a supply in bounds for each pair of sets -/
noncomputable section
namespace MoulinCores.Run
namespace Provide
open Common Finset Function Classical SeedEngine SeedEngine.Setting Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}

/-- The two names of a check ring hold the same elements. -/
def ringAt (C : Finset p.Party) (C' : Sets p.Party p.f) (c : Ring) : (F.check c).Λ ≃ ((F.setting C C').ring c).Λ :=
  ⟨element c, unnamed c, by rcases c with _ | _ | _ <;> exact fun _ => rfl, by rcases c with _ | _ | _ <;> exact fun _ => rfl⟩
theorem unnamed_element (c : Ring) (y) : unnamed (F := F) (C := C) (C' := C') c (element c y) = y := (ringAt C C' c).left_inv y
theorem element_unnamed (c : Ring) (y) : element (F := F) (C := C) (C' := C') c (unnamed c y) = y := (ringAt C C' c).right_inv y
/-- Replies, and the parts of a seed for link and check, in both forms. -/
def replyAt : F.Reply ≃ (F.setting C C').Msg where
  toFun := Reply.at C C'
  invFun := Reply.of
  left_inv y := by simp only [Reply.of, Reply.at, unnamed_element]
  right_inv m := funext fun x => by cases x <;> first | rfl | exact element_unnamed ..
@[inherit_doc replyAt] def sideAt : F.Side ≃ (F.setting C C').Side where
  toFun := Side.at C C'
  invFun y := ⟨fun j t => y.nu j ⟨(), t⟩, y.coin, fun j t => y.nbit j ⟨(), t⟩, fun j t => y.kbit j ⟨(), t⟩, y.part, fun c i m => unnamed c (y.level c i m),
    fun c s => unnamed c (y.last c s)⟩
  left_inv y := by simp only [Side.at, unnamed_element]
  right_inv y := by simp only [Side.at, element_unnamed]
/-- The values under a label, in both forms. -/
def valueAt : (u : (F.setting C C').Use) → (Use.of u).Ans ≃ Setting.Use.Ans _ u
  | .seed .. => (Equiv.refl _).prodCongr (sideAt.prodCongr (.piCongrRight fun _ => .piCongrRight fun c => .piCongrRight fun _ => ringAt C C' c))
  | .join .. | .cover .. => .refl _
  | .pad .. => replyAt
  | .verdict .. => .piCongrRight (ringAt C C')
theorem value_eq (u : (F.setting C C').Use) : Use.value u = valueAt u := by cases u <;> rfl

theorem near_equiv {T V V' : Type} {a a' : Fintype T} {b b' : Nonempty T} {c : Fintype V} {d : Nonempty V} {c' : Fintype V'} {d' : Nonempty V'} (e : V ≃ V')
    {f : T → V} {δ : ℝ} (h : statDist ((@unif T a b).map f) (unif V) ≤ δ) : statDist ((@unif T a' b').map fun t => e (f t)) (unif V') ≤ δ := by
  cases Subsingleton.elim a a'
  rw [← unif_map_equiv e, show (unif T).map (fun t => e (f t)) = ((unif T).map f).map e from (PMF.map_comp ..).symm]
  exact (statDist_map ..).trans h
theorem leak_equiv {T V V' W : Type} {a a' : Fintype T} {b b' : Nonempty T} {c : Fintype V} {d : Nonempty V} {c' : Fintype V'} {d' : Nonempty V'} (e : V ≃ V')
    {f : T → V} {g : T → W} {δ : ℝ} (h : @Specified.leak T V W a b c d f g ≤ δ) : @Specified.leak T V' W a' b' c' d' (fun t => e (f t)) g ≤ δ := by
  cases Subsingleton.elim a a'
  exact (Specified.Proof.Strings.leak_map e id f g).trans h

theorem perStep_le : (F.setting C C').perStep ≤ 1 + p.N.choose 2 * (p.N + 1) + #F.family ∧
    (C = ∅ → (F.setting C C').perStep = 1 + p.N.choose 2 * (p.N + 1) + #F.family) := by
  have sub : hiddenKeys (G := F.setting C C') {C'} ⊆ ({C'} : Finset (Sets p.Party p.f)).disjSum
      ((({a | ¬ a.IsDiag} : Finset (Sym2 p.Party))).disjSum F.family) := by
    rintro (U | a | B) h
    · exact inl_mem_disjSum.2 (Keyed.Proof.seed_mem_hidden.1 h)
    · exact inr_mem_disjSum.2 (inl_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, (Keyed.Proof.pair_mem_hidden.1 h).2⟩))
    · exact inr_mem_disjSum.2 (inr_mem_disjSum.2 (Keyed.Proof.cover_mem_hidden.1 h).2)
  have back (e : C = ∅) : ({C'} : Finset (Sets p.Party p.f)).disjSum ((({a | ¬ a.IsDiag} : Finset (Sym2 p.Party))).disjSum F.family) ⊆
      hiddenKeys (G := F.setting C C') {C'} := by
    subst e
    rintro (U | a | B) h
    · exact Keyed.Proof.seed_mem_hidden.2 (inl_mem_disjSum.1 h)
    · exact Keyed.Proof.pair_mem_hidden.2 ⟨fun j _ => notMem_empty j, (mem_filter.1 (inl_mem_disjSum.1 (inr_mem_disjSum.1 h))).2⟩
    · exact Keyed.Proof.cover_mem_hidden.2 ⟨disjoint_empty_right _, inr_mem_disjSum.1 (inr_mem_disjSum.1 h)⟩
  refine (fun e => ⟨(sum_le_sum_of_subset sub).trans_eq e, fun c => (congrArg (Finset.sum · _) (Subset.antisymm sub (back c))).trans e⟩ :
    ∑ a ∈ ({C'} : Finset (Sets p.Party p.f)).disjSum ((({a | ¬ a.IsDiag} : Finset (Sym2 p.Party))).disjSum F.family), perKey (G := F.setting C C') a = _ → _) ?_
  have pairs : #({a | ¬ a.IsDiag} : Finset (Sym2 p.Party)) = p.N.choose 2 := by
    rw [← Fintype.card_subtype, Sym2.card_subtype_not_diag, Fintype.card_fin]
  simp only [sum_disjSum, perKey, sum_const, card_singleton, smul_eq_mul, mul_one, pairs, Fintype.card_fin, add_assoc]
variable {D : F.Deployment} {V : F.Provision} {z : Specified.Sizes} {O : Finset V.setup.H}
theorem cost_eq (l : z.link = 1) (a : z.apart = 1) (u m n b : ℕ) : (V.supply C C' O).cost (D.rules C C') z u m n b =
    V.cost z u m n b - ((1 + p.N.choose 2 * (p.N + 1) + #F.family : ℕ) - (F.setting C C').perStep) * m * z.δ := by
  have sets : Fintype.card (F.setting C C').Sets = p.N.choose p.f := by
    show Fintype.card (SeedEngine.Sets p.Party p.f) = _
    rw [Fintype.card_finset_len, Fintype.card_fin]
  have e := Deploy.bound_eq (D.rules C C') z.k (u + m) m b
  simp only [Supply.cost, Specified.price, readCost, Nat.zero_add, l, a, e, Provision.cost, Specified.Form.squares, Frame.hidden, card_singleton, sets,
    Counts.calls, Fintype.card_fin]
  change _ + _ / (Fintype.card V.Fresh : ℝ) + 6 * ((1 + (V.first.keys : ℝ) + _) * _) ^ 2 / _ +
    _ * ((V.form.parts : ℝ) * _) * ((V.form.blocks : ℝ) * ((V.form.blocks : ℝ) - 1) / 2 / (Fintype.card V.form.Blk : ℝ)) = _
  push_cast
  ring
end Provide
open Common Provide Finset SeedEngine Frame

theorem sketchPlain : SketchPlain := fun p F L o C₁ C₂ C₁' C₂' => by
  simp only [Sketch.of, Sketch.mk.injEq, Outline.mk.injEq]
  refine ⟨⟨funext fun x => ?_, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, funext fun x => ?_, funext fun x => ?_, funext fun x => ?_, rfl⟩
  all_goals
    simp only [Setting.Program.owner, Setting.Program.target, Setting.Program.senders, Order.program']
    cases x <;> simp only [Order.role] <;> split_ifs <;> rfl
theorem provides : Provides := fun p F D V z ok C C' O => by
  obtain ⟨l, a, pos⟩ := ok.sizes
  obtain ⟨short, few, same⟩ := ok.enough
  refine ⟨⟨ok.setup, l, ⟨pos, fun x y _ u => ?_, .inl a⟩, ⟨fun x y _ u => ?_, .inl a⟩, ⟨short, few, fun x y hy t ht => ?_⟩, fun _ => ok.most _⟩,
    fun u m n b => ?_, fun L δ h => ⟨h.1, h.2⟩, fun L h => h⟩
  · change statDist (PMF.map (fun t => Use.value u (V.read (.of y.prog) (.of u) t)) _) _ ≤ _
    rw [value_eq]; exact near_equiv (valueAt u) (ok.reads (.of y.prog) (.of u))
  · change @Specified.leak _ _ _ _ _ _ _ (fun t => Use.value u (V.read (.of y.prog) (.of u) t)) _ ≤ _
    rw [value_eq]; exact leak_equiv (valueAt u) (ok.timed (.of y.prog) (.of u))
  · rcases x with o | _
    · obtain ⟨ho, rfl⟩ := Option.ite_none_right_eq_some.1 hy |>.imp_right Option.some.inj
      obtain ⟨s₁, s₂⟩ := same o ho t ht
      refine ⟨fun r u => congrArg (Coins.at C C') ((s₁ r _).trans (s₁ r _).symm), s₂⟩
    · cases hy
  · rw [cost_eq l a]
    have : ((F.setting C C').perStep : ℝ) ≤ (1 + p.N.choose 2 * (p.N + 1) + #F.family : ℕ) := by exact_mod_cast perStep_le.1
    exact ⟨sub_le_self _ (mul_nonneg (mul_nonneg (sub_nonneg.2 this) (Nat.cast_nonneg _)) pos),
      fun e => by rw [perStep_le.2 e, sub_self, zero_mul, zero_mul, sub_zero]⟩

theorem providedSecond_of (on : OnSpecified) : ProvidedSecond := fun p F D V N d z ε a serve ok vk rings C C' O h h' u m n b few e => by
  obtain ⟨x, y⟩ := deploys p F D z.k ok
  obtain ⟨k, cost, -⟩ := provides p F D V z vk C C' O
  obtain ⟨kem, deal⟩ := on p F C C' _ _ N d z h h' u m n b ε a serve (x C C' (e ▸ (y C few).1)) k rings
  have c := (cost u m n b).1
  refine ⟨fun W E P q q' hP => (kem _ _ P q q' fun w => ⟨(hP w).1,
    by convert (hP w).2.1 using 1; funext x; rcases x with ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> rfl,
    by convert (hP w).2.2 using 1; funext x; rcases x with ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> rfl⟩).imp_left fun w => w.trans ?_, fun E P e q hP => (deal _ P e q hP).imp_left fun w => w.trans ?_⟩
  · unfold Supply.kemError Supply.kemRest; linarith
  · unfold Supply.dealError Supply.dealRest; linarith
theorem providedKeys_of (on : OnKeys) : ProvidedKeys := fun p F D V L N d z ε δ a serve ok vk rings hL C C' O h h' u m n b c r few e => by
  obtain ⟨x, y⟩ := deploys p F D z.k ok
  obtain ⟨k, cost, later, -⟩ := provides p F D V z vk C C' O
  obtain ⟨kem, deal⟩ := on p F C C' _ _ _ N d z h h' u m n b c r ε δ a serve (x C C' (e ▸ (y C few).1)) k rings (later L δ hL)
  have c := (cost u (m + Keyed.reads p c r) (n + Keyed.reads p c r) b).1
  refine ⟨fun W E P q q' hP => (kem _ _ P q q' fun w => ⟨(hP w).1,
    by convert (hP w).2.1 using 1; funext x; rcases x with ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> rfl,
    by convert (hP w).2.2 using 1; funext x; rcases x with ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> rfl⟩).imp_left fun w => w.trans ?_, fun E P e q hP => (deal _ P e q hP).imp_left fun w => w.trans ?_⟩
  · unfold Supply.kemError Supply.kemRest; linarith
  · unfold Supply.dealError Supply.dealRest; linarith
theorem First.provided_of (on : First.OnSpecified) : First.Provided :=
  fun p F panel D V N d z ε a serve ok tags sub vk rings C C' O h h' u m n b few e => by
  obtain ⟨x, y⟩ := deploys p F D z.k ok
  obtain ⟨k, cost, -⟩ := provides p F D V z vk C C' O
  obtain ⟨kem, deal⟩ := on p F panel C C' _ _ N d z h h' u m n b ε a serve ⟨x C C' (e ▸ (y C few).1), tags, sub⟩ k rings
  have c := (cost u m n b).1
  refine ⟨fun W E P q q' hP => (kem _ _ P q q' fun w => ⟨(hP w).1,
    by convert (hP w).2.1 using 1; funext x; rcases x with ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> rfl,
    by convert (hP w).2.2 using 1; funext x; rcases x with ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> rfl⟩).imp_left fun w => w.trans ?_, fun E P e q hP => (deal _ P e q hP).imp_left fun w => w.trans ?_⟩
  · unfold Supply.kemError Supply.kemRest; linarith
  · unfold Supply.dealError Supply.dealRest; linarith
theorem First.providedKeys_of (on : First.OnKeys) : First.ProvidedKeys :=
  fun p F panel D V L N d z ε a serve ok tags sub vk rings hL C C' O h h' u m n b c few e => by
  obtain ⟨x, y⟩ := deploys p F D z.k ok
  obtain ⟨k, cost, -, later⟩ := provides p F D V z vk C C' O
  obtain ⟨kem, deal⟩ := on p F panel C C' _ _ _ N d z h h' u m n b c ε a serve ⟨x C C' (e ▸ (y C few).1), tags, sub⟩ k rings (later L hL)
  have c := (cost u (m + c * p.N) (n + c * p.N) b).1
  refine ⟨fun W E P q q' hP => (kem _ _ P q q' fun w => ⟨(hP w).1,
    by convert (hP w).2.1 using 1; funext x; rcases x with ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> rfl,
    by convert (hP w).2.2 using 1; funext x; rcases x with ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> rfl⟩).imp_left fun w => w.trans ?_, fun E P e q hP => (deal _ P e q hP).imp_left fun w => w.trans ?_⟩
  · unfold Supply.kemError Supply.kemRest; linarith
  · unfold Supply.dealError Supply.dealRest; linarith

end MoulinCores.Run
