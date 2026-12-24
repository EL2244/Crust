import MoulinCores.Proof.Wire.Sums
import SeedEngine.Proof.Pads
import Common.Tools.Law

/-! # The messages open what they should

Fix a function `g` for all oracles. Then a message is a function of the job. The messages of the honest signers under one label, with the terms
of the corrupt ones, sum to `W`, to the low part of the stage and to `D`. After a Release on true values with a pass, a coordinator that calls
`Hash` alone computes all keys, takes off all wraps and locks, and holds the response. -/
noncomputable section
namespace MoulinCores.Wire.Witness
open Common Common.KeyOnly SeedEngine Finset Function Classical
variable {p : Profile} {R : Rings p} (g : (z : Table R) → z.Val) (C C' : Finset p.Party) (J : Job R)

/-- The secrets and weights of a label. -/
def drawn : Label → R.Secrets × R.Weights
  | .release a v => (g (.secrets a v), g (.hash (.weights a v)))
  | _ => (0, Classical.arbitrary _)
/-- The message of `j` before wrap and lock. -/
def inner (j : p.Party) (l : Label) : l.Msg R := l.gather J.setting.crew j fun O =>
  term C' J.setting J.values (J.noise j) (drawn g l) j l O + ∑ i ∈ (O \ C).erase j, signed j i (g (.pads l) s(j, i))
/-- The keys of a keeper under a view. -/
def keysOf (a : Name) (v : View) (n : Fin (p.f + 1)) : ∀ t, R.Λ t := R.keys C' J.setting.crew (g (.secrets a v)) J.setting.marks n
/-- The wrap and the lock that `j` adds. -/
def added (a : Name) (v : View) (j : p.Party) : (Fin (p.f + 1) → R.Λ .pass) × Vec 5 Fq :=
  if h : ∃ n, R.keeper J.setting.crew n = j then
    (g (.hash (wrapAt a v j (keysOf g C' J a v h.choose))), g (.hash (.lock a v j (keysOf g C' J a v h.choose))))
  else 0
/-- The message of `j`. -/
def sent (j : p.Party) : (l : Label) → l.Msg R
  | .release a v => let m := inner g C C' J j (.release a v)
    (update m.1 .pass (m.1 .pass + (added g C' J a v j).1), m.2 + (added g C' J a v j).2)
  | l => inner g C C' J j l
/-- What the corrupt signers add. It reads named points and the weights alone. -/
def known (χ : R.Weights) (l : Label) : l.Msg R := ∑ i ∈ p.signers J.setting.crew ∩ C, l.gather J.setting.crew i (term C' J.setting 0 0 (0, χ) i l)

/-- **These are the messages of the game,** when the oracles are the functions `H` and `g`. -/
theorem fixed_send (H : Bytes → Out) (j : p.Party) (l : Label) :
    fixed (V := Two (fun _ => Out) Table.Val) (fun | .inl x => H x | .inr z => g z) (send C C' J.setting J.values (J.noise j) j l) =
      .pure (sent g C C' J j l) := by
  cases l with
  | top a m => rfl
  | stage a s v => rfl
  | release a v =>
    change fixed _ (cover C' J.setting (g (.secrets a v)) j (.release a v) (inner g C C' J j (.release a v))) = _
    simp only [cover, sent, added]
    split_ifs with h
    · rfl
    · simp only [Prod.fst_zero, Prod.snd_zero, add_zero, update_eq_self]; rfl

variable {g C C' J} {ε : ℝ}
/-- The premises of a label: a profile and rings in bounds, a set `C⁺` of `f` holders around the corrupt ones, and one public part of the top. -/
structure Fits (C C' : Finset p.Party) (J : Job R) (ε : ℝ) : Prop where
  (profile : p.Ok) (rings : R.Ok ε) (within : C ⊆ C') (size : #C' = p.f) (lead : J.setting.lead = J.fixed.lead)

/-- Terms under pads `π` that all senders share sum to the total, entry by entry. -/
theorem sum_gather (h : Fits C C' J ε) (l : Label) (sχ : R.Secrets × R.Weights) (π : Sym2 p.Party → l.Msg R) :
    ∑ j ∈ p.signers J.setting.crew \ C, l.gather J.setting.crew j (fun O =>
      term C' J.setting J.values (J.noise j) sχ j l O + ∑ i ∈ (O \ C).erase j, signed j i (π s(j, i))) + known C C' J sχ.2 l =
    ∑ O, Sums.entry J.setting.crew O l (J.total C C' sχ l) := by
  set c := J.setting.crew
  rw [known, sum_congr rfl fun j hj => Sums.gather_eq (mem_sdiff.1 hj).1 l _, sum_congr rfl fun j hj => Sums.gather_eq (mem_inter.1 hj).1 l _]
  simp only [sum_filter]
  rw [sum_comm, sum_comm (s := _ ∩ C), ← sum_add_distrib]
  refine sum_congr rfl fun O _ => ?_
  rcases Sums.entry_cases (R := R) h.profile c O l with z | ⟨hO, -⟩
  · simp only [c] at z; simp [c, z]
  rw [← Sums.sum_terms J h.profile h.rings h.within h.size h.lead sχ l O, ← sum_filter, ← sum_filter,
    show {j ∈ p.signers c \ C | j ∈ O} = O \ C by ext j; simp only [mem_filter, mem_sdiff]; exact ⟨fun x => ⟨x.2, x.1.2⟩, fun x => ⟨⟨hO x.1, x.2⟩, x.1⟩⟩,
    show {j ∈ p.signers c ∩ C | j ∈ O} = O ∩ C by ext j; simp only [mem_filter, mem_inter]; exact ⟨fun x => ⟨x.2, x.1.2⟩, fun x => ⟨⟨hO x.1, x.2⟩, x.1⟩⟩,
    ← map_sum, ← map_sum, ← map_add, sum_add_distrib, SeedEngine.Proof.Pad.sum_signed, add_zero]
  congr 2
  exact sum_congr rfl fun i hi => Sums.term_mem h.rings.slots (h.within (mem_inter.1 hi).2) _ _ _ _ _ _ _ _ _

theorem entries_top (c : p.Crew) (a : Name) (m : Bytes) (x : (Label.top a m).Msg R) : ∑ O, Sums.entry c O (.top a m) x = x := funext fun e => by
  simp [Sums.entry, Finset.sum_apply]
theorem entries_stage (c : p.Crew) (a : Name) (s : ℕ) (v : View) (x : (Label.stage a s v).Msg R) : ∑ O, Sums.entry c O (.stage a s v) x =
    (fun i => if p.stage (p.slot i) = s then x.1 i else 0, if s = p.last then x.2 else 0) := by
  refine Prod.ext (funext fun i => ?_) ?_
  · by_cases h : p.stage (p.slot i) = s <;> simp [Sums.entry, Prod.fst_sum, Finset.sum_apply, h]
  · by_cases h : s = p.last <;> simp [Sums.entry, Prod.snd_sum, h]
theorem entries_release (c : p.Crew) (a : Name) (v : View) (x : (Label.release a v).Msg R) : ∑ O, Sums.entry c O (.release a v) x = x := by
  simp only [Sums.entry]
  rw [sum_eq_single (p.signers c) (fun O _ h => by rw [if_neg h.symm]; rfl) (by simp), if_pos rfl]; rfl

/-- **Top opens `W`,** and the digits of `W` fix `w₁`. -/
theorem opens_top (h : Fits C C' J ε) (a : Name) (m : Bytes) :
    ∑ j ∈ p.signers J.setting.crew \ C, sent g C C' J j (.top a m) + known C C' J (Classical.arbitrary _) (.top a m) =
      R.digitsOf J.fixed.lead J.fixed.arc ∧ ∀ w, R.digitsOf J.fixed.lead w = R.digitsOf J.fixed.lead J.fixed.arc → w = J.fixed.arc :=
  ⟨(sum_gather h (.top a m) (drawn g _) _).trans (entries_top ..),
    fun _ e => funext fun i => sub_left_injective (b := J.fixed.lead i) (h.rings.split (funext fun d => congrFun e (i, d)))⟩
/-- **A stage opens its places of `ψ'`, and the last stage opens `D`.** -/
theorem opens_stage (h : Fits C C' J ε) (a : Name) (s : ℕ) (v : View) :
    ∑ j ∈ p.signers J.setting.crew \ C, sent g C C' J j (.stage a s v) + known C C' J (Classical.arbitrary _) (.stage a s v) =
      (fun i => if p.stage (p.slot i) = s then J.low v.chal i else 0, if s = p.last then J.masked v.chal else 0) :=
  (sum_gather h (.stage a s v) (drawn g _) _).trans (entries_stage ..)
/-- Before wraps and locks, a Release sums to key plus blind times wire, and to the response. -/
theorem sum_inner (h : Fits C C' J ε) (a : Name) (v : View) :
    ∑ j ∈ p.signers J.setting.crew \ C, inner g C C' J j (.release a v) + known C C' J (g (.hash (.weights a v))) (.release a v) =
      J.total C C' (drawn g (.release a v)) (.release a v) :=
  (sum_gather h (.release a v) (drawn g _) _).trans (entries_release ..)

/-! ## The wires -/
theorem wires_true (χ : R.Weights) {v : View} (hv : J.True v) {t : Tested} (ht : t ≠ .pass) : R.wires χ J.fixed.lead v J.values 1 t = 0 := by
  obtain ⟨h1, h2, h3⟩ := hv
  cases t with
  | top => exact sum_eq_zero fun e _ => by rw [h1]; exact mul_eq_zero_of_right _ (by rw [show (1 : R.Values).top e = 1 from rfl, mul_one]; exact sub_self _)
  | low => exact sum_eq_zero fun i _ => by rw [h2, Sums.values_low, show (1 : R.Values).point i = 1 from rfl, mul_one, sub_self, mul_zero]
  | mask => exact (by rw [h3, Sums.values_masked, show (1 : R.Values).mask = 1 from rfl, mul_one, sub_self] :
      J.values.masked v.chal - R.upMask v.mask * (1 : R.Values).mask = 0)
  | pass => exact absurd rfl ht
/-- The cell of the kit passes at the reported number. -/
def Passes (J : Job R) (D : Fp) : Prop := (J.cell.val - firstCell p.k D) % 64 ≤ 32
theorem wires_pass (χ : R.Weights) (lead : High) (v : View) : R.wires χ lead v J.values 1 .pass = if Passes J v.mask then 0 else 1 := by
  change (1 : R.Λ .pass) - ∑ c : Fin 64 with (c.val - firstCell p.k v.mask) % 64 ≤ 32, (if c = J.cell then 1 else 0) = _
  rw [sum_ite_eq']
  by_cases h : Passes J v.mask
  · rw [if_pos h, if_pos (by simpa [Passes] using h), sub_self]
  · rw [if_neg h, if_neg (by simpa [Passes] using h), sub_zero]
/-- The response `∑ y_j + c s₁`. -/
def response (C : Finset p.Party) (J : Job R) (c : Chal) : Vec 5 Fq := ∑ j ∈ p.signers J.setting.crew \ C, J.noise j + scale c (modq J.fixed.key.1)

/-! ## The coordinator's last step -/
/-- The sums of wraps and locks run over the honest keepers. -/
theorem sum_added (h : Fits C C' J ε) (a : Name) (v : View) : ∑ j ∈ p.signers J.setting.crew \ C, added g C' J a v j =
    ∑ n with R.keeper J.setting.crew n ∉ C, let j := R.keeper J.setting.crew n
      ((g (.hash (wrapAt a v j (keysOf g C' J a v n))), g (.hash (.lock a v j (keysOf g C' J a v n)))) : (Fin (p.f + 1) → R.Λ .pass) × Vec 5 Fq) := by
  symm
  refine sum_of_injOn (R.keeper J.setting.crew) (R.keeper _).injective.injOn (fun n hn => ?_) (fun j hj ne => ?_) fun n _ => ?_
  · exact mem_sdiff.2 ⟨h.rings.keepers _ n, (mem_filter.1 hn).2⟩
  · refine dif_neg fun ⟨n, e⟩ => ne ⟨n, mem_coe.2 (mem_filter.2 ⟨mem_univ _, e ▸ (mem_sdiff.1 hj).2⟩), e⟩
  · have x : ∃ n', R.keeper J.setting.crew n' = R.keeper J.setting.crew n := ⟨n, rfl⟩
    rw [added, dif_pos x, (R.keeper _).injective x.choose_spec]
/-- The sum of all messages of a Release, by parts. -/
theorem sum_sent (h : Fits C C' J ε) (a : Name) (v : View) :
    let m : Last R := ∑ j ∈ p.signers J.setting.crew \ C, sent g C C' J j (.release a v) + known C C' J (g (.hash (.weights a v))) (.release a v)
    let x := ∑ j ∈ p.signers J.setting.crew \ C, added g C' J a v j
    (∀ t n, t ≠ .pass → m.1 t n = keysOf g C' J a v n t + (g (.secrets a v) t n).2 * R.wires (g (.hash (.weights a v))) J.fixed.lead v J.values 1 t) ∧
    (∀ n, m.1 .pass n = keysOf g C' J a v n .pass + (if Passes J v.mask then 0 else (g (.secrets a v) .pass n).2) + x.1 n) ∧
    m.2 = response C J v.chal + x.2 := by
  have e := sum_inner (g := g) h a v
  refine ⟨fun t n ht => ?_, fun n => ?_, ?_⟩
  · have := congrArg (fun m : Last R => m.1 t n) e
    simp only [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply] at this ⊢
    simp only [sent, update_of_ne ht]
    exact this
  · have := congrArg (fun m : Last R => m.1 .pass n) e
    simp only [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply, Job.total, wires_pass, mul_ite, mul_zero, mul_one] at this ⊢
    simp only [sent, update_self, Pi.add_apply, sum_add_distrib]
    rw [add_right_comm, this]; rfl
  · have := congrArg (fun m : Last R => m.2) e
    simp only [Prod.snd_add, Prod.snd_sum] at this ⊢
    simp only [sent, sum_add_distrib]
    rw [add_right_comm, this]; rfl

/-- What a coordinator computes from the sum `m` of all messages, with calls of `Hash` alone: three keys of each keeper, then the wraps and the
fourth keys, then the locks. `K` holds the keepers that wrap and lock. -/
def unlocked (hash : (z : Hash R) → z.Val) (c : p.Crew) (K : Finset (Fin (p.f + 1))) (a : Name) (v : View) (m : Last R) : Vec 5 Fq :=
  let wraps : Fin (p.f + 1) → R.Λ .pass := ∑ n ∈ K, hash (wrapAt a v (R.keeper c n) (m.1 · n))
  m.2 - ∑ n ∈ K, hash (.lock a v (R.keeper c n) (update (fun t => m.1 t n) .pass (m.1 .pass n - wraps n)))

/-- **After a Release on true values with a pass, the coordinator holds the response.** -/
theorem opens_release (h : Fits C C' J ε) (a : Name) {v : View} (hv : J.True v) (hb : Passes J v.mask) :
    some (unlocked (fun z => g (.hash z)) J.setting.crew {n | R.keeper J.setting.crew n ∉ C} a v
      (∑ j ∈ p.signers J.setting.crew \ C, sent g C C' J j (.release a v) + known C C' J (g (.hash (.weights a v))) (.release a v))) =
      J.verdict C v := by
  obtain ⟨h1, h2, h3⟩ := sum_sent (g := g) h a v
  rw [Job.verdict, if_pos (show (J.cell.val - firstCell p.k v.mask) % 64 ≤ 32 from hb), unlocked]
  generalize (∑ j ∈ p.signers J.setting.crew \ C, sent g C C' J j (.release a v) + known C C' J (g (.hash (.weights a v))) (.release a v) : Last R) = m
    at h1 h2 h3
  simp only [sum_added h, Prod.fst_sum, Prod.snd_sum, if_pos hb, add_zero] at h2 h3
  have k (t n) (ht : t ≠ .pass) : m.1 t n = keysOf g C' J a v n t := by rw [h1 t n ht, wires_true _ hv ht, mul_zero, add_zero]
  have w (n) : wrapAt a v (R.keeper J.setting.crew n) (m.1 · n) = wrapAt a v (R.keeper J.setting.crew n) (keysOf g C' J a v n) := by
    simp only [wrapAt, k .top n (by simp), k .low n (by simp), k .mask n (by simp)]
  have w' (n) : (g (.hash (wrapAt a v (R.keeper J.setting.crew n) (m.1 · n))) : Fin (p.f + 1) → R.Λ .pass) =
      g (.hash (wrapAt a v (R.keeper J.setting.crew n) (keysOf g C' J a v n))) :=
    congrArg (fun x => (g (.hash (.wrap a v (R.keeper J.setting.crew n) x)) : Fin (p.f + 1) → R.Λ .pass)) (by injection w n)
  simp only [w', h3]
  refine congrArg some (sub_eq_of_eq_add (congrArg _ (sum_congr rfl fun n _ => Eq.symm ?_)))
  refine congrArg (fun x => (g (.hash (.lock a v (R.keeper J.setting.crew n) x)) : Vec 5 Fq)) (funext fun t => ?_)
  by_cases ht : t = .pass
  · subst ht; rw [update_self, h2]
    exact sub_eq_of_eq_add (congrArg _ (congrFun (sum_congr rfl fun c _ => (w' c).symm) n))
  · rw [update_of_ne ht, k t n ht]

end MoulinCores.Wire.Witness
