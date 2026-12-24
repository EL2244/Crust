import MoulinCores.Proof.Honest.Prepare
import MoulinCores.Proof.Fit
import MoulinCores.Proof.Table.Magnitudes
import Common.Tools.GaussVec

/-! # The vault at the message: what holds at each end, and one end that can be reached -/
noncomputable section
namespace MoulinCores.Honest
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {v : Choices p} {key : Key} {S : Finset p.Party} {born : p.Slot → Name}

section Loops
variable {Q σ α ι : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)}
theorem all_mapM {f : ι → Prog Q R α} {Inv : List ι → List α → σ → Prop} (l done : List ι) (out : List α)
    (step : ∀ d j rest o s, done ++ l = d ++ j :: rest → Inv d o s → ∀ r ∈ (lawWith h (f j) s).support, Inv (d ++ [j]) (o ++ [r.1]) r.2)
    {s : σ} (i : Inv done out s) : ∀ r ∈ (lawWith h (l.mapM f) s).support, Inv (done ++ l) (out ++ r.1) r.2 := by
  induction l generalizing done out s with
  | nil => intro r hr; rw [List.mapM_nil, mem_lawWith_pure] at hr; simpa [hr] using i
  | cons j l ih =>
    intro r hr
    rw [List.mapM_cons] at hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    have := ih (done ++ [j]) (out ++ [x.1]) (fun d j' rest o s e => step d j' rest o s (by simpa using e)) (step done j l out s rfl i x hx) y hy
    rw [mem_lawWith_pure.1 hr]; simpa using this
theorem some_mapM {f : ι → Prog Q R α} {Inv : List ι → List α → σ → Prop} (l done : List ι) (out : List α)
    (step : ∀ d j rest o s, done ++ l = d ++ j :: rest → Inv d o s → ∃ r ∈ (lawWith h (f j) s).support, Inv (d ++ [j]) (o ++ [r.1]) r.2)
    {s : σ} (i : Inv done out s) : ∃ r ∈ (lawWith h (l.mapM f) s).support, Inv (done ++ l) (out ++ r.1) r.2 := by
  induction l generalizing done out s with
  | nil => exact ⟨([], s), by rw [List.mapM_nil, mem_lawWith_pure], by simpa using i⟩
  | cons j l ih =>
    obtain ⟨x, hx, ix⟩ := step done j l out s rfl i
    obtain ⟨y, hy, iy⟩ := ih (done ++ [j]) (out ++ [x.1]) (fun d j' rest o s e => step d j' rest o s (by simpa using e)) ix
    refine ⟨(x.1 :: y.1, y.2), ?_, by simpa using iy⟩
    rw [List.mapM_cons]
    exact mem_lawWith_seq.2 ⟨x, hx, mem_lawWith_seq.2 ⟨y, hy, mem_lawWith_pure.2 rfl⟩⟩
theorem some_forM {f : ι → Prog Q R Unit} {Inv : List ι → σ → Prop} (l done : List ι)
    (step : ∀ d j s, Inv d s → ∃ r ∈ (lawWith h (f j) s).support, Inv (d ++ [j]) r.2)
    {s : σ} (i : Inv done s) : ∃ r ∈ (lawWith h (l.forM f) s).support, Inv (done ++ l) r.2 := by
  induction l generalizing done s with
  | nil => exact ⟨((), s), mem_lawWith_pure.2 rfl, by simpa using i⟩
  | cons j l ih =>
    obtain ⟨x, hx, ix⟩ := step done j s i
    obtain ⟨y, hy, iy⟩ := ih (done ++ [j]) ix
    exact ⟨y, mem_lawWith_seq.2 ⟨x, hx, hy⟩, by simpa using iy⟩
end Loops

theorem plan_block (i : Place) : (plan v S born).block i = (born (p.slot i), p.slot i) := rfl
/-- The residues of the blocks of the attempt. -/
def residues (V : Vault p) (born : p.Slot → Name := fun _ => (2, 0)) : Vec 6 Fq := fun i => (V.cores (born (p.slot i), p.slot i)).residue i
/-- The vault after an entry with the noise `y` and the term `d`. -/
def entered (n : ℕ) (V : Vault p) (j : p.Party) (y : Pair) (d : Vec 6 Fq) : Vault p :=
  let t := V.tries (n, 0)
  { V with tries := update V.tries (n, 0) { t with entered := insert j t.entered, noise := t.noise + y, terms := t.terms + d } }
theorem mem_enter {n : ℕ} {V : Vault p} (hp : (V.tries (n, 0)).plan = plan v S born) {j : p.Party} {r} :
    r ∈ (Vault.answer key (.enter (n, 0) j 0 0) V).support ↔
      ∃ y ∈ (p.noise (v.points.share (V.nonces (1, 0)).x j) 0).support, ∃ d, (insert j (V.tries (n, 0)).entered = S →
        d = image key.1.2 ((V.tries (n, 0)).noise + y) + (fun i => ((V.tries (n, 0)).dither.modq i - residues V born i) * 16⁻¹) -
          (V.tries (n, 0)).terms) ∧ r = (d, entered n V j y d) := by
  simp only [Vault.answer, bind, pure, PMF.mem_support_bind_iff, hp, entered]
  refine exists_congr fun y => and_congr_right fun _ => ?_
  split_ifs with e
  · simp only [PMF.pure_bind, PMF.mem_support_pure_iff, add_zero]
    exact ⟨fun h => ⟨_, fun _ => rfl, h⟩, fun ⟨d, hd, h⟩ => hd e ▸ h⟩
  · simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, PMF.mem_support_uniformOfFintype, true_and]
    exact exists_congr fun d => ⟨fun h => ⟨fun h' => absurd h' e, h⟩, fun h => h.2⟩

variable (key) in
/-- The values of a rounded attempt, for the terms `d`. -/
def Rounded (d : List (Vec 6 Fq)) (V : Vault p) (n : ℕ := 2) : Prop := let t := V.tries (n, 0)
  d.length ≤ p.T ∧ t.point = 16 * (image key.1.2 t.noise - (d.sum - p.moved (p.total d))) + t.dither.modq ∧
  ∀ i, ∃ m : ℤ, (m : Fq) = t.point i ∧ -(p.below i : ℤ) ≤ m ∧ m < q + p.above i ∧ t.arc i = t.dither i - m

theorem rounded_of (ok : p.Ok) {n : ℕ} {d : List (Vec 6 Fq)} {V : Vault p} (hp : (V.tries (n, 0)).plan = plan v S born) (hl : d.length ≤ p.T)
    (hd : d.sum = image key.1.2 (V.tries (n, 0)).noise + fun i => ((V.tries (n, 0)).dither.modq i - residues V born i) * 16⁻¹) :
    ∀ r ∈ (Vault.answer key (.round (n, 0) (p.total d) 0 v.named) V).support, Rounded key d r.2 n := by
  intro r hr
  rw [(PMF.mem_support_pure_iff _ _).1 hr]
  simp only [Rounded, update_self, hp, plan_block]
  refine ⟨hl, funext fun i => ?_, fun i => ?_⟩
  · simp only [hd, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.ofNat_apply, residues]
    linear_combination ((V.tries (n, 0)).dither.modq i - (V.cores (born (p.slot i), p.slot i)).residue i) * sixteen_inv
  · have := ok.range (V.cores (born (p.slot i), p.slot i)).named v.named (p.total d) (V.cores (born (p.slot i), p.slot i)).residue
      (V.cores (born (p.slot i), p.slot i)).coins i (cells p d).1
    exact ⟨_, this.1, this.2.1, this.2.2, by simp⟩

theorem crew_card (ok : p.Ok) : #(crew v) = p.T := ok.sizes.2.2 _
theorem crew_nonempty (ok : p.Ok) : (crew v).Nonempty := card_pos.1 (by have := ok.sizes.1; rw [crew_card ok]; omega)

/-- Each end of the calls for one attempt holds it rounded, and leaves the other attempts. -/
theorem rounds_rounded (ok : p.Ok) (ne : S.Nonempty) (hS : #S ≤ p.T) {n : ℕ} (V : Vault p) : ∀ r ∈ (lawWith (Vault.answer key) (rounds v n S born) V).support,
    Rounded key r.1 r.2 n ∧ (r.2.tries (n, 0)).plan = plan v S born ∧ ∀ a, a ≠ (n, 0) → r.2.tries a = V.tries a := by
  intro r hr
  obtain ⟨x₁, h₁, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨x₂, h₂, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨x₃, h₃, hr⟩ := mem_lawWith_seq.1 hr
  rw [lawWith_call] at h₁ h₃
  obtain ⟨U, -, h₁⟩ := (PMF.mem_support_bind_iff _ _ _).1 h₁
  have := all_mapM (h := Vault.answer key) (f := fun j => call (Ask.enter (n, 0) j 0 0))
    (Inv := fun d o V' => let t := V'.tries (n, 0); (t.plan = plan v S born ∧ ∀ a, a ≠ (n, 0) → V'.tries a = V.tries a) ∧ t.entered = d.toFinset ∧
      t.terms = o.sum ∧ o.length = d.length ∧
      (d.toFinset = S → t.terms = image key.1.2 t.noise + fun i => (t.dither.modq i - residues V' born i) * 16⁻¹)) S.toList [] []
    (fun d j rest o V e i r hr => by
      rw [lawWith_call, mem_enter i.1.1] at hr
      obtain ⟨y, -, a, ha, rfl⟩ := hr
      simp only [entered, update_self]
      refine ⟨⟨i.1.1, fun a ha => by rw [update_of_ne ha, i.1.2 a ha]⟩, by simp [i.2.1], by simp [i.2.2.1], by simp [i.2.2.2.1], fun h => ?_⟩
      rw [ha (by rw [i.2.1, ← h]; ext; simp [or_comm])]
      simp only [residues]; abel)
    (s := x₁.2) (by
      rw [(PMF.mem_support_pure_iff _ _).1 h₁]
      exact ⟨⟨by simp, fun a ha => update_of_ne ha _ _⟩, by simp, by simp, rfl,
        fun h => absurd h.symm (by simpa using ne.ne_empty)⟩) x₂ h₂
  simp only [List.nil_append, toList_toFinset, length_toList, forall_const] at this
  rw [mem_lawWith_pure.1 hr]
  refine ⟨rounded_of ok this.1.1 (this.2.2.2.1 ▸ hS) (this.2.2.1 ▸ this.2.2.2.2) x₃ h₃, ?_⟩
  rw [(PMF.mem_support_pure_iff _ _).1 h₃]
  exact ⟨by simpa using this.1.1, fun a ha => (update_of_ne ha _ _).trans (this.1.2 a ha)⟩

theorem prepare_ends (ok : p.Ok) (ne : S.Nonempty) (hS : #S ≤ p.T) : ∀ r ∈ (lawWith (Vault.answer key) (prepare v S) {}).support,
    Rounded key r.1 r.2 ∧ (r.2.tries (2, 0)).plan = plan v S := by
  intro r hr
  obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨x, -, hr⟩ := mem_lawWith_seq.1 hr
  exact ⟨(rounds_rounded ok ne hS _ r hr).1, (rounds_rounded ok ne hS _ r hr).2.1⟩
/-- Each end of the calls before the message holds a rounded attempt. -/
theorem prepare_rounded (ok : p.Ok) : ∀ r ∈ (lawWith (Vault.answer key) (prepare v) {}).support, Rounded key r.1 r.2 :=
  fun r hr => (prepare_ends ok (crew_nonempty ok) (crew_card ok).le r hr).1

/-- In the window, `w₁` is the dither less the low part. -/
theorem Rounded.arc {a : ℕ} {d : List (Vec 6 Fq)} {V : Vault p} (h : Rounded key d V a) {c : Chal} (hc : Fit c) (hs : size key.2.2 ≤ 4) {i : Place}
    (hw : p.Inside i (V.low key (a, 0) c i)) : (V.tries (a, 0)).arc i = (V.tries (a, 0)).dither i - (V.low key (a, 0) c i).val := by
  obtain ⟨n, hn, n0, n1, ha⟩ := h.2.2 i
  have hb := abs_le.1 (hc.abs_scale_le hs i)
  set ψ := V.low key (a, 0) c i with hψ
  have e : ((n - (ψ.val + 16 * scale c key.2.2 i) : ℤ) : Fq) = 0 := by
    push_cast
    rw [hn, ZMod.natCast_zmod_val, hψ, Vault.low, ← modq_scale]
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.ofNat_apply, modq]; ring
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 e
  obtain ⟨w0, w1⟩ := hw
  simp only [q, Nat.cast_ofNat] at *
  have : n = ψ.val + 16 * scale c key.2.2 i := by omega
  rw [ha, this]; push_cast
  rw [show (16 : ZMod 16) = 0 from rfl, zero_mul, add_zero]

/-- On blocks with fitting residues, an attempt can have a given dither and noise, and all terms zero. -/
theorem rounds_reach (ok : p.Ok) (ne : S.Nonempty) {n : ℕ} {V : Vault p} {U : Dither} {y' : Vec 6 ℤ} (hξ : residues V born = U.modq + 16 * image key.1.2 (0, y')) :
    ∃ r ∈ (lawWith (Vault.answer key) (rounds v n S born) V).support, r.1 = List.replicate #S 0 ∧ r.2.kits = V.kits ∧ r.2.nonces = V.nonces ∧
      r.2.cores = V.cores ∧ (r.2.tries (n, 0)).dither = U ∧ (r.2.tries (n, 0)).noise = (0, y') := by
  let V₄ : Vault p := { V with tries := update V.tries (n, 0) { plan := plan v S born, dither := U } }
  have h₄ : ((), V₄) ∈ (lawWith (Vault.answer key) (call (Ask.start (n, 0) (plan v S born))) V).support := by
    rw [lawWith_call]
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨U, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff _ _).2 rfl⟩
  have pos : p.dev.1 ≠ 0 ∧ p.dev.2 ≠ 0 := by
    have hs : (0 : ℝ) < p.sure := by exact_mod_cast lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
    have w := ok.widths
    simp only [deviation] at w
    exact ⟨(lt_of_lt_of_le (Real.sqrt_pos.2 (by unfold smoothing; positivity)) w.1).ne', (lt_of_lt_of_le (by positivity) w.2).ne'⟩
  have full (a u y) : y ∈ (p.noise a u).support := by
    rw [PMF.mem_support_iff, Profile.noise, Gauss.indep₂_apply]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos pos.1 _ _).ne') (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos pos.2 _ _).ne')
  obtain ⟨x₅, h₅, i₅⟩ := some_mapM (h := Vault.answer key) (f := fun j => call (Ask.enter (n, 0) j 0 0))
    (Inv := fun d o V' => let t := V'.tries (n, 0); (V'.kits = V.kits ∧ V'.nonces = V.nonces) ∧ V'.cores = V.cores ∧ t.plan = plan v S born ∧
      t.dither = U ∧ t.terms = 0 ∧ o = List.replicate d.length 0 ∧ t.noise = if d = [] then 0 else (0, y')) S.toList [] []
    (fun d j rest o V' e ⟨i1, i2, i3, i4, i5, i6, i7⟩ => by
      have hy : (V'.tries (n, 0)).noise + (if d = [] then (0, y') else 0) = (0, y') := by rw [i7]; split_ifs <;> simp
      have i2' : residues V' born = U.modq + 16 * image key.1.2 (0, y') := by rw [← hξ]; unfold residues; rw [i2]
      refine ⟨(0, entered n V' j (if d = [] then (0, y') else 0) 0), ?_, ?_⟩
      · rw [lawWith_call, mem_enter i3]
        refine ⟨_, full _ _ _, 0, fun _ => funext fun i => ?_, rfl⟩
        simp only [hy, i2', i4, i5, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.ofNat_apply, Pi.zero_apply]
        linear_combination image key.1.2 (0, y') i * sixteen_inv
      · simp only [entered, update_self]
        exact ⟨i1, i2, i3, i4, by simp [i5], by simp [i6, List.replicate_succ'], by simpa using hy⟩)
    (s := V₄) ⟨⟨rfl, rfl⟩, rfl, by simp [V₄], by simp [V₄], by simp [V₄], rfl, by simp [V₄]⟩
  obtain ⟨i1, i2, -, i4, -, i6, i7⟩ := i₅
  obtain ⟨x₆, h₆⟩ := (Vault.answer key (.round (n, 0) (p.total x₅.1) 0 v.named) x₅.2).support_nonempty
  refine ⟨(x₅.1, x₆.2), mem_lawWith_seq.2 ⟨_, h₄,
    mem_lawWith_seq.2 ⟨_, h₅, mem_lawWith_seq.2 ⟨x₆, by rwa [lawWith_call], mem_lawWith_pure.2 rfl⟩⟩⟩, ?_⟩
  rw [(PMF.mem_support_pure_iff _ _).1 h₆]
  simp only [update_self]
  rw [if_neg (by simpa using ne.ne_empty)] at i7
  exact ⟨by simpa using i6, i1.1, i1.2, i2, i4, i7⟩

/-- The calls before the message can end with the nonce zero, any coin, any dither, the noise `(0, y')` for any `y'`, and all terms zero. -/
theorem prepare_reaches (ok : p.Ok) (ne : S.Nonempty) {E : ℕ} (hE : E ∈ (coin p.k).support) (U : Dither) (y' : Vec 6 ℤ) :
    ∃ r ∈ (lawWith (Vault.answer key) (prepare v S) {}).support, r.1 = List.replicate #S 0 ∧ r.2.kits (0, 0) = ⟨v.pool, 0, E⟩ ∧
      r.2.nonces (1, 0) = ⟨⟨v.cover, (fun i => (cross 0 key.2.1 i : Short)) - ∑ U, v.cover U - 0⟩, 0, 0⟩ ∧
      residues r.2 = U.modq + 16 * image key.1.2 (0, y') ∧ (r.2.tries (2, 0)).dither = U ∧ (r.2.tries (2, 0)).noise = (0, y') := by
  let n : Nonce := ⟨⟨v.cover, (fun i => (cross 0 key.2.1 i : Short)) - ∑ U, v.cover U - 0⟩, 0, 0⟩
  let ξ : Vec 6 Fq := U.modq + 16 * image key.1.2 (0, y')
  let V₁ : Vault p := { kits := update (fun _ => ⟨0, 0, 0⟩) (0, 0) ⟨v.pool, 0, E⟩ }
  let V₂ : Vault p := { V₁ with nonces := update V₁.nonces (1, 0) n }
  let Items (V : Vault p) : Prop := V.kits (0, 0) = ⟨v.pool, 0, E⟩ ∧ V.nonces (1, 0) = n
  have h₁ : ((), V₁) ∈ (lawWith (Vault.answer key) (call (Ask.kit (0, 0) v.pool)) {}).support := by
    rw [lawWith_call]
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_bind_iff _ _ _).2
      ⟨E, hE, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩
  have h₂ : (n.reply, V₂) ∈ (lawWith (Vault.answer key) (call (Ask.nonce (1, 0) v.cover)) V₁).support := by
    rw [lawWith_call]
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨0, table_support.2 fun _ => by simp, (PMF.mem_support_bind_iff _ _ _).2
      ⟨0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩
  obtain ⟨x₃, h₃, i₃, b₃⟩ := some_forM (h := Vault.answer key) (f := fun b => call (Ask.block ((2, 0), b) v.named))
    (Inv := fun d V => Items V ∧ ∀ b ∈ d, (V.cores ((2, 0), b)).residue = ξ) (List.finRange p.slots) []
    (fun d b V i => by
      obtain ⟨ω, hω⟩ := (p.coins v.named ξ).support_nonempty
      refine ⟨((), { V with cores := update V.cores ((2, 0), b) ⟨v.named, ξ, ω⟩ }), ?_, i.1, fun b' hb => ?_⟩
      · rw [lawWith_call]
        exact (PMF.mem_support_bind_iff _ _ _).2 ⟨ξ, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_bind_iff _ _ _).2
          ⟨ω, hω, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩
      · by_cases e : b' = b
        · simp [e]
        · simpa [e] using i.2 b' (by simpa [e] using hb))
    (s := V₂) ⟨⟨by simp [V₂, V₁], by simp [V₂]⟩, by simp⟩
  have hξ : residues x₃.2 = ξ := funext fun i => congrFun (b₃ _ (by simp)) i
  obtain ⟨x, hx, a1, a2, a3, a4, a5⟩ := rounds_reach (v := v) (n := 2) ok ne hξ
  refine ⟨x, mem_lawWith_seq.2 ⟨_, h₁, mem_lawWith_seq.2 ⟨_, h₂, mem_lawWith_seq.2 ⟨_, h₃, hx⟩⟩⟩, a1, a2 ▸ i₃.1, a3 ▸ i₃.2, ?_, a5⟩
  unfold residues; rw [a4]; exact hξ

end MoulinCores.Honest
