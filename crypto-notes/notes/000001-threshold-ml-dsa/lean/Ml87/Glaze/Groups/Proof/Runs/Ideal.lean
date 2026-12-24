import Ml87.Glaze.Groups.Proof.Runs.Places
-- A copy of `Ml87.Glaze.Joined.Proof.Runs.Ideal` for keys on small groups.
/-! # The honest run over the argument: a host whose matrices are fresh, with a flag that is rarely set -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run Matrix
open Finset hiding image pi
open scoped ENNReal
namespace Lazy
variable {Γ : Setting} {α β γ : Type} {p : Code₃ Γ (Option β)} {c : β → Probe Γ} {T : Table₃ Γ} {n : Place Γ}

/-- A proof with fresh matrices and its check. The flag says that a matrix was read twice or that the check failed. -/
def tried (p : Code₃ Γ (Option β)) (c : β → Probe Γ) (T : Table₃ Γ) : PMF (Option β × Table₃ Γ × Prop) := (lawWith again p (T, False)).bind fun r =>
  r.1.elim (.pure r) fun b => (lawWith (ro Ora₃.law) (c b).code r.2.1).map fun a => (some b, a.2, r.2.2 ∨ ¬ a.1)
/-- The check passes and leaves the table, now and later. -/
def Seen (q : Probe Γ) (T : Table₃ Γ) : Prop := ∀ T', Below T T' → lawWith (ro Ora₃.law) q.code T' = .pure (True, T')
theorem tried_right : Cpl (fun r r' => r'.2.2 ∨ r.1 = r'.1 ∧ r.2 = r'.2.1) (lawWith (ro Ora₃.law) (checked p c) T) (tried p c T) := by
  rw [checked, lawWith_seq]
  refine (fresh_right p T False).bind ?_
  rintro ⟨o, U⟩ ⟨_ | b, U', f⟩ (flag | ⟨⟨⟩, ⟨⟩⟩)
  · exact Coupled.of_forall _ fun r hr _ => .inl ((PMF.mem_support_pure_iff ..).1 hr ▸ flag)
  · exact Coupled.pure (.inr ⟨rfl, rfl⟩)
  · exact Cpl.map_right (Coupled.of_forall _ fun _ _ _ => .inl (.inl flag))
  · rw [Option.elim_some, Option.elim_some, lawWith_map]
    exact Coupled.map ((Cpl.self _).imp fun _ _ e => .inr ⟨rfl, by rw [e.1]⟩)
theorem tried_cpl {Rel : Option β → γ → Prop} {q : PMF γ} (h : Cpl (fun a t => Rel a.1 t) (lawWith again p (T, False)) q) : Cpl (fun a t => Rel a.1 t) (tried p c T) q := by
  refine h.bind_left ?_
  rintro ⟨_ | b, U⟩ t e
  exacts [Coupled.pure e, Cpl.map_left (Coupled.of_forall _ fun _ m _ => (PMF.mem_support_pure_iff ..).1 m ▸ e)]
theorem tried_mem (hp : Only (At (some n)) p) (hc : ∀ b, probed (c b) = n) {r} (hr : r ∈ (tried p c T).support) :
    Grows Ora₃.law (At (some n)) T r.2.1 ∧ ∀ b ∈ r.1, r.2.2 ∨ Seen (c b) r.2.1 := by
  obtain ⟨⟨_ | b, U, f⟩, ha, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  · cases (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨fresh_grows hp ha, nofun⟩
  obtain ⟨a, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  refine ⟨(fresh_grows hp ha).trans (ro_grows (hc b ▸ at_probe _) m), ?_⟩
  rintro _ ⟨⟩
  by_cases ok : a.1
  · exact .inr fun T' le => (ro_again (noDraw_probe _) m le).trans (by rw [eq_true ok])
  · exact .inl (.inr ok)
theorem tried_rare {δ δ' : ℝ≥0∞} (hit : mean (lawWith again p (T, False)) (fun r => ind r.2.2) ≤ δ) {E : Option β → Prop}
    (cap : mean (lawWith (ro Ora₃.law) p T) (fun r => ind (E r.1)) ≤ δ') (sup : Sup Ora₃.law T)
    (ok : ∀ g, Ends Ora₃.law T g → ∀ b, some b ∈ (fixed g p).support → ¬ E (some b) → fixed g (c b).code = pure True) :
    mean (tried p c T) (fun r => ind r.2.2) ≤ δ' + δ := by
  rw [tried, mean_bind]
  have := ((fresh_left (ν := Ora₃.law) (o := IsMatrix) p T False).right fun _ m => m) (fun r => if r.2.2 then 0 else mean (r.1.elim (.pure r) fun b =>
    (lawWith (ro Ora₃.law) (c b).code r.2.1).map fun a => (some b, a.2, r.2.2 ∨ ¬ a.1)) fun r => ind r.2.2) (fun r => ind (E r.1))
    (fun r => by split_ifs; exacts [zero_le, mean_ind_le_one ..]) ?_
  · rw [one_mul, add_zero] at this
    exact le_trans (mean_le_add_bad _ (fun _ => mean_ind_le_one ..) fun r _ calm => (if_neg calm).ge) (add_le_add (this.trans cap) hit)
  rintro ⟨o, U, f⟩ ⟨_, _⟩ ⟨e, m⟩
  split_ifs with flag
  · exact zero_le
  obtain ⟨⟨⟩, ⟨⟩⟩ := e.resolve_left flag
  by_cases h : E o
  · exact (mean_ind_le_one ..).trans (ind_pos h).ge
  refine le_of_eq_of_le ((mean_ind_eq_zero ..).2 fun r hr => ?_) zero_le
  cases o with
  | none => cases (PMF.mem_support_pure_iff ..).1 hr; exact flag
  | some b =>
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨g, hg⟩ := ((ro_grows (only_all _) ha).2.1 ((ro_grows (only_all _) m).2.1 sup)).ends
    have one := hg.below (ro_below ha)
    have := ro_fixed ha hg.2
    rw [ok g (one.below (ro_below m)) b (ro_fixed m one.2) h] at this
    exact not_or.2 ⟨flag, not_not.2 (of_eq_true ((PMF.mem_support_pure_iff ..).1 this))⟩
theorem small : (2⁻¹ : ℝ≥0∞) ^ 1400 + (4096 : ℕ) * (4096 * 2⁻¹ ^ 1100) ≤ 2⁻¹ ^ 1000 := by
  have le {a b : ℕ} (h : a ≤ b) : (2⁻¹ : ℝ≥0∞) ^ b ≤ 2⁻¹ ^ a := pow_le_pow_right_of_le_one' (by simp) h
  have cut (a : ℕ) : (4096 : ℝ≥0∞) * 2⁻¹ ^ (12 + a) = 2⁻¹ ^ a := by
    rw [pow_add, ← mul_assoc, show (4096 : ℝ≥0∞) = 2 ^ 12 by norm_num, ← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]
  rw [Nat.cast_ofNat, cut 1088, cut 1076]
  refine (add_le_add (le (a := 1001) (by norm_num)) (le (a := 1001) (by norm_num))).trans_eq ?_
  rw [← two_mul, pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-! ## The host -/
/-- The table, the places at which a proof may still set the flag, and the flag. -/
structure Ghost (Γ : Setting) where (T : Table₃ Γ) (left : Finset (Place Γ)) (flag : Prop)
def plainly (p : Code₃ Γ α) (x : Ghost Γ) : PMF (α × Ghost Γ) := (lawWith (ro Ora₃.law) p x.T).map fun r => (r.1, { x with T := r.2 })
def ideally (n : Place Γ) (p : Code₃ Γ (Option β)) (c : β → Probe Γ) (x : Ghost Γ) : PMF (Option β × Ghost Γ) :=
  if n ∈ x.left ∧ mean (tried p c x.T) (fun r => ind r.2.2) ≤ 2⁻¹ ^ 1000 then (tried p c x.T).map fun r => (r.1, ⟨r.2.1, x.left.erase n, x.flag ∨ r.2.2⟩)
  else plainly (checked p c) x
def idealRig : Rig Γ (Ghost Γ)
  | .prove m i r K c radius => ideally (.block, r.1, r.2.1, r.2.2.1) (m.prove r.1 i c radius) fun o => .block o.2 r K c.shown
  | .proveKey m i r c => ideally (.key, r.1, r.2.1, 0) (m.proveKey r.1 i c) fun π => .key π r c
  | u => plainly u.code
def weight (x : Ghost Γ) : ℝ≥0∞ := ind x.flag + #x.left * 2⁻¹ ^ 1000
/-- What holds of each use: it follows the random oracles until the flag is set, keeps the flag, and does not raise the weight. -/
def Follows (q : Code₃ Γ α) (l : Ghost Γ → PMF (α × Ghost Γ)) : Prop := ∀ x, Cpl (fun r r' => r'.2.flag ∨ r.1 = r'.1 ∧ r.2 = r'.2.T) (lawWith (ro Ora₃.law) q x.T) (l x) ∧
  (x.flag → ∀ r ∈ (l x).support, r.2.flag) ∧ mean (l x) (fun r => weight r.2) ≤ weight x
theorem follows_plainly (q : Code₃ Γ α) : Follows q (plainly q) := fun x =>
  ⟨Cpl.map_right ((Cpl.self _).imp fun _ _ e => .inr ⟨by rw [e.1], by rw [e.1]⟩), fun f _ hr => let ⟨_, _, e⟩ := (PMF.mem_support_map_iff ..).1 hr; e ▸ f,
    (mean_map ..).trans_le (mean_const _ (weight x)).le⟩
theorem follows_ideally : Follows (checked p c) (ideally n p c) := fun x => by
  rw [ideally]
  split_ifs with h
  swap; · exact follows_plainly _ x
  refine ⟨Cpl.map_right (tried_right.imp fun _ _ => Or.imp_left .inr), fun f _ hr => let ⟨_, _, e⟩ := (PMF.mem_support_map_iff ..).1 hr; e ▸ .inl f, ?_⟩
  rw [mean_map]
  refine (mean_mono _ (g' := fun r => ind r.2.2 + (ind x.flag + #(x.left.erase n) * 2⁻¹ ^ 1000)) fun r _ => ?_).trans ((mean_add_const ..).trans_le ((add_le_add h.2 le_rfl).trans_eq ?_))
  · exact (add_le_add (ind_or_le ..) le_rfl).trans_eq (by ring)
  · rw [weight, ← card_erase_add_one h.1, Nat.cast_succ]; ring
theorem follows (u : Use Γ) : Follows u.code (idealRig u) := by
  cases u
  exacts [follows_plainly _, follows_ideally, follows_ideally, follows_plainly _]

variable (J : Job Γ)
def marks : Marks Γ (Ghost Γ) where
  On i k e m x := ∀ g, Ends Ora₃.law x.T g → m.On g J.id i J.B.K J.B.blocks k e
  Free n x := n ∈ x.left ∧ Sup Ora₃.law x.T ∧ ∀ z, placeOf z = some n → x.T z = none
  Good q x := x.flag ∨ Seen q x.T
variable {J} {x x' : Ghost Γ}
theorem keeps_of {n : Option (Place Γ)} (grows : Grows Ora₃.law (At n) x.T x'.T) (flag : x.flag → x'.flag) (left : ∀ n', some n' ≠ n → n' ∈ x.left → n' ∈ x'.left) :
    (marks J).Keeps n x x' :=
  ⟨fun _ _ _ _ h g hg => h g (hg.below grows.1), fun _ => Or.imp flag fun h T le => h T (grows.1.trans le), fun n' ne h => ⟨left n' ne h.1, grows.2.1 h.2.1, fun z e =>
    (grows.2.2 z (not_or.2 ⟨by simp [e], e ▸ ne⟩)).trans (h.2.2 z e)⟩⟩
/-- At a free place with a small chance of the flag, the proof runs with fresh matrices. -/
theorem ideally_cpl {Rel : Option β → γ → Prop} {q : PMF γ} (free : n ∈ x.left) (rare : mean (tried p c x.T) (fun r => ind r.2.2) ≤ 2⁻¹ ^ 1000)
    (hp : Only (At (some n)) p) (hc : ∀ b, probed (c b) = n) (h : Cpl (fun a t => Rel a.1 t) (lawWith again p (x.T, False)) q) :
    Cpl (fun a t => Rel a.1 t ∧ (∀ b ∈ a.1, (marks J).Good (c b) a.2) ∧ (marks J).Keeps (some n) x a.2) (ideally n p c x) q := by
  rw [ideally, if_pos ⟨free, rare⟩]
  exact Cpl.map_left (cpl_within (tried_cpl h) fun r hr => have := tried_mem hp hc hr
    ⟨fun b hb => (this.2 b hb).imp_left .inr, keeps_of this.1 .inl fun n' ne m => mem_erase.2 ⟨fun e => ne (congrArg _ e), m⟩⟩)
theorem placeOf_works {κ b} {z : Ora₃ Γ} (h : Works κ b z) : placeOf z = some (κ, b) := by
  cases z <;> first | exact h.elim | (obtain ⟨rfl, rfl⟩ := h; rfl)
def idealRigged (spread : MaskSpread) (J : Job Γ) : Rigged J realTest idealRig where
  toMarks := marks J
  Bad x := x.flag
  stays u x := (follows u x).2.1
  commit i k e x r hr := by
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨fun g hg => made_on (ro_fixed ha hg.2), listed_length (ro_fixed ha (g := fun z => (a.2 z).getD z.law.support_nonempty.some) fun z v e => by simp only [e]; rfl),
      keeps_of (ro_grows (at_commit ..) ha) id fun _ _ => id⟩
  prove i k e m x c radius l ok := by
    intro b r hm free line tame hter lt short one
    obtain ⟨g, hg⟩ := free.2.1.ends
    have size := (hm g hg).size
    refine ideally_cpl (Rel := fun a t => a.isSome ↔ ok ∧ t = true) free.1 (le_trans ?_ small) (size ▸ at_prove m J.id i c radius :) (fun _ => rfl)
      (cpl_prove (fun _ => fresh_law trivial) (hm g hg) line tame hter lt short one _)
    exact tried_rare (E := fun o => ∃ o' ∈ o, o'.2.proof.Capped) (hit_prove m J.id i spread c radius (size ▸ free.2.2)) (opening_rarely m J.id i c radius _ fun z hz => free.2.2 z (size ▸ placeOf_works hz :)) free.2.1 fun g hg o ho calm =>
      opening_checks hg.1 (hm g hg) (Nat.pos_of_mul_pos_left (lt.trans_le' (Nat.zero_le _))) hter ho fun h => calm ⟨o, rfl, h⟩
  proveKey i k e m x c hm free holds a ha := by
    obtain ⟨g, hg⟩ := free.2.1.ends
    have some : Cpl (fun a (_ : Unit) => a.1.isSome) (lawWith again (m.proveKey J.id i c) (x.T, False)) (.pure ()) := by
      rw [Made.proveKey, if_pos ((hm g hg).key ▸ holds), lawWith_map]
      exact Cpl.map_left (Coupled.of_forall _ fun _ _ _ => rfl)
    obtain ⟨_, h, good, keeps⟩ := (ideally_cpl (J := J) (c := fun π => .key π (J.id, i, m.listed.2) c) (Rel := fun a _ => a.isSome) free.1
      (le_trans (tried_rare (δ := 0) (E := fun o => ∃ π ∈ o, π.Capped) ((mean_ind_eq_zero ..).2 fun r hr =>
        (fresh_quiet (only_proveKey m J.id i c fun _ _ h => h) hr).mp).le
      (key_rarely m J.id i c _ fun z hz => free.2.2 z (placeOf_works hz)) free.2.1 fun g hg π hπ calm => key_checks hg.1 (hm g hg) hπ fun h => calm ⟨π, rfl, h⟩)
      ((add_le_add le_rfl zero_le).trans small)) (only_proveKey m J.id i c fun _ h _ => h) (fun _ => rfl) some).support ha
    · obtain ⟨π, e⟩ := Option.isSome_iff_exists.1 h
      exact ⟨⟨π, e, good π e⟩, keeps⟩
  check q x h := h.imp_right fun h => by rw [show idealRig (.check q) x = plainly q.code x from rfl, plainly, h _ fun _ _ => id, PMF.pure_map]
/-- The blocks and key blocks of the members. -/
def places (J : Job Γ) : Finset (Place Γ) := (J.S ×ˢ range (J.B.blocks + 1)).image fun y => if y.2 < J.B.blocks then (.block, J.id, y.1, y.2) else (.key, J.id, y.1, 0)
end Lazy
open Lazy in
/-- **A host with real trials** that follows the random oracles until a state is bad, which is rare. -/
theorem exists_ideal {Γ : Setting} (spread : MaskSpread) (J : Job Γ) : ∃ (X : Type) (R : Rig Γ X) (D : Rigged J realTest R) (x₀ : X), D.toMarks.Fresh J x₀ ∧
    (∀ g α (p : Code₄ Γ α), Cpl (fun r r' => D.Bad r'.2 ∨ r.1 = r'.1) (lawWith (both g lazyRig) p fun _ => none) (lawWith (both g R) p x₀)) ∧
    ∀ g α (p : Code₄ Γ α), mean (lawWith (both g R) p x₀) (fun r => ind (D.Bad r.2)) ≤ #J.S * (J.B.blocks + 1) * 2⁻¹ ^ 1000 := by
  refine ⟨_, _, idealRigged spread J, ⟨fun _ => none, places J, False⟩, fun i hi => ⟨⟨mem_image.2 ⟨(i, J.B.blocks), by simp [hi], by simp⟩, nofun, fun _ _ => rfl⟩,
    fun b hb => ⟨mem_image.2 ⟨(i, b), by simp [hi, hb.le], by simp [hb]⟩, nofun, fun _ _ => rfl⟩⟩, fun g α p => ?_, fun g α p => ?_⟩
  · refine (until_right (Rel := fun T (x : Ghost Γ) => T = x.T) (Bad := (·.flag)) ?_ ?_ p (by rfl)).imp fun _ _ => Or.imp_right And.left
    · rintro (y | u) _ x rfl
      exacts [Coupled.pure (.inr ⟨rfl, rfl⟩), (follows u x).1]
    · rintro (y | u) x f r hr
      exacts [(PMF.mem_support_pure_iff ..).1 hr ▸ f, (follows u x).2.1 f r hr]
  · refine (mean_mono _ (g' := fun r : α × Ghost Γ => Lazy.weight r.2) fun _ _ => le_self_add).trans ((mean_lawWith_le_potential (Ψ := Lazy.weight) ?_ p _).trans ?_)
    · rintro (y | u) x
      exacts [(mean_pure ..).le, (follows u x).2.2]
    · rw [Lazy.weight, ind_neg not_false, zero_add]
      exact mul_le_mul_left (by exact_mod_cast card_image_le.trans (by simp)) _

end Glaze.Game.Joined.Run
