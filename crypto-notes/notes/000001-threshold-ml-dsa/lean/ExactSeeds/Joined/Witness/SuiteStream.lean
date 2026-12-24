import ExactSeeds.Prep.Main
import ExactSeeds.Main
import SeedEngine.Proof.Honest
/-! # Streams on which an honest run of key generation gives a key -/
noncomputable section
namespace ExactSeeds.Joined.Witness.Keygen
open Classical Finset Function Common KeyBatch
open Prep.Key Prep.Key.Design Prep.Key.Rules
open SeedEngine.Setting (Program Plan pick known)
open SeedEngine.Proof.Honest (follows_iff plain_true run_span)

variable {D : Design} {X : D.setting.Profile} {y : D.Order} {p : D.setting.Plan} {t : D.setting.Sets → D.setting.Stream}
  {a a' : D.setting.Replies}
theorem no_target (y : D.Order) (x : D.setting.Place) : (program y).target x = none := by
  cases x <;> simp only [Program.target, program, role] <;> (try split_ifs) <;> rfl
theorem inView_eq (y : D.Order) (a : D.setting.Replies) : (program y).inView a = a := funext fun x => if_pos (no_target y x)
theorem truth_congr {P : D.setting.Program} {h x} {z : D.setting.Place} (k : ∀ w, P.round w < P.round z → a w = a' w) :
    P.truth h x a z = P.truth h x a' z := by
  have : P.before (P.round z) a = P.before (P.round z) a' := funext fun w => by
    unfold Program.before
    split_ifs with c
    exacts [k w c, rfl]
  simp only [Program.truth, this]
/-- On this program, replies are those of honest code if they are true. -/
theorem follows_true (e : p.prog = program y) {r : ℕ} :
    p.Follows t a r ↔ ∀ x, (program y).round x ≤ r → a x = (program y).truth (p.hand t) p.priv a x := by
  unfold Plan.Follows
  simp only [e, inView_eq]
  have plain (x : D.setting.Place) : (program y).role x = .idle ∨ (∃ j v, (program y).role x = .input j v) ∨
      (∃ S φ, (program y).role x = .kept S φ) ∨ ∃ S φ h, (program y).role x = .opened S φ h := by
    cases x <;> simp only [program, Design.role] <;> (try split_ifs) <;> simp
  refine ⟨fun ⟨d, _, h⟩ x hx => ?_, fun h => ⟨0, fun _ _ _ => rfl, fun x hx => ?_⟩⟩ <;> have := h x hx <;>
    obtain r | ⟨_, _, r⟩ | ⟨_, _, r⟩ | ⟨_, _, _, r⟩ := plain x
  iterate 4 simpa only [r] using this
  all_goals simpa only [r] using this
theorem follows_unique (e : p.prog = program y) {r r' : ℕ} (h : p.Follows t a r) (h' : p.Follows t a' r') :
    ∀ n x, (program y).round x = n → n ≤ r → n ≤ r' → a x = a' x := fun n => by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro x rfl l l'
    rw [(follows_true e).1 h x l, (follows_true e).1 h' x l']
    exact truth_congr fun w c => ih _ c w rfl (by omega) (by omega)
/-- The true replies through a round. -/
def honest (P : D.setting.Program) (h : D.setting.Hand) (x : D.setting.H → D.setting.Priv) : ℕ → D.setting.Replies
  | 0 => fun z => P.truth h x 0 z
  | r + 1 => fun z => if P.round z = r + 1 then P.truth h x (honest P h x r) z else honest P h x r z
theorem honest_later {P : D.setting.Program} {h x} {z : D.setting.Place} {r r' : ℕ} (l : P.round z ≤ r) (l' : r ≤ r') :
    honest P h x r' z = honest P h x r z := by
  induction l' with
  | refl => rfl
  | @step m b ih => exact (if_neg (by have : r ≤ m := b; omega)).trans ih
theorem honest_follows (e : p.prog = program y) (r : ℕ) : p.Follows t (honest (program y) (p.hand t) p.priv r) r := by
  refine (follows_true e).2 fun x l => (honest_later le_rfl l).trans ?_
  rcases c : (program y).round x with _ | n
  · exact truth_congr fun w d => by omega
  · exact (if_pos c).trans (truth_congr fun w d => (honest_later (by omega) (by omega)).symm)
/-- On replies of honest code all ties hold. -/
theorem gap_zero (ok : D.Ok) (e : p.prog = program y) (sh : (program y).Shape X) (flat : (program y).span = (program y).depth)
    (h : p.Follows t a (program y).depth) :
    (program y).gap (p.hand t) a = 0 := by
  funext ι
  obtain ⟨_, c, rfl⟩ := ι
  by_cases hc : D.Used c
  · rw [gap_column y _ _ ok.times hc]
    exact sub_eq_zero.2 (entered_honest y _ _ ok.times hc p.priv fun x _ _ => (follows_true e).1 h x (flat ▸ (sh.places x).2))
  · exact gap_column' y _ _ hc

/-- The least entries that meet their ties. -/
def least {c g : ℕ} (expandA : Rho → Mat) (ξ : Residues c g) : Entries g :=
  ⟨fun j => (ξ.wide j + Run.diff ⟨expandA, ξ, ⟨0, 0⟩⟩ j).val, fun i => (-ξ.small i).val⟩
theorem least_true {c g : ℕ} (expandA : Rho → Mat) (ξ : Residues c g) (F) : Run.True ⟨expandA, ξ, least expandA ξ⟩ F := by
  have wide (v : Fq) : v.val / 2 ^ 23 ≤ 126 ∧ (v.val : Fq) = v :=
    ⟨(Nat.div_le_div_right (ZMod.val_lt v).le).trans (by norm_num), ZMod.natCast_zmod_val v⟩
  have small (v : Fp) : (v.val + 15) / 2 ^ 10 ≤ 19 ∧ (v.val : Fp) = v :=
    ⟨by have : v.val < 1021 := ZMod.val_lt v; omega, ZMod.natCast_zmod_val v⟩
  cases F
  · intro j
    have e : Run.diff ⟨expandA, ξ, least expandA ξ⟩ j = Run.diff ⟨expandA, ξ, ⟨0, 0⟩⟩ j := by
      unfold Run.diff Run.wire Run.cube
      with_reducible rfl
    dsimp only
    rw [e]
    dsimp only [least]
    with_reducible exact wide _
  · exact fun i => small (-ξ.small i)
/-- Some residues give a key, under entries that meet their ties. -/
theorem exists_full (expandA : Rho → Mat) : ∃ x : Run 6308 630, x.expandA = expandA ∧ (∀ F, x.True F) ∧ x.key ≠ none := by
  let T := least (c := 6308) (g := 630) expandA
  have true := least_true (c := 6308) (g := 630) expandA
  have small := key_enough expandA (fun ξ => pure (T ξ)) fun ξ T' h F => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 h
    exact true ξ F
  by_contra none
  rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun k hk => ?_] at small
  · exact absurd small (by norm_num)
  · obtain ⟨ξ, -, hk⟩ := (PMF.mem_support_bind_iff _ _ _).1 hk
    obtain ⟨_, h, hk⟩ := (PMF.mem_support_bind_iff _ _ _).1 hk
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 h
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hk
    exact not_not.1 fun c => none ⟨_, rfl, true ξ, c⟩

/-- **Some hidden stream gives a key.** On it no replies of honest code are refused, and all show the image of a short key. -/
theorem exists_good (ok : D.Ok) (π : D.Picker) (get : π.get (program y) ≠ none) (e : p.prog = program y) (sh : (program y).Shape X)
    (flat : (program y).span = (program y).depth) (full : ∃ x : Run D.c D.g, x.expandA = D.expandA ∧ (∀ F, x.True F) ∧ x.key ≠ none) (k : D.setting.Sets → D.setting.Stream) :
    ∃ s, ∀ a, ¬ p.Refused (pick s k) a ∧ (p.Follows (pick s k) a (program y).depth →
      ∃ u : Pair, (size u.1 ≤ 4 ∧ size u.2 ≤ 4) ∧ image (D.expandA (D.decode a).rho) u = (D.decode a).t.getD 0) := by
  obtain ⟨x, ex, true, key⟩ := full
  have gen := Prep.keyComputed D π ok X _ get sh
  obtain ⟨κ, -⟩ := (π.link.rest (program y)).support_nonempty
  refine ⟨π.link.build (program y) (known k) x.ξ κ, ?_⟩
  generalize hs : π.link.build (program y) (known k) x.ξ κ = s
  have same : known (pick s k) = known k := funext fun U => by
    simp only [known, pick]
    split_ifs <;> rfl
  have facts {a} (h : p.Follows (pick s k) a (program y).depth) :
      (∀ ρ, 1 ≤ ρ → ρ ≤ (program y).depth → (program y).test ρ ((program y).pub ((program y).before (ρ + 1) a))) ∧
      ∃ u : Pair, (size u.1 ≤ 4 ∧ size u.2 ≤ 4) ∧ image (D.expandA (D.decode a).rho) u = (D.decode a).t.getD 0 := by
    have v := (gen.values (p.hand (pick s k)) p.priv a (program y).depth x κ
      ⟨fun _ c => c.elim, fun _ l => l.elim⟩ ex true (by rw [show (p.hand (pick s k)).t = pick s k from rfl, same, hs]; exact if_pos rfl)).2 le_rfl
    have run : (program y).run (p.hand (pick s k)) p.priv a (program y).depth = a := by
      have := run_span (p := p) (X := X) (e ▸ sh) (e ▸ flat ▸ h)
      rwa [e, inView_eq, flat] at this
    simp only [run] at v
    obtain ⟨tests, shows⟩ := v.2 (v.1.1 fun _ => gap_zero ok e sh flat h)
    obtain ⟨k', hk⟩ := Option.ne_none_iff_exists'.1 key
    obtain ⟨u, h₁, h₂, -, ht⟩ := key_hands _ _ x true k' hk
    obtain ⟨rho, image', -⟩ := shows k' hk
    refine ⟨tests.2 (by by_contra c; simp [Run.key, c] at hk), u, ⟨h₁, h₂⟩, ?_⟩
    rw [ht, ex, ← rho] at image'
    exact (Option.some.inj image').symm
  refine fun a => ⟨?_, fun h => (facts h).2⟩
  rintro (⟨r, one, le, h, fail⟩ | ⟨h, -, fail⟩) <;> simp only [e, inView_eq] at fail
  any_goals rw [e] at le
  any_goals rw [e] at h
  · have whole := honest_follows (t := pick s k) e (program y).depth
    refine fail (Eq.mp (congrArg (fun b => (program y).test r ((program y).pub b)) (funext fun z => ?_)) ((facts whole).1 r one le))
    unfold Program.before
    split_ifs with c
    exacts [follows_unique e whole h _ z rfl (by omega) (by omega), rfl]
  · exact fail (gap_zero ok e sh flat h)
end ExactSeeds.Joined.Witness.Keygen
