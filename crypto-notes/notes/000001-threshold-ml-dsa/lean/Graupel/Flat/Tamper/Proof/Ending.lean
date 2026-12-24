import Graupel.Flat.Tamper.Proof.EndBox
/-! # Flat Graupel after a change: a forgery in the game that reads no key gives a key-only forgery -/
noncomputable section
namespace Graupel.Flat.Signer.End.Moved
open Classical Function Common Common.Hop
open Graupel.Flat.Tamper (Turn waiting Parted)
open Graupel.Tamper (any upto erase mm mb bm)
open Graupel.Tamper.Phase (phases via_phases le_phases upto_split serve_early)
open Graupel.Tamper.Release.End (upto_leaves)
open Graupel.Proof.Sign (Caps Cover)
open Graupel.Proof.Hops.Core (avg_add lazy_sample map_decide)
open Graupel.LastMessage (unseen)
open Graupel.LastMessage.End (val_add)
open scoped ENNReal
attribute [local irreducible] offsetPoint firstGood bestOffset

/-! ## Two phases: counts, maps and the flag -/
section
variable {Q D Z α β γ : Type} {R : Q → Type} {V : Z → Type}
theorem calls_erase {o : Q → Bool} {p : Prog (Q ⊕ D) (Graupel.Tamper.Named R D) α} :
    ∀ {n}, Law.Calls (onBelow o) p n → Law.Calls o (erase p) n := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw q k ih => exact fun h b hb => ih b (h b hb)
  | ask y k ih => rcases y with x | d; exacts [fun h => ⟨h.1, fun r => ih r (h.2 r)⟩, fun h => ih () (h.2 ())]
theorem map_phases (f : β → γ) (ora : (x : Q) → Prog Z V (R x)) (k : D → Prog Q R α → Prog Z V β) (lost p) :
    f <$> phases ora k lost p = phases ora (fun d q => f <$> k d q) (f lost) p := by
  induction p with
  | ret a => rfl
  | draw q g ih => exact congrArg _ (funext ih)
  | ask y g ih => rcases y with x | d; exacts [(mb ..).trans (bind_congr ih), rfl]
end
variable {β : Type} {rest : Turn → Caller → Prog Inner Inner.Ans β} {lost : β}
theorem calls_phases {c : ℕ} (h : ∀ d q m, Law.Calls Call.isOra q m → Law.Calls (fun _ => true) (rest d q) (m + c))
    {p : Prog (Call Inner (Fin 8) ⊕ Turn) (Graupel.Tamper.Named InReply Turn) Output} :
    ∀ {n}, Law.Calls (onBelow Call.isOra) p n → Law.Calls (fun _ => true) (phases waiting rest lost p) (n + c) := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw q k ih => exact fun u b hb => ih b (u b hb)
  | ask y k ih =>
    intro n u
    rcases y with (z | x | x) | d
    · have one : 1 ≤ n := u.1
      exact ⟨le_add_right one, fun r => Law.calls_mono (ih r (u.2 r)) (by show n - 1 + c ≤ n + c - 1; omega)⟩
    exacts [ih _ (u.2 _), ih _ (u.2 _), h d _ n (calls_erase (u.2 ()))]
theorem flag_mono (G : Answers) (p : Prog Inner Inner.Ans β) : ∀ b b' : Bool, (b → b') →
    fixed G (Prod.snd <$> p.serve flagger b) true ≤ fixed G (Prod.snd <$> p.serve flagger b') true := by
  induction p with
  | ret a => intro b b' h; cases b; exacts [(PMF.pure_apply_of_ne false true nofun).trans_le zero_le, h rfl ▸ le_rfl]
  | draw q f ih => exact fun b b' h => (bind_true ..).trans_le ((avg_le_avg fun a _ => ih a b b' h).trans_eq (bind_true ..).symm)
  | ask z f ih => exact fun b b' h => ih (G z) _ _ fun u => Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 u).imp_left h)
theorem flag_phases (G : Answers) (p) : ∀ b, upto (heard G) (fun d q => fixed G (Prod.snd <$> (rest d q).serve flagger false) true) p ≤
    fixed G (Prod.snd <$> (phases waiting rest lost p).serve flagger b) true := by
  induction p with
  | ret a => exact fun _ => zero_le
  | draw q f ih => exact fun b => (avg_le_avg fun a _ => ih a b).trans_eq (bind_true ..).symm
  | ask y f ih =>
    intro b
    rcases y with (z | x | x) | d
    exacts [ih _ _, ih _ _, ih _ _, flag_mono G _ _ _ nofun]

/-! ## The forger -/
variable (C : Caps) (law : Mat → PMF (Vec 6 Fq)) (B : Tamper.Below)
theorem outer_host (code : Plain → Code (Two (fun _ : Bytes => Out) Inner.Ans) Inner.Ans PlainBlock (Fin 8) (Fin 8 → Seed) Try Cover)
    (e : ∀ k z s, (code k).ora z s = (·, s) <$> reading outer z s) (k : Plain) (x : Call Inner (Fin 8)) (hx : x.isOra) :
    hosting C code (·.1.pk) x (k, outset) = (·, k, outset) <$> (waiting x).via outer := by
  rcases x with z | _ | _ <;> try cases hx
  refine (mm ..).trans ((congrArg _ (e ..)).trans ((mm ..).trans (congrArg (_ <$> ·) ?_)))
  exact (reading_none outer z).trans (via_call ..).symm
theorem outer_rest (x : Call Inner (Fin 8)) (h : ¬ x.isOra) : (waiting x).via outer = pure (any x) := by rw [waiting_rest x h]; rfl
theorem law_eq (p : Common.P Prop) : World.rom.env.Pr p =
    (lazy (fun _ => unif Out) ((fun b : Prop => decide b) <$> p) (fun _ => none) true).toReal := by
  rw [lazy_map, map_decide]
  exact congrArg (fun q : PMF Prop => (q True).toReal) ((PMF.pure_bind ..).trans (Key.random_law ..))
theorem same (ν ν' : (z : Bytes ⊕ Inner) → PMF (Mix z)) (p p' : Prog _ Mix Bool) (U : Tab Mix) (e : ∀ z, ν z = ν' z)
    (e' : p = p') (u : ∀ z, U z = none) : lazy ν p U = lazy ν' p' fun _ => none := by rw [funext u, funext e, e']
def forging : Prog Inner Inner.Ans Bool := sample (plainsOn C law) >>= fun k =>
  staged B (fun k q => (·.1.getD Key.spare) <$> running C k q) Key.spare k >>= fun f => accepting k.1.pk (some f)
theorem accepted_eq : accepted law ((Tamper.toForger C).run B) = (lazy Inner.dist (forging C law B) (fun _ => none) true).toReal := by
  refine (law_eq _).trans (congrArg (fun p : PMF Bool => (p true).toReal) ?_)
  rw [← lazy_outer, forging, Hop.via_bind, via_sample, lazy_sample, plains_eq, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  refine (congrArg (lazy _ · _) ((_root_.map_bind (m := Common.P) ..).trans (aside_bind ..))).trans ((Common.moved ..).trans ?_)
  simp only [PMF.bind_bind, PMF.bind_map]
  refine (same _ mixLaw _ (sample (unif WMatrix) >>= fun W => sample (unif ZMatrix) >>= fun M =>
    sample (Rejection.gridGaussian C.bits) >>= fun r => _) _ (fun z => ?_) (congrArg (Prog.draw _) (funext fun W =>
      congrArg (Prog.draw _) (funext fun M => congrArg (Prog.draw _) (funext fun r => ?_)))) fun z => ?_).trans rfl
  · cases z <;> rfl
  · let k : Plain := (⟨a.1, a.2, s, W, M⟩, r)
    refine (congrArg (· >>= _) (serve_early (toForger C) _ _ _ (fun (d : Turn) s => (d.plain s.1, s.2)) (s := (k, outset))
      (outer_host C (fun k => sparing C k.1 outer k.2) (fun _ _ _ => rfl) k) outer_rest _)).trans (Eq.symm ((Hop.via_bind ..).trans ?_))
    refine congrArg₂ (· >>= ·) ((via_phases ..).trans (congrArg (phases _ · _ _) (funext fun d => funext fun q => ?_)))
      (funext fun f => outer_accepting ..)
    rw [Hop.via_map, outer_running]
    refine Eq.symm ((congrArg (· >>= _) (serve_hosting C (fun k : Plain => sparing C k.1 outer k.2) (·.1.pk) ..)).trans ?_)
    exact bm ..
  · cases z <;> rfl
def looping : Prog Inner Inner.Ans Bool :=
  Prod.snd <$> (sample (plainsOn C law) >>= staged B (fun k q => (fun _ => ()) <$> running C k q) ()).serve flagger false
theorem looping_le (n : ℕ) (few : Tamper.Calls B n) :
    (lazy Inner.dist (looping C law B) (fun _ => none) true).toReal ≤ (n + own C) / 2 ^ 512 := by
  have := left_start C
  have calls (k : Plain) : Law.Calls (fun _ => true) (staged B (fun k q => (fun _ => ()) <$> running C k q) () k) (n + own C) :=
    calls_phases (fun d q m u => Law.calls_map.2 (calls_served (o := Call.isOra) (fun s : Board => left C s.1)
      (spare_spends C (fun z => calls_one z) (fun _ _ => calls_sample _) (d.plain k) k.1.pk) u
        (by show left C .start + m ≤ _; unfold own; omega))) (few k.1)
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
    (flag_few _ (n + own C) _ (fun k _ => ?_) fun _ _ e => by cases e)).trans_eq ?_
  · exact calls k
  · rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity), mul_one_div, Nat.cast_add]
theorem forges (n : ℕ) (few : Tamper.Calls B n) (hint : ∀ i, Leaves Key.Hinted (B i)) :
    boxed C law B false ≤ accepted law ((Tamper.toForger C).run B) + (n + own C) / 2 ^ 512 := by
  obtain ⟨P, e, e'⟩ := boxes C law B false
  have h := lazy_le bothLaw P ((forging C law B).via route) ((looping C law B).via route) 1 0 fun g => by
    rw [e', one_mul, add_zero, fixed_route, fixed_route]
    refine le_of_le_of_eq (avg_le_avg fun k _ => ?_) ((avg_add ..).trans (congrArg₂ _ (bind_true ..) (bind_true ..)).symm)
    refine (upto_split (fun d q l => (late_le C g _ q).trans ((val_add ..).trans_le
      (add_le_add (forged_le C _ _ q l) (flag_eq C _ _ q).le))) (hint _)).trans (add_le_add ?_ ?_)
    · refine le_trans (le_of_eq (congrArg (upto _ · _) (funext fun d => funext fun q => ?_))) (le_phases _ (fixed_waiting _) ..)
      refine congrArg (fixed _ · true) (Eq.symm ((bm (fun r : Output × Board => r.1.getD Key.spare) _ _).trans (bind_congr fun r => ?_)))
      rfl
    · refine le_trans (le_of_eq (congrArg (upto _ · _) (funext fun d => funext fun q => ?_))) (flag_phases _ _ false)
      refine congrArg (fixed _ · true) (Eq.symm ((congrArg _ (Common.serve_map ..)).trans ?_))
      exact mm ..
  rw [one_mul, add_zero, lazy_route, lazy_route] at h
  refine le_trans ?_ (add_le_add_right (looping_le C law B n few) _)
  rw [e, accepted_eq, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) h
set_option exponentiation.threshold 600 in
theorem ending_on (n : ℕ) {δ : ℝ} (h : Sized C) (few : Tamper.Calls B n) (pos : 0 ≤ δ) (parted : Parted B δ)
    (hints : ∀ i, Leaves Key.Hinted (B i)) : (worth C law B).toReal ≤
      unseen * (accepted law ((Tamper.toForger C).run B) + (n + 2 ^ 67) / 2 ^ 325) + δ + 1 / 2 ^ 198 := by
  have b := redrawn C law B n few
  have c := forges C law B n few hints
  have d := terms h n
  exact (worth_le C law B h.bits pos parted).trans
    (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left (by linarith) unseen_nonneg) _) _)

/-! ## The solver for MLWE -/
theorem key_eq : (worth C law B).toReal = World.rom.env.Pr (do
    let a ← World.rom.matrix; (Tamper.toKey C).run B (a, ← sample (law a.2))) := by
  refine Eq.symm ((law_eq _).trans (congrArg (fun p : PMF Bool => (p true).toReal) ?_))
  rw [← lazy_outer, Hop.via_bind, via_sample, lazy_sample, plains_eq, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  refine (lazy_map ..).trans ((congrArg (PMF.map _) (Common.moved ..)).trans ((lazy_map ..).symm.trans ?_))
  simp only [PMF.bind_bind, PMF.bind_map]
  refine (same _ mixLaw _ (sample (unif WMatrix) >>= fun W => sample (unif ZMatrix) >>= fun M =>
    sample (Rejection.gridGaussian C.bits) >>= fun r => _) _ (fun z => ?_) (congrArg (Prog.draw _) (funext fun W =>
      congrArg (Prog.draw _) (funext fun M => congrArg (Prog.draw _) (funext fun r => ?_)))) fun z => ?_).trans rfl
  · cases z <;> rfl
  · let k : Plain := (⟨a.1, a.2, s, W, M⟩, r)
    refine (congrArg (_ <$> ·) (serve_early (toKey C) _ _ _ (fun (d : Turn) s => (d.plain s.1, s.2)) (s := (k, outset))
      (outer_host C (fun k => keyless C k.1 outer k.2) (fun _ _ _ => rfl) k) outer_rest _)).trans ((map_phases ..).trans
        (Eq.symm ((via_phases ..).trans ?_)))
    refine congrArg₂ (phases _ · · _) (funext fun d => funext fun q => ?_) (@decide_eq_false _ (propDecidable _) id).symm
    rw [outer_judged]
    refine Eq.symm ((mb ..).trans (congrArg _ (funext fun y => (mm ..).trans ?_)))
    simp only [Bool.decide_eq_true, id_map']
  · cases z <;> rfl
theorem plain_key : (Tamper.plain C).chance B =
    (worth C (fun _ => unif _) B).toReal + World.rom.mlwe65 (curry ((Tamper.toKey C).run B)) := by
  rw [plain_worth, key_eq, key_eq]
  generalize (Tamper.toKey C).run B = D
  refine Eq.trans ?_ (add_sub_cancel ..).symm
  refine Ladder.Same.pr (Ladder.Same.right _ fun a => ?_) _
  exact Ladder.Same.sample_map Stock.key (Common.image a.2) fun t => D (a, t)
end Graupel.Flat.Signer.End.Moved
namespace Graupel.Flat.Tamper
open Common Graupel.Flat.Signer.End Graupel.Flat.Signer.End.Moved
set_option exponentiation.threshold 600 in
theorem ending_holds : Ending := fun K B n δ h few pos parted hints => by
  intro rest
  have a := ending_on K (fun A => Stock.key.map (Common.image A)) B n h few pos parted hints
  have b := ending_on K (fun _ => unif _) B n h few pos parted hints
  have c := mul_le_mul_of_nonneg_left (Signer.uniform_le ((toForger K).run B)) unseen_nonneg
  have d := le_abs_self (World.rom.mlwe65 (Function.curry ((toKey K).run B)))
  have e := mul_nonneg unseen_nonneg pos
  have f : (1 / 2 ^ 198 : ℝ) ≤ (n + 2 ^ 67) / 2 ^ 512 + 1 / 2 ^ 197 := le_add_of_nonneg_of_le (by positivity) (by norm_num)
  rw [← plain_worth, Signer.nma_eq] at a
  simp only [rest, mul_add] at a b ⊢
  exact ⟨by linarith, by rw [plain_key]; linarith⟩
end Graupel.Flat.Tamper
