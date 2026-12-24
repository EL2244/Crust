import MoulinMajority.Sealed.Adaptive.Keys.Proof.FlowingEnds
import MoulinMajority.Sealed.Adaptive.Keys.Proof.FlowingLate
import MoulinMajority.Sealed.Adaptive.Keys.Proof.FlowingBack
/-! # Run keys of key runs and seeds of wide integers are hidden until a fall, and tables are named anew -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Flow
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions (pairOf)
open MoulinMajority.Adaptive.Sealed.Many (runOut runOut_ask low lowLaw)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
open MoulinMajority.Sessions (Upto on_le_budget mean_bind mean_sample mean_ret serve_nest via_call')
open MoulinMajority.Sealed (own_of_cost weighs_of upto_alone calls_fewer near_widen via_twice)
attribute [local irreducible] pairOf
set_option exponentiation.threshold 600
variable {W : Gear G} {s : Mid G} {l : Names G}

/-! ## The ends -/
def start (k : Keys G) (x : Party G → Dig) : Mid G := { vault := { keys := k }, ring := { seeds := x } }
def verdict (b : Bool) (s : Mid G) : Bool := b && decide s.Apart
def opening {Z : Type} {V : Z → Type} {σ : Type} (f : Mid G → σ) : Prog Z V (Unit × σ) :=
  .draw (unif (Keys G)) fun k => .draw (unif (Party G → Dig)) fun x => .ret ((), f (start k x))
/-- The whole run, as a program on the reads. -/
def whole (W : Gear G) (B : Caller (Svc.Ans (G := G))) : Reads G Bool := Hop.play (opening id) (skeleton W) (fun b s => pure (verdict b s)) B
theorem good_start (k x) : Good (part (start (G := G) k x)) [] := ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
theorem whole_eq (g : (a : Read G) → Low G a.Ans) (B) : (lazy (belowLaw G) ((whole W B).via g) (fun _ => none) true).toReal =
    (Game.on (belowLaw G) (opening id) (fun x s => (skeleton W x s).via g) fun b s => pure (verdict b s)).chance B := by
  rw [chance_on, whole, via_play]; rfl
theorem countable_below : ∀ z, Countable (Below G z) := fun z => by
  have pt (x : Point G) : Countable x.Ans := by
    rcases x with _ | ⟨_, z⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    · infer_instance
    · cases z <;> infer_instance
    all_goals infer_instance
  rcases z with (c | c) | z
  · cases c <;> first | exact pt _ | infer_instance
  · cases c with
    | base x | beside _ _ x => cases x <;> infer_instance
    | _ => infer_instance
  · cases z <;> infer_instance
theorem opening_le {g : Tbl G} {F F' : Unit × Mid G → ℝ≥0∞} (h : ∀ k x, F ((), start k x) ≤ F' ((), start k x)) :
    avg (fixed g (opening id)) F ≤ avg (fixed g (opening id)) F' := by
  simp only [opening, MoulinMajority.Sessions.mean_draw]
  exact avg_le_avg fun k _ => avg_le_avg fun x _ => (avg_pure ..).trans_le ((h k x).trans_eq (avg_pure ..).symm)
theorem guarded_le (B) : (guarded W).chance B ≤ (lazy (belowLaw G) ((whole W B).via before) (fun _ => none) true).toReal := by
  have := countable_below (G := G)
  rw [whole_eq]
  refine on_le_budget _ (fun _ => false) 0 (fun g _ t s => ∃ r S, t = bare s r ∧ Good (part s) S ∧ Fills g s)
    (fun g F F' h => opening_le fun k x => h _ _ _ ⟨[], [], rfl, good_start k x, nofun, nofun⟩) ?_ ?_ B fun _ => MoulinMajority.Sessions.calls_none _
  · rintro g n x _ s F F' ⟨r, S, rfl, k, f⟩ h
    obtain ⟨⟨r', e⟩, f'⟩ := before_like (W := W) (r := r) f k x
    obtain ⟨_, S', -, k', -⟩ := (lawful_step (W := W) k x le_rfl le_rfl).eval fun a => eval g (before a)
    rw [fixed_eval g (noDraw_mid ..), fixed_eval g (noDraw_via (noDraw_skeleton x) noDraw_before), avg_pure, avg_pure, e, eval_via]
    exact h _ _ _ ⟨r', S', rfl, k', f'⟩
  · rintro g n a _ s ⟨r, S, rfl, -⟩
    simp only [if_true, Bool.false_eq_true, false_implies, and_true]; exact le_rfl
theorem flowing_ge (B) : (lazy (belowLaw G) ((whole W B).via (after true)) (fun _ => none) true).toReal ≤ (flowing W).chance B := by
  have := countable_below (G := G)
  rw [whole_eq]
  refine on_le_budget _ (fun _ => false) 0 (fun g _ t s => t = s) (fun g F F' h => opening_le fun k x => h _ _ _ rfl) ?_ ?_ B fun _ => MoulinMajority.Sessions.calls_none _
  · rintro g n x _ s F F' rfl h
    rw [fixed_eval g (noDraw_mid ..), fixed_eval g (noDraw_via (noDraw_skeleton x) noDraw_after), avg_pure, avg_pure, eval_via, after_eq]
    exact h _ _ _ rfl
  · rintro g n a _ s rfl
    simp only [if_true, Bool.false_eq_true, false_implies, and_true]; exact le_rfl
theorem lawful_whole {B : Caller (Svc.Ans (G := G))} {m} (h : Law.Calls costly (B ()) m) :
    Lawful m (fun _ _ => True) ((part (start (G := G) 0 0)).book []) (whole W B) :=
  .draw fun k _ => .draw fun x _ => lawful_run (fin := verdict) (s := start k x) _ m [] h (good_start k x) (Nat.zero_add m).le

/-! ## The layer over the box -/
abbrev Flagged (G : Setup) : (Many.Ask Dig (Name G) (Rest G) ⊕ At G) × Bool → Type := fun q => Many.Up Dig (Name G) (Rest.Ans G) (Below G) q.1
def flag (mk : Bool) (c : Many.Ask Dig (Name G) (Rest G) ⊕ At G) : Prog _ (Flagged G) (Many.Up Dig (Name G) (Rest.Ans G) (Below G) c) := .ask (c, mk) .ret
def stepped (W : Gear G) (x : Svc G) (s : Mid G × Shown G) : Prog _ (Flagged G) (x.Ans × Mid G × Shown G) := (Law.nest (skeleton W) boxing x s).via (flag x.marked)
def thinned (W : Gear G) : Common.Layer Unit (Svc.Ans (G := G)) Bool Unit (Flagged G) Bool where
  σ := Mid G × Shown G
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := MoulinMajority.Sealed.alone (opening (·, []))
  host x s := MoulinMajority.Sealed.alone (stepped W x s)
  last b s := MoulinMajority.Sealed.alone (pure (verdict b s.1))
theorem thinned_run (B) : ((thinned W).run B ()).via Many.strip = runOut (whole W B) boxing [] := by
  have e : (thinned W).run B () = Hop.play (opening (·, [])) (stepped W) (fun b s => pure (verdict b s.1)) B := by
    rw [← MoulinMajority.Sealed.aside_alone (thinned W).ν (Hop.play ..), MoulinMajority.Sealed.alone, via_play]; rfl
  have e' : (fun x s => (stepped W x s).via Many.strip) = Law.nest (skeleton W) boxing := funext fun x => funext fun s => by
    rw [stepped, via_twice]; exact via_call' _
  rw [e, via_play, e']
  refine congrArg (Prog.draw _) (funext fun k => congrArg (Prog.draw _) (funext fun x => ?_))
  refine Eq.trans ?_ (Many.runOut_bind ((B ()).serve (skeleton W) (start k x)) _ boxing []).symm
  rw [serve_nest, bind_map_left]; rfl
/-- The program gives a value, or makes one call. -/
def Once (γ : Type) (p : Low G γ) : Prop := (∃ a, p = .ret a) ∨ ∃ z, ∃ f : Below G z → γ, p = .ask z fun y => .ret (f y)
theorem once (z : At G) : Once _ (.ask z .ret) := .inr ⟨z, id, rfl⟩
theorem once_pub (x) : Once _ (pub s true x) :=
  s.toChest.ask_ind (m := Low G) (rd := look) (rx := peek) Once (fun c => once (.inl (.inl c))) (fun c => once (.inl (.inr c))) (fun _ a => .inl ⟨a, rfl⟩) true
    (rest := fun x => look (.base x)) x (once (.inl (.inl (.base x))))
theorem tr_one (z : At G) (S : Shown G) : ∃ c, ∃ f : Many.Up Dig (Name G) (Rest.Ans G) (Below G) c → Below G z, Many.isOpen c ∧
    (tr l z).serve boxing S = .ask c fun y => .ret (f y, S) := by
  unfold tr; split <;> exact ⟨_, _, rfl, rfl⟩
theorem thinned_profile : (thinned W).Profile Svc.marked Many.flagged id := fun x s u => by
  have one (p : Low G x.Ans) (o : Once _ p) (e : skeleton W x s.1 = ((·, s.1) <$> p).via (tr s.1.names)) :
      ∃ g : Prog _ (Two (Flagged G) Nothing) x.Ans, (thinned W).host x s = (·, s) <$> g ∧ ∀ k, Weigh Many.flagged k g (id k) := by
    have e' : (thinned W).host x s = MoulinMajority.Sealed.alone (Prog.via (flag true)
        ((fun r => (r.1.1, r.1.2, r.2)) <$> (skeleton W x s.1).serve boxing s.2)) := by rw [← u]; rfl
    rw [e', e]
    rcases o with ⟨a, rfl⟩ | ⟨z, f, rfl⟩
    · exact ⟨.ret a, rfl, fun _ => trivial⟩
    obtain ⟨c, f', o, e⟩ := tr_one (l := s.1.names) z s.2
    refine ⟨.ask (.inl (c, true)) fun y => .ret (f (f' y)), ?_, fun k => And.intro (by simp [Many.flagged, o]) ⟨le_rfl, fun _ => trivial⟩⟩
    show MoulinMajority.Sealed.alone (Prog.via _ (_ <$> Prog.serve _ (tr s.1.names z >>= _) _)) = _
    rw [show Prog.serve _ (tr s.1.names z >>= _) _ = _ from Law.serve_bind .., e]; rfl
  let _ := Bad.of s.1.vault.fallen.toFinset
  cases x with
  | ora z => exact one (.ask (.inr z) .ret) (once (.inr z)) rfl
  | ask x => exact one _ (once_pub x) (by rw [← answer_eq W]; rfl)
  | more x => exact one _ (s.1.toChest.more_ind (m := Low G) (rx := peek) Once (fun c => once (.inl (.inr c))) (fun _ a => .inl ⟨a, rfl⟩) x) rfl
  | _ => cases u
/-- The cells under a run key or under the seed of wide integers. -/
def under' : At G → Bool | .inl (.inl (.base (.streams ..))) | .inl (.inr (.base (.wide _))) => true | _ => false
def Read.asks : Read G → Bool | .ask .. => true | _ => false
theorem upto_tr {p : Low G α} {n} (h : Upto under' p n) : Upto Read.asks (p.via (tr l)) n := h.via fun z => by
  unfold tr; split <;> first | exact .ask _ id le_rfl | exact .ask _ id (Nat.zero_le _)
theorem Tidy.upto {P : α → Prop} {p : Low G α} (h : Tidy (under' · = false) P p) : Upto under' p 0 := by
  refine ⟨?_⟩
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask z k ih => exact ⟨by rw [h.1]; rfl, fun v => Law.calls_mono (ih v (h.2 v)) (Nat.zero_le _)⟩
theorem Once.upto {p : Low G α} (h : Once _ p) : Upto under' p 1 := by
  rcases h with ⟨a, rfl⟩ | ⟨z, f, rfl⟩
  exacts [.ret _, .ask _ _ (Bool.toNat_le _)]
theorem plain_quiet (z : At G) (h : Plain z) : under' z = false := by
  unfold under'; split <;> first | rfl | exact h.elim
theorem quiet (s : Mid G) : Allowed s (under' · = false) fun _ _ _ => True :=
  ⟨plain_quiet, fun _ _ _ _ => .ite ⟨rfl, fun _ => trivial⟩ ⟨rfl, fun _ => trivial⟩, fun _ _ _ _ => trivial, fun _ _ _ => trivial⟩
def cost : Svc G → ℕ | .wish _ (.old _ (.ora _)) => 0 | .wish .. => 1 | _ => 0
theorem upto_skeleton (x : Svc G) (u : ¬ x.marked) : Upto Read.asks (skeleton W x s) (cost x) := by
  let _ := Bad.of s.vault.fallen.toFinset
  by_cases c : Calm x ∧ ¬ Passes x
  · rw [skeleton_calm c.1]; exact upto_tr (((quiet s).calm c.1 (absurd · c.2)).upto.mono (Nat.zero_le _))
  rcases x with _ | _ | _ | _ | _ | j | ⟨i, ⟨κ, x⟩ | _ | _ | ⟨j, h, rid, out⟩ | _⟩
  all_goals first | exact absurd rfl u | (refine absurd ⟨?_, id⟩ c; exact trivial) | skip
  · rw [skeleton]; split
    · exact .ret _
    exact .then (Upto.mapM (n := 0) (fun _ => by exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩) _) fun _ =>
      .then (Upto.mapM (n := 0) (fun _ => by exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) _) fun _ =>
      .then (upto_tr ((tidy_keys j).mono plain_quiet fun _ => id).upto) fun _ => .then (upto_tr ((tidy_draws j).mono plain_quiet fun _ => id).upto) fun _ => .ret _
  · cases x with
    | pub x =>
      refine upto_tr (p := mid W true true false (.wish i (.old κ (.pub x))) s) ?_
      simp only [mid, Mid.wish, Mid.want]; split
      exacts [.ret _, .map _ (by rw [answer_eq]; exact (once_pub x).upto)]
    | seeds =>
      refine upto_tr (p := mid W true true false (.wish i (.old κ (.seeds ..))) s) ?_
      simp only [mid, Mid.wish, Mid.want]; split_ifs
      exacts [.ret _, .ret _, .ask _ _ (Nat.zero_le _)]
    | runKey =>
      refine upto_tr ?_
      simp only [mid, Mid.wish, Mid.want]; split
      · exact .ret _
      split
      exacts [.ret _, .map _ (((quiet _).using _ _ _ _ fun _ _ _ => trivial).upto.mono (Nat.zero_le _))]
    | _ => exact absurd ⟨trivial, id⟩ c
  · rw [skeleton]; split
    · exact .ask _ _ (Nat.zero_le _)
    refine upto_tr ?_
    simp only [mid, Mid.wish]; split
    · exact .ret _
    split
    · exact .ret _
    split
    · split
      exacts [.ask _ _ (Nat.zero_le _), ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩]
    · exact .then ((quiet _).using _ _ _ _ fun _ _ _ => trivial).upto fun _ => Upto.bind (m := 0) (by rw [answer_eq]; exact (once_pub _).upto) fun _ => .ret _
  · rw [skeleton]; split
    exacts [.ret _, .ask _ _ (Nat.zero_le _)]
theorem upto_boxing {p : Reads G α} : ∀ {n} S, Upto Read.asks p n → Upto Many.isAsk (p.serve boxing S) n := by
  induction p with
  | ret a => exact fun _ _ => .ret _
  | draw q k ih => exact fun S h => ⟨fun b m => (ih b S ⟨h.1 b m⟩).1⟩
  | ask a k ih =>
    intro n S h
    have : Upto Many.isAsk (boxing a S) a.asks.toNat := by cases a <;> exact .ask _ _ le_rfl
    exact (this.bind fun y => ih y.1 y.2 ⟨h.1.2 y.1⟩).mono (Nat.add_sub_cancel' h.1.1).le
theorem toFlowing : ToFlowing := fun G W B v M mono hv t _ => by
  let n := (6 * G.n + 2 ^ 10) * M; let s := secrets G M
  have hn : n + 0 * 0 + 0 * 0 ≤ inside G M := by simp only [n, inside]; nlinarith [Nat.zero_le (G.n * M), Nat.zero_le G.n]
  have hs : 2 * n ≤ s := by simp only [n, s, secrets]; nlinarith [Nat.zero_le (G.n * M), Nat.zero_le (G.n ^ 2 * M), Nat.zero_le G.n, Nat.zero_le (G.n ^ 2)]
  have gains := (tools.passes _ _ _ _ _ _ _ _ (thinned W) _ _ id thinned_profile).1 ⟨(start 0 0, [])⟩ B v (n + 0 * 0 + 0 * 0)
    (own_of_cost (thinned W) Svc.marked _ cost (fun _ => false) (fun _ => ⟨fun _ _ _ _ => trivial⟩) (fun x s o _ => upto_alone (by
      show Upto _ (Prog.via (flag x.marked) _) _
      rw [eq_false_of_ne_true o]
      exact ((upto_boxing s.2 (upto_skeleton x o)).map _).via fun c => .ask _ id (by simp [Many.flagged]))) (fun _ _ => .ret _) B _
      (fun _ => weighs_of (bad := fun _ => false) (c₂ := fun _ => false) (c₃ := fun _ => false) (fun x _ => by
        rcases x with _ | _ | _ | _ | _ | _ | ⟨_, ⟨_, x⟩ | _ | _ | _ | _⟩
        any_goals cases x
        all_goals first | exact Nat.zero_le _ | exact le_rfl) _ _ _ _ t.wishes (MoulinMajority.Sessions.calls_none _) (MoulinMajority.Sessions.calls_none _)
        (MoulinMajority.Sessions.calls_none _)) fun _ => MoulinMajority.Sessions.calls_none _) hv
  have law : Lawful n _ _ (whole W B) := lawful_whole (calls_fewer (fun x u => by
    rcases x with _ | _ | _ | _ | _ | _ | ⟨_, _ | _ | _ | _ | _⟩ <;> first | rfl | cases u) t.wishes)
  have : ∀ x : Rest G, Countable (Rest.Ans G x) := fun x => by cases x <;> infer_instance
  have card : ((Fintype.card Dig : ℕ) : ℝ) = 2 ^ 512 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
  have pos : (0 : ℝ) < 2 ^ 512 := by positivity
  have le : (2 * n : ℝ) ≤ s := by exact_mod_cast hs
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  obtain ⟨m₁, m₂, p₁, p₂⟩ := mono.hide _ (inside G M) (n / 2 ^ 512) (s / 2 ^ 512) hn (div_nonneg n0 pos.le) (div_le_div_of_nonneg_right (by linarith) pos.le)
  have k := Many.precise (restLaw G) (belowLaw G) fits n ((thinned W).run B) _ gains (by rw [card]; simpa only [Gains.under, id, one_mul, zero_add] using ⟨p₁, p₂⟩)
    (by rw [thinned_run]; exact fair law ⟨[], [], []⟩ ⟨.nil, fun _ => id, rfl, nofun⟩)
  rw [card, thinned_run, Many.runOut_twice, Many.runOut_twice, early_eq law rfl, late_eq law rfl] at k
  simp only [Gains.under, id, one_mul, zero_add] at k
  refine near_widen k (guarded_le B) ?_ (by linarith)
  have a := (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (summed_le law _ _ ⟨fun _ _ => rfl, fun _ _ _ _ => .inl ⟨rfl, rfl⟩⟩)).trans (flowing_ge B)
  have c : 2 * (n : ℝ) ^ 2 / 2 ^ 512 ≤ 2 * (s : ℝ) ^ 2 / 2 ^ 513 := by
    rw [show (2 : ℝ) ^ 513 = 2 * 2 ^ 512 from pow_succ' 2 512, mul_div_mul_left _ _ two_ne_zero]
    exact div_le_div_of_nonneg_right (by nlinarith) pos.le
  linarith
end MoulinMajority.Adaptive.Sealed.Keys.Flow
