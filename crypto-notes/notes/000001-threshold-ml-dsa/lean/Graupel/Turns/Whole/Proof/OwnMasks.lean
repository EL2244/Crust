import Common.Tools.Calls
import Graupel.Turns.Whole.Proof.TokenLayer
import Graupel.Turns.Whole.Statement.Layers.Masks
/-! # Graupel with tokens: the private oracle for masks changes no chance, and one call for a mask is left below for each attempt -/
noncomputable section
namespace Graupel.Proof.Sign.Tokens
open Classical Finset Function Common Common.Hop
open Graupel.Reductions (toCore toInner)
open Graupel.Proof.Up.Held (Ends)
variable {C : Caps} {E : Two.Sign.Engine} {α : Type}

/-- Marks the oracle for masks among all oracles of the signer. -/
abbrev isMask : Top → Bool := onBelow (onBelow isHide)
abbrev Spot := (Name × Party × Key) ⊕ Top
abbrev Spot.Ans (E : Two.Sign.Engine) : Spot → Type := Two (fun _ => Fine) (Top.Ans E)
/-- Masks lie in a table of their own. -/
def spot : Top → Spot | .inl (.inl (.inl (.hide τ j sd))) => .inl (τ, j, sd) | z => .inr z
def back : (z : Top) → (spot z).Ans E → z.Ans E
  | .inl (.inl (.inl (.h _))) | .inl (.inl (.inl (.hide ..))) | .inl (.inl (.inr _)) | .inl (.inr _) | .inr _ => id
theorem spot_inj : Injective spot := by
  rintro ((((_ | _) | _) | _) | _) ((((_ | _) | _) | _) | _) e <;> cases e <;> rfl
def route (z : Top) : Prog Spot (Spot.Ans E) (z.Ans E) := back z <$> call (spot z)
theorem fixed_spot (g : (z : Spot) → z.Ans E) {p : Prog Top (Top.Ans E) α} (c : Law.Calls isMask p 0) :
    fixed g (p.via route) = fixed (fun z => g (.inr z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact bind_congr_on fun b hb => ih b (c b hb)
  | ask z k ih =>
    rcases z with (((_ | _) | _) | _) | _
    exacts [ih _ (c.2 _), absurd c.1 (Nat.not_succ_le_zero 0), ih _ (c.2 _), ih _ (c.2 _), ih _ (c.2 _)]
/-- The route to the signer's oracles, with no call for a mask. -/
def upPlain : (z : Inner) → Prog Top (Top.Ans E) z.Ans
  | .inl (.hide ..) => pure 0
  | z => call (Sum.inl (Sum.inl z))
theorem plain_calls (z) : Law.Calls isMask (upPlain (E := E) z) 0 := by
  rcases z with (_ | _) | _
  exacts [⟨le_rfl, fun _ => trivial⟩, trivial, ⟨le_rfl, fun _ => trivial⟩]
/-- Marks the caller's calls for masks. -/
def Call.isMask : Call → Bool | ora z => Tokens.isMask z | _ => false
theorem answer_calls (k) (x : Call) (no : ¬ x.isMask) (s) : Law.Calls isMask (answer C E k x s) 0 := by
  obtain ⟨⟨t, ⟨⟩⟩, e⟩ := s
  have more (x n s) : Law.Calls isMask ((signing C E k).more x n s) 0 :=
    calls_batch (d := 0) (C := C) (E := E) (mark := isMask) (R := Top.Ans E) (label := fun z => call (Sum.inl (Sum.inr z)))
      (fun _ => calls_call _ le_rfl) k.2 x n s
  rcases x with z | x | ⟨x, A, j⟩ | x | ⟨τ, x⟩
  · exact ⟨(by simpa [Call.isMask] using no : _ ≤ 0), fun _ => trivial⟩
  · exact Law.calls_map.2 (Law.calls_map.2 (more ..))
  · have c := real_counts (C := C) (w := 0) (ora := (signing C E k).ora) plain_calls more le_rfl k.1
    refine calls_add (n := 0) (m := 0) ?_ fun r => by cases r.1; exacts [trivial, fun _ _ => trivial]
    by_cases h : ∃ b, Ready C x t b
    swap; · rw [serve_refused _ _ _ _ (not_exists.1 h)]; trivial
    obtain ⟨b, h⟩ := h
    cases m : x.m with
    | none => rw [serve_split _ _ _ _ h m]; exact Law.calls_map.2 (c.split x b)
    | some m' =>
      rw [serve_opens _ _ _ _ h m]
      exact calls_le (Boxed.calls_digest (c.hash ()) _) (fun _ => Law.calls_map.2 (c.opens x _ b ())) le_rfl
  · rw [answer]
    split
    · split
      · exact calls_add (n := 5 * 0) (m := 0) (calls_each fun _ => ⟨le_rfl, fun _ => trivial⟩) fun _ _ _ => trivial
      · trivial
    · trivial
  · trivial
theorem forging_calls (o pk l) : Law.Calls isMask (Up.Held.forging (E := E) o pk l) 0 := by
  cases o
  · trivial
  exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩⟩
theorem masks_pass (x : Call) (no : ¬ x.isMask) (s) : (ownMasks E).host x s = .ask (.inl x) fun v => .ret (v, s) := by
  rcases x with ((((_ | _) | _) | _) | _) | _ | _ | _ | _ <;> first | rfl | exact (no rfl).elim
/-- The signer with tokens reads no mask, so the layer changes no chance. -/
theorem masked {v : Ends E Output} (quiet : ∀ o pk l, Law.Calls isMask (v o pk l) 0) (B : Caller E) :
    (tokens C E v).chance B ≤ (tokens C E v).chance ((ownMasks E).run B) := by
  have : ∀ z : Spot, Countable (z.Ans E) := by rintro (_ | (z | _ | _ | _) | _ | _ | _) <;> infer_instance
  have start : Law.Calls isMask (Two.Sign.start E) 0 :=
    fun _ _ _ _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩
  refine (on_via (ν' := laws (fun _ => unif Fine) (Top.dist E)) route (fun p => tables.1 _ _ _ _ _ _ _ spot back p spot_inj
    (by rintro ((((_ | _) | _) | _) | _) <;> exact PMF.map_id _)) ..).ge.trans (le_trans ?_ (comp_on (ownMasks E) ..).ge)
  refine on_le (V := Spot.Ans E) _ (fun _ s t => t.2 = s) (fun g F F' u => ?_) (fun g x s t F F' e u => ?_) (fun g o s t e => ?_) B
  · rw [fixed_spot g (Law.calls_map.2 start), ← Tool.fixed_second]
    refine le_trans ?_ (congrArg (mean · F') (fixed_bind ..)).ge
    refine le_trans ?_ (mean_bind ..).ge
    exact mean_mono _ fun y _ => le_trans (by exact u _ _ _ rfl) (Eq.ge (mean_pure ..))
  · obtain ⟨⟨⟩, _⟩ := t
    subst e
    by_cases m : x.isMask
    · rcases x with ((((_ | _) | _) | _) | _) | _ | _ | _ | _ <;> try cases m
      exact (mean_pure ..).trans_le (le_trans (by exact u _ _ _ rfl) (Eq.ge (mean_pure ..)))
    rw [fixed_spot g (Law.calls_map.2 (answer_calls _ x m _)), Law.nest, masks_pass x m]
    refine le_trans ?_ (congrArg (mean · F') (Tool.fixed_forward g x _ (·, ()) _)).ge
    exact le_trans (mean_mono _ fun r _ => u _ _ _ rfl) (Eq.ge (mean_map ..))
  · subst e
    rw [fixed_spot g (quiet ..), ← Tool.fixed_second]; rfl
theorem masks_profile : (ownMasks E).Profile Call.isOra Call.isOra (max · 1) := fun x s hx => by
  by_cases m : x.isMask
  · rcases x with ((((_ | ⟨τ, j, sd⟩) | _) | _) | _) | _ | _ | _ | _ <;> try cases m
    exact ⟨call (Sum.inr (τ, j, sd)), rfl, fun _ => weigh_side _ (le_max_right ..)⟩
  · exact ⟨call (Sum.inl x), masks_pass x m s, fun _ => weigh_below hx (le_max_left ..)⟩
/-- A message goes below, and nothing else is called. -/
theorem masks_steps {c w} (h : ∀ x : Call, ¬ x.isOra → (c (.inl x)).toNat ≤ w) :
    (ownMasks E).Steps Call.isOra c (fun _ => True) w :=
  ⟨fun _ => trivial, fun x s hx _ => by
    rcases x with _ | _ | _ | _ | _ <;> first | exact (hx rfl).elim | exact ⟨h _ hx, fun _ => trivial⟩, fun _ _ _ => trivial⟩
/-- Gains and counts of messages pass through the layer. -/
theorem masks_through (B : Caller E) (v : Gains) (M : ℕ) (gains : v.Bounds Call.isOra B) (sends : Sends Call.isOra B M) :
    (v.under (max · 1) 0).Bounds Call.isOra ((ownMasks E).run B) ∧ Sends Call.isOra ((ownMasks E).run B) M := by
  refine ⟨(passes _ _ _ _ _ _ _ _ (ownMasks E) _ _ _ masks_profile).1 ⟨()⟩ B v _ (by
      simpa using (owns _ _ _ _ _ _ _ _ (ownMasks E) _ _ B M sends).1 _ 0 (masks_steps fun x hx => by simp [hx])) gains,
    calls_run (ownMasks E) (c := (!Call.isOra ·)) (fun _ => trivial) (fun x s => ?_) (fun _ _ => trivial) sends⟩
  rcases x with ((((_ | _) | _) | _) | _) | _ | _ | _ | _ <;> exact ⟨le_rfl, fun _ => trivial⟩
/-- The attempts that were opened and have had no test. -/
def untested (e : Cells) : ℕ := {τ | ∃ o ∈ e τ, ¬ o.tested}.ncard
theorem untested_add (e : Cells) (τ y) : untested (update e τ y) ≤ 1 + untested e := by
  refine (Set.ncard_le_ncard (t := insert τ _) (fun k hk => ?_) (Set.toFinite _)).trans ((Set.ncard_insert_le ..).trans_eq (add_comm ..))
  exact or_iff_not_imp_left.2 fun n => by simpa only [Set.mem_ofPred_eq, update_of_ne n] using hk
theorem untested_le {e : Cells} {τ o o'} (a : e τ = some o) (c : o.tested → o'.tested) :
    {k | ∃ u ∈ update e τ (some o') k, ¬ u.tested} ⊆ {k | ∃ u ∈ e k, ¬ u.tested} := fun k ⟨u, hu, n⟩ => by
  by_cases i : k = τ
  · subst i
    rw [update_self] at hu
    cases hu
    exact ⟨o, a, mt c n⟩
  · exact ⟨u, update_of_ne i (some o') e ▸ hu, n⟩
theorem untested_done {e : Cells} {τ o} (a : e τ = some o) (c : ¬ o.tested) (y) :
    untested (update e τ (some ⟨o.A, o.j, o.tk, true, y⟩)) < untested e :=
  Set.ncard_lt_ncard ⟨untested_le a fun _ => rfl, fun k => by simpa using k (show τ ∈ _ from ⟨o, a, c⟩)⟩ (Set.toFinite _)
/-- The layer toTokens asks for a mask only at the one test of an attempt that was opened. -/
theorem tokens_pays (r x s) : Pays (onBelow (onOra isMask)) (fromBelow granted) ((toTokens E r).host x s)
    ((Call.isMask x).toNat + untested s.1) fun y m => false.toNat + untested y.2.1 ≤ m := by
  obtain ⟨e, up⟩ := s
  rcases x with z | x | ⟨x, A, j⟩ | x | ⟨τ, x⟩
  · exact ⟨Nat.le_add_right .., fun _ => (zero_add _).trans_le (Nat.add_sub_cancel_left ..).ge⟩
  · exact ⟨Nat.zero_le _, fun _ => le_rfl⟩
  · refine ⟨Nat.zero_le _, fun r => ?_⟩
    cases r
    · exact le_rfl
    · exact fun _ _ => (zero_add _).trans_le ((untested_add ..).trans (show 1 + untested e ≤ 0 + untested e + 1 by omega))
  · simp only [toTokens]
    split
    · next o a =>
        have l (y) : untested (update e x.τ (some ⟨o.A, o.j, o.tk, o.tested, y⟩)) ≤ untested e :=
          Set.ncard_le_ncard (untested_le a id) (Set.toFinite _)
        split
        · refine ⟨Nat.zero_le _, fun r => ?_⟩
          cases r
          exacts [le_rfl, Nat.add_le_add_left (l _) 0]
        · exact le_rfl
    · exact le_rfl
  · simp only [toTokens]
    split
    swap; · exact le_rfl
    next o a =>
      by_cases c : o.tested
      · rw [if_pos c]; exact le_rfl
      have l := untested_done a c
      rw [if_neg c]
      split
      · exact Nat.add_le_add_left (l _).le 0
      rcases o.y with _ | y
      · exact Nat.add_le_add_left (l _).le 0
      have l' := l (some y)
      have u : false.toNat + untested (update e τ (some ⟨o.A, o.j, o.tk, true, some y⟩)) ≤ 0 + untested e - 1 + 0 := by
        rw [Bool.toNat_false]; omega
      refine ⟨show 1 ≤ 0 + untested e by omega, fun m => ?_⟩
      rw [Pays]
      split <;> exact u
/-- Only the layer toTokens asks for masks, once at most for each opening that was granted. -/
theorem masks_few (r) (B : Caller E) : Paid (fresh E r ((ownMasks E).run B)) := by
  have a := calls_run (ownMasks E) (mark := fun _ => false) (c := Call.isMask) (fun _ => trivial) (fun x s => by
    rcases x with ((((_ | _) | _) | _) | _) | _ | _ | _ | _ <;> exact ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => trivial)
    fun i => (Prog.Calls.none (B i) 0).law
  have b := pays_run (toTokens E r) (g := fun _ _ => false) (fun s => untested s.1) (c := 0)
    (fun _ => by simp [toTokens, untested, Pays, pure]) (tokens_pays r) (fun _ _ => trivial)
    fun i => pays_of (a i) (leaves_true _) le_rfl fun _ _ _ _ => trivial
  have c := pays_run (toCore E) (o' := onOra (onBelow isHide)) (g' := granted) (fun _ => 0) (c := 0) (fun _ _ _ => le_rfl)
    (fun x s => ?_) (fun _ _ => trivial) b
  · refine pays_run toInner (fun _ => 0) (fun _ => le_rfl) (fun x s => ?_) (fun _ _ => trivial) c
    rcases x with (z | z) | x | u | u
    · exact ⟨le_rfl, fun _ => Nat.zero_le _⟩
    · refine pays_of (k := 0) (Law.calls_map.2 ?_) (leaves_true _) le_rfl fun _ _ _ _ => Nat.zero_le _
      unfold Marks.read
      cases s z; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    · refine ⟨le_rfl, fun | none => le_rfl | some _ => ?_⟩
      exact pays_of (Law.calls_map.2 (calls_rewrite (d := 0) (Law.calls_map.2 (calls_sample _)) x s)) (leaves_true _) le_rfl
        fun _ _ _ _ => Nat.zero_le _
    · exact ⟨le_rfl, fun _ => Nat.le_add_left ..⟩
    · exact ⟨le_rfl, fun _ => le_rfl⟩
  rcases x with (z | z) | x | u | u
  · exact ⟨le_rfl, fun _ => Nat.zero_le _⟩
  · refine pays_of (k := 0) (Law.calls_map.2 ?_) (leaves_true _) le_rfl fun _ _ _ _ => Nat.zero_le _
    cases z <;> exact calls_ite trivial ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => le_rfl⟩
  · exact ⟨le_rfl, fun _ => Nat.le_add_left ..⟩
  · exact ⟨le_rfl, fun _ => le_rfl⟩
end Graupel.Proof.Sign.Tokens
