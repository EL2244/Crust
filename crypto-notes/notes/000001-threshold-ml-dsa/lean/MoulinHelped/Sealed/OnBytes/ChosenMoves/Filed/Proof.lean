import MoulinHelped.Sealed.OnBytes.ChosenMoves.Filed.Statement
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Vetted.Proof
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Tables.Whole
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Tables.Veils
/-! # A false file is a forgery or a collision -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Filed
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type} {K : MoulinHelped.Kem} {pk : Party G → Bytes}

/-! ## The calls on hashes of reports and of committees -/
def watched (z : Octet G) : Bool := decide (∃ w ∈ ["holds", "cohort"], ∃ r, Brief [r] ∧ z = .inr (.inl (hashIn w [r])))
abbrev Other (z : Octet G) : Prop := watched z = false
set_option exponentiation.threshold 2100 in
theorem holds_inj {w : String} (m : w ∈ ["holds", "cohort"]) {r : Bytes} {l : List Bytes} (h : Brief [r]) (e : encode [label w, r] = encode l) : [label w, r] = l :=
  Byte.encode_inj _ _ (encode_short (by simp) fun p u => (List.mem_cons.1 u).elim (fun u => u ▸ (by decide +kernel : ∀ w ∈ ["holds", "cohort"], (label w).length < 2 ^ 64) w m) (h.2 p)) e
theorem not_holds {word : String} {l} (n : ∀ w ∈ ["holds", "cohort"], label w ≠ label word) : watched (.inr (.inl (hashIn word l)) : Octet G) = false :=
  decide_eq_false fun ⟨w, m, _, b, u⟩ => n w m (List.cons.inj (holds_inj m b (Fun.hash.inj (Sum.inl.inj (Sum.inr.inj u))).symm)).1
theorem no_hash {f : Fun} (n : ∀ y, f ≠ .hash y) : watched (.inr (.inl f) : Octet G) = false := decide_eq_false fun ⟨_, _, _, _, u⟩ => n _ (Sum.inl.inj (Sum.inr.inj u))
theorem other_left (z) : Other (.inl z : Octet G) := decide_eq_false nofun
theorem other_spare (z) : Other (.inr (.inr z) : Octet G) := decide_eq_false nofun
theorem other_fn {f} (h : watched (.inr (.inl f) : Octet G) = false) : Runs (Other) Any (fn (G := G) f) := ⟨h, fun _ => trivial⟩
theorem other_drawn {o : Option Fun} (h : ∀ f ∈ o, watched (.inr (.inl f) : Octet G) = false) (b) : Runs (Other) Any (drawnAt (G := G) o b) := by
  cases o
  exacts [trivial, (other_fn (h _ rfl)).map _]
theorem input_other {x : Spot G} {f} (e : input pk x = some f) : watched (.inr (.inl f) : Octet G) = false := by
  have m {A} {o : Option A} {g : A → Fun} (e : o.map g = some f) (n : ∀ a y, g a ≠ .hash y) : watched (.inr (.inl f) : Octet G) = false := by
    obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact no_hash (n a)
  rcases x with (_ | _ | _ | _ | _ | _ | _) | ⟨_, _ | ⟨_, _, _ | _⟩ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals simp only [input] at e
  all_goals first
    | cases e | exact m e fun _ _ => nofun
    | (split_ifs at e <;> first | cases e | exact m e fun _ _ => nofun)
  all_goals first | exact not_holds (by decide +kernel) | exact no_hash nofun
theorem other_oracle (z : Oracle G) (top) (unlisted : ∀ y ρ, z = .inr (.cohort y ρ) → ¬ Lists pk y ρ) :
    Runs (Other) Any (oracle pk top z) := by
  have spare (y) : Runs (Other) Any (.ask (.inr (.inr y)) .ret : Octets G _) := ⟨other_spare _, fun _ => trivial⟩
  rcases z with (z | x) | x
  · exact ⟨other_left _, fun _ => trivial⟩
  · have one (x : Spot G) : Runs (Other) Any ((input pk x).elim (.ask (.inr (.inr (.inl x))) .ret) fun f => (fun y => cutSpot x (bytesOf f y)) <$> fn f : Octets G x.Ans) := by
      cases e : input pk x
      exacts [spare _, (other_fn (input_other e)).map _]
    replace one := one x
    cases x
    case streams rk n =>
      have s (u b) : ∀ f ∈ streamIn rk n u b, watched (.inr (.inl f) : Octet G) = false := fun f e => by
        unfold streamIn at e; split at e
        · split_ifs at e
          · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact no_hash nofun
          · cases e
        · cases e
      refine ⟨other_spare _, fun _ => (runs_mapM _ fun u => ?_).then fun _ => trivial⟩
      rw [seq_eq_bind_map]
      exact ((other_drawn (s u _) _).map _).then fun _ => (other_drawn (s u _) _).map _
    case keyed k u =>
      cases u
      case pad rid n =>
        have s (b) : ∀ f ∈ padIn k rid n b, watched (.inr (.inl f) : Octet G) = false := fun f e => by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact no_hash nofun
        exact ⟨other_spare _, fun _ => (other_drawn (s _) _).then fun _ => (other_drawn (s _) _).then fun _ => trivial⟩
      all_goals exact one
    case dither => exact Runs.ite (runs_each fun _ => other_fn (no_hash nofun)) (spare _)
    all_goals exact one
  · have one (x : More G) (h : ∀ f ∈ further pk top x, watched (.inr (.inl f) : Octet G) = false) : Runs (Other) Any
        ((further pk top x).elim (.ask (.inr (.inr (.inr x))) .ret) fun f => (fun y => cutMore x (bytesOf f y)) <$> fn f : Octets G x.Ans) := by
      cases e : further pk top x
      exacts [spare _, (other_fn (h _ e)).map _]
    replace one := one x
    cases x
    case wide k => exact runs_each (f := fun j => fn (wideIn k j)) fun _ => other_fn (no_hash fun _ e => by cases e)
    case cohort y ρ => exact one fun f e => by simp only [further, Option.mem_def, if_neg (unlisted y ρ rfl)] at e; cases e
    case context => exact one fun f e => by simp only [further, Option.mem_def] at e; split_ifs at e <;> cases e; exact not_holds (by decide +kernel)
    all_goals
      refine one fun f e => ?_
      simp only [further, Option.mem_def] at e
      first | (cases e; exact no_hash nofun) | (split_ifs at e <;> cases e <;> exact no_hash nofun)
theorem serve_one (z l) : Law.Calls watched (serve (G := G) pk z l) (readsTask z).toNat := by
  have plain (z top) (n : ∀ y ρ, z = .inr (.cohort y ρ) → ¬ Lists pk y ρ) (k) : Law.Calls watched ((·, l) <$> oracle (G := G) pk top z) k :=
    Law.calls_mono ((other_oracle z top n).map _).calls (Nat.zero_le _)
  rcases z with z | _ | _ | _ | _ | ⟨parts, ρ, ρ'⟩ | ⟨y, ρ⟩
  iterate 5 exact plain _ _ (fun _ _ e => by cases e) _
  · exact calls_ite ⟨Bool.toNat_le _, fun _ => trivial⟩ (plain (.inr (.context parts ρ ρ')) _ (fun _ _ e => by cases e) _)
  · rw [serve]; split_ifs with u
    exacts [⟨Bool.toNat_le _, fun _ => trivial⟩, plain (.inr (.cohort y ρ)) _ (fun _ _ e => by cases e; exact u) _]
theorem all_calls {Z : Type} {V : Z → Type} {c : Z → Bool} {p : Prog Z V β} {n} (h : Law.Calls (fun _ => true) p n) : Law.Calls c p n := by
  induction p generalizing n with
  | ret => trivial
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact ⟨(Bool.toNat_le _).trans h.1, fun r => Law.calls_mono (ih r (h.2 r)) (Nat.sub_le_sub_left (Bool.toNat_le _) _)⟩
theorem linked_calls {c : Octet G → Bool} (bad i) (p : Octets G β) : ∀ n z, Law.Calls c p n → Law.Calls c ((onOracles p).serve ((onBytes K G).link bad i) z) n := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw q k ih => exact fun n z u b m => ih b n z (u b m)
  | ask x k ih => exact fun n z u => ⟨u.1, fun r => ih r _ z (u.2 r)⟩
theorem answer_seven (R : Model (onBytes K G)) (x) (h : ¬ Threshold.Move.isOracle x) (c) : Law.Calls watched (R.answer x c) 7 := by
  cases x with
  | oracle => exact (h rfl).elim
  | corrupt => trivial
  | ideal => exact calls_ite trivial trivial
  | step i run x =>
    refine calls_ite (fun _ _ => ?_) trivial
    show Law.Calls watched (((onBytes K G).step i run x () (c.state i)).serve ((onBytes K G).link c.log.Corrupt i) c.shared >>= _) 7
    refine calls_le (n := 7) (m := 0) (linked_calls _ _ _ 7 _ ?_) (fun ⟨⟨_, _⟩, _⟩ => trivial) le_rfl
    refine calls_le (n := 5) (m := 2) ?_ (fun o => Law.calls_map.2 (serve_counts serve_one _ _ _ (acting_tasks (wire K G) i (c.state i).1 o))) le_rfl
    cases x
    exacts [trivial, Law.calls_map.2 (all_calls (order_calls ..))]
theorem lower_calls {Z : Type} {V : Z → Type} {c : Z → Bool} {p : Prog Z V β} {n} (h : Law.Calls c p n) : Law.Calls (onSide c) (lower p) n := by
  induction p generalizing n with
  | ret => trivial
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
def markOf : (z : Octet G) → Octet.Ans G z → Dig | .inr (.inl (.hash _)), y => y | _, _ => 0

/-! ## The split -/
theorem adv_on (R : Model (onBytes K G)) (win : Goal (onBytes K G) α) (A) : R.adv (.random (Octet.law G)) G.corrupt win A =
    (Game.on (Octet.law G) (begun (onBytes K G) G.corrupt <$> (onBytes K G).setup) R.answer fun a g => (fun b => decide b) <$> win a g).chance A := by
  rw [Model.adv, Env.Pr, Env.law_random, game_play, chance_on, ← lazy_decide]
  simp only [Hop.play, _root_.map_bind]
theorem adv_claiming (R : Model (onBytes K G)) (win : Goal (onBytes K G) Claim) (A) : R.adv (.random (Octet.law G)) G.corrupt win (claiming A) =
    (Game.on (Octet.law G) (begun (onBytes K G) G.corrupt <$> (onBytes K G).setup) R.answer fun a g => (fun b => decide b) <$> win (Filing.claim a) g).chance A := by
  rw [adv_on, chance_on, chance_on]
  simp only [Hop.play, claiming, MoulinHelped.Threshold.serve_map', bind_map_left]
theorem ended_on {I Q Z σ : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool)
    (watch : Z → Bool) (pts : α → σ → List Z) (fin : Bool → Hop.Seen V → Prop) : (Game.on ν f h l).ending watch pts fin =
      Game.on ν f h fun a s => l a s >>= fun b => (fun r => decide (fin b r)) <$> reads ((pts a s).filter watch) := by
  simp only [Game.ending, Game.on, lower, Hop.via_bind, Hop.via_map]; rfl
theorem fixed_at {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (z) (k : V z → Prog Z V β) : fixed g (.ask z k) = fixed g (k (g z)) := rfl
theorem fixed_reads {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (l : List Z) : fixed g (reads l) = .pure (l.map fun z => ⟨z, g z⟩) := by
  induction l with
  | nil => rfl
  | cons z l ih => rw [reads, fixed_at, fixed_map, ih, PMF.pure_map]; rfl
theorem map_le (p : PMF β) {f f' : β → Bool} (h : ∀ b, f b → f' b) : p.map f true ≤ p.map f' true := by
  rw [PMF.map_apply, PMF.map_apply]
  refine ENNReal.tsum_le_tsum fun b => ?_
  split_ifs with u v
  exacts [le_rfl, (v (h b u.symm).symm).elim, zero_le, le_rfl]
theorem honest_in (ok : G.Ok) {ρ} (pos : 0 < G.threshold ρ) {S : Finset (Party G)} (hS : S ⊆ G.members ρ) (hT : G.threshold ρ ≤ #S) : ∃ j, j ∈ S \ G.corrupt := by
  have a := (ok.2 ρ).2.1
  have b := card_le_card (inter_subset_inter_right (u := G.corrupt) hS)
  have c := card_sdiff_add_card_inter S G.corrupt
  have d := card_le_card hS
  obtain e | ⟨⟨-, e⟩, -⟩ := (ok.2 ρ).2.2
  · rw [e, card_empty] at d; omega
  exact card_pos.1 (by omega)
theorem split (R : Model (onBytes K G)) (P cap) (extra : Config (onBytes K G) → Prop) {v : Gains} {M A}
    (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M) :
    R.adv (.random (Octet.law G)) G.corrupt (fun a g => (· ∨ extra g) <$> falseFile P cap a g) A ≤ R.adv (.random (Octet.law G)) G.corrupt (fun f g => let w := (RealKem.plain (asRead g)).log
      (· ∨ extra g) <$> ((fun b => b ∧ Stored w f.1 ∧ ¬ Excused w f.1 f.2.1 ∧ Budget w ∧ cap w) <$> (onBytes K G).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2)) (claiming A) +
      v.collide 1 (7 * M + 8) (1 / 2 ^ 512) := by
  have := countable_octet (G := G)
  rw [adv_on, adv_claiming]
  let Γ := Game.on (Octet.law G) (begun (onBytes K G) G.corrupt <$> (onBytes K G).setup) R.answer fun a g => (fun b => decide b) <$> ((· ∨ extra g) <$> falseFile P cap a g)
  let pts (a : Filing) (_ : Config (onBytes K G)) : List (Octet G) := [.inr (.inl (hashIn "holds" [a.report])), .inr (.inl (hashIn "holds" [a.other])),
    .inr (.inl (hashIn "cohort" [a.about])), .inr (.inl (hashIn "cohort" [a.about']))]
  have pr : Γ.Profile Threshold.Move.isOracle (fun _ => false) fun _ => 1 := fun x s u => by
    cases x with
    | oracle z => exact ⟨.ask (.inr z) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    | _ => cases u
  have ver (g : Config (onBytes K G)) (k m σ) : Runs Other Any ((onBytes K G).verify g.log.pub k m σ) := ⟨other_left _, fun _ => ⟨other_left _, fun _ => ⟨other_left _, fun _ => ⟨other_left _, fun _ => ⟨other_left _, fun _ => trivial⟩⟩⟩⟩⟩
  have rd (l : List (Octet G)) : Law.Calls watched (reads (V := Octet.Ans G) l) l.length := by
    induction l with
    | nil => trivial
    | cons z l ih => exact ⟨(Bool.toNat_le _).trans (by simp), fun _ => Law.calls_map.2 (Law.calls_mono ih (by have := Bool.toNat_le (watched z); simp; omega))⟩
  have own : (Γ.ending watched pts fun _ l => ¬ Hop.Apart markOf l).Own Threshold.Move.isOracle (onSide watched) A (7 * M + 8) :=
    (tools.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).2.1 (fun _ m => 7 * m + 8) _ ⟨fun _ => Law.spends_of_calls (k := 0) (lower_calls fun _ _ _ _ _ _ => trivial) (by omega) fun _ _ l => by omega,
      fun x s m u => Law.spends_of_calls (k := 7) (lower_calls (answer_seven R x u s)) (by omega) fun _ _ l => by omega,
      fun a s m => calls_le (n := 4) (m := 4) (lower_calls (Law.calls_map.2 (Law.calls_map.2 (calls_le (n := 1) (m := 3) ⟨Bool.toNat_le _, fun _ => trivial⟩ (fun _ => calls_le (n := 1) (m := 2)
        ⟨Bool.toNat_le _, fun _ => trivial⟩ (fun _ => calls_le (n := 1) (m := 1) ⟨Bool.toNat_le _, fun _ => trivial⟩ (fun _ => calls_le (n := 1) (m := 0) ⟨Bool.toNat_le _, fun _ => trivial⟩
          (fun _ => Runs.calls (U := Any) ((ver s _ _ _).then fun _ => by trivial)) le_rfl) le_rfl) le_rfl) le_rfl))))
        (fun _ => Law.calls_map.2 (lower_calls (Law.calls_mono (rd _) (List.length_filter_le ..)))) (by omega)⟩
  have sp : Spread Γ watched markOf (1 / 2 ^ 512) := fun z z' y' w _ _ => by
    obtain ⟨_, -, r, -, rfl⟩ := of_decide_eq_true w
    show (unif Dig).toOuterMeasure {y | y = markOf z' y'} ≤ _
    rw [Set.setOf_eq_eq_singleton, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
      show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine ((((tools.collides _ _ _ _ Γ Threshold.Move.isOracle watched A).2 v 1 (7 * M + 8) pr hv).1 _ markOf _ (by positivity) sp).2 pts own).2.trans (add_le_add ?_ le_rfl)
  refine (congrArg (Game.chance · A) (ended_on ..)).trans_le ?_
  refine on_le _ (fun _ s t => s = t) (fun g F F' h => avg_le_avg fun r _ => h _ _ _ rfl) (fun g x s t F F' e h => e ▸ avg_le_avg fun r _ => h _ _ _ rfl) (fun g a s t e => ?_) A
  subst e
  let V := (onBytes K G).verify s.log.pub (a.key.rho, high a.key.t) a.claim.2.1 a.sig
  let w := (RealKem.plain (asRead s)).log
  let u : Dig := g (.inr (.inl (hashIn "holds" [a.report]))); let u' : Dig := g (.inr (.inl (hashIn "holds" [a.other])))
  let c : Dig := g (.inr (.inl (hashIn "cohort" [a.about]))); let c' : Dig := g (.inr (.inl (hashIn "cohort" [a.about'])))
  have e : fixed g (falseFile P cap a s) = (fixed g V).map fun b => b ∧ (u = a.mark ∧ cohortIn a.report = List.ofFn c) ∧ Brief [a.report, a.other, a.about, a.about'] ∧ Stored w a.key ∧ ¬ P s a.about a.report ∧
      (Excused w a.key a.claim.2.1 → P s a.about' a.other ∧ u' = a.mark ∧ cohortIn a.other = List.ofFn c') ∧ Budget w ∧ cap w :=
    (fixed_at ..).trans ((fixed_at ..).trans ((fixed_at ..).trans ((fixed_at ..).trans (fixed_map g _ V))))
  simp only [fixed_bind, fixed_map, fixed_reads, e, PMF.pure_map, PMF.map_comp]
  refine le_of_eq_of_le (congrFun (congrArg _ ((PMF.bind_pure_comp ..).trans (PMF.map_comp ..))) true) (map_le (fixed g V) fun b h => @decide_eq_true _ (_) ?_)
  obtain ⟨h, ap⟩ := @of_decide_eq_true _ (_) h
  obtain ⟨vb, ⟨e₁, d₁⟩, br, st, no, rule, bu, ca⟩ | x := @of_decide_eq_true _ (_) h
  swap; · exact .inr x
  refine .inl ?_
  refine ⟨vb, st, fun ex => ?_, bu, ca⟩
  obtain ⟨yes, e₂, d₂⟩ := rule ex
  have b (r) (m : r ∈ [a.report, a.other, a.about, a.about']) : Brief [r] := ⟨by simp, fun p u => br.2 p (List.mem_singleton.1 u ▸ m)⟩
  have m (y) (i : y ∈ ["holds", "cohort"]) (r) (b : Brief [r]) (u : .inr (.inl (hashIn y [r])) ∈ pts a s) := List.mem_map_of_mem (f := fun z => (⟨z, g z⟩ : (z : Octet G) × Octet.Ans G z))
    ((List.mem_filter (p := watched) (x := .inr (.inl (hashIn y [r])))).2 ⟨u, decide_eq_true ⟨y, i, r, b, rfl⟩⟩)
  have same := ap _ (m _ (.head _) _ (b _ (.head _)) (.head _)) _ (m _ (.head _) _ (b _ (.tail _ (.head _))) (.tail _ (.head _))) (e₁.trans e₂.symm)
  obtain ⟨-, x⟩ := List.cons.inj (holds_inj (.head _) (b _ (.head _)) (Fun.hash.inj (Sum.inl.inj (Sum.inr.inj same))))
  have r₁ : a.report = a.other := (List.cons.inj x).1
  have same' := ap _ (m _ (.tail _ (.head _)) _ (b _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.head _)))) _
    (m _ (.tail _ (.head _)) _ (b _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.head _))))) (List.ofFn_injective (d₁.symm.trans (r₁ ▸ d₂)))
  obtain ⟨-, x'⟩ := List.cons.inj (holds_inj (.tail _ (.head _)) (b _ (.tail _ (.tail _ (.head _)))) (Fun.hash.inj (Sum.inl.inj (Sum.inr.inj same'))))
  exact no (by rw [r₁, (List.cons.inj x').1]; exact yes)
theorem adv_mono (R : Model (onBytes K G)) (win win' : Goal (onBytes K G) α)
    (h : ∀ g a c, fixed g ((fun b => decide b) <$> win a c) true ≤ fixed g ((fun b => decide b) <$> win' a c) true) (A) :
    R.adv (.random (Octet.law G)) G.corrupt win A ≤ R.adv (.random (Octet.law G)) G.corrupt win' A := by
  have := countable_octet (G := G)
  rw [adv_on, adv_on]
  exact on_le _ (fun _ s t => s = t) (fun g F F' h => avg_le_avg fun r _ => h _ _ _ rfl) (fun g x s t F F' e h => e ▸ avg_le_avg fun r _ => h _ _ _ rfl) (fun g a s t e => e ▸ h g a s) A
theorem adv_map (R : Model (onBytes K G)) (win : Goal (onBytes K G) α) (f f' : Config (onBytes K G) → Prop → Prop) (h : ∀ c b, f c b → f' c b) (A) :
    R.adv (.random (Octet.law G)) G.corrupt (fun a g => f g <$> win a g) A ≤ R.adv (.random (Octet.law G)) G.corrupt (fun a g => f' g <$> win a g) A :=
  adv_mono R _ _ (fun g a c => by
    rw [fixed_map, fixed_map, fixed_map, fixed_map, PMF.map_comp, PMF.map_comp]
    exact map_le _ fun b u => @decide_eq_true _ (_) (h c b (@of_decide_eq_true _ (_) u))) A
theorem le_parts (R : Model (onBytes K G)) (win : Goal (onBytes K G) α) (A) : R.adv (.random (Octet.law G)) G.corrupt win A ≤ R.adv (.random (Octet.law G)) G.corrupt (orParts win) A :=
  le_of_eq_of_le (congrArg (R.adv _ _ · A) (funext₂ fun a g => (LawfulFunctor.id_map (win a g)).symm)) (adv_map R win (fun _ => id) _ (fun _ _ => .inl) A)
theorem binds : Binds := fun G K P v M A hv hM => by
  have e (cap : Log (layered (wire K G)) → Prop) (f : Claim) (g : Config (onBytes K G)) (w : Log (layered (wire K G))) :
      ((fun b => b ∧ Stored w f.1 ∧ ¬ Excused w f.1 f.2.1 ∧ Budget w ∧ cap w) <$> (onBytes K G).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) =
        (do pure ((← (layered (wire K G)).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) ∧ Stored w f.1 ∧ ¬ Excused w f.1 f.2.1 ∧ Budget w ∧ cap w) :
          Prog (Oracle G) (Oracle.Ans G) Prop).via (oracle (fun _ => []) fun _ => []) := (Hop.via_map ..).symm
  exact ⟨(split _ P Capped (fun g => RealKem.Twice K (wire K G) (asRead g) ∨ Split g) hv hM).trans_eq (by rfl),
    (split _ P Caps (fun g => RealKem.Twice K (wire K G) (asRead g) ∨ Split g) hv hM).trans_eq (by rfl)⟩
variable (K G) in
def giving : Common.Layer (Start K G) (Threshold.Move.Reply (S := onBytes K G)) Filing (Start K G) (Threshold.Move.Reply (S := onBytes K G)) Claim where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  first x := pure (x, ())
  host x s := .ask (.inl x) fun y => .ret (y, s)
  last a _ := pure a.claim
theorem giving_run (A : Threshold.Adversary (onBytes K G) Filing) : (giving G K).run A = claiming A := funext fun i => by
  refine Eq.trans ?_ (show Hop.play (pure (i, ())) (fun x s => (.ask x fun y => .ret (y, s) : Prog _ Threshold.Move.Reply _)) (fun a _ => pure (Filing.claim a)) A = _ from ?_)
  · rw [← aside_alone (giving G K).ν (Hop.play ..), alone, via_play]; rfl
  · show (A i).serve _ () >>= _ = Filing.claim <$> A i
    induction A i with
    | ret => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem keeps : Keeps := fun G K A n M S v => by
  refine ⟨fun h i => Law.calls_map.2 (h i), fun p => ⟨⟨fun i => Law.calls_map.2 (p.1 i), fun i => Law.calls_map.2 (p.2 i)⟩, ?_⟩⟩
  have pr : (giving G K).Profile Threshold.Move.isOracle Threshold.Move.isOracle id := fun x s u => ⟨.ask (.inl x) .ret, rfl, fun k => ⟨u, le_rfl, fun _ => trivial⟩⟩
  have own : (giving G K).Own Threshold.Move.isOracle (onBelow Threshold.Move.isOracle) A 0 :=
    (owns _ _ _ _ _ _ _ _ _ _ _ A M p.1).2.1 (fun _ _ => 0) _ ⟨fun _ => le_rfl, fun x s m u => ⟨(congrArg Bool.toNat (Bool.eq_false_iff.2 u)).le, fun _ => Nat.zero_le _⟩, fun _ _ _ => trivial⟩
  have e : v.under id 0 = v := by cases v; simp [Gains.under]
  rw [← giving_run]
  exact ⟨fun hv => e ▸ (tools.passes _ _ _ _ _ _ _ _ (giving G K) _ _ _ pr).1 ⟨()⟩ A v _ own hv, fun hb => e ▸ Hop.back.1 _ _ _ _ _ _ _ _ (giving G K) _ _ _ A v _ pr ⟨()⟩ own hb⟩
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Filed
