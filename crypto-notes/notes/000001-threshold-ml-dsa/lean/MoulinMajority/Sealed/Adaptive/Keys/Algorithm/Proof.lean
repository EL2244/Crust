import MoulinMajority.Sealed.Adaptive.Keys.Algorithm.Statement
import MoulinMajority.Sealed.Adaptive.Keys.Proof.CountsGains
import MoulinMajority.Sealed.Adaptive.Algorithm.Proof
import MoulinMajority.Sealed.Adaptive.Late.LightMain
/-! # The shape of the reduction for key runs with falls -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Shape
open Classical Finset Function Common Common.Threshold Common.Hop Shared.Games Moulin.Proof MoulinMajority.Reduction
open MoulinMajority.Adaptive.Late
open MoulinMajority.Adaptive.Sealed.Shape (owe_of saves_wrap pay_serve point_kind cell_kind flat_cell low_of)
open MoulinMajority.Sealed.Shape (circuit_of nma_tables)
open MoulinMajority.KeyOnly (kinds_comp none_kind flat_ora ans_kind leads_for leads_low made_solver passes_one passes_core passes_sis coreFor solverFor solver forger_eq)
open Moulin.Proof.Chain (Written)
variable {G : Setup} {α β I' T : Type} {W : Gear G} {pick : Pick G α}

/-! ## One program -/
abbrev Table (G : Setup) := (z : Cell G ⊕ Extra G) → Option (Two Cell.Ans Extra.Ans z)
/-- The table of all private oracles, from the kept streams and the table of the uniform ones. -/
def merged (l : Widened G) (t : Table G) : Table G | .inr (.given i u th w) => l.lookup (i, u, th, w) | z => t z
def Plainly (z : Cell G ⊕ Extra G) : Prop := ∀ c, z = .inr c → Even c
theorem merged_plain {z} (n : Plainly z) (l) (t : Table G) : merged l t z = t z := by
  rcases z with _ | c
  exacts [rfl, by cases c <;> first | rfl | exact (n _ rfl).elim]
theorem keeping_plain {y : Act G ⊕ Cell G ⊕ Extra G} (n : ∀ c, y = .inr (.inr c) → Even c) (l) : keeping y l = .ask y fun r => .ret (r, l) := by
  rcases y with _ | _ | c
  exacts [rfl, rfl, by cases c <;> first | rfl | exact (n _ rfl).elim]
theorem law_plain {z : Cell G ⊕ Extra G} (n : Plainly z) : laws Cell.law Extra.even z = laws Cell.law Extra.law z := by
  rcases z with _ | c
  exacts [rfl, by cases c <;> first | rfl | exact (n _ rfl).elim]
theorem given_or (z : Cell G ⊕ Extra G) : Plainly z ∨ ∃ i u th w, z = .inr (.given i u th w) := by
  rcases z with _ | c
  exacts [.inl nofun, by cases c <;> first | exact .inr ⟨_, _, _, _, rfl⟩ | exact .inl fun _ e => by cases e; trivial]
theorem merged_update [DecidableEq (Cell G ⊕ Extra G)] {z} (n : Plainly z) (l) (t : Table G) (v) : update (merged l t) z (some v) = merged l (update t z (some v)) := funext fun z' => by
  by_cases e : z' = z
  · subst e; rw [update_self, merged_plain n, update_self]
  rw [update_of_ne e]
  obtain n' | ⟨_, _, _, _, rfl⟩ := given_or z'
  exacts [by rw [merged_plain n', merged_plain n', update_of_ne e], rfl]
theorem merged_new [DecidableEq (Cell G ⊕ Extra G)] (i u th w l) (t : Table G) (v) : update (merged l t) (.inr (.given i u th w)) (some v) = merged (((i, u, th, w), v) :: l) t := funext fun z' => by
  by_cases e : z' = .inr (.given i u th w)
  · subst e; rw [update_self]; simp [merged]
  rw [update_of_ne e]
  obtain n' | ⟨_, _, _, _, rfl⟩ := given_or z'
  · rw [merged_plain n', merged_plain n']
  · simp only [merged]
    rw [List.lookup_cons, beq_false_of_ne fun v => e (by cases v; rfl)]
theorem kept_same (p : Beneath G β) : ∀ l t, Prod.fst <$> p.serve (Common.keeps (laws Cell.law Extra.law)) (merged l t) =
    (·.1.1) <$> (p.serve keeping l).serve (Common.keeps (laws Cell.law Extra.even)) t := by
  induction p with
  | ret => exact fun _ _ => rfl
  | draw q k ih => exact fun l t => congrArg (Prog.draw q) (funext fun b => ih b l t)
  | ask y k ih =>
    intro l t
    rcases y with x | z
    · exact congrArg (Prog.ask x) (funext fun r => ih r l t)
    obtain n | ⟨i, u, th, w, rfl⟩ := given_or z
    · rw [Prog.serve, Prog.serve, keeping_plain fun c e => n c (Sum.inr.inj e)]
      show _ <$> Prog.bind (Common.keeps _ _ _) _ = _ <$> Prog.bind (Common.keeps _ (.inr z) t) _
      simp only [Common.keeps, merged_plain n, law_plain n]
      cases t z with
      | some v => exact ih v l t
      | none => exact congrArg (Prog.draw _) (funext fun v => (congrArg (fun t => Prod.fst <$> (k v).serve _ t) (@merged_update G (fun a b => propDecidable (a = b)) z n l t v)).trans (ih v l _))
    · rw [Prog.serve, Prog.serve]
      simp only [Common.keeps, keeping, merged]
      cases l.lookup (i, u, th, w) with
      | some v => exact ih v l t
      | none => exact congrArg (Prog.draw _) (funext fun v => (congrArg (fun t => Prod.fst <$> (k v).serve _ t) (@merged_new G (fun a b => propDecidable (a = b)) i u th w l t v)).trans (ih v _ t))
theorem serve_within {Q Q' Q'' σ τ γ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (h' : (y : Q') → τ → Prog Q'' R'' (R' y × τ)) (p : Prog Q R γ) (s : σ) (t : τ) :
    p.serve (fun x (s : σ × τ) => (fun r => (r.1.1, r.1.2, r.2)) <$> (h x s.1).serve h' s.2) (s, t) = (fun r => (r.1.1, r.1.2, r.2)) <$> (p.serve h s).serve h' t := by
  induction p generalizing s t with
  | ret => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s t)
  | ask x k ih =>
    show (_ <$> _) >>= _ = _ <$> Prog.serve h' (h x s >>= _) t
    rw [serve_then, bind_map_left, _root_.map_bind]
    exact bind_congr fun r => ih r.1.1 r.1.2 r.2
theorem play_within {I Q Q' Q'' σ τ γ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (first : Prog Q' R' (I × σ)) (host : (x : Q) → σ → Prog Q' R' (R x × σ))
    (last : α → σ → Prog Q' R' γ) (A) (h : (y : Q') → τ → Prog Q'' R'' (R' y × τ)) (t : τ) :
    Hop.play ((fun r => (r.1.1, r.1.2, r.2)) <$> first.serve h t) (fun x (s : σ × τ) => (fun r => (r.1.1, r.1.2, r.2)) <$> (host x s.1).serve h s.2)
      (fun a s => Prod.fst <$> (last a s.1).serve h s.2) A = Prod.fst <$> (Hop.play first host last A).serve h t := by
  simp only [Hop.play, serve_then, bind_map_left, _root_.map_bind, serve_within]
theorem aside_fst {Q Z γ δ : Type} {R : Q → Type} {V : Z → Type} (ν) (p : Prog (Q ⊕ Z) (Two R V) (γ × δ)) :
    aside ν (Prod.fst <$> p) = (·.1.1) <$> p.serve (Common.keeps ν) fun _ => none := by
  rw [aside, map_eq_pure_bind Prod.fst p, serve_then, _root_.map_bind, map_eq_pure_bind]; rfl
theorem even_run (A) : (even W pick).run A = (bare W pick).run A := funext fun i => by
  have e : merged ([] : Widened G) (fun _ => none) = fun _ => none := funext fun z => by
    obtain n | ⟨_, _, _, _, rfl⟩ := given_or z
    exacts [merged_plain n .., rfl]
  have := kept_same (Hop.play ((bare W pick).first i) (bare W pick).host (bare W pick).last A) [] fun _ => none
  rw [e] at this
  exact ((congrArg (aside _) (play_within _ _ _ A keeping [])).trans (aside_fst ..)).trans this.symm
theorem same : SameProgram := fun _ _ _ _ A => by rw [evenly, unlayer, composes, composes, even_run]

/-! ## The routine -/
theorem even_forwards : Forwards (even W pick) Threshold.Move.isOracle Act.isOra := fun x s u => by
  obtain ⟨r, e⟩ | ⟨y, e', v, e⟩ := bare_even (pick := pick) x s.1 u <;> simp only [even] <;> rw [e]
  exacts [.inl ⟨r, rfl⟩, .inr ⟨y, e', v.1, congrArg (fun q => _ <$> Prog.bind q _) (keeping_plain v.2 _)⟩]
abbrev Kept (G : Setup) := (Vault G × List (OnBytes.Capsule G) × List ℕ × List (((Party G × Party G) × Handle G) × Dig) × List ((Dig × Party G × Party G) × Option (Handle G)) ×
  List ((Dig × Party G × Party G) × PairStreams) × List (Dig × (Fin 4 → Stream))) × List ((Label × Mark × Dig × Party G) × Stream) × List (Dig × Party G × Party G × Mark) × Shelf G
/-- A state with the data t. -/
def filled (W : Gear G) (t : Kept G) : (Books W × Dict G) × Shelf G :=
  let c : Chest G := { vault := t.1.1, ring := { seeds := 0, made := t.1.2.1, shown := t.1.2.2.1 }, opened := t.1.2.2.2.1, names := t.1.2.2.2.2.1, flows := t.1.2.2.2.2.2.1, wides := t.1.2.2.2.2.2.2 }
  (({ blank W with chest := c, pads := t.2.1, left := t.2.2.1 }, {}), t.2.2.2)
def dataOf (s : (Books W × Dict G) × Shelf G) : Kept G := let b := s.1.1; let c := b.chest
  ((c.vault, c.ring.made, c.ring.shown, c.opened, c.names, c.flows, c.wides), b.pads, b.left, s.2)
theorem bare_data (s x) (u : Threshold.Move.isOracle x) : Prod.fst <$> (bare W pick).host x (filled W (dataOf s)) = Prod.fst <$> (bare W pick).host x s := by
  let wrap {γ : Type} (b : Books W × Dict G) (p : Deeds G γ) : Beneath G γ := Prod.fst <$> (fun r : (γ × Books W × Dict G) × Shelf G => (r.1.1, r.1.2, r.2)) <$>
    ((fun r : (γ × Books W) × Dict G => (r.1.1, r.1.2, r.2)) <$> ((·, b.1) <$> p).serve (translate false) b.2).serve route s.2
  let P (γ : Type) (p : Deeds G γ) := ∀ b b', wrap b p = wrap b' p
  have h (y : Aid G) (_ : y.Answers) : P _ (aid y) := fun b b' => by
    have e (b) : wrap b (aid y) = Prod.fst <$> route (.inr (.inl y)) s.2 := by
      show _ <$> _ <$> (route (.inr (.inl y)) s.2 >>= fun r => pure ((r.1, b), r.2)) = _
      simp only [_root_.map_bind, map_pure]; exact (map_eq_pure_bind ..).symm
    rw [e, e]
  rcases x with ((z | x) | x) | _ | _ | _ <;> try cases u
  exacts [rfl, ask_leaf s.1.1 P h (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) x _ _, more_leaf s.1.1.chest P (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) x _ _]
theorem even_reads : (even W pick).Reads Threshold.Move.isOracle Act.isOra (fun s => dataOf s.1) (fun t x => Prod.fst <$> (bare W pick).host x (filled W t)) (max · 1) := by
  refine ⟨fun s x u => Eq.trans ?_ (congrArg (_ <$> ·) (bare_data s.1 x u)).symm, fun t x k u => ?_⟩
  · obtain ⟨r, e⟩ | ⟨y, e', v, e⟩ := bare_even (pick := pick) x s.1 u <;> simp only [even] <;> rw [e]
    exacts [rfl, congrArg (fun q => _ <$> Prog.bind q _) (keeping_plain v.2 _)]
  · obtain ⟨r, e⟩ | ⟨y | y, e', v, e⟩ := bare_forwards (W := W) (pick := pick) x (filled W t) u <;> rw [e]
    exacts [trivial, ⟨v, le_max_left .., fun _ => trivial⟩, ⟨le_max_right .., fun _ => trivial⟩]
theorem both_reads (pick : Pick G α) : ∃ ans, (evenly W pick).Reads Threshold.Move.isOracle Act.isOra (fun s => seen s) ans (max · 1) := by
  have r := Made.reads_comp (L := replayer W α) (data := fun _ => ()) (ans := fun _ x => .ask (.inl x) .ret) (c := id)
    ⟨fun s x u => replayer_oracle x s u, fun _ _ _ u => And.intro u ⟨le_rfl, fun _ => trivial⟩⟩ (even_reads (pick := pick))
  refine ⟨_, ?_, fun t => r.weigh ((), t)⟩
  exact r.host
theorem both_forwards (pick : Pick G α) : KeyOnly.Forwards (evenly W pick) Threshold.Move.isOracle Act.isOra :=
  KeyOnly.Forwards.comp (fun x s u => .inr ⟨.inl x, rfl, u, replayer_oracle x s u⟩) even_forwards

/-! ## The counts -/
theorem pay_keeping {w : Act G ⊕ Cell G ⊕ Extra G → ℕ} (y l) : Pay w (keeping y l) (w y) fun _ => True := by
  rcases y with x | z
  · exact .ask (Sum.inl x) _ le_rfl fun _ => trivial
  obtain n | ⟨_, _, _, _, rfl⟩ := given_or z
  · rw [keeping_plain fun c e => n c (Sum.inr.inj e)]; exact .ask (Sum.inr z) _ le_rfl fun _ => trivial
  rw [keeping]
  cases List.lookup _ l
  exacts [fun _ _ => trivial, trivial]
theorem even_saves {w Has v k z} (h : Saves (bare W pick) Threshold.Move.isOracle w Has v k z) : Saves (even W pick) Threshold.Move.isOracle w (fun s => Has s.1) v k z :=
  ⟨fun i => .map _ ((h.first i).passOn pay_keeping (fun _ _ _ => h.up _ _ _) _), fun x s m u i => .map _ ((h.host x s.1 m u i).passOn pay_keeping (fun _ _ _ => h.up _ _ _) _),
    fun a s m i => .map _ ((h.last a s.1 m i).serve pay_keeping _), fun s => h.up s.1⟩
/-- The calls of oracles, below or private, that a call of the books causes. -/
def cost : Call G → ℕ | .inl x => if x.1.isOra then 1 else 4522 | .inr (.inl x) => Sealed.Shape.cost (G := G) (.inr x) | .inr (.inr _) => 1
theorem more_kind (x : More G) : x.Ans ∈ kinds := by cases x <;> simp [kinds, Sealed.kinds]
theorem extra_kind (c : Extra G) : c.Ans ∈ kinds := by
  cases c with
  | base x => exact more_kind x
  | beside _ _ x => exact more_kind x
  | _ => simp [kinds, Sealed.kinds]
theorem flat_more : Flat (More.law (G := G)) := fun x => by cases x <;> exact ⟨_, inferInstance, rfl⟩
theorem flat_extra : Flat (Extra.even (G := G)) := fun c => by
  cases c with
  | base x => exact flat_more x
  | beside _ _ x => exact flat_more x
  | _ => exact ⟨_, inferInstance, rfl⟩
variable {L : Common.Layer Unit (Act.Reply (G := G)) Win I' (fun _ : Bytes => Out) β} {F} {low : L.σ → T × (Bytes → Option Out)}
theorem behind (pick : Pick G α) (hG : G.Fit) {z own} (h : Sealed.Shape.Low L F low z) (l : ∀ N, calls G N + z ≤ own N) : Solves W pick L F low own := by
  obtain ⟨run, ⟨ans, Inv, r, st, ft⟩, u, fw⟩ := h
  obtain ⟨ans', r'⟩ := both_reads (W := W) pick
  have e : (fun A => F ((unlayer W pick).run A)) = ((evenly W pick).comp L).run := funext fun A => by rw [run, composes, same]
  have up {γ : Type} (m : γ ∈ Sealed.kinds) : γ ∈ kinds := List.mem_append_left _ m
  have dues : Dues (G := G) cost (fun _ => True) 1 4522 2 := ⟨fun _ _ v => (if_neg v).le, by
    constructor <;> intros <;> first | exact step_fee _ ‹_› | exact le_rfl | rfl | exact one_le_two | (rename_i y a; cases y <;> first | exact le_rfl | exact a.elim)⟩
  let w : Bytes ⊕ (evenly W pick).Z ⊕ L.Z → ℕ := fun x => (Sum.elim (fun _ => true) (fun _ => true) x).toNat
  have ew : (Sum.elim (fun x => w (.inl x)) fun z => w (.inr (.inr z))) = fun x : Bytes ⊕ L.Z => (Sum.elim (fun _ => true) (fun _ => true) x).toNat :=
    funext fun x => by cases x <;> rfl
  let w' : Act G ⊕ (evenly W pick).Z → ℕ := Sum.elim (fun x => if x.isOra then 1 else 4522) fun _ => 1
  have both := Saves.comp (w := w') (replayer_saves (W := W) (α := α) (j := 1) (k := fee G 1 (3 * 4522) 2) hG (fun _ => le_rfl) fun x v => (if_neg v).le)
    (even_saves (bare_saves (pick := pick) dues hG fun x s => by
      rcases x with x | x | x
      exacts [.ask (Sum.inl x.1) _ le_rfl fun _ => trivial, (pay_serve x s).via fun y => .ask (Sum.inr (Sum.inl y)) id le_rfl fun _ => trivial,
        .ask (Sum.inr (Sum.inr x)) _ le_rfl fun _ => trivial])) fun x s v => by
    obtain ⟨_, e⟩ | ⟨y, _, v, e⟩ := even_forwards (pick := pick) x s v <;> rw [e]
    exacts [.ret rfl, .ask y _ (by rcases y with y | y; exacts [(if_pos v).le, le_rfl]) fun _ => rfl]
  have all := Saves.comp (L := evenly W pick) (L' := L) (w := w) (o' := Act.isOra) (j := 1) (k' := 4522) (v' := 4522) (z' := 4522 + z) (Has' := fun s _ => Inv s) both (by
      rw [ew]
      exact ⟨fun i => owe_of (st.first i), fun x s m v i => (owe_of (st.host x s 0 v i)).up (Nat.le_add_left ..) fun _ _ _ i _ => i,
        fun a s m i => (Pay.ofCalls (k := 1) (st.last a s 0 i) fun _ => (Nat.mul_one _).ge).up (by omega), fun _ _ _ i _ => i⟩) fun x s v => by
    rw [ew]
    obtain ⟨_, e⟩ | ⟨y, _, _, e⟩ := fw x s v <;> rw [e]
    exacts [.ret rfl, .ask y _ (Bool.toNat_le _) fun _ => rfl]
  unfold Keys.Solves; rw [e]
  refine ⟨_, grows_layer _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ d => Written G.caps d.2.2) _ kinds _ _ 1 (Made.reads_comp r' r)
    (fun A N i hN => saves_wrap all (fun s _ ⟨_, _, _, v, _⟩ => ft _ v) hN ?_ i)
    ⟨fun | .inl (.inr (.inl z)) => flat_cell z | .inl (.inr (.inr z)) => flat_extra z | .inr z => u.1 z,
      fun | .inl (.inr (.inl z)) => up (cell_kind z) | .inl (.inr (.inr z)) => extra_kind z | .inr z => up (List.mem_append_left _ (u.2 z))⟩
    (Hop.small_of_kinds kinds (fun β m => ?_) fun x h => ?_) (Hop.small_const Out) (.inr (.inr ⟨KeyOnly.Forwards.comp (both_forwards pick) fw, le_rfl⟩))⟩
  · have : (fee G 1 (3 * 4522) 2 + again G 1) * N ≤ (2 ^ 11 * G.n + 2 ^ 19 + 4522 * 2 ^ 11) * N := Nat.mul_le_mul_right _ (by unfold fee again; omega)
    refine le_trans ?_ (l N)
    rw [calls]; omega
  · simp only [kinds, Sealed.kinds, KeyOnly.kinds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with ((rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl <;> infer_instance
  · rcases x with ((z | z) | z) | _ | _ | _ <;> try cases h
    exacts [up (List.mem_append_left _ (ans_kind z)), up (point_kind z), more_kind z]

/-! ## The solvers -/
theorem low_forger (all κ) : Sealed.Shape.Low (forgingFallsLate G all κ) (forgerFallsLate G all κ) (fun s => ((s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) 0 ∧
    Sealed.Shape.Low (forgingLightLate G all κ) (forgerLightLate G all κ) (fun s => ((s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) 0 :=
  ⟨low_of (Late.forger_is_algorithm G all κ).choose_spec.1 (joinedFalls κ (leads_late profilesLate all) (leads_for _)
      (made_solver (I' := (Shared.Gauss.Key × Mat) × Vec 6 Fq) _ _ (·.1) (·.1.2) (·.2)) (fun _ => le_max_left ..) le_rfl) (Late.forger_is_algorithm G all κ).choose_spec.2.2.2.1
      (KeyOnly.Forwards.comp (passes_late all) (.comp (passes_one _ κ) (.comp (L := coreFor _) (L' := solverFor _ _) (passes_core _) (passes_sis _)))),
    low_of ((light_algorithms G κ).1 all).choose_spec.1 (joinedFalls κ (Light.leads_lightLate all) (leads_for _)
      (made_solver (I' := (Shared.Gauss.Key × Mat) × Vec 6 Fq) _ _ (·.1) (·.1.2) (·.2)) (fun _ => le_max_left ..) le_rfl) ((light_algorithms G κ).1 all).choose_spec.2.2.2.1
      (KeyOnly.Forwards.comp (Light.passes_lightLate all) (.comp (passes_one _ κ) (.comp (L := coreFor _) (L' := solverFor _ _) (passes_core _) (passes_sis _))))⟩
theorem low_finder (κ) : Sealed.Shape.Low (findingFallsLate G κ) (fun B => KeyOnly.finder G.caps (seenFallsLate G true κ B)) (fun s => ((s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) 0 ∧
    Sealed.Shape.Low (findingLightLate G κ) (fun B => KeyOnly.finder G.caps (seenLightLate G true κ B)) (fun s => ((s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) 0 :=
  ⟨low_of (Late.finder_is_algorithm G κ).choose_spec.1 (joinedFalls κ (leads_late profilesLate true) (leads_low _)
      (made_solver (I' := Mat × Vec 6 Fq) _ _ (·.1) (·.1) (·.2)) (fun _ => le_max_left ..) le_rfl) (Late.finder_is_algorithm G κ).choose_spec.2.2.2.1
      (KeyOnly.Forwards.comp (passes_late true) (.comp (passes_one _ κ) (.comp (L' := solver _ _) (passes_core _) (passes_sis _)))),
    low_of (fun B => by simp only [findingLightLate, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, Light.run_trimmedLate]; rfl) (joinedFalls κ (Light.leads_lightLate true) (leads_low _)
      (made_solver (I' := Mat × Vec 6 Fq) _ _ (·.1) (·.1) (·.2)) (fun _ => le_max_left ..) le_rfl) (kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind)))
      (KeyOnly.Forwards.comp (Light.passes_lightLate true) (.comp (passes_one _ κ) (.comp (L' := solver _ _) (passes_core _) (passes_sis _))))⟩
theorem forger : ForgerIsAlgorithm := fun G W κ hG => by
  have l (N) := (Nat.add_zero (calls G N)).le
  exact ⟨behind _ hG (low_forger false κ).1 l, behind _ hG (low_forger false κ).2 l⟩
theorem solvers : SolversAreAlgorithms := fun G W κ pre hG => by
  have l (N) := (Nat.add_zero (calls G N)).le
  exact ⟨⟨behind _ hG (low_finder κ).1 l, behind _ hG ((low_finder κ).1.signing pre) fun _ => le_rfl⟩,
    behind _ hG (low_finder κ).2 l, behind _ hG ((low_finder κ).2.signing pre) fun _ => le_rfl⟩
theorem forgerIn : ForgerInBound := fun G W κ _ _ _ _ _ hG s c =>
  ⟨circuit_of (forger G W κ hG).1 s c fun _ => nma_tables,
    circuit_of (forger G W κ hG).2 s c fun _ e => (Light.forger_valueLate hG false κ _).symm.trans (nma_tables e)⟩
theorem signerIn : SignerInBound := fun G W κ pre _ _ _ _ _ hG s c =>
  have ⟨⟨_, b⟩, _, b'⟩ := solvers G W κ pre hG
  ⟨circuit_of b s c fun _ e => congrArg (· + _) (nma_tables e),
    circuit_of b' s c fun _ e => congrArg (· + _) ((Light.signer_valueLate hG κ _ pre).symm.trans (nma_tables e))⟩
end MoulinMajority.Adaptive.Sealed.Keys.Shape
