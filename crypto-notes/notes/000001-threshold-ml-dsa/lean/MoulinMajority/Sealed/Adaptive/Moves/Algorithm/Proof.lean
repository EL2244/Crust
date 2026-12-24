import MoulinMajority.Sealed.Adaptive.Moves.Algorithm.Statement
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CountsGains
import MoulinMajority.Sealed.Adaptive.Moves.Tables.Counts
import MoulinMajority.Sealed.Adaptive.Moves.Tables.Atoms
import MoulinMajority.Sealed.Adaptive.OnBytes.Algorithm.Proof
import MoulinMajority.Sealed.Adaptive.Keys.Algorithm.Proof
/-! # The shape of the relay and of the reduction for key runs on bytes with falls -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Shape
open Classical Finset Function Common Common.Threshold Common.Hop Shared.Games Moulin.Proof MoulinMajority.Reduction
open MoulinMajority.Adaptive.Late
open MoulinMajority.Adaptive.Sealed.OnBytes.Shape (owe_of saves_wrap flat_fun fun_kind)
open MoulinMajority.Adaptive.Sealed.Keys.Shape (play_within aside_fst low_forger low_finder)
open MoulinMajority.Sealed.OnBytes.Shape (circuit_of nma_tables)
open MoulinMajority.KeyOnly (ans_kind)
open Moulin.Proof.Chain (Written)
variable {G : Setup} {α β I' D : Type} {W : Gear G} {pick : Pick G α} {T : Site} {K : MoulinMajority.Kem}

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
theorem even_run (A) : (even W pick).run A = (direct W pick).run A := funext fun i => by
  have e : merged ([] : Widened G) (fun _ => none) = fun _ => none := funext fun z => by
    obtain n | ⟨_, _, _, _, rfl⟩ := given_or z
    exacts [merged_plain n .., rfl]
  have := kept_same (Hop.play ((direct W pick).first i) (direct W pick).host (direct W pick).last A) [] fun _ => none
  rw [e] at this
  exact ((congrArg (aside _) (play_within _ _ _ A keeping [])).trans (aside_fst ..)).trans this.symm
theorem same : SameProgram := fun _ _ _ _ A => by rw [evenly, unlayer, composes, composes, even_run]

/-! ## The routine -/
theorem even_forwards : Forwards (even W pick) Threshold.Move.isOracle Act.isOra := fun x s u => by
  obtain ⟨r, e⟩ | ⟨y, e', v, e⟩ := bare_even (pick := pick) x s.1 u <;> simp only [even] <;> rw [e]
  exacts [.inl ⟨r, rfl⟩, .inr ⟨y, e', v.1, congrArg (fun q => _ <$> Prog.bind q _) (keeping_plain v.2 _)⟩]
/-- What the answer to a call of an oracle reads. -/
def dataOf (s : (Books W × Dict G) × Shelf G) := let b := s.1.1; let c := b.chest
  ((c.vault, c.ring.made, c.ring.shown, c.opened, c.names, c.flows, c.lates, c.wides), b.who, b.pads, b.left, s.2)
theorem bare_data {s s' : (Books W × Dict G) × Shelf G} (e : dataOf s' = dataOf s) (x) (u : Threshold.Move.isOracle x) :
    Prod.fst <$> (direct W pick).host x s' = Prod.fst <$> (direct W pick).host x s := by
  obtain ⟨b, t⟩ := s; obtain ⟨b', t'⟩ := s'
  simp only [dataOf, Prod.mk.injEq] at e
  obtain ⟨⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩, e₉, e₁₀, e₁₁, rfl⟩ := e
  let wrap {γ : Type} (b : Books W × Dict G) (p : Deeds G γ) : Beneath G γ := Prod.fst <$> (fun r : (γ × Books W × Dict G) × Shelf G => (r.1.1, r.1.2, r.2)) <$>
    ((fun r : (γ × Books W) × Dict G => (r.1.1, r.1.2, r.2)) <$> ((·, b.1) <$> p).serve (translate false) b.2).serve route t'
  let P (γ : Type) (p : Deeds G γ) := ∀ b b', wrap b p = wrap b' p
  have h (y : Aid G) (_ : y.Answers) : P _ (aid y) := fun b b' => by
    have e (b) : wrap b (aid y) = Prod.fst <$> route (.inr (.inl y)) t' := by
      show _ <$> _ <$> (route (.inr (.inl y)) t' >>= fun r => pure ((r.1, b), r.2)) = _
      simp only [_root_.map_bind, map_pure]; exact (map_eq_pure_bind ..).symm
    rw [e, e]
  rcases x with ((z | x) | x) | _ | _ | _ <;> try cases u
  · rfl
  · have : b'.1.ask x = b.1.ask x := by unfold Books.ask Chest.ask Chest.route Chest.ownAt; simp only [e₁, e₄, e₅, e₆, e₉, e₁₀, e₁₁]
    exact (congrArg (wrap b') this).trans (ask_leaf b.1 P h (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) x _ _)
  · have : b'.1.chest.more extra x = b.1.chest.more extra x := by
      unfold Chest.more Chest.route Chest.late Adaptive.OnBytes.Ring.point; simp only [e₁, e₂, e₃, e₄, e₇, e₈]
    exact (congrArg (wrap b') this).trans (more_leaf b.1.chest P (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) x _ _)
theorem even_reads : ∃ ans, (even W pick).Reads Threshold.Move.isOracle Act.isOra (fun s => dataOf s.1) ans (max · 1) := by
  let fill := @invFun _ _ ⟨((Moves.blank W, {}), {})⟩ (dataOf (W := W))
  refine ⟨fun t x => Prod.fst <$> (direct W pick).host x (fill t), fun s x u => Eq.trans ?_ (congrArg (_ <$> ·) (bare_data (@invFun_eq _ _ ⟨((Moves.blank W, {}), {})⟩ _ _ ⟨s.1, rfl⟩) x u)).symm, fun t x k u => ?_⟩
  · obtain ⟨r, e⟩ | ⟨y, e', v, e⟩ := bare_even (pick := pick) x s.1 u <;> simp only [even] <;> rw [e]
    exacts [rfl, congrArg (fun q => _ <$> Prog.bind q _) (keeping_plain v.2 _)]
  · obtain ⟨r, e⟩ | ⟨y | y, e', v, e⟩ := bare_forwards (W := W) (pick := pick) x (fill t) u <;> rw [e]
    exacts [trivial, ⟨v, le_max_left .., fun _ => trivial⟩, ⟨le_max_right .., fun _ => trivial⟩]
theorem both_reads (pick : Pick G α) : ∃ ans, (evenly W pick).Reads Threshold.Move.isOracle Act.isOra (fun s => seen s) ans (max · 1) := by
  obtain ⟨ans, r⟩ := even_reads (W := W) (pick := pick)
  have r := Made.reads_comp (L := replayer W α) (data := fun _ => ()) (ans := fun _ x => .ask (.inl x) .ret) (c := id)
    ⟨fun s x u => replayer_oracle x s u, fun _ _ _ u => And.intro u ⟨le_rfl, fun _ => trivial⟩⟩ r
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
theorem even_saves {w Has v k z} (h : Saves (direct W pick) Threshold.Move.isOracle w Has v k z) : Saves (even W pick) Threshold.Move.isOracle w (fun s => Has s.1) v k z :=
  ⟨fun i => .map _ ((h.first i).passOn pay_keeping (fun _ _ _ => h.up _ _ _) _), fun x s m u i => .map _ ((h.host x s.1 m u i).passOn pay_keeping (fun _ _ _ => h.up _ _ _) _),
    fun a s m i => .map _ ((h.last a s.1 m i).serve pay_keeping _), fun s => h.up s.1⟩
/-- The calls of oracles, below or private, that a call of the books causes. -/
def cost : Call G → ℕ
  | .inl x => if x.1.isOra then 1 else 4522
  | .inr (.inl (.showSeed ..)) | .inr (.inl (.addSeeds ..)) | .inr (.inl (.setStreams ..)) | .inr (.inl (.setDither ..)) | .inr (.inl (.fall _)) => 0
  | .inr (.inl _) => 2 | .inr (.inr _) => 1
theorem pay_one (c : Cell G) {n} (h : 1 ≤ n) : Pay (fun _ => 1) (read c) n fun _ => True := .ask c id h fun _ => trivial
theorem pay_serve (x : Aid G) (u : Shelf G) : Pay (fun _ => 1) (x.serve u) (cost (.inr (.inl x))) fun _ => True := by
  by_cases a : x.Answers
  · obtain ⟨p, ⟨_, rfl⟩ | ⟨c, _, rfl⟩, e⟩ := serve_single x a u <;> rw [e]
    exacts [.ret trivial, .ask c _ (by cases x <;> first | exact one_le_two | exact a.elim) fun _ => trivial]
  cases x with
  | cell c => exact .map _ (pay_one c one_le_two)
  | ask | runKey | seedsOf => exact (a trivial).elim
  | bindKey => rw [Aid.serve]; split_ifs; exacts [.map _ (pay_one _ one_le_two), .ret trivial]
  | showKey => rw [Aid.serve]; split_ifs; exacts [.map _ (pay_one _ one_le_two), .ret trivial]
  | bindSeed =>
    rw [Aid.serve]; split_ifs
    exacts [Pay.bind (n := 1) (m := 1 + 0) (pay_one _ le_rfl) fun _ _ => Pay.bind (pay_one _ le_rfl) fun _ _ => .ret trivial, .ret trivial]
  | dither x salt c =>
    rw [Aid.serve]; split_ifs
    swap; · exact .ret trivial
    refine .map _ ?_
    rw [Shelf.dither]; cases u.dithers.lookup (x, salt, c); exacts [pay_one _ one_le_two, .ret trivial]
  | setDither => rw [Aid.serve]; split_ifs; exacts [.ret trivial, .map _ fun _ _ => trivial]
  | _ => exact .ret trivial
theorem up {γ : Type} (m : γ ∈ OnBytes.kinds) : γ ∈ kinds := List.mem_append_left _ m
theorem spot_kind (x : Spot G) : x.Ans ∈ kinds := by
  cases x with
  | keyed _ u => cases u <;> simp [kinds, OnBytes.kinds]
  | _ => simp [kinds, OnBytes.kinds]
theorem cell_kind (c : Cell G) : c.Ans ∈ kinds := by
  cases c with
  | base x => exact spot_kind x
  | beside _ _ x => exact spot_kind x
  | _ => simp [kinds, OnBytes.kinds]
theorem flat_spot : Flat (Spot.law (G := G)) := fun x => by
  cases x with
  | keyed _ u => cases u <;> exact ⟨_, inferInstance, rfl⟩
  | _ => exact ⟨_, inferInstance, rfl⟩
theorem flat_cell : Flat (Cell.law (G := G)) := fun c => by
  cases c with
  | base x => exact flat_spot x
  | beside _ _ x => exact flat_spot x
  | _ => exact ⟨_, inferInstance, rfl⟩
theorem more_kind (x : More G) : x.Ans ∈ kinds := by cases x <;> simp [kinds, OnBytes.kinds]
theorem extra_kind (c : Extra G) : c.Ans ∈ kinds := by
  cases c with
  | base x => exact more_kind x
  | beside _ _ x => exact more_kind x
  | _ => simp [kinds, OnBytes.kinds]
theorem flat_more : Flat (More.law (G := G)) := fun x => by cases x <;> exact ⟨_, inferInstance, rfl⟩
theorem flat_extra : Flat (Extra.even (G := G)) := fun c => by
  cases c with
  | base x => exact flat_more x
  | beside _ _ x => exact flat_more x
  | _ => exact ⟨_, inferInstance, rfl⟩

/-! ## The relay -/
theorem relay_reads : (relay T K G α).Reads Threshold.Move.isOracle Threshold.Move.isOracle (fun s => (s.1, s.2.1))
    (fun t x => Prod.fst <$> (relay T K G α).host x (t.1, t.2, fun _ => [])) (· + 1) := by
  have e (z) (s : (relay T K G α).σ) : (Prod.fst <$> (relay T K G α).host (.oracle z) s) = (back T s.1 s.2.1 z).via (asMove K) :=
    (Functor.map_map ..).trans (id_map' _)
  refine ⟨fun s x u => ?_, fun t x k u => ?_⟩
  · cases x with
    | oracle z => exact (congrArg (fun p => (·, s) <$> p) (e z (s.1, s.2.1, fun _ => []))).symm
    | _ => cases u
  · cases x with
    | oracle z => exact (e z (t.1, t.2, fun _ => [])).symm ▸ (slim_back ..).weigh k _ (by simp)
    | _ => cases u
theorem relay_saves {w : Threshold.Move (layered (gear K G)) ⊕ Own G → ℕ} {k} (h₁ : ∀ z, w (.inl (.oracle z)) ≤ 1) (h₂ : ∀ c, w (.inr c) ≤ 1)
    (h₃ : ∀ x, ¬ x.isOracle → w (.inl x) ≤ k) : Saves (relay T K G α) Threshold.Move.isOracle w (fun _ _ => True) ((1 + k) * G.n) (8 + k) 0 := by
  have two {β} {p : Broads G β} : ∀ {u b}, Slim p u b → Pay w (p.via (asMove K)) (u.toNat + b) fun _ => True := by
    induction p with
    | ret => exact fun _ => trivial
    | draw => exact False.elim
    | ask z f ih =>
      intro u b h
      cases z with
      | inl z => obtain ⟨rfl, h⟩ := h; exact ⟨(h₁ z).trans (Nat.le_add_right ..), fun y => (ih y (h y)).up (by have := h₁ z; simp only [Bool.toNat_true, Bool.toNat_false]; omega)⟩
      | inr c => have := h.1; have := h₂ c; exact ⟨by omega, fun y => (ih y (h.2 y)).up (by omega)⟩
  refine ⟨fun _ => Pay.owe (P := fun _ => True) (n := G.n * k + (G.n * 1 + 0)) (Pay.bind (.each fun j => .ask (Sum.inl (Threshold.Move.ideal none j)) _ (h₃ _ nofun) fun _ => trivial) fun _ _ =>
      Pay.bind (.each fun j => .ask (Sum.inl (Threshold.Move.oracle _)) id (h₁ _) fun _ => trivial) fun _ _ => .ret trivial) (by ring_nf; omega) fun _ _ _ _ => trivial,
    fun x s m u _ => Pay.owe (P := fun _ => True) (n := 8 + k) ?_ (Nat.le_add_left ..) fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
  cases x with
  | oracle z => exact (u rfl).elim
  | corrupt i => exact ⟨(h₃ (.corrupt i) nofun).trans (Nat.le_add_left ..), fun _ => True.intro⟩
  | ideal c j => exact ⟨(h₃ (.ideal c j) nofun).trans (Nat.le_add_left ..), fun _ => True.intro⟩
  | step i run x =>
    refine Pay.bind (P := fun _ => True) ?_ fun o _ => .ask (Sum.inl (Threshold.Move.step i run o)) _ (h₃ (.step i run o) nofun) fun _ => trivial
    cases x with
    | inl => exact .ret trivial
    | inr b => exact .map _ (via_both .. ▸ (Pay.ofCalls (w := fun _ => 2) (k := 2) (order_calls _ _ b) fun _ => le_rfl).via fun z => two (slim_back T _ _ z))

/-! ## The solvers -/
variable {L : Common.Layer Unit (Act.Reply (G := G)) Win I' (fun _ : Bytes => Out) β} {F} {low : L.σ → D × (Bytes → Option Out)}
theorem behind (pick : Pick G α) (hG : G.Fit) {z own} (h : Sealed.Shape.Low L F low z) (l : ∀ N, calls G N + z ≤ own N) : Solves T K pick L F low own := by
  obtain ⟨run, ⟨ans, Inv, r, st, ft⟩, u, fw⟩ := h
  let W := gear K G
  obtain ⟨ans', r'⟩ := both_reads (W := W) pick
  have e : (fun A => F ((unlayer W pick).run ((relay T K G α).run A))) = ((relay T K G α).comp ((evenly W pick).comp L)).run :=
    funext fun A => by rw [run, composes, composes, same]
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
  let w₀ : Bytes ⊕ (relay T K G α).Z ⊕ ((evenly W pick).comp L).Z → ℕ := fun x => (Sum.elim (fun _ => true) (fun _ => true) x).toNat
  have e₀ : (Sum.elim (fun x => w₀ (.inl x)) fun z => w₀ (.inr (.inr z))) = w := funext fun x => by cases x <;> rfl
  have whole := Saves.comp (w := w₀) (j := 1) (relay_saves (α := α) (T := T) (k := fee G 1 (3 * 4522) 2 + again G 1) (fun _ => le_rfl) (fun _ => le_rfl) fun x v => (if_neg v).le)
    (e₀ ▸ all) fun x s v => by
      obtain ⟨_, e⟩ | ⟨y, _, _, e⟩ := KeyOnly.Forwards.comp (both_forwards pick) fw x s v <;> rw [e, e₀]
      exacts [.ret rfl, .ask y _ (Bool.toNat_le _) fun _ => rfl]
  unfold Solves; rw [e]
  refine ⟨_, grows_layer _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ d => Written G.caps d.2.2.2) _ kinds _ _ 4 (Made.reads_comp relay_reads (Made.reads_comp r' r))
    (fun A N i hN => saves_wrap whole (fun s _ ⟨_, _, _, ⟨_, _, _, v, _⟩, _⟩ => ft _ v) hN ?_ i)
    ⟨fun | .inl (.inl f) => flat_fun f | .inl (.inr (.inl x)) => flat_spot x | .inl (.inr (.inr x)) => flat_more x
         | .inr (.inl (.inr (.inl z))) => flat_cell z | .inr (.inl (.inr (.inr z))) => flat_extra z | .inr (.inr z) => u.1 z,
      fun | .inl (.inl f) => up (fun_kind f) | .inl (.inr (.inl x)) => spot_kind x | .inl (.inr (.inr x)) => more_kind x
          | .inr (.inl (.inr (.inl z))) => cell_kind z | .inr (.inl (.inr (.inr z))) => extra_kind z | .inr (.inr z) => up (List.mem_append_left _ (u.2 z))⟩
    (Hop.small_of_kinds kinds (fun β m => ?_) fun x h => ?_) (Hop.small_const Out) (.inl le_rfl)⟩
  · have : fee G 1 (3 * 4522) 2 + again G 1 = stride G := by unfold fee again stride; omega
    refine le_trans ?_ (l N)
    rw [this, calls]; omega
  · simp only [kinds, OnBytes.kinds, KeyOnly.kinds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with ((rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl <;> infer_instance
  · rcases x with (z | f | z | z) | _ | _ | _ <;> try cases h
    exacts [up (List.mem_append_left _ (ans_kind z)), up (fun_kind f), spot_kind z, more_kind z]
theorem forger : ForgerIsAlgorithm := fun G T K κ hG => by
  have l (N) := (Nat.add_zero (calls G N)).le
  exact ⟨behind _ hG (low_forger false κ).1 l, behind _ hG (low_forger false κ).2 l⟩
theorem solvers : SolversAreAlgorithms := fun G T K κ pre hG => by
  have l (N) := (Nat.add_zero (calls G N)).le
  exact ⟨⟨behind _ hG (low_finder κ).1 l, behind _ hG ((low_finder κ).1.signing pre) fun _ => le_rfl⟩,
    behind _ hG (low_finder κ).2 l, behind _ hG ((low_finder κ).2.signing pre) fun _ => le_rfl⟩
theorem forgerIn : ForgerInBound := fun G T K κ _ _ _ _ _ hG s c =>
  ⟨circuit_of (forger G T K κ hG).1 s c fun _ => nma_tables,
    circuit_of (forger G T K κ hG).2 s c fun _ e => (Light.forger_valueLate hG false κ _).symm.trans (nma_tables e)⟩
theorem signerIn : SignerInBound := fun G T K κ pre _ _ _ _ _ hG s c =>
  have ⟨⟨_, b⟩, _, b'⟩ := solvers G T K κ pre hG
  ⟨circuit_of b s c fun _ e => congrArg (· + _) (nma_tables e),
    circuit_of b' s c fun _ e => congrArg (· + _) ((Light.signer_valueLate hG κ _ pre).symm.trans (nma_tables e))⟩
/-- The hashes that the relay keeps are those of a pinned value. -/
theorem inputsApart : InputsApart := fun G T pk v ok len inj apart => by
  have one (ρ : Manned G) : ∃ j, (G.members ρ).min = (j : Party G) ∧ G.committee j = ρ := by
    obtain ⟨i, -, e⟩ := mem_image.1 ρ.2
    obtain ⟨j, u⟩ := Finset.min_of_mem (s := G.members ρ) (a := i) (mem_filter.2 ⟨mem_univ _, e⟩)
    exact ⟨j, u, (mem_filter.1 (mem_of_min u)).2⟩
  choose r hr hc using one
  let w : Pinned G := (pk, fun ρ => v (r ρ))
  have e : (fun ρ : ℕ => ((G.members ρ).min.elim [] fun j => List.ofFn (v j) : Bytes)) = w.cx := funext fun ρ => by
    unfold Pinned.cx; split_ifs with h
    · rw [hr ⟨ρ, h⟩]; rfl
    · rw [show G.members ρ = ∅ from eq_empty_of_forall_notMem fun j m => h (mem_image.2 ⟨j, mem_univ _, (mem_filter.1 m).2⟩)]; rfl
  intro cx a a' f h h'
  rw [show cx = w.cx from e] at h h'
  exact namesOne G T w ok ⟨len, inj, fun x y u => Subtype.ext ((hc x).symm.trans ((apart _ _ u).trans (hc y)))⟩ a a' f h h'
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Shape
