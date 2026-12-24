import RangeKeys.Proof.FullEarly
import RangeKeys.Proof.Seals
/-! # With seeds drawn late, the layer is the first game with the forger `toBase` -/
noncomputable section
namespace RangeKeys.Full
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {X : Dealing G} {Ev : Ending G → Prop} {Q Z Z' σ α β : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

/-! ## Private oracles of an adversary join those of the game -/
def lifted (H : (x : Q) → σ → Prog Z V (R x × σ)) : (y : Q ⊕ Z') → σ → Prog (Z ⊕ Z') (Two V V') (Two R V' y × σ)
  | .inl x, s => onLeft (H x s)
  | .inr z, s => (·, s) <$> call (Sum.inr z)
theorem serve_keeps (ν : (z : Z') → PMF (V' z)) (H : (x : Q) → σ → Prog Z V (R x × σ)) (b : Prog (Q ⊕ Z') (Two R V') α)
    (fin : α × σ → Prog Z V β) (s : σ) (T) :
    Prod.fst <$> (b.serve (lifted H) s >>= fun y => onLeft (fin y)).serve (keeps ν) T =
      (Prod.fst <$> b.serve (keeps ν) T).serve H s >>= fin := by
  induction b using Prog.induction_do generalizing s T with
  | hp x => simp [keeps_onLeft]
  | hs γ l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc, _root_.map_bind] at ih ⊢; simp only [ih]
  | hc y k ih =>
    rcases y with m | z
    · simp only [serve_seq, serve_call, lifted, keeps_onLeft, keeps, bind_map_left, LawfulMonad.bind_assoc, _root_.map_bind] at ih ⊢
      simp only [ih]
    · simp only [serve_seq, serve_call, lifted, keeps, bind_map_left, LawfulMonad.bind_assoc, _root_.map_bind] at ih ⊢
      cases T z <;> simp only [serve_map, serve_pure, serve_sample, bind_map_left, pure_bind, ih]
theorem aside_left (ν : (z : Z') → PMF (V' z)) (p : Prog Z V α) (f : α → Prog (Z ⊕ Z') (Two V V') β) :
    aside ν (onLeft p >>= f) = p >>= fun a => aside ν (f a) := by
  simp only [aside, serve_seq, keeps_onLeft, bind_map_left, _root_.map_bind]
variable (E : Fin G.f ↪ Party G)
def start (X : Dealing G) : Notes G X := ⟨fun _ _ => none, fun _ _ => none, ∅, fun _ => none⟩
def rightCode (Ev : Ending G → Prop) (𝒜 : Adversary G X) : Prog (RangeKeys.Point G ⊕ Own G X) (Two RangeKeys.Point.Ans Own.Ans) Bool := do
  let a ← sample (unif (Rho × Mat)); let k ← onLeft (each G.N fun _ => G.Γ.keygen.via hash)
  let y ← (Prod.fst <$> (𝒜 (a, fun i => (k i).1)).serve (plays E) (start X)).serve (lifted (baseHost a fun i => (k i).2)) .empty
  onLeft ((verdict Ev a (fun i => (k i).1) y.1 y.2).via hash)
theorem chance_right (𝒜 : Adversary G X) : RangeKeys.chance (toBase E 𝒜) Ev =
    (lazy (laws RangeKeys.Point.law Own.law) (rightCode E Ev 𝒜) (fun _ => none) true).toReal := by
  have e : aside Own.law (rightCode E Ev 𝒜) = (fun e => decide (Ev e)) <$> RangeKeys.game (toBase E 𝒜) := by
    refine (aside_left Own.law (sample _) _).trans ?_
    simp only [RangeKeys.game, play, _root_.map_bind]
    refine congrArg _ (funext fun a => (aside_left ..).trans (congrArg _ (funext fun k => ?_)))
    refine (serve_keeps Own.law _ _ (fun y => (verdict Ev a (fun i => (k i).1) y.1 y.2).via hash) _ _).trans ?_
    rw [Common.via_serve]
    simp only [verdict, Common.via_map, map_pure, bind_pure_comp]
    rfl
  rw [RangeKeys.chance, ← Reshare.lazy_aside, e, lazy_map, lazy_map, map_decide]

/-! ## One family of cells -/
abbrev Near3 (G : Setting) (X : Dealing G) : Side G X ⊕ SeedCell G → Type := Two Side.Ans (SeedCell.Ans X)
/-- A private cell of the box is read from first bits, which fix the vector, and from bits for that vector. -/
inductive Cell (G : Setting) (X : Dealing G)
  | side (z : Side G X) | base (σ : Op) (e : Label G) | first (h e : Label G) | bits (h e : Label G) (x : Pair) | name (h : Label G)
abbrev Cell.Ans : Cell G X → Type
  | side z => z.Ans | base .. | first .. => X.Bits × Op | bits _ e x => Giving X e.2.2 x | name _ => Op
def Cell.law : (z : Cell G X) → PMF z.Ans
  | side z => z.law | base .. => unif _ | first .. => unif _ | bits .. => unif _ | name _ => unif _
instance countableCell (z : Cell G X) : Countable z.Ans := by cases z <;> (dsimp only [Cell.Ans]; infer_instance)
def spreadL : (z : Side G X ⊕ SeedCell G) → Prog (Cell G X) Cell.Ans (Near3 G X z)
  | .inl z => call (Cell.side z)
  | .inr (.base σ e) => call (Cell.base σ e)
  | .inr (.own h e) => .ask (.first h e) fun y : X.Bits × Op => .ask (.bits h e (X.shape e.2.2 y.1)) fun b => .ret (b.1, y.2)
  | .inr (.name h) => call (Cell.name h)
def ownsL : Cell G X → Side G X ⊕ SeedCell G → Prop
  | .side y, z => z = .inl y
  | .base σ e, z => z = .inr (.base σ e)
  | .first h e, z | .bits h e _, z => z = .inr (.own h e)
  | .name h, z => z = .inr (.name h)
/-- Uniform bits, drawn again among those that give the same vector, are uniform. -/
theorem redraw (a : Lot G) : (unif X.Bits).bind (fun b => (unif (Giving X a (X.shape a b))).map Subtype.val) = unif X.Bits := by
  ext b
  have card (b' : X.Bits) (h : X.shape a b' = X.shape a b) :
      Fintype.card (Giving X a (X.shape a b')) = #{c | X.shape a c = X.shape a b} := by
    rw [Fintype.card_subtype]
    refine congrArg Finset.card (filter_congr fun c _ => ?_)
    exact ⟨fun x => x.elim (·.trans h) fun y => absurd rfl (y b'), fun x => .inl (x.trans h.symm)⟩
  have one (b' : X.Bits) : (unif (Giving X a (X.shape a b'))).map Subtype.val b =
      if X.shape a b' = X.shape a b then ((#{c | X.shape a c = X.shape a b} : ℕ) : ENNReal)⁻¹ else 0 := by
    rw [PMF.map_apply]; split
    · rename_i h
      rw [tsum_eq_single ⟨b, .inl h.symm⟩ fun c hc => if_neg fun e => hc (Subtype.ext e.symm), if_pos rfl, unif_apply, card b' h]
    · rename_i h
      exact ENNReal.tsum_eq_zero.2 fun c => if_neg fun e : b = c.1 =>
        c.2.elim (fun x => h (x.symm.trans (congrArg _ e.symm))) fun x => x b' rfl
  have pos : ((#{c | X.shape a c = X.shape a b} : ℕ) : ENNReal) ≠ 0 :=
    Nat.cast_ne_zero.2 (card_ne_zero_of_mem (mem_filter.2 ⟨mem_univ b, rfl⟩))
  simp only [PMF.bind_apply, one, unif_apply, tsum_fintype, mul_ite, mul_zero, ← sum_filter, sum_const, nsmul_eq_mul]
  rw [mul_left_comm, ENNReal.mul_inv_cancel pos (ENNReal.natCast_ne_top _), mul_one]
theorem lazy_spreadL (p : Prog (Side G X ⊕ SeedCell G) (Near3 G X) α) : lazy Cell.law (p.via spreadL) (fun _ => none) =
    lazy (laws Side.law (Keyed.Cell.law (drawLaw X))) p fun _ => none := by
  refine Reshare.lazy_via_cells spreadL ownsL ?_ ?_ (fun z => Reshare.lazyT_inside ?_) ?_ p
  · rintro (_ | _ | _ | _ | _) z z' h h' <;> exact h.trans h'.symm
  · rintro (_ | _ | _ | _)
    exacts [fun _ => trivial, fun _ => trivial, fun _ _ => trivial, fun _ => trivial]
  · rcases z with _ | _ | _ | _ <;> simp [spreadL, call, Prog.Calls, ownsL]
  · rintro (z | ⟨σ, e⟩ | ⟨h', e⟩ | e) T h
    · exact (lazy_ask_none _ (h (.side z) rfl)).trans (PMF.bind_pure _)
    · exact (lazy_ask_none _ (h (.base σ e) rfl)).trans (PMF.bind_pure _)
    · refine (lazy_ask_none _ (h (.first h' e) rfl)).trans ((congrArg _ (funext fun y => lazy_ask_none _
        ((@update_of_ne _ _ (_) _ (Cell.first h' e) (by simp) _ _).trans (h (.bits h' e _) rfl)))).trans (ext_mean fun φ => ?_))
      show mean ((unif (X.Bits × Op)).bind fun y => (unif (Giving X e.2.2 (X.shape e.2.2 y.1))).bind fun b =>
        PMF.pure (b.1, y.2)) φ = mean (unif (X.Bits × Op)) φ
      simp only [mean_bind, mean_pure, mean_unif_prod]
      rw [mean_comm, mean_comm (unif X.Bits)]
      refine congrArg _ (funext fun op => ?_)
      conv_rhs => rw [← redraw e.2.2]
      simp only [mean_bind, mean_map]
    · exact (lazy_ask_none _ (h (.name e) rfl)).trans (PMF.bind_pure _)
def spreadR : (z : RangeKeys.Point G ⊕ Own G X) → Prog (Cell G X) Cell.Ans (Two RangeKeys.Point.Ans Own.Ans z)
  | .inl (.h x) => call (Cell.side (.h x))
  | .inl (.g e op) => call (Cell.side (.g e op))
  | .inl (.coins e) => .ask (.first e e) fun y : X.Bits × Op => .ask (.side (.coef e)) fun c : Fin G.f → Dealt =>
      .ret ⟨X.shape e.2.2 y.1, y.2, c⟩
  | .inr (.draw e σ) => call (Cell.base σ e)
  | .inr (.seed e) => call (Cell.side (.seed e))
  | .inr (.mask κ i) => call (Cell.side (.mask κ i))
  | .inr (.bits e x) => call (Cell.bits e e x)
def ownsR : Cell G X → RangeKeys.Point G ⊕ Own G X → Prop
  | .side (.h x), z => z = .inl (.h x)
  | .side (.g e op), z => z = .inl (.g e op)
  | .side (.coef e), z | .first e _, z => z = .inl (.coins e)
  | .base σ e, z => z = .inr (.draw e σ)
  | .side (.seed e), z => z = .inr (.seed e)
  | .side (.mask κ i), z => z = .inr (.mask κ i)
  | .bits e _ x, z => z = .inr (.bits e x)
  | .name _, _ => False
theorem lazy_spreadR (hX : X.Fit) (p : Prog (RangeKeys.Point G ⊕ Own G X) (Two RangeKeys.Point.Ans Own.Ans) α) :
    lazy Cell.law (p.via spreadR) (fun _ => none) = lazy (laws RangeKeys.Point.law Own.law) p fun _ => none := by
  refine Reshare.lazy_via_cells spreadR ownsR ?_ ?_ (fun z => Reshare.lazyT_inside ?_) ?_ p
  · rintro (⟨_ | _ | _ | _ | _⟩ | _ | _ | _ | _) z z' h h' <;> first | exact h.trans h'.symm | exact h.elim
  · rintro ((_ | _ | _) | _ | _ | _ | _)
    exacts [fun _ => trivial, fun _ => trivial, fun _ _ => trivial, fun _ => trivial, fun _ => trivial, fun _ => trivial,
      fun _ => trivial]
  · rcases z with (_ | _ | _) | _ | _ | _ | _ <;> simp [spreadR, call, Prog.Calls, ownsR]
  · rintro ((x | ⟨e, op⟩ | e) | ⟨e, σ⟩ | e | ⟨κ, i⟩ | ⟨e, x⟩) T h
    · exact (lazy_ask_none _ (h (.side (.h x)) rfl)).trans (PMF.bind_pure _)
    · exact (lazy_ask_none _ (h (.side (.g e op)) rfl)).trans (PMF.bind_pure _)
    · refine (lazy_two (h (.first e e) rfl) (h (.side (.coef e)) rfl) (by simp) _).trans (ext_mean fun φ => ?_)
      show mean ((unif (X.Bits × Op)).bind fun y => (unif (Fin G.f → Dealt)).bind fun c =>
        PMF.pure (⟨X.shape e.2.2 y.1, y.2, c⟩ : Coins G)) φ = mean ((lotLaw e.2.2).bind fun x => (unif Op).bind fun op =>
          (unif (Fin G.f → Dealt)).bind fun c => PMF.pure (⟨x, op, c⟩ : Coins G)) φ
      simp only [mean_bind, mean_pure, mean_unif_prod, ← hX e.2.2, mean_map]
    · exact (lazy_ask_none _ (h (.base σ e) rfl)).trans (PMF.bind_pure _)
    · exact (lazy_ask_none _ (h (.side (.seed e)) rfl)).trans (PMF.bind_pure _)
    · exact (lazy_ask_none _ (h (.side (.mask κ i)) rfl)).trans (PMF.bind_pure _)
    · exact (lazy_ask_none _ (h (.bits e e x) rfl)).trans (PMF.bind_pure _)

/-! ## The box, on the seeds shown -/
def lateHost : (x : Seeds G) → Listed G → Prog (SeedCell G) (SeedCell.Ans X) (Seeds.Reply X x × Listed G) :=
  fun x s => raise ((Keyed.late (N := Op) Eq (drawLaw X)).host x s)
theorem late_eq : Keyed.late (N := Op) Eq (drawLaw X) = Hop.box (Keyed.Cell.law (drawLaw X)) [] lateHost fun _ => True := by
  unfold lateHost Keyed.late Hop.box Game.on; simp only [raise_lower]
variable (T : (z : Side G X ⊕ SeedCell G) → Near3 G X z)
def lotIn (e : Label G) : X.Bits × Op := T (.inr (.own e e))
def shOf (s : Listed G) : Shown G X := fun e => (shownOf 0 s e).map fun y => (y.1, lotIn T e)
def nameHost : (y : Seeds G ⊕ Side G X) → Shown G X → PMF (Two (Seeds.Reply X) Side.Ans y × Shown G X)
  | .inl (.ask n x), u => .pure (((u x).filter (·.1 = n)).elim (T (.inr (.base n x))) (·.2), u)
  | .inl (.eval _ x _), u => .pure (lotIn T x, u)
  | .inl (.show e), u => ((u e).elim (unif Op) fun z => .pure z.1).map fun n => (n, update u e (some (n, lotIn T e)))
  | .inr z, u => .pure (T (.inl z), u)
theorem late_step (y) (s : Listed G) (hs : (s.map Prod.fst).Nodup) :
    (fixed T (Hop.under Side.Ans lateHost y s)).map (fun r => (r.1, shOf T r.2)) = nameHost T y (shOf T s) ∧
    ∀ r ∈ (fixed T (Hop.under Side.Ans lateHost y s)).support, (r.2.map Prod.fst).Nodup := by
  have still {γ : Type} {p : PMF (γ × Listed G)} {p' : PMF (γ × Shown G X)} (v : γ) (e : p = .pure (v, s))
      (e' : p' = .pure (v, shOf T s)) : p.map (fun r => (r.1, shOf T r.2)) = p' ∧ ∀ r ∈ p.support, (r.2.map Prod.fst).Nodup := by
    subst e e'; exact ⟨PMF.pure_map _ _, fun r hr => by rwa [(PMF.mem_support_pure_iff _ _).1 hr]⟩
  have mem {e n} (h : (e, n) ∈ s) : shOf T s e = some (n, lotIn T e) := by rw [shOf, shownOf_mem hs h]; rfl
  have none' {e} (h : ∀ n, (e, n) ∉ s) : shOf T s e = none := by rw [shOf, shownOf_none h]; rfl
  rcases y with x | z
  swap
  · exact still _ rfl rfl
  rw [show fixed T (Hop.under Side.Ans lateHost (.inl x) s) = fixed (fun z => T (.inr z)) (lateHost x s) from
    fixed_via' T _ _ (fun _ => rfl) _]
  cases x with
  | eval h x ok => subst ok; exact still _ rfl rfl
  | ask n x =>
    simp only [lateHost, Keyed.late, Hop.box, Game.on, raise_lower]
    split
    · rename_i p hp
      have m := List.mem_of_find?_eq_some hp
      have q := List.find?_some hp
      simp only [decide_eq_true_eq, Bool.decide_and, Bool.and_eq_true] at q
      obtain ⟨e, m'⟩ := p
      obtain ⟨rfl, rfl⟩ : m' = n ∧ e = x := q
      exact still (lotIn T e) rfl (by rw [nameHost, mem m, Option.filter_some, if_pos (decide_eq_true rfl)]; rfl)
    · rename_i hp
      have q : (x, n) ∉ s := fun m => by simpa using List.find?_eq_none.1 hp _ m
      refine still (T (.inr (.base n x))) rfl ?_
      have : (shOf T s x).filter (·.1 = n) = none := by
        by_cases y : ∃ m, (x, m) ∈ s
        · obtain ⟨m, hm⟩ := y
          have : m ≠ n := fun e => q (e ▸ hm)
          simp [mem hm, this]
        · rw [none' (not_exists.1 y)]; rfl
      rw [nameHost, this]; rfl
  | «show» e =>
    simp only [lateHost, Keyed.late, Hop.box, Game.on, raise_lower]
    split
    · rename_i p hp
      have m := List.mem_of_find?_eq_some hp
      have q := List.find?_some hp
      obtain ⟨e', n⟩ := p
      obtain rfl : e' = e := by simpa using q
      exact still n rfl (by rw [nameHost, mem m, Option.elim_some, PMF.pure_map, ← mem m, update_eq_self])
    · rename_i hp
      have q : ∀ n, (e, n) ∉ s := fun n m => by simpa using List.find?_eq_none.1 hp _ m
      refine ⟨?_, fun r hr => ?_⟩
      · rw [nameHost, none' q]
        show ((unif Op).bind _).map _ = (unif Op).bind _
        rw [PMF.map_bind]; refine congrArg _ (funext fun n => ?_)
        show (PMF.pure _).map _ = PMF.pure _
        rw [PMF.pure_map]; refine congrArg (fun v => PMF.pure (n, v)) (funext fun x => ?_)
        rw [shOf, shownOf_add hs q]
        by_cases c : x = e
        · subst c; simp
        · simp [c, shOf]
      · obtain ⟨n, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
        rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact nodup_add hs q n
/-- The values of the first game's oracles, and of the forger's own. -/
def gP : (z : RangeKeys.Point G) → z.Ans
  | .h x => T (.inl (.h x)) | .g e op => T (.inl (.g e op)) 
  | .coins e => ⟨X.shape e.2.2 (lotIn T e).1, (lotIn T e).2, T (.inl (.coef e))⟩
abbrev Bits (X : Dealing G) := (e : Label G) → (x : Pair) → Giving X e.2.2 x
def gO (B : Bits X) : (z : Own G X) → z.Ans
  | .draw e σ => T (.inr (.base σ e)) | .seed e => T (.inl (.seed e)) | .mask κ i => T (.inl (.mask κ i)) | .bits e x => B e x
def coinsAt (e : Label G) : Coins G := gP T (.coins e)
theorem law_pt (p : O G α) (u) : lawWith (nameHost T) (p.via seededPt) u = (fixed (gP T) p).map (·, u) := by
  induction p with
  | ret x => exact (PMF.pure_map (·, u) x).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    have : lawWith (nameHost T) (seededPt z) u = .pure (gP T z, u) := by
      cases z
      exacts [lawWith_call .., lawWith_call .., (PMF.pure_bind ..).trans (PMF.pure_bind ..)]
    refine (lawWith_seq ..).trans ?_
    rw [this, PMF.pure_bind]; exact ih _
variable (a : Rho × Mat) (sk : Party G → G.Γ.SK)
def evR (B : Bits X) : (y : RangeKeys.Move G ⊕ Own G X) → RangeKeys.State G → PMF (Two RangeKeys.Move.Reply Own.Ans y × RangeKeys.State G)
  | .inl x, s => fixed (gP T) (baseHost a sk x s)
  | .inr z, s => .pure (gO T B z, s)
def notesOf (s : State G) (u : Shown G X) : Notes G X :=
  ⟨fun κ i => if s.1.dealt κ i then some fun b j => if j ∈ G.C then (coinsAt T (κ, i, b)).share j else 0 else none,
    fun κ l => (s.1.proc κ l).deal, s.2, u⟩

/-! ## The notes follow the state -/
theorem fixed_leaves' (g : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) : ∀ x ∈ (fixed g p).support, P x := by
  induction p with
  | ret a => intro x hx; exact ((PMF.mem_support_pure_iff _ _).1 hx) ▸ h
  | draw p k ih => intro x hx; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx; exact ih b (h b) x hb
  | ask z k ih => exact ih _ (h _)
theorem baseHost_ask (κ l x) (s : RangeKeys.State G) : baseHost a sk (.ask κ l x) s =
    if l ∈ G.C then pure (none, s) else (act s κ l a x).via (RangeKeys.real a.2) := by
  simp only [baseHost, RangeKeys.host, via_ite, via_via, via_call, Common.via_pure]; rfl
/-- The dealings and the deals are as they were. -/
def Same (s s' : RangeKeys.State G) : Prop := s'.dealt = s.dealt ∧ ∀ κ l, (s'.proc κ l).deal = (s.proc κ l).deal
theorem same_put {s : RangeKeys.State G} {κ l} {p : Process G} (h : p.deal = (s.proc κ l).deal) : Same s (s.put κ l p) :=
  ⟨rfl, fun κ' l' => by rw [put_proc]; split; exacts [by rename_i c; rw [h, c.1, c.2], rfl]⟩
theorem act_same (s : RangeKeys.State G) (κ l) (x : Ask G) (h1 : x ≠ .deal) (h2 : ∀ d, x ≠ .echoDeal d) :
    Leaves (fun y => Same s y.2) (act s κ l a x) := by
  have o : Same s s := ⟨rfl, fun _ _ => rfl⟩
  cases x with
  | deal => exact absurd rfl h1
  | echoDeal d => exact absurd rfl (h2 d)
  | take i => simp only [act]; split; exacts [leaves_any _ fun _ => same_put rfl, o]
  | give i cm => simp only [act]; show Same _ _; split; exacts [same_put rfl, o]
  | echoPlan π => simp only [act]; show Same _ _; split; exacts [same_put rfl, o]
  | spares => 
    simp only [act]; split
    · split; exacts [leaves_any _ fun _ => o, o]
    · exact o
  | openKey => 
    simp only [act]; split
    · split; exacts [RangeKeys.leaves_map _ fun _ => o, o]
    · exact o
  | «open» v => 
    simp only [act]; split
    · split; exacts [RangeKeys.leaves_map _ fun _ => o, o]
    · exact o
  | request v msg sum => 
    simp only [act]; split
    · split; exacts [leaves_any _ fun _ => same_put rfl, o]
    · exact o
  | vouch ops terms =>
    simp only [act]; split
    · split
      · refine leaves_any _ fun y => ?_
        cases y with
        | none => exact o
        | some pad => exact same_put (p := { s.proc κ l with t := some _ }) rfl
      · exact o
    · exact o
  | answer v ops =>
    simp only [act]; split
    · split
      · cases (s.proc κ l).known v with
        | some c => exact leaves_mono (respond_state ..) fun y hy => hy ▸ o
        | none =>
          refine leaves_any _ fun y => ?_
          cases y with
          | none => exact o
          | some pad =>
            refine leaves_any _ fun c => ?_
            split
            · exact leaves_mono (respond_state ..) fun y hy => hy ▸ same_put rfl
            · exact o
      · exact o
    · exact o
theorem notes_same {s s' : RangeKeys.State G} (h : Same s s') (sc u) : notesOf T (s, sc) u = notesOf T (s', sc) u := by
  simp only [notesOf, h.1, h.2]
theorem see_ok (x : RangeKeys.Move G) (s : State G) (u) : ∀ y ∈ (fixed (gP T) (baseHost a sk x s.1)).support,
    (notesOf T s u).see x y.1 = notesOf T (y.2, s.2) u := by
  have still (p : O G (x.Reply × RangeKeys.State G)) (h : Leaves (fun y => Same s.1 y.2) p)
      (e : ∀ y, (notesOf T s u).see x y = notesOf T s u) : ∀ y ∈ (fixed (gP T) p).support,
      (notesOf T s u).see x y.1 = notesOf T (y.2, s.2) u :=
    fun y hy => (e _).trans (notes_same T (fixed_leaves' _ h y hy) ..)
  have o : Same s.1 s.1 := ⟨rfl, fun _ _ => rfl⟩
  cases x with
  | hash x => exact still _ (leaves_via (P := fun y : _ × _ => Same s.1 y.2) (RangeKeys.leaves_map _ fun _ => o) _) fun _ => rfl
  | commit e op =>
    exact still _ (leaves_via (P := fun y : _ × _ => Same s.1 y.2) (RangeKeys.leaves_map _ fun _ => o) _) fun _ => rfl
  | sign i m =>
    refine still _ (leaves_via ?_ _) fun _ => rfl
    simp only [RangeKeys.host]; split
    exacts [RangeKeys.leaves_map _ fun _ => o, o]
  | ask κ l x =>
    rw [baseHost_ask]
    have no : ∀ y ∈ (fixed (gP T) (pure (none, s.1) : O G (Option x.Value × _))).support,
        (notesOf T s u).see (.ask κ l x) y.1 = notesOf T (y.2, s.2) u := fun y hy => by
      rw [(PMF.mem_support_pure_iff _ _).1 hy]; cases x <;> rfl
    split
    · exact no
    by_cases h1 : x = .deal
    · subst h1
      simp only [act, via_ite]; split
      · exact no
      · rename_i c
        simp only [Common.via_bind, via_each, via_call]
        rw [fixed_each_pure _ (v := fun b => eval (gP T) (sealed a.2 (κ, l, b))) fun _ => rfl,
          fixed_each_pure _ (v := fun b => (coinsAt T (κ, l, b)).share) fun _ => rfl]
        intro y hy
        rw [(PMF.mem_support_pure_iff _ _).1 hy]
        simp only [Notes.see, notesOf]
        congr 1; funext κ' l'
        by_cases e1 : κ' = κ
        · subst e1
          by_cases e2 : l' = l
          · subst e2; simp
          · simp [e2]
        · simp [e1]
    by_cases h2 : ∃ d, x = .echoDeal d
    · obtain ⟨d, rfl⟩ := h2
      simp only [act]; split
      · intro y hy
        rw [(PMF.mem_support_pure_iff _ _).1 hy]
        simp only [Notes.see, notesOf, put_dealt]
        congr 1; funext κ' l'
        rw [put_proc]
        by_cases e1 : κ' = κ
        · subst e1
          by_cases e2 : l' = l
          · subst e2; simp
          · simp [e2]
        · simp [e1]
      · exact no
    · refine still _ (leaves_via (act_same a s.1 κ l x h1 (not_exists.1 h2)) _) fun y => ?_
      cases x <;> first | rfl | exact absurd rfl h1 | exact absurd ⟨_, rfl⟩ h2
end RangeKeys.Full
