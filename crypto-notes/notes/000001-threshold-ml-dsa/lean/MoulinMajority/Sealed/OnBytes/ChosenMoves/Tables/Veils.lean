import MoulinMajority.Sealed.OnBytes.ChosenMoves.Tables.Whole
/-! # The first bytes of a class of hashes come from a mask -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

variable {T : Site} {K : MoulinMajority.Kem} {w : Pinned G}
/-! ## The layer over the box -/
abbrev Pair' (_ : Fun) := Low × Mask
abbrev Boxing (G : Setup) := Prog (Fun ⊕ Octet G) (Two Pair' (Octet.Ans G))
def side (p : Octets G β) : Boxing G β := p.via fun z => .ask (.inr z) .ret
/-- A class of hashes with their committees, and the reading of the other inputs. -/
structure Cloak (G : Setup) where
  (at' : Pinned G → Fun → Option (ℕ × ℕ)) (base : Pinned G → (f : Fun) → Octets G f.Ans)
  hashed : ∀ w f ρ, at' w f = some ρ → base w f = fn f ∧ ∃ y, f = .hash y
  outside : ∀ w f, at' w f = none → ∃ m : f.Ans → f.Ans, base w f = .ask (.inr (.inl f)) fun y => .ret (m y)
  free : ∀ w f, Free' T w f → at' w f = none
variable (C : Cloak (T := T) G)
variable (w) in
def boxFn (f : Fun) : Boxing G f.Ans := match C.at' w f with
  | some ρ => .ask (.inl f) fun y => .ret (masked T f ρ y.1 y.2)
  | none => side (C.base w f)
variable (w) in
def boxed : (z : Asked G) → Boxing G (Asked.Ans G z)
  | .inl (.inr (.inl f)) => boxFn w C f | .inl z => .ask (.inr z) .ret
  | .inr (.inl x) => side (oracle w.1 x.2 x.1) | .inr (.inr y) => boxFn w C (.hash y)
variable (w) in
/-- The reading before the step, and after it. -/
def Cloak.before : (z : Asked G) → Octets G (Asked.Ans G z)
  | .inl (.inr (.inl f)) => C.base w f | .inl z => call z | .inr (.inl x) => oracle w.1 x.2 x.1 | .inr (.inr y) => C.base w (.hash y)
variable (w) in
def Cloak.veil (f : Fun) : Veileds G f.Ans := match C.at' w f with
  | some ρ => .ask (.inl (.inr (.inl f))) fun y => .ask (.inr (lowOf f y)) fun g => .ret (masked T f ρ (lowOf f y) g)
  | none => open' (C.base w f)
variable (w) in
def Cloak.after : (z : Asked G) → Veileds G (Asked.Ans G z)
  | .inl (.inr (.inl f)) => C.veil w f | .inl z => .ask (.inl z) .ret | .inr (.inl x) => open' (oracle w.1 x.2 x.1) | .inr (.inr y) => C.veil w (.hash y)
variable (K) in
def boxing (win : Goal (layered (wire K G)) α) : Common.Layer (Start K G) (Threshold.Move.Reply (S := onBytes K G)) α Unit Pair' Bool where
  σ := Config (onBytes K G) × Pinned G
  Z := Octet G
  V := Octet.Ans G
  ν := Octet.law G
  first _ := drawn K fun y w => pure ((begun (onBytes K G) G.corrupt y).1, (begun (onBytes K G) G.corrupt y).2, w)
  host x s := (fun y => (y.1, y.2, s.2)) <$> answering K s.2 (fun z => boxed s.2 C (.inl z)) (fun z l => (keeping s.2.1 z l).via (boxed s.2 C)) x s.1
  last a s := (fun b => decide b) <$> ending K s.2 (fun z => boxed s.2 C (.inl z)) win a s.1
theorem weigh_box (z : Octet G) (k) : Weigh (fun _ => true) k (boxed w C (.inl z)) (max k 1) := by
  have s (z : Octet G) : Weigh (fun _ : Fun => true) k (.ask (.inr z) .ret : Boxing G _) (max k 1) := ⟨le_max_right .., fun _ => trivial⟩
  rcases z with z | f | x
  · exact s _
  · simp only [boxed, boxFn]; split
    · exact ⟨rfl, le_max_left .., fun _ => trivial⟩
    · next e => obtain ⟨m, u⟩ := C.outside w f e; rw [u]; exact ⟨le_max_right .., fun _ => trivial⟩
  · exact s _
theorem boxing_profile (win : Goal (layered (wire K G)) α) : (boxing K C win).Profile Threshold.Move.isOracle (fun _ => true) (max · 1) := fun x s u => by
  cases x with
  | oracle z => exact ⟨boxed s.2 C (.inl z), Functor.map_map .., weigh_box C z⟩
  | _ => cases u
abbrev below' : Fun ⊕ Octet G → Bool := onBelow fun _ => true
theorem side_calls (p : Octets G β) : Law.Calls below' (side p) 0 := ((runs_any p).via (P' := (below' · = false)) fun _ _ => by exact ⟨rfl, fun _ => trivial⟩).calls
theorem boxFn_calls (f) : Law.Calls below' (boxFn w C f) 1 := by
  unfold boxFn; split
  exacts [⟨le_rfl, fun _ => trivial⟩, Law.calls_mono (side_calls _) (Nat.zero_le _)]
theorem left_calls (z : Octet G) : Law.Calls below' (boxed w C (.inl z)) 1 := by
  rcases z with z | f | x
  exacts [⟨Nat.zero_le _, fun _ => trivial⟩, boxFn_calls C f, ⟨Nat.zero_le _, fun _ => trivial⟩]
theorem order_five (i l x) : Law.Calls (fun _ => true) (ordered K w i l x) 5 := by
  rcases x with c | b
  exacts [trivial, Law.calls_map.2 (order_calls ..)]
def readsTask : Oracle G → Bool | .inr (.context ..) | .inr (.cohort ..) => true | _ => false
theorem serve_counts {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Bool} {c' : Q' → Bool} {η : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (h : ∀ x s, Law.Calls c' (η x s) (c x).toNat) (p : Prog Q R β) : ∀ s n, Law.Calls c p n → Law.Calls c' (p.serve η s) n := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw q k ih => exact fun s n u b m => ih b s n (u b m)
  | ask x k ih => exact fun s n u => calls_le (p := η x s) (h x s) (fun r => ih r.1 r.2 _ (u.2 _)) (by have := u.1; omega)
theorem acting_tasks (W : Wire G) (i s o) : Law.Calls readsTask (acting K W i s o) 2 := by
  rw [acting, Common.serve_via]
  refine serve_counts (c := isTask) (fun x b => ?_) _ _ _ (step_tasks _ o)
  cases x
  case context => exact ⟨le_rfl, fun _ => trivial⟩
  case cohort => exact ⟨le_rfl, fun _ => trivial⟩
  all_goals exact ((runs_real (H := Any) (D := Any) (fun _ _ => trivial) _ _ (by first | exact fun _ _ _ => trivial | exact fun _ _ => trivial | trivial) b).mono
    (fun z u => by rcases z with _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | exact u.elim) fun _ => id).calls
theorem keeping_calls (z l) : Law.Calls below' ((keeping w.1 z l).via (boxed w C)) (readsTask z).toNat := by
  have s {γ} (x) (g : Oracle.Ans G x.1 → γ) : Law.Calls below' ((.ask (.inr (.inl x)) fun y => .ret (g y) : Askeds G γ).via (boxed w C)) 0 :=
    calls_le (m := 0) (side_calls _) (fun _ => trivial) le_rfl
  rcases z with z | _ | _ | _ | _ | _ | ⟨parts, ρ, ρ'⟩ | ⟨y, ρ⟩
  iterate 6 exact s _ _
  all_goals
    rw [keeping]; split_ifs
    exacts [calls_le (m := 0) (boxFn_calls C _) (fun _ => trivial) le_rfl, Law.calls_mono (s _ _) (Nat.zero_le _)]
theorem boxing_own {win : Goal (layered (wire K G)) α} (sw : Seemly K win) {A M} (hM : Common.Sends Threshold.Move.isOracle A M) :
    (boxing K C win).Own Threshold.Move.isOracle below' A (8 * M) := by
  refine (tools.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).2.1 (fun _ m => 8 * m) _ ⟨fun i => Law.spends_of_calls (k := 0) (fun _ _ _ _ _ _ _ _ => trivial) (by omega) fun _ _ l => by omega,
    fun x s m u => Law.spends_of_calls (k := 8) (Law.calls_map.2 ?_) (by omega) fun _ _ l => by omega, fun a s m => Law.calls_mono (n := 0) (Law.calls_map.2 (Law.calls_map.2 ?_)) (Nat.zero_le _)⟩
  · cases x with
    | oracle => exact (u rfl).elim
    | corrupt => trivial
    | ideal => trivial
    | step i run x =>
      refine calls_ite (calls_le (n := 1 * 5) (m := 2) (calls_via (order_five ..) fun z => left_calls C z) (fun o => Law.calls_map.2 ?_) (by omega)) trivial
      exact serve_counts (keeping_calls C) _ _ _ (acting_tasks ..)
  · obtain ⟨p, e⟩ := sw.calls a (RealKem.plain (asRead s.1))
    rw [e, Common.via_via, Common.via_via]
    exact ((runs_any p).via (P' := (below' · = false)) fun _ _ => by exact ⟨rfl, fun _ => trivial⟩).calls

/-! ## The box, opened -/
section Opened
variable {Z : Type} {V : Z → Type} (b : (x : Fun) → Prog Z V (Pair' x))
def opened : (y : Fun ⊕ Octet G) → Prog (Octet G ⊕ Z) (Two (Octet.Ans G) V) (Two Pair' (Octet.Ans G) y) | .inl x => second (b x) | .inr z => .ask (.inl z) .ret
theorem serve_opened (p : Boxing G β) : p.serve (Hop.under (Octet.Ans G) fun x (u : Unit) => (·, u) <$> b x) () = (·, ()) <$> p.via (opened b) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    rcases x with x | z
    · show (second (_ <$> b x) >>= _) = _ <$> (second (b x) >>= _)
      rw [second, Hop.via_map, bind_map_left, _root_.map_bind]; exact congrArg _ (funext ih)
    · exact congrArg (Prog.ask (Sum.inl z)) (funext ih)
theorem box_run (ν : (z : Z) → PMF (V z)) (win : Goal (layered (wire K G)) α) (A) :
    (Hop.box ν () (fun x u => (·, u) <$> b x) fun _ => True).chance ((boxing K C win).run A) =
      (lazy (laws (Octet.law G) ν) (drawn K fun y w => ((kept K w win A y).via (boxed w C)).via (opened b)) (fun _ => none) True).toReal := by
  rw [Hop.box, comp_on, chance_on, ← lazy_decide]
  refine congrArg (fun p => (lazy _ p (fun _ => none) true).toReal) ?_
  refine congrArg (Prog.draw _) (funext fun u => congrArg (Prog.draw _) (funext fun hedge => congrArg (Prog.draw _) (funext fun x => congrArg (Prog.draw _) (funext fun c => ?_))))
  have host : Law.nest (boxing K C win).host (Hop.under (Octet.Ans G) fun x (u : Unit) => (·, u) <$> b x) =
      fun x s => (fun y => (y.1, y.2, s.2)) <$> ((boxing K C win).host x s.1).via (opened b) := funext fun x => funext fun s =>
    (congrArg (Functor.map _) (serve_opened b _)).trans (Functor.map_map ..)
  show (Prog.serve (Law.nest (boxing K C win).host (Hop.under (Octet.Ans G) _)) _ ((_, _), ()) >>= _) = _
  rw [host]
  erw [serve_beside fun _ x s => ((boxing K C win).host x s).via (opened b)]
  erw [← Hop.via_serve (opened b) (boxing K C win).host, bind_map_left]
  show (Prog.via _ (Prog.serve (fun x (s : _ × _) => (fun y => (y.1, y.2, s.2)) <$> answering K s.2 _ _ x s.1) _ (_, _)) >>= _) = _
  rw [serve_beside fun w => answering K w (fun z => boxed w C (.inl z)) fun z l => (keeping w.1 z l).via (boxed w C), Hop.via_map]
  erw [bind_map_left]
  show _ = (fun b => decide b) <$> ((kept K (RealKem.publicKeys K x, c) win A _).via (boxed _ C)).via (opened b)
  rw [wholly_via, show (fun z => Prog.via (boxed (RealKem.publicKeys K x, c) C) (.ask (.inl z) .ret : Askeds G _)) = fun z => boxed (RealKem.publicKeys K x, c) C (.inl z) from
    funext fun z => bind_pure (boxed _ C (.inl z)), wholly, Hop.via_bind, _root_.map_bind]
  refine congrArg _ (funext fun r => ?_)
  refine (congrArg (· >>= _) (serve_opened b _)).trans ?_
  erw [bind_map_left]
  show (Prog.via (opened b) ((fun b => decide b) <$> ending K _ _ win r.1 r.2) >>= _) = _
  rw [Hop.via_map]
  erw [bind_map_left]
  rw [map_eq_pure_bind]
  exact congrArg _ (funext fun _ => by simp only [decide_true, Bool.and_true]; rfl)
end Opened

/-! ## The two worlds -/
variable (T) in
/-- A string from its last bytes and its mask. -/
def joined (ρ : ℕ × ℕ) : Low × Mask ≃ Dig where
  toFun y := fun k => (T.top y.2 ⟨List.ofFn y.1, 0, ρ.1, ρ.2⟩ ++ List.ofFn y.1).getD k 0
  invFun y := (fun k => y ⟨k + 2, by omega⟩, ![T.index ρ.1 ^^^ y 0, T.index ρ.2 ^^^ y 1])
  left_inv y := Prod.ext (funext fun k => (List.getD_eq_getElem (List.ofFn y.1) 0 (by rw [List.length_ofFn]; exact k.2)).trans (List.getElem_ofFn ..)) (funext fun k => by
    fin_cases k <;> exact Fin.ext (by simp [Site.top, Fin.xor_val_of_two_pow (w := 8)]))
  right_inv y := funext fun ⟨k, h⟩ => by
    rcases k with _ | _ | k
    · exact Fin.ext (by simp [Site.top, Fin.xor_val_of_two_pow (w := 8)])
    · exact Fin.ext (by simp [Site.top, Fin.xor_val_of_two_pow (w := 8)])
    · exact (List.getD_eq_getElem (List.ofFn fun k : Fin 62 => y ⟨k + 2, by omega⟩) 0 (by rw [List.length_ofFn]; omega)).trans (List.getElem_ofFn ..)
abbrev Paired (G : Setup) : Octet G ⊕ Fun → Type := Two (Octet.Ans G) Pair'
def placeAt (f : Fun) : Option (ℕ × ℕ) → Octet G ⊕ Fun | some _ => .inr f | none => .inl (.inr (.inl f))
variable (w) in
def moved : Octet G → Octet G ⊕ Fun | .inr (.inl f) => placeAt f (C.at' w f) | z => .inl z
theorem moved_inj : Injective (moved w C) := fun a b e => by
  have back (z : Octet G) : Sum.elim id (fun f => .inr (.inl f)) (moved w C z) = z := by
    rcases z with z | f | z
    exacts [rfl, by rw [moved]; cases C.at' w f <;> rfl, rfl]
  rw [← back a, e, back]
theorem hash_law {f} {ρ} (e : C.at' w f = some ρ) : (unif Dig).map (fun y => ofBytes f (nth y)) = f.law := by
  obtain ⟨y, rfl⟩ := (C.hashed w f ρ e).2
  exact (congrArg (PMF.map · _) (funext fun y => funext fun k => dif_pos k.2)).trans (PMF.map_id _)
/-- Reads a cell at its new place, where the value v stands for a string. -/
def rereading {Z : Type} {V : Z → Type} (put : (z : Octet G) → Prog Z V (Octet.Ans G z)) (task : (f : Fun) → ℕ × ℕ → Prog Z V f.Ans) : (z : Octet G) → Prog Z V (Octet.Ans G z)
  | .inr (.inl f) => (C.at' w f).elim (put _) (task f) | z => put z
section Cast
variable {Y : Type} [Fintype Y] [Nonempty Y] (m : ℕ × ℕ → Y → Dig)
def castAt (f : Fun) : (o : Option (ℕ × ℕ)) → Two (Octet.Ans G) (fun _ : Fun => Y) (placeAt f o) → f.Ans | some ρ => fun y => ofBytes f (nth (m ρ y)) | none => id
variable (w) in
def castTo : (z : Octet G) → Two (Octet.Ans G) (fun _ : Fun => Y) (moved w C z) → Octet.Ans G z | .inl _ => id | .inr (.inr _) => id | .inr (.inl f) => castAt m f _
theorem cast_law (hm : ∀ ρ, (unif Y).map (m ρ) = unif Dig) (z) : (laws (Octet.law G) (fun _ => unif Y) (moved w C z)).map (castTo w C m z) = Octet.law G z := by
  rcases z with z | f | z
  · exact PMF.map_id _
  · have (o) (e : C.at' w f = o) : (laws (Octet.law G) (fun _ => unif Y) (placeAt f o)).map (castAt m f o) = f.law := by
      cases o
      exacts [PMF.map_id _, (PMF.map_comp (m _) (unif Y) fun y => ofBytes f (nth y)).symm.trans ((congrArg (PMF.map _) (hm _)).trans (hash_law C e))]
    exact this _ rfl
  · exact PMF.map_id _
omit [Fintype Y] [Nonempty Y] in
theorem cast_read {Z : Type} {V : Z → Type} (r : (z : Octet G ⊕ Fun) → Prog Z V (Two (Octet.Ans G) (fun _ : Fun => Y) z)) (z) : castTo w C m z <$> r (moved w C z) =
    rereading (w := w) C (fun z => r (.inl z)) (fun f ρ => (fun y => ofBytes f (nth (m ρ y))) <$> r (.inr f)) z := by
  rcases z with z | f | z
  · exact LawfulFunctor.id_map _
  · show castAt m f (C.at' w f) <$> r (placeAt f (C.at' w f)) = (C.at' w f).elim _ _
    cases C.at' w f
    exacts [LawfulFunctor.id_map _, rfl]
  · exact LawfulFunctor.id_map _
end Cast
theorem reading_less {Z : Type} {V : Z → Type} {put : (z : Octet G) → Prog Z V (Octet.Ans G z)} {task} {p : Octets G β} (u : Runs (fun z => ∀ f, z = .inr (.inl f) → C.at' w f = none) Any p) :
    p.via (rereading (w := w) C put task) = p.via put := u.congr fun z e => by
  rcases z with z | f | z
  exacts [rfl, by simp only [rereading, e f rfl]; rfl, rfl]
theorem base_less {f} (e : C.at' w f = none) : Runs (fun z => ∀ f, z = .inr (.inl f) → C.at' w f = none) Any (C.base w f) := by
  obtain ⟨m, u⟩ := C.outside w f e; rw [u]; exact ⟨fun _ v => by cases v; exact e, fun _ => trivial⟩
theorem oracle_less {z top} (e : Sorted w (.inr (.inl (z, top)))) : Runs (fun z => ∀ f, z = .inr (.inl f) → C.at' w f = none) Any (oracle w.1 top z) :=
  (taskless_oracle (T := T) e).mono (fun _ u f v => C.free w f (u f v)) fun _ => id
/-- In world false the run is that before the step. -/
theorem false_run {P : Askeds G Prop} (h : Runs (Sorted w) Any P) :
    lazy (laws (Octet.law G) fun _ => unif (Low × Mask)) ((P.via (boxed w C)).via (opened call)) (fun _ => none) = lazy (Octet.law G) (P.via (C.before w)) fun _ => none := by
  rw [← tools.tables.1 _ _ _ _ _ _ _ (moved w C) (castTo w C (joined T ·)) (P.via (C.before w)) (moved_inj C) (cast_law C _ fun ρ => unif_map_equiv _), Common.via_via, Common.via_via,
    funext (cast_read (w := w) C (joined T ·) call)]
  refine congrArg (lazy _ · _) (h.congr fun z e => ?_)
  have less {γ} {p : Octets G γ} (u : Runs (fun z => ∀ f, z = .inr (.inl f) → C.at' w f = none) Any p) {task} :
      (side p).via (opened call) = p.via (rereading (w := w) C (fun z => call (R := Paired G) (.inl z)) task) := by
    rw [reading_less C u, side, Common.via_via]; rfl
  have task (f) : (boxFn w C f).via (opened call) = (C.base w f).via (rereading (w := w) C (fun z => call (R := Paired G) (.inl z))
      fun f ρ => (fun y => ofBytes f (nth (joined T ρ y))) <$> call (R := Paired G) (.inr f)) := by
    cases e : C.at' w f with
    | none => simp only [boxFn, e]; exact less (base_less C e)
    | some ρ =>
      obtain ⟨u, y, rfl⟩ := C.hashed w f ρ e
      rw [u]
      show _ = rereading C _ _ (.inr (.inl _)) >>= _
      simp only [rereading, boxFn, e, Option.elim]
      exact congrArg (Prog.ask (Sum.inr (Fun.hash y))) (funext fun y => congrArg Prog.ret (funext fun k => (show nth (joined T ρ y) k = joined T ρ y k from dif_pos k.2).symm))
  rcases z with (z | f | z) | x | y
  exacts [rfl, task f, rfl, less (oracle_less C e), task _]
abbrev Third (G : Setup) : (Octet G ⊕ Fun) ⊕ Low → Type := Two (Two (Octet.Ans G) fun _ => Dig) fun _ => Mask
abbrev Inside (G : Setup) : Octet G ⊕ Fun ⊕ Unit × Low → Type := Two (Octet.Ans G) (SmallRange.Cell Fun Low fun _ : Unit => Mask)
def lower' (y : Dig) : Low := fun k => y ⟨k + 2, by omega⟩
theorem lower_law : (unif Dig).map lower' = unif Low := by
  let T : Site := ⟨fun _ => 0⟩
  rw [← unif_map_equiv (joined T (0, 0)), PMF.map_comp]
  have : lower' ∘ joined T (0, 0) = Prod.fst := funext fun y => congrArg Prod.fst ((joined T (0, 0)).left_inv y)
  rw [this]; exact Ladder.unif_fst
/-- In world true the first bytes come from the mask. -/
theorem true_run {P : Askeds G Prop} (h : Runs (Sorted w) Any P) :
    lazy (V := Inside G) (laws (Octet.law G) fun | .inl _ => unif Low | .inr _ => unif Mask) ((P.via (boxed w C)).via (opened (SmallRange.factored fun _ => ()))) (fun _ => none) =
      lazy (Veiled.law G) (P.via (C.after w)) fun _ => none := by
  let ν : (z : (Octet G ⊕ Fun) ⊕ Low) → PMF (Third G z) := laws (laws (Octet.law G) fun _ => unif Dig) fun _ => unif Mask
  let e : Octet G ⊕ Fun ⊕ Unit × Low → (Octet G ⊕ Fun) ⊕ Low := fun | .inl z => .inl (.inl z) | .inr (.inl f) => .inl (.inr f) | .inr (.inr y) => .inr y.2
  let m : (z : Octet G ⊕ Fun ⊕ Unit × Low) → Third G (e z) → Inside G z := fun | .inl _ => id | .inr (.inl _) => lower' | .inr (.inr _) => id
  let m' : (z : Veiled G) → Third G (Sum.map (moved w C) id z) → Veiled.Ans G z := fun | .inl z => castTo w C (fun _ => id) z | .inr _ => id
  rw [← tools.tables.1 _ _ _ _ _ _ ν e m _ (fun a b c => by rcases a with a | a | a <;> rcases b with b | b | b <;> simp_all [e, Prod.ext_iff])
      (fun z => by rcases z with z | f | y; exacts [PMF.map_id _, lower_law, PMF.map_id _]),
    ← tools.tables.1 _ _ _ _ _ (Veiled.law G) ν (Sum.map (moved w C) id) m' _ (Sum.map_injective.2 ⟨(moved_inj C), injective_id⟩)
      (fun z => by rcases z with z | y; exacts [cast_law C _ (fun _ => PMF.map_id _) z, PMF.map_id _]),
    Common.via_via, Common.via_via, Common.via_via]
  refine congrArg (lazy _ · _) (h.congr fun z u => ?_)
  have left (z : Octet G) := cast_read (w := w) C (fun _ => id) (fun z => call (R := Third G) (.inl z)) z
  have less {γ} {p : Octets G γ} (u : Runs (fun z => ∀ f, z = .inr (.inl f) → C.at' w f = none) Any p) : (side p).via (fun x => (opened (SmallRange.factored fun _ => ()) x).via fun z => m z <$> call (e z)) =
      (open' p).via fun z => m' z <$> call (R := Third G) (Sum.map (moved w C) id z) := by
    rw [side, open', Common.via_via, Common.via_via]
    refine Eq.trans ?_ ((reading_less C u).symm.trans (congrArg p.via (funext fun z => ((bind_pure _).trans (left z)).symm)))
    rfl
  have task (f) : (boxFn w C f).via (fun x => (opened (SmallRange.factored fun _ => ()) x).via fun z => m z <$> call (e z)) =
      (C.veil w f).via fun z => m' z <$> call (R := Third G) (Sum.map (moved w C) id z) := by
    unfold boxFn Cloak.veil
    cases u : C.at' w f with
    | none => exact less (base_less C u)
    | some ρ =>
      obtain ⟨x, rfl⟩ := (C.hashed w f ρ u).2
      show _ = (castTo w C (fun _ => id) (.inr (.inl _)) <$> call (R := Third G) (.inl (moved w C _))) >>= _
      rw [left]
      simp only [rereading, u, Option.elim]
      refine congrArg (Prog.ask (R := Third G) (.inl (.inr (Fun.hash x)))) (funext fun y => ?_)
      have : lowOf (Fun.hash x) (ofBytes _ (nth y)) = lower' y := funext fun k => (dif_pos (by omega)).trans (dif_pos (by omega))
      exact Eq.trans rfl (congrArg (fun l : Low => (Prog.ask (R := Third G) (.inr l) fun g => .ret (masked T (Fun.hash x) ρ l g))) this.symm)
  rcases z with (z | f | z) | x | parts
  exacts [rfl, task f, rfl, less (oracle_less C u), task _]
set_option exponentiation.threshold 600 in
theorem card_low : 2 ^ 496 ≤ Fintype.card Low := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
theorem false_eq (win : Goal (layered (wire K G)) α) (A) : (factoring Low (fun _ : Unit => Mask) (fun _ : Fun => ()) false).chance ((boxing K C win).run A) =
    (keptGame K win (Octet.law G) fun w => C.before w).chance A := by
  rw [chance_kept, ← drawn_eq fun y w => false_run C (sorted_kept win A y)]
  exact box_run C call _ win A
theorem true_eq (win : Goal (layered (wire K G)) α) (A) : (factoring Low (fun _ : Unit => Mask) (fun _ : Fun => ()) true).chance ((boxing K C win).run A) =
    (keptGame K win (Veiled.law G) fun w => C.after w).chance A := by
  rw [chance_kept, ← drawn_eq fun y w => true_run C (sorted_kept win A y)]
  refine (box_run C (V := SmallRange.Cell Fun Low fun _ : Unit => Mask) (fun x => SmallRange.factored (fun _ => ()) x) _ win A).trans ?_
  refine congrArg (fun ν => (lazy (V := Inside G) (laws (Octet.law G) ν) _ (fun _ => none) True).toReal) (funext fun z => ?_)
  cases z <;> rfl
theorem veils_at {win : Goal (layered (wire K G)) α} {v : Gains} {M A} (N : ℕ) (pos : 0 < N) (le : N ≤ Fintype.card Low) (sw : Seemly K win)
    (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (keptGame K win (Octet.law G) fun w => C.before w).chance A ≤ (keptGame K win (Veiled.law G) fun w => C.after w).chance A + v.factor 1 (8 * M) N := by
  have g := (tools.passes _ _ _ _ _ _ _ _ (boxing K C win) _ _ _ (boxing_profile C win)).1
    ⟨(⟨⟨([], ()), []⟩, fun _ => ((((0, 0), {}), { seed := 0, pk := fun _ => [] }), [], []), fun _ => []⟩, fun _ => [], fun _ => 0)⟩ A v _ (boxing_own C sw hM) hv
  have k := tools.factors Fun Unit Low (fun _ => Mask) (fun _ => ()) ((boxing K C win).run A) _ N false pos le g
  rw [← false_eq C, ← true_eq C]
  refine k.trans_eq (congrArg _ ?_)
  simp only [Gains.under, max_self, one_mul, zero_add]
variable (T) in
/-- The hashes of tasks, under the first mask. -/
def tasks (G : Setup) : Cloak (T := T) G where
  at' := taskAt T
  base w f := pinLeft T w (.inr (.inl f))
  hashed w f ρ e := by obtain ⟨parts, -, rfl, -⟩ := task_form e; exact ⟨pin_task, _, rfl⟩
  outside w f _ := by rw [pinLeft]; cases cohortAt w.1 f; exacts [⟨id, rfl⟩, ⟨_, rfl⟩]
  free _ _ h := h.1
set_option exponentiation.threshold 600 in
theorem veils : Veils := fun G T K _ win _ _ A sw hv hM => by
  have a : asBytes T = fun w => (tasks T G).before w := funext fun w => funext fun z => by rcases z with (z | f | z) | x | y <;> rfl
  have b : asVeiled T = fun w => (tasks T G).after w := funext fun w => funext fun z => by rcases z with (z | f | z) | x | y <;> rfl
  rw [a, b]; exact veils_at (tasks T G) _ (Nat.two_pow_pos _) card_low sw hv hM
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
