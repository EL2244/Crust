import MoulinMajority.Sealed.OnBytes.Moves.Tables.Whole
/-! # The first bytes of hashes of tasks come from a mask -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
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
variable (T w) in
def boxFn (f : Fun) : Boxing G f.Ans := match taskAt w f with
  | some ρ => .ask (.inl f) fun y => .ret (masked T f ρ y.1 y.2)
  | none => side (pinLeft T w (.inr (.inl f)))
variable (T w) in
def boxed : (z : Kept G) → Boxing G (Kept.Ans G z)
  | .inl (.inr (.inl f)) => boxFn T w f | .inl z => .ask (.inr z) .ret
  | .inr (.inl x) => side ((T.oracle w.1 w.cx x.2 x.1).via (pinLeft T w)) | .inr (.inr parts) => boxFn T w (hashIn "task" parts)
variable (T K) in
def boxing (win : Goal (layered (wire G)) α) : Common.Layer (Start T K G) (Threshold.Move.Reply (S := onBytes T K G)) α Unit Pair' Bool where
  σ := Config (onBytes T K G) × Pinned G
  Z := Octet G
  V := Octet.Ans G
  ν := Octet.law G
  first _ := drawn T K fun y w => pure ((begun (onBytes T K G) G.corrupt y).1, (begun (onBytes T K G) G.corrupt y).2, w)
  host x s := (fun y => (y.1, y.2, s.2)) <$> answering T K s.2 (fun z => boxed T s.2 (.inl z)) (fun z l => (keeping s.2 z l).via (boxed T s.2)) x s.1
  last a s := (fun b => decide b) <$> ending T K s.2 (fun z => boxed T s.2 (.inl z)) win a s.1
theorem weigh_box (z : Octet G) (k) : Weigh (fun _ => true) k (boxed T w (.inl z)) (max k 1) := by
  have s (z : Octet G) : Weigh (fun _ : Fun => true) k (.ask (.inr z) .ret : Boxing G _) (max k 1) := ⟨le_max_right .., fun _ => trivial⟩
  rcases z with z | f | x
  · exact s _
  · simp only [boxed, boxFn]; split
    · exact ⟨rfl, le_max_left .., fun _ => trivial⟩
    · rw [pinLeft]; split_ifs
      exacts [trivial, s _]
  · exact s _
theorem boxing_profile (win : Goal (layered (wire G)) α) : (boxing T K win).Profile Threshold.Move.isOracle (fun _ => true) (max · 1) := fun x s u => by
  cases x with
  | oracle z => exact ⟨boxed T s.2 (.inl z), Functor.map_map .., weigh_box z⟩
  | _ => cases u
abbrev below' : Fun ⊕ Octet G → Bool := onBelow fun _ => true
theorem side_calls (p : Octets G β) : Law.Calls below' (side p) 0 := ((runs_any p).via (P' := (below' · = false)) fun _ _ => by exact ⟨rfl, fun _ => trivial⟩).calls
theorem boxFn_calls (f) : Law.Calls below' (boxFn T w f) 1 := by
  unfold boxFn; split
  exacts [⟨le_rfl, fun _ => trivial⟩, Law.calls_mono (side_calls _) (Nat.zero_le _)]
theorem left_calls (z : Octet G) : Law.Calls below' (boxed T w (.inl z)) 1 := by
  rcases z with z | f | x
  exacts [⟨Nat.zero_le _, fun _ => trivial⟩, boxFn_calls f, ⟨Nat.zero_le _, fun _ => trivial⟩]
theorem order_three (i l x) : Law.Calls (fun _ => true) (ordered w i l x) 3 := by
  have k (key) (g : Bytes → Order G) : Law.Calls (fun _ => true) (g <$> keyHash (G := G) key) 3 := ⟨(by decide : 1 ≤ 3), fun _ => ⟨(by decide : 1 ≤ 2), fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
  have s (p parts s key joins ρ ρ') : Law.Calls (fun _ => true) (startOn (G := G) w.1 i p parts s key joins ρ ρ') 3 := by
    refine calls_ite ?_ trivial
    split
    exacts [trivial, k .., k .., trivial]
  rcases x with c | ⟨p, task, period, seed, joins⟩ | _ | ⟨_, _ | _ | _ | _ | _⟩ | _
  · trivial
  · exact Law.calls_map.2 (s ..)
  any_goals trivial
  exact ⟨(by decide : 1 ≤ 3), fun _ => trivial⟩
def readsTask : Oracle G → Bool | .inr (.context ..) => true | _ => false
theorem serve_counts {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Bool} {c' : Q' → Bool} {η : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (h : ∀ x s, Law.Calls c' (η x s) (c x).toNat) (p : Prog Q R β) : ∀ s n, Law.Calls c p n → Law.Calls c' (p.serve η s) n := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw q k ih => exact fun s n u b m => ih b s n (u b m)
  | ask x k ih => exact fun s n u => calls_le (p := η x s) (h x s) (fun r => ih r.1 r.2 _ (u.2 _)) (by have := u.1; omega)
theorem acting_tasks (W : Wire G) (i s o) : Law.Calls readsTask (acting K W i s o) 1 := by
  rw [acting, Common.serve_via]
  refine serve_counts (c := isTask) (fun x b => ?_) _ _ _ (step_tasks _ o)
  cases x
  case context => exact ⟨le_rfl, fun _ => trivial⟩
  all_goals exact ((runs_real (H := Any) _ _ (by first | exact fun _ _ _ => trivial | exact fun _ _ => trivial | trivial) b).mono
    (fun z u => by rcases z with _ | _ | _ | _ | _ | _ | _ <;> first | rfl | exact u.elim) fun _ => id).calls
theorem keeping_calls (z l) : Law.Calls below' ((keeping w z l).via (boxed T w)) (readsTask z).toNat := by
  have s {γ} (x) (g : Oracle.Ans G x.1 → γ) : Law.Calls below' ((.ask (.inr (.inl x)) fun y => .ret (g y) : Kepts G γ).via (boxed T w)) 0 :=
    calls_le (m := 0) (side_calls _) (fun _ => trivial) le_rfl
  rcases z with z | _ | _ | _ | _ | _ | ⟨parts, ρ, ρ'⟩
  iterate 6 exact s _ _
  rw [keeping]; split_ifs
  exacts [calls_le (m := 0) (boxFn_calls _) (fun _ => trivial) le_rfl, Law.calls_mono (s _ _) (Nat.zero_le _)]
theorem boxing_own {win : Goal (layered (wire G)) α} (sw : Seemly K win) {A M} (hM : Common.Sends Threshold.Move.isOracle A M) :
    (boxing T K win).Own Threshold.Move.isOracle below' A (4 * M) := by
  refine (tools.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).2.1 (fun _ m => 4 * m) _ ⟨fun i => Law.spends_of_calls (k := 0) (fun _ _ _ _ _ _ _ _ => trivial) (by omega) fun _ _ l => by omega,
    fun x s m u => Law.spends_of_calls (k := 4) (Law.calls_map.2 ?_) (by omega) fun _ _ l => by omega, fun a s m => Law.calls_mono (n := 0) (Law.calls_map.2 (Law.calls_map.2 ?_)) (Nat.zero_le _)⟩
  · cases x with
    | oracle => exact (u rfl).elim
    | corrupt => trivial
    | ideal => trivial
    | step i run x =>
      refine calls_ite (calls_le (n := 1 * 3) (m := 1) (calls_via (order_three ..) fun z => left_calls z) (fun o => Law.calls_map.2 ?_) le_rfl) trivial
      exact serve_counts keeping_calls _ _ _ (acting_tasks ..)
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
theorem box_run (ν : (z : Z) → PMF (V z)) (win : Goal (layered (wire G)) α) (A) :
    (Hop.box ν () (fun x u => (·, u) <$> b x) fun _ => True).chance ((boxing T K win).run A) =
      (lazy (laws (Octet.law G) ν) (drawn T K fun y w => ((kept T K w win A y).via (boxed T w)).via (opened b)) (fun _ => none) True).toReal := by
  rw [Hop.box, comp_on, chance_on, ← lazy_decide]
  refine congrArg (fun p => (lazy _ p (fun _ => none) true).toReal) ?_
  refine congrArg (Prog.draw _) (funext fun u => congrArg (Prog.draw _) (funext fun hedge => congrArg (Prog.draw _) (funext fun x => congrArg (Prog.draw _) (funext fun c => ?_))))
  have host : Law.nest (boxing T K win).host (Hop.under (Octet.Ans G) fun x (u : Unit) => (·, u) <$> b x) =
      fun x s => (fun y => (y.1, y.2, s.2)) <$> ((boxing T K win).host x s.1).via (opened b) := funext fun x => funext fun s =>
    (congrArg (Functor.map _) (serve_opened b _)).trans (Functor.map_map ..)
  show (Prog.serve (Law.nest (boxing T K win).host (Hop.under (Octet.Ans G) _)) _ ((_, _), ()) >>= _) = _
  rw [host]
  erw [serve_beside fun _ x s => ((boxing T K win).host x s).via (opened b)]
  erw [← Hop.via_serve (opened b) (boxing T K win).host, bind_map_left]
  show (Prog.via _ (Prog.serve (fun x (s : _ × _) => (fun y => (y.1, y.2, s.2)) <$> answering T K s.2 _ _ x s.1) _ (_, _)) >>= _) = _
  rw [serve_beside fun w => answering T K w (fun z => boxed T w (.inl z)) fun z l => (keeping w z l).via (boxed T w), Hop.via_map]
  erw [bind_map_left]
  show _ = (fun b => decide b) <$> ((kept T K (RealKem.publicKeys K x, c) win A _).via (boxed T _)).via (opened b)
  rw [wholly_via, show (fun z => Prog.via (boxed T (RealKem.publicKeys K x, c)) (.ask (.inl z) .ret : Kepts G _)) = fun z => boxed T (RealKem.publicKeys K x, c) (.inl z) from
    funext fun z => bind_pure (boxed T _ (.inl z)), wholly, Hop.via_bind, _root_.map_bind]
  refine congrArg _ (funext fun r => ?_)
  refine (congrArg (· >>= _) (serve_opened b _)).trans ?_
  erw [bind_map_left]
  show (Prog.via (opened b) ((fun b => decide b) <$> ending T K _ _ win r.1 r.2) >>= _) = _
  rw [Hop.via_map]
  erw [bind_map_left]
  rw [map_eq_pure_bind]
  exact congrArg _ (funext fun _ => by simp only [decide_true, Bool.and_true]; rfl)
end Opened

/-! ## The two worlds -/
variable (T) in
/-- A string from its last bytes and its mask. -/
def joined (ρ : ℕ × ℕ) : Low × Mask ≃ Dig where
  toFun y := fun k => (T.top y.2 ⟨List.ofFn y.1, ρ.1, ρ.2⟩ ++ List.ofFn y.1).getD k 0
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
def moved : Octet G → Octet G ⊕ Fun | .inr (.inl f) => placeAt f (taskAt w f) | z => .inl z
theorem moved_inj : Injective (moved w) := fun a b e => by
  have back (z : Octet G) : Sum.elim id (fun f => .inr (.inl f)) (moved w z) = z := by
    rcases z with z | f | z
    exacts [rfl, by rw [moved]; cases taskAt w f <;> rfl, rfl]
  rw [← back a, e, back]
theorem hash_law {f} {ρ} (e : taskAt w f = some ρ) : (unif Dig).map (fun y => ofBytes f (nth y)) = f.law := by
  obtain ⟨parts, -, rfl, -⟩ := task_form e
  exact (congrArg (PMF.map · _) (funext fun y => funext fun k => dif_pos k.2)).trans (PMF.map_id _)
/-- Reads a cell at its new place, where the value v stands for a string. -/
def rereading {Z : Type} {V : Z → Type} (put : (z : Octet G) → Prog Z V (Octet.Ans G z)) (task : (f : Fun) → ℕ × ℕ → Prog Z V f.Ans) : (z : Octet G) → Prog Z V (Octet.Ans G z)
  | .inr (.inl f) => (taskAt w f).elim (put _) (task f) | z => put z
section Cast
variable {Y : Type} [Fintype Y] [Nonempty Y] (m : ℕ × ℕ → Y → Dig)
def castAt (f : Fun) : (o : Option (ℕ × ℕ)) → Two (Octet.Ans G) (fun _ : Fun => Y) (placeAt f o) → f.Ans | some ρ => fun y => ofBytes f (nth (m ρ y)) | none => id
variable (w) in
def castTo : (z : Octet G) → Two (Octet.Ans G) (fun _ : Fun => Y) (moved w z) → Octet.Ans G z | .inl _ => id | .inr (.inr _) => id | .inr (.inl f) => castAt m f _
theorem cast_law (hm : ∀ ρ, (unif Y).map (m ρ) = unif Dig) (z) : (laws (Octet.law G) (fun _ => unif Y) (moved w z)).map (castTo w m z) = Octet.law G z := by
  rcases z with z | f | z
  · exact PMF.map_id _
  · have (o) (e : taskAt w f = o) : (laws (Octet.law G) (fun _ => unif Y) (placeAt f o)).map (castAt m f o) = f.law := by
      cases o
      exacts [PMF.map_id _, (PMF.map_comp (m _) (unif Y) fun y => ofBytes f (nth y)).symm.trans ((congrArg (PMF.map _) (hm _)).trans (hash_law e))]
    exact this _ rfl
  · exact PMF.map_id _
omit [Fintype Y] [Nonempty Y] in
theorem cast_read {Z : Type} {V : Z → Type} (r : (z : Octet G ⊕ Fun) → Prog Z V (Two (Octet.Ans G) (fun _ : Fun => Y) z)) (z) : castTo w m z <$> r (moved w z) =
    rereading (w := w) (fun z => r (.inl z)) (fun f ρ => (fun y => ofBytes f (nth (m ρ y))) <$> r (.inr f)) z := by
  rcases z with z | f | z
  · exact LawfulFunctor.id_map _
  · show castAt m f (taskAt w f) <$> r (placeAt f (taskAt w f)) = (taskAt w f).elim _ _
    cases taskAt w f
    exacts [LawfulFunctor.id_map _, rfl]
  · exact LawfulFunctor.id_map _
end Cast
theorem reading_less {Z : Type} {V : Z → Type} {put : (z : Octet G) → Prog Z V (Octet.Ans G z)} {task} {p : Octets G β} (u : Runs (Taskless w) Any p) :
    p.via (rereading (w := w) put task) = p.via put := u.congr fun z e => by
  rcases z with z | f | z
  exacts [rfl, by simp only [rereading, e f rfl]; rfl, rfl]
/-- In world false the run is that on bytes. -/
theorem false_run {P : Kepts G Prop} (h : Runs (Sorted w) Any P) :
    lazy (laws (Octet.law G) fun _ => unif (Low × Mask)) ((P.via (boxed T w)).via (opened call)) (fun _ => none) = lazy (Octet.law G) (P.via (asBytes T w)) fun _ => none := by
  rw [← tools.tables.1 _ _ _ _ _ _ _ (moved w) (castTo w (joined T ·)) (P.via (asBytes T w)) moved_inj (cast_law _ fun ρ => unif_map_equiv _), Common.via_via, Common.via_via,
    funext (cast_read (w := w) (joined T ·) call)]
  refine congrArg (lazy _ · _) (h.congr fun z e => ?_)
  have less {γ} {p : Octets G γ} (u : Runs (Taskless w) Any p) {task} : (side p).via (opened call) = p.via (rereading (w := w) (fun z => call (R := Paired G) (.inl z)) task) := by
    rw [reading_less u, side, Common.via_via]; rfl
  have task (f) (b : (taskAt w f).isSome) : (boxFn T w f).via (opened call) = (fn f).via (rereading (w := w) (fun z => call (R := Paired G) (.inl z))
      fun f ρ => (fun y => ofBytes f (nth (joined T ρ y))) <$> call (R := Paired G) (.inr f)) := by
    obtain ⟨ρ, e⟩ := Option.isSome_iff_exists.1 b
    obtain ⟨parts, -, rfl, -⟩ := task_form e
    show _ = rereading _ _ (.inr (.inl _)) >>= _
    simp only [rereading, boxFn, e, Option.elim]
    exact congrArg (Prog.ask (Sum.inr (hashIn "task" parts))) (funext fun y => congrArg Prog.ret (funext fun k => (show nth (joined T ρ y) k = joined T ρ y k from dif_pos k.2).symm))
  rcases z with (z | f | z) | x | parts
  · rfl
  · cases u : taskAt w f with
    | none => simp only [boxed, boxFn, u]; exact less (taskless_pin fun _ v => by cases v; exact u)
    | some ρ =>
      obtain ⟨parts, b, rfl, -⟩ := task_form u
      exact (task _ (by rw [u]; rfl)).trans (congrArg (Prog.via _) (pin_task b).symm)
  · rfl
  · exact less ((taskless_oracle e).via fun _ => taskless_pin)
  · exact task _ e.2
abbrev Third (G : Setup) : (Octet G ⊕ Fun) ⊕ Low → Type := Two (Two (Octet.Ans G) fun _ => Dig) fun _ => Mask
abbrev Inside (G : Setup) : Octet G ⊕ Fun ⊕ Unit × Low → Type := Two (Octet.Ans G) (SmallRange.Cell Fun Low fun _ : Unit => Mask)
def lower' (y : Dig) : Low := fun k => y ⟨k + 2, by omega⟩
theorem lower_law : (unif Dig).map lower' = unif Low := by
  let T : Site := ⟨fun _ => [], fun _ => 0⟩
  rw [← unif_map_equiv (joined T (0, 0)), PMF.map_comp]
  have : lower' ∘ joined T (0, 0) = Prod.fst := funext fun y => congrArg Prod.fst ((joined T (0, 0)).left_inv y)
  rw [this]; exact Ladder.unif_fst
/-- In world true the first bytes come from the mask. -/
theorem true_run {P : Kepts G Prop} (h : Runs (Sorted w) Any P) :
    lazy (V := Inside G) (laws (Octet.law G) fun | .inl _ => unif Low | .inr _ => unif Mask) ((P.via (boxed T w)).via (opened (SmallRange.factored fun _ => ()))) (fun _ => none) =
      lazy (Veiled.law G) (P.via (asVeiled T w)) fun _ => none := by
  let ν : (z : (Octet G ⊕ Fun) ⊕ Low) → PMF (Third G z) := laws (laws (Octet.law G) fun _ => unif Dig) fun _ => unif Mask
  let e : Octet G ⊕ Fun ⊕ Unit × Low → (Octet G ⊕ Fun) ⊕ Low := fun | .inl z => .inl (.inl z) | .inr (.inl f) => .inl (.inr f) | .inr (.inr y) => .inr y.2
  let m : (z : Octet G ⊕ Fun ⊕ Unit × Low) → Third G (e z) → Inside G z := fun | .inl _ => id | .inr (.inl _) => lower' | .inr (.inr _) => id
  let m' : (z : Veiled G) → Third G (Sum.map (moved w) id z) → Veiled.Ans G z := fun | .inl z => castTo w (fun _ => id) z | .inr _ => id
  rw [← tools.tables.1 _ _ _ _ _ _ ν e m _ (fun a b c => by rcases a with a | a | a <;> rcases b with b | b | b <;> simp_all [e, Prod.ext_iff])
      (fun z => by rcases z with z | f | y; exacts [PMF.map_id _, lower_law, PMF.map_id _]),
    ← tools.tables.1 _ _ _ _ _ (Veiled.law G) ν (Sum.map (moved w) id) m' _ (Sum.map_injective.2 ⟨moved_inj, injective_id⟩)
      (fun z => by rcases z with z | y; exacts [cast_law _ (fun _ => PMF.map_id _) z, PMF.map_id _]),
    Common.via_via, Common.via_via, Common.via_via]
  refine congrArg (lazy _ · _) (h.congr fun z u => ?_)
  have left (z : Octet G) := cast_read (w := w) (fun _ => id) (fun z => call (R := Third G) (.inl z)) z
  have less {γ} {p : Octets G γ} (u : Runs (Taskless w) Any p) : (side p).via (fun x => (opened (SmallRange.factored fun _ => ()) x).via fun z => m z <$> call (e z)) =
      (open' p).via fun z => m' z <$> call (R := Third G) (Sum.map (moved w) id z) := by
    rw [side, open', Common.via_via, Common.via_via]
    refine Eq.trans ?_ ((reading_less u).symm.trans (congrArg p.via (funext fun z => ((bind_pure _).trans (left z)).symm)))
    rfl
  have task (f) : (boxFn T w f).via (fun x => (opened (SmallRange.factored fun _ => ()) x).via fun z => m z <$> call (e z)) =
      (veiledFn T w f).via fun z => m' z <$> call (R := Third G) (Sum.map (moved w) id z) := by
    unfold boxFn veiledFn
    cases u : taskAt w f with
    | none => exact less (taskless_pin (z := .inr (.inl f)) fun _ v => by cases v; exact u)
    | some ρ =>
      obtain ⟨parts, -, rfl, -⟩ := task_form u
      show _ = (castTo w (fun _ => id) (.inr (.inl _)) <$> call (R := Third G) (.inl (moved w _))) >>= _
      rw [left]
      simp only [rereading, u, Option.elim]
      refine congrArg (Prog.ask (R := Third G) (.inl (.inr (hashIn "task" parts)))) (funext fun y => ?_)
      have : lowOf (hashIn "task" parts) (ofBytes _ (nth y)) = lower' y := funext fun k => (dif_pos (by omega)).trans (dif_pos (by omega))
      exact Eq.trans rfl (congrArg (fun l : Low => (Prog.ask (R := Third G) (.inr l) fun g => .ret (masked T (hashIn "task" parts) ρ l g))) this.symm)
  rcases z with (z | f | z) | x | parts
  exacts [rfl, task f, rfl, less ((taskless_oracle u).via fun _ => taskless_pin), task _]
set_option exponentiation.threshold 600 in
theorem card_low : 2 ^ 496 ≤ Fintype.card Low := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
theorem false_eq (win : Goal (layered (wire G)) α) (A) : (factoring Low (fun _ : Unit => Mask) (fun _ : Fun => ()) false).chance ((boxing T K win).run A) =
    (keptGame T K win (Octet.law G) (asBytes T)).chance A := by
  rw [chance_kept, ← drawn_eq fun y w => false_run (sorted_kept win A y)]
  exact box_run call _ win A
theorem true_eq (win : Goal (layered (wire G)) α) (A) : (factoring Low (fun _ : Unit => Mask) (fun _ : Fun => ()) true).chance ((boxing T K win).run A) =
    (keptGame T K win (Veiled.law G) (asVeiled T)).chance A := by
  rw [chance_kept, ← drawn_eq fun y w => true_run (sorted_kept win A y)]
  refine (box_run (V := SmallRange.Cell Fun Low fun _ : Unit => Mask) (fun x => SmallRange.factored (fun _ => ()) x) _ win A).trans ?_
  refine congrArg (fun ν => (lazy (V := Inside G) (laws (Octet.law G) ν) _ (fun _ => none) True).toReal) (funext fun z => ?_)
  cases z <;> rfl
theorem veils_at {win : Goal (layered (wire G)) α} {v : Gains} {M A} (N : ℕ) (pos : 0 < N) (le : N ≤ Fintype.card Low) (sw : Seemly K win)
    (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (keptGame T K win (Octet.law G) (asBytes T)).chance A ≤ (keptGame T K win (Veiled.law G) (asVeiled T)).chance A + v.factor 1 (4 * M) N := by
  have g := (tools.passes _ _ _ _ _ _ _ _ (boxing T K win) _ _ _ (boxing_profile win)).1
    ⟨(⟨⟨([], ()), []⟩, fun _ => ((((0, 0), {}), { seed := 0, pk := fun _ => [] }), []), fun _ => []⟩, fun _ => [], fun _ => 0)⟩ A v _ (boxing_own sw hM) hv
  have k := tools.factors Fun Unit Low (fun _ => Mask) (fun _ => ()) ((boxing T K win).run A) _ N false pos le g
  rw [← false_eq, ← true_eq]
  refine k.trans_eq (congrArg _ ?_)
  simp only [Gains.under, max_self, one_mul, zero_add]
set_option exponentiation.threshold 600 in
theorem veils : Veils := fun _ _ _ _ _ _ _ _ _ sw hv hM => veils_at _ (Nat.two_pow_pos _) card_low sw hv hM
end MoulinMajority.Sealed.OnBytes.Moves.Making
