import Graupel.Proof.Resharing.KeyBase
import Graupel.Statement.Resharing.Reductions
open Common.Hop
/-! # Graupel across resharing: the calls of the key stores one by one, and the games as runs on tables -/
noncomputable section
namespace Graupel.Reshare.Keys
open Classical Function Common Graupel.Proof.Hops.Tool
open Common (Tab avg avg_pure lazyT laws)
open Common.Hop (play)
open Common (Layer Game Nothing Closed)
open Common (via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_via serve_kept serve_then serve_map serve_const map_twice map_done map_then then_map then_assoc pure_then leaves_then)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {CT Q Z Z' α β : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}
  (F : Prims E L kem.CT) (C : Finset (Seat L))

/-! ## The calls -/
abbrev Use (L : Line) (CT : Type) (V : Z → Type) := Name L CT → Option (Site L) → (x : PrfIn CT) → Prog Z V x.Ans
/-- The value of the PRF under a key that is a value or a name. -/
def ev (use : Use L kem.CT V) (k : Hidden L kem.CT) (o : Option (Site L)) (x : PrfIn kem.CT) : Prog Z V x.Ans :=
  k.elim (fun k => pure (F.prf k x)) (use · o x)
def coinOf (g : Named L CT) (i : Party) (me : Number) : Hidden L CT := if me.val < 128 then g.held i else g.hk
abbrev Slot (L : Line) (CT : Type) := CT × Hidden L CT × Seat L
def afterSend (v : Vault L CT) (s : Seat L) (r : ℕ) (k : Number) (y : Slot L CT) (x : PrfIn CT) : Vault L CT :=
  { v with
    ring := update v.ring s { v.ring s with sent := put (v.ring s).sent r k (some y) }
    caps := if s ∉ C ∧ y.2.2 ∉ C then (y.2.2, y.1) :: v.caps else v.caps, coins := x :: v.coins }
def afterLink (v : Vault L CT) (s : Seat L) (r : ℕ) (me k : Number) (tid : Digest) (dest : Seat L) (key : Hidden L CT) :
    Vault L CT :=
  { v with
    ring := update v.ring s { v.ring s with sent := put (v.ring s).sent r k none, made := put (v.ring s).made r k key }
    ends := ((tid, me), s) :: ((tid, k), dest) :: v.ends }
def afterKeep (v : Vault L CT) (s : Seat L) (rid : Digest) (held : Party → Hidden L CT) : Vault L CT :=
  { v with ring := update v.ring s { v.ring s with rid := rid, held := held }, kept := s :: v.kept }
/-- The input of the half that a gives toward b, in the link of me with k. -/
def half (me k : Number) (tid : Digest) (c got : CT) (a b : Number) : PrfIn CT :=
  .pair a b tid (if me < k then c else got) (if me < k then got else c)
def madeName (me k : Number) (tid : Digest) (c got : CT) (side : Option Bool) : Name L CT :=
  .made (min me k) (max me k) tid (if me < k then c else got) (if me < k then got else c) side
variable (level : ℕ) (strict : Bool) (m : Means L kem V)
/-- The two halves of a pair key. -/
def halves (me k : Number) (tid : Digest) (c got : kem.CT) (mine theirs : Hidden L kem.CT) : Prog Z V (Hidden L kem.CT) :=
  ev F m.use mine none (half me k tid c got me k) >>= fun a => ev F m.use theirs none (half me k tid c got k me) >>= fun b =>
    pure (.inl (xor (n := 32) a b))
def linkKey (caps : List (Seat L × kem.CT)) (s : Seat L) (me k : Number) (tid : Digest) (got c : kem.CT) (mine : Hidden L kem.CT) :
    Prog Z V (Hidden L kem.CT) :=
  if 5 ≤ level ∧ mine.isRight ∧ me ≠ k then
    pure (.inr (madeName me k tid c got (if (s, got) ∈ caps then none else some (me < k))))
  else (if 4 ≤ level ∧ (s, got) ∈ caps then pure (.inr (.capsule got)) else .inl <$> m.dec s got) >>= halves F m me k tid c got mine
def keepKey (g : Named L kem.CT) (s : Seat L) (r : ℕ) (rid handle : Digest) (share : RQ) (N : ℕ) (j : Party) :
    Prog Z V (Hidden L kem.CT) :=
  if j = s.2 then
    if 2 ≤ level ∧ s ∉ C then pure (.inr (.coin s handle))
    else .inl <$> ev F m.use g.hk none (.coinKey handle (g.record F C s r rid share N))
  else match g.made r (newNo j), decide (level = 6) with
    | .inr n, true => pure (.inr (.stored n rid (min s.2 j) (max s.2 j)))
    | k, _ => .inl <$> ev F m.use k none (.stored rid (min s.2 j) (max s.2 j))
variable (s : Seat L) (v : Vault L kem.CT)
theorem vault_sign (j x) : vault F C level strict m (s, .sign j x) v =
    (·, v) <$> ev F m.use ((v.ring s).held j) (some (s.1, (v.ring s).rid, min s.2 j, max s.2 j)) (.base x) := rfl
theorem vault_draw (me fresh d view) : vault F C level strict m (s, .draw me fresh d view) v =
    (·, v) <$> ev F m.use (coinOf (v.ring s) s.2 me) none (.draw me fresh d view) := rfl
theorem vault_point (r me k rid pad) : vault F C level strict m (s, .point r me k rid pad) v =
    (·, v) <$> ev F m.use ((v.ring s).made r k) none (.point rid (min me k) (max me k) pad) := rfl
theorem vault_tag (ref x) : vault F C level strict m (s, .tag ref x) v =
    (·, { v with sent := (((v.ring s).key ref).getRight?.map (·, x)).toList ++ v.sent }) <$>
      ev F m.use ((v.ring s).key ref) none (.tag x) := rfl
theorem vault_test (ref x t) : vault F C level strict m (s, .test ref x t) v =
    if strict ∧ ∃ n ∈ ((v.ring s).key ref).getRight?, (n, x) ∉ v.sent then pure (false, v)
    else (fun y => (decide (y = t), v)) <$> ev F m.use ((v.ring s).key ref) none (.tag x) := rfl
theorem vault_send (r me fresh k tid dest) : vault F C level strict m (s, .send r me fresh k tid dest) v =
    (fun y : kem.CT × Key => (y.1, afterSend C v s r k (y.1, if 4 ≤ level ∧ s ∉ C ∧ dest ∉ C then .inr (.capsule y.1) else .inl y.2,
      dest) (.capsule me fresh k tid))) <$> if 3 ≤ level ∧ s ∉ C ∧ dest ∉ C then m.enc dest
      else kem.encaps (m.ek dest) <$> ev F m.use (coinOf (v.ring s) s.2 me) none (.capsule me fresh k tid) := rfl
theorem vault_link (r me k tid got) : vault F C level strict m (s, .link r me k tid got) v =
    (((v.ring s).sent r k).filter fun _ => s ∉ C).elim (pure ((), v)) fun y =>
      (fun key => ((), afterLink v s r me k tid y.2.2 key)) <$> linkKey F level m v.caps s me k tid got y.1 y.2.1 := by
  show Option.elim _ _ _ = _
  congr 1; funext ⟨c, mine, dest⟩
  show _ <$> _ = _ <$> _
  congr 1; unfold linkKey
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  by_cases h : 4 ≤ level ∧ (s, got) ∈ v.caps
  · exact (if_pos h).trans (congrArg (· >>= _) (if_pos h)).symm
  · exact (if_neg h).trans (congrArg (· >>= _) (if_neg h)).symm
theorem vault_keep (r rid handle share N) : vault F C level strict m (s, .keep r rid handle share N) v =
    (fun held => ((), afterKeep v s rid held)) <$> each 128 (keepKey F C level m (v.ring s) s r rid handle share N) := rfl

/-! ## Routes -/
variable (ρ : (z : Z) → Prog Z' V' (V z))
def Means.via : Means L kem V' :=
  ⟨m.ek, fun d => (m.enc d).via ρ, fun d c => (m.dec d c).via ρ, fun n o x => (m.use n o x).via ρ⟩
theorem ev_via (use : Use L kem.CT V) (k o x) : (ev F use k o x).via ρ = ev F (fun n o x => (use n o x).via ρ) k o x := by
  cases k <;> rfl
theorem via_each {n : ℕ} (f : Fin n → Prog Z V α) : (each n f).via ρ = each n fun i => (f i).via ρ := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, Hop.via_bind, ih, Hop.via_pure]
theorem linkKey_via (caps me k tid got c mine) : (linkKey F level m caps s me k tid got c mine).via ρ =
    linkKey F level (Means.via m ρ) caps s me k tid got c mine := by
  simp only [linkKey, halves, via_ite, Hop.via_bind, Hop.via_map, Hop.via_pure, ev_via]; rfl
theorem vault_via (x v) : (vault F C level strict m x v).via ρ = vault F C level strict (Means.via m ρ) x v := by
  obtain ⟨s, x⟩ := x
  cases x
  case link r me k tid got =>
    rw [vault_link, vault_link]
    cases ((v.ring s).sent r k).filter fun _ => s ∉ C
    · rfl
    · simp only [Option.elim, Hop.via_map, linkKey_via]
  case keep r rid handle share N =>
    rw [vault_keep, vault_keep, Hop.via_map, via_each]
    congr 2; funext j; unfold keepKey
    split_ifs
    · rfl
    · rw [Hop.via_map, ev_via]; rfl
    · split
      · rfl
      · rw [Hop.via_map, ev_via]; rfl
  case send => rw [vault_send, vault_send, Hop.via_map, via_ite, Hop.via_map]; erw [ev_via]; rfl
  case test => rw [vault_test, vault_test, via_ite, Hop.via_map]; erw [ev_via]; rfl
  all_goals exact (Hop.via_map ..).trans (congrArg _ (ev_via F ρ ..))

/-! ## Runs -/
abbrev Lasts (L : Line) (kem : Kem) := (Seat L → kem.EK) × (Seat L → Ring kem)
abbrev Asker (L : Line) (kem : Kem) := Issued L kem → Prog (StoreCall L kem.CT) StoreCall.Ans Bool
/-- The caller B on the stores. -/
def storeRun (use : Use L kem.CT V) (fin : Bool → Vault L kem.CT → Bool) (B : Asker L kem) : Prog Z V Bool :=
  closed (rings L kem) >>= fun k => ran (vault F C level strict (means k use)) fin (B (issued C k)) (.start C level k.2)
theorem ran_via {σ : Type} (h : (x : Q) → σ → Prog Z V (R x × σ)) (fin : α → σ → Bool) (p s) :
    (ran h fin p s).via ρ = ran (fun x s => (h x s).via ρ) fin p s := by simp only [ran, Hop.via_bind, Hop.via_serve, Hop.via_pure]
theorem closed_via (p : Closed α) : (closed p : Prog Z V α).via ρ = closed p := by
  rw [closed, via_twice]; congr 1; funext e; exact e.elim
theorem storeRun_via (use fin B) : (storeRun F C level strict use fin B).via ρ =
    storeRun F C level strict (fun n o x => (use n o x).via ρ) fin B := by
  simp only [storeRun, Hop.via_bind, closed_via, ran_via, vault_via]; rfl
theorem stores_run (ν : (z : Z) → PMF (V z)) (use : Use L kem.CT (Two R V)) (fin) (B : Asker L kem) :
    (stores F C ν level strict use fin).run B () = aside ν (storeRun F C level strict use fin B) := by
  unfold Layer.run stores storeRun ran
  dsimp only
  rw [map_then]
  congr 2; funext k
  rw [serve_const fun k => vault F C level strict (means k use), map_then]

/-! ## The tables of the games -/
abbrev Both (L : Line) (CT : Type) := Name L CT ⊕ PrfAsk L CT
abbrev Both.Ans : Both L CT → Type := Two (fun _ => Key) PrfAsk.Ans
def lawL (c : PrfAsk L CT) : PMF c.Ans := c.2.dist
def lawR : (c : Both L CT) → PMF c.Ans := laws (fun _ => unif Key) lawL
/-- Random functions. -/
def useL : Use L CT (PrfAsk.Ans (L := L) (CT := CT)) := fun n _ x => call (n, x)
/-- The PRF under uniform keys at the level, and random functions at other levels. -/
def useR : Use L kem.CT (Both.Ans (L := L) (CT := kem.CT)) := fun n _ x =>
  if n.level = level then (F.prf · x) <$> call (Sum.inl n) else call (Sum.inr (n, x))
def finAt : Bool → Vault L CT → Bool := if level < 3 then fitting else sound
theorem prfs_true (B : Asker L kem) : (prfs F true).chance ((toPrf F C level).run B) =
    (wins lawR (storeRun F C level false (useR F level) (finAt level) B) fun _ => none).toReal := by
  rw [show (toPrf F C level).run B = fun _ => _ from funext fun _ => stores_run ..]
  refine (chance_route (r := fun c : PrfAsk L kem.CT => (F.prf · c.2) <$> call c.1) (fun _ => rfl) _).trans ?_
  rw [storeRun_via]
  congr 3; funext n o x
  simp only [useR, via_ite]; rfl
theorem prfs_false (B : Asker L kem) : (prfs F false).chance ((toPrf F C level).run B) =
    (wins lawL (storeRun F C level false useL (finAt level) B) fun _ => none).toReal := by
  rw [show (toPrf F C level).run B = fun _ => _ from funext fun _ => stores_run ..]
  refine (chance_route (r := fun c : PrfAsk L kem.CT => call c) (fun _ => rfl) _).trans ?_
  let e (c : PrfAsk L kem.CT) : PrfAsk L kem.CT ⊕ PrfAsk L kem.CT := if c.1.level = level then .inl c else .inr c
  have ty (c : PrfAsk L kem.CT) : Two PrfAsk.Ans PrfAsk.Ans (e c) = c.Ans := by unfold e; split_ifs <;> rfl
  rw [← wins_renamed (ν := lawL) (ν' := laws (fun c : PrfAsk L kem.CT => c.2.dist) fun c : PrfAsk L kem.CT => c.2.dist) e
    (fun c => cast (ty c)) (fun a b h => by unfold e at h; split_ifs at h <;> simp_all) (fun c => ?_), storeRun_via, storeRun_via]
  · congr 3; funext n o x
    have (c : PrfAsk L kem.CT) (z) (u : e c = z) (w : Two PrfAsk.Ans PrfAsk.Ans z = c.Ans) :
        cast (ty c) <$> (call (e c) : Prog _ (Two PrfAsk.Ans PrfAsk.Ans) _) = cast w <$> call z := by subst u; rfl
    rw [useL, via_call]
    split_ifs with h
    · exact (this (n, x) (.inl (n, x)) (if_pos h) rfl).symm
    · exact (this (n, x) (.inr (n, x)) (if_neg h) rfl).symm
  · have (z) (u : e c = z) (w : Two PrfAsk.Ans PrfAsk.Ans z = c.Ans) : (laws (fun c : PrfAsk L kem.CT => c.2.dist)
        (fun c : PrfAsk L kem.CT => c.2.dist) (e c)).map (cast (ty c)) = (laws (fun c : PrfAsk L kem.CT => c.2.dist)
        (fun c : PrfAsk L kem.CT => c.2.dist) z).map (cast w) := by subst u; rfl
    by_cases h : c.1.level = level
    · exact (this (.inl c) (if_pos h) rfl).trans (PMF.map_id _)
    · exact (this (.inr c) (if_neg h) rfl).trans (PMF.map_id _)
theorem wins_closed (ν : (z : Z) → PMF (V z)) {W : Empty → Type} (ν₀ : (e : Empty) → PMF (W e)) (p : Prog Empty W Bool) (T T₀) :
    wins ν (p.via (·.elim)) T = wins ν₀ p T₀ := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact (bind_true ..).trans ((congrArg _ (funext ih)).trans (bind_true ..).symm)
  | ask e => exact e.elim
theorem real_eq (fin) (B : Asker L kem) : Game.chance (real F C fin) B =
    (wins lawL (storeRun F C 0 false (V := PrfAsk.Ans (L := L) (CT := kem.CT)) (fun _ _ x => sample x.dist) fin B) fun _ => none).toReal := by
  rw [Game.chance, real, stores_run, chance_closed, ← wins_closed lawL _ _ fun _ => none, via_twice, storeRun_via]
  rfl
def lawS (c : Spot L CT) : PMF c.Ans := c.2.dist
theorem named_eq (stage : ℕ) (fin) (B : Asker L kem) : Game.chance (named F C stage fin) B =
    (wins lawS (storeRun F C 6 (1 ≤ stage) (hidden stage call) fin B) fun _ => none).toReal := by
  rw [Game.chance, named, stores_run, chance_closed, storeRun_via]
  refine congrArg (fun u => (wins lawS (storeRun F C 6 (1 ≤ stage) u fin B) fun _ => none).toReal) ?_
  funext n o x
  exact (via_ite ..).trans (ite_congr rfl (fun _ => via_sample ..) fun _ => via_call ..)

/-! ## Lost states -/
/-- The lists of a vault only grow. -/
def Grown (v w : Vault L CT) : Prop := v.caps <:+ w.caps ∧ v.coins <:+ w.coins ∧ v.ends <:+ w.ends ∧ v.kept <:+ w.kept
theorem vault_grows (x v) : Leaves (fun y => Grown v y.2) (vault F C level strict m x v) := by
  have same : Grown v v := ⟨List.suffix_rfl, List.suffix_rfl, List.suffix_rfl, List.suffix_rfl⟩
  obtain ⟨s, x⟩ := x
  cases x
  case link r me k tid got =>
    rw [vault_link]
    cases ((v.ring s).sent r k).filter fun _ => s ∉ C
    · exact same
    · exact leaves_then (leaves_true _) fun _ _ => ⟨List.suffix_rfl, List.suffix_rfl, List.suffix_append [_, _] _, List.suffix_rfl⟩
  case send =>
    refine leaves_then (leaves_true _) fun _ _ => ⟨?_, List.suffix_cons .., List.suffix_rfl, List.suffix_rfl⟩
    dsimp only; split_ifs; exacts [List.suffix_cons .., List.suffix_rfl]
  case test => rw [vault_test]; split_ifs; exacts [same, leaves_then (leaves_true _) fun _ _ => same]
  case keep => exact leaves_then (leaves_true _) fun _ _ => ⟨List.suffix_rfl, List.suffix_rfl, List.suffix_rfl, List.suffix_cons ..⟩
  all_goals exact leaves_then (leaves_true _) fun _ _ => same
def Clash (v : Vault L CT) : Prop := ¬ (v.caps.map (·.2)).Nodup
variable {v}
theorem Grown.unfit {v w : Vault L CT} (g : Grown v w) (h : ¬ v.Fits) : ¬ w.Fits :=
  fun u => h ⟨u.1.sublist g.2.1.sublist, fun a x b y => u.2.1 a (g.2.2.1.subset x) b (g.2.2.1.subset y),
    u.2.2.sublist g.2.2.2.sublist⟩
theorem Grown.clash {v w : Vault L CT} (g : Grown v w) (h : Clash v) : Clash w := fun u => h (u.sublist (g.1.sublist.map _))
theorem leaves_imp {P P' : α → Prop} {p : Prog Z V α} (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact i a h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun b => ih b (h b)
/-- The state is lost at this level. -/
def Lost (v : Vault L CT) : Prop := ¬ v.Fits ∨ 3 ≤ level ∧ Clash v
theorem lost_stays (l : ℕ) (x v) (h : Lost l v) : Leaves (fun y => Lost l y.2) (vault F C level strict m x v) :=
  leaves_imp (vault_grows F C level strict m x v) fun _ g => h.imp g.unfit (And.imp_right g.clash)
theorem lost_fin (b) (v : Vault L CT) (h : Lost level v) : finAt level b v = false := by
  unfold finAt; split_ifs with l
  · simp [fitting, h.resolve_right fun u => by omega]
  · rcases h with h | h <;> simp [sound, h]
    exact fun _ _ => h.2
end Graupel.Reshare.Keys
