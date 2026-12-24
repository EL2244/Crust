import Graupel.Proof.Resharing.KeyStatic
open Common Common.Hop Graupel.Proof
/-! # Graupel across resharing: the coins and the secrets of capsules -/
noncomputable section
namespace Graupel.Reshare.Keys
open Classical Function Common Graupel.Proof.Hops.Tool
open Common (Tab avg avg_pure Ext)
open Common (Game Layer Closed Nothing)
open Common.Hop (play)
open Graupel.Proof.Text (leaves_then fixed_sample serve_then serve_map serve_const serve_along map_twice map_then then_map then_assoc pure_then bind_done)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {CT Q Z Z' α β τ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

/-! ## A layer with cells of its own over a box with a state -/
def atop (g : (x : Q) → τ → Closed (R x × τ)) : (c : Q ⊕ Z) → τ → Prog Z V (Two R V c × τ)
  | .inl x, t => closed (g x t)
  | .inr z, t => (·, t) <$> call z
theorem closed_self (p : Closed α) : (closed p : Closed α) = p := by
  rw [closed]; exact (congrArg (Prog.via · p) (funext fun e => e.elim)).trans (via_self p)
theorem serve_aside (ν : (z : Z) → PMF (V z)) (ν₀) (g : (x : Q) → τ → Closed (R x × τ)) (K : α × τ → Closed Bool)
    (p : Prog (Q ⊕ Z) (Two R V) α) (T₀) : ∀ T t, wins ν₀ ((Prod.fst <$> p.serve (keeps ν) T).serve g t >>= K) T₀ =
      wins ν (p.serve (atop g) t >>= fun r => closed (K r)) T := by
  induction p with
  | ret a => exact fun T t => (wins_closed ν ν₀ (K (a, t)) T T₀).symm
  | draw q k ih => exact fun T t => (bind_true ..).trans ((congrArg _ (funext fun b => ih b T t)).trans (bind_true ..).symm)
  | ask c k ih =>
    intro T t
    rcases c with x | z
    · show wins ν₀ ((g x t >>= fun r => (Prod.fst <$> (k r.1).serve (keeps ν) T).serve g r.2) >>= K) T₀ =
        wins ν ((closed (g x t) >>= fun r => (k r.1).serve (atop g) r.2) >>= _) T
      rw [then_assoc, then_assoc, wins_first, ← closed_self (g x t), wins_first, closed_self]
      exact congrArg _ (funext fun r => ih _ _ _)
    · show wins ν₀ ((Prod.fst <$> (keeps ν (.inr z) T >>= fun r => (k r.1).serve (keeps ν) r.2)).serve g t >>= K) T₀ =
        wins ν (call z >>= fun v => (k v).serve (atop g) t >>= _) T
      cases h : T z with
      | some v => rw [wins_old h]; simp only [keeps, h]; exact ih v T t
      | none =>
        rw [wins_fill h]; simp only [keeps, h]
        exact (bind_true ..).trans (congrArg _ (funext fun v => (ih v _ t).trans
          (wins_old (set_self T z v) fun v => (k v).serve (atop g) t >>= fun r => closed (K r)).symm))
theorem avg_each (g : (z : Z) → V z) {n : ℕ} {f : Fin n → Prog Z V α} {m : Fin n → α → α → α}
    (h : ∀ i φ, avg (fixed g (f i)) (fun a => avg (fixed g (f i)) fun b => φ (m i a b)) = avg (fixed g (f i)) φ) :
    ∀ φ, avg (fixed g (each n f)) (fun a => avg (fixed g (each n f)) fun b => φ fun i => m i (a i) (b i)) = avg (fixed g (each n f)) φ := by
  induction n with
  | zero => exact fun φ => (avg_pure ..).trans ((avg_pure ..).trans ((congrArg φ (Subsingleton.elim ..)).trans (avg_pure _ φ).symm))
  | succ n ih =>
    intro φ
    simp only [each, fixed_bind, fixed_pure, Hyb.avg_bind', avg_pure]
    refine Eq.trans ?_ (h 0 _)
    refine congrArg _ (funext fun a => (Hyb.avg_comm ..).trans (congrArg _ (funext fun b => ?_)))
    refine Eq.trans ?_ (ih (f := fun i => f i.succ) (m := fun i => m i.succ) (fun i => h i.succ) _)
    refine congrArg _ (funext fun u => congrArg _ (funext fun w => congrArg φ (funext fun i => ?_)))
    cases i using Fin.cases <;> rfl
theorem leaves_each {n : ℕ} {f : Fin n → Prog Z V α} {P : Fin n → α → Prop} (h : ∀ i, Leaves (P i) (f i)) :
    Leaves (fun v => ∀ i, P i (v i)) (each n f) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih => exact leaves_bind (h 0) fun _ a => leaves_bind (ih fun i => h i.succ) fun _ b => Fin.cases a b
theorem Le.fillDraw {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {z} {f : V z → Prog Z' V' β} {p : Prog Z V α} {T T' P}
    (n : T z = none) (h : ∀ v, Le ν ν' p (set T z v) (f v) T' P) : Le ν ν' p T (sample (ν z) >>= f) T' P := fun k k' e => by
  rw [wins_fill n, then_assoc, wins_sample]; exact avg_le_avg fun v _ => h v k k' e

/-! ## The stores over the problem -/
variable (F : Prims E L kem.CT) (C : Finset (Seat L))
theorem vault_serve {level} {H : (c : Z') → τ → Prog Z V (V' c × τ)} {t : τ} {m : Means L kem V'} {m₀ : Means L kem V}
    (use : ∀ n o x, (m.use n o x).serve H t = (·, t) <$> m₀.use n o x)
    (dec : ∀ d ∉ C, ∀ c, (m.dec d c).serve H t = (·, t) <$> m₀.dec d c) (ek : m.ek = m₀.ek) (s x v)
    (no : ∀ r me f j tid dest, x = .send r me f j tid dest → ¬ (3 ≤ level ∧ s ∉ C ∧ dest ∉ C)) :
    (vault F C level false m (s, x) v).serve H t = (·, t) <$> vault F C level false m₀ (s, x) v := by
  have one (k o x) : (ev F m.use k o x).serve H t = (·, t) <$> ev F m₀.use k o x := by cases k; exacts [rfl, use ..]
  have map {α β} {p : Prog Z' V' α} {p₀ : Prog Z V α} (f : α → β) (e : p.serve H t = (·, t) <$> p₀) :
      (f <$> p).serve H t = (·, t) <$> f <$> p₀ := by rw [Text.serve_map, e, map_twice, map_twice]
  have bind {α β} {p : Prog Z' V' α} {p₀ : Prog Z V α} {f : α → Prog Z' V' β} {f₀} (e : p.serve H t = (·, t) <$> p₀)
      (e' : ∀ a, (f a).serve H t = (·, t) <$> f₀ a) : (p >>= f).serve H t = (·, t) <$> (p₀ >>= f₀) := by
    rw [serve_then, e, map_then, then_map]; exact congrArg _ (funext e')
  have all {n} {f : Fin n → Prog Z' V' (Hidden L kem.CT)} {f₀} (e : ∀ i, (f i).serve H t = (·, t) <$> f₀ i) :
      (each n f).serve H t = (·, t) <$> each n f₀ := by
    induction n with
    | zero => rfl
    | succ n ih => exact bind (e 0) fun _ => bind (ih fun i => e i.succ) fun _ => rfl
  cases x
  case send => rw [vault_send, vault_send, if_neg (no _ _ _ _ _ _ rfl), if_neg (no _ _ _ _ _ _ rfl), ek]; exact map _ (map _ (one ..))
  case test => rw [vault_test, vault_test, if_neg (by simp), if_neg (by simp)]; exact map _ (one ..)
  case link r me k tid got =>
    rw [vault_link, vault_link]
    cases e : ((v.ring s).sent r k).filter fun _ => s ∉ C
    · rfl
    refine map _ ?_
    unfold linkKey
    split_ifs
    · rfl
    · rfl
    · exact bind (p := pure _) (p₀ := pure _) rfl fun _ => bind (one ..) fun _ => bind (one ..) fun _ => rfl
    · exact bind (map _ (dec s (by simpa using (Option.filter_eq_some_iff.1 e).2) _)) fun _ => bind (one ..) fun _ => bind (one ..) fun _ => rfl
  case keep =>
    rw [vault_keep, vault_keep]
    refine map _ (all fun j => ?_)
    unfold keepKey
    split_ifs
    · rfl
    · exact map _ (one ..)
    · split; exacts [rfl, map _ (one ..)]
  all_goals exact map _ (one ..)
abbrev Made (L : Line) (CT : Type) := List ((Seat L × CT) × Key)
variable (b : Bool) (k : Lasts L kem) (use : Use L kem.CT V)
def kemMeans (l : Made L kem.CT) : Means L kem V :=
  ⟨k.1, (means k use).enc, fun d c => pure (((l.lookup (d, c)).filter fun _ => !b).getD (kem.decaps (k.2 d).dk c)), use⟩
def kemPlain (x : StoreCall L kem.CT) (s : Vault L kem.CT × Made L kem.CT) : Prog Z V (x.Ans × Vault L kem.CT × Made L kem.CT) :=
  (fun y => (y.1, y.2, s.2)) <$> vault F C 3 false (kemMeans b k use s.2) x s.1
/-- The stores, with the list of the capsules between honest machines and their keys. -/
def kemHost : (x : StoreCall L kem.CT) → Vault L kem.CT × Made L kem.CT → Prog Z V (x.Ans × Vault L kem.CT × Made L kem.CT)
  | (s, .send r me fresh j tid dest), t => if s ∉ C ∧ dest ∉ C then sample (unif Key) >>= fun u =>
      (if b then pure (kem.encaps (k.1 dest) u).2 else sample (unif Key)) >>= fun w => let c := (kem.encaps (k.1 dest) u).1
        pure (c, afterSend C t.1 s r j (c, .inl w, dest) (.capsule me fresh j tid), ((dest, c), w) :: t.2)
      else kemPlain F C b k use (s, .send r me fresh j tid dest) t
  | x, t => kemPlain F C b k use x t
def kemFin (a : Bool) (s : Vault L CT × Made L CT) : Bool := fitting a s.1 && (b || decide (s.2.map (·.1.2)).Nodup)
def kemRun (B : Asker L kem) : Prog Z V Bool :=
  closed (rings L kem) >>= fun k => ran (kemHost F C b k use) (kemFin b) (B (issued C k)) (.start C 3 k.2, [])
theorem kemRun_via (ρ : (z : Z) → Prog Z' V' (V z)) (B) :
    (kemRun F C b use B).via ρ = kemRun F C b (fun n o x => (use n o x).via ρ) B := by
  simp only [kemRun, Hop.via_bind, closed_via, ran_via]
  congr 2; funext k; congr 1; funext ⟨s, x⟩ t
  have plain (x) : (kemPlain F C b k use x t).via ρ = kemPlain F C b k (fun n o x => (use n o x).via ρ) x t := by
    rw [kemPlain, Hop.via_map, vault_via]; rfl
  cases x
  case send => rw [kemHost, kemHost, via_ite, plain]; cases b <;> rfl
  all_goals exact plain _
def kemBox : (x : KemCall L kem.CT) → Pairs L kem × Made L kem.CT → Closed (x.Ans × Pairs L kem × Made L kem.CT)
  | .enc s, t => sample (unif Key) >>= fun u => (if b then pure (kem.encaps (t.1 s.1 s.2).1 u).2 else sample (unif Key)) >>= fun w =>
      pure (((kem.encaps (t.1 s.1 s.2).1 u).1, w), t.1, ((s, (kem.encaps (t.1 s.1 s.2).1 u).1), w) :: t.2)
  | .dec s c, t => pure (((t.2.lookup (s, c)).filter fun _ => !b).getD (kem.decaps (t.1 s.1 s.2).2 c), t)
theorem kems_def : kems L kem b = Game.on (Z := Empty) (V := Nothing) (fun e => e.elim)
    ((fun k => (fun s => (k s.1 s.2).1, k, [])) <$> each (L.last + 1) fun _ => each 128 fun _ => sample kem.keygen) (kemBox b)
    fun a t => pure (a && (b || decide (t.2.map (·.1.2)).Nodup)) := by
  unfold kems; congr 1; funext x t; cases x <;> cases b <;> rfl
def asking (ek : Seat L → kem.EK) : Means L kem (Two (KemCall.Ans (L := L) (CT := kem.CT)) (PrfAsk.Ans (L := L) (CT := kem.CT))) :=
  ⟨ek, fun d => call (Sum.inl (KemCall.enc d)), fun d c => call (Sum.inl (KemCall.dec d c)), fun n _ x => call (Sum.inr (n, x))⟩
theorem toKem_run (B : Asker L kem) (ek) : (toKem F C).run B ek = aside lawL (closed (rings L kem) >>= fun k =>
    let ek' := fun s => if s ∈ C then k.1 s else ek s
    ran (vault F C 3 false (asking ek')) fitting (B (issued C (ek', k.2))) (.start C 3 k.2)) := by
  unfold Layer.run toKem ran
  dsimp only
  rw [map_then]
  congr 2; funext k
  exact (congrArg (· >>= _) (serve_const (fun k : Lasts L kem => vault F C 3 false (asking k.1)) ..)).trans (map_then ..)
theorem nest_kem {k₀ : Pairs L kem} (e : ∀ d ∉ C, k₀ d.1 d.2 = (k.1 d, (k.2 d).dk)) (x v l) :
    Law.nest (vault F C 3 false (asking k.1)) (atop (kemBox b)) x (v, k₀, l) =
      (fun r => (r.1, r.2.1, k₀, r.2.2)) <$> kemHost F C b k useL x (v, l) := by
  obtain ⟨s, x⟩ := x
  have fin (no : ∀ r me f j tid dest, x = .send r me f j tid dest → ¬ (3 ≤ 3 ∧ s ∉ C ∧ dest ∉ C)) : Law.nest (vault F C 3 false (asking k.1)) (atop (kemBox b)) (s, x) (v, k₀, l) =
      (fun r => (r.1, r.2.1, k₀, r.2.2)) <$> kemPlain F C b k useL (s, x) (v, l) := by
    rw [Law.nest, vault_serve F C (level := 3) (m₀ := kemMeans b k useL l) (t := (k₀, l)) (H := atop (kemBox b))
      (m := asking k.1) (fun _ _ _ => rfl) (fun d c y => ?_) rfl s x v no, kemPlain, map_twice, map_twice]
    have : (kem.decaps (k.2 d).dk y) = kem.decaps (k₀ d.1 d.2).2 y := by rw [e d c]
    rw [kemMeans]; dsimp only; rw [this]; rfl
  cases x
  case send r me fresh j tid dest =>
    rw [kemHost]
    by_cases c : s ∉ C ∧ dest ∉ C
    · rw [if_pos c, Law.nest, vault_send, if_pos ⟨le_rfl, c⟩]
      simp only [show ¬ (4 ≤ 3 ∧ s ∉ C ∧ dest ∉ C) by omega, if_false]
      rw [show kem.encaps (k.1 dest) = kem.encaps (k₀ dest.1 dest.2).1 by rw [e dest c.2]]
      cases b <;> rfl
    · rw [if_neg c]; exact fin fun _ _ _ _ _ _ u w => by cases u; exact c w.2
  all_goals exact fin nofun
theorem kems_eq (B : Asker L kem) : (kems L kem b).chance ((toKem F C).run B) = (wins lawL (kemRun F C b useL B) fun _ => none).toReal := by
  rw [kems_def, chance_on, play, map_then, ← closed_self (each ..)]
  refine congrArg _ ((wins_first ..).trans ?_)
  rw [kemRun, wins_first, avg_rings]
  refine Eq.trans ?_ (avg_each (m := fun p a b j => if (p, j) ∈ C then b j else a j) (fun _ => ()) (fun p =>
    avg_each (m := fun j a b => if (p, j) ∈ C then b else a) _ fun j φ => by
      split_ifs; exacts [avg_const .., congrArg _ (funext fun _ => avg_const ..)]) _)
  refine congrArg _ (funext fun k₀ => ?_)
  rw [toKem_run]
  refine (serve_aside lawL _ _ _ _ _ _ _).trans ?_
  rw [serve_then, closed, Text.serve_via, Text.serve_kept (r := (·.elim)) (·.elim), map_then, then_assoc,
    ← closed, wins_first, avg_rings]
  refine congrArg _ (funext fun k₁ => congrArg _ (funext fun hk => congrArg _ (funext fun K => congrArg (wins lawL · _) ?_)))
  generalize e : mkRings (fun p j => if (p, j) ∈ C then k₁ p j else k₀ p j) hk K = kk
  have e₁ : (fun s => if s ∈ C then (mkRings k₁ hk K).1 s else (k₀ s.1 s.2).1) = kk.1 := by
    subst e; funext s; simp only [mkRings]; split_ifs <;> rfl
  have e₂ : issued C (kk.1, (mkRings k₁ hk K).2) = issued C kk := by
    subst e; refine Prod.ext rfl (funext fun s => ite_congr rfl (fun c => ?_) fun _ => rfl)
    simp only [mkRings, show (s.1, s.2) ∈ C from c, if_true]
  have e₃ : Vault.start C 3 (mkRings k₁ hk K).2 = Vault.start C 3 kk.2 := by subst e; rfl
  have e₄ (d) (c : d ∉ C) : k₀ d.1 d.2 = (kk.1 d, (kk.2 d).dk) := by
    subst e; simp only [mkRings, show (d.1, d.2) ∉ C from c, if_false]
  dsimp only
  rw [e₁, e₂, e₃, ran, serve_then, then_assoc, ran]
  refine (map_then (fun r : (Bool × Vault L kem.CT) × Pairs L kem × Made L kem.CT => (r.1.1, r.1.2, r.2)) _ fun r => pure (fitting r.1 r.2.1 && (b || decide (r.2.2.2.map (·.1.2)).Nodup))).symm.trans ?_
  rw [← Law.serve_serve, serve_along (h := kemHost F C b kk useL) (fun s => (s.1, k₀, s.2))
    (fun x t => nest_kem F C b kk e₄ x t.1 t.2) _ (_, []), map_then]
  rfl

/-! ## Fresh coins -/
def hopZero : Hop L kem := ⟨0, fun _ => True, useL, fun n _ => ⟨by cases n <;> nofun, fun _ _ => rfl⟩, False, False, False, False⟩
theorem useR_zero : (fun n o x => (useL n o x).via fun c => id <$> call (Sum.inr c)) = useR F 0 := by
  funext n o x; exact (if_neg (hopZero.ok n trivial).1).symm
theorem wins_right (p : Prog _ (PrfAsk.Ans (L := L) (CT := CT)) Bool) :
    wins lawL p (fun _ => none) = wins lawR (p.via fun c => id <$> call (Sum.inr c)) fun _ => none :=
  (wins_renamed (ν := lawL) (ν' := lawR) Sum.inr (fun _ => id) Sum.inr_injective (fun _ => PMF.map_id _) p).symm
/-- An honest machine draws under hidden keys. -/
def Own (v : Vault L CT) : Prop := ∀ s ∉ C, (v.ring s).hk.isRight ∧ ((v.ring s).held s.2).isRight
theorem own_kept {level} (l : 2 ≤ level) (strict) (m : Means L kem V) (x v) (o : Own C v) :
    Leaves (fun y => Own C y.2) (vault F C level strict m x v) := by
  obtain ⟨s, x⟩ := x
  have up (g : Named L kem.CT) (e : s ∉ C → g.hk.isRight ∧ (g.held s.2).isRight) (s') (c : s' ∉ C) :
      (update v.ring s g s').hk.isRight ∧ ((update v.ring s g s').held s'.2).isRight := by
    by_cases d : s' = s
    · subst d; rw [update_self]; exact e c
    · rw [update_of_ne d]; exact o s' c
  cases x
  case link r me k tid got =>
    rw [vault_link]
    cases ((v.ring s).sent r k).filter fun _ => s ∉ C
    · exact o
    · exact leaves_then (leaves_true _) fun _ _ => up _ (o s)
  case test => rw [vault_test]; split_ifs; exacts [o, leaves_then (leaves_true _) fun _ _ => o]
  case send => exact leaves_then (leaves_true _) fun _ _ => up _ (o s)
  case keep r rid handle share N =>
    rw [vault_keep]
    refine leaves_then (leaves_each (P := fun j h => j = s.2 → s ∉ C → h.isRight) fun j => ?_) fun _ h => up _ fun c => ⟨(o s c).1, h _ rfl c⟩
    by_cases d : j = s.2 ∧ s ∉ C
    · rw [keepKey, if_pos d.1, if_pos ⟨l, d.2⟩]; exact fun _ _ => rfl
    · exact leaves_imp (leaves_true _) fun _ _ a c => (d ⟨a, c⟩).elim
  all_goals exact leaves_then (leaves_true _) fun _ _ => o
def isCoins : PrfIn CT → Prop | .capsule .. => True | _ => False
structure RelCoins (v : Vault L kem.CT) (T : TL L kem.CT) (t : Vault L kem.CT × Made L kem.CT) (T' : TR L kem.CT) : Prop where
  (tie : hopZero.Tie T' v t.1) (agree : Agree (·.2 ∈ v.coins) T T') (new : ∀ n x, isCoins x → x ∉ v.coins → T (n, x) = none)
  (kind : ∀ x ∈ v.coins, isCoins x) (own : Own C v)
theorem step_coins (x v T t T') (r : RelCoins C v T t T') : Le lawL lawR (vault F C 2 false (means k useL) x v) T
    (kemHost F C true k (useR F 0) x t) T' fun a U b U' => a.1 = b.1 ∧ RelCoins C a.2 U b.2 U' ∨ Lost 2 a.2 := by
  obtain ⟨v', l⟩ := t
  have M : hopZero.Uses F (means k useL) (kemMeans true k (useR F 0) l) := ⟨rfl, rfl, rfl⟩
  have ns (n : Name L kem.CT) (x) (h : ¬ isCoins x) : ¬ (n, x).2 ∈ v.coins ∧ ¬ isCoins (n, x).2 := ⟨fun m => h (r.kind x m), h⟩
  have quiet {a U b U'} (e : a.coins = v.coins) (t : hopZero.Tie U' a b) (d : Reads (·.2 ∈ v.coins) (¬ isCoins ·.2) T T' U U')
      (o : Own C a) : RelCoins C a U (b, l) U' :=
    ⟨t, e ▸ d.agree, fun n x i u => (d.left _ (.inl (not_not.2 i))).trans (r.new n x i (e ▸ u)), e ▸ r.kind, o⟩
  refine (Le.leaves (P := fun a U b U' => Own C a.2 → a.1 = b.1 ∧ RelCoins C a.2 U b.2 U' ∨ Lost 2 a.2) ?_
    (own_kept F C le_rfl _ _ x v r.own) (leaves_true _)).mono fun _ _ _ _ u => u.1 u.2.1
  obtain ⟨s, x⟩ := x
  cases x
  case send q me fresh j tid dest =>
    by_cases old : PrfIn.capsule me fresh j tid ∈ v.coins
    · exact .all (D := fun y => Lost 2 y.2) (leaves_then (leaves_true _) fun _ _ => .inl fun u => (List.nodup_cons.1 u.1).1 old)
        fun _ _ _ _ u _ => .inr u
    have grown {U U' y y'} (t : hopZero.Tie U' (afterSend C v s q j y (.capsule me fresh j tid)) y') (l')
        (ag : Agree (fun c => c.2 ∈ v.coins ∨ c.2 = .capsule me fresh j tid) U U') (same : ∀ c, c.2 ≠ .capsule me fresh j tid → U c = T c)
        (o) : RelCoins C (afterSend C v s q j y (.capsule me fresh j tid)) U (y', l') U' :=
      ⟨t, fun c u => ag c fun w => u (List.mem_cons.2 w.symm), fun n x i u => (same _ fun w => u (List.mem_cons.2 (.inl w))).trans
        (r.new n x i fun w => u (List.mem_cons_of_mem _ w)), fun x m => (List.mem_cons.1 m).elim (fun e => e ▸ trivial) (r.kind x), o⟩
    rw [kemHost]
    by_cases c : s ∉ C ∧ dest ∉ C
    · rw [if_pos c, vault_send, if_neg (by omega)]
      simp only [show ¬ (4 ≤ 2 ∧ s ∉ C ∧ dest ∉ C) by omega, if_false]
      obtain ⟨n, e⟩ : ∃ n, coinOf (v.ring s) s.2 me = .inr n := by
        have := r.own s c.1
        unfold coinOf; split_ifs; exacts [Sum.isRight_iff.1 this.2, Sum.isRight_iff.1 this.1]
      rw [e]
      refine Le.fillDraw (z := (n, PrfIn.capsule me fresh j tid)) (r.new n (.capsule me fresh j tid) trivial old) fun u => ?_
      refine .mapL ?_
      refine .mapL ?_
      refine Le.callL (V := PrfAsk.Ans) (z := (n, PrfIn.capsule me fresh j tid)) (set_self ..) fun o => ?_
      refine .inl ⟨rfl, grown (r.tie.send ⟨rfl, .value _, rfl⟩) _ (fun z w => ?_) (fun z w => set_ne _ _ ?_) o⟩
      · exact (set_ne _ _ (by rintro rfl; exact w (.inr rfl))).trans (r.agree z fun i => w (.inl i))
      · rintro rfl; exact w rfl
    · rw [if_neg c]
      refine .mapR ?_
      refine Le.mono (send_old (P := (·.2 = .capsule me fresh j tid)) M r.tie r.agree (fun _ => ⟨old, rfl⟩) (by omega)
        fun u => c u.2) ?_
      rintro ⟨y, w⟩ U _ U' ⟨a, t, d, u, e, -⟩ o
      dsimp only at e; subst e
      exact .inl ⟨a, grown t _ (fun z w => d.agree z fun i => w (.inl i)) (fun z w => d.left z (.inl w)) o⟩
  case link =>
    refine .mapR ?_
    refine Le.mono (Le.leaves (link_same (P := (¬ isCoins ·.2)) M r.tie r.agree (by omega) (fun _ => ⟨rfl, by simp [kemMeans]⟩)
      (fun _ _ _ _ => by omega) (fun _ _ _ => trivial) fun _ _ _ _ => ⟨fun _ _ => ns _ _ id, fun _ _ => ns _ _ id⟩)
      (D := fun y => y.2.coins = v.coins) ?_ (leaves_true _)) fun _ _ _ _ u o => .inl ⟨rfl, quiet u.2.1 u.1.1 u.1.2 o⟩
    rw [vault_link]
    cases Option.filter (fun _ => decide (s ∉ C)) _
    exacts [rfl, leaves_then (leaves_true _) fun _ _ => rfl]
  case keep =>
    refine .mapR ?_
    refine Le.mono (keep_same (P := (¬ isCoins ·.2)) M r.tie r.agree (by omega) (by omega)
      (by omega) (fun _ => trivial) (by omega) (fun _ _ => ns _ _ id) fun _ _ _ _ => ns _ _ id) ?_
    rintro ⟨_, _⟩ U _ U' ⟨t, d, _, _, rfl, -⟩ o
    exact .inl ⟨rfl, quiet rfl t d o⟩
  all_goals
    refine .mapR ?_
    exact Le.mono (plain_le (P := (¬ isCoins ·.2)) M r.tie r.agree
      (fun _ x h => ns _ _ (by cases x <;> first | exact id | exact h.elim)) _ (by trivial))
      fun _ _ _ _ u o => .inl ⟨u.1, quiet u.2.2.2.1.2.2.1 u.2.1 u.2.2.1 o⟩
theorem own_start {a} (l : a ≠ 0) (g : Seat L → Ring kem) : Own C (.start C a g) := fun s c => by
  simp only [Vault.start, l, c, false_or, if_false]
  exact ⟨rfl, by rw [if_neg fun u => c (by rw [← u.1] at u; exact u.2)]; rfl⟩

/-! ## Uniform secrets -/
def hopFour : Hop L kem := ⟨4, (·.level ≤ 2), useL, fun _ h => ⟨by omega, fun _ _ => rfl⟩, False, False, True, False⟩
structure RelFour (t : Vault L kem.CT × Made L kem.CT) (T : TL L kem.CT) (v' : Vault L kem.CT) (T' : TR L kem.CT) : Prop where
  (tie : hopFour.Tie T' t.1 v') (agree : Agree (fun _ => False) T T') (caps : t.2.map (·.1) = t.1.caps)
  (old : ∀ e ∈ t.2, T' (.inl (.capsule e.1.2)) = some e.2) (new : ∀ c ∉ t.2.map (·.1.2), T' (.inl (.capsule c)) = none)
def Twice (t : Vault L CT × Made L CT) : Prop := ¬ (t.2.map (·.1.2)).Nodup
theorem twice_stays (x t) (h : Twice t) : Leaves (fun y => Twice y.2) (kemHost F C b k use x t) := by
  have plain (x) : Leaves (fun y => Twice y.2) (kemPlain F C b k use x t) := leaves_then (leaves_true _) fun _ _ => h
  obtain ⟨s, x⟩ := x
  cases x
  case send =>
    rw [kemHost]; split_ifs
    exacts [fun _ u => h (List.nodup_cons.1 u).2, fun _ _ u => h (List.nodup_cons.1 u).2, plain _]
  all_goals exact plain _
theorem step_four (x t T v' T') (r : RelFour t T v' T') : Le lawL lawR (kemHost F C false k useL x t) T
    (vault F C 4 false (means k (useR F 4)) x v') T' fun a U b U' => a.1 = b.1 ∧ RelFour a.2 U b.2 U' ∨ Twice a.2 := by
  obtain ⟨v, l⟩ := t
  have M : hopFour.Uses F (kemMeans false k useL l) (means k (useR F 4)) := ⟨rfl, rfl, rfl⟩
  have quiet {a U b U'} (e : a.caps = v.caps) (t : hopFour.Tie U' a b) (d : Reads (fun _ => False) (fun _ => True) T T' U U') :
      RelFour (a, l) U b U' :=
    ⟨t, d.agree, r.caps.trans e.symm, fun y m => (d.keys _).trans (r.old y m), fun y m => (d.keys _).trans (r.new y m)⟩
  obtain ⟨s, x⟩ := x
  cases x
  case send q me fresh j tid dest =>
    rw [kemHost]
    split_ifs with c c'
    · cases c'
    · rw [vault_send, if_pos ⟨by omega, c⟩]
      simp only [if_pos (And.intro (le_refl 4) c)]
      refine .mapR (Le.draw (f' := fun u => pure (kem.encaps (k.1 dest) u)) fun u => ?_)
      by_cases old : (kem.encaps (k.1 dest) u).1 ∈ l.map (·.1.2)
      · exact .all (D := fun y => Twice y.2) (fun _ w => (List.nodup_cons.1 w).1 old) fun _ _ _ _ => .inr
      have n := r.new _ old
      refine .drawFill (z' := Sum.inl (.capsule (kem.encaps (k.1 dest) u).1)) n id (PMF.map_id _) fun w => .pure (.inl ⟨rfl,
        (r.tie.mono (ext_set n _)).send ⟨rfl, .inr ⟨trivial, _, _, rfl, rfl, set_self .., rfl⟩, rfl⟩,
        fun z i => (r.agree z i).trans (set_ne _ _ Sum.inr_ne_inl).symm, ?_, fun y m => ?_, fun y m => ?_⟩)
      · exact (congrArg (_ :: ·) r.caps).trans (if_pos c).symm
      · exact (List.mem_cons.1 m).elim (fun e => e ▸ set_self ..) fun m => ext_set n _ _ _ (r.old y m)
      · exact (set_ne _ _ fun i => m (List.mem_cons.2 (.inl (Name.capsule.inj (Sum.inl.inj i))))).trans
          (r.new y fun i => m (List.mem_cons_of_mem _ i))
    · refine .mapL ?_
      refine Le.mono (send_old (P := fun _ => True) M r.tie r.agree (fun _ => ⟨id, trivial⟩) (fun u => c u.2) fun u => c u.2) ?_
      rintro y U _ U' ⟨a, t, d, u, e, -⟩
      exact .inl ⟨a, quiet (by rw [e]; exact if_neg c) t d⟩
  case link q me j tid got =>
    refine .mapL ?_
    rw [vault_link]
    refine Le.mono (link_le r.tie (X := fun _ _ U _ U' => Reads (fun _ => False) (fun _ => True) T T' U U') ((), v) _
      fun z z' e c w => ?_) ?_
    · rw [linkKey, linkKey, if_neg (by omega), if_neg (by omega), if_neg (by omega), ← w.1, ← r.tie.caps]
      have fin {x x'} (k₂ : hopFour.Rel True T' x x') := (halves_le (me := me) (k := j) (tid := tid) (c := z.1) (got := got) M r.agree
        w.2.1 k₂ (fun _ _ => ⟨id, trivial⟩) fun _ _ => ⟨id, trivial⟩).mono (P' := fun h U h' U' => _root_.Common.Ext T' U' ∧ hopFour.Rel False U' h h' ∧
          Reads (fun _ => False) (fun _ => True) T T' U U') fun _ _ _ _ ⟨⟨_, i, j⟩, d⟩ => ⟨d.ext', by rw [i, j]; exact .value _, d⟩
      cases f : l.lookup (s, got) with
      | none =>
        rw [if_neg fun u => by
          obtain ⟨y, m, i⟩ := List.mem_map.1 (r.caps ▸ u.2 : (s, got) ∈ l.map (·.1))
          simpa [i] using List.lookup_eq_none_iff.1 f y m]
        simp only [kemMeans, f]
        exact fin (.value _)
      | some y =>
        have m : ((s, got), y) ∈ l := by
          obtain ⟨l₁, l₂, i, -⟩ := List.lookup_eq_some_iff.1 f; simp [i]
        rw [if_pos ⟨le_rfl, r.caps ▸ List.mem_map.2 ⟨_, m, rfl⟩⟩]
        simp only [kemMeans, f]
        exact fin (.inr ⟨trivial, _, _, rfl, rfl, r.old _ m, rfl⟩)
    · rintro _ U y' U' (⟨rfl, i, rfl, rfl⟩ | ⟨z, h, h', -, -, rfl, -, i, d⟩)
      exacts [.inl ⟨rfl, quiet rfl (i ▸ r.tie) (.refl r.agree)⟩, .inl ⟨rfl, quiet rfl i d⟩]
  case keep =>
    refine .mapL ?_
    refine Le.mono (keep_same (P := fun _ => True) M r.tie r.agree (by omega) (by omega)
      (by omega) (fun _ => le_rfl) (by omega) (fun _ _ => ⟨id, trivial⟩) fun _ _ _ _ => ⟨id, trivial⟩) ?_
    rintro ⟨_, _⟩ U _ U' ⟨t, d, _, _, rfl, -⟩
    exact .inl ⟨rfl, quiet rfl t d⟩
  all_goals
    refine .mapL ?_
    exact Le.mono (plain_le (P := fun _ => True) M r.tie r.agree (fun _ _ _ => ⟨id, trivial⟩) _ (by trivial))
      fun _ _ _ _ u => .inl ⟨u.1, quiet u.2.2.2.1.2.1 u.2.1 u.2.2.1⟩
theorem capsules : Capsules := fun _ L kem F C B => by
  dsimp only
  rw [prfs_false, prfs_true, kems_eq, kems_eq, wins_right (kemRun F C true useL B), kemRun_via, useR_zero]
  refine ⟨toReal_le ?_, toReal_le ?_⟩
  · rw [storeRun, kemRun, wins_first, wins_first]
    exact avg_le_avg fun k _ => ran_le (RelCoins C) (Lost 2) (lost_stays F C _ _ _ 2) (lost_fin 2)
      (fun a _ _ _ _ r h => by simpa [kemFin] using (r.tie.fin a).1 h) (step_coins F C k) _ _ _ _ _
      ⟨tie_start C _ (fun _ _ => trivial) (by omega) (by omega) .., fun _ _ => rfl, fun _ _ _ _ => rfl, nofun, own_start C (by omega) _⟩
  · rw [storeRun, kemRun, wins_first, wins_first]
    refine avg_le_avg fun k _ => ran_le RelFour Twice (twice_stays F C _ k _) (fun _ _ h => by simp [kemFin, show ¬ _ from h])
      (fun a t _ v' _ r h => ?_) (step_four F C k) _ _ _ _ _
      ⟨tie_start C _ (fun _ h => h.trans_le (by omega)) (by omega) (by omega) .., fun _ _ => rfl, rfl, nofun, fun _ _ => rfl⟩
    simp only [kemFin, fitting, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
    refine (r.tie.fin a).2 ?_
    simp only [sound, Bool.and_eq_true]
    exact ⟨h.1.1, decide_eq_true ⟨h.1.2, by rw [← r.caps, List.map_map]; exact h.2⟩⟩
end Graupel.Reshare.Keys
