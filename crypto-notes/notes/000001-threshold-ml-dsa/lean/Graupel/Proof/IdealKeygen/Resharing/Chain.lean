import Graupel.Proof.IdealKeygen.Resharing.Plan
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Text Graupel.Reshare.Out
/-! # Graupel across resharing after the ideal key generation: the layers above the stores are the whole game -/
noncomputable section
namespace Graupel.Reshare.AfterKeygen
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (lazy_map laws right Nothing Layer Game Sends onBelow via_call)
open Common.Hop (raise)
open Graupel.Proof.Text (via_twice serve_kept serve_then map_twice map_then then_map then_assoc bind_done)
open Graupel.Out (serve_onto)
open Graupel.Reshare.Runs (flagging)
open Graupel.Tamper (Change Short)
open Graupel.Tamper.Phase (phases)
open Graupel.Tamper.Release (Opens)
open Graupel.IdealKeygen (Choice early)
variable {E : Evaluator} {L : Line} {kem : Kem} {Z τ τ' α β γ : Type} {V : Z → Type} (F : Prims E L kem.CT) (C : Finset (Seat L))
attribute [local irreducible] rings Short dealing
namespace Chained

/-! ## The stores under the picked keys -/
/-- The picked key that machine s holds for party j, if any. -/
def chosen (p : Seat L → Option Pairs) (s : Seat L) (j : Party) : Option Key :=
  ((p s).filter fun _ => Picked C s j).map fun K => K (min s.2 j, max s.2 j)
/-- The answer that the layer for picked keys gives itself, if any. -/
def own (p : Seat L → Option Pairs) (s : Seat L) : (x : KeyCall L kem.CT) → Option x.Ans
  | .sign j y => (chosen C p s j).map (F.prf · (.base y))
  | .tag (.held j) y => (chosen C p s j).map (F.prf · (.tag y))
  | .test (.held j) y t => (chosen C p s j).map fun k => decide (F.prf k (.tag y) = t)
  | _ => none
/-- The picked keys after a call that goes to the stores. -/
def dropped (p : Seat L → Option Pairs) (s : Seat L) : KeyCall L kem.CT → Seat L → Option Pairs
  | .keep .. => update p s none
  | _ => p
theorem picking_host (p s) (x : KeyCall L kem.CT) : (picking F C α).host (.inl (s, x)) p =
    (own F C p s x).elim ((·, dropped p s x) <$> call (Sum.inl (s, x))) fun a => pure (a, p) := by
  rcases x with j | _ | _ | _ | _ | ⟨j | _, _⟩ | ⟨j | _, _⟩ | _ <;> try rfl
  all_goals
    simp only [picking, own, chosen]
    cases (p s).filter fun _ => Picked C s j <;> rfl
/-- The stores in which each picked key stands as a value. -/
def override (p : Seat L → Option Pairs) (v : Vault L kem.CT) : Vault L kem.CT :=
  { v with ring := fun s => { v.ring s with held := fun j => (chosen C p s j).elim ((v.ring s).held j) .inl } }
theorem chosen_self (p) (s : Seat L) : chosen C p s s.2 = none := by
  have : ¬ Picked C s s.2 := fun ⟨a, b, c⟩ => b (by rwa [← a] at c)
  simp [chosen, this]
variable {F C} in
theorem vault_own {p s} {x : KeyCall L kem.CT} {a} (h : own F C p s x = some a) (level strict) (m : Means L kem V) (v) :
    vault F C level strict m (s, x) (override C p v) = pure (a, override C p v) := by
  rcases x with ⟨j, y⟩ | _ | _ | _ | _ | ⟨j | _, y⟩ | ⟨j | _, y, t⟩ | _ <;> try cases h
  all_goals
    obtain ⟨k, e, rfl⟩ := Option.map_eq_some_iff.1 h
    have held : ((override C p v).ring s).held j = .inl k := by simp only [override, e, Option.elim]
    simp only [vault, Named.key, held]
    simp
variable {F C} in
theorem vault_pass {p s} {x : KeyCall L kem.CT} (h : own F C p s x = none) (level strict) (m : Means L kem V) (v) :
    vault F C level strict m (s, x) (override C p v) =
      (fun r => (r.1, override C (dropped p s x) r.2)) <$> vault F C level strict m (s, x) v := by
  have self : ((override C p v).ring s).held s.2 = (v.ring s).held s.2 := by simp only [override, chosen_self, Option.elim]
  have held {j} {δ : Type} {f : Key → δ} (h : (chosen C p s j).map f = none) : ((override C p v).ring s).held j = (v.ring s).held j := by
    simp only [override, Option.map_eq_none_iff.1 h, Option.elim]
  have test (ref) (e : ((override C p v).ring s).key ref = (v.ring s).key ref) (y t) : vault F C level strict m (s, .test ref y t)
      (override C p v) = (fun r => (r.1, override C p r.2)) <$> vault F C level strict m (s, .test ref y t) v := by
    by_cases c : strict ∧ ∃ n ∈ ((v.ring s).key ref).getRight?, (n, y) ∉ v.sent
    · exact (if_pos (by rwa [e])).trans (Eq.symm ((congrArg _ (if_pos c)).trans rfl))
    · refine (if_neg (by rwa [e])).trans (Eq.trans ?_ ((congrArg _ (if_neg c)).trans (map_twice ..)).symm)
      rw [e]
  have set (g : Named L kem.CT) (e : g.held = (v.ring s).held) : update (override C p v).ring s { g with held := ((override C p v).ring s).held } =
      fun i => { update v.ring s g i with held := fun j => (chosen C p i j).elim ((update v.ring s g i).held j) .inl } := by
    funext i
    by_cases u : i = s
    · subst u; simp only [update_self, e]; rfl
    · simp only [update_of_ne u]; rfl
  rcases x with ⟨j, y⟩ | _ | _ | ⟨r, me, k, tid, got⟩ | _ | ⟨j | _, y⟩ | ⟨j | _, y, t⟩ | ⟨r, rid, handle, share, N⟩
  · simp only [vault, held h, map_twice]; rfl
  · simp only [vault, self, map_twice]; rfl
  · simp only [vault, self, map_twice]
    refine congrArg (· <$> _) (funext fun y => ?_)
    exact congrArg (fun u => (y.1, Vault.mk u _ _ _ _ _)) (set { v.ring s with sent := _ } rfl)
  · simp only [vault]
    show Option.elim (((v.ring s).sent r k).filter _) _ _ = _
    cases ((v.ring s).sent r k).filter fun _ => s ∉ C
    · rfl
    simp only [Option.elim, map_twice]
    refine congrArg (· <$> _) (funext fun y => ?_)
    exact congrArg (fun u => ((), Vault.mk u _ _ _ _ _)) (set { v.ring s with sent := _, made := _ } rfl)
  · simp only [vault, map_twice]; rfl
  · simp only [vault, Named.key, held h, map_twice]; rfl
  · simp only [vault, Named.key, map_twice]; rfl
  · exact test (.held j) (held h) ..
  · exact test _ rfl ..
  · simp only [vault, map_twice]
    refine congrArg (· <$> _) (funext fun y => congrArg (fun u => ((), Vault.mk u _ _ _ _ _)) (funext fun i => ?_))
    by_cases u : i = s
    · subst u; simp only [update_self, dropped, chosen, Option.filter_none, Option.map_none, Option.elim]; rfl
    · simp only [update_of_ne u, dropped, chosen]; rfl
/-- All picked keys in place are the stores that start on the picked keys. -/
theorem override_start (d : Change) (level) (k : Rings L kem) :
    override C (fun _ => some d.keys) (.start C level k.2) = .start C level (picked C d k).2 := by
  refine congrArg (Vault.mk · _ _ _ _ _) (funext fun s => congrArg (Named.mk _ · _ _ _) (funext fun j => ?_))
  by_cases h : Picked C s j
  · simp only [chosen, picked, Option.filter_some, h, decide_true, if_true, Option.map_some, Option.elim]
    exact (if_pos (.inr (.inr ⟨h.1, h.2.2⟩))).symm
  · simp only [chosen, picked, Option.filter_some, h, decide_false, if_false, Option.elim]
    rfl
theorem vault_naming (g level strict) (m : Means L kem V) (x v) : vault (F.naming g) C level strict m x v = vault F C level strict m x v := by
  obtain ⟨s, x⟩ := x
  cases x <;> rfl

/-! ## The layer for picked keys over the stores, as one layer -/
abbrev Keyed (L : Line) (kem : Kem) := Tamper.Named (StoreCall.Ans (L := L) (CT := kem.CT)) Pairs
/-- The host of the layer for picked keys, which has no oracle of its own. -/
def choosing : (y : StoreCall L kem.CT ⊕ Pairs) → (Seat L → Option Pairs) →
    Prog (StoreCall L kem.CT) StoreCall.Ans (Keyed L kem y × (Seat L → Option Pairs))
  | .inl x, p => (own F C p x.1 x.2).elim ((·, dropped p x.1 x.2) <$> call x) fun a => pure (a, p)
  | .inr K, _ => pure ((), fun _ => some K)
theorem picking_run (B : Issued L kem → Prog _ (Keyed L kem) α) (k) :
    (picking F C α).run B k = Prod.fst <$> (B k).serve (choosing F C) fun _ => none := by
  let drop : (y : StoreCall L kem.CT ⊕ Empty) → Prog _ StoreCall.Ans (Two StoreCall.Ans Nothing y) := fun | .inl x => call x | .inr e => e.elim
  have host (y p) : ((picking F C α).host y p).via drop = choosing F C y p := by
    rcases y with ⟨s, x⟩ | K
    swap; · rfl
    rw [picking_host]
    show _ = (own F C p s x).elim _ _
    cases own F C p s x <;> rfl
  refine (congrArg _ (serve_kept (r := drop) (fun | .inl _ => rfl | .inr e => e.elim) _)).trans ((map_twice ..).trans ((id_map _).trans ?_))
  refine (Hop.via_bind drop ((B k).serve (picking F C α).host fun _ => none) _).trans ?_
  exact (congrArg (· >>= _) (Hop.via_serve ..)).trans (congrArg (fun h => Prod.fst <$> (B k).serve h fun _ => none) (funext₂ host))
section
variable {Q : Type} {R : Q → Type} (S : Layer (Issued L kem) (StoreCall.Ans (L := L) (CT := kem.CT)) α Unit R β)
/-- The two layers as one, with the oracles of the stores. -/
def joined : Layer (Issued L kem) (Keyed L kem) α Unit R β :=
  ⟨(Seat L → Option Pairs) × S.σ, S.Z, S.V, S.ν, fun i => (fun y => (y.1, fun _ => none, y.2)) <$> S.first i,
    Law.nest (choosing F C) S.host, fun a s => S.last a s.2⟩
theorem joined_run (B) : S.run ((picking F C α).run B) () = (joined F C S).run B () := by
  refine congrArg (aside S.ν) (Eq.trans (bind_congr fun y => ?_) (map_then ..).symm)
  rw [picking_run, Text.serve_map, map_then]
  refine Eq.symm ((congrArg (· >>= _) (Law.serve_serve (B y.1) (fun _ => none) y.2)).trans ?_)
  exact map_then ..
end

/-! ## The players over a box that takes the picked keys -/
section
variable (box : (x : StoreCall L kem.CT ⊕ Pairs) → τ → Prog (Oracles ⊕ Z) (Out.Joint V) (Keyed L kem x × τ))
/-- The box and the oracles answer the calls of the players. -/
def low : (y : (StoreCall L kem.CT ⊕ Pairs) ⊕ Oracles) → τ → Prog (Oracles ⊕ Z) (Out.Joint V) (Two (Keyed L kem) Oracles.Ans y × τ)
  | .inl x, t => box x t
  | .inr z, t => (·, t) <$> cell z
theorem low_oracles (p : Prog Oracles Oracles.Ans α) (t) : ((p.via fun z => (call (Sum.inr z) : Over L kem.CT _)).via Tamper.widen).serve
    (low box) t = (·, t) <$> p.via cell := by
  rw [via_twice, Text.serve_via]; exact serve_kept (r := cell) (fun _ => rfl) p
theorem low_players (x) (w : Players F × τ × Flags L) : (((players F C fun _ _ => pure ()).host x w.1).via Tamper.widen).serve (low box) w.2.1 =
    (fun r => ((r.1, r.2.1), r.2.2.1)) <$> flagging F C cell (fun _ x => box (.inl x)) x w := by
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · rfl
  · let H (y : StoreCall L kem.CT ⊕ Oracles) (t : τ) := (Tamper.widen y).serve (low box) t
    have one (x : Ask E L kem.CT) (u : Trace E L × τ) : Out.served F cell (fun x => box (.inl x)) i x u = Law.nest (serving F i) H x u := by
      have key (x : KeyCall L kem.CT) : (call (Sum.inl (i, x)) : Over L kem.CT _).serve H u.2 = box (.inl (i, x)) u.2 :=
        (bind_done _).trans (bind_done _)
      rcases x with z | (x | x) | x
      · rfl
      · rfl
      · rfl
      · rcases x with _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ | _ | _ | _ <;>
          (simp only [Out.served, serving, Law.nest, Text.serve_map, map_twice]; erw [key]; rfl)
    by_cases ok : Allowed F w.1.log i n x
    · refine (congrArg (fun p => Prog.serve (low box) (Prog.via Tamper.widen p) w.2.1) (if_pos ok)).trans
        (Eq.trans ?_ (congrArg _ (if_pos ok)).symm)
      unfold stepping
      rw [funext fun x => funext (one x), Law.serve_serve]
      erw [Text.serve_via, Text.serve_map, map_twice, map_twice]
      rfl
    · exact (congrArg (fun p => Prog.serve (low box) (Prog.via Tamper.widen p) w.2.1) (if_neg ok)).trans
        (Eq.symm ((congrArg _ (if_neg ok)).trans rfl))
  · rfl
  · exact x.elim
variable (fin : ∀ g, Forgery (types L kem.EK) → Players (F.naming g) → List (Release.Entry L) → Prog Oracles Oracles.Ans β) (lost : β)
  (pick : Pairs → τ → τ) (φ : β → τ → Bool)
/-- The run after the change d, with its verdict. -/
def onward (k : Issued L kem) (x : Party → RQ) (t : τ) (κ : Keys) (d : Change) (q : Player F) : Prog (Oracles ⊕ Z) (Out.Joint V) Bool :=
  run (F.naming (title d.handle (d.moved κ).table)) C cell (fun _ x => box (.inl x)) (d.moved κ) k.1 (shares C d κ x) (pick d.keys t) (moved _ q) >>=
    fun r => (fun a => φ (if decide (Short (d.moved κ)) then a else lost) r.2.1.2.1) <$> (fin _ r.1 r.2.1.1 r.2.2).via cell
theorem playing_low (picks : ∀ K t, box (.inr K) t = pure ((), pick K t)) (lose : ∀ t, φ lost t = false) (k t) (A : Adversary F) :
    (((playing F C fin lost).first k).serve (low box) t >>= fun y => (A y.1.1).serve (Law.nest (playing F C fin lost).host (low box)) (y.1.2, y.2) >>=
      fun r => ((playing F C fin lost).last r.1 r.2.1).serve (low box) r.2.2 >>= fun r => pure (φ r.1 r.2)) =
    ((dealing L).via fun z => cell (.inl z)) >>= fun y =>
      phased F cell y.1 (onward F C box fin lost pick φ k y.2 t) (A (view F k y.1.table y.2)) := by
  have first : ((playing F C fin lost).first k).serve (low box) t = (fun y => ((view F k y.1.table y.2, some (), none,
      seated F C k y.1 y.2 (title none y.1.table)), t)) <$> (dealing L).via fun z => cell (.inl z) := by
    have deal (p : Prog Oracle Oracle.Ans (Keys × (Party → RQ))) : ((p.via fun z => (call (Sum.inr (Sum.inl z)) : Over L kem.CT _)).via
        Tamper.widen).serve (low box) t = (·, t) <$> p.via fun z => cell (.inl z) := by
      rw [via_twice, Text.serve_via]; exact serve_kept (r := fun z => cell (.inl z)) (fun _ => rfl) p
    refine (Text.serve_map ..).trans ((congrArg _ (Text.serve_map ..)).trans ((map_twice ..).trans ?_))
    refine (congrArg _ (Text.serve_map ..)).trans ((map_twice ..).trans ?_)
    refine (congrArg (fun u => _ <$> Prog.serve _ u _) (Hop.via_map ..)).trans ((congrArg _ (Text.serve_map ..)).trans ((map_twice ..).trans ?_))
    exact (congrArg _ (deal _)).trans (map_twice ..)
  refine (congrArg (· >>= _) first).trans ((map_then ..).trans (bind_congr fun y => ?_))
  let g₀ : Hashed E L := title none y.1.table
  let P₀ := (seated F C k y.1 y.2 g₀).2.2
  refine serve_phased F cell (σ := (playing F C fin lost).σ × τ) (h := Law.nest (playing F C fin lost).host (low box))
    (l := fun a s => ((playing F C fin lost).last a s.1).serve (low box) s.2 >>= fun r => pure (φ r.1 r.2)) y.1
    ((some (), none, ⟨g₀, (k, y.1, y.2), P₀⟩), t) (fun κ => ((none, none, ⟨g₀, (k, κ, y.2), P₀⟩), t)) _ (fun x => ?_)
    (fun a => congrArg Prog.ret (lose t)) (fun c => rfl) (fun κ x => ?_) (fun κ c => rfl) (fun κ a => congrArg Prog.ret (lose t)) (fun κ d p => ?_) _
  · rcases x with (z | _ | _ | ⟨_, x⟩) | d
    exacts [rfl, rfl, rfl, x.elim, rfl]
  · rcases x with z | _ | _ | ⟨_, x⟩
    exacts [rfl, rfl, rfl, x.elim]
  let g : Hashed E L := title d.handle (d.moved κ).table
  let b := decide (Short (d.moved κ))
  let s₂ (w : Running (F.naming g) τ) : (playing F C fin lost).σ × τ :=
    ((none, some b, ⟨g, (k, d.moved κ, shares C d κ y.2), w.1.1, w.2⟩), w.1.2.1)
  have change : Law.nest (playing F C fin lost).host (low box) (.inl (.inr d)) ((none, none, ⟨g₀, (k, κ, y.2), P₀⟩), t) = pure ((),
      s₂ ((start (F.naming g) C k.1 (d.moved κ).table (shares C d κ y.2), pick d.keys t, ⟨[], [], []⟩), [])) :=
    (congrArg (fun u => _ <$> Prog.bind u _) (picks d.keys t)).trans rfl
  have step (x : Move (scheme (F.naming g))) (w : Running (F.naming g) τ) {δ : Type}
      (f : x.Reply × Players (F.naming g) × List (Release.Entry L) → δ) :
      (((fun r => f (r.1, r.2, entries (F.naming g) Opens (d.moved κ) w.1.1.core x r.1 ++ w.2)) <$>
        (players (F.naming g) C fun _ _ => pure ()).host x w.1.1).via Tamper.widen).serve (low box) w.1.2.1 =
      (fun r => (f (r.1, r.2.1.1, r.2.2), r.2.1.2.1)) <$> noted (F.naming g) C cell (fun _ x => box (.inl x)) (d.moved κ) x w := by
    erw [Hop.via_map, Text.serve_map, low_players, map_twice, noted, map_twice]
  refine (congrArg (· >>= _) change).trans ?_
  refine (congrArg (· >>= _) (serve_running F (h₂ := recast F (noted (F.naming g) C cell (fun _ x => box (.inl x)) (d.moved κ))) s₂
    (fun x w => ?_) (fun _ _ => rfl) (fun _ _ => rfl) p _)).trans ?_
  · rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
    · rfl
    · refine (congrArg _ ((Text.serve_map ..).trans (congrArg _ (Text.serve_map ..)))).trans ((map_twice ..).trans ((map_twice ..).trans ?_))
      refine (congrArg (fun u => _ <$> Prog.serve _ (Prog.via _ u) _) (map_twice ..)).trans ?_
      exact (congrArg _ (step (.step i n x) w fun r => (r.1, (⟨g, (k, d.moved κ, shares C d κ y.2), r.2⟩ : Σ g, Seated F g)))).trans (map_twice ..)
    · rfl
    · exact x.elim
  rw [serve_moved, map_then]
  refine bind_congr fun r => ?_
  refine (congrArg (· >>= _) ((Text.serve_map ..).trans (congrArg _ (low_oracles box ..)))).trans ?_
  rw [map_twice, map_then]
  rfl
end

/-! ## Tools -/
theorem run_onto (ora : (z : Oracles) → Prog Z V z.Ans) {b : Box L kem.CT V τ} {b' : Box L kem.CT V τ'} (π : τ → τ')
    (e : ∀ x t, (fun r => (r.1, π r.2)) <$> b x t = b' x (π t)) (κ ek x t q) :
    (fun r => (r.1, (r.2.1.1, π r.2.1.2.1, r.2.1.2.2), r.2.2)) <$> run F C ora (fun _ => b) κ ek x t q =
      run F C ora (fun _ => b') κ ek x (π t) q := by
  have code (i) (x : Ask E L kem.CT) (u : Trace E L × τ) :
      (fun r => (r.1, r.2.1, π r.2.2)) <$> Out.served F ora b i x u = Out.served F ora b' i x (u.1, π u.2) := by
    rcases x with z | x | x
    exacts [map_twice .., rfl, (map_twice ..).trans (Eq.symm ((congrArg _ (e ..).symm).trans (map_twice ..)))]
  refine serve_onto (fun w : Running F τ => ((w.1.1, π w.1.2.1, w.1.2.2), w.2)) (fun x w => (map_twice ..).trans ?_) _ _
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact (map_twice ..).trans (Eq.symm (map_twice ..))
  · simp only [noted, flagging]
    split_ifs; swap; rfl
    have := serve_onto (fun u : Trace E L × τ => (u.1, π u.2)) (code i) ((w.1.1.core i).step n x) (w.1.1.trace, w.1.2.1)
    simp only [stepping, ← this, map_twice]
  · rfl
  · exact x.elim
section
variable (ν : (z : Z) → PMF (V z))
theorem lazy_then (p : Prog Z V α) {f f' : α → Prog Z V β} (h : ∀ a T, lazy ν (f a) T = lazy ν (f' a) T) (T) :
    lazy ν (p >>= f) T = lazy ν (p >>= f') T := by
  rw [lazy_bind, lazy_bind]; exact congrArg _ (funext fun r => h ..)
theorem lazy_false {p : Prog Z V Bool} (h : Leaves (· = false) p) (T) : lazy ν p T = .pure false := by
  induction p generalizing T with
  | ret a => exact congrArg _ h
  | draw μ f ih => exact (congrArg μ.bind (funext fun b => ih b (h b) T)).trans (PMF.bind_const ..)
  | ask z f ih =>
    unfold lazy
    split
    exacts [ih _ (h _) _, (congrArg _ (funext fun v => ih v (h v) _)).trans (PMF.bind_const ..)]
theorem lazy_phased (ora : (z : Oracles) → Prog Z V z.Ans) (κ) {Φ Ψ} (h : ∀ κ d q T, lazy ν (Φ κ d q) T = lazy ν (Ψ κ d q) T) (p T) :
    lazy ν (phased F ora κ Φ p) T = lazy ν (phased F ora κ Ψ p) T := by
  have second (κ q T) : lazy ν (phases (waits F ora) (Φ κ) false q) T = lazy ν (phases (waits F ora) (Ψ κ) false q) T := by
    induction q generalizing T with
    | ret a => rfl
    | draw μ f ih => exact congrArg μ.bind (funext fun b => ih b T)
    | ask y f ih => rcases y with x | d; exacts [lazy_then ν _ ih T, h ..]
  unfold phased
  induction p generalizing T with
  | ret a => rfl
  | draw μ f ih => exact congrArg μ.bind (funext fun b => ih b T)
  | ask y f ih => rcases y with x | c; exacts [lazy_then ν _ ih T, lazy_then ν _ (fun _ => second _ _) T]
end
/-- One layer over another with nothing below, as one program on the oracles of both. -/
theorem odds_over {I Q I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (P : Layer I R α I' R' α') (B : Layer I' R' α' Unit Nothing β)
    (ψ : β → Bool) (A) {H} (e : ∀ y t, raise (B.inner P.V y t) = H y t) : odds (ψ <$> B.run (P.run A) ()) =
    (lazy (laws P.ν B.ν) (raise (right (B.first ())) >>= fun u => (P.first u.1).serve H u.2 >>= fun y =>
      (A y.1.1).serve (Law.nest P.host H) (y.1.2, y.2) >>= fun r => (P.last r.1 r.2.1).serve H r.2.2 >>= fun r =>
        ψ <$> raise (right (B.last r.1 r.2))) (fun _ => none) true).toReal := by
  have e' {δ : Type} (p : Prog (Q' ⊕ P.Z) (Two R' P.V) δ) (t) : raise (p.serve (B.inner P.V) t) = p.serve H t :=
    (raise_serve ..).trans (congrArg (p.serve · t) (funext₂ e))
  rw [← composes, odds, fixed_map, Layer.run, fixed_aside, ← lazy_map]
  refine congrArg (fun p => (lazy (laws P.ν B.ν) p (fun _ => none) true).toReal) ?_
  show ψ <$> raise ((right (B.first ()) >>= fun u => (fun r => (r.1.1, r.1.2, r.2)) <$> (P.first u.1).serve (B.inner P.V) u.2) >>= fun y =>
    (A y.1).serve (Law.nest P.host (B.inner P.V)) y.2 >>= fun r => (P.last r.1 r.2.1).serve (B.inner P.V) r.2.2 >>= fun r =>
      right (B.last r.1 r.2)) = _
  have host : (fun x s => raise (Law.nest P.host (B.inner P.V) x s)) = Law.nest P.host H :=
    funext₂ fun x s => (raise_map ..).trans (congrArg _ (e' ..))
  simp only [raise_bind, e', then_assoc, then_map, map_then]
  refine bind_congr fun u => bind_congr fun y => ?_
  rw [raise_serve, host]
end Chained
open Chained

/-! ## The hops -/
theorem chain : Chain := fun E L kem F C Z β γ V ν level strict use fin lost fin' ψ A lose blind => by
  let S := stores F C ν level strict use fin'
  let keep (F : Prims E L kem.CT) : Box L kem.CT (Out.Joint V) (Out.Lasting L kem) := fun x t =>
    (fun y => (y.1, t.1, y.2)) <$> vault F C level strict (means t.1 fun n o x => boxed (use n o x)) x t.2
  let box := Law.nest (choosing F C) (keep F)
  have host : (fun x t => (S.host x t).via route) = keep F := funext₂ fun x t => (Hop.via_map ..).trans (congrArg _ ((vault_via ..).trans
    (congrArg (fun u => vault F C level strict (means t.1 u) x t.2) (funext₃ fun _ _ _ => (boxed_eq _).symm))))
  have e (y t) : raise ((joined F C S).inner Oracles.Ans y t) = Chained.low box y t := by
    rcases y with x | z
    swap; · rfl
    exact (boxed_eq _).trans ((Hop.via_map ..).trans (congrArg _ ((Hop.via_serve ..).trans (congrArg (Prog.serve · _ _) host))))
  have first : boxed ((joined F C S).first ()) = (fun k => (issued C k, fun _ => none, k, .start C level k.2)) <$> closed (rings L kem) :=
    (boxed_eq _).trans ((Hop.via_map ..).trans ((congrArg _ ((Hop.via_map ..).trans (congrArg _ (closed_via ..)))).trans (map_twice ..)))
  rw [composes, composes, joined_run, odds_over (playing F C fin lost) (joined F C S) ψ A e]
  refine congrArg (fun p : PMF Bool => (p true).toReal) ?_
  refine (congrArg (lazy _ · _) ((congrArg (· >>= _) first).trans ((map_then ..).trans (bind_congr fun k => playing_low F C box fin lost
    (fun K t => (fun _ => some K, t.2)) (fun a t => ψ (fin' a t.2.2)) (fun _ _ => rfl) (fun _ => lose _) ..)))).trans ?_
  refine lazy_then _ _ (fun k => lazy_then _ _ fun y => lazy_phased F _ _ _ (fun κ d q T => ?_) _) _
  by_cases ok : Short (d.moved κ)
  swap
  · refine (lazy_false _ (leaves_bind (leaves_true _) fun r _ => leaves_map _ fun a => ?_) T).trans (Eq.symm ?_)
    · rw [decide_eq_false ok]; exact lose _
    · exact (congrArg (lazy _ · T) (if_neg ok)).trans rfl
  let F' := F.naming (title d.handle (d.moved κ).table)
  have onto (x t) : (fun r => (r.1, picked C d r.2.2.1, override C r.2.1 r.2.2.2)) <$> box (.inl x) t =
      keep F' x (picked C d t.2.1, override C t.1 t.2.2) := by
    obtain ⟨s, x⟩ := x
    rw [show keep F' = keep F from funext₂ fun x t => by simp only [keep, F', vault_naming]]
    refine (map_twice ..).trans ?_
    show _ <$> Prog.serve _ ((Chained.own F C t.1 s x).elim _ _) _ = _
    cases h : Chained.own F C t.1 s x
    · refine Eq.symm ((congrArg _ (vault_pass h ..)).trans ((map_twice ..).trans (Eq.symm ?_)))
      refine (congrArg _ (Text.serve_map ..)).trans ((map_twice ..).trans ?_)
      refine (congrArg _ (bind_done (keep F (s, x) t.2))).trans ?_
      exact map_twice ..
    · simp only [keep, vault_own h]
      rfl
  have := run_onto F' C cell (fun t => (picked C d t.2.1, override C t.1 t.2.2)) onto (d.moved κ) k.1 (shares C d κ y.2)
    (fun _ => some d.keys, k, .start C level k.2) (moved _ q)
  rw [override_start] at this
  refine congrArg (lazy _ · T) (Eq.trans ?_ (if_pos ok).symm)
  refine Eq.trans ?_ ((congrArg (· >>= _) this.symm).trans (map_then ..)).symm
  refine bind_congr fun r => congrArg (· <$> _) (funext fun a => ?_)
  rw [decide_eq_true ok]
  exact congrArg ψ (blind ..).symm
theorem flat : Flat := fun E L kem F C A _ => by
  have := chain E L kem F C _ _ _ _ (fun c : Spot L kem.CT => c.2.dist) 6 (1 ≤ 1) (hidden 1 fun c => call (Sum.inr c))
    (fun g => Release.verdict (F.naming g) (Apart (F.naming g))) false sound id A (fun _ => rfl) fun _ _ _ => rfl
  rw [id_map, composes] at this
  refine le_of_eq (this.trans (congrArg (fun t => worth F C t A) (funext₂ fun s q => ?_)))
  have : (fun n o x => boxed (hidden 1 (fun c : Spot L kem.CT => call (Sum.inr c)) n o x)) = hidden 1 spot :=
    funext₃ fun _ _ _ => (boxed_eq _).trans (hidden_via ..)
  rw [this]
  rfl
theorem tests : Tests := fun E L kem F C A _ M sends x => by
  let c : StoreCall L kem.CT → Bool := fun y => y.2 matches .test ..
  let o : StoreCall L kem.CT ⊕ Pairs → Bool := fun y => !onBelow c y
  let fin (g : Hashed E L) := Release.verdict (F.naming g) (Apart (F.naming g))
  have steps : (recording F C fin).Steps Move.isOracle (onBelow c) (fun _ => True) 256 := by
    refine Proof.Up.steps_of (fun _ => Law.calls_map.2 (Law.calls_mono (calls_via (k := 0) (Out.calls_none _)
      fun _ => calls_call _ le_rfl) (Nat.zero_le _))) (fun y s hy => Law.calls_map.2 ?_) fun _ _ =>
      Law.calls_mono (calls_via (k := 0) (Out.calls_none _) fun _ => calls_call _ le_rfl) (Nat.zero_le _)
    rcases y with z | ⟨i, n, y⟩ | i | ⟨_, y⟩
    · exact (hy rfl).elim
    · refine Law.calls_map.2 (calls_ite (Law.calls_map.2 (Graupel.Out.Mu.calls_serveBy (fun a u => ?_) (tests_step ..) _)) (calls_pure _))
      rcases a with z | (a | a) | (_ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ | _ | _ | _) <;>
        first | exact calls_pure _ | exact Law.calls_map.2 (calls_call _ le_rfl)
    · exact calls_pure _
    · exact y.elim
  have wide : (Tamper.wider (recording F C fin) Pairs).Steps Move.isOracle (onBelow (onBelow c)) (fun _ => True) 256 :=
    ⟨fun i => Tamper.spends_widen (steps.first i), fun x s hx i => Tamper.spends_widen (steps.host x s hx i),
      fun a s i => Tamper.calls_widen (steps.last a s i)⟩
  have all : (playing F C fin false).Steps (isOracle F) (onBelow (!o ·)) (fun _ => True) 256 := by
    simp only [o, Bool.not_not]
    unfold playing
    refine IdealKeygen.steps_drawn (Inv := fun _ => True) (Tamper.steps_late wide fun _ _ _ => ?_) (fun i => ?_) fun _ _ _ _ => ?_
    exacts [⟨Nat.zero_le _, fun _ => trivial⟩, Law.spends_map.2 (Law.spends_map.2 (wide.first i)), fun _ _ => trivial]
  have profile : (playing F C fin false).Profile (isOracle F) o fun _ => 1 := by
    refine IdealKeygen.profile_drawn (Tamper.profile_late ?_)
    rintro (z | _ | _ | _) s hx <;> try cases hx
    exact ⟨call (Sum.inr z), rfl, fun _ => weigh_side _ le_rfl⟩
  have := (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ profile).2.1 A _ ((tools.owns _ _ _ _ _ _ _ _ _ (isOracle F) _ A M sends).1 _ _ all) x
  simp only [o, Bool.not_not] at this
  rw [caller, toStores, composes, picking_run]
  refine Law.calls_map.2 (Graupel.Out.Mu.calls_serveBy (fun y p => ?_) this _)
  rcases y with ⟨s, y⟩ | K
  swap; · exact calls_pure _
  show Law.Calls _ ((Chained.own F C p s y).elim _ _) _
  cases Chained.own F C p s y
  exacts [Law.calls_map.2 (calls_call _ le_rfl), calls_pure _]
end Graupel.Reshare.AfterKeygen
