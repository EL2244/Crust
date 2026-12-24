import Graupel.Proof.Resharing.OutCoins
import Graupel.Proof.Resharing.OutFits
open Common.Hop
/-! # Graupel across resharing: the real game as players over the real stores -/
noncomputable section
namespace Graupel.Reshare.Out
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Tab avg avg_pure lazy_map laws right)
open Common.Hop (play val raise)
open Common (Nothing Layer Game)
open Common (via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_via serve_kept serve_then serve_map map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed leaves_then leaves_via)
open Graupel.Out (leaves_fixed leaves_mono play_le avg_serve serve_onto)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {I Q Z Z' α β σ τ : Type} {V : Z → Type} {V' : Z' → Type}
theorem rings_empty : Leaves (fun k : (Seat L → kem.EK) × (Seat L → Ring kem) => ∀ s, (k.2 s).sent = (fun _ _ => none) ∧ (k.2 s).made = fun _ _ => 0) (rings L kem) := by
  unfold rings
  iterate 3 with_reducible refine leaves_bind (leaves_true _) fun _ _ => ?_
  exact leaves_pure fun _ => ⟨rfl, rfl⟩
attribute [local irreducible] rings

/-! ## A store at level 0 -/
/-- The store n holds the values of g. -/
structure Match (g : Ring kem) (n : Named L kem.CT) : Prop where
  (hk : n.hk = .inl g.hk) (held : n.held = fun j => .inl (g.held j)) (made : n.made = fun r k => .inl (g.made r k))
  sent : ∀ r k, (n.sent r k).map (fun y => (y.1, y.2.1)) = (g.sent r k).map fun y => (y.1, .inl y.2)
theorem each_pure {n : ℕ} (f : Fin n → α) : (each n fun i => pure (f i) : Prog Z V _) = pure f := by
  induction n with
  | zero => exact congrArg pure (Subsingleton.elim ..)
  | succ n ih => simp only [each, pure_then, ih]; exact congrArg pure (Fin.cons_self_tail f)
theorem put_map {γ : Type} {f : α → γ} {f' : β → γ} {a : ℕ → Number → α} {b : ℕ → Number → β} (h : ∀ r k, f (a r k) = f' (b r k))
    {r k x y} (e : f x = f' y) (r' k') : f (put a r k x r' k') = f' (put b r k y r' k') := by
  unfold put
  by_cases c : r' = r
  · subst c; by_cases d : k' = k <;> simp [*]
  · simp [*]
variable (F : Prims E L kem.CT) (C : Finset (Seat L)) (moment : Moment)
theorem vault_zero {s g v} {k : (Seat L → kem.EK) × (Seat L → Ring kem)} (use) (hs : s ∉ C) (m : Match g (v.ring s))
    (dk : g.dk = (k.2 s).dk) (x) : ∃ v', vault (V := V) F C 0 false (means k use) (s, x) v = pure ((g.answer F k.1 s.2 x).1, v') ∧
      Match (g.answer F k.1 s.2 x).2 (v'.ring s) ∧ (g.answer F k.1 s.2 x).2.dk = g.dk ∧ ∀ s' ≠ s, v'.ring s' = v.ring s' := by
  have coin (me : Number) : (if me.val < 128 then (v.ring s).held s.2 else (v.ring s).hk) =
      .inl (if me.val < 128 then g.held s.2 else g.hk) := by split_ifs; exacts [congrFun m.held _, m.hk]
  have key (ref : Ref) : (v.ring s).key ref = .inl (match ref with | .held j => g.held j | .made r k => g.made r k) := by
    cases ref; exacts [congrFun m.held _, congrFun (congrFun m.made _) _]
  have set {n : Named L kem.CT} {g' : Ring kem} (h : Match g' n) : Match g' (update v.ring s n s) := by rwa [update_self]
  cases x <;> simp only [vault, means, coin, key, Ring.answer]
  case sign => rw [m.held]; exact ⟨_, rfl, m, trivial, fun _ _ => rfl⟩
  case draw => exact ⟨_, rfl, m, trivial, fun _ _ => rfl⟩
  case point => rw [m.made]; exact ⟨_, rfl, m, trivial, fun _ _ => rfl⟩
  case tag ref _ => cases ref <;> exact ⟨_, rfl, m, trivial, fun _ _ => rfl⟩
  case test ref _ _ => rw [if_neg (by simp)]; cases ref <;> exact ⟨_, rfl, m, trivial, fun _ _ => rfl⟩
  case send =>
    rw [if_neg (by simp)]
    exact ⟨_, rfl, set ⟨m.hk, m.held, m.made, put_map m.sent (by simp)⟩, trivial, fun _ h => update_of_ne h ..⟩
  case link r me j tid got =>
    have e := m.sent r j
    rw [show ((v.ring s).sent r j).filter (fun _ => decide (s ∉ C)) = (v.ring s).sent r j by
      cases (v.ring s).sent r j <;> simp [hs]]
    rcases a : (v.ring s).sent r j with _ | ⟨c, h, d⟩ <;> rcases b : g.sent r j with _ | ⟨c', h'⟩ <;> rw [a, b] at e <;> cases e
    · exact ⟨_, rfl, m, rfl, fun _ _ => rfl⟩
    · simp only [Option.elim]
      rw [if_neg (by simp), if_neg (by simp), dk]
      exact ⟨_, rfl, set ⟨m.hk, m.held, funext fun r' => funext fun k' => put_map (f := id) (f' := Sum.inl)
        (fun r k => congrFun (congrFun m.made r) k) rfl r' k', put_map m.sent rfl⟩, trivial, fun _ h => update_of_ne h ..⟩
  case keep r rid handle share N =>
    rw [Named.record, if_neg hs, m.made, m.hk, show (fun j => _) = fun j => pure (Sum.inl (if j = s.2 then F.prf g.hk
      (.coinKey handle (F.hash (.inr (.record share fun j => if j.val < N then some (if j = s.2 then 0 else
        F.prf (g.made r (newNo j)) (.stored rid (min s.2 j) (max s.2 j))) else none)))) else
      F.prf (g.made r (newNo j)) (.stored rid (min s.2 j) (max s.2 j)))) from funext fun j => ?_, each_pure]
    · exact ⟨_, rfl, set ⟨rfl, rfl, rfl, m.sent⟩, trivial, fun _ h => update_of_ne h ..⟩
    · split_ifs with a b
      exacts [absurd b.1 (by decide), rfl, rfl]

/-! ## The real stores in the flat game -/
abbrev Bare : Oracles ⊕ Empty → Type := Joint Nothing
def Bare.law : (z : Oracles ⊕ Empty) → PMF (Bare z) := laws Oracles.dist fun e => e.elim
def direct : Box L kem.CT Bare (Lasting L kem) := fun x t =>
  (fun y => (y.1, t.1, y.2)) <$> vault F C 0 false (means t.1 fun _ _ x => sample x.dist) x t.2
/-- The run over the real stores, up to the last step. -/
def played (A : Adversary F) := stage F C cell (direct F C) (starting C 0) A
theorem real_law (fin : Forgery (types L kem.EK) → Players F → Prog Oracles Oracles.Ans α) (fin' : α → Vault L kem.CT → β)
    (A : Adversary F) (g) : fixed g (((players F C fin).comp (real F C fin')).run A ()) =
      lazy Bare.law (played F C A >>= fun r => (fin' · r.2.2.2) <$> (fin r.1 r.2.1).via cell) fun _ => none := by
  have host : (fun x t => boxed ((real F C fin').host x t)) = direct F C := funext fun x => funext fun t =>
    (boxed_eq _).trans ((Hop.via_map ..).trans (congrArg _ (vault_via ..)))
  have first : boxed ((real F C fin').first ()) = starting C 0 := (boxed_eq _).trans ((Hop.via_map ..).trans (congrArg _ (closed_via ..)))
  have last : ending F fin (real F C fin') = fun r => (fin' · r.2.2.2) <$> (fin r.1 r.2.1).via cell := funext fun r =>
    congrArg (((fin r.1 r.2.1).via cell) >>= ·) (funext fun a => (boxed_eq _).trans (Hop.via_pure ..))
  rw [chain_law, staging, host, first, last]
  rfl

/-! ## The simulation -/
theorem fixed_cell (G : (z : Oracles ⊕ Z) → Joint V z) (p : Prog Oracles Oracles.Ans α) :
    fixed G (p.via cell) = fixed (fun z => G (.inl z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
theorem fixed_closed (g : (z : Z) → V z) (g' : (z : Z') → V' z) (p : Closed α) : fixed g (closed p) = fixed g' (closed p) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact z.elim
theorem pure_true {a b : Prop} {_ : Decidable a} {_ : Decidable b} (h : a → b) :
    PMF.pure (decide a) true ≤ PMF.pure (decide b) true := by
  by_cases c : a
  · rw [decide_eq_true c, decide_eq_true (h c)]
  · rw [decide_eq_false c]; exact (PMF.pure_apply_of_ne false true nofun).trans_le zero_le
def Alike (c : Config (scheme F)) (w : Players F × Lasting L kem) : Prop := c.log = w.1.log ∧ Tidy C w.1 ∧
  (∀ i ∉ C, ∃ g, c.state i = (w.1.core i, g, w.2.1.1) ∧ Match g (w.2.2.ring i) ∧ g.dk = (w.2.1.2 i).dk) ∧
  ∀ i ∈ C, (c.state i).1 = w.1.core i
variable (G : (z : Oracles ⊕ Empty) → Bare z)
theorem code_le {i} (hi : i ∉ C) (p : Steps E L kem.CT α) (k v₀) (Φ Φ' : _ → ℝ≥0∞) (le : ∀ a g l v, Match g (v.ring i) →
    g.dk = (k.2 i).dk → (∀ s ≠ i, v.ring s = v₀.ring s) → Φ (a, g) ≤ Φ' (a, l, k, v)) (g l) (m : Match g (v₀.ring i))
    (dk : g.dk = (k.2 i).dk) : avg (fixed (fun z => G (.inl z)) (p.serve (answer F k.1 i.2) g)) Φ ≤
      avg (fixed G (p.serve (served F cell (direct F C) i) (l, k, v₀))) Φ' := by
  rw [avg_serve, avg_serve]
  refine val_le_rel (fun g (u : Trace E L × Lasting L kem) => u.2.1 = k ∧ Match g (u.2.2.ring i) ∧ g.dk = (k.2 i).dk ∧
    ∀ s ≠ i, u.2.2.ring s = v₀.ring s) ?_ ?_ p g (l, k, v₀) ⟨rfl, m, dk, fun _ _ => rfl⟩
  · rintro a g ⟨l, _, v⟩ ⟨rfl, b, c, d⟩; exact le a g l v b c d
  · rintro x g ⟨l, _, v⟩ X X' ⟨rfl, b, c, d⟩ next
    rcases x with z | x | x
    · exact (avg_pure ..).trans_le ((next _ _ _ ⟨rfl, b, c, d⟩).trans_eq (avg_pure ..).symm)
    · exact (avg_pure ..).trans_le ((next _ _ (hashed l x, _, v) ⟨rfl, b, c, d⟩).trans_eq (avg_pure ..).symm)
    · obtain ⟨v', e, b', c', d'⟩ := vault_zero (V := Bare) F C (fun _ _ x => sample x.dist) hi b c x
      simp only [served, direct]
      rw [e]
      exact (avg_pure ..).trans_le ((next _ _ (_, _, v') ⟨rfl, b', c'.trans c, fun s h => (d' s h).trans (d s h)⟩).trans_eq
        (avg_pure ..).symm)
theorem move_le (x : Move (scheme F)) (c w) (Φ Φ' : _ → ℝ≥0∞) (h : Alike F C c w)
    (le : ∀ r c' w', Alike F C c' w' → Φ (r, c') ≤ Φ' (r, w')) :
    avg (fixed (fun z => G (.inl z)) ((model F).answer x c)) Φ ≤ avg (fixed G (hosting F cell (direct F C) x w)) Φ' := by
  have same (r) : avg (PMF.pure (r, c)) Φ ≤ avg (PMF.pure (r, w)) Φ' := (avg_pure ..).trans_le ((le _ _ _ h).trans_eq (avg_pure ..).symm)
  obtain ⟨log, tidy, rings, bad⟩ := h
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact same _
  · by_cases ok : Allowed F w.1.log i n x
    swap
    · rw [Model.answer, if_neg (by rw [log]; exact ok), hosting, if_neg ok]; exact same _
    have hi : i ∉ C := fun m => ok.1 ((tidy.corrupt i).2 m)
    obtain ⟨g, e, m, dk⟩ := rings i hi
    have link {β : Type} (p : Prog Oracles Oracles.Ans β) (bad) :
        (onOracles p).serve ((scheme F).link bad i) c.shared = (·, c.shared) <$> p := by
      rw [onOracles, Proof.Text.serve_via, serve_kept (r := call) fun _ => rfl, via_self]
    rw [Model.answer, if_pos (by rw [log]; exact ok), hosting, if_pos ok, fixed_map, avg_map]
    refine (congrArg (avg · Φ) (PMF.pure_bind () _)).trans_le ?_
    show avg (fixed _ ((onOracles _).serve _ _ >>= _)) Φ ≤ _
    erw [link, map_then, map_then, fixed_bind, Hyb.avg_bind', e]
    dsimp only
    rw [tidy.seat, tidy.table]
    have kept := leaves_fixed G (Proof.Text.leaves_serve (step_kept (w.1.core i) n x) (served F cell (direct F C) i) (w.1.trace, w.2))
    refine (code_le F C G hi _ w.2.1 w.2.2 _ (fun y => if Kept (w.1.core i) n x y.1 then Φ' (some (y.1.1, notes w.1.log.pub.1.pk y.1.1),
      after F w.1 i n x y.1 y.2.1, y.2.2) else ⊤) (fun a g' l v b d f => ?_) g w.1.trace m dk).trans
      (avg_le_avg fun y u => (if_pos (kept y u)).le)
    split_ifs with u; swap; exact le_top
    refine (avg_pure ..).trans_le (le _ _ _ ⟨by rw [log]; rfl, tidy.after ok u _, fun j hj => ?_, fun j hj => ?_⟩)
    swap
    · have z : j ≠ i := fun e => hi (e ▸ hj)
      exact Eq.trans (b := (c.state j).1) (congrArg Prod.fst (dif_neg z)) ((bad j hj).trans (by symm; apply update_of_ne z))
    by_cases z : j = i
    · subst z; exact ⟨g', Eq.trans (b := (a.2, g', w.2.1.1)) (dif_pos rfl)
        (congrArg (·, g', w.2.1.1) (by symm; apply update_self)), b, d⟩
    · obtain ⟨g, e, m, dk⟩ := rings j hj
      exact ⟨g, Eq.trans (b := c.state j) (dif_neg z)
        (e.trans (congrArg (·, g, w.2.1.1) (by symm; apply update_of_ne z))), (f j z).symm ▸ m, dk⟩
  · rw [Model.answer, if_neg (show ¬ ((model F).corruptible c.log i ∧ _) from fun h => h.1)]; exact same _
  · exact x.elim
theorem last_le (f c w) (h : Alike F C c w) :
    fixed (fun z => G (.inl z)) ((fun b => decide b) <$> goal F moment f c) true ≤
      fixed G ((verdict F moment (fun _ => True) f w.1).via cell) true := by
  have all (P) (u : w.1.log.Born f.origin → P w.1.log f → Unsigned F moment w.1.log f) :
      fixed (fun z => G (.inl z)) ((fun b => decide b) <$> (model F).forged 4 P f c) true ≤
        fixed G ((verdict F moment (fun _ => True) f w.1).via cell) true := by
    rw [fixed_cell]
    simp only [Model.forged, Model.valid, verdict, h.1, then_map, then_assoc, pure_then, map_done, fixed_bind, bind_true, fixed_pure]
    exact avg_le_avg fun b _ => pure_true fun v => ⟨v.1, u v.1.2.1 v.2, trivial⟩
  exact all (Unsigned F moment) fun _ => id
theorem real_le {win : Goal (scheme F) (Forgery (types L kem.EK))}
    {fin : Forgery (types L kem.EK) → Players F → Prog Oracles Oracles.Ans Bool} (last : ∀ (G : (z : Oracles ⊕ Empty) → Bare z) f c w,
      Alike F C c w → fixed (fun z => G (.inl z)) ((fun b => decide b) <$> win f c) true ≤ fixed G ((fin f w.1).via cell) true)
    (A : Adversary F) : (model F).adv (.random Oracles.dist) C win A ≤
    (lazy Bare.law (played F C A >>= fun r => (fin r.1 r.2.1).via cell) (fun _ => none) true).toReal := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [Graupel.Out.law_random]
  have one (p : PMF Prop) : p True ≤ p.map (fun b => decide b) true := by
    rw [map_true]; exact le_of_eq_of_le (by simp [indB]) (ENNReal.le_tsum True)
  refine (one _).trans ?_
  rw [← lazy_map, ← Moment.tables.1 _ _ _ _ Bare Oracles.dist Bare.law Sum.inl (fun _ => id) _ Sum.inl_injective fun _ => PMF.map_id _]
  refine lazy_of_fixed _ fun G => le_of_eq_of_le (congrArg (· true) (fixed_cell G _)) ?_
  simp only [Model.game, Model.play, played, stage, opening, starting, scheme, then_map, map_then, then_assoc, pure_then]
  rw [fixed_bind, fixed_bind, bind_true, bind_true]
  erw [fixed_closed _ G]
  refine avg_le_avg fun k mk => ?_
  have empty := leaves_fixed G (leaves_via rings_empty _) k mk
  have deal := fixed_cell G ((dealt L).via fun z => call (Sum.inl z))
  rw [via_twice] at deal
  rw [fixed_bind, fixed_bind, bind_true, bind_true]
  erw [← deal]
  refine avg_le_avg fun d _ => ?_
  have given : (fun i => if i ∈ C then some (cores F k.1 d.1 d.2 i, k.2 i, k.1) else none) = (begun F C (issued C k) d).1.2 :=
    funext fun i => by simp only [begun, issued]; split_ifs <;> rfl
  erw [given]
  refine (fixed_run _ (model F).answer (fun f c => (fun b => decide b) <$> win f c) _ _).trans_le (le_of_le_of_eq ?_
    (fixed_run G (hosting F cell (direct F C)) (fun f w => (fin f w.1).via cell) _ _).symm)
  refine val_le_rel (Alike F C) (last G) (move_le F C G) _ _ _ ⟨rfl, tidy_begun .., fun i _ => ?_, fun _ _ => rfl⟩
  exact ⟨k.2 i, rfl, ⟨rfl, rfl, by rw [(empty i).2]; rfl, fun _ _ => by rw [(empty i).1]; rfl⟩, rfl⟩
theorem forge_le (A : Adversary F) : forge F moment C A ≤
    (lazy Bare.law (played F C A >>= fun r => (verdict F moment (fun _ => True) r.1 r.2.1).via cell) (fun _ => none) true).toReal :=
  real_le F C (fun G => last_le F C moment G) A

/-! ## The hop -/
theorem direct_wrote (s x t) : ∀ y ∈ (fixed G (direct F C (s, x) t)).support, Wrote s x t y.2 :=
  leaves_fixed G (leaves_then (vault_wrote F C _ _ _ s x t.1 t.2) fun _ => id)
theorem direct_listing (s x t) : ∀ y ∈ (fixed G (direct F C (s, x) t)).support, Listing (E := E) s x t y.2 :=
  leaves_fixed G (leaves_then (vault_listing F C _ _ _ s x t.1 t.2) fun _ => id)
theorem firm_rare (A : Adversary F) : avg (fixed G (played F C A)) (fun r => fails (Firm F C r.2 ∧ Once F r.2)) ≤
    (2 ^ 321)⁻¹ := by
  refine (stage_rare F C _ _ _ G (fun w => Firm F C w ∧ Once F w) requests (2 ^ 32) (2 ^ 384)⁻¹ (fun k m d => ?_)
    (fun w i r x good ok => (firm_step G (direct_wrote F C G) w i r x good.1 ok).and
      (once_step G (direct_listing F C G) w i r x good.2)) A).trans
    ((left_zero (m := 2 ^ 63) (by norm_num)).trans_eq (pow_ratio (n := 321) rfl))
  obtain ⟨a, b, c⟩ := leaves_fixed G (P := fun y : _ × Lasting L kem => y.2.2.ends = [] ∧ y.2.2.coins = [] ∧ y.2.2.kept = [])
    (leaves_map _ fun _ => ⟨rfl, rfl, rfl⟩) k m
  exact ⟨⟨⟨tidy_begun .., titled_first _ _ _⟩, fun e m => by simp [a] at m, nofun, ∅, ⟨b ▸ List.nodup_nil, fun e m => by simp [b] at m⟩, Nat.zero_le _⟩,
    c ▸ List.nodup_nil, fun e m => by simp [c] at m⟩
/-- The pair that the reduction to the hash returns. -/
def found (l : Trace E L) := (l.hashed ×ˢ l.hashed).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2
theorem found_of {l : Trace E L} (h : ¬ Apart F l) : ∃ x ∈ found F l, x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2 := by
  simp only [Apart, not_forall] at h
  obtain ⟨a, ha, b, hb, hit, ne⟩ := h
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
    (p := fun x : Hashed E L × Hashed E L => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2))).2
    ⟨(a, b), List.mem_product.2 ⟨ha, hb⟩, decide_eq_true ⟨ne, hit⟩⟩)
  exact ⟨p, hp, of_decide_eq_true (List.find?_some
    (p := fun x : Hashed E L × Hashed E L => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) hp)⟩
end Graupel.Reshare.Out
namespace Graupel.Reshare
open Classical Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Reshare.Out
open Graupel.Proof.Text (then_map map_twice)
open scoped ENNReal
attribute [local irreducible] rings
/-- The same for each last step fin P that loses unless the trace meets P. -/
theorem layered_of {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (A : Adversary F) {p : ℝ}
    {fin : (Trace E L → Prop) → Forgery (types L kem.EK) → Players F → Prog Oracles Oracles.Ans Bool}
    (same : ∀ f g, Apart F g.trace → fin (fun _ => True) f g = fin (Apart F) f g) (start : p ≤ (lazy Bare.law
      (played F C A >>= fun r => (fin (fun _ => True) r.1 r.2.1).via cell) (fun _ => none) true).toReal) :
    p ≤ collision F ((toCollision F C).run A ()) + 1 / 2 ^ 321 +
      Game.chance (real F C fitting) ((players F C (fin (Apart F))).run A) := by
  have : ∀ z : Empty, Countable (Nothing z) := fun z => z.elim
  have top : ((2 ^ 321)⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.2 (by positivity)
  unfold toCollision
  rw [← chance_comp, Game.chance, collision, odds, odds, fixed_map, real_law, real_law,
    ← lazy_map, show (1 / 2 ^ 321 : ℝ) = ((2 ^ 321)⁻¹ : ℝ≥0∞).toReal by simp, add_right_comm, add_comm (ENNReal.toReal _),
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) top]
  refine start.trans (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
    ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩, top⟩) ?_)
  refine (lazy_le Bare.law _ _ _ 1 _ fun G => ?_).trans_eq (by rw [one_mul])
  rw [then_map, fixed_bind, fixed_bind, fixed_bind, bind_true, bind_true, bind_true, one_mul]
  refine le_trans ?_ (add_le_add le_rfl (firm_rare F C G A))
  rw [← Hyb.avg_add, ← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  by_cases firm : Firm F C r.2 ∧ Once F r.2
  swap; exact le_add_left ((PMF.coe_le_one ..).trans_eq (if_neg firm).symm)
  refine le_add_right ?_
  by_cases apart : Apart F r.2.1.trace
  · refine le_add_right (le_of_eq ?_)
    simp only [same _ _ apart, fitting, firm.1.fits firm.2.1 apart, decide_true, Bool.and_true, id_map']
  · refine le_add_left ((PMF.coe_le_one ..).trans_eq (Eq.symm ?_))
    exact (congrArg (PMF.pure · true) (decide_eq_true (found_of F apart))).trans (PMF.pure_apply_self _)
theorem layered : Layered := fun _ _ _ F C moment A _ => layered_of F C A (fin := verdict F moment)
  (fun _ _ apart => by simp only [verdict, apart]; congr!) (forge_le F C moment A)
end Graupel.Reshare
