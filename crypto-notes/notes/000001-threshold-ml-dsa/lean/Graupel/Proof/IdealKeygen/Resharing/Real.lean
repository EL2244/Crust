import Graupel.Proof.IdealKeygen.Resharing.Plan
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Text Graupel.Reshare.Out
/-! # Graupel across resharing after the ideal key generation: the real game as players over the real stores -/
noncomputable section
namespace Graupel.Reshare.AfterKeygen
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (avg Nothing Game)
open Graupel.Proof.Text (map_twice map_done then_map then_assoc pure_then)
open Graupel.Reshare.Runs (flagging)
open Graupel.Tamper (Short)
open Graupel.Tamper.Release (Opens)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {τ β γ : Type} {F : Prims E L kem.CT}
attribute [local irreducible] rings Short

/-! ## The names of sharings in the trace -/
/-- Each input that names a dealt key is a, and each group key has its handle in l. -/
def Traced (a : HashInput E) (l : List Digest) (t : Trace E L) : Prop :=
  (∀ p T N, .sharing p T N ∈ t.base → .sharing p T N = a) ∧ ∀ p T N h, .inl (.group p T N h) ∈ t.runs → h ∈ l
/-- Marks the calls that hash a group key. -/
def groups : Ask E L kem.CT → Bool | .hash (.inr (.group ..)) => true | _ => false
theorem drawn_base (t : Trace E L) (x : KeyCall L kem.CT) (y) : (Out.drawn t x y).base = t.base := by
  unfold Out.drawn; split <;> rfl
theorem drawn_left {t : Trace E L} {x : KeyCall L kem.CT} {y z} (m : .inl z ∈ (Out.drawn t x y).runs) : .inl z ∈ t.runs := by
  unfold Out.drawn at m; split at m; exacts [(List.mem_cons.1 m).resolve_left nofun, m]
theorem groups_quiet {p : Steps E L kem.CT β} (q : Law.Calls groups p 0) {l : List Digest} {u : Trace E L × τ}
    (s : ∀ p T N h, .inl (.group p T N h) ∈ u.1.runs → h ∈ l) :
    Runs F (fun _ _ _ => True) p u fun _ u => ∀ p T N h, .inl (.group p T N h) ∈ u.1.runs → h ∈ l := by
  refine runs_quiet (I := fun u : Trace E L × τ => ∀ p T N h, .inl (.group p T N h) ∈ u.1.runs → h ∈ l) q
    (fun x u e s p T N h m => ?_) (fun x u y t _ s _ p T N h m => s p T N h (drawn_left m)) s
  rcases x with x | x
  · exact s p T N h m
  · rcases List.mem_cons.1 m with ⟨⟨⟩⟩ | m; exacts [(nomatch e), s p T N h m]
/-- Only round 7 hashes a group key, and the party then stores its share under the handle. -/
theorem step_groups (core : Seat L → Core E L) (i r) (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) (pk) {l : List Digest}
    {u : Trace E L × τ} (s : ∀ p T N h, .inl (.group p T N h) ∈ u.1.runs → h ∈ l) :
    Runs F (fun _ _ _ => True) ((core i).step r x) u fun y u => ∀ p T N h, .inl (.group p T N h) ∈ u.1.runs →
      h ∈ handles F core (.step i r x) (some (y.1, notes pk y.1)) ++ l := by
  have calm {δ : Type} {p : Steps E L kem.CT δ} {f : δ → List Digest} (q : Law.Calls groups p 0) :
      Runs F (fun _ _ _ => True) p u fun y u => ∀ p T N h, .inl (.group p T N h) ∈ u.1.runs → h ∈ f y ++ l :=
    (groups_quiet q s).mono fun _ _ a p T N h m => List.mem_append_right _ (a p T N h m)
  have links (me tid) (caps : Number → Option kem.CT) : Law.Calls groups (each 256 fun k => (caps k).elim (pure ()) fun got =>
      keys (.link r me k tid got) : Steps E L kem.CT _) 0 :=
    calls_each (n := 0) fun j => by cases caps j; exacts [calls_pure _, free_call rfl]
  unfold Core.step
  dsimp only
  split
  · exact calm (calls_pure _)
  · cases (core i).held; exact calm (calls_pure _)
    exact calm (Law.calls_map.2 (calls_via (k := 0) (Out.calls_none _) fun y => by cases y <;> exact calls_call _ le_rfl))
  · split_ifs; swap; exact calm (calls_pure _)
    cases (core i).role _; exact calm (calls_pure _)
    exact calm (Law.calls_map.2 (calls_add (n := 0) (m := 0) (calls_sample _) fun _ => calls_add (n := 0) (m := 0) (free_call rfl)
      fun _ => calls_add (n := 0) (m := 0) (free_call rfl) fun _ => calls_add (n := 0) (m := 0)
        (free_whenever fun _ => free_call rfl) fun _ => calls_pure _))
  rename_i m e
  cases Runs.action_msg e
  refine Runs.map (P := fun y u => ∀ p T N h, .inl (.group p T N h) ∈ u.1.runs →
    h ∈ handles F core (.step i r (.inr (.inr m))) (some (.inr y.1, notes pk (.inr y.1))) ++ l) ?_ fun _ _ => id
  unfold advance
  dsimp only
  split
  case h_6 o rid view share v k now =>
    split_ifs; swap; exact calm (calls_pure _)
    refine runs_hash (runs_key fun _ t _ => runs_hash (Runs.map (groups_quiet (l := F.hash (.inr (.handle view k)) :: l)
      ?_ fun p T N h m => ?_) fun _ _ a p T N h m => ?_))
    · exact free_whenever fun _ => free_call rfl
    · rcases List.mem_cons.1 m with ⟨⟨⟩⟩ | m; exact List.mem_cons_self ..
      exact List.mem_cons_of_mem _ (s p T N h ((List.mem_cons.1 m).resolve_left nofun))
    · simp only [handles, now]; exact a p T N h m
  all_goals
    refine calm ?_
    repeat' first
      | exact calls_pure _ | exact free_call rfl | exact free_whenever fun _ => free_call rfl
      | exact Law.calls_map.2 (free_whenever fun _ => free_call rfl)
      | with_reducible exact links ..
      | refine calls_ite ?_ ?_ | refine calls_add (n := 0) (m := 0) ?_ fun _ => ?_
theorem step_named (silent : Silent) (c : Core E L) (r) (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) {a : HashInput E}
    {u : Trace E L × τ} (s : ∀ p T N, .sharing p T N ∈ u.1.base → .sharing p T N = a) :
    Runs F (fun _ _ _ => True) (c.step r x) u fun _ u => ∀ p T N, .sharing p T N ∈ u.1.base → .sharing p T N = a := by
  refine runs_quiet (I := fun u : Trace E L × τ => ∀ p T N, .sharing p T N ∈ u.1.base → .sharing p T N = a) (silent _ _ _ _ c r x)
    (fun x u e s p T N m => ?_) (fun x u y t _ s _ p T N m => s p T N (drawn_base u.1 x y ▸ m)) s
  rcases x with x | x
  · rcases List.mem_cons.1 m with rfl | m; exacts [(nomatch e), s p T N m]
  · exact s p T N m
/-- Without a collision among the inputs that are hashed, and with no share under the picked handle, no two inputs of the
trace have one hash. -/
theorem Traced.apart {a l} {t : Trace E L} (h : Traced a l t) {handle table} (new : ∀ y ∈ handle, y ∉ l)
    (once : ∀ x ∈ t.hashed.map (standing (title handle table)), ∀ y ∈ t.hashed.map (standing (title handle table)),
      F.hash x = F.hash y → x = y) : Apart (F.naming (title handle table)) t := by
  have kinds (x) (m : x ∈ t.hashed) : x = .inl a ∧ standing (title handle table) x = title handle table ∨
      standing (title handle table) x = x ∧ x ≠ title handle table := by
    rcases List.mem_append.1 m with n | n <;> obtain ⟨x, k, rfl⟩ := List.mem_map.1 n
    · cases x
      case sharing => exact .inl ⟨congrArg _ (h.1 _ _ _ k), rfl⟩
      all_goals exact .inr ⟨rfl, by cases handle <;> nofun⟩
    · refine .inr ⟨rfl, fun e => ?_⟩
      obtain ⟨_ | _, m', ⟨⟩⟩ := List.mem_filterMap.1 k
      cases handle <;> cases e
      exact new _ rfl (h.2 _ _ _ _ m')
  intro x m y n e
  have e := once _ (List.mem_map_of_mem m) _ (List.mem_map_of_mem n) e
  rcases kinds x m with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases kinds y n with ⟨c, d⟩ | ⟨c, d⟩
  exacts [a.trans c.symm, (d (c.symm.trans (e.symm.trans b))).elim, (b (a.symm.trans (e.trans d))).elim, a.symm.trans (e.trans c)]

/-! ## The run after the change -/
variable (F) (C : Finset (Seat L)) (G : (z : Oracles ⊕ Empty) → Bare z)
/-- The run over the real stores. -/
def plain (κ : Keys) (x : Party → RQ) (k : Rings L kem) := run F C cell (fun _ => direct F C) κ k.1 x (k, .start C 0 k.2)
theorem hosting_traced (silent : Silent) (x : Move (scheme F)) (w : Players F × Out.Lasting L kem) {a l} (h : Traced a l w.1.trace) :
    ∀ r ∈ (fixed G (Out.hosting F cell (direct F C) x w)).support, Traced a (handles F w.1.core x r.1 ++ l) r.2.1.trace := by
  have same (l') : Traced a (l' ++ l) w.1.trace := ⟨h.1, fun p T N y m => List.mem_append_right _ (h.2 p T N y m)⟩
  intro r m
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((fixed_map ..) ▸ m :); exact same _
  · by_cases ok : Allowed F w.1.log i n x
    · rw [Out.hosting, if_pos ok, fixed_map] at m
      obtain ⟨y, k, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      exact ⟨(step_named silent _ n x (u := (w.1.trace, w.2)) h.1).support G (fun _ _ _ _ => trivial) y k,
        (step_groups w.1.core i n x _ (u := (w.1.trace, w.2)) h.2).support G (fun _ _ _ _ => trivial) y k⟩
    · rw [Out.hosting, if_neg ok] at m; cases (PMF.mem_support_pure_iff ..).1 m; exact same _
  · cases (PMF.mem_support_pure_iff ..).1 m; exact same _
  · exact x.elim
variable {F} in
/-- A win in the real run is a win of the players, on a trace with no group key under the picked handle. -/
theorem played_le (silent : Silent) (s : Scene L kem) (q : Player (s.prims F))
    (empty : ∀ i, (s.k.2 i).sent = (fun _ _ => none) ∧ (s.k.2 i).made = fun _ _ => 0) :
    fixed G ((played F C Opens s q).via cell) true ≤ avg (fixed G (plain (s.prims F) C s.κ s.x s.k q)) fun r =>
      fixed G ((Release.verdict (s.prims F) (fun t => ∃ a l, Traced a l t ∧ ∀ y ∈ s.handle, y ∉ l) r.1 r.2.1.1 r.2.2).via cell) true := by
  rw [fixed_cell, played]
  revert q
  generalize s.prims F = F
  intro q
  refine (fixed_run _ _ (fun f (c : Config (scheme F) × List (Release.Entry L) × List Digest) =>
    (fun b => decide ((∀ y ∈ s.handle, y ∉ c.2.2) ∧ b)) <$> (model F).forged 4 (Release.Unsigned F c.2.1) f c.1) _ _).trans_le
    (le_of_le_of_eq ?_ (Graupel.Out.avg_serve ..).symm)
  refine val_le_rel (fun c w => Alike F C c.1 (w.1.1, w.1.2.1) ∧ c.2.1 = w.2 ∧
      Traced (.sharing s.κ.table.toPublished (L.t 0) (L.n 0)) c.2.2 w.1.1.trace) (fun f c w h => ?_) (fun x c w Φ Φ' h le => ?_) _ _ _
    ⟨⟨rfl, tidy_begun .., fun i _ => ⟨s.k.2 i, rfl, ⟨rfl, rfl, by rw [(empty i).2]; rfl, fun _ _ => by rw [(empty i).1]; rfl⟩, rfl⟩,
      fun _ _ => rfl⟩, rfl, fun _ _ _ => List.mem_singleton.1, fun _ _ _ _ m => by obtain ⟨_, e⟩ := mem_first m; cases e⟩
  · rw [fixed_cell]
    simp only [Model.forged, Model.valid, Release.verdict, h.1.1, h.2.1, then_map, then_assoc, pure_then, map_done, fixed_bind,
      bind_true, fixed_pure]
    exact avg_le_avg fun b _ => pure_true fun v => ⟨v.2.1, v.2.2, _, _, h.2.2, v.1⟩
  have core : (fun s => (c.1.state s).1) = w.1.1.core := funext fun s => by
    by_cases m : s ∈ C
    exacts [h.1.2.2.2 s m, let ⟨_, e, _⟩ := h.1.2.2.1 s m; congrArg (·.1) e]
  have a : (fun r => (r.1, r.2.1, r.2.2.1)) <$> flagging F C cell (fun _ => direct F C) x w.1 =
      Out.hosting F cell (direct F C) x (w.1.1, w.1.2.1) := by
    rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
    · exact map_twice ..
    · simp only [flagging, Out.hosting]
      split_ifs; exacts [map_twice .., rfl]
    · rfl
    · exact x.elim
  rw [noted, fixed_map, fixed_map, Hyb.avg_map, Hyb.avg_map]
  simp only [show ∀ i, (c.1.state i).1 = w.1.1.core i from congrFun core]
  refine (move_le F C G x c.1 _ _ (fun r => if Traced (.sharing s.κ.table.toPublished (L.t 0) (L.n 0))
      (handles F w.1.1.core x r.1 ++ c.2.2) r.2.1.trace then
      ⨅ f, Φ' (r.1, (r.2.1, r.2.2, f), entries F Opens s.κ w.1.1.core x r.1 ++ w.2) else ⊤) h.1 fun r c' w' u => ?_).trans ?_
  · split_ifs with k; exacts [le_iInf fun f => le _ _ _ ⟨u, by rw [h.2.1], k⟩, le_top]
  refine (avg_le_avg fun r m => (if_pos (hosting_traced F C G silent x _ h.2.2 r m)).le).trans ?_
  rw [← a, fixed_map, Hyb.avg_map]
  exact avg_le_avg fun r _ => iInf_le _ r.2.2.2
theorem plain_rare (κ x) (k : Rings L kem) (q) : avg (fixed G (plain F C κ x k q))
    (fun r => fails (Firm F C (r.2.1.1, r.2.1.2.1) ∧ Once F (r.2.1.1, r.2.1.2.1))) ≤ (2 ^ 321)⁻¹ :=
  (run_rare F C cell κ _ G (fun w => Firm F C w ∧ Once F w) requests (2 ^ 32) (2 ^ 384)⁻¹ _ _ _
    ⟨⟨⟨tidy_begun .., titled_first _ _ _⟩, fun _ m => absurd m List.not_mem_nil, nofun, ∅, ⟨List.nodup_nil, List.forall_mem_nil _⟩, Nat.zero_le _⟩,
      List.nodup_nil, List.forall_mem_nil _⟩
    (fun w i r x good ok => (firm_step G (direct_wrote F C G) w i r x good.1 ok).and
      (once_step G (direct_listing F C G) w i r x good.2)) q).trans
    ((left_zero (m := 2 ^ 63) (by norm_num)).trans_eq (pow_ratio (n := 321) rfl))

/-! ## The hop -/
omit G in
theorem real_chain (chain : Chain) (fin : ∀ g, Forgery (types L kem.EK) → Players (F.naming g) → List (Release.Entry L) →
      Prog Oracles Oracles.Ans β) (lost : β) (fin' : β → Vault L kem.CT → γ) (ψ : γ → Bool) (A : Adversary F)
    (loses : ∀ v, ψ (fin' lost v) = false) (blind : ∀ a v ring, fin' a { v with ring := ring } = fin' a v) :
    odds (ψ <$> (((playing F C fin lost).comp (picking F C β)).comp (real F C fin')).run A ()) =
      (lazy Bare.law (whole F C cell (fun s q => plain (s.prims F) C s.κ s.x s.k q >>= fun r =>
        (fun a => ψ (fin' a r.2.1.2.1.2)) <$> (fin _ r.1 r.2.1.1 r.2.2).via cell) A) (fun _ => none) true).toReal :=
  chain E L kem F C Empty β γ Nothing _ 0 false _ fin lost fin' ψ A loses blind
theorem found_in {α : Type} {P : α → Prop} {d : ∀ x, Decidable (P x)} {l : List α} {a} (m : a ∈ l) (h : P a) :
    ∃ x ∈ l.find? fun x => @decide (P x) (d x), P x := by
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun x => @decide (P x) (d x))).2 ⟨a, m, decide_eq_true h⟩)
  exact ⟨x, e, of_decide_eq_true (List.find?_some (p := fun x => @decide (P x) (d x)) e)⟩
theorem layered_of (moved : Moved) (silent : Silent) (chain : Chain) : Layered := fun E L kem F C A _ => by
  have : ∀ z : Empty, Countable (Nothing z) := fun z => z.elim
  have top : ((2 ^ 321)⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.2 (by positivity)
  beta_reduce
  unfold toCollision caller toStores
  rw [← chance_comp, Game.chance, ← id_map (Layer.run (Layer.comp _ (real F C fitting)) A ()),
    real_chain F C chain _ _ fitting id A (fun _ => rfl) fun _ _ _ => rfl, collision,
    real_chain F C chain _ none (fun o _ => o) _ A (fun _ => decide_eq_false nofun) fun _ _ _ => rfl, moved,
    ← Moment.tables.1 _ _ _ _ Bare Oracles.dist Bare.law Sum.inl (fun _ => id) _ Sum.inl_injective fun _ => PMF.map_id _,
    show (1 / 2 ^ 321 : ℝ) = ((2 ^ 321)⁻¹ : ℝ≥0∞).toReal by simp, add_right_comm, add_comm (ENNReal.toReal _),
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩, top⟩) ?_
  refine (lazy_le Bare.law _ _ _ 1 _ fun G => ?_).trans_eq (by rw [one_mul])
  rw [one_mul]
  refine le_of_eq_of_le (congrArg (fixed G · true) (whole_via F C call cell ..)) (whole_le F C G (fun s q _ empty => ?_) A)
  refine (played_le C G silent s q empty).trans (le_trans ?_ (add_le_add le_rfl (plain_rare _ C G s.κ s.x s.k q)))
  rw [fixed_bind, fixed_bind, bind_true, bind_true, ← Hyb.avg_add, ← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  by_cases firm : Firm (s.prims F) C (r.2.1.1, r.2.1.2.1) ∧ Once (s.prims F) (r.2.1.1, r.2.1.2.1)
  swap; exact le_add_left ((PMF.coe_le_one ..).trans_eq (if_neg firm).symm)
  refine le_add_right ?_
  by_cases once : ∀ x ∈ r.2.1.1.trace.hashed.map (standing (title s.handle s.κ.table)),
    ∀ y ∈ r.2.1.1.trace.hashed.map (standing (title s.handle s.κ.table)), F.hash x = F.hash y → x = y
  · refine le_add_right ?_
    simp only [Release.verdict, Hop.via_map, map_twice, fixed_map, map_true]
    refine avg_le_avg fun b _ => ?_
    unfold indB
    split_ifs with u v <;> try simp only [le_refl, zero_le]
    obtain ⟨ok, new, a, l, h, out⟩ := of_decide_eq_true u
    have apart := h.apart out once
    exact (v (Bool.and_eq_true_iff.2 ⟨decide_eq_true ⟨ok, new, apart⟩, decide_eq_true (firm.1.fits firm.2.1 apart)⟩)).elim
  · refine le_add_left ((PMF.coe_le_one ..).trans_eq (Eq.symm ?_))
    simp only [not_forall] at once
    obtain ⟨a, ha, b, hb, hit, ne⟩ := once
    exact (congrArg (PMF.pure · true) (decide_eq_true (found_in (a := (a, b)) (List.mem_product.2 ⟨ha, hb⟩) ⟨ne, hit⟩))).trans
      (PMF.pure_apply_self _)
end Graupel.Reshare.AfterKeygen
