import Ml87.Glaze.Centred.Game.Proof.Honest.PoolSteps
import Ml87.Glaze.Joined.Proof.Honest.Path
import Ml87.Glaze.Joined.Proof.Runs.Played
import Ml87.Glaze.Centred.Game.Proof.Honest.PoolOracles
-- A copy of `Glaze.Joined.Proof.Runs.Named` at the constants of ML-DSA-87.
/-! # Under an installed file, the honest run with names is the honest run that names the file -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.KeyOnly hiding fixed_bind fixed_map fixed_serve
open Common.Threshold Common.Threshold.Witness Common.Subgaussian Function Classical JointTest Glaze.Game.Run Matrix
open Finset hiding image pi
variable {Γ : Setting} {α β : Type}

/-! ## Tools -/
/-- A result under random oracles is a result under some table in the supports. -/
theorem table_of_lazy {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) {a} (T) (hT : ∀ z v, T z = some v → v ∈ (ν z).support) (h : a ∈ (lazy ν p T).support) :
    ∃ g, (∀ z, g z ∈ (ν z).support) ∧ (∀ z v, T z = some v → g z = v) ∧ a ∈ (fixed g p).support := by
  induction p generalizing T with
  | ret b =>
    refine ⟨fun z => (T z).getD (ν z).support_nonempty.some, fun z => ?_, fun z v e => by simp only [e]; rfl, h⟩
    dsimp only
    cases e : T z
    exacts [(ν z).support_nonempty.some_mem, hT _ _ e]
  | draw l k ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    exact (ih b T hT h).imp fun g e => ⟨e.1, e.2.1, (PMF.mem_support_bind_iff ..).2 ⟨b, hb, e.2.2⟩⟩
  | ask z k ih =>
    rw [lazy] at h
    split at h
    · rename_i v e
      exact (ih v T hT h).imp fun g e' => ⟨e'.1, e'.2.1, by rw [fixed, e'.2.1 z v e]; exact e'.2.2⟩
    · rename_i e
      obtain ⟨v, hv, h⟩ := (PMF.mem_support_bind_iff ..).1 h
      refine (ih v _ (fun y w i => ?_) h).imp fun g e' => ⟨e'.1, fun y w i => e'.2.1 y w ?_, by rw [fixed, e'.2.1 z v (update_self ..)]; exact e'.2.2⟩
      · by_cases c : y = z
        · subst c; rw [update_self] at i; cases i; exact hv
        · rw [update_of_ne c] at i; exact hT y w i
      · rwa [update_of_ne fun j => by subst j; cases e.symm.trans i]
theorem serve_congr {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {P : Q → Prop} {p : Prog Q R α} (hp : Only P p)
    {k k' : (x : Q) → σ → Prog Q' R' (R x × σ)} (e : ∀ x, P x → k x = k' x) {h : (x : Q') → β → PMF (R' x × β)} (s t) :
    lawWith h (p.serve k s) t = lawWith h (p.serve k' s) t := by
  induction p generalizing s t with
  | ret a => rfl
  | draw l f ih => exact Witness.bind_congr_support _ _ _ fun b hb => ih b (hp b hb) s t
  | ask x f ih =>
    change lawWith h (k x s >>= _) t = lawWith h (k' x s >>= _) t
    rw [e x hp.1, lawWith_seq, lawWith_seq]
    exact congrArg _ (funext fun r => ih _ (hp.2 _) ..)
section Game
variable {O : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO} (G : (x : O) → RO x) (M : Model 𝒮)
theorem mem_returns {C A msg H} {F : Prop → Public → Prop} (verify : ∀ pub s, fixed G (𝒮.verify pub pub.1.pk msg s) = .pure (accAt H pub.1.pk msg s)) :
    True ∈ (fixed G (M.game C (returns msg F) A)).support ↔
      ∃ k s, (k, some s) ∈ (fixed G ((fun r => (r.2.log.pub.1, r.1)) <$> M.play C A)).support ∧ F (accAt H k.pk msg s) k := by
  simp only [Model.game, fixed_map, mem_support_fixed_bind, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨⟨_ | s, c⟩, hr, win⟩
    · simp [returns] at win
    · refine ⟨_, s, ⟨_, hr, rfl⟩, ?_⟩
      simpa only [returns, Option.elim_some, fixed_map, verify, PMF.pure_map, PMF.mem_support_pure_iff, eq_iff_iff, true_iff] using win
  · rintro ⟨_, s, ⟨⟨_, c⟩, hr, ⟨⟩⟩, win⟩
    refine ⟨_, hr, ?_⟩
    simpa only [returns, Option.elim_some, fixed_map, verify, PMF.pure_map, PMF.mem_support_pure_iff, eq_iff_iff, true_iff] using win
/-- The network carries a coordinator whose command finds no run started. -/
theorem relay_led {bad pub ok S} {code : Codes 𝒮} (same : code = (𝒮.step · 0)) (free : ∀ x, ok x → ∀ w, Trace bad ok S w → ∀ i, M.allows w i 0 x) {p : Prog (Act 𝒮) Act.Ans α}
    (led : Led ok p) {u w} (h : Tied bad pub ok S u w) (new : ∀ j t, ¬ u.2.log.Started j 0 t) :
    Cpl (fun r r' => r.1 = r'.1 ∧ Tied bad pub ok S r.2 r'.2) (lawWith (under (game G M) (carry code S)) p u) (lawWith (direct G bad code S) p w) := by
  have honest (i) : code i = if bad i then code i else 𝒮.step i 0 := by rw [same, ite_self]
  rcases led with l | ⟨x, k, rfl, hx, l⟩
  · exact relay_run G M honest free _ l h
  · rw [lawWith_call_seq, lawWith_call_seq]
    refine (relay_round G M honest hx (free x hx) h fun _ => new).bind fun r r' e => ?_
    have := relay_run G M honest free _ (l r.1) e.2
    rwa [e.1] at this ⊢
end Game
theorem only_mapped {Q : Type} {R : Q → Type} {P : Q → Prop} {p : Prog Q R α} {f : α → β} (h : Only P p) : Only P (f <$> p) := only_bind h fun _ => trivial
/-- List reads no proof. -/
theorem list_blind {V : Session Γ} {h : (x : _) → β → PMF _} (i id S B os s t) : lawWith h ((scheme₃ Γ V).step i 0 (.inr (.list id S B, os)) () s) t =
    lawWith h ((scheme₃ Γ V).step i 0 (.inr (.list id S B, fun _ => none)) () s) t := by
  simp only [step₃, lawWith_map, lawWith_via]
  refine congrArg _ (congrArg _ (serve_congr (P := fun y => (∀ r c, y ≠ .inr (.inr (.verify r c))) ∧ ∀ r c, y ≠ .inr (.inr (.verifyKey r c))) ?_ ?_ ..))
  · simp only [Sum.map_inr, step₂, outer]
    split_ifs
    · trivial
    rw [via_map, via_call]
    refine only_mapped (only_mapped (only_serve (P := fun y => (∃ id S B, y = Sum.inr (Ask.join id S B)) ∨ ∃ id e, y = Sum.inr (Ask.enter id e))
      (only_mapped (only_serve (P := fun y => ∃ id S B, y = Op.join id S B) ?_ ?_ _)) ?_ _))
    · simp only [control]
      split_ifs
      exacts [⟨⟨_, _, _, rfl⟩, fun _ => by dsimp only [bind, Prog.bind]; split_ifs <;> trivial⟩, trivial]
    · rintro _ v ⟨id, S, B, rfl⟩
      refine ⟨.inl ⟨_, _, _, rfl⟩, fun ok => ?_⟩
      cases ok
      exacts [trivial, fun _ _ => ⟨.inr ⟨_, _, rfl⟩, fun _ => trivial⟩]
    · rintro _ v (⟨id, S, B, rfl⟩ | ⟨id, e, rfl⟩)
      · refine ⟨⟨nofun, nofun⟩, fun | none => trivial | some _ => only_bind (p := each _ _) (only_loop fun _ => only_loop fun _ => ?_) fun _ => trivial⟩
        split_ifs
        exacts [⟨⟨nofun, nofun⟩, fun _ => trivial⟩, trivial]
      · simp only [adapt, Ask.pool]
        cases v id
        exacts [trivial, fun _ _ => ⟨⟨nofun, nofun⟩, fun _ _ _ => ⟨⟨nofun, nofun⟩, fun _ => trivial⟩⟩]
  · rintro ((_ | _) | y | y) m
    exacts [rfl, rfl, by cases y <;> rfl, by cases y <;> first | rfl | exact (m.1 _ _ rfl).elim | exact (m.2 _ _ rfl).elim]

/-! ## One step -/
section Step
variable {P : Below Γ} {G : (z : Hash₇ P) → Hashes₇ P z} {bad : Party Γ.ρ → Prop} {i : Party Γ.ρ} {z : P.Shared} {s : (scheme₇ P).State}
def upAsk (y : Hash₇ P ⊕ P.Ask) := call (R := Two (Hashes₇ P) P.Ans) y
def upPub {β : Type} (p : Public₇ β) := p.via fun | .inl y => upAsk (P := P) (.inl (.inl (.inl y))) | .inr z => upAsk (.inl (.inr z))
def upBelow (i : Party Γ.ρ) (s : P.State) (y : Command (types Γ) ⊕ P.In) := (P.step i 0 y () s).via fun | .inl z => upAsk (.inl (.inl z)) | .inr x => upAsk (.inr x)
theorem up_step (x) : (scheme₇ P).step i 0 x () s = (fun r => (r.1, r.2.1, s.2.1, r.2.2)) <$> wrapped s.2.1 upPub (upBelow i s.1) s.1 s.2.2 x := rfl
theorem fixed_below (p : Prog _ (Two (fun _ => Out) P.RO) α) : fixed G (onOracles p) = fixed (fun z => G (.inl z)) p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => exact ih _
/-- A step that passes the input `y` on is the step below. -/
theorem below_step {x y} (h : x.elim (fun t => some (.inl t)) (fun x => (s.2.2.inward x).map .inr) = some y) :
    lawWith (desk (𝒮 := scheme₇ P) G bad i) ((scheme₇ P).step i 0 x () s) z =
      (lawWith (desk (𝒮 := P.scheme) (fun z => G (.inl z)) bad i) (P.step i 0 y () s.1) z).map fun r => (((.inner r.1.1.1, r.1.1.2), r.1.2, s.2), r.2) := by
  have e : lawWith (desk (𝒮 := scheme₇ P) G bad i) (upBelow i s.1 y) z = lawWith (desk (𝒮 := P.scheme) (fun z => G (.inl z)) bad i) (P.step i 0 y () s.1) z := by
    rw [upBelow, lawWith_via]
    refine congrArg (lawWith · _ z) (funext₂ ?_)
    rintro (y | y) z
    exacts [lawWith_call .., (lawWith_call ..).trans (fixed_below _)]
  rw [up_step, ← e]
  rcases x with x | x
  · cases h
    simp only [wrapped, lawWith_map, PMF.map_comp]; rfl
  obtain ⟨y, h', rfl⟩ := Option.map_eq_some_iff.1 h
  cases x
  · cases h'
  all_goals simp only [wrapped, h', Option.elim_some, lawWith_map, PMF.map_comp]; rfl
theorem install_step {r file kept S} (long : file.length = 619072) (ls : Γ.Δ.listed S r) (name : ∀ a b c, G (.inr (.name a b c)) = (0 : Dig)) :
    lawWith (desk (𝒮 := scheme₇ P) G bad i) ((scheme₇ P).step i 0 (.inr (.install r file (some kept))) () s) z =
      .pure (((.installed (some (r, 0)), []), s.1, s.2.1, update s.2.2 (r, 0) (some file)), z) := by
  have ask (y) : lawWith (desk (𝒮 := scheme₇ P) G bad i) (upPub (ora₇ y)) z = .pure (G (.inr y), z) := (PMF.pure_bind ..).trans rfl
  have read := reads_still (desk (𝒮 := scheme₇ P) G bad i) z
  have : lawWith (desk (𝒮 := scheme₇ P) G bad i) (upPub (install Γ s.2.1 r file (some kept))) z = .pure (some (r, 0), z) := by
    rw [install, if_pos ⟨long, _, ls⟩]
    exact read.bind (ask _) (name .. ▸ read.map _ (ask _))
  rw [up_step, wrapped, lawWith_map, lawWith_map, this, PMF.pure_map, PMF.pure_map]
  rfl
end Step
abbrev lowest (Γ : Setting) : Below Γ := argued Γ (early Γ)
variable {V : Session Γ}
/-- The table with names: digests are zero. -/
def withNames (G : Table₄ Γ) : (z : Hash₇ (argued Γ V)) → Hashes₇ (argued Γ V) z
  | .inl z => G z | .inr (.trial bd r n) => (Ora₇.trial bd r n).law.support_nonempty.some | .inr (.basis ..) | .inr (.picks _) | .inr (.name ..) => (0 : Dig)
def named (sn : Sn) (x : Command (types Γ) ⊕ In₃ Γ) : Command (types Γ) ⊕ In₇ (argued Γ V) :=
  x.map id fun | (.list id S B, _) => .request id S B.blocks sn | y => .other y
variable {G : Table₄ Γ} {bad : Party Γ.ρ → Prop} {i : Party Γ.ρ} {J : Job Γ} {z : V.State} {Qa Qs : ℕ}
theorem named_step {x} (hx : Sent₃ J x) {s : (scheme₇ (argued Γ V)).State} (hs : s.2.2 J.B.sn = some J.B.file) :
    lawWith (desk (𝒮 := scheme₇ (argued Γ V)) (withNames G) bad i) ((scheme₇ (argued Γ V)).step i 0 (named J.B.sn x) () s) z =
      (lawWith (desk (𝒮 := scheme₃ Γ V) G bad i) ((scheme₃ Γ V).step i 0 x () s.1) z).map fun r => (((.inner r.1.1.1, r.1.1.2), r.1.2, s.2), r.2) := by
  have other (x) (h : (argued Γ V).listed x = none) : (s.2.2.inward (.other x)).map (Sum.inr (α := Command (types Γ))) = some (.inr x) := by rw [Shelf.inward, if_pos h]; rfl
  rcases x with x | ⟨x, os⟩
  · exact below_step rfl
  cases x
  case list id S B =>
    obtain ⟨rfl, rfl⟩ := hx
    rw [list_blind]
    exact below_step (congrArg (fun o : Option Bytes => (o.map fun file => (argued Γ V).list J.id S ⟨J.B.blocks, J.B.row, J.B.name, file⟩).map Sum.inr) hs)
  all_goals exact below_step (x := .inr (.other _)) (by rw [Sum.elim_inr, other]; rfl)

/-! ## The acts of the coordinator -/
variable (J) in
def Mirror (w : Whole (scheme₇ (argued Γ V))) (w' : Whole (scheme₃ Γ V)) : Prop :=
  (∀ i ∈ J.S, (w.1 i).1 = w'.1 i ∧ (w.1 i).2.2 J.B.sn = some J.B.file) ∧ w.2 = w'.2
theorem named_round (x w w') (ok : Sent₃ J x) (m : Mirror J w w') : Cpl (fun r r' => (∀ i, r.1 i = (r'.1 i).map .inner) ∧ Mirror J r.2 r'.2)
    (direct (withNames G) bad ((scheme₇ (argued Γ V)).step · 0) J.S (.round (named J.B.sn x)) w) (direct G bad ((scheme₃ Γ V).step · 0) J.S (.round x) w') := by
  refine cpl_each₃ _ _ (fun _ => Mirror J) (fun _ (y : Option (Said₇ (argued Γ V))) (y' : Option (Said₃ Γ)) => y = y'.map (Said₇.inner (P := argued Γ V))) (fun i w w' m => ?_) m
  unfold turnAt turn
  split_ifs with hi
  swap; · exact Coupled.pure ⟨rfl, m⟩
  obtain ⟨a, b⟩ := m.1 i hi
  refine Coupled.map (Cpl.draw _ fun _ _ => ?_)
  rw [named_step ok b, a, m.2]
  refine Cpl.map_left ((Cpl.self _).imp ?_)
  rintro r _ ⟨rfl, -⟩
  refine ⟨rfl, fun j hj => ?_, rfl⟩
  by_cases k : j = i
  · subst k; simpa only [update_self, true_and] using b
  · simpa only [update_of_ne k] using m.1 j hj
theorem naming_cpl (x w w') (ok : ∀ y, x = .round y → Sent₃ J y) (m : Mirror J w w') : Cpl (fun r r' => r.1 = r'.1 ∧ Mirror J r.2 r'.2)
    (lawWith (direct (withNames G) bad ((scheme₇ (lowest Γ)).step · 0) J.S) (underName J.B.sn x) w) (direct G bad ((scheme₃ Γ (early Γ)).step · 0) J.S x w') := by
  rcases x with y | y | x
  · rw [underName, lawWith_call]; exact Coupled.pure ⟨rfl, m⟩
  · rw [underName, lawWith_call, direct, direct, m.2]
    exact Coupled.map ((Cpl.self _).imp fun _ _ e => ⟨rfl, m.1, by rw [e.1]⟩)
  change Cpl _ (lawWith _ (_ <$> call (Q := Act (scheme₇ (lowest Γ))) (.round (named J.B.sn x))) w) _
  rw [lawWith_map, lawWith_call]
  exact Cpl.map_left ((named_round x w w' (ok x rfl) m).imp fun r r' e => ⟨funext fun i => by dsimp only; rw [e.1 i]; cases r'.1 i <;> rfl, e.2⟩)
/-- **The round of installs.** -/
theorem install_round {kept} (name : J.B.name = 0) (long : J.B.file.length = 619072) (ls : Γ.Δ.listed J.S J.B.row) {w w'} (h : (∀ i, (w.1 i).1 = w'.1 i) ∧ w.2 = w'.2) :
    ∀ y ∈ (direct (withNames G) bad ((scheme₇ (argued Γ V)).step · 0) J.S (.round (.inr (.install J.B.row J.B.file (some kept)))) w).support,
      Mirror J y.2 w' ∧ ∀ i ∈ J.S, y.1 i = some (.installed (some J.B.sn)) := fun y hy => by
  have sn : J.B.sn = (J.B.row, 0) := by rw [Order.sn, name]
  obtain ⟨_, c, e⟩ := (cpl_each (turnAt (withNames G) bad ((scheme₇ (argued Γ V)).step · 0) J.S (.inr (.install J.B.row J.B.file (some kept)))) (fun _ => .pure ()) (fun _ _ => True)
    (fun i _ y u => i ∈ J.S → y = some (.installed (some J.B.sn)) ∧ (u.1 i).2.2 J.B.sn = some J.B.file)
    (fun u => (∀ i, (u.1 i).1 = w'.1 i) ∧ u.2 = w'.2) (fun i s s' => ∀ j, j ≠ i → s'.1 j = s.1 j) (fun i s a _ => by
      unfold turnAt turn
      split_ifs with hi
      · change Cpl _ (PMF.map _ (PMF.bind (PMF.pure ()) _)) _
        rw [PMF.pure_bind, install_step long ls fun _ _ _ => rfl, PMF.pure_map, ← sn]
        refine Coupled.pure ⟨fun _ => ⟨rfl, by simp only [update_self]⟩, ⟨fun j => ?_, a.2⟩, fun j ne => update_of_ne ne ..⟩
        by_cases k : j = i
        · subst k; simpa only [update_self] using a.1 j
        · simpa only [update_of_ne k] using a.1 j
      · exact Coupled.pure ⟨fun f => (hi f).elim, a, fun _ _ => rfl⟩)
    (fun _ _ _ _ _ _ _ => trivial) (fun i j s s' _ y ne f p m => ⟨(p m).1, f j ne.symm ▸ (p m).2⟩) h fun _ => trivial).support hy
  exact ⟨⟨fun i hi => ⟨e.1 i, (c i hi).2⟩, e.2⟩, fun i hi => (c i hi).1⟩

/-! ## The model allows each step -/
variable (J) in
def Sent₇ : Command (types Γ) ⊕ In₇ (argued Γ V) → Prop
  | .inr (.request id _ b sn) => (id, b, sn) = (J.id, J.B.blocks, J.B.sn) | .inr (.other x) => ∀ p ∈ (argued Γ V).answer x, p.1 = J.id ∧ p.2 < J.B.blocks | _ => True
theorem sent₇_allowed (fits : J.Fits Qa Qs) (x) (hx : Sent₇ J x) (w) (tr : Trace (𝒮 := scheme₇ (argued Γ V)) bad (Sent₇ J) J.S w) (i) : (model₇ (argued Γ V) Qa Qs).allows w i 0 x := by
  rcases x with _ | _ | _ | x
  iterate 2 trivial
  · refine le_trans (sum_le_sum_of_subset (t := {(J.id, J.B.blocks, J.B.sn)}) (insert_subset (mem_singleton.2 hx) fun p hp => ?_)) ((sum_singleton ..).trans_le fits.2.2.1)
    obtain ⟨e, he, hp⟩ := List.mem_filterMap.1 (List.mem_toFinset.1 hp)
    split at hp <;> cases hp
    exact mem_singleton.2 (tr _ _ _ _ _ he).2.2
  · refine fun y hy => blocks_le fits fun p hp => (mem_insert.1 hp).elim (fun e => e ▸ hx y hy) fun hp => ?_
    obtain ⟨e, he, hp⟩ := List.mem_filterMap.1 (List.mem_toFinset.1 hp)
    split at hp
    · split_ifs at hp
      exact (tr _ _ _ _ _ he).2.2 p hp
    · cases hp
theorem led_named (pub last) : Led (𝒮 := scheme₇ (lowest Γ)) (Sent₇ J) ((J.lead₃ last pub).via (underName J.B.sn)) := by
  obtain ⟨k, e, h⟩ := lead₃_eq (J := J) pub last
  refine .inr ⟨.inl (.sign ⟨holding pub.1, J.S, J.M, ()⟩), _, by rw [e]; rfl, trivial, fun y => only_via (h _) ?_⟩
  rintro (x | x | (x | ⟨x, os⟩)) h
  iterate 2 exact ⟨trivial, fun _ => trivial⟩
  · cases h.2
  refine ⟨⟨?_, rfl⟩, fun _ => trivial⟩
  cases x
  case list => obtain ⟨rfl, rfl⟩ := h.1; rfl
  case answer => rintro _ ⟨⟩; exact h.1
  all_goals nofun
theorem only_sent (pub last) : Only (fun x => ∀ y, x = .round y → Sent₃ J y) (J.lead₃ last pub) := by
  obtain ⟨k, e, h⟩ := lead₃_eq (J := J) pub last
  rw [e]
  refine ⟨fun _ e => by cases e; trivial, fun y => ?_⟩
  change Only _ (k y)
  rw [← via_self (k y)]
  exact only_via (h y) fun x hx => ⟨fun _ e => by subst e; exact hx.1, fun _ => trivial⟩
/-- After the installs, the network carries the run below. -/
theorem relay_named {last pub u w w'} (fits : J.Fits Qa Qs) (tied : Tied (𝒮 := scheme₇ (lowest Γ)) bad pub (fun x => x.isRight ∧ Sent₇ J x) J.S u w) (mirror : Mirror J w w') :
    Cpl (fun r r' => (r.2.2.log.pub.1, r.1) = (pub.1, r'.1)) (lawWith (under (game (withNames G) (model₇ (lowest Γ) Qa Qs)) (carry ((scheme₇ (lowest Γ)).step · 0) J.S))
      ((J.lead₃ last pub).via (underName J.B.sn)) u) (lawWith (direct G bad ((scheme₃ Γ (early Γ)).step · 0) J.S) (J.lead₃ last pub) w') := by
  have one := relay_led (withNames G) (model₇ (lowest Γ) Qa Qs) rfl (sent₇_allowed fits) (led_named pub last)
    ⟨tied.state, tied.shared, tied.kept, tied.corrupt, tied.pub, fun _ _ _ _ _ m => (tied.trace _ _ _ _ _ m).imp_right (·.imp_right (·.2))⟩
    fun _ _ ⟨_, _, m⟩ => nomatch (tied.trace _ _ _ _ _ m).2.2.1
  have two := cpl_run (naming_cpl (G := G) (bad := bad)) _ (only_sent pub last) mirror
  rw [← lawWith_via] at two
  exact (one.trans two).imp fun _ _ ⟨_, e, e'⟩ => by rw [e.2.pub, e.1, e'.1]
/-- **The game with names is the game below**, for the job under the name zero. -/
theorem play_named {kept C last} (long : J.B.file.length = 619072) (fits : J.Fits Qa Qs) (hl : last ∈ J.S) {J' : Job Γ} (e : J' = { J with B := { J.B with name := 0 } }) :
    fixed (withNames G) ((fun r => (r.2.log.pub.1, r.1)) <$> (model₇ (lowest Γ) Qa Qs).play C (installing J kept last)) =
      fixed G ((fun r => (r.2.log.pub.1, r.1)) <$> (model₃ Γ (early Γ) Qa Qs).play C (J'.network₃ last)) := by
  have fits' : J'.Fits Qa Qs := e ▸ fits
  rw [play₃_direct G fits', fixed_map, Model.play, fixed_bind, PMF.map_bind]
  refine (congrArg (PMF.bind · _) ((fixed_below _).trans (fixed_map ..))).trans ((PMF.bind_map ..).trans (congrArg _ (funext ?_)))
  rintro ⟨pub, st, sh⟩
  simp only [Function.comp, installing, carrying, fixed_serve]
  change PMF.map _ (lawWith (game (withNames G) _) _ _) = _
  rw [lawWith_map, lawWith_serve', PMF.map_comp, PMF.map_comp, lawWith_call_seq]
  refine Cpl.map_eq (Cpl.draw_left _ fun r hr => ?_)
  have round := install_round (G := G) (bad := (· ∈ C)) (J := J') (kept := kept) (w := (fun i => (st i, pub.1.1, fun _ => none), sh)) (w' := (st, sh)) (by rw [e]) (by rw [e]; exact long)
    fits'.2.2.2.2 ⟨fun _ => rfl, rfl⟩
  subst e
  obtain ⟨r', ⟨said, tied⟩, mirror, each⟩ := ((relay_round (withNames G) (model₇ (lowest Γ) Qa Qs) (bad := (· ∈ C)) (pub := pub) (S := J.S)
    (ok := fun x => x.isRight ∧ Sent₇ { J with B := { J.B with name := 0 } } x) (code' := ((scheme₇ (lowest Γ)).step · 0)) (fun _ => (ite_self _).symm)
    (x := .inr (.install J.B.row J.B.file (some kept))) ⟨rfl, trivial⟩ (fun _ _ _ => trivial) ⟨fun i => by dsimp only; split_ifs <;> rfl, rfl, fun i => by simp,
      funext fun i => by simp [Log.Corrupt], rfl, fun i run x o n m => by simp at m⟩ nofun).right round).support hr
  rw [said, each last hl]
  dsimp only
  exact relay_named fits' tied mirror
end Run
open Common Run Game.Run
theorem signsNamed_of (signs : Signs₃) : SignsNamed := fun Γ Qa Qs C kept J last R lines spec sound long fits B hl good => by
  obtain ⟨A, even⟩ := Game.Path.exists_even
  obtain ⟨d, hd⟩ := (given (deal Γ.ρ) Γ.Δ.pass).support_nonempty
  have pos := (ENNReal.toReal_pos_iff.1 (signs Γ Qa Qs C { J with B := { J.B with name := 0 } } last R lines spec sound fits B hl good (0, A) even d hd)).1.ne'
  obtain ⟨G, sup, -, m⟩ := table_of_lazy _ _ (fun _ => none) nofun (Env.law_random _ _ ▸ (PMF.mem_support_iff ..).2 pos)
  obtain ⟨k, s, m, ok, -⟩ := (mem_returns G _ fun _ _ => verify₃ G ..).1 m
  refine ENNReal.toReal_pos (pos_of_fixed_random (g := withNames G) ?_ _ _ ((mem_returns _ _ fun _ _ => (fixed_below _).trans (verify₃ G ..)).2
    ⟨k, s, (play_named long fits hl rfl).symm ▸ m, ok⟩)) (PMF.apply_ne_top _ _)
  rintro ((x | (x | x) | x) | _ | _ | _ | _)
  exacts [sup (.inl x), sup (.inr (.inl (.inl x))), sup (.inr (.inl (.inr x))), sup (.inr (.inr x)), PMF.mem_support_uniformOfFintype (α := Dig) _,
    Set.Nonempty.some_mem _, PMF.mem_support_uniformOfFintype (α := Dig) _, PMF.mem_support_uniformOfFintype (α := Dig) _]

end Glaze.Game.Joined
