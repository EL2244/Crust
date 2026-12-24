import Block.Joined.Proof.Path.Real
import Block.Joined.Proof.Path.Enter
import Block.Engine.Proof.Lawful
/-! # Paths in the real joined game under the rules around the engine, on fixed oracles -/
noncomputable section
namespace Block.Joined.Path
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open MoulinBlock.Engine (Crs World Tossed Top Mid Upper After Face Outputs honest)
open Moulin.Engine (distM ofLaw)
open MoulinBlock.Engine.Witness (roundsAt Step Trace toldBy)
open MoulinBlock.Engine.Witness.Enter (seats seat_ne mid)
open Block.Joined.Layout (kindOf opened coinOf)
open IdealSigner (Oracle)
open Block.Witness (table mem_pure mem_then)
attribute [local irreducible] Prog.Same handed MoulinBlock.Engine.crs roundsAt layout
variable {α β : Type}

section
variable {G : Engine.Setup} {F : Face G} (K : After F α) (g : (z : K.Z) → K.V z)
/-- The later game on the fixed oracles `g`. -/
def still : Upper F := ⟨K.σ, ofLaw (fixed g K.init), fun x w => ofLaw (fixed g (K.answer x w)), fun v e w => ofLaw (fixed g (K.enter v e w))⟩
theorem law_still (p : Mid F β) (w : K.σ) : mid 0 (still K g) p w = fixed g ((ofCoins p).serve K.around w) := by
  unfold mid
  induction p generalizing w with
  | ret b => rfl
  | coin n k ih => exact congrArg (PMF.bind _) (funext fun i => ih i w)
  | ask x k ih =>
    have e : distM 0 (MoulinBlock.Engine.around (still K g) x w) = fixed g (K.around x w) := by
      cases x with
      | draw x l => exact (Engine.lawM_map _ _ _).trans (congrArg _ (Engine.Bridge.lawM_draw x l))
      | _ => exact Engine.Bridge.lawM_ofLaw ..
    refine (Engine.lawM_bind _ _ _).trans (Eq.trans ?_ (@Middle.fixed_bind' MoulinTracked.Signer.lines18 _ _ _ _ g _ _).symm)
    rw [e]; exact congrArg _ (funext fun r => ih r.1 r.2)
end
variable [Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}

/-- A session of the engine, in which the relay passes all messages on. Its runs have the numbers from `o`. -/
def session (o : ℕ) (t : Job Z C R) (v : Entry) : Plays Q Z C R (Option Unit) := do
  let _ ← ofCoins (roundsAt o t (layout t) ((kindOf t).last + 4)); call (.pass o v : Play Q Z C R)
/-- A block on the engine. The relay reads the coin and the public part of the nonce of attempt `a` from the value of toss 1 and the
replies that the first run got. It gets none if the block does not pass. -/
def batched (o : ℕ) (t : Job Z C R) (v : Entry) (a : Slot) : OptionT (Plays Q Z C R) (kit.Pub × Vec 5 Fp × Vec 6 Fp) := do
  OptionT.mk (session o t v)
  let x ← OptionT.mk ((·[o]?) <$> call (.look : Play Q Z C R))
  let g ← OptionT.mk (call (.coin .one x.2.1.rid : Play Q Z C R))
  let told ← OptionT.mk (pure (toldBy (layout t) g.1.1.2 x.2.1.2))
  pure (coinOf told, pubOf t (opened told) a)
/-- A move of the scheme's game, as a move of the joined game. -/
def move : (x : Move (scheme Q)) → Plays Q Z C R x.Reply
  | .oracle z => (·.getD (Oracle.law z).support_nonempty.some) <$> below Q Z C R (.oracle z)
  | .step i n x => Option.join <$> below Q Z C R (.step i n x)
  | .corrupt i => Option.join <$> below Q Z C R (.corrupt i)
  | .ideal c x => Option.join <$> below Q Z C R (.ideal c x)
/-- Marks the calls of the coin, which the rules refuse. -/
def isCoin : Move (scheme Q) → Bool | .ideal _ (.inl (.coin _)) => true | _ => false

variable (s : Crs (Z.setup C R)) (n : ℕ)
/-- The real game under the rules, as a host. -/
def ruled (x : Play Q Z C R) (u : ℕ × Under Q Z C R) : Prog Oracle Oracle.Answer (x.Reply × ℕ × Under Q Z C R) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (admit Q x u.1).serve (real s n) u.2
def Leads (p : Plays Q Z C R α) (t : ℕ × Under Q Z C R) (P : α → ℕ × Under Q Z C R → Prop) : Prop :=
  ∃ r ∈ (fixed table (p.serve (ruled s n) t)).support, P r.1 r.2
variable {s n}
theorem Leads.then {p : Plays Q Z C R α} {f : α → Plays Q Z C R β} {t P P'} (h : Leads s n p t P) (i : ∀ a c, P a c → Leads s n (f a) c P') :
    Leads s n (p >>= f) t P' := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨r', hr', h⟩ := i _ _ h
  exact ⟨r', by rw [serve_seq]; exact mem_then r hr hr', h⟩
theorem Leads.mono {p : Plays Q Z C R α} {t P P'} (h : Leads s n p t P) (i : ∀ a c, P a c → P' a c) : Leads s n p t P' :=
  let ⟨r, hr, h⟩ := h; ⟨r, hr, i _ _ h⟩
theorem Leads.pure {a : α} {t P} (h : P a t) : Leads (Q := Q) s n (pure a) t P := ⟨_, mem_pure _, h⟩
theorem Leads.goes {p : OptionT (Plays Q Z C R) α} {f : α → OptionT (Plays Q Z C R) β} {t} {P : α → _ → Prop} {P'}
    (h : Leads s n p.run t fun r c => ∃ a, r = some a ∧ P a c) (i : ∀ a c, P a c → Leads s n (f a).run c P') :
    Leads s n (p >>= f).run t P' := h.then fun _ c ⟨a, e, h⟩ => by subst e; exact i a c h
theorem Leads.map {p : Plays Q Z C R α} {f : α → β} {t P} (h : Leads s n p t fun a => P (f a)) : Leads s n (f <$> p) t P := by
  rw [map_eq_pure_bind]; exact h.then fun _ _ h => .pure h
theorem Leads.call {x : Play Q Z C R} {m t y m' t'} {P : x.Reply → _ → Prop}
    (h : ((y, m'), t') ∈ (fixed table ((admit Q x m).serve (real s n) t)).support) (p : P y (m', t')) : Leads s n (call x) (m, t) P :=
  ⟨(y, m', t'), by rw [serve_call, ruled, fixed_map']; exact (PMF.mem_support_map_iff ..).2 ⟨_, h, rfl⟩, p⟩
theorem serve_move {p : Prog (Move (scheme Q)) Move.Reply α} (hp : p.Calls isCoin 0) (m w live coins) (g : Config (scheme Q)) :
    (p.via move).serve (ruled s n) (m, w, (g, live), coins) =
      (fun r => (r.1, m, w, (r.2, live), coins)) <$> p.serve (gate Q live (model Q).answer) g := by
  induction p generalizing g with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b (hp b) g)
  | ask x k ih =>
    have b : (below Q Z C R x).serve (ruled s n) (m, w, (g, live), coins) =
        (fun r => (some r.1, m, w, (r.2, live), coins)) <$> gate Q live (model Q).answer x g := by
      have : admit Q (.base (.inl x) : Play Q Z C R) m = (·, m) <$> below Q Z C R x := by
        rcases x with _ | _ | _ | ⟨_, (_ | _ | _ | _) | _⟩ <;> first | rfl | exact absurd hp.1 (by simp [isCoin])
      rw [below, serve_call, ruled, this, serve_map, below_real, Functor.map_map, Functor.map_map]
    have e : (move x).serve (ruled s n) (m, w, (g, live), coins) =
        (fun r => (r.1, m, w, (r.2, live), coins)) <$> gate Q live (model Q).answer x g := by
      cases x <;> rw [move, serve_map, b, Functor.map_map] <;> rfl
    show (move x >>= fun r => (k r).via move).serve _ _ = _ <$> (gate Q live (model Q).answer x g >>= _)
    rw [serve_seq, e, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1 (by simpa using hp.2 r.1) r.2)

/-! ## The engine's moves -/
theorem tosses : MoulinBlock.Engine.Witness.Tosses 0 (still (after Q Z C R) table) (·.2) fun w c => (w.1, c) := by
  refine ⟨fun _ _ => ⟨rfl, fun _ => rfl⟩, fun ρ v w => ?_⟩
  refine (congrArg _ (bind_pure ((still (after Q Z C R) table).answer (.inr (none, .toss ρ v)) w))).trans
    ((Engine.Bridge.lawM_ofLaw ..).trans ?_)
  by_cases h : List.length w.2 < R
  exacts [(congrArg (fixed table) (if_pos h)).trans (Eq.trans rfl (if_pos h).symm), (congrArg (fixed table) (if_neg h)).trans (Eq.trans rfl (if_neg h).symm)]
theorem mem_real {x : Play Q Z C R} {w z y w' z'} (h : ((y, w'), z') ∈ (mid 0 (still (after Q Z C R) table)
    (MoulinBlock.Engine.answer (rules n) s (MoulinBlock.Engine.real (rules n) s) x w) z).support) :
    (y, w', z') ∈ (fixed table ((call x).serve (real s n) (w, z))).support := by
  rw [serve_call, real, fixed_map']
  exact (PMF.mem_support_map_iff ..).2 ⟨_, law_still (after Q Z C R) table _ z ▸ h, rfl⟩
theorem look_real (t : Under Q Z C R) : (call (.look : Play Q Z C R)).serve (real s n) t =
    pure (t.1.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1)), t) := by rw [serve_call]; rfl
theorem mem_tag {p : Plays Q Z C R α} {t y t'} (f : α → β) (h : (y, t') ∈ (fixed table (p.serve (real s n) t)).support) :
    (f y, t') ∈ (fixed table ((f <$> p).serve (real s n) t)).support := by
  rw [serve_map, fixed_map']; exact (PMF.mem_support_map_iff ..).2 ⟨_, h, rfl⟩
/-- The parties of a block can join in turn, from the states `J 0` to the states `J i`. Other sessions need no such step. -/
def Joins (o : ℕ) (t : Job Z C R) (live : Lives) (J : ℕ → Config (scheme Q) → Prop) : Prop := ∀ i j g, (seats t)[i]? = some j → J i g →
  match t.kind with
  | .batch _ _ old _ => ∃ y g', .token () ∈ y.2 ∧ J (i + 1) g' ∧ (some y, g') ∈ (fixed table (gate Q live (model Q).answer
      (.step (Z.card j) (o + i) (.inl (.other (.coin (o + i) old)))) g)).support
  | _ => J (i + 1) g
/-- The count of opened tosses has grown only if the first run of a block has had a reply. -/
def Counts (o : ℕ) (t : Job Z C R) (m₀ : ℕ) (w : World (Z.setup C R)) (m : ℕ) : Prop :=
  m = m₀ ∨ kindOf t = .block ∧ ∃ a ∈ w.runs[o]?, a.dg.2 ≠ []
theorem leads_trace {o : ℕ} {t : Job Z C R} {live J m₀ h coins} (hJ : Joins (Q := Q) o t live J) (hm : kindOf t = .block → m₀ < Q.blocks)
    (hh : (honest t.old).head? = some h) (h0 : (seats t)[0]? = some h) (hc : List.length coins < R) {p st a st'}
    (tr : Trace (α := α) 0 (still (after Q Z C R) table) (·.2) (fun w c => (w.1, c)) (rules n) s (Step o t) p st a st') :
    ∀ m g, J (st.1.runs.length - o) g → Counts o t m₀ st.1 m → Leads s n (ofCoins p) (m, st.1, (g, live), st.2 ++ coins) fun r z =>
      r = a ∧ ∃ m' g', z = (m', st'.1, (g', live), st'.2 ++ coins) ∧ J (st'.1.runs.length - o) g' ∧ Counts o t m₀ st'.1 m' := by
  induction tr with
  | ret a st => exact fun m g h1 h2 => .pure ⟨rfl, m, g, rfl, h1, h2⟩
  | @ask x k st y st' a st'' ok can _ ih =>
    intro m g h1 h2
    have go (g : Config (scheme Q)) := mem_real (n := n) (s := s) (x := x)
      ((congrArg (fun p => _ ∈ (mid 0 _ p _).support) (bind_pure _)).mp (can ((g, live), coins) hc))
    refine Leads.then (p := call x) (P := fun r z => r = y ∧ ∃ m' g', z = (m', st'.1, (g', live), st'.2 ++ coins) ∧
      J (st'.1.runs.length - o) g' ∧ Counts o t m₀ st'.1 m') ?_ (by rintro _ _ ⟨rfl, m', g', rfl, a, b⟩; exact ih m' g' a b)
    rcases x with _ | ⟨j, t'⟩ | _ | _ | _ | ⟨c, r, held, off⟩ | _ <;> try exact ok.elim
    · obtain ⟨rfl, i, b, e1, e2, e3, -⟩ := ok
      have e4 : st'.1.runs.length - o = i + 1 := by rw [e3, List.length_append, e1, List.length_singleton]; omega
      have cn : Counts o t' m₀ st'.1 m := h2.imp_right fun ⟨k, a, ha, d⟩ =>
        ⟨k, a, by rw [e3, List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1]; exact ha, d⟩
      have := hJ i j g e2 (by rwa [e1, Nat.add_sub_cancel_left] at h1)
      obtain ⟨_ | ⟨S, home, old, K⟩ | _⟩ := t'
      · exact .call (mem_tag (·, m) (go g)) ⟨rfl, m, g, rfl, e4 ▸ this, cn⟩
      · obtain ⟨u, g', tk, j', mem⟩ := this
        refine .call (m' := m) (t' := (st'.1, (g', live), st'.2 ++ coins)) ?_ ⟨rfl, m, g', rfl, e4 ▸ j', cn⟩
        rw [admit, serve_seq, look_real, pure_bind, serve_seq, List.length_map, e1]
        refine mem_then (some (some u), st.1, (g', live), st.2 ++ coins) ?_ ?_
        · erw [below_real, fixed_map']; exact (PMF.mem_support_map_iff ..).2 ⟨_, mem, rfl⟩
        · dsimp only
          rw [if_pos ⟨u, rfl, tk⟩]; exact mem_tag (·, m) (go g')
      · exact .call (mem_tag (·, m) (go g)) ⟨rfl, m, g, rfl, e4 ▸ this, cn⟩
    · obtain ⟨i, a, b, rfl, e1, e2, e3, e4, e5⟩ := ok
      have lt := (List.getElem?_eq_some_iff.1 e1).1
      have len : st'.1.runs.length = st.1.runs.length := by rw [e4, List.length_set]
      by_cases op : Opens a.party a.dg
      · have bt : kindOf t = .block := by
          have := op.1; rw [e3] at this; obtain ⟨_ | _ | _⟩ := t <;> first | rfl | cases this
        obtain rfl : i = 0 := by_contra fun i0 => seat_ne h0 e2 i0 (Option.some.inj ((e3 ▸ op.2.1).symm.trans hh))
        obtain rfl : m = m₀ := h2.resolve_right fun ⟨_, a', ha, d⟩ => d (Option.some.inj (e1.symm.trans ha) ▸ op.2.2)
        refine .call (m' := m + y.isSome.toNat) (t' := (st'.1, (g, live), st'.2 ++ coins)) ?_
          ⟨rfl, _, g, rfl, len ▸ h1, .inr ⟨bt, b, by rw [e4]; exact List.getElem?_set_self lt, e5⟩⟩
        rw [admit, serve_seq, look_real, pure_bind]
        dsimp only
        rw [if_pos ⟨_, by rw [List.getElem?_map, e1]; rfl, op⟩, if_pos (hm bt)]
        exact mem_tag (fun y => (y, m + y.isSome.toNat)) (go g)
      · refine .call (m' := m) (t' := (st'.1, (g, live), st'.2 ++ coins)) ?_ ⟨rfl, _, g, rfl, len ▸ h1, h2.imp_right fun ⟨k, a', ha, d⟩ => ⟨k, ?_⟩⟩
        · rw [admit, serve_seq, look_real, pure_bind]
          dsimp only
          rw [if_neg fun ⟨x, hx, q⟩ => by rw [List.getElem?_map, e1] at hx; cases hx; exact op q]
          exact mem_tag (·, m) (go g)
        · rw [e4]
          rcases i with _ | i
          exacts [⟨b, List.getElem?_set_self lt, e5⟩, ⟨a', (List.getElem?_set_ne (by omega)).trans ha, d⟩]
theorem leads_pass {c v m w z y w' z' a} (ha : w.runs[c]? = some a) (hv : kindOf a.dg.1 = .block → v.sid = c)
    (h : ((y, w'), z') ∈ (mid 0 (still (after Q Z C R) table)
      (MoulinBlock.Engine.answer (rules n) s (MoulinBlock.Engine.real (rules n) s) (.pass c v) w) z).support) :
    Leads s n (call (.pass c v : Play Q Z C R)) (m, w, z) fun r t => r = y ∧ t = (m, w', z') := by
  refine .call (m' := m) (t' := (w', z')) ?_ ⟨rfl, rfl⟩
  rw [admit, serve_seq, look_real, pure_bind]
  dsimp only
  rw [ite_eq_right_iff.2 fun ⟨x, hx, q⟩ => by rw [List.getElem?_map, ha] at hx; cases hx; rw [← hv (by
    dsimp only at q; generalize a.dg.1 = t at q; obtain ⟨_ | _ | _⟩ := t <;> first | rfl | cases q)]]
  exact mem_tag (·, m) (mem_real h)
theorem handed_pub {v : Entry} {e : Outputs (Z.setup C R)} {f} (hf : f ∈ (handed v e).support) {i} (hC : i ∉ C)
    (hi : i ∈ (taskOf v.key (coinOf e.told) e.t).S) : (f i).pub = pubOf e.t (opened e.told) := by
  unfold handed at hf
  obtain ⟨_, -, hf⟩ := (PMF.mem_support_bind_iff ..).1 hf
  obtain ⟨_, -, hf⟩ := (PMF.mem_support_bind_iff ..).1 hf
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hf
  rw [kept, if_pos ⟨hC, .inl hi⟩]
  refine funext fun a => ite_eq_left_iff.2 fun n => ?_
  exact (congrArg (Option.elim · _ _) (Option.not_isSome_iff_eq_none.1 n)).symm
end Block.Joined.Path
