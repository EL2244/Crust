import MoulinMajority.Sealed.Adaptive.Moves.Proof.RingOpen
/-! # Code of the layer and code of the service that make the same calls -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Ringing
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room
open MoulinMajority.Sessions (Mac Upto serve_bind' via_call' mean_map mean_bind mean_draw mean_ret)
open MoulinMajority.Threshold (serve_map')
open MoulinMajority.Sealed (via_mapM Only.mapM')
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Many (runOut Up low lowLaw Ghost Fair)
open MoulinMajority.Adaptive.Sealed.OnBytes.Thin (Single pair_comm upto_only only_more)
open scoped ENNReal
set_option exponentiation.threshold 600
variable {G : Setup} {Z α β : Type} {U : Z → Type}
open MoulinMajority.Adaptive.OnBytes (RingCall PairPoint)
open MoulinMajority.Sealed (via_twice)
open MoulinMajority.Sessions (both_ask)
attribute [local irreducible] pairOf

section
variable {Q M σ τ : Type} {R : Q → Type} {ν : (z : Z) → PMF (U z)}
/-- A simulation on states and tables, for callers whose paths meet P. -/
theorem lazy_path {h : (x : Q) → σ → Prog Z U (R x × σ)} {h' : (x : Q) → τ → Prog Z U (R x × τ)} (P : Prog Q R Bool → M → Prop)
    (ok : Q → M → Prop) (upd : Q → M → M) (draw : ∀ (β : Type) (q : PMF β) k m, P (.draw q k) m → ∀ b ∈ q.support, P (k b) m)
    (ask : ∀ x k m, P (.ask x k) m → ok x m ∧ ∀ r, P (k r) (upd x m)) (Rel : M → σ → Tab U → τ → Tab U → Prop)
    (step : ∀ x m s T t T' (Φ : R x × σ → Prog Z U Bool) (Φ' : R x × τ → Prog Z U Bool), ok x m → Rel m s T t T' →
      (∀ r s T t T', Rel (upd x m) s T t T' → lazy ν (Φ (r, s)) T true ≤ lazy ν (Φ' (r, t)) T' true) →
      lazy ν (h x s >>= Φ) T true ≤ lazy ν (h' x t >>= Φ') T' true) (p : Prog Q R Bool) :
    ∀ m s T t T', P p m → Rel m s T t T' → lazy ν (runOut p h s) T true ≤ lazy ν (runOut p h' t) T' true := by
  induction p with
  | ret a => intros; exact le_rfl
  | draw q k ih =>
    intro m s T t T' u r
    exact (lazy_drawn ..).trans_le ((avg_le_avg fun b hb => ih b m s T t T' (draw _ q k m u b hb) r).trans (lazy_drawn ..).ge)
  | ask x k ih =>
    intro m s T t T' u r
    rw [Many.runOut_ask, Many.runOut_ask]
    exact step x m s T t T' _ _ (ask x k m u).1 r fun y s T t T' v => ih y _ s T t T' ((ask x k m u).2 y) v
/-- Two programs make the same calls, all in P, and their results meet S. -/
inductive Sim (P : Z → Prop) (S : α → β → Prop) : Prog Z U α → Prog Z U β → Prop
  | ret {a b} : S a b → Sim P S (.ret a) (.ret b)
  | ask {z k k'} : P z → (∀ v, Sim P S (k v) (k' v)) → Sim P S (.ask z k) (.ask z k')
variable {P : Z → Prop} {S : α → β → Prop} {p : Prog Z U α} {q : Prog Z U β}
theorem Sim.bind {α' β' : Type} {S' : α' → β' → Prop} {f : α → Prog Z U α'} {f' : β → Prog Z U β'} (h : Sim P S p q)
    (u : ∀ a b, S a b → Sim P S' (f a) (f' b)) : Sim P S' (p >>= f) (q >>= f') := by
  induction h with
  | ret h => exact u _ _ h
  | ask h _ ih => exact .ask h ih
theorem Sim.lazy {I : Tab U → Tab U → Prop} (agree : ∀ T T' z, P z → I T T' → T z = T' z) (keep : ∀ T T' z v, P z → I T T' → I (put T z v) (put T' z v))
    (h : Sim P S p q) {Φ : α → Prog Z U Bool} {Φ' : β → Prog Z U Bool} (u : ∀ a b T T', S a b → I T T' → lazy ν (Φ a) T true ≤ lazy ν (Φ' b) T' true) :
    ∀ T T', I T T' → lazy ν (p >>= Φ) T true ≤ lazy ν (q >>= Φ') T' true := by
  induction h with
  | ret h => exact fun T T' i => u _ _ T T' h i
  | ask h _ ih =>
    intro T T' i
    exact (both_ask (d := 0) (fun v => v) (PMF.map_id _) (Option.map_id'.trans (agree T T' _ h i))
      fun v => (ih v _ _ (keep T T' _ v h i)).trans le_self_add).trans_eq (add_zero _)
end

/-! ## The oracles of both games -/
abbrev Far (G : Setup) : At G ⊕ PairPoint → Type := Two (Below G) fun _ => Stream
abbrev farLaw (G : Setup) : (z : At G ⊕ PairPoint) → PMF (Far G z) := laws (belowLaw G) fun _ => unif Stream
abbrev Fars (G : Setup) := Prog _ (Far G)
/-- The PRF under secrets of ciphertexts lies below the KEM. -/
def route : (z : At G) → Fars G (Below G z) | .inl (.inr (.base (.half k y))) => .ask (.inr (.inl k, y)) .ret | z => .ask (.inl z) .ret
def place : (z : At G) → Σ c, Far G c → Below G z | .inl (.inr (.base (.half k y))) => ⟨.inr (.inl k, y), id⟩ | z => ⟨.inl z, id⟩
theorem lazy_route (p : Low G Bool) : lazy (farLaw G) (p.via route) (fun _ => none) = lazy (belowLaw G) p fun _ => none := by
  have all (z : At G) : Sum.elim id (fun z : PairPoint => .inl (.inr (.base (.half (z.1.elim id fun _ => []) z.2)))) (place z).1 = z ∧
      (farLaw G (place z).1).map (place z).2 = belowLaw G z ∧ route z = (place z).2 <$> call (place z).1 := by
    rcases z with (_ | (x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _)) | _ <;> first | exact ⟨rfl, PMF.map_id _, rfl⟩ | (cases x <;> exact ⟨rfl, PMF.map_id _, rfl⟩)
  exact (congrArg (fun r => lazy (farLaw G) (p.via r) fun _ => none) (funext fun z => (all z).2.2)).trans (tools.tables.1 _ _ _ _ _ (belowLaw G) (farLaw G)
    (fun z => (place z).1) (fun z => (place z).2) p (LeftInverse.injective fun z => (all z).1) fun z => (all z).2.1)
def NoCoin : At G ⊕ PairPoint → Prop | .inl (.inl (.inr (.coins ..))) => False | _ => True
def left (K : Vault G) (x : Prim G) : Fars G x.Ans := ((open₃ G).plain K x).via route
abbrev below (k : Adaptive.OnBytes.Kit G) := Hop.under (Below G) (Adaptive.OnBytes.Ring.answer k false)
/-- The states of the KEM that differ in its logs alone. -/
def Kin (r r' : Adaptive.OnBytes.Ring G) : Prop := ∃ a b, r' = { r with shown := a, tried := b }
variable (k : Adaptive.OnBytes.Kit G) (K : Vault G) (r : Adaptive.OnBytes.Ring G)
structure Like (S : α → β → Prop) (p : Prims G α) (q : Rings G β) : Prop where
  out : ∀ r', Kin r r' → Sim NoCoin (fun a y => S a y.1 ∧ Kin r y.2) (p.via (left K)) (q.serve (below k) r')
variable {k K r} {S : α → β → Prop} {p : Prims G α} {q : Rings G β}
theorem Like.pure {a b} (h : S a b) : Like k K r S (pure a) (pure b) := ⟨fun _ u => .ret ⟨h, u⟩⟩
theorem Like.bind {α' β' : Type} {S' : α' → β' → Prop} {f : α → Prims G α'} {f' : β → Rings G β'} (h : Like k K r S p q)
    (u : ∀ a b, S a b → Like k K r S' (f a) (f' b)) : Like k K r S' (p >>= f) (q >>= f') := ⟨fun r' v => by
  rw [Hop.via_bind, serve_bind']; exact (h.out r' v).bind fun a y w => (u a y.1 w.1).out y.2 w.2⟩
theorem Like.map {α' β' : Type} {S' : α' → β' → Prop} {f : α → α'} {f' : β → β'} (h : Like k K r S p q) (u : ∀ a b, S a b → S' (f a) (f' b)) :
    Like k K r S' (f <$> p) (f' <$> q) := h.bind fun a b v => .pure (u a b v)
theorem Like.then {α' β' : Type} {S' : α' → β' → Prop} {q : Rings G α} {f : α → Prims G α'} {f' : α → Rings G β'} (h : Like k K r Eq p q)
    (u : ∀ a, Like k K r S' (f a) (f' a)) : Like k K r S' (p >>= f) (q >>= f') := h.bind fun a _ e => e ▸ u a
theorem Like.mapM {A : Type} {f : A → Prims G α} {f' : A → Rings G α} (h : ∀ a, Like k K r Eq (f a) (f' a)) (l : List A) : Like k K r Eq (l.mapM f) (l.mapM f') := by
  induction l with
  | nil => exact .pure rfl
  | cons a l ih => rw [List.mapM_cons, List.mapM_cons]; exact (h a).then fun _ => ih.then fun _ => .pure rfl
theorem like_answering {i : Party G} {κ ora ora' pub pub' rd rd' key key'} (x : Want G) (a : ∀ z, Like k K r Eq (ora z) (ora' z)) (b : ∀ x, Like k K r Eq (pub x) (pub' x))
    (n : ∀ s, Like k K r Eq (rd (.nonce i s)) (rd' (.nonce i s))) (d : ∀ s th, Like k K r Eq (rd (.seeds i s th)) (rd' (.seeds i s th)))
    (h : ∀ j u, Like k K r Eq (key j u) (key' j u)) : Like k K r Eq (answering i κ ora pub rd key x) (answering i κ ora' pub' rd' key' x) := by
  cases x with
  | ora => exact a _
  | hash x => exact b (.hash x.raw)
  | pub => exact (b _).map fun _ _ e => e ▸ rfl
  | nonce => exact n _
  | seeds => exact d ..
  | runKey j rid => exact h j (.run rid (pairOf i j))
  | tag j th e => exact h j (.echo i j th e)
  | check j th e => exact (h j (.echo j i th e)).map fun _ _ e => e ▸ rfl
  | expects v j => exact (h j (.mark .view j i v)).map fun _ _ e => e ▸ rfl
  | due v => exact (Like.mapM (fun j => h j (.mark .view j i v)) _).map fun _ _ e => e ▸ rfl
  | close l v s last m =>
    refine (Like.mapM (fun j => h j (.mark l i j v)) _).then fun _ => (Like.mapM (fun j => h j (.mark l j i v)) _).then fun _ => ?_
    cases last
    · exact (b _).then fun _ => .pure rfl
    · exact (Like.mapM (fun y : Party G × Mark => b (.markHash v (number κ.new y.1) (number κ.new i) y.2)) _).then fun _ => (b _).then fun _ => .pure rfl
theorem like_of {x : Prim G} {q : Rings G x.Ans} (h : ∀ r', Kin r r' → Sim NoCoin (fun a y => a = y.1 ∧ Kin r y.2) (left K x) (q.serve (below k) r')) :
    Like k K r Eq (prim x) q := ⟨fun r' u => by rw [show (prim x).via (left K) = left K x from bind_pure (left K x)]; exact h r' u⟩
theorem sim_one {r'} (u : Kin r r') (z : At G ⊕ PairPoint) (h : NoCoin z) : Sim (U := Far G) NoCoin (fun a (y : _ × Adaptive.OnBytes.Ring G) => a = y.1 ∧ Kin r y.2)
    (.ask z .ret) (.ask z fun y => .ret (y, r')) := .ask h fun _ => .ret ⟨rfl, u⟩
theorem like_side (z) : Like k K r Eq (prim (.side z)) (Rung.ora z) := like_of fun _ u => sim_one u (.inl (.inr z)) trivial
theorem like_ora (z) : Like k K r Eq (prim (.ora z)) (Rung.ora z) := like_of fun _ u => sim_one u (.inl (.inr z)) trivial
theorem like_nonce (i s) : Like k K r Eq (prim (.nonce i s)) (Rung.rd (.nonce i s)) := like_of fun _ u => sim_one u (.inl (.inl (.inl (.nonce i s)))) trivial
theorem like_seeds (i s th) : Like k K r Eq (prim (.seeds i s th)) (Rung.rd (.seeds i s th)) :=
  like_of fun _ u => sim_one u (.inl (.inl (.inl (.seeds i s th)))) trivial
theorem like_source (c) : Like k K r Eq (prim (.more (.source c))) (Rung.rx (.base (.source c))) := like_of fun _ u => sim_one u (.inl (.inl (.inr (.base (.source c))))) trivial
theorem like_context (l ρ ρ') : Like k K r Eq (prim (.more (.context l ρ ρ'))) (Rung.rx (.base (.context l ρ ρ'))) :=
  like_of fun _ u => sim_one u (.inl (.inl (.inr (.base (.context l ρ ρ'))))) trivial
theorem like_wide (c) : Like k K r Eq (prim (.more (.wide c))) (Rung.rx (.base (.wide c))) := like_of fun _ u => sim_one u (.inl (.inl (.inr (.base (.wide c))))) trivial
theorem sim_spared {r'} (u : Kin r r') (c : Extra G) (v : Spared c) : Sim NoCoin (fun a y => a = y.1 ∧ Kin r y.2) ((peek c).via route) ((Rung.rx c).serve (below k) r') := by
  have := sim_one u (.inl (.inl (.inr c)))
  cases v <;> exact this trivial
theorem like_eval (R x) : Like k K r Eq (prim (.eval (.keyed R x))) (Rung.spare R x) := like_of fun _ u => by
  cases x; exacts [sim_spared u _ .run, sim_spared u _ .echo, sim_spared u _ .mark]
theorem like_late (R rid x) : Like k K r Eq (prim (.eval (.pad R rid x))) (Rung.rx (.pad none rid x.1 x.2 (marks none R x.1 x.2))) := like_of fun _ u => sim_spared u _ .pad
theorem rung_ask (s : Rung G) : s.ask = meeting s.vault Rung.rd Rung.rx := rfl
theorem like_ask {s : Rung G} (e : s.vault = K) (x) : Like k K r Eq (prim (.ask x)) (s.ask x) := like_of fun r' u => by
  subst e
  rw [rung_ask]
  exact meeting_both s.vault (rd := look) (rx := peek) (rd' := Rung.rd) (rx' := Rung.rx) (fun _ p q => Sim NoCoin (fun a y => a = y.1 ∧ Kin r y.2) (p.via route) (q.serve (below k) r')) x
    (fun c _ => sim_one u (.inl (.inl (.inl c))) trivial) (sim_one u (.inl (.inl (.inl (.base x)))) trivial) (sim_spared u)
theorem like_pad {s : Rung G} (e : s.vault = K) (y rid n) : Like k K r Eq (prim (.more (.pad y rid n))) (s.more (.pad y rid n)) := like_of fun r' u => by
  subst e
  exact further_both s.vault (rx := peek) (rx' := Rung.rx) (fun _ p q => Sim NoCoin (fun a y => a = y.1 ∧ Kin r y.2) (p.via route) (q.serve (below k) r')) (.pad y rid n)
    (sim_one u (.inl (.inl (.inr (.base (.pad y rid n))))) trivial) (sim_spared u)
theorem point_false (r : Adaptive.OnBytes.Ring G) (key y) : r.point false key y = (.inl key, y) := by
  rw [Adaptive.OnBytes.Ring.point, List.find?_eq_none.2 (by simp)]; rfl
theorem like_half (key y) : Like k K r Eq (prim (.more (.half key y))) (Rung.ringed (.ask key y)) := like_of fun r' u => by
  show Sim _ _ _ (.ask (Sum.inr (r'.point false key y)) fun v : Stream => .ret (v, r') : Fars G _)
  rw [point_false]; exact sim_one u (.inr (.inl key, y)) trivial
/-- The secret that a sender keeps. -/
def secretAt (r : Adaptive.OnBytes.Ring G) (e : ℕ ⊕ Bytes) : Bytes := e.elim (fun n => r.made[n]?.elim [] (·.key)) id
theorem like_mine (e y) : Like k K r Eq (prim (.more (.half (secretAt r e) y))) (e.elim (fun n => Rung.ringed (.mine n y)) fun key => Rung.ringed (.ask key y)) := by
  rcases e with n | key
  swap; · exact like_half ..
  refine like_of fun r' u => ?_
  have e : r'.under false n y = (.inl (secretAt r (.inl n)), y) := by
    obtain ⟨_, _, rfl⟩ := u; rw [Adaptive.OnBytes.Ring.under, if_neg (by simp), point_false]; rfl
  show Sim _ _ _ (.ask (Sum.inr (r'.under false n y)) fun v : Stream => .ret (v, r') : Fars G _)
  rw [e]; exact sim_one u (.inr (.inl (secretAt r (.inl n)), y)) trivial
theorem like_theirs (i ct y) : Like k K r Eq (prim (.more (.half (r.decaps k i ct) y))) (Rung.ringed (.theirs i ct y)) := like_of fun r' u => by
  obtain ⟨a, b, rfl⟩ := u
  have e : Adaptive.OnBytes.Ring.answer k false (.theirs i ct y) { r with shown := a, tried := b } =
      .ask (.inl (r.decaps k i ct), y) fun v => .ret (v, { r with shown := a, tried := b ++ [(i, ct)] }) := by
    rw [Adaptive.OnBytes.Ring.answer, Adaptive.OnBytes.Ring.step, List.findIdx?_eq_none_iff.2 (by simp)]
    show _ <$> call (Adaptive.OnBytes.Ring.point false _ _ y) = _
    rw [point_false]; rfl
  show Sim _ _ _ (second (Adaptive.OnBytes.Ring.answer k false (.theirs i ct y) _) >>= _)
  rw [e]; exact sim_one ⟨a, _, rfl⟩ (.inr (.inl (r.decaps k i ct), y)) trivial
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Ringing
