import MoulinMajority.Sealed.Adaptive.Keys.Proof.RingOpen
/-! # Code of the layer and code of the service that make the same calls -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Ringing
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room
open MoulinMajority.Sessions (Mac Upto serve_bind' via_call' mean_map mean_bind mean_draw mean_ret)
open MoulinMajority.Threshold (serve_map')
open MoulinMajority.Sealed (via_mapM Only.mapM')
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.Many (runOut Spot Up low lowLaw Ghost Fair)
open MoulinMajority.Adaptive.Sealed.Thin (Single Reach ask_both underDraw pair_comm upto_only only_more)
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
def spot : At G → At G ⊕ PairPoint | .inl (.inr (.base (.half k y))) => .inr (.inl k, y) | z => .inl z
def spotAs : (z : At G) → Far G (spot z) → Below G z
  | .inl (.inr (.base x)) => match x with | .cts _ | .half .. | .coins .. | .wide _ => fun y => y
  | .inl (.inl _) | .inr _ | .inl (.inr (.echo ..)) | .inl (.inr (.mark ..)) | .inl (.inr (.run ..)) | .inl (.inr (.coins ..)) | .inl (.inr (.table ..))
  | .inl (.inr (.flow ..)) | .inl (.inr (.off ..)) | .inl (.inr (.idle ..)) | .inl (.inr (.wide ..)) | .inl (.inr (.given ..)) | .inl (.inr (.beside ..)) => fun y => y
theorem lazy_route (p : Low G Bool) : lazy (farLaw G) (p.via route) (fun _ => none) = lazy (belowLaw G) p fun _ => none := by
  have := tools.tables.1 _ _ _ _ _ (belowLaw G) (farLaw G) spot spotAs p (LeftInverse.injective
    (g := Sum.elim id fun z => .inl (.inr (.base (.half (z.1.elim id fun _ => []) z.2)))) fun z => by
      rcases z with (_ | (x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _)) | _ <;> first | rfl | (cases x <;> rfl)) fun z => by
      rcases z with (_ | (x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _)) | _ <;> first | exact PMF.map_id _ | (cases x <;> exact PMF.map_id _)
  refine (congrArg (fun r => lazy (farLaw G) (p.via r) fun _ => none) (funext fun z => ?_)).trans this
  rcases z with (_ | (x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _)) | _ <;> first | rfl | (cases x <;> rfl)
def NoCoin : At G ⊕ PairPoint → Prop | .inl (.inl (.inr (.coins ..))) => False | _ => True
def left (K : Vault G) (x : Prim G) : Fars G x.Ans := ((open₃ G).plain K x).via route
abbrev below (k : OnBytes.Kit G) := Hop.under (Below G) (OnBytes.Ring.answer k false)
/-- The states of the KEM that differ in its logs alone. -/
def Kin (r r' : OnBytes.Ring G) : Prop := ∃ a b, r' = { r with shown := a, tried := b }
variable (k : OnBytes.Kit G) (K : Vault G) (r : OnBytes.Ring G)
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
theorem like_answering {i : Party G} {ora ora' pub pub' rd rd' key key'} (x : Want G) (a : ∀ z, Like k K r Eq (ora z) (ora' z)) (b : ∀ x, Like k K r Eq (pub x) (pub' x))
    (n : ∀ s, Like k K r Eq (rd (.nonce i s)) (rd' (.nonce i s))) (d : ∀ s th, Like k K r Eq (rd (.seeds i s th)) (rd' (.seeds i s th)))
    (h : ∀ j u, Like k K r Eq (key j u) (key' j u)) : Like k K r Eq (answering i ora pub rd key x) (answering i ora' pub' rd' key' x) := by
  cases x with
  | ora => exact a _
  | hash x => exact b (.hash x)
  | pub => exact b _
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
    · exact (Like.mapM (fun y : Party G × Mark => b (.markHash v y.1 i y.2)) _).then fun _ => (b _).then fun _ => .pure rfl
theorem like_of {x : Prim G} {q : Rings G x.Ans} (h : ∀ r', Kin r r' → Sim NoCoin (fun a y => a = y.1 ∧ Kin r y.2) (left K x) (q.serve (below k) r')) :
    Like k K r Eq (prim x) q := ⟨fun r' u => by rw [show (prim x).via (left K) = left K x from bind_pure (left K x)]; exact h r' u⟩
theorem sim_one {r'} (u : Kin r r') (z : At G ⊕ PairPoint) (h : NoCoin z) : Sim (U := Far G) NoCoin (fun a (y : _ × OnBytes.Ring G) => a = y.1 ∧ Kin r y.2)
    (.ask z .ret) (.ask z fun y => .ret (y, r')) := .ask h fun _ => .ret ⟨rfl, u⟩
theorem like_side (z) : Like k K r Eq (prim (.side z)) (Rung.ora z) := like_of fun _ u => sim_one u (.inl (.inr z)) trivial
theorem like_ora (z) : Like k K r Eq (prim (.ora z)) (Rung.ora z) := like_of fun _ u => sim_one u (.inl (.inr z)) trivial
theorem like_nonce (i s) : Like k K r Eq (prim (.nonce i s)) (Rung.rd (.nonce i s)) := like_of fun _ u => sim_one u (.inl (.inl (.inl (.nonce i s)))) trivial
theorem like_seeds (i s th) : Like k K r Eq (prim (.seeds i s th)) (Rung.rd (.seeds i s th)) :=
  like_of fun _ u => sim_one u (.inl (.inl (.inl (.seeds i s th)))) trivial
theorem like_cts (c) : Like k K r Eq (prim (.more (.cts c))) (Rung.rx (.base (.cts c))) := like_of fun _ u => sim_one u (.inl (.inl (.inr (.base (.cts c))))) trivial
theorem like_wide (c) : Like k K r Eq (prim (.more (.wide c))) (Rung.rx (.base (.wide c))) := like_of fun _ u => sim_one u (.inl (.inl (.inr (.base (.wide c))))) trivial
theorem like_eval (x) : Like k K r Eq (prim (.eval x)) (Rung.spare x) := like_of fun _ u => by
  cases x with
  | run rid p => exact sim_one u (.inl (.inl (.inr (.run none rid p)))) trivial
  | echo a b v e => exact sim_one u (.inl (.inl (.inr (.echo none a b v e)))) trivial
  | mark l a b v => exact sim_one u (.inl (.inl (.inr (.mark none l a b v)))) trivial
theorem like_ask {s : Rung G} (e : s.vault = K) (x) : Like k K r Eq (prim (.ask x)) (s.ask x) := like_of fun r' u => by
  subst e
  refine ask_both s.vault (rd := kept look peek) (rest := base) (m' := Rings G) (rest' := fun x => Rung.rd (.base x))
    (fun _ p q => Sim NoCoin (fun a y => a = y.1 ∧ Kin r y.2) (p.via route) (q.serve (below k) r')) x (fun c v => ?_) (sim_one u (.inl (.inl (.inl (.base x)))) trivial)
  have one := sim_one u (.inl (.inl (.inl c))) trivial
  cases v with
  | @key _ rid p => exact sim_one u (.inl (.inl (.inr (.run none rid p)))) trivial
  | @echo _ a b v e => exact sim_one u (.inl (.inl (.inr (.echo none a b v e)))) trivial
  | @mark _ l a b v => exact sim_one u (.inl (.inl (.inr (.mark none l a b v)))) trivial
  | _ => exact one
theorem point_false (r : OnBytes.Ring G) (key y) : r.point false key y = (.inl key, y) := by
  rw [OnBytes.Ring.point, List.find?_eq_none.2 (by simp)]; rfl
theorem like_half (key y) : Like k K r Eq (prim (.more (.half key y))) (Rung.ringed (.ask key y)) := like_of fun r' u => by
  show Sim _ _ _ (.ask (Sum.inr (r'.point false key y)) fun v : Stream => .ret (v, r') : Fars G _)
  rw [point_false]; exact sim_one u (.inr (.inl key, y)) trivial
/-- The secret that a sender keeps. -/
def secretAt (r : OnBytes.Ring G) (e : ℕ ⊕ Bytes) : Bytes := e.elim (fun n => r.made[n]?.elim [] (·.key)) id
theorem like_mine (e y) : Like k K r Eq (prim (.more (.half (secretAt r e) y))) (e.elim (fun n => Rung.ringed (.mine n y)) fun key => Rung.ringed (.ask key y)) := by
  rcases e with n | key
  swap; · exact like_half ..
  refine like_of fun r' u => ?_
  have e : r'.under false n y = (.inl (secretAt r (.inl n)), y) := by
    obtain ⟨_, _, rfl⟩ := u; rw [OnBytes.Ring.under, if_neg (by simp), point_false]; rfl
  show Sim _ _ _ (.ask (Sum.inr (r'.under false n y)) fun v : Stream => .ret (v, r') : Fars G _)
  rw [e]; exact sim_one u (.inr (.inl (secretAt r (.inl n)), y)) trivial
theorem like_theirs (i ct y) : Like k K r Eq (prim (.more (.half (r.decaps k i ct) y))) (Rung.ringed (.theirs i ct y)) := like_of fun r' u => by
  obtain ⟨a, b, rfl⟩ := u
  have e : OnBytes.Ring.answer k false (.theirs i ct y) { r with shown := a, tried := b } =
      .ask (.inl (r.decaps k i ct), y) fun v => .ret (v, { r with shown := a, tried := b ++ [(i, ct)] }) := by
    rw [OnBytes.Ring.answer, OnBytes.Ring.step, List.findIdx?_eq_none_iff.2 (by simp)]
    show _ <$> call (OnBytes.Ring.point false _ _ y) = _
    rw [point_false]; rfl
  show Sim _ _ _ (second (OnBytes.Ring.answer k false (.theirs i ct y) _) >>= _)
  rw [e]; exact sim_one ⟨a, _, rfl⟩ (.inr (.inl (r.decaps k i ct), y)) trivial
end MoulinMajority.Adaptive.Sealed.Keys.Ringing
