import Nunatak.Engine.Keygen.Proof.Coupling.HopHost
/-! # One judgement for the code of an honest party

Once the honest pair's record is drawn, a party's reads of records give fixed values (`Site.Pure`), and the code of
`Statement.Party` served by the simulator's host is coupled, call by call, to the code with named keys run over the table of
points (`Site.Sim`). This file holds the rules of the two judgements. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb : Type} {α β : Type}

/-- What a step of an honest party reads once the honest pair's record is drawn: `F`, the corrupt party, the run's index,
the coins and the shared secret, the party, the tables of the random functions, the run's name and the party's pair keys,
the record, and a table of points that holds the keys of the record. -/
structure Site (G : FieldQ) (κ : Kem) (Yb : Type) where
  F : Str32 → Name → Yb × KRec G
  c : Party
  k : ℕ
  coins : Party → Party → κ.Coins
  u : Str32
  i : Party
  tb : Tables G Yb
  s : Str64
  ks : Party → Str32
  w : Yb × KRec G
  T₀ : Table G κ Yb
  drawn : tb.2 s (.inr s) = some w
  keys : T₀ (.keys k s) = some (keysOf w.2)

theorem lift_bind (p : BProg G α) (f : α → BProg G β) : lift (p >>= f) = lift p >>= fun a => lift (f a) := by
  apply OptionT.ext; simp [lift]
theorem lift_pure (a : α) : lift (pure a : BProg G α) = pure a := rfl
theorem body_bind (st : PState G κ) (r : ℕ) (j : Party) (f : Body G → PProg G κ α) :
    st.body r j >>= f = match st.got r j with | some b => f b | none => failure := by
  unfold PState.body; cases st.got r j
  · rfl
  · exact pure_bind _ _

variable [Fintype Yb] [Nonempty Yb]

theorem hop_skip {T : Table G κ Yb} {O : OTab G κ} {z : Pt G κ} {v : z.Val Yb} (h : T z = some v)
    {Rel : α × Table G κ Yb → β × OTab G κ → Prop} {f : z.Seen Yb → TProg G κ Yb α} {p : OProg G κ β}
    (j : Hop Rel (f (z.view v)) T p O) : Hop Rel (at' z >>= f) T p O := by
  refine j.of_law ?_ rfl
  rw [at', lawWith_call_seq, table, seen_some _ _ h, PMF.pure_bind]

namespace Site
variable (X : Site G κ Yb)
/-- The keys of the pairs with the corrupt party. -/
def kf (p : Party) : Keys := keysOf (X.F (X.ks p) (.inr X.s)).2
/-- The record of each pair key of the party. -/
def recs (p : Party) : KRec G := if p = X.c then X.w.2 else (X.F (X.ks p) (.inr X.s)).2
/-- The values of those records. -/
def val (p : Party) : Plain G := plainOf (X.recs p)
/-- The code with named keys over the table of points. -/
def left (a : AProg G α) : TProg G κ Yb (Option α) := a.run.via (resolve X.c X.k X.s X.kf)
/-- The party's code under the simulator's host. -/
def right (p : PProg G κ α) : OProg G κ (Option α × Tables G Yb) := p.run.serve (ans X.F X.c X.coins X.u X.i) X.tb
/-- The state holds the run's name and the pair keys. -/
def Has (st : PState G κ) : Prop := st.sid = X.s ∧ st.keys = X.ks
/-- The program gives `o` with no call of the oracles and no draw. -/
def Pure (p : PProg G κ α) (o : Option α) : Prop := X.right p = pure (o, X.tb)
/-- The two programs give one value and keep the tables tied, until a key of an honest pair is hit. -/
def Sim (a : AProg G α) (p : PProg G κ α) : Prop := ∀ T O, Extends X.T₀ T → Tie T O →
  Hop (fun x y => y.1 = (x.1, X.tb) ∧ Tie x.2 y.2) (X.left a) T (X.right p) O
/-- The same setting from a larger table on. -/
def grow (T : Table G κ Yb) (e : Extends X.T₀ T) : Site G κ Yb := { X with T₀ := T, keys := e _ _ X.keys }
/-- The salt of proof `q` under the pair key `K_p` is `σ`. -/
def Salt (p : Party) (q : Fin 3) (δ : Str64) (σ : Str32) : Prop :=
  if q = 0 then σ = (X.recs p).salt q else if p = X.c then X.T₀ (.salt X.k X.s q δ) = some σ
  else X.T₀ (.pub (.salt (X.kf p (.salt q)) δ)) = some σ

variable {X}
theorem left_bind (a : AProg G α) (g : α → AProg G β) :
    X.left (a >>= g) = X.left a >>= fun o => match o with | some x => X.left (g x) | none => pure none := by
  unfold left; rw [run_bind', via_bind]; congr 1; funext o; cases o <;> rfl
theorem right_bind (p : PProg G κ α) (f : α → PProg G κ β) :
    X.right (p >>= f) = X.right p >>= fun r => match r.1 with
      | some x => (f x).run.serve (ans X.F X.c X.coins X.u X.i) r.2 | none => pure (none, r.2) := by
  unfold right; rw [run_bind', serve_seq]; congr 1; funext r; rcases r with ⟨_ | _, _⟩ <;> rfl
theorem left_ask (x : ACall G) : X.left (lift (bask x)) = some <$> resolve X.c X.k X.s X.kf x := by
  simp [left, lift, bask]
theorem right_ask (x : Call G κ) : X.right (ask x) = (fun v => (some v, X.tb)) <$> call (R := Call.Reply) x := rfl

namespace Pure
theorem ret (a : α) : X.Pure (pure a) (some a) := rfl
theorem fail : X.Pure (failure : PProg G κ α) none := rfl
theorem skip {p : PProg G κ α} {f : α → PProg G κ β} {a : α} (h : X.Pure p (some a)) : X.right (p >>= f) = X.right (f a) := by
  rw [right_bind, h]; rfl
theorem next {p : PProg G κ α} {f : α → PProg G κ β} {a : α} {o : Option β} (h : X.Pure p (some a)) (h' : X.Pure (f a) o) :
    X.Pure (p >>= f) o := h.skip.trans h'
theorem bind {p : PProg G κ α} {f : α → PProg G κ β} {o : Option α} {g : α → Option β} (h : X.Pure p o)
    (h' : ∀ a, X.Pure (f a) (g a)) : X.Pure (p >>= f) (o.bind g) := by
  cases o
  · unfold Site.Pure; rw [right_bind, h]; rfl
  · exact h.next (h' _)
theorem map {p : PProg G κ α} {f : α → β} {o : Option α} (h : X.Pure p o) : X.Pure (p >>= fun a => pure (f a)) (o.map f) := by
  cases o; exacts [h.bind (g := fun a => some (f a)) fun _ => ret _, h.next (ret _)]
theorem valuesAt {st : PState G κ} (h : X.Has st) (p : Party) : X.Pure (st.valuesAt p) (some (X.recs p)) := by
  unfold Site.Pure right PState.valuesAt recs
  rw [h.1, h.2]
  simp only [kem, OptionT.run_lift, serve_seq, serve_call, ans]
  split_ifs
  · simp [lookupRec, X.drawn]
  · rfl
end Pure

namespace Sim
theorem opt {p : PProg G κ α} {o : Option α} (h : X.Pure p o) : X.Sim (opt o) p := fun T O _ t => by
  rw [h]; exact Until.pure ⟨rfl, t⟩
theorem ret (a : α) : X.Sim (pure a) (pure a) := opt (.ret a)
theorem fail : X.Sim (failure : AProg G α) failure := opt .fail
theorem bind' {a : AProg G α} {p : PProg G κ α} {g : α → AProg G β} {f : α → PProg G κ β} {P : α → Prop} (h : X.Sim a p)
    (hP : Ends P a) (h' : ∀ x, P x → X.Sim (g x) (f x)) : X.Sim (a >>= g) (p >>= f) := fun T O e t => by
  rw [left_bind, right_bind]
  refine Until.bind hit_sticky ((h T O e t).mono_support
    (Rel' := fun x y => y.1 = (x.1, X.tb) ∧ Tie x.2 y.2 ∧ Extends X.T₀ x.2 ∧ ∀ a, x.1 = some a → P a)
    fun x hx y _ _ r => ⟨r.1, r.2, e.trans (run_extends _ _ _ _ x hx), lawWith_leaves (leaves_via hP _) T x hx⟩) ?_
  rintro ⟨_ | x, T'⟩ ⟨_, O'⟩ - ⟨rfl, t', e', hx⟩
  · exact Until.pure ⟨rfl, t'⟩
  · exact h' x (hx x rfl) T' O' e' t'
theorem bind {a : AProg G α} {p : PProg G κ α} {g : α → AProg G β} {f : α → PProg G κ β} (h : X.Sim a p)
    (h' : ∀ x, X.Sim (g x) (f x)) : X.Sim (a >>= g) (p >>= f) := h.bind' (Ends.any a) fun x _ => h' x
theorem lbind {a : BProg G α} {p : PProg G κ α} {g : α → BProg G β} {f : α → PProg G κ β} (h : X.Sim (lift a) p)
    (h' : ∀ x, X.Sim (lift (g x)) (f x)) : X.Sim (lift (a >>= g)) (p >>= f) := by
  rw [lift_bind]; exact h.bind h'
theorem map {a : AProg G α} {p : PProg G κ α} (f : α → β) (h : X.Sim a p) : X.Sim (f <$> a) (f <$> p) := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact h.bind fun _ => ret _
theorem skip {a : AProg G β} {p : PProg G κ α} {f : α → PProg G κ β} {x : α} (h : X.Pure p (some x)) (h' : X.Sim a (f x)) :
    X.Sim a (p >>= f) := fun T O e t => by rw [h.skip]; exact h' T O e t
theorem check (b : Prop) : X.Sim (check b) (need b) := by
  unfold Couple.check need; split_ifs; exacts [ret _, fail]
theorem ite {b : Prop} [Decidable b] {a a' : AProg G α} {p p' : PProg G κ α} (h : b → X.Sim a p) (h' : ¬ b → X.Sim a' p') :
    X.Sim (if b then a else a') (if b then p else p') := by split_ifs with e; exacts [h e, h' e]
theorem mapM {g : α → AProg G β} {f : α → PProg G κ β} (h : ∀ x, X.Sim (g x) (f x)) (l : List α) :
    X.Sim (l.mapM g) (l.mapM f) := by
  induction l with
  | nil => exact ret _
  | cons x l ih => simp only [List.mapM_cons]; exact (h x).bind fun _ => ih.bind fun _ => ret _

/-- One call of the code against one call of the oracles. -/
theorem one {a : AProg G α} {p : PProg G κ α} {l : TProg G κ Yb α} {r : OProg G κ α} (ha : X.left a = some <$> l)
    (hp : X.right p = (fun v => (some v, X.tb)) <$> r)
    (h : ∀ T O, Extends X.T₀ T → Tie T O → Hop (fun a b => a.1 = b.1 ∧ Tie a.2 b.2) l T r O) : X.Sim a p := fun T O e t => by
  rw [ha, hp]
  exact Until.map ((h T O e t).mono fun a b _ r => ⟨by rw [r.1], r.2⟩)
theorem chain (s : Str64) (h : List (ChainItem G)) : X.Sim (lift (bask (.chain s h))) (Keygen.ask (.chain s h)) :=
  one (left_ask (.chain s h)) (right_ask (.chain s h)) fun T O _ t =>
    (hop_pub t (.chain s h)).mono fun _ _ _ r => ⟨r.1, r.2.2⟩
theorem val_lab {T : Table G κ Yb} (e : Extends X.T₀ T) (l : Lab) :
    HName.val (X.k, X.s, .lab l) T = some (keysOf (X.recs X.c) l) := by
  simp [HName.val, e _ _ X.keys, recs]
theorem kf_eq {p : Party} (h : p ≠ X.c) : X.kf p = keysOf (X.recs p) := by simp [kf, recs, h]
theorem digest (p : Party) (l : Lab) (x : HashIn G) :
    X.Sim (lift (bask (.digest p (.lab l) x))) (Keygen.ask (.digest (keysOf (X.recs p) l) x)) :=
  one (left_ask (.digest p (.lab l) x)) (right_ask (.digest (keysOf (X.recs p) l) x)) fun T O e t => by
    simp only [resolve]
    split_ifs with h
    · subst h
      exact (hop_hidden t (z := .dig X.k X.s (.lab l) x) rfl (val_lab e l) id (fun _ => rfl) (PMF.map_id _)).mono
        fun _ _ _ r => ⟨r.1, r.2.2⟩
    · rw [kf_eq h]; exact (hop_pub t (.digest _ x)).mono fun _ _ _ r => ⟨r.1, r.2.2⟩
theorem macRho (p : Party) (j : Fin 6) (x : Rho) :
    X.Sim (lift (bask (.macRho p j x))) (Keygen.ask (.macRho ((X.recs p).opening j) x)) :=
  one (left_ask (.macRho p j x)) (right_ask (.macRho ((X.recs p).opening j) x)) fun T O e t => by
    simp only [resolve]
    split_ifs with h
    · subst h
      exact (hop_hidden t (z := .macRho X.k X.s j x) rfl (val_lab e _) id (fun _ => rfl) (PMF.map_id _)).mono
        fun _ _ _ r => ⟨r.1, r.2.2⟩
    · rw [kf_eq h]; exact (hop_pub t (.macRho _ x)).mono fun _ _ _ r => ⟨r.1, r.2.2⟩
theorem macT (p : Party) (j : Fin 6) (x : Vec 6 Fq) :
    X.Sim (lift (bask (.macT p j x))) (Keygen.ask (.macT ((X.recs p).opening j) x)) :=
  one (left_ask (.macT p j x)) (right_ask (.macT ((X.recs p).opening j) x)) fun T O e t => by
    simp only [resolve]
    split_ifs with h
    · subst h
      exact (hop_hidden t (z := .macT X.k X.s j x) rfl (val_lab e _) id (fun _ => rfl) (PMF.map_id _)).mono
        fun _ _ _ r => ⟨r.1, r.2.2⟩
    · rw [kf_eq h]; exact (hop_pub t (.macT _ x)).mono fun _ _ _ r => ⟨r.1, r.2.2⟩
/-- A digest under the salt of a proof, once the salt is drawn. -/
theorem salted {p : Party} {q : Fin 3} {δ : Str64} {σ : Str32} (hs : X.Salt p q δ σ) (x : HashIn G) :
    X.Sim (lift (bask (.digest p (saltName q δ) x))) (Keygen.ask (.digest σ x)) := by
  unfold Salt at hs; unfold saltName
  by_cases hq : q = 0
  · rw [if_pos hq] at hs ⊢; rw [hs]; exact digest p (.salt q) x
  rw [if_neg hq] at hs ⊢
  exact one (left_ask (.digest p (.derived q δ) x)) (right_ask (.digest σ x)) fun T O e t => by
    simp only [resolve]
    split_ifs at hs ⊢ with h
    · exact (hop_hidden t (z := .dig X.k X.s (.derived q δ) x) rfl (e _ _ hs) id (fun _ => rfl) (PMF.map_id _)).mono
        fun _ _ _ r => ⟨r.1, r.2.2⟩
    · exact hop_skip (e _ _ hs) ((hop_pub t (.digest σ x)).mono fun _ _ _ r => ⟨r.1, r.2.2⟩)
/-- The draw of the salt of a proof. -/
theorem salt {st : PState G κ} (h : X.Has st) (q : Fin 3) (δ : Str64) {g : BProg G α} {f : Str32 → PProg G κ α}
    (h' : ∀ T e σ, (X.grow T e).Salt (st.lacker (PState.secondPair q)) q δ σ → (X.grow T e).Sim (lift g) (f σ)) :
    X.Sim (lift (A.saltMark st q δ >>= fun _ => g)) (st.saltOf q δ >>= f) := by
  unfold A.saltMark PState.saltOf
  rw [bind_assoc]
  refine skip (Pure.valuesAt h _) ?_
  by_cases hq : q = 0
  · simp only [if_pos hq, pure_bind]
    exact h' X.T₀ (.refl _) _ (by simp only [Salt, if_pos hq]; rfl)
  simp only [if_neg hq]
  intro T O e t
  rw [lift_bind, left_bind, right_bind, left_ask, right_ask, bind_map_left, bind_map_left]
  set p := st.lacker (PState.secondPair q)
  refine Until.bind hit_sticky (Rel := fun a b => Tie a.2 b.2 ∧ ∃ e', (X.grow a.2 e').Salt p q δ b.1) ?_
    fun a b _ ⟨t', e', hs⟩ => h' a.2 e' b.1 hs a.2 b.2 (.refl _) t'
  simp only [resolve]
  split_ifs with hp
  · rw [hp]
    refine (hop_hidden t (z := .salt X.k X.s q δ) rfl (val_lab e _) id (fun _ => rfl) (PMF.map_id _)).mono_support
      fun a ha _ _ _ r => ⟨r.2.2, e.trans (run_extends _ _ _ _ a ha), ?_⟩
    simp only [Salt, if_neg hq]; exact (if_pos rfl).mpr r.2.1
  · rw [← id_map (call _)]
    refine Until.map ((hop_pub t (.salt ((X.recs p).salt q) δ)).mono_support ?_ |>.of_law (by rw [kf_eq hp]; rfl) rfl)
    refine fun a ha _ _ _ r => ⟨r.2.2, e.trans (run_extends _ _ _ _ a ha), ?_⟩
    have e₁ : X.kf p (.salt q) = (X.recs p).salt q := by rw [kf_eq hp]; rfl
    have := r.2.1
    rw [← e₁] at this
    simp only [Salt, if_neg hq]; exact (if_neg hp).mpr this
end Sim
end Site

end Nunatak.Engine.Keygen.Couple
