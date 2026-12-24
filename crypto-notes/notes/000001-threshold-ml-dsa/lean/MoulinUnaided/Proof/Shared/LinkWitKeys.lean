import MoulinUnaided.Proof.Shared.LinkWitEngine
open Common Common.Coin
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.Carry
open Classical Finset MoulinUnaided.Engine.Witness.Walk MoulinUnaided.Whole.Pairwise.Path Path
open Common (ofCoins Two)
open Common (Game Nothing)
variable {G : Moulin.Engine.Setup} {T : Kinds} {I I' Q Q' α α' β γ ι : Type} {R : Q → Type} {R' : Q' → Type} {B : Net G T I R} {N : Hosts G}

structure Twin (B : Net G T I R) (I' : Type) {Q' : Type} (R' : Q' → Type) where
  (free : Q' → Bool) (notes : I' → B.μ) (aim : B.Q → B.μ → Coin.Prog Q' R' (Option (Aim G T)))
  (go : (x : B.Q) → Moulin.Engine.Dealt → B.μ → Coin.Prog Q' R' ((B.R x × Done T) × B.μ))
abbrev Twin.net (X : Twin B I' R') : Net G T I' R' := ⟨B.Q, B.μ, B.R, X.free, X.notes, B.ring, X.aim, X.go⟩
variable (X : Twin B I' R')
inductive Par : Lay B N β → Lay X.net N β → Prop
  | ret (a) : Par (.ret a) (.ret a)
  | coin {n k k'} : (∀ i, Par (k i) (k' i)) → Par (.coin n k) (.coin n k')
  | aim (x) {k k'} : (∀ r, Par (k r) (k' r)) → Par (.ask (.aim x) k) (.ask (.aim x) k')
  | go (x w) {k k'} : (∀ r, Par (k r) (k' r)) → Par (.ask (.go x w) k) (.ask (.go x w) k')
  | logged (i n d x) {k k'} : (∀ r, Par (k r) (k' r)) → Par (.ask (.logged i n d x) k) (.ask (.logged i n d x) k')
  | sealed (d i j) {k k'} : (∀ r, Par (k r) (k' r)) → Par (.ask (.sealed d i j) k) (.ask (.sealed d i j) k')
  | refit (x t n π r) {k k'} : (∀ r, Par (k r) (k' r)) → Par (.ask (.refit x t n π r) k) (.ask (.refit x t n π r) k')
  | svc (y) {k k'} : (∀ r, Par (k r) (k' r)) → Par (.ask (.svc y) k) (.ask (.svc y) k')
variable {X} {p : Lay B N β} {p' : Lay X.net N β}
theorem Par.bind {f : β → Lay B N γ} {f' : β → Lay X.net N γ} (h : Par X p p') (hf : ∀ a, Par X (f a) (f' a)) :
    Par X (p >>= f) (p' >>= f') := by
  induction h with
  | ret a => exact hf a
  | coin _ ih => exact .coin ih
  | aim _ _ ih => exact .aim _ ih
  | go _ _ _ ih => exact .go _ _ ih
  | logged _ _ _ _ _ ih => exact .logged _ _ _ _ ih
  | sealed _ _ _ _ ih => exact .sealed _ _ _ ih
  | refit _ _ _ _ _ _ ih => exact .refit _ _ _ _ _ ih
  | svc _ _ ih => exact .svc _ ih
theorem Par.pure (a : β) : Par (N := N) X (Pure.pure a) (Pure.pure a) := .ret a
theorem Par.map (f : β → γ) (h : Par X p p') : Par X (f <$> p) (f <$> p') := h.bind fun _ => .ret _
theorem Par.ite {c : Prop} [Decidable c] {q q'} (h : Par X p p') (h' : Par X q q') : Par X (if c then p else q) (if c then p' else q') := by
  split
  exacts [h, h']
theorem par_svc (y : Svc N T) : Par X (svc y) (svc y) := .svc y .ret
theorem par_each {n} {f : Fin n → Lay B N β} {f'} (h : ∀ i, Par X (f i) (f' i)) : Par X (each n f) (each n f') := by
  induction n with
  | zero => exact .ret _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .ret _
theorem par_family [Fintype ι] {f : ι → Lay B N β} {f'} (h : ∀ i, Par X (f i) (f' i)) : Par X (Moulin.Engine.family f) (Moulin.Engine.family f') :=
  (par_each fun _ => h _).map _
theorem par_pairs {P} {d : β} {f : Moulin.Engine.Party G → Moulin.Engine.Party G → Lay B N β} {f'} (h : ∀ a b, Par X (f a b) (f' a b)) :
    Par X (pairs P d f) (pairs P d f') := par_family fun a => par_family fun b => (h a b).ite (.pure _)
theorem par_all {f : ι → Lay B N Bool} {f'} (h : ∀ i, Par X (f i) (f' i)) (l : List ι) : Par X (l.allM f) (l.allM f') := by
  induction l with
  | nil => exact .ret _
  | cons a l ih => exact (h a).bind fun | true => ih | false => .ret _
variable {K : Kem} {nb : ℕ} {pk tab}
theorem par_adds (x a e u r done) : Par (N := N) X (adds K true tab x a e u r done) (adds (B := X.net) K true tab x a e u r done) := by
  unfold adds
  rcases done with _ | _ | _ | _ | _ <;> rcases u.rid a.run with _ | rid <;> dsimp only <;> first | exact .ret _ | skip
  all_goals repeat' first
    | exact Par.pure _ | exact par_svc _ | exact .sealed _ _ _ .ret
    | exact .logged _ _ _ _ .ret | exact .refit _ _ _ _ _ .ret | with_reducible apply Par.ite | with_reducible apply par_family
    | with_reducible apply par_pairs | with_reducible apply par_all | with_reducible apply Par.map | with_reducible apply Par.bind
    | intro _
theorem par_moves (x a e u) : Par (N := N) X (moves K true pk tab x a e u) (moves (B := X.net) K true pk tab x a e u) := by
  have go (w) : Par (N := N) X (Coin.call (Low.go x w) >>= fun y => adds K true tab x a e u y.1 y.2)
      (Coin.call (Low.go (B := X.net) x w) >>= fun y => adds (B := X.net) K true tab x a e u y.1 y.2) := .go _ _ fun _ => par_adds ..
  unfold moves
  obtain ⟨run, j, t, _ | ⟨rid, label⟩ | ⟨n, d, y⟩ | _⟩ := a
  · exact (go _).ite (.pure _)
  · refine (Par.pure _).ite (.go _ _ fun r => (Par.pure _).ite ((par_family fun i => ?_).bind fun _ => par_adds ..))
    rcases u.own run i with _ | _ | _
    · exact .ret _
    · exact par_svc _
    · dsimp only
      split
      exacts [par_svc _, .ret _]
  · dsimp only
    rcases u.rid run with _ | rid
    · exact .ret _
    dsimp only
    repeat' first
      | exact Par.pure _ | exact par_svc _ | exact go _
      | exact .sealed _ _ _ .ret | exact .logged _ _ _ _ .ret | exact .refit _ _ _ _ _ .ret | with_reducible apply Par.ite
      | with_reducible apply par_family | with_reducible apply par_pairs | with_reducible apply par_all | with_reducible apply Par.map
      | with_reducible apply Par.bind | intro _
  · exact go _
theorem par_go (x e u) : Par (N := N) X (layer K nb true pk tab (.go x e) u) (layer (B := X.net) K nb true pk tab (.go x e) u) :=
  .aim _ fun | some _ => (Par.pure _).ite (par_moves ..) | none => (Par.go _ _ .ret).map _

variable (X) {Λ : Game I R α} {Λ' : Game I' R' α'} (O : (y : Empty ⊕ Λ.Z) → Two Nothing Λ.V y)
  (O' : (y : Empty ⊕ Λ'.Z) → Two Nothing Λ'.V y) (S : Sight B Λ.σ) (S' : Sight X.net Λ'.σ) (L : Λ.σ → Λ'.σ → Prop) (F : Λ.σ → Prop)
structure Carries : Prop where
  aim : ∀ x m z r z₁, Under O Λ.host (ofCoins (B.aim x m)) z r z₁ → (F z₁ → F z) ∧
    ∀ z', L z z' → ∃ z₁', Under O' Λ'.host (ofCoins (X.aim x m)) z' r z₁' ∧ L z₁ z₁'
  go : ∀ x w m z r z₁, Under O Λ.host (ofCoins (B.go x w m)) z r z₁ → F z₁ → F z ∧
    ∀ z', L z z' → ∃ z₁', Under O' Λ'.host (ofCoins (X.go x w m)) z' r z₁' ∧ L z₁ z₁'
  reads : ∀ m z z', L z z' → S'.logged (m, z') = S.logged (m, z) ∧ S'.sealed z' = S.sealed z
  refit : ∀ x t n π r z, (F (S.refit x t n π (r, z)).2 → F z) ∧ ∀ z', L z z' →
    (S'.refit x t n π (r, z')).1 = (S.refit x t n π (r, z)).1 ∧ L (S.refit x t n π (r, z)).2 (S'.refit x t n π (r, z')).2
  free : ∀ x z r z₁, B.free x → Walk O (Λ.host x z) (r, z₁) → z₁ = z
variable {X O O' S S' L F} {f : Prf G T} {k : Drawn N}
theorem of_inside {q : Common.Prog (Empty ⊕ Λ.Z) (Two Nothing Λ.V) β} {a} (h : Walk (Path.high T N O) (inside Λ q) a) : Walk O q a :=
  by
  have a : Walk (fun z => O (.inr z)) (Hop.raise q) a :=
    Walk.of_via (O' := Path.high T N O) (e := fun z => Common.call (Sum.inr (Sum.inl z))) (fun _ _ => walk_call.1) h
  refine Walk.of_via (O' := fun z => O (.inr z)) ?_ a
  rintro (e | z) v w
  exacts [e.elim, (walk_call (O := fun z => O (.inr z)) (z := z)).1 w]
theorem store_both {q : Common.Prog (Ora N T) Ora.Reply β} {a} (h : Walk (Path.high T N O) (q.via (Path.ora (Λ := Λ) K f k)) a) :
    Walk (Path.high T N O') (q.via (Path.ora (Λ := Λ') K f k)) a := by
  let g : (y : Ora N T) → y.Reply
    | .dec a y => K.dec (k.sk a) y | .table s x => f (k.table s).2 x | .named _ x => f 0 x
  exact Walk.via (O := g) (fun y => by cases y <;> exact .ret _) (h.of_via fun y v w => by cases y <;> exact walk_pure.1 w)
theorem Par.runs (C : Carries X O O' S S' L F) (h : Par X p p') {m z v a s₁} (w : Path.Run O S K f k p (m, z, v) a s₁) (hF : F s₁.2.1) :
    F z ∧ ∀ z', L z z' → ∃ z₁', Path.Run O' S' K f k p' (m, z', v) a (s₁.1, z₁', s₁.2.2) ∧ L s₁.2.1 z₁' := by
  have ask {x : Low B N} {g : x.Reply → Lay B N β} {s} (w : Path.Run O S K f k (.ask x g) s a s₁) :
      ∃ r t, Walk (Path.high T N O) (Path.server S K f k x s) (r, t) ∧ Path.Run O S K f k (g r) t a s₁ :=
    let ⟨r, h1, h2⟩ := Walk.split (p := Path.server S K f k x s) w; ⟨r.1, r.2, h1, h2⟩
  have tell {x : Low X.net N} {g : x.Reply → Lay X.net N β} {s r t s₂} (h1 : Walk (Path.high T N O') (Path.server S' K f k x s) (r, t))
      (h2 : Path.Run O' S' K f k (g r) t a s₂) : Path.Run O' S' K f k (.ask x g) s a s₂ := h1.bind h2
  induction h generalizing m z v with
  | ret b => cases w; exact ⟨hF, fun z' l => ⟨z', .ret _, l⟩⟩
  | coin _ ih =>
    cases w with
    | draw i hi w => exact (ih i w).imp_right fun h z' l => (h z' l).imp fun _ h => ⟨.draw i hi h.1, h.2⟩
  | aim x _ ih =>
    obtain ⟨_, _, h1, h2⟩ := ask w
    obtain ⟨r, h3, e⟩ := walk_map.1 h1
    cases e
    have c := C.aim x m z r.1 r.2 (of_inside h3)
    refine ⟨c.1 (ih _ h2).1, fun z' l => ?_⟩
    obtain ⟨z₁, q, l₁⟩ := c.2 z' l
    exact ((ih _ h2).2 z₁ l₁).imp fun _ h => ⟨tell ((walk_inside q).map _) h.1, h.2⟩
  | go x y _ ih =>
    obtain ⟨_, _, h1, h2⟩ := ask w
    obtain ⟨r, h3, e⟩ := walk_map.1 h1
    cases e
    have c := C.go x y m z r.1 r.2 (of_inside h3) (ih _ h2).1
    refine ⟨c.1, fun z' l => ?_⟩
    obtain ⟨z₁, q, l₁⟩ := c.2 z' l
    exact ((ih _ h2).2 z₁ l₁).imp fun _ h => ⟨tell ((walk_inside q).map _) h.1, h.2⟩
  | logged i n d x _ ih =>
    obtain ⟨_, _, h1, h2⟩ := ask w
    cases walk_pure.1 h1
    exact (ih _ h2).imp_right fun h z' l => (h z' l).imp fun _ h =>
      ⟨tell (walk_pure.2 (by rw [(C.reads m z z' l).1])) h.1, h.2⟩
  | sealed d i j _ ih =>
    obtain ⟨_, _, h1, h2⟩ := ask w
    cases walk_pure.1 h1
    exact (ih _ h2).imp_right fun h z' l => (h z' l).imp fun _ h =>
      ⟨tell (walk_pure.2 (by rw [(C.reads m z z' l).2])) h.1, h.2⟩
  | refit x t n π r _ ih =>
    obtain ⟨_, _, h1, h2⟩ := ask w
    cases walk_pure.1 h1
    have c := C.refit x t n π r z
    exact ⟨c.1 (ih _ h2).1, fun z' l => ((ih _ h2).2 _ (c.2 z' l).2).imp fun _ h =>
      ⟨tell (walk_pure.2 (by rw [← (c.2 z' l).1])) h.1, h.2⟩⟩
  | svc y _ ih =>
    obtain ⟨_, _, h1, h2⟩ := ask w
    obtain ⟨r, h3, e⟩ := walk_map.1 h1
    cases e
    exact (ih _ h2).imp_right fun h z' l => (h z' l).imp fun _ h => ⟨tell ((store_both h3).map _) h.1, h.2⟩
theorem of_keyed {x u y s t} (h : Walk (Path.high T N O) ((keyed N K nb f Λ S).host x (k, u, s)) (y, t)) :
    t.1 = k ∧ Path.Run O S K f k (layer K nb true (k.pk ∘ N.host) (k.table · |>.1) x u) s (y, t.2.1) t.2.2 := by
  have e : (keyed N K nb f Λ S).host x (k, u, s) = (fun r : (x.Reply × Notes N T) × Path.St B Λ => (r.1.1, k, r.1.2, r.2)) <$>
      (ofCoins (layer K nb true (k.pk ∘ N.host) (k.table · |>.1) x u)).serve (Path.server S K f k) s :=
    congrArg (fun g => _ <$> Common.Prog.serve g _ s) (funext fun y => funext fun ⟨m, z, v⟩ => by
      cases y <;> first | rfl | (refine congrArg (fun o => _ <$> Prog.via o _) (funext fun o => ?_); cases o <;> rfl))
  obtain ⟨r, h', e'⟩ := walk_map.1 (e ▸ h)
  cases e'
  exact ⟨rfl, h'⟩
def Level (L : Λ.σ → Λ'.σ → Prop) (s : Drawn N × Notes N T × Path.St B Λ) (s' : Drawn N × Notes N T × Path.St X.net Λ') : Prop :=
  ∃ z', s' = (s.1, s.2.1, s.2.2.1, z', s.2.2.2.2) ∧ L s.2.2.2.1 z'
variable (C : Carries X O O' S S' L F) {s s₁ : Drawn N × Notes N T × Path.St B Λ}
include C
theorem go_both {x e y} (h : Walk (Path.high T N O) ((keyed N K nb f Λ S).host (.go x e) s) (y, s₁)) (hF : F s₁.2.2.2.1) :
    F s.2.2.2.1 ∧ ∀ s', Level L s s' → ∃ s₁', Walk (Path.high T N O') ((keyed N K nb f Λ' S').host (.go x e) s') (y, s₁') ∧ Level L s₁ s₁' := by
  obtain ⟨k, u, m, z, v⟩ := s
  obtain ⟨e, w⟩ := of_keyed h
  obtain ⟨a, b⟩ := (par_go (X := X) ..).runs C w hF
  refine ⟨a, ?_⟩
  rintro _ ⟨z', rfl, l⟩
  obtain ⟨z₁, p, q⟩ := b z' l
  exact ⟨_, walk_keyed p, z₁, by rw [e], q⟩
theorem step_both {x y} (h : Walk (Path.high T N O) ((keyed N K nb f Λ S).host x s) (y, s₁)) (hF : F s₁.2.2.2.1) :
    F s.2.2.2.1 ∧ ∀ s', Level L s s' → ∃ s₁', Level L s₁ s₁' ∧
      (s₁' = s' ∨ ∃ x' y', Walk (Path.high T N O') ((keyed N K nb f Λ' S').host x' s') (y', s₁')) := by
  obtain ⟨k, u, m, z, v⟩ := s
  obtain ⟨e, w⟩ := of_keyed h
  have fin {x' : Up X.net} {y'} {p} (hp : Par X p (layer K nb true (k.pk ∘ N.host) (k.table · |>.1) x' u))
      (w : Path.Run O S K f k p (m, z, v) (y', s₁.2.1) s₁.2.2) : F z ∧ ∀ s', Level L (k, u, m, z, v) s' → ∃ s₁', Level L s₁ s₁' ∧
      (s₁' = s' ∨ ∃ x' y', Walk (Path.high T N O') ((keyed N K nb f Λ' S').host x' s') (y', s₁')) := by
    obtain ⟨a, b⟩ := hp.runs C w hF
    refine ⟨a, ?_⟩
    rintro _ ⟨z', rfl, l⟩
    obtain ⟨z₁, p, q⟩ := b z' l
    exact ⟨_, ⟨z₁, by rw [e], q⟩, .inr ⟨_, _, walk_keyed p⟩⟩
  cases x with
  | go x g => exact fin (x' := .go x g) (par_go ..) w
  | key a j i => exact fin (x' := .key a j i) ((par_svc _).map _) w
  | outside a c i => exact fin (x' := .outside a c i) (((par_svc _).map _).ite (.pure _)) w
  | ora x =>
    obtain rfl : s₁ = (k, u, m, z, v) := by
      obtain ⟨k₁, u₁, t⟩ := s₁
      rw [Path.Run, layer] at w
      split at w
      · obtain ⟨r, h1, e₁⟩ := under_cmap.1 w
        obtain ⟨r', h2, e₂⟩ := walk_map.1 (under_ccall.1 h1)
        cases C.free x z r'.1 r'.2 ‹_› (of_inside h2)
        cases e; cases e₁; cases e₂; rfl
      · obtain ⟨e₁, e₂⟩ := under_cpure.1 w
        cases e; cases e₁; cases e₂; rfl
    exact ⟨hF, fun s' l => ⟨s', l, .inl rfl⟩⟩
end MoulinUnaided.Whole.Pairwise.Carry
