import ExactSeeds.SlotBatch.Proof.Joined.MissTop
/-! # What the parts of the simulator of the engine do -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Miss
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting (put Adv Hash grow trees advance spoils follows sendsRound sends fails Others)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}

variable (J h) in
/-- The facts on single calls below the simulator. -/
structure Below : Prop where
  stays : Stays J h
  hash : HashStep J h
  light : LightStep J h
  name : NameStep J h
  pass : PassStep J h
  user : UserStep J h
  start : StartStep J h

/-! ## Triples -/

section Tri
variable {Q : Type} {R : Q → Type} (g : (c : Q) → Low J h → PMF (R c × Low J h)) (l₀ : Low J h) {α β : Type}
/-- From `l` on, the program ends with a clash, or in a sound state with `post`. -/
def Tri (p : Prog Q R α) (l : Low J h) (post : α → Low J h → Prop) : Prop :=
  ∀ r ∈ (lawWith g p l).support, After l₀ r.2 (post r.1 r.2)
variable {g l₀} {l : Low J h}
theorem Tri.pure {a : α} {post : α → Low J h → Prop} (f : Fine l₀ l) (k : post a l) : Tri g l₀ (pure a) l post :=
  fun r hr => by rw [mem_lawWith_pure.1 hr]; exact .inr ⟨f, k⟩
theorem Tri.mono {p : Prog Q R α} {post post' : α → Low J h → Prop} (t : Tri g l₀ p l post)
    (k : ∀ a l', Fine l₀ l' → post a l' → post' a l') : Tri g l₀ p l post' :=
  fun r hr => (t r hr).imp_right fun x => ⟨x.1, k _ _ x.1 x.2⟩
theorem Tri.bind (st : ∀ c l, l.φ.clash → ∀ r ∈ (g c l).support, r.2.φ.clash) {p : Prog Q R α} {f : α → Prog Q R β}
    {mid : α → Low J h → Prop} {post : β → Low J h → Prop} (t : Tri g l₀ p l mid)
    (k : ∀ a l', Fine l₀ l' → mid a l' → Tri g l₀ (f a) l' post) : Tri g l₀ (p >>= f) l post := fun r hr => by
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  rcases t x hx with c | ⟨c1, c2⟩
  · exact .inl (lawWith_inv (Inv := fun l => l.φ.clash) st _ c r hr)
  · exact k _ _ c1 c2 r hr
theorem Tri.map {p : Prog Q R α} {f : α → β} {post : β → Low J h → Prop} (t : Tri g l₀ p l fun a => post (f a)) :
    Tri g l₀ (f <$> p) l post := fun r hr => by
  obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr; exact t x hx
theorem Tri.sample {p : PMF α} (f : Fine l₀ l) : Tri g l₀ (sample p) l fun _ l' => l' = l :=
  fun r hr => by rw [(mem_lawWith_sample.1 hr).2]; exact .inr ⟨f, rfl⟩
theorem Tri.call {c : Q} {post : R c → Low J h → Prop} (k : ∀ r ∈ (g c l).support, After l₀ r.2 (post r.1 r.2)) :
    Tri g l₀ (call c) l post := fun r hr => by
  have : lawWith g (Common.call c) l = g c l := PMF.bind_pure _
  exact k r (this ▸ hr)
theorem Tri.asks (st : ∀ c l, l.φ.clash → ∀ r ∈ (g c l).support, r.2.φ.clash) {c : Q} {f : R c → Prog Q R β}
    {mid : R c × Low J h → Prop} {post : β → Low J h → Prop} (k : ∀ r ∈ (g c l).support, After l₀ r.2 (mid r))
    (k' : ∀ r, Fine l₀ r.2 → mid r → Tri g l₀ (f r.1) r.2 post) : Tri g l₀ (Common.call c >>= f) l post :=
  (Tri.call (post := fun a l => mid (a, l)) k).bind st fun a l => k' (a, l)
end Tri

variable (B : Below J h) {l₀ l : Low J h} {want : Option J.E.Dg}
include B
theorem Below.keeps (c) (l : Low J h) (a : l.φ.clash) : ∀ r ∈ (adv l₀ want c l).support, r.2.φ.clash :=
  fun r hr => (B.stays l₀ want (.inr c) l r hr).1 a
theorem Below.hashes (z) (f : Fine l₀ l) :
    Tri (adv l₀ want) l₀ (call (Adv.hash z)) l fun a l' => Soft l₀ l l' ∧ l'.T z = some a := .call (B.hash l₀ want z l f)
theorem Below.calls (c) (k : Light c) (k' : ∀ z, c ≠ .hash z) (f : Fine l₀ l) :
    Tri (adv l₀ want) l₀ (call c) l fun _ l' => Soft l₀ l l' :=
  .call fun r hr => (B.light l₀ want c l k k' f r hr).imp_right fun x => ⟨x.1, x.2.1⟩
/-- A soft step, and then more. -/
theorem Below.then {α β : Type} {p : J.E.Acts α} {f : α → J.E.Acts β} {post : β → Low J h → Prop}
    (t : Tri (adv l₀ want) l₀ p l fun _ l' => Soft l₀ l l')
    (k : ∀ a l', Fine l₀ l' → Soft l₀ l l' → Tri (adv l₀ want) l₀ (f a) l' post) : Tri (adv l₀ want) l₀ (p >>= f) l post :=
  t.bind B.keeps k
theorem Below.draws {α β : Type} {p : PMF α} {f : α → J.E.Acts β} {post : β → Low J h → Prop} (fi : Fine l₀ l)
    (k : ∀ a, Tri (adv l₀ want) l₀ (f a) l post) : Tri (adv l₀ want) l₀ (sample p >>= f) l post :=
  (Tri.sample fi).bind B.keeps fun a _ _ e => e ▸ k a

theorem Below.grows (g j) (part : ℕ → (ℕ → J.E.K.Λ) → J.E.Acts (J.E.K.Λ × J.E.K.Λ))
    (hp : ∀ i z l, Fine l₀ l → Tri (adv l₀ want) l₀ (part i z) l fun _ l' => Soft l₀ l l') (f : Fine l₀ l) :
    ∀ n, Tri (adv l₀ want) l₀ (grow (fun c => call (Adv.hash c)) g j part n) l fun _ l' => Soft l₀ l l'
  | 0 => .pure f (.refl ..)
  | n + 1 => B.then (Below.grows g j part hp f n) fun _ _ f₁ s₁ => B.then (hp _ _ _ f₁) fun _ _ f₂ s₂ =>
      B.then ((B.hashes _ f₂).mono fun _ _ _ x => x.1) fun _ _ f₃ s₃ => .pure f₃ (s₁.trans (s₂.trans s₃))
theorem Below.trees (P g m) : ∀ (js : List J.E.H) {l}, Fine l₀ l →
    Tri (adv l₀ want) l₀ (trees (fun c => call (Adv.hash c)) P g m js) l fun _ l' => Soft l₀ l l'
  | [], _, f => .pure f (.refl ..)
  | j :: js, _, f => B.then (B.grows g j _ (fun _ _ _ f => .pure f (.refl ..)) f _) fun _ _ f₁ s₁ =>
      B.then (Below.trees P g m js f₁) fun _ _ f₂ s₂ => .pure f₂ (s₁.trans s₂)

theorem Below.advances (P j v sent e) (f : Fine l₀ l) (p : Path l.T P v) :
    Tri (adv l₀ want) l₀ (advance (fun c => call (Adv.hash c)) J.X P j v sent e) l fun o l' =>
      Soft l₀ l l' ∧ ∀ v', o = some v' → (∃ x, v' = snoc v x) ∧ Path l'.T P v' := by
  unfold advance
  dsimp only
  split
  · exact .pure f ⟨.refl .., by simp⟩
  rename_i m hm
  split_ifs with k1 k2 k3 k4 k5 k6
  · exact .pure f ⟨.refl .., by simp⟩
  all_goals
    refine (B.hashes _ f).bind B.keeps fun a l₁ f₁ ⟨s₁, t₁⟩ => ?_
    refine B.then (by first | exact .map ((B.hashes _ f₁).mono fun _ _ _ x => x.1) | exact .pure f₁ (.refl ..)) fun o l₂ f₂ s₂ => ?_
    refine B.then (by first | exact B.trees _ _ _ _ f₂ | exact .pure f₂ (.refl ..)) fun z l₃ f₃ s₃ => ?_
    refine .pure f₃ ⟨s₁.trans (s₂.trans s₃), fun v' hv => ?_⟩
    split_ifs at hv
    cases hv
    exact ⟨⟨_, rfl⟩, (p.mono (s₁.trans (s₂.trans s₃)).table).snoc hm ((s₂.trans s₃).table _ _ t₁) rfl rfl⟩

theorem Below.fail (s : J.E.Sim) (i n) (f : Fine l₀ l) :
    Tri (adv l₀ want) l₀ (fails s i n) l fun s' l' => Soft l₀ l l' ∧ s' = ended s i n :=
  .map ((B.calls (.judge i n none) trivial (by simp) f).mono fun _ _ _ x => ⟨x, rfl⟩)

/-- Two tracks differ in parts that the invariant does not read. -/
structure Alike (T T' : J.E.Track) : Prop where
  main : T'.main = T.main
  doomed : T'.doomed = T.doomed
  stage : T'.stage = T.stage
  macs : T'.macs = T.macs
theorem Below.spoil (M P t rid T) (f : Fine l₀ l) : Tri (adv l₀ want) l₀ (SeedEngine.Setting.spoilsBy M P t rid T) l fun T' l' =>
    Soft l₀ l l' ∧ Alike T T' ∧ T'.record = T.record := by
  unfold SeedEngine.Setting.spoilsBy
  split_ifs
  · refine B.then (B.calls _ trivial (by simp) f) fun a l₁ f₁ s₁ => ?_
    split
    · exact .pure f₁ ⟨s₁, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
    · split_ifs
      · exact .map ((Tri.sample f₁).mono fun _ _ _ e => ⟨e ▸ s₁, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩)
      · exact .pure f₁ ⟨s₁, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  · exact .pure f ⟨.refl .., ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- The view extends the main view of a name that is not doomed. -/
abbrev Ahead (T : J.E.Track) (v : J.E.View) : Prop := ¬ T.doomed ∧ T.main = v.upto (v.len - 1) ∧ v.len = T.main.len + 1
/-- What `follows` does to a track and to the state below. -/
structure Followed (l₀ l l' : Low J h) (P : J.E.Program) (v : J.E.View) (T T' : J.E.Track) : Prop where
  moves : Moves l₀ l l'
  macs : T'.macs = T.macs
  coin : T'.record (.coin false) = T.record (.coin false)
  main : (Ahead T v ∧ T'.main = v) ∨ (¬ Ahead T v ∧ T'.main = T.main ∧ (T'.doomed ↔ T.doomed ∨ v ≠ T.main.upto v.len))
  other : ∀ rid ≠ v.rid, l'.seen rid = l.seen rid
  named : if T.stage < v.len ∧ v.len ≤ P.span then T'.stage = T.stage + 1 ∧ l'.seen v.rid = (fun p =>
      if P.round p = T.stage + 1 ∧ P.target p = none then P.replies v.seen p else (l.seen v.rid).1 p, T.stage + 1)
    else T'.stage = T.stage ∧ l'.seen v.rid = l.seen v.rid
theorem Below.follow {R : J.E.Record} (v T) (f : Fine l₀ l) (hR : l.s.records v.rid = some R) (hJ : R.Joined)
    (hs : T.stage = (l.seen v.rid).2) :
    Tri (adv l₀ want) l₀ (follows R.req.prog v T) l fun T' l' => Followed l₀ l l' R.req.prog v T T' := by
  have tail : ∀ (T₁ : J.E.Track) l₁, Fine l₀ l₁ → Soft l₀ l l₁ → T₁.macs = T.macs → T₁.stage = T.stage →
      T₁.record (.coin false) = T.record (.coin false) → ((Ahead T v ∧ T₁.main = v) ∨
        (¬ Ahead T v ∧ T₁.main = T.main ∧ (T₁.doomed ↔ T.doomed ∨ v ≠ T.main.upto v.len))) →
      ∀ x : J.E.Replies, Tri (adv l₀ want) l₀ (if T.stage < v.len ∧ v.len ≤ R.req.prog.span then do
        let _ ← call (Adv.name v.rid (R.req.prog.replies v.seen))
        pure { T₁ with stage := T.stage + 1, named := x } else pure T₁) l₁
        fun T' l' => Followed l₀ l l' R.req.prog v T T' := by
    intro T₁ l₁ f₁ s₁ k1 k2 k3 k4 x
    split_ifs with a
    · obtain ⟨R', r1, r2, r3⟩ := s₁.records _ R hR
      have hJ' : R'.Joined := fun j hj hc => r3 j (hJ j (r2 ▸ hj) hc)
      refine Tri.asks B.keeps (B.name l₀ want v.rid _ l₁ R' r1 hJ' (by rw [s₁.seen, ← hs, r2]; omega) f₁)
        fun _ f₂ ⟨m, o, n⟩ => .pure f₂ ⟨s₁.toMoves.trans m, k1, k3, k4, fun rid e => (o rid e).trans (s₁.seen rid), ?_⟩
      rw [if_pos a, n, s₁.seen, ← hs, r2]
      exact ⟨rfl, rfl⟩
    · exact .pure f₁ ⟨s₁.toMoves, k1, k3, k4, fun rid _ => s₁.seen rid, by rw [if_neg a]; exact ⟨k2, s₁.seen _⟩⟩
  unfold follows
  dsimp only
  by_cases a : Ahead T v ∧ ¬ R.req.prog.Sealed
  · rw [if_pos a]
    refine B.then (B.calls (.show ..) trivial (by simp) f) fun _ _ f₁ s₁ => B.draws f₁ fun _ => ?_
    rw [pure_bind]
    refine tail _ _ f₁ s₁ ?_ ?_ ?_ (.inl ⟨a.1, ?_⟩) _ <;> rfl
  · rw [if_neg a, pure_bind]
    by_cases b : Ahead T v
    · rw [if_pos b]; refine tail _ _ f (.refl ..) ?_ ?_ ?_ (.inl ⟨b, ?_⟩) _ <;> rfl
    · rw [if_neg b]; refine tail _ _ f (.refl ..) ?_ ?_ ?_ (.inr ⟨b, ?_, ?_⟩) _ <;> rfl
end ExactSeeds.SlotBatch.Joined.Proof.Miss
