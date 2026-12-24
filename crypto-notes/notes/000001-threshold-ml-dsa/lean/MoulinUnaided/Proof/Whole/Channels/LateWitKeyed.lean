import MoulinUnaided.Proof.Signer.E.LinkWitWalk
import MoulinUnaided.Proof.Whole.Channels.LateWitEasy
open Common Common.Coin
noncomputable section
open Classical Finset
namespace MoulinUnaided.Whole.Pairwise.Path
open MoulinUnaided.Engine.Witness.Walk
open Common (ofCoins Two)
open Common (Game Nothing)
variable {G : Moulin.Engine.Setup} {T : Kinds} {I Q₀ α β γ ι : Type} {R₀ : Q₀ → Type} {B : Net G T I R₀} {N : Hosts G} {Λ : Game I R₀ α}
  {O : (y : Empty ⊕ Λ.Z) → Two Nothing Λ.V y} {S : Sight B Λ.σ} {K : Kem} {nb : ℕ} {f : Prf G T} {k : Drawn N}

abbrev St (B : Net G T I R₀) (Λ : Game I R₀ α) := B.μ × Λ.σ × Vault G T
variable (O N T) in
def high : (y : Empty ⊕ Λ.Z ⊕ Ora N T) → Two Nothing (Two Λ.V Ora.Reply) y
  | .inl e => e.elim | .inr (.inl z) => O (.inr z) | .inr (.inr _) => Classical.arbitrary _
theorem walk_inside {p : Common.Prog (Empty ⊕ Λ.Z) (Two Nothing Λ.V) β} {a} (h : Walk O p a) :
    Walk (high T N O) (inside Λ p) a :=
  Walk.via (O := fun z => O (.inr z)) (fun z => Walk.call (O := high T N O) (.inr (.inl z)))
    (Walk.via (fun | .inl e => e.elim | .inr z => Walk.call (O := fun z => O (.inr z)) z) h)
variable (K f k) in
def ora : (y : Ora N T) → Above Λ N T Nothing y.Reply
  | .dec a y => pure (K.dec (k.sk a) y) | .table s x => pure (f (k.table s).2 x) | .named _ x => pure (f 0 x)
variable (S K f k) in
def server : (y : Low B N) → St B Λ → Above Λ N T Nothing (y.Reply × St B Λ)
  | .aim x, (m, z, v) => (fun r => (r.1, m, r.2, v)) <$> inside Λ ((ofCoins (B.aim x m)).serve Λ.host z)
  | .go x w, (m, z, v) => (fun r => (r.1.1, r.1.2, r.2, v)) <$> inside Λ ((ofCoins (B.go x w m)).serve Λ.host z)
  | .ora x, (m, z, v) => (fun r => (r.1, m, r.2, v)) <$> inside Λ (Λ.host x z)
  | .logged i n d x, (m, z, v) => pure (decide (S.logged (m, z) i n d x), m, z, v)
  | .sealed d i j, (m, z, v) => pure (S.sealed z d i j, m, z, v)
  | .refit x t n π r, (m, z, v) => let y := S.refit x t n π (r, z); pure (y.1, m, y.2, v)
  | .svc y, (m, z, v) => (fun r => (r.1, m, z, r.2)) <$> (ofCoins (vault f 0 (k.table · |>.1) y v)).via (ora K f k)
variable (O S K f k) in
def Run (p : Lay B N β) (s : St B Λ) (a : β) (s' : St B Λ) : Prop := Under (high T N O) (server S K f k) (ofCoins p) s a s'
variable {s s' s'' : St B Λ}
theorem walk_keyed {x u y u'} (h : Run O S K f k (layer K nb true (k.pk ∘ N.host) (k.table · |>.1) x u) s (y, u') s') :
    Walk (high T N O) ((keyed N K nb f Λ S).host x (k, u, s)) (y, k, u', s') := by
  have e : (keyed N K nb f Λ S).host x (k, u, s) = (fun r : (x.Reply × Notes N T) × St B Λ => (r.1.1, k, r.1.2, r.2)) <$>
      (ofCoins (layer K nb true (k.pk ∘ N.host) (k.table · |>.1) x u)).serve (server S K f k) s :=
    congrArg (fun g => _ <$> Common.Prog.serve g _ s) (funext fun y => funext fun ⟨m, z, v⟩ => by
      cases y <;> first | rfl | (refine congrArg (fun o => _ <$> Prog.via o _) (funext fun o => ?_); cases o <;> rfl))
  exact e ▸ Walk.map _ h
theorem Run.bind {p : Lay B N β} {g : β → Lay B N γ} {a b} (h : Run O S K f k p s a s') (h' : Run O S K f k (g a) s' b s'') :
    Run O S K f k (p >>= g) s b s'' := Under.cbind h h'
theorem Run.pure (a : β) : Run O S K f k (Pure.pure a : Lay B N β) s a s := Under.pure a
theorem Run.map {p : Lay B N β} {a} (g : β → γ) (h : Run O S K f k p s a s') : Run O S K f k (g <$> p) s (g a) s' := h.bind (.pure _)
def Even (s s' : St B Λ) : Prop := s'.2.2.keys = s.2.2.keys ∧ s'.2.2.lost = s.2.2.lost ∧ s'.1 = s.1 ∧ s'.2.1 = s.2.1
def Grown (s s' : St B Λ) : Prop := s.2.2.keys <+: s'.2.2.keys ∧ s'.2.2.lost = s.2.2.lost ∧ s'.1 = s.1 ∧ s'.2.1 = s.2.1
theorem run_each {Rel : St B Λ → St B Λ → Prop} (refl : ∀ s, Rel s s) (trans : ∀ s s' s'', Rel s s' → Rel s' s'' → Rel s s'')
    {n : ℕ} {p : Fin n → Lay B N β} {P : Fin n → β → St B Λ → Prop} (mono : ∀ i a s s', P i a s → Rel s s' → P i a s') {s₀}
    (step : ∀ i s, Rel s₀ s → ∃ a s', Run O S K f k (p i) s a s' ∧ Rel s s' ∧ P i a s') (h : Rel s₀ s) :
    ∃ v s', Run O S K f k (each n p) s v s' ∧ Rel s s' ∧ ∀ i, P i (v i) s' := by
  induction n generalizing s with
  | zero => exact ⟨_, s, .pure _, refl s, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨a, s₁, r, l, q⟩ := step 0 s h
    obtain ⟨v, s₂, r', l', q'⟩ := ih (p := fun i => p i.succ) (P := fun i => P i.succ) (fun i => mono _) (fun i => step _) (trans _ _ _ h l)
    exact ⟨_, s₂, r.bind (r'.bind (.pure _)), trans _ _ _ l l', Fin.cases (mono _ _ _ _ q l') q'⟩
theorem run_family [Fintype ι] {Rel : St B Λ → St B Λ → Prop} (refl : ∀ s, Rel s s)
    (trans : ∀ s s' s'', Rel s s' → Rel s' s'' → Rel s s'') {p : ι → Lay B N β} {P : ι → β → St B Λ → Prop}
    (mono : ∀ i a s s', P i a s → Rel s s' → P i a s') (step : ∀ i s', Rel s s' → ∃ a s'', Run O S K f k (p i) s' a s'' ∧ Rel s' s'' ∧ P i a s'') :
    ∃ v s', Run O S K f k (Moulin.Engine.family p) s v s' ∧ Rel s s' ∧ ∀ i, P i (v i) s' := by
  obtain ⟨v, s', r, l, q⟩ := run_each refl trans (P := fun i => P ((Fintype.equivFin ι).symm i)) (fun i => mono _) (fun i => step _) (refl s)
  exact ⟨_, s', r.map _, l, fun i => by simpa using q (Fintype.equivFin ι i)⟩
theorem Even.refl (s : St B Λ) : Even s s := ⟨rfl, rfl, rfl, rfl⟩
theorem Even.trans (s s' s'' : St B Λ) (h : Even s s') (h' : Even s' s'') : Even s s'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩
theorem Even.key (h : Even s s') (n : ℕ) : s'.2.2.key n = s.2.2.key n := by rw [Vault.key, h.1, Vault.key]
theorem run_even [Fintype ι] {p : ι → Lay B N β} {P : ι → β → Prop}
    (step : ∀ i s', Even s s' → ∃ a s'', Run O S K f k (p i) s' a s'' ∧ Even s' s'' ∧ P i a) :
    ∃ v s', Run O S K f k (Moulin.Engine.family p) s v s' ∧ Even s s' ∧ ∀ i, P i (v i) :=
  run_family .refl .trans (P := fun i a _ => P i a) (fun _ _ _ _ h _ => h) step
theorem run_eval (h : ℕ) (x : Input G T) (s : St B Λ) :
    ∃ a s', Run O S K f k (svc (.eval h x)) s a s' ∧ Even s s' ∧ ∀ κ, s.2.2.key h = .inl κ → a = f κ x := by
  obtain ⟨m, z, v⟩ := s
  rcases e : v.key h with κ | n
  · refine ⟨f κ x, (m, z, v), Under.call ?_, .refl _, fun _ h => by cases h; rfl⟩
    simp only [server, vault, Vault.value, e]
    cases x <;> exact .ret _
  · refine ⟨f 0 x, (m, z, match x with | .echo e => { v with sent := (n, e) :: v.sent } | _ => v), Under.call ?_,
      by cases x <;> exact ⟨rfl, rfl, rfl, rfl⟩, nofun⟩
    simp only [server, vault, Vault.value, e]
    cases x <;> exact .ret _
theorem run_test {h : ℕ} {κ} (e : s.2.2.key h = .inl κ) (x : Heard G T) :
    Run O S K f k (svc (.test h x (f κ (.echo x)))) s true s := by
  obtain ⟨m, z, v⟩ := s
  refine Under.call ?_
  simp only [server, vault, Vault.value, show v.key h = _ from e, if_neg fun h : v.Unsent 0 h x => absurd h.1 (by decide)]
  exact (decide_eq_true (rfl : f κ (.echo x) = _)) ▸ .ret _
theorem run_agree {h h' : ℕ} (e : s.2.2.key h = s.2.2.key h') : ∃ s', Run O S K f k (svc (.agree h h')) s () s' ∧ Even s s' :=
  ⟨(s.1, s.2.1, (s.2.2.flag (s.2.2.key h ≠ s.2.2.key h')).2), Under.call (.ret _), rfl, by simp [Vault.flag, e], rfl, rfl⟩
theorem run_pair (z : Slot N) (label ct) : Run O S K f k (svc (.pair z label ct)) s s.2.2.keys.length
    (s.1, s.2.1, { s.2.2 with keys := s.2.2.keys ++ [(false, .inl (paired K f k z label ct))] }) := by
  refine Under.call ?_
  simp only [server, vault, opened, if_neg (by decide : ¬ 2 ≤ 0), dif_neg fun h : 1 ≤ 0 ∧ _ => absurd h.1 (by decide)]
  exact .ret _
theorem run_sealed (d i j) : Run O S K f k (Coin.call (Low.sealed d i j)) s (S.sealed s.2.1 d i j) s := Under.call (.ret _)
theorem run_logged {i n d x} (h : S.logged (s.1, s.2.1) i n d x) : Run O S K f k (Coin.call (Low.logged i n d x)) s true s :=
  Under.call ((decide_eq_true h) ▸ .ret _)
theorem run_allM {l : List (Moulin.Engine.Party G)} {p : Moulin.Engine.Party G → Lay B N Bool} (h : ∀ i ∈ l, Run O S K f k (p i) s true s) :
    Run O S K f k (l.allM p) s true s := by
  induction l with
  | nil => exact .pure _
  | cons i l ih => exact (h i (List.mem_cons_self ..)).bind (ih fun j hj => h j (List.mem_cons_of_mem _ hj))
theorem run_pairs {P : Finset (Moulin.Engine.Party G)} {d : β} {p : Moulin.Engine.Party G → Moulin.Engine.Party G → Lay B N β}
    (step : ∀ a b s', a ∈ P → b ∈ P → a < b → Even s s' → ∃ x s'', Run O S K f k (p a b) s' x s'' ∧ Even s' s'') :
    ∃ v s', Run O S K f k (pairs P d p) s v s' ∧ Even s s' := by
  obtain ⟨v, s', r, l, -⟩ := run_even (O := O) (S := S) (K := K) (f := f) (k := k) (s := s) (P := fun _ _ => True) (p := fun a => Moulin.Engine.family fun b =>
      if a < b ∧ a ∈ P \ G.C ∧ b ∈ P \ G.C then p a b else pure d) fun a s₁ h₁ => by
    obtain ⟨v, s₂, r, l, -⟩ := run_even (O := O) (S := S) (K := K) (f := f) (k := k) (s := s₁) (P := fun _ _ => True) (p := fun b =>
        if a < b ∧ a ∈ P \ G.C ∧ b ∈ P \ G.C then p a b else pure d) fun b s₂ h₂ => by
      split
      · next h =>
        obtain ⟨x, s₃, r, l⟩ := step a b s₂ (mem_sdiff.1 h.2.1).1 (mem_sdiff.1 h.2.2).1 h.1 (.trans _ _ _ h₁ h₂)
        exact ⟨x, s₃, r, l, trivial⟩
      · exact ⟨_, _, .pure _, .refl _, trivial⟩
    exact ⟨v, s₂, r, l, trivial⟩
  exact ⟨v, s', r, l⟩
variable {a : Aim G T} {x : B.Q} {e : Given G} {u : Notes N T} {rid : T.Sid} {m m' : B.μ} {z z' : Λ.σ} {v : Vault G T} {r : B.R x}
  {done : Done T}
def Echoes (f : Prf G T) (a : Aim G T) (κ : Moulin.Engine.Party G → Block) (rid : T.Sid) (σ : T.D → Moulin.Engine.Party G → Moulin.Engine.Party G → Moulin.Engine.Dealt) (done : Done T)
    (y : Shown G) : Prop := ∀ n d x, done = .echo n d x →
  (∀ i ∈ (testers a.task n).erase a.seat, y.tags i = f (κ i) (.echo ⟨n, a.seat, i, d, x⟩)) ∧
  ∀ i ∈ (a.task.new \ G.C).erase a.seat, n = .inl .one → a.seat ∈ a.task.old → y.seals i = σ d a.seat i + f (κ i) (.encryption rid a.seat i)
theorem run_adds {κ} (hr : u.rid a.run = some rid) (hd : done = .nothing ∨ ∃ n d y, done = .echo n d y)
    (h : Holds u s.2.2 rid a.seat (· ∈ (a.task.old ∪ a.task.new).erase a.seat) κ) :
    ∃ y s', Run O S K f k (adds K true (k.table · |>.1) x a e u r done) s (some (r, y), u) s' ∧
      Even s s' ∧ Echoes f a κ rid (S.sealed s.2.1) done y := by
  rcases hd with rfl | ⟨n, d, y, rfl⟩ <;> simp only [adds, hr]
  · exact ⟨_, s, .pure _, .refl _, nofun⟩
  have sub := ((seats_hold G a.task).2.2.1 n).2
  obtain ⟨tags, s₁, r₁, l₁, q₁⟩ := run_even (O := O) (S := S) (K := K) (f := f) (k := k) (s := s)
      (P := fun i b => i ∈ (testers a.task n).erase a.seat → b = f (κ i) (.echo ⟨n, a.seat, i, d, y⟩))
      (p := fun i => if i ∈ (testers a.task n).erase a.seat then
        svc (.eval (u.key (.inl rid) a.seat i) (.echo ⟨n, a.seat, i, d, y⟩)) else pure 0) fun i s₁ h₁ => by
    split
    · next hi =>
      obtain ⟨b, s₂, r, l, q⟩ := run_eval (O := O) (S := S) (K := K) (f := f) (k := k) (u.key (.inl rid) a.seat i) (.echo ⟨n, a.seat, i, d, y⟩) s₁
      exact ⟨b, s₂, r, l, fun _ => q _ ((h₁.key _).trans (h i (erase_subset_erase _ sub hi)).2)⟩
    · next hi => exact ⟨_, _, .pure _, .refl _, fun h => absurd h hi⟩
  obtain ⟨seals, s₂, r₂, l₂, q₂⟩ := run_even (O := O) (S := S) (K := K) (f := f) (k := k) (s := s₁) (P := fun i b =>
      n = .inl .one ∧ a.seat ∈ a.task.old ∧ i ∈ (a.task.new \ G.C).erase a.seat →
      b = S.sealed s.2.1 d a.seat i + f (κ i) (.encryption rid a.seat i)) (p := fun i =>
      if n = .inl .one ∧ a.seat ∈ a.task.old ∧ i ∈ (a.task.new \ G.C).erase a.seat then do
        pure ((← Coin.call (Low.sealed d a.seat i)) + (← svc (.eval (u.key (.inl rid) a.seat i) (.encryption rid a.seat i))))
      else pure 0) fun i s₂ h₂ => by
    split
    · next hi =>
      obtain ⟨b, s₃, r, l, q⟩ := run_eval (O := O) (S := S) (K := K) (f := f) (k := k) (u.key (.inl rid) a.seat i) (.encryption rid a.seat i) s₂
      refine ⟨_, s₃, (run_sealed ..).bind (r.bind (.pure _)), l, fun _ => ?_⟩
      rw [q _ ((h₂.key _).trans ((l₁.key _).trans (h i (erase_subset_erase _ (sdiff_subset.trans subset_union_right) hi.2.2)).2)),
        h₂.2.2.2, l₁.2.2.2]
    · next hi => exact ⟨_, _, .pure _, .refl _, fun h => absurd h hi⟩
  refine ⟨_, s₂, r₁.bind (r₂.bind (.pure _)), .trans _ _ _ l₁ l₂, fun n' d' y' e => ?_⟩
  cases e
  exact ⟨q₁, fun i hi h1 h2 => q₂ i ⟨h1, h2, hi⟩⟩
theorem run_gated' {no} (hr : u.rid a.run = some rid) : ∃ π v', Run O S K f k (adds K true (k.table · |>.1) x a e u r (.gated no))
    (m, z, v) (some ((S.refit x a.task none π (r, z)).1, {}), u.keep (.inr no) fun i => if i ∈ a.task.new then u.rings (.inl rid, i) else none)
    (m, (S.refit x a.task none π (r, z)).2, v') ∧ v'.lost = v.lost ∧ v'.keys = v.keys := by
  simp only [adds, hr]
  obtain ⟨π, ⟨m₁, z₁, v₁⟩, r₁, l⟩ := run_pairs (O := O) (S := S) (K := K) (f := f) (k := k) (s := (m, z, v)) (P := a.task.old)
    (d := Classical.arbitrary _) (p := fun c b => do
      let u := u.keep (.inr no) fun i => if i ∈ a.task.new then u.rings (.inl rid, i) else none
      pure (← svc (.eval (u.key (.inl rid) c b) (.pad rid)), ← svc (.eval (u.key (.inl rid) c b) (.share rid)))) fun c b s₁ _ _ _ _ => by
    obtain ⟨_, s₂, r, l, -⟩ := run_eval (O := O) (S := S) (K := K) (f := f) (k := k) _ (.pad rid) s₁
    obtain ⟨_, s₃, r', l', -⟩ := run_eval (O := O) (S := S) (K := K) (f := f) (k := k) _ (.share rid) s₂
    exact ⟨_, s₃, r.bind (r'.bind (.pure _)), .trans _ _ _ l l'⟩
  obtain ⟨l₀, l₁, rfl, rfl⟩ := l
  exact ⟨π, v₁, r₁.bind (Run.map _ (Under.call (.ret _))), l₁, l₀⟩
variable (O) in
def Below (B : Net G T I R₀) (x : B.Q) (a : Aim G T) (m : B.μ) (z : Λ.σ) (r : B.R x) (done : Done T) (m' : B.μ) (z' : Λ.σ) : Prop :=
  Under O Λ.host (ofCoins (B.aim x m)) z (some a) z ∧ Under O Λ.host (ofCoins (B.go x 0 m)) z ((r, done), m') z'
variable (hb : Below O B x a m z r done m' z') (h1 : a.run < nb) (h2 : a.run ∉ u.out)
include hb
theorem run_go : Run O S K f k (Coin.call (Low.go x 0)) (m, z, v) (r, done) (m', z', v) := Under.call ((walk_inside hb.2).map _)
include h1 h2
theorem run_layer {y} (h : Run O S K f k (moves K true (k.pk ∘ N.host) (k.table · |>.1) x a e u) (m, z, v) y s') :
    Run O S K f k (layer K nb true (k.pk ∘ N.host) (k.table · |>.1) (.go x e) u) (m, z, v) y s' := by
  refine Run.bind (a := some a) (Under.call ((walk_inside hb.1).map _)) ?_
  dsimp only
  rwa [if_neg (not_or.2 ⟨h1.not_ge, h2⟩)]
theorem starts' (hC : Disjoint (a.task.old ∪ a.task.new) G.C) (hs : a.step = .start) (hd : done = .started) (hr : B.record a.task = none)
    (h : ∀ i, Keyed a.task a.seat i → K.key (k.pk (N.host i)) ∧ (u.slot a.seat i).isSome) :
    ∃ y u', Run O S K f k (layer K nb true (k.pk ∘ N.host) (k.table · |>.1) (.go x e) u) (m, z, v) (some (r, y), u') (m', z', v) ∧
      u'.rings = u.rings ∧ u'.rid = u.rid ∧ u'.out = u.out ∧ (∀ c', c' ≠ a.run → u'.own c' = u.own c') ∧
      (∀ j' i, j' ≠ a.seat ∨ ¬ Keyed a.task a.seat i → u'.used j' i = u.used j' i) ∧
      ∀ i, Keyed a.task a.seat i → ∀ s ∈ u.slot a.seat i, u'.own a.run i = some (.inl s) ∧ y.ct i = (k.table s).1 := by
  have nc (i) (hi : Keyed a.task a.seat i) : i ∉ G.C := disjoint_left.1 hC hi.2.1
  let own (i : Moulin.Engine.Party G) : Option (Slot N ⊕ Bytes × Block) := if ¬ Keyed a.task a.seat i then none else
    if i ∈ G.C then some (.inr (K.enc (e.pk i) (e.seed i))) else (u.slot a.seat i).map .inl
  refine ⟨{ ct := fun i => (own i).elim [] (·.elim (k.table · |>.1) (·.1)) }, { u with
    own := Function.update u.own a.run own
    used := fun j' i => u.used j' i + if j' = a.seat ∧ Keyed a.task a.seat i then 1 else 0 }, run_layer hb h1 h2 ?_, rfl, rfl, rfl,
    fun c' ne => Function.update_of_ne ne _ _, fun j i ne => by rcases ne with ne | ne <;> simp [ne], fun i hi z hz => ?_⟩
  · simp only [moves, hs]
    rw [if_pos ⟨fun i hi => (if_neg (nc i hi)).mpr (h i hi), by simp [hr]⟩]
    refine (run_go hb).bind ?_
    simp only [adds, hd]
    exact .pure _
  · simp [own, hi, nc i hi, (Option.mem_def.1 hz)]
theorem firsts' {label} {sl : Moulin.Engine.Party G → Slot N} (hs : a.step = .first rid label) (hd : ∃ n d y, done = .echo n d y)
    (hr : u.rings (.inl rid, a.seat) = none) (ho : ∀ i ∈ (a.task.old ∪ a.task.new).erase a.seat, u.own a.run i = some (.inl (sl i)))
    (hc : ∀ i, Keyed a.task a.seat i → K.ct (e.ct i)) : let κ i := paired K f k (sl i) label (e.ct i)
    ∃ y u' v', Run O S K f k (layer K nb true (k.pk ∘ N.host) (k.table · |>.1) (.go x e) u) (m, z, v) (some (r, y), u') (m', z', v') ∧
      v'.lost = v.lost ∧ v.keys <+: v'.keys ∧ Holds u' v' rid a.seat (· ∈ (a.task.old ∪ a.task.new).erase a.seat) κ ∧
      Echoes f a κ rid (S.sealed z') done y ∧ u'.rid = Function.update u.rid a.run rid ∧ u'.out = u.out ∧ u'.own = u.own ∧
      (∀ w, w ≠ (.inl rid, a.seat) → u'.rings w = u.rings w) ∧ u'.used = u.used ∧ (u'.rings (.inl rid, a.seat)).isSome := by
  intro κ
  obtain ⟨ring, s₁, r₁, l₁, q₁⟩ := run_family (O := O) (S := S) (K := K) (f := f) (k := k) (s := (m', z', v)) (Rel := Grown)
    (fun _ => ⟨List.prefix_rfl, rfl, rfl, rfl⟩)
    (fun _ _ _ a b => ⟨a.1.trans b.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩)
    (P := fun i b s => i ∈ (a.task.old ∪ a.task.new).erase a.seat → b < s.2.2.keys.length ∧ s.2.2.key b = .inl (κ i))
    (p := fun i => match u.own a.run i with
      | some (.inl s) => svc (.pair s label (e.ct i))
      | some (.inr own) => if h : i ∈ G.C then svc (.pairC a.seat ⟨i, h⟩ own label (e.ct i)) else pure 0
      | none => pure ((B.record a.task).elim 0 fun no => u.key (.inr no) a.seat i))
    (fun i b s s' h l hi => by
      obtain ⟨t, e⟩ := l.1
      refine ⟨(h hi).1.trans_le l.1.length_le, Eq.trans ?_ (h hi).2⟩
      simp only [Vault.key, ← e, List.getD_append _ _ _ _ (h hi).1])
    fun i s _ => by
      split
      · next y hy =>
        refine ⟨_, _, run_pair y label _, ⟨List.prefix_append _ _, rfl, rfl, rfl⟩, fun hi => ⟨by simp, ?_⟩⟩
        cases hy.symm.trans (ho i hi)
        simp [Vault.key, κ]
      · next y hy =>
        split
        · next hi => exact ⟨_, (s.1, s.2.1, _), Under.call (.ret _), ⟨List.prefix_append _ _, rfl, rfl, rfl⟩,
            fun h => by cases hy.symm.trans (ho i h)⟩
        · exact ⟨_, _, .pure _, ⟨List.prefix_rfl, rfl, rfl, rfl⟩, fun h => by cases hy.symm.trans (ho i h)⟩
      · next hy => exact ⟨_, _, .pure _, ⟨List.prefix_rfl, rfl, rfl, rfl⟩, fun h => by cases hy.symm.trans (ho i h)⟩
  let u₁ : Notes N T := { u.keep (.inl rid) (Function.update (fun _ => none) a.seat ring) with
    rid := Function.update u.rid a.run rid }
  have key (i) : u₁.key (.inl rid) a.seat i = ring i := by simp [u₁, Notes.key, Notes.keep, hr]
  have held : Holds u₁ s₁.2.2 rid a.seat (· ∈ (a.task.old ∪ a.task.new).erase a.seat) κ := fun i hi => key i ▸ q₁ i hi
  obtain ⟨y, ⟨m₂, z₂, v'⟩, r₂, l₂, q₂⟩ := run_adds (O := O) (S := S) (K := K) (f := f) (k := k) (x := x) (e := e) (r := r)
    (u := u₁) (Function.update_self ..) (.inr hd) held
  obtain rfl : m₂ = m' := l₂.2.2.1.trans l₁.2.2.1
  obtain rfl : z₂ = z' := l₂.2.2.2.trans l₁.2.2.2
  refine ⟨y, u₁, v', run_layer hb h1 h2 ?_, l₂.2.1.trans l₁.2.1, l₂.1 ▸ l₁.1,
    fun i hi => ⟨l₂.1 ▸ (held i hi).1, (l₂.key _).trans (held i hi).2⟩, (show s₁.2.1 = z₂ from l₁.2.2.2) ▸ q₂, rfl, rfl, rfl, fun w hw => ?_, rfl,
    by simp [u₁, Notes.keep, hr]⟩
  · simp only [moves, hs]
    rw [if_neg (not_not.2 hc)]
    refine (run_go hb).bind ?_
    dsimp only
    rw [if_neg (by obtain ⟨_, _, _, rfl⟩ := hd; simp)]
    exact r₁.bind r₂
  · obtain ⟨w, b⟩ := w
    by_cases e : w = .inl rid
    · subst e
      have : b ≠ a.seat := fun e => hw (e ▸ rfl)
      simp [u₁, Notes.keep, Function.update_of_ne this]
    · simp [u₁, Notes.keep, e]
theorem tested {κ : Moulin.Engine.Party G → Moulin.Engine.Party G → Block} (hC : Disjoint (a.task.old ∪ a.task.new) G.C) (hr : u.rid a.run = some rid) (sym : ∀ b ∈ a.task.old ∪ a.task.new,
      ∀ c ∈ a.task.old ∪ a.task.new, b ≠ c → κ b c = κ c b)
    (h : ∀ b ∈ a.task.old ∪ a.task.new, Holds u v rid b (· ∈ (a.task.old ∪ a.task.new).erase b) (κ b)) (hj : a.seat ∈ a.task.old ∪ a.task.new)
    (hs : a.step = .other ∨ ∃ n d y, a.step = .test n d y ∧ (∀ i ∈ (senders a.task n).erase a.seat,
        e.tags i = f (κ i a.seat) (.echo ⟨n, i, a.seat, d, y i⟩) ∧ S.logged (m, z) i n d (y i)) ∧
      (n = .inl .one → ∀ i ∈ a.task.old.erase a.seat, e.seals i = S.sealed z d i a.seat + f (κ i a.seat) (.encryption rid i a.seat)))
    {P : Option (B.R x × Shown G) × Notes N T → St B Λ → Prop}
    (fin : ∀ v₁, Even (m, z, v) (m, z, v₁) → ∃ y s', Run O S K f k (adds K true (k.table · |>.1) x a e u r done) (m', z', v₁) y s' ∧ P y s') :
    ∃ y s', Run O S K f k (layer K nb true (k.pk ∘ N.host) (k.table · |>.1) (.go x e) u) (m, z, v) y s' ∧ P y s' := by
  rcases hs with hs | ⟨n, d, y, hs, ht, hz⟩
  · obtain ⟨y, s', r, q⟩ := fin v (.refl _)
    refine ⟨y, s', run_layer hb h1 h2 ?_, q⟩
    simp only [moves, hs]
    exact (run_go hb).bind r
  have sub := ((seats_hold G a.task).2.2.1 n).1
  obtain ⟨_, s₁, r₁, l₁, -⟩ := run_even (O := O) (S := S) (K := K) (f := f) (k := k) (s := (m, z, v)) (P := fun _ _ => True) (p := fun i =>
      if i ∈ (senders a.task n).erase a.seat \ G.C then do
        if ¬ (← Coin.call (Low.logged i n d (y i))) then svc .lose else pure () else pure ()) fun i s l => by
    split
    · next hi =>
      exact ⟨_, s, (run_logged (by rw [l.2.2.1, l.2.2.2]; exact (ht i (mem_sdiff.1 hi).1).2)).bind (.pure _), .refl _, trivial⟩
    · exact ⟨_, s, .pure _, .refl _, trivial⟩
  obtain ⟨π, s₂, r₂, l₂⟩ := run_pairs (O := O) (S := S) (K := K) (f := f) (k := k) (s := s₁) (P := a.task.old ∪ a.task.new) (d := ())
      (p := fun c b => svc (.agree (u.key (.inl rid) c b) (u.key (.inl rid) b c))) fun c b s ha hb lt l => by
    have l' := Even.trans _ _ _ l₁ l
    obtain ⟨s', r, l''⟩ := run_agree (O := O) (S := S) (K := K) (f := f) (k := k) (s := s) ((l'.key _).trans
      ((h c ha b (mem_erase.2 ⟨lt.ne', hb⟩)).2.trans (((l'.key _).trans (h b hb c (mem_erase.2 ⟨lt.ne, ha⟩)).2).trans
        (congrArg _ (sym b hb c ha lt.ne'))).symm))
    exact ⟨_, s', r, l''⟩
  have rest (s : St B Λ) (l : Even (m, z, v) s) := run_even (O := O) (S := S) (K := K) (f := f) (k := k) (s := s) (P := fun _ b => b = 0)
      (p := fun i => if n = .inl .one ∧ a.seat ∈ a.task.new ∧ i ∈ (a.task.old \ G.C).erase a.seat then do
        pure (e.seals i - (← svc (.eval (u.key (.inl rid) a.seat i) (.encryption rid i a.seat))) -
          (← Coin.call (Low.sealed d i a.seat))) else pure (e.opened n a.task a.seat i)) fun i s' l' => by
    split
    · next hi =>
      have hi' : i ∈ a.task.old.erase a.seat := erase_subset_erase _ sdiff_subset hi.2.2
      have hi'' := erase_subset_erase _ (subset_union_left (s₂ := a.task.new)) hi'
      obtain ⟨b, s₃, r, l₃, q⟩ := run_eval (O := O) (S := S) (K := K) (f := f) (k := k) (u.key (.inl rid) a.seat i) (.encryption rid i a.seat) s'
      refine ⟨_, s₃, r.bind ((run_sealed ..).bind (.pure _)), l₃, ?_⟩
      rw [q _ ((l'.key _).trans ((l.key _).trans (h _ hj i hi'').2)), hz hi.1 i hi', l₃.2.2.2, l'.2.2.2, l.2.2.2,
        sym i (mem_of_mem_erase hi'') _ hj (ne_of_mem_erase hi'')]
      exact (congrArg (· - _) (add_sub_cancel_right _ _)).trans (sub_self _)
    · exact ⟨_, _, .pure _, .refl _, if_neg fun h =>
        disjoint_left.1 hC (mem_union_left _ (mem_inter.1 h.2.2).1) (mem_inter.1 h.2.2).2⟩
  have all := run_allM (O := O) (S := S) (K := K) (f := f) (k := k) (s := (m, z, v)) (l := ((senders a.task n).erase a.seat).sort (· ≤ ·))
    (p := fun i => svc (.test (u.key (.inl rid) a.seat i) ⟨n, i, a.seat, d, y i⟩ (e.tags i))) fun i hi => by
      have hi := (mem_sort _).1 hi
      have hi' := erase_subset_erase _ sub hi
      rw [(ht i hi).1, sym i (mem_of_mem_erase hi') _ hj (ne_of_mem_erase hi')]
      exact run_test (h _ hj i hi').2 _
  by_cases g : n = .inl .final
  · obtain ⟨w, ⟨m₃, z₃, v₃⟩, r₃, l₃, q₃⟩ := rest s₂ (.trans _ _ _ l₁ l₂)
    have l := Even.trans _ _ _ (.trans _ _ _ l₁ l₂) l₃
    obtain ⟨rfl, rfl⟩ : m₃ = m ∧ z₃ = z := l.2.2
    obtain ⟨y, s', r, q⟩ := fin v₃ l
    refine ⟨y, s', run_layer hb h1 h2 ?_, q⟩
    simp only [moves, hs, hr]
    refine all.bind ?_
    simp only [not_true, if_false, if_true, if_pos g]
    refine r₁.bind (r₂.bind (r₃.bind ?_))
    rw [sum_eq_zero fun i _ => q₃ i]
    exact (run_go hb).bind r
  · obtain ⟨w, ⟨m₃, z₃, v₃⟩, r₃, l₃, q₃⟩ := rest s₁ l₁
    have l := Even.trans _ _ _ l₁ l₃
    obtain ⟨rfl, rfl⟩ : m₃ = m ∧ z₃ = z := l.2.2
    obtain ⟨y, s', r, q⟩ := fin v₃ l
    refine ⟨y, s', run_layer hb h1 h2 ?_, q⟩
    simp only [moves, hs, hr]
    refine all.bind ?_
    simp only [not_true, if_false, if_true, if_neg g]
    refine r₁.bind (r₃.bind ?_)
    rw [sum_eq_zero fun i _ => q₃ i]
    exact (run_go hb).bind r
theorem passes {κ : Moulin.Engine.Party G → Moulin.Engine.Party G → Block} (hC : Disjoint (a.task.old ∪ a.task.new) G.C) (hr : u.rid a.run = some rid)
    (sym : ∀ b ∈ a.task.old ∪ a.task.new, ∀ c ∈ a.task.old ∪ a.task.new, b ≠ c → κ b c = κ c b)
    (h : ∀ b ∈ a.task.old ∪ a.task.new, Holds u v rid b (· ∈ (a.task.old ∪ a.task.new).erase b) (κ b)) (hj : a.seat ∈ a.task.old ∪ a.task.new)
    (hs : a.step = .other ∨ ∃ n d y, a.step = .test n d y ∧ (∀ i ∈ (senders a.task n).erase a.seat,
        e.tags i = f (κ i a.seat) (.echo ⟨n, i, a.seat, d, y i⟩) ∧ S.logged (m, z) i n d (y i)) ∧
      (n = .inl .one → ∀ i ∈ a.task.old.erase a.seat, e.seals i = S.sealed z d i a.seat + f (κ i a.seat) (.encryption rid i a.seat)))
    (hd : done = .nothing ∨ ∃ n d y, done = .echo n d y) :
    ∃ y v', Run O S K f k (layer K nb true (k.pk ∘ N.host) (k.table · |>.1) (.go x e) u) (m, z, v) (some (r, y), u) (m', z', v') ∧
      v'.keys = v.keys ∧ v'.lost = v.lost ∧ Echoes f a (κ a.seat) rid (S.sealed z') done y := by
  obtain ⟨_, ⟨m₁, z₁, v'⟩, p, y, rfl, rfl, rfl, q⟩ := tested hb h1 h2 hC hr sym h hj hs (P := fun o t => ∃ y, o = (some (r, y), u) ∧
      t.1 = m' ∧ t.2.1 = z' ∧ t.2.2.keys = v.keys ∧ t.2.2.lost = v.lost ∧ Echoes f a (κ a.seat) rid (S.sealed z') done y) fun v₁ l => by
    obtain ⟨y, t, p, l', q⟩ := run_adds (O := O) (S := S) (K := K) (f := f) (k := k) (s := (m', z', v₁)) (x := x) (e := e) (r := r) hr hd
      fun i hi => ⟨l.1 ▸ (h _ hj i hi).1, (l.key _).trans (h _ hj i hi).2⟩
    exact ⟨_, t, p, y, rfl, l'.2.2.1, l'.2.2.2, l'.1.trans l.1, l'.2.1.trans l.2.1, q⟩
  exact ⟨y, v', p, q⟩
theorem gated' {κ : Moulin.Engine.Party G → Moulin.Engine.Party G → Block} {no} (hC : Disjoint (a.task.old ∪ a.task.new) G.C) (hr : u.rid a.run = some rid)
    (sym : ∀ b ∈ a.task.old ∪ a.task.new, ∀ c ∈ a.task.old ∪ a.task.new, b ≠ c → κ b c = κ c b)
    (h : ∀ b ∈ a.task.old ∪ a.task.new, Holds u v rid b (· ∈ (a.task.old ∪ a.task.new).erase b) (κ b)) (hj : a.seat ∈ a.task.old ∪ a.task.new)
    (hs : a.step = .other ∨ ∃ n d y, a.step = .test n d y ∧ (∀ i ∈ (senders a.task n).erase a.seat,
        e.tags i = f (κ i a.seat) (.echo ⟨n, i, a.seat, d, y i⟩) ∧ S.logged (m, z) i n d (y i)) ∧
      (n = .inl .one → ∀ i ∈ a.task.old.erase a.seat, e.seals i = S.sealed z d i a.seat + f (κ i a.seat) (.encryption rid i a.seat)))
    (hd : done = .gated no) : ∃ π v', Run O S K f k (layer K nb true (k.pk ∘ N.host) (k.table · |>.1) (.go x e) u) (m, z, v)
      (some ((S.refit x a.task none π (r, z')).1, {}), u.keep (.inr no) fun i => if i ∈ a.task.new then u.rings (.inl rid, i) else none)
      (m', (S.refit x a.task none π (r, z')).2, v') ∧ v'.lost = v.lost ∧ v'.keys = v.keys := by
  obtain ⟨_, _, p, π, v', rfl, rfl, q⟩ := tested hb h1 h2 hC hr sym h hj hs (P := fun o t => ∃ π v',
      o = (some ((S.refit x a.task none π (r, z')).1, {}), u.keep (.inr no) fun i => if i ∈ a.task.new then u.rings (.inl rid, i) else none) ∧
      t = (m', (S.refit x a.task none π (r, z')).2, v') ∧ v'.lost = v.lost ∧ v'.keys = v.keys) fun v₁ l => by
    obtain ⟨π, v', p, q, q'⟩ := run_gated' (O := O) (S := S) (K := K) (f := f) (k := k) (x := x) (e := e) (r := r) (m := m') (z := z')
      (v := v₁) (no := no) hr
    exact ⟨_, _, hd ▸ p, π, v', rfl, rfl, q.trans l.2.1, q'.trans l.1⟩
  exact ⟨π, v', p, q⟩
end MoulinUnaided.Whole.Pairwise.Path
