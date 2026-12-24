import MoulinUnaided.Proof.Signer.E.LinkWitWalk
import MoulinUnaided.Proof.Whole.Channels.LateWitEasy
import MoulinUnaided.Proof.Whole.Channels.LateWitMore
import MoulinUnaided.Whole.Pairwise.Hosts
open Common Common.Coin
noncomputable section
open Classical Finset
namespace MoulinUnaided.Whole.Pairwise.OnHosts.Path
open MoulinUnaided.Engine.Witness.Walk
open Common (ofCoins Two)
open Common (Layer Nothing)
variable {G : Moulin.Engine.Setup} {T : Kinds} {I Q₀ α β γ ι : Type} {R₀ : Q₀ → Type} {B : Net G T I R₀} {N : Hosts G}
  {Λ : Layer I R₀ α (Public N) Nothing Bool}
  {O : (y : Empty ⊕ Λ.Z) → Two Nothing Λ.V y} {S : Sight B Λ.σ} {K : Kem} {nb : ℕ} {f : Prf G T} {k : Drawn N}

abbrev St (T : Kinds) (B : Net G T I R₀) (Λ : Layer I R₀ α (Public N) Nothing Bool) := B.μ × Λ.σ × Vault N T
def _root_.MoulinUnaided.Whole.Pairwise.OnHosts.Vault.mark (v : Vault N T) := (v.lost, v.host)
def Holds (u : Notes N T) (v : Vault N T) (rid : T.Sid) (j : Moulin.Engine.Party G) (p : Moulin.Engine.Party G → Prop) (κ : Moulin.Engine.Party G → Block) : Prop :=
  ∀ i, p i → u.key (.inl rid) j i < v.keys.length ∧ v.key (u.key (.inl rid) j i) = .inl (κ i)
variable (O T) in
def high : (y : Empty ⊕ Λ.Z ⊕ Ora N T) → Two Nothing (Two Λ.V Ora.Reply) y
  | .inl e => e.elim | .inr (.inl z) => O (.inr z) | .inr (.inr _) => Classical.arbitrary _
theorem walk_inside {p : Common.Prog (Empty ⊕ Λ.Z) (Two Nothing Λ.V) β} {a} (h : Walk O p a) :
    Walk (high T O) (inside Λ p) a :=
  Walk.via (O := fun z => O (.inr z)) (fun z => Walk.call (O := high T O) (.inr (.inl z)))
    (Walk.via (fun | .inl e => e.elim | .inr z => Walk.call (O := fun z => O (.inr z)) z) h)
variable (K f k) in
def ora : (y : Ora N T) → Above Λ T Nothing y.Reply
  | .dec a y => pure (K.dec (k.sk a) y) | .table s x => pure (f (k.table s).2 x) | .named _ x => pure (f 0 x)
variable (S K f k) in
def server : (y : Low B N) → St T B Λ → Above Λ T Nothing (y.Reply × St T B Λ)
  | .aim x, (m, z, v) => (fun r => (r.1, m, r.2, v)) <$> inside Λ ((ofCoins (B.aim x m)).serve Λ.host z)
  | .go x w, (m, z, v) => (fun r => (r.1.1, r.1.2, r.2, v)) <$> inside Λ ((ofCoins (B.go x w m)).serve Λ.host z)
  | .ora x, (m, z, v) => (fun r => (r.1, m, r.2, v)) <$> inside Λ (Λ.host x z)
  | .logged i n d x, (m, z, v) => pure (decide (S.logged (m, z) i n d x), m, z, v)
  | .sealed d i j, (m, z, v) => pure (S.sealed z d i j, m, z, v)
  | .refit x t n π r, (m, z, v) => let y := S.refit x t n π (r, z); pure (y.1, m, y.2, v)
  | .svc y, (m, z, v) => (fun r => (r.1, m, z, r.2)) <$> (ofCoins (vault f 0 (k.table · |>.1) y v)).via (ora K f k)
variable (O S K f k) in
def Run (p : Lay B N β) (s : St T B Λ) (a : β) (s' : St T B Λ) : Prop := Under (high T O) (server S K f k) (ofCoins p) s a s'
variable {s s' s'' : St T B Λ}
theorem walk_keyed {F : Public N → Prf G T} {x u y u'} (h : Run O S K (F k.pk) k (layer K nb true k.pk (k.table · |>.1) x u) s (y, u') s') :
    Walk (high T O) ((keyed N K nb F Λ S).host x (k, u, s)) (y, k, u', s') := by
  have e : (keyed N K nb F Λ S).host x (k, u, s) = (fun r : (x.Reply × Notes N T) × St T B Λ => (r.1.1, k, r.1.2, r.2)) <$>
      (ofCoins (layer K nb true k.pk (k.table · |>.1) x u)).serve (server S K (F k.pk) k) s :=
    congrArg (fun g => _ <$> Common.Prog.serve g _ s) (funext fun y => funext fun ⟨m, z, v⟩ => by
      cases y <;> first | rfl | (refine congrArg (fun o => _ <$> Prog.via o _) (funext fun o => ?_); cases o <;> rfl))
  exact e ▸ Walk.map _ h
theorem Run.bind {p : Lay B N β} {g : β → Lay B N γ} {a b} (h : Run O S K f k p s a s') (h' : Run O S K f k (g a) s' b s'') :
    Run O S K f k (p >>= g) s b s'' := Under.cbind h h'
theorem Run.pure (a : β) : Run O S K f k (Pure.pure a : Lay B N β) s a s := Under.pure a
theorem Run.map {p : Lay B N β} {a} (g : β → γ) (h : Run O S K f k p s a s') : Run O S K f k (g <$> p) s (g a) s' := h.bind (.pure _)
def Even (s s' : St T B Λ) : Prop := s'.2.2.keys = s.2.2.keys ∧ s'.2.2.mark = s.2.2.mark ∧ s'.1 = s.1 ∧ s'.2.1 = s.2.1
def Grown (s s' : St T B Λ) : Prop := s.2.2.keys <+: s'.2.2.keys ∧ s'.2.2.mark = s.2.2.mark ∧ s'.1 = s.1 ∧ s'.2.1 = s.2.1
theorem run_each {Rel : St T B Λ → St T B Λ → Prop} (refl : ∀ s, Rel s s) (trans : ∀ s s' s'', Rel s s' → Rel s' s'' → Rel s s'')
    {n : ℕ} {p : Fin n → Lay B N β} {P : Fin n → β → St T B Λ → Prop} (mono : ∀ i a s s', P i a s → Rel s s' → P i a s') {s₀}
    (step : ∀ i s, Rel s₀ s → ∃ a s', Run O S K f k (p i) s a s' ∧ Rel s s' ∧ P i a s') (h : Rel s₀ s) :
    ∃ v s', Run O S K f k (each n p) s v s' ∧ Rel s s' ∧ ∀ i, P i (v i) s' := by
  induction n generalizing s with
  | zero => exact ⟨_, s, .pure _, refl s, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨a, s₁, r, l, q⟩ := step 0 s h
    obtain ⟨v, s₂, r', l', q'⟩ := ih (p := fun i => p i.succ) (P := fun i => P i.succ) (fun i => mono _) (fun i => step _) (trans _ _ _ h l)
    exact ⟨_, s₂, r.bind (r'.bind (.pure _)), trans _ _ _ l l', Fin.cases (mono _ _ _ _ q l') q'⟩
theorem run_family [Fintype ι] {Rel : St T B Λ → St T B Λ → Prop} (refl : ∀ s, Rel s s)
    (trans : ∀ s s' s'', Rel s s' → Rel s' s'' → Rel s s'') {p : ι → Lay B N β} {P : ι → β → St T B Λ → Prop}
    (mono : ∀ i a s s', P i a s → Rel s s' → P i a s') (step : ∀ i s', Rel s s' → ∃ a s'', Run O S K f k (p i) s' a s'' ∧ Rel s' s'' ∧ P i a s'') :
    ∃ v s', Run O S K f k (Moulin.Engine.family p) s v s' ∧ Rel s s' ∧ ∀ i, P i (v i) s' := by
  obtain ⟨v, s', r, l, q⟩ := run_each refl trans (P := fun i => P ((Fintype.equivFin ι).symm i)) (fun i => mono _) (fun i => step _) (refl s)
  exact ⟨_, s', r.map _, l, fun i => by simpa using q (Fintype.equivFin ι i)⟩
theorem Even.refl (s : St T B Λ) : Even s s := ⟨rfl, rfl, rfl, rfl⟩
theorem Even.trans (s s' s'' : St T B Λ) (h : Even s s') (h' : Even s' s'') : Even s s'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩
theorem Even.key (h : Even s s') (n : ℕ) : s'.2.2.key n = s.2.2.key n := by rw [Vault.key, h.1, Vault.key]
theorem run_even [Fintype ι] {p : ι → Lay B N β} {P : ι → β → Prop}
    (step : ∀ i s', Even s s' → ∃ a s'', Run O S K f k (p i) s' a s'' ∧ Even s' s'' ∧ P i a) :
    ∃ v s', Run O S K f k (Moulin.Engine.family p) s v s' ∧ Even s s' ∧ ∀ i, P i (v i) :=
  run_family .refl .trans (P := fun i a _ => P i a) (fun _ _ _ _ h _ => h) step
theorem run_eval (h : ℕ) (x : Input G T) (s : St T B Λ) :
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
  ⟨(s.1, s.2.1, (s.2.2.flag (s.2.2.key h ≠ s.2.2.key h')).2), Under.call (.ret _), rfl, by simp [Vault.flag, Vault.mark, e], rfl, rfl⟩
theorem run_pair (z : Use N) (label ct) {b} (hb : s.2.2.host z.sender = some b) (hz : s.2.2.host z.receiver = some z.slot.1) :
    Run O S K f k (svc (.pair z label ct)) s s.2.2.keys.length (s.1, s.2.1, { s.2.2 with
      keys := s.2.2.keys ++ [(false, .inl (keyAt K f (k.sk b) z.sender z.receiver (k.table z.slot) label ct))] }) := by
  refine Under.call ?_
  simp only [server, vault, opened, hb, hz, ne_eq, not_true, if_false, if_neg (by decide : ¬ 2 ≤ 0),
    dif_neg fun h : 1 ≤ 0 ∧ _ => absurd h.1 (by decide)]
  exact .ret _
theorem run_pairC {j} (i : G.C) (own label ct) {b} (hb : s.2.2.host j = some b) :
    Run O S K f k (svc (.pairC j i own label ct)) s s.2.2.keys.length (s.1, s.2.1, { s.2.2 with
      keys := s.2.2.keys ++ [(true, .inl (keyAt K f (k.sk b) j i own label ct))] }) := by
  refine Under.call ?_
  simp only [server, vault, opened, hb, dif_neg fun h : 1 ≤ 0 ∧ _ => absurd h.1 (by decide)]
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
variable {a : Aim G T} {x : B.Q} {e : Given G} {u : Notes N T} {rid : T.Sid} {m m' : B.μ} {z z' : Λ.σ} {v : Vault N T} {r : B.R x}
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
    (m, (S.refit x a.task none π (r, z)).2, v') ∧ v'.mark = v.mark ∧ v'.keys = v.keys := by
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
theorem run_gated {no} (hr : u.rid a.run = some rid) : ∃ π u' v', Run O S K f k (adds K true (k.table · |>.1) x a e u r (.gated no))
    (m, z, v) (some ((S.refit x a.task none π (r, z)).1, {}), u') (m, (S.refit x a.task none π (r, z)).2, v') ∧ v'.mark = v.mark :=
  let ⟨π, v', p, q, _⟩ := run_gated' hr
  ⟨π, _, v', p, q⟩
end MoulinUnaided.Whole.Pairwise.OnHosts.Path
