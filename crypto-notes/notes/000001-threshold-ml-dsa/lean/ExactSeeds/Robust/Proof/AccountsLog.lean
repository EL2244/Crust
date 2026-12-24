import ExactSeeds.Robust.Proof.AccountsSides
import ExactSeeds.Robust.Proof.AccountsViews
import ExactSeeds.Robust.Proof.AccountsRows
import ExactSeeds.Robust.Proof.AccountsAffine
/-! In the game with simulated accounts a foul needs two summaries with one digest. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Acc
open Classical Finset Function Common Engine Setup
open RobustTools (Quad Claim Checks Accounting Veiling Affine Lies veil)
open Shares (Rg Place Wire)

variable {X : Setup} {μ : X.G.Streams} {m m' : X.Mem} {st st' : X.St} {tl : Tl X} {L : X.G.accounts.Log} {T T' : X.Tb}
  {j l : X.G.H} {g sm : X.G.Dg} {y : X.G.Summary} {items : X.G.Items ℕ}
/-- The table keeps its answers. -/
def Grows (T T' : X.Tb) : Prop := ∀ z v, T z = some v → T' z = some v
theorem Grows.trans {T'' : X.Tb} (a : Grows T T') (b : Grows T' T'') : Grows T T'' := fun z v e => b z v (a z v e)
theorem Clash.mono (c : Clash T) (a : Grows T T') : Clash T' := let ⟨y, y', g, n, p, q⟩ := c; ⟨y, y', g, n, a _ _ p, a _ _ q⟩
theorem ro_grows {z r} (hr : r ∈ (ro X.G.uniform z T).support) : Grows T r.2 ∧ r.2 z = some r.1 := by
  obtain ⟨e, k⟩ := mem_ro _ hr
  refine ⟨fun z' v q => ?_, by rw [e, update_self]⟩
  rw [e]
  by_cases c : z' = z
  · subst c; rw [update_self, k v q]
  · rwa [update_of_ne c]
theorem law_grows {α : Type} (p : Prog X.G.Hash Hash.Ans α) (T : X.Tb) : ∀ r ∈ (lawWith (ro X.G.uniform) p T).support, Grows T r.2 :=
  lawWith_inv (h := ro X.G.uniform) (Inv := Grows T) (fun _ _ a _ hr => a.trans (ro_grows hr).1) p fun _ _ => id

section Update
variable {A B C : Type} {_ : DecidableEq A} {_ : DecidableEq B} {f : A → B → C} {i i' : A} {d d' : B} {v : C}
theorem upd_self : update f i (update (f i) d v) i d = v := by rw [update_self, update_self]
theorem upd_ne (c : ¬ (i' = i ∧ d' = d)) : update f i (update (f i) d v) i' d' = f i' d' := by
  by_cases e : i' = i
  · subst e; rw [update_self, update_of_ne fun a => c ⟨rfl, a⟩]
  · rw [update_of_ne e]
variable {H : Type} [Fintype H] {n : ℕ} {G : Accounting H n} {L : G.Log} {j j' l : H}
theorem proof_self {g S h t} : (noteProof L j g S h t).proved j g = some (S, h, t) := by simp only [noteProof, update_self]
theorem proof_ne {g g' S h t} (c : ¬ (j' = j ∧ g' = g)) : (noteProof L j g S h t).proved j' g' = L.proved j' g' := by
  simp only [noteProof, upd_ne c]
theorem answer_self {g y z} : (noteAnswer L j g l y z).first j g = some y := by simp only [noteAnswer, update_self]
theorem answer_ne {g g' y z} (c : ¬ (j' = j ∧ g' = g)) : (noteAnswer L j g l y z).first j' g' = L.first j' g' := by
  simp only [noteAnswer, upd_ne c]
end Update

variable (μ m st L T) in
/-- The log of accounts agrees with the memory and the table. -/
structure Logged : Prop where
  first : ∀ j sm Y, L.first j sm = some Y →
    ∃ y : X.G.Summary, y.j = j ∧ T (.summary y) = some sm ∧ m.known ≠ none ∧ Firm m y ∧ Y = points μ m st y sm
  signed : ∀ j sm, m.signed j sm → ∃ g S h t, L.proved j g = some (S, h, some t) ∧ T (.summary (summary j g S t)) = some sm ∧
    m.known ≠ none ∧ Firm m (summary j g S t) ∧
    ∀ w l c, Checks.delta S t c (Accounting.masked w j g S l (h l) c) = (summary j g S t).Δ c (held μ m st l, cellsOf μ m w l c)
  fresh : ∀ j g, m.proved j g = none → L.proved j g = none
  foul : L.foul → Clash T
theorem Logged.start : Logged μ (Mem.start _ _) (.start (Held.empty _)) .start fun _ => none :=
  ⟨fun _ _ _ e => (nomatch e), fun _ _ e => False.elim e, fun _ _ _ => rfl, fun e => False.elim e⟩
theorem Logged.mono (k : Logged μ m st L T) (a : Kept m st m' st') (p : m'.proved = m.proved) (s : m'.signed = m.signed) (b : Grows T T') :
    Logged μ m' st' L T' where
  first j sm Y e := let ⟨y, e₁, e₂, n, f, e₃⟩ := k.first j sm Y e
    ⟨y, e₁, b _ _ e₂, (a n).known, (a n).firm f, e₃.trans ((a n).points f).symm⟩
  signed j sm e := let ⟨g, S, h, t, e₁, e₂, n, f, e₃⟩ := k.signed j sm (s ▸ e)
    ⟨g, S, h, t, e₁, b _ _ e₂, (a n).known, (a n).firm f, fun w l c => by rw [e₃, (a n).cellsOf, f _ _ ((a n).match l)]⟩
  fresh j g e := k.fresh j g (p ▸ e)
  foul f := (k.foul f).mono b
theorem Logged.grow (k : Logged μ m st L T) (b : Grows T T') : Logged μ m st L T' :=
  k.mono (Level.kept ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl) rfl rfl b

/-! ## Accounts and answers keep the promises -/

theorem prove_fair (h : Good μ m st tl) (k : Logged μ m st L T) (t : m.trail j ≠ []) (has : ∀ c, ∀ y ∈ items c, m.Has X.t j c y)
    (cap : Capped (m.claim X.A X.t j items)) (n : m.proved j g = none) :
    ¬ L.Fouls (.prove j g (m.claim X.A X.t j items) (hands μ m st j g (m.claim X.A X.t j items))) := by
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ t
  rintro (c | c | c)
  · exact (h.trail j z hz).1 c
  · exact c (k.fresh j g n)
  · exact c ⟨cap.1, claim_straight (fun z hz => (h.trail j z hz).2.2.1) has, cap.2.1,
      claim_sound (fun z hz => (h.trail j z hz).2.2.2.2) has fun _ => rfl,
      fun c => ⟨cap.2.2 c, hands_fit c, claim_small fun _ => hands_small⟩⟩
theorem summary_firm (h : Good μ m st tl) (has : ∀ c, ∀ y ∈ items c, m.Has X.t j c y) (t) :
    Firm m (summary j g (m.claim X.A X.t j items) t) := fun _ _ k c _ =>
  (claim_agree (fun z hz => ⟨(h.trail j z hz).2.2.1, k.agree (h.trail j z hz).2.2.2.1⟩) has c _).delta t
theorem answer_fair (k : Logged μ m st L T) (o : l ∉ X.C) (a : m.Admits y) (e : T (.summary y) = some sm)
    (s : y.j ∈ X.C ∨ m.signed y.j sm) (n : ¬ Clash T) : ¬ L.Fouls (.answer y.j sm l (points μ m st y sm)) := by
  have one {y'} (e' : T (.summary y') = some sm) : y' = y := by_contra fun c => n ⟨y', y, sm, c, e', e⟩
  rintro (c | ⟨Y, c, c'⟩ | c)
  · exact o c
  · obtain ⟨y', -, e', -, -, rfl⟩ := k.first _ _ _ c
    exact c' (by rw [one e'])
  · split_ifs at c with p
    · obtain ⟨w, ⟨c, q⟩ | ⟨i, hi, q⟩⟩ := c
      exacts [q (points_lies a c), q (by rw [points_corrupt hi, points_corrupt hi])]
    · obtain ⟨g, S, h, t, e₁, e₂, -, -, e₃⟩ := k.signed _ _ (s.resolve_left p)
      exact c ⟨g, S, h, t, e₁, veiled μ m y.j sm, veiled_shares, fun w l c => by rw [e₃, one e₂]; rfl⟩
theorem Logged.proof (h : Good μ m st tl) (k : Logged μ m st L T) (t : m.trail j ≠ []) (has : ∀ c, ∀ y ∈ items c, m.Has X.t j c y)
    (cap : Capped (m.claim X.A X.t j items)) (n : m.proved j g = none) (v) :
    Logged μ { m with proved := update m.proved j (update (m.proved j) g (some v)) } st
      (noteProof L j g (m.claim X.A X.t j items) (hands μ m st j g (m.claim X.A X.t j items)) v) T where
  first := k.first
  signed i sm e := by
    obtain ⟨g', S, w, t, e₁, r⟩ := k.signed i sm e
    refine ⟨g', S, w, t, (proof_ne ?_).trans e₁, r⟩
    rintro ⟨rfl, rfl⟩
    rw [k.fresh _ _ n] at e₁
    cases e₁
  fresh i g' e := by
    by_cases c : i = j ∧ g' = g
    · obtain ⟨rfl, rfl⟩ := c
      cases upd_self.symm.trans e
    · exact (proof_ne c).trans (k.fresh i g' ((upd_ne c).symm.trans e))
  foul f := f.elim k.foul fun f => (prove_fair h k t has cap n f).elim
theorem Logged.sign (k : Logged μ m st L T) {S t} (p : L.proved j g = some (S, hands μ m st j g S, some t))
    (e : T (.summary (summary j g S t)) = some sm) (n : m.known ≠ none) (f : Firm m (summary j g S t)) :
    Logged μ { m with signed := update m.signed j (update (m.signed j) sm True) } st L T where
  first := k.first
  signed i d q := by
    by_cases c : i = j ∧ d = sm
    · obtain ⟨rfl, rfl⟩ := c
      exact ⟨g, S, _, t, p, e, n, f, fun w l c => by rw [masked_hands]; rfl⟩
    exact k.signed i d ((upd_ne c).mp q)
  fresh := k.fresh
  foul := k.foul
theorem Logged.answer (k : Logged μ m st L T) (n : m.known ≠ none) (o : l ∉ X.C) (a : m.Admits y) (e : T (.summary y) = some sm)
    (s : y.j ∈ X.C ∨ m.signed y.j sm) (v) : Logged μ m st (noteAnswer L y.j sm l (points μ m st y sm) v) T where
  first i d Y q := by
    by_cases c : i = y.j ∧ d = sm
    · obtain ⟨rfl, rfl⟩ := c
      exact ⟨y, rfl, e, n, firm_of_admits a, Option.some.inj (q.symm.trans answer_self)⟩
    exact k.first i d Y ((answer_ne c).symm.trans q)
  signed := k.signed
  fresh := k.fresh
  foul f := f.elim k.foul fun f => by_contra fun c => answer_fair k o a e s c f

/-! ## The game keeps the invariant -/

/-- All ends of a program under the simulation meet `P`. -/
def Meets {α : Type} (P : α × X.G.accounts.Log × X.Tb → Prop) (p : Prog (Both X) (Both.Ans X) α) (s : X.G.accounts.Log × X.Tb) : Prop :=
  ∀ r ∈ (lawWith (simHost X) p s).support, P r
section Meets
variable {α β : Type} {P : α × X.G.accounts.Log × X.Tb → Prop} {P' : β × X.G.accounts.Log × X.Tb → Prop} {s : X.G.accounts.Log × X.Tb}
theorem Meets.pure {a : α} (h : P (a, s)) : Meets P (pure a) s := fun _ hr => mem_lawWith_pure.1 hr ▸ h
theorem Meets.bind {p} {f : α → Prog (Both X) (Both.Ans X) β} (h : Meets P p s) (k : ∀ r, P r → Meets P' (f r.1) r.2) :
    Meets P' (p >>= f) s := fun r hr => let ⟨x, hx, e⟩ := mem_lawWith_seq.1 hr; k x (h x hx) r e
theorem Meets.of_map {γ : Type} {p} {d : PMF γ} {f} (e : lawWith (simHost X) p s = d.map f) (h : ∀ x ∈ d.support, P (f x)) : Meets P p s :=
  fun r hr => by
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (e ▸ hr)
    exact h x hx
theorem meets_out (z : X.G.Hash) : Meets (fun r => r.2.1 = L ∧ Grows T r.2.2 ∧ r.2.2 z = some r.1) (outCall z) (L, T) :=
  .of_map (sim_call z L T) fun _ hx => ⟨rfl, ro_grows hx⟩
theorem meets_still {p : Prog (Both X) (Both.Ans X) α} (hp : p.Calls Sum.isRight 0) : Meets (fun r => r.2.1 = L ∧ Grows T r.2.2) p (L, T) :=
  fun r hr => by
    obtain ⟨_, -, e⟩ := lawWith_inv_calls (h := simHost X) (Inv := fun n s => n = 0 ∧ s.1 = L ∧ Grows T s.2) (fun x s n c i y hy => by
      obtain ⟨rfl, rfl, i⟩ := i
      rcases x with z | x
      · have := meets_out (L := s.1) (T := s.2) z y (by rwa [outCall, lawWith_call])
        exact ⟨Nat.zero_sub _, this.1, i.trans this.2.1⟩
      · cases c) hp.law ⟨rfl, rfl, fun _ _ => id⟩ r hr
    exact e
end Meets
/-- An ask that is no account or answer does not read these two acts. -/
theorem front_plain {Q τ : Type} {R : Q → Type} (oracle : (z : X.G.Hash) → Prog Q R z.Ans) (side : X.G.Side X.ρ Q R τ) (p a) {x : X.In}
    (q : ¬ Special x) (s) :
    Engine.front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) oracle (fun y => pure (X.H y)) X.pk { side with proves := p, answers := a } x s =
      Engine.front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) oracle (fun y => pure (X.H y)) X.pk side x s := by
  rcases x with (y | z) | y
  · rfl
  · rfl
  cases y <;> first | exact (q trivial).elim | rfl
theorem holders_quiet (x : X.In) (s) : (Engine.front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) outCall (fun y => pure (X.H y)) X.pk
    (holders μ outCall) x s).Calls Sum.isRight 0 := by
  have out (z : X.G.Hash) : (outCall z).Calls Sum.isRight 0 := .call_zero rfl _
  exact (front_calls (side := holders μ outCall) (k := 0) (fun z => (out z).mono (Nat.zero_le _)) (fun _ _ => (quiet_memory ..).map) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => .ite (quiet_code (fun z => out (.tally z)) _).map trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => (quiet_code (fun z => out (.tally z)) _).map)
    (fun _ _ _ _ _ => .map (.ite (quiet_talk _ (fun _ _ _ => out _) (fun _ => .pure _ _) ..) trivial)) (fun _ _ _ _ _ => trivial) x s).mono
    (by simp)
variable (μ) in
/-- The invariant after an ask. -/
abbrev After {α : Type} (r : (α × X.Mem × X.St × Tl X) × X.G.accounts.Log × X.Tb) : Prop :=
  Good μ r.1.2.1 r.1.2.2.1 r.1.2.2.2 ∧ Logged μ r.1.2.1 r.1.2.2.1 r.2.1 r.2.2
theorem step (h : Good μ m st tl) (k : Logged μ m st L T) (x : X.In) : Meets (After μ) (actFront μ x (m, st, tl)) (L, T) := by
  by_cases q : Special x
  swap
  · rw [actFront, acting, front_plain _ _ _ _ q]
    intro r hr
    obtain ⟨a, b, c, d⟩ := lawWith_leaves (h.front q _ _) _ r hr
    obtain ⟨e, f⟩ := meets_still (holders_quiet x _) r hr
    exact ⟨a, e ▸ k.mono b c d f⟩
  rcases x with _ | x
  · exact q.elim
  cases x <;> try exact q.elim
  case account j items =>
    simp only [actFront, Engine.front]
    split_ifs with c
    swap
    · exact .pure ⟨h, k⟩
    refine (meets_out _).bind ?_
    rintro ⟨g, L, T₁⟩ ⟨rfl, a, -⟩
    replace k := k.grow a
    rcases n : m.proved j g with _ | t <;> simp only [n]
    swap
    · exact .pure ⟨h, k⟩
    refine Meets.bind (P := fun r => r.1.2 = (st, tl) ∧ r.2.1 = noteProof L j g _ (hands μ m st j g _) r.1.1 ∧ Grows T₁ r.2.2)
      (.of_map ((lawWith_map ..).trans ((congrArg _ (sim_prove ..)).trans (PMF.map_comp ..))) fun x hx => ⟨rfl, rfl, law_grows _ _ x hx⟩) ?_
    rintro ⟨⟨t, _⟩, L', T₂⟩ ⟨rfl, b, a⟩
    dsimp only at b a
    subst b
    have k' := (k.grow a).proof h c.1 c.2.1 c.2.2 n t
    rcases t with _ | t
    · exact .pure ⟨h.notes _ _, k'⟩
    refine (meets_out _).bind ?_
    rintro ⟨sm, _, T₃⟩ ⟨rfl, a, e⟩
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ c.1
    exact .pure ⟨h.notes _ _, (k'.grow a).sign proof_self e (h.trail j z hz).2.1 (summary_firm h c.2.1 t)⟩
  case answer l y =>
    simp only [actFront, Engine.front]
    split_ifs with c
    swap
    · exact .pure ⟨h, k⟩
    refine (meets_out _).bind ?_
    rintro ⟨sm, _, T₁⟩ ⟨rfl, a, e⟩
    dsimp only
    split_ifs with s
    swap
    · exact .pure ⟨h, k.grow a⟩
    exact .of_map ((lawWith_map ..).trans ((congrArg _ ((lawWith_map ..).trans (congrArg _ (sim_answer ..)))).trans
      ((PMF.map_comp ..).trans (PMF.map_comp ..)))) fun _ _ => ⟨h, (k.grow a).answer c.1 c.2.1 c.2.2 e s _⟩
/-- A foul needs a clash. -/
theorem foul_clash {α : Type} (B : X.Caller α) : ∀ r ∈ (lawWith (game μ) B (gameStart X)).support, r.2.2.1.foul → Clash r.2.2.2 := fun r hr =>
  (lawWith_inv (Inv := fun s : GameSt X => Good μ s.1.1 s.1.2.1 s.1.2.2 ∧ Logged μ s.1.1 s.1.2.1 s.2.1 s.2.2) (fun x s i y hy => by
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact step i.1 i.2 x z hz) B (s := gameStart X) ⟨Good.start, Logged.start⟩ r hr).2.foul
end ExactSeeds.Robust.Proof.Acc
