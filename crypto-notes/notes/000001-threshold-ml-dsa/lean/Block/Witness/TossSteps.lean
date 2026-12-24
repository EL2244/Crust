import Block.Witness.TossCarry
/-! # The steps of a real toss along one path, and what a network that hands over no view leaves -/
noncomputable section
namespace Block.Tossed
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot)
open MoulinUnaided.EngineWire
open Witness (caps)
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000

open Tosses in
/-- Holder `i` commits and opens, holder `j` commits by a call of `G`, and the read can give any value. -/
theorem real_toss {P : Plan} {s : P.S} {i j : P.Id} {z : State P} (who : (P.who s).sort (· ≤ ·) = [i, j]) (un : ¬ P.seeded s)
    (h₁ : z.vowed (s, i) = none) (h₂ : z.done s = none) (h₃ : ∀ m, z.toss (s, m) = none) {v} (hv : v ∈ P.μ.support) (r₁ : P.Rnd) :
    ∃ a ∈ (host true (.commit s i) z).support, ∃ y ∈ (host true (.G (.commit s j r₁)) a.2).support, ∃ r,
      (∀ k, host true (.reveal s i k) y.2 = .pure (r, y.2)) ∧ ∀ k o, P.list s k i = a.1 → P.list s k j = y.1 → o i = r → o j = r₁ →
        ∃ z', (some (v, default), z') ∈ (host true (.read s k o) y.2).support := by
  obtain ⟨a, ha⟩ := (host true (.commit s i) z).support_nonempty
  obtain ⟨y, hy⟩ := (host true (.G (.commit s j r₁)) a.2).support_nonempty
  refine ⟨a, ha, y, hy, ?_⟩
  simp only [host, h₁, true_or, if_true] at ha
  obtain ⟨x, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
  obtain ⟨r, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
  obtain ⟨w₀, hw₀, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw₀
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  have c₀ : w.2 (s, i, r) = some w.1 := by rw [(mem_value_t hw).1, update_self]
  have c₁ : u.2 (s, i, r) = some w.1 := value_keeps hu c₀
  have c₂ : u.2 (s, j, r₁) = some u.1 := by rw [(mem_value_t hu).1, update_self]
  refine ⟨r, fun k => by simp only [host, update_self], fun k o l₁ l₂ o₁ o₂ => ?_⟩
  simp only [host, who, Tosses.total, Tosses.hash, o₁, o₂, value_some_t c₁, value_some_t c₂, PMF.pure_map, PMF.pure_bind, l₁, l₂, if_true, h₂, expand,
    if_neg un, value_none_t (h₃ _)]
  exact ⟨_, (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨v, hv, rfl⟩, rfl⟩,
    (PMF.mem_support_pure_iff ..).2 rfl⟩⟩

variable [kit : Kit] {Q : Caps} {C : Finset ℕ} {α : Type} {g : Middle.Table} {bad : ℕ → Prop} {i : ℕ}
variable (Q C) in
/-- The real toss beside the ledger. -/
def withLedger (i : ℕ) : (x : TCall C) → Kept C → PMF (TAns C x × Kept C)
  | .inl x, u => (Tosses.host true x u.2).map fun r => (r.1, u.1, r.2)
  | .inr y, u => .pure ((keep Q C i y u.1).1, (keep Q C i y u.1).2, u.2)
def isEnter : TCall C → Bool | .inr (.enter ..) => true | _ => false
section
variable {f : (y : TCall C) → Prog (Hashes C ⊕ (tossed Q C).Ask) (Two (Hashes.Ans C) (tossed Q C).Ans) (TAns C y)}
  (f₁ : ∀ z, f (.inl z) = .ask (.inl (.inl z)) .ret) (f₂ : ∀ y, f (.inr y) = .ask (.inr (.inr y)) .ret)
include f₁ f₂
theorem toss_real (hon : ¬ bad i) (p : Prog (TCall C) (TAns C) α) (sh : (scheme Q).Shared) (K : Ledger × Coins) (z) :
    lawWith (real C g) ((p.via f).serve ((tossed Q C).link bad i) (up K.2 sh, K.1)) z =
      (lawWith (withLedger Q C i) p (K, z)).map fun r => ((r.1, up r.2.1.2 sh, r.2.1.1), r.2.2) := by
  induction p generalizing K z with
  | ret a => symm; exact PMF.pure_map ..
  | draw d k ih => exact (congrArg d.bind (funext fun b => ih b K z)).trans (PMF.map_bind ..).symm
  | ask y k ih =>
    rcases y with x | y
    · rw [Prog.via, f₁]
      show (Tosses.host true x z).bind _ = (((Tosses.host true x z).map _).bind _).map _
      rw [PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => ih r.1 K r.2)
    · rw [Prog.via, f₂]
      have e : (tossed Q C).ideal bad (some i) (.inr y) (up K.2 sh, K.1) =
          pure ((keep Q C i y K).1, up (keep Q C i y K).2.2 sh, (keep Q C i y K).2.1) :=
        congrArg pure (if_neg fun h => hon (h i rfl))
      show lawWith _ (((tossed Q C).ideal bad (some i) (.inr y) (up K.2 sh, K.1)).bind _) _ = ((PMF.pure _).bind _).map _
      rw [e, PMF.pure_bind]
      exact ih _ (keep Q C i y K).2 z
theorem toss_leaves {P : α → Prop} {p : Prog (TCall C) (TAns C) α} (hp : Leaves P p) (no : Avoids isEnter p) (u : (tossed Q C).Shared) :
    Leaves (fun r => P r.1 ∧ r.2.1.1.1.coins = u.1.1.1.coins) ((p.via f).serve ((tossed Q C).link bad i) u) := by
  induction p generalizing u with
  | ret a => exact ⟨hp, rfl⟩
  | draw d k ih => exact fun b => ih b (hp b) (no b) u
  | ask y k ih =>
    rcases y with x | y
    · rw [Prog.via, f₁]; exact fun r => ih r (hp r) (no.2 r) u
    · rw [Prog.via, f₂]
      obtain ⟨⟨⟨b, s⟩, B⟩, L⟩ := u
      refine Leaves.bind (p := (tossed Q C).ideal bad (some i) (.inr y) (((b, s), B), L)) (P := fun r => r.2.1.1.1.coins = b.coins) ?_
        fun r e => (ih r.1 (hp _) (no.2 _) r.2).mono fun _ h => ⟨h.1, h.2.trans e⟩
      show (Prod.snd (if _ then _ else _) : (tossed Q C).Shared).1.1.1.coins = _
      split_ifs
      · rfl
      · cases y with
        | enter => cases no.1
        | _ => simp only [keep]; split_ifs <;> rfl
end
/-- A step of a toss at an honest party. -/
theorem toss_go {c : Config (scheme Q)} {d : Config (tossed Q C)} {z} (R : Carried c d) (hon : ¬ c.log.Corrupt i)
    (cap : (attempts fun t => ∃ i n, c.log.Started i n t).encard ≤ Q.attempts) (n t) {r}
    (h : r ∈ (lawWith (withLedger Q C i) (toss C i t (d.state i).2) ((d.shared.2, c.shared.1.1.coins), z)).support) :
    Goes g (call (Move.step (S := tossed Q C) i n (.inr (.inr t)))) d z fun a d' z' => a = some (.inr r.1.1, []) ∧ z' = r.2.2 ∧
      Carried { c with shared := up r.2.1.2 c.shared } d' ∧ (d'.state i).2 = r.1.2 ∧ d'.shared.2 = r.2.1.1 := by
  obtain ⟨w, st, sh, L⟩ := d
  obtain rfl : sh = c.shared := R.shared
  have a := R.agree
  have ok : ¬ w.Corrupt i ∧ (capped (tossed Q C) Q).allows w i n (.inr (.inr t)) ∧
      ((.inr (.inr t) : Command τ ⊕ (tossed Q C).In).isLeft → ∀ t, ¬ w.Started i n t) :=
    ⟨a.corrupt ▸ hon, by simpa [capped, ← show c.log.Started = w.Started from a.started] using cap, nofun⟩
  refine .call (some (.inr r.1.1, []), ⟨w.add (.step i n (.inr (.inr t)) (.inr r.1.1) []), update st i ((st i).1, r.1.2),
    up r.2.1.2 c.shared, r.2.1.1⟩, r.2.2) ?_ ⟨rfl, rfl, ⟨fun e h => List.mem_cons_of_mem _ (R.up e h), fun e h => ?_, fun j => ?_, rfl⟩,
      by simp only [update_self], rfl⟩
  · rw [answer_step _ _ _ _ () rfl ok]
    refine (PMF.mem_support_map_iff ..).2 ⟨((((.inr r.1.1, []), (st i).1, r.1.2), up r.2.1.2 c.shared, r.2.1.1), r.2.2), ?_, rfl⟩
    refine (congrArg (fun p => _ ∈ (lawWith _ p z).support) (serve_map ..)).mpr (mem_lawWith_map.2 ⟨((r.1, up r.2.1.2 c.shared, r.2.1.1), r.2.2), ?_, rfl⟩)
    refine (congrArg (_ ∈ PMF.support ·) (toss_real (fun _ => rfl) (fun _ => rfl) ok.1 _ c.shared (L, c.shared.1.1.coins) z)).mpr ?_
    exact (PMF.mem_support_map_iff ..).2 ⟨r, h, rfl⟩
  · exact (List.mem_cons.1 h).elim (fun e' => .inr ⟨_, _, _, _, e'⟩) (R.down e)
  · by_cases e : j = i
    · subst e; simp only [update_self]; exact R.state j
    · simp only [update_of_ne e]; exact R.state j

/-! ## With no view handed over -/
def isReveal : Move (tossed Q C) → Bool | .step _ _ (.inr (.inr (.reveal ..))) => true | _ => false
def Shut (st : ℕ → Stage) : Prop := ∀ sid S k, st sid ≠ .opened S k
def Bare (d : Config (tossed Q C)) : Prop := d.shared.1.1.1.coins = [] ∧ ∀ i, Shut (d.state i).2
theorem Shut.set {st} (h : Shut st) (sid) {x} (hx : ∀ S k, x ≠ .opened S k) : Shut (update st sid x) := fun s S k => by
  by_cases e : s = sid
  · subst e; rw [update_self]; exact hx S k
  · rw [update_of_ne e]; exact h s S k
theorem Shut.joins {st} (h : Shut st) (x l) : Shut (joins x l st) := by
  unfold Tossed.joins
  split
  · split_ifs; exacts [h.set _ nofun, h]
  · exact h
theorem leaves_via {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {P : α → Prop} (f : (x : Z) → Prog Z' V' (V x)) {p : Prog Z V α}
    (h : Leaves P p) : Leaves P (p.via f) := by
  induction p with
  | ret => exact h
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun r _ => ih r (h r)
theorem shut_toss {st} (h : Shut st) {t} (ht : ∀ sid k, t ≠ .reveal sid k) :
    Leaves (fun r => Shut r.2) (toss C i t st) ∧ Avoids isEnter (toss C i t st) := by
  cases t with
  | reveal => exact absurd rfl (ht _ _)
  | commit sid S =>
    unfold toss; dsimp only; generalize st sid = x
    cases x with
    | joined =>
      dsimp only
      split_ifs
      · exact ⟨fun ok => by dsimp only; split_ifs; exacts [fun _ => h.set _ nofun, h],
          rfl, fun ok => by dsimp only; split_ifs; exacts [⟨rfl, fun _ => trivial⟩, trivial]⟩
      · exact ⟨h, trivial⟩
    | _ => exact ⟨h, trivial⟩
  | read sid r =>
    unfold toss; dsimp only; generalize e : st sid = x
    cases x with
    | opened => exact absurd e (h _ _ _)
    | _ => exact ⟨h, trivial⟩
theorem bare_answer {d : Config (tossed Q C)} (h : Bare d) {x} (hx : isReveal x = false) :
    Leaves (fun r => Bare r.2) ((capped (tossed Q C) Q).answer x d) := by
  obtain ⟨w, st, sh, L⟩ := d
  cases x with
  | oracle z => exact fun _ => h
  | corrupt i => show Bare (Prod.snd (if _ then _ else _)); split_ifs <;> exact h
  | step i n x =>
    have go : Leaves (fun r => Shut r.1.2.2 ∧ r.2.1.1.1.coins = []) (((tossed Q C).step i n x () (st i)).serve ((tossed Q C).link w.Corrupt i) (sh, L)) := by
      have plain (y : Command τ ⊕ In) : Leaves (fun r => Shut r.1.2.2 ∧ r.2.1.1.1.coins = [])
          (((tossed Q C).step i n (y.map id .inl) () (st i)).serve ((tossed Q C).link w.Corrupt i) (sh, L)) := by
        rw [step_plain]
        exact Leaves.map _ (leaves_via _ ((step_stays (avoids_of_calls (step_even i n (st i).1 y)) sh).mono fun _ e =>
          ⟨(h.2 i).joins _ _, e.1.trans h.1⟩))
      rcases x with c | y | t
      · exact plain (.inl c)
      · exact plain (.inr y)
      · obtain ⟨a, b⟩ := shut_toss (C := C) (i := i) (h.2 i) (t := t) fun _ _ e => by subst e; cases hx
        refine (congrArg (Leaves _) (serve_map ..)).mpr (Leaves.map _ ?_)
        exact (toss_leaves (fun _ => rfl) (fun _ => rfl) a b (sh, L)).mono fun _ e => ⟨e.1, e.2.trans h.1⟩
    show Leaves _ (if _ then _ else _)
    split_ifs
    · refine Leaves.bind (P := fun _ => True) (fun _ => trivial) fun _ _ => Leaves.bind go fun ⟨⟨_, s⟩, _⟩ e => ⟨e.2, fun j => ?_⟩
      by_cases c : j = i
      · subst c; simp only [update_self]; exact e.1
      · simp only [update_of_ne, ne_eq, c, not_false_eq_true]; exact h.2 j
    · exact h
  | ideal k y =>
    show Leaves _ (if _ then _ else _)
    split_ifs with ok
    swap; · exact h
    refine Leaves.map _ (Leaves.mono (P := fun r => r.2.1.1.1.coins = []) ?_ fun _ e => ⟨e, h.2⟩)
    obtain ⟨⟨b, s⟩, B⟩ := sh
    have even {y} (e : Even y) : Leaves (fun r => r.2.1.1.1.coins = []) ((tossed Q C).ideal w.Corrupt k (.inl y) (((b, s), B), L)) := by
      rw [ideal_lift e]; exact Leaves.map _ (leaves_via _ ((ideal_stays e _).mono fun _ e => e.1.trans h.1))
    rcases y with ((⟨sid, t, N⟩ | _ | _ | _) | y) | y
    · have : (b.name Q w.Corrupt sid t N).coins = [] := by unfold Prep.name; dsimp only; split_ifs <;> exact h.1
      cases k <;> exact this
    · exact even trivial
    · exact even trivial
    · exact h.1
    · exact even (by cases y <;> trivial)
    · exact (congrArg (fun r : Prop × (tossed Q C).Shared => r.2.1.1.1.coins) (if_pos ok)).trans h.1
theorem bare_run {p : Net Q C α} (hp : Avoids isReveal p) {d} (h : Bare d) : Leaves (fun r => Bare r.2) (p.serve (capped (tossed Q C) Q).answer d) := by
  induction p generalizing d with
  | ret => exact h
  | draw μ k ih => exact fun b => ih b (hp b) h
  | ask x k ih => exact Leaves.bind (bare_answer h hp.1) fun r e => ih r.1 (hp.2 _) e
theorem chance_zero {win : Goal (tossed Q C) α} {A : Adversary (tossed Q C) α}
    (h : Leaves (¬ ·) ((capped (tossed Q C) Q).game C win A)) : chance win A = 0 := by
  have fst {Z Z' σ : Type} {V : Z → Type} {V' : Z' → Type} (k : (x : Z) → σ → Prog Z' V' (V x × σ)) {p : Prog Z V Prop} (hp : Leaves (¬ ·) p) (s) :
      Leaves (fun r => ¬ r.1) (p.serve k s) := by
    induction p generalizing s with
    | ret => exact hp
    | draw d f ih => exact fun b => ih b (hp b) s
    | ask x f ih => exact Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun r _ => ih r.1 (hp _) r.2
  refine (ENNReal.toReal_eq_zero_iff _).2 (.inl ((PMF.apply_eq_zero_iff _ _).2 fun m => ?_))
  obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff ..).1 m
  exact lawWith_leaves (P := (¬ ·)) (Leaves.map _ (fst _ h _)) _ r hr (e ▸ trivial)
end Block.Tossed
