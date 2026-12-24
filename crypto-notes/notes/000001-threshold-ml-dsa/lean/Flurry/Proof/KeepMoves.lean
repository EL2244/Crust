import Flurry.Proof.Plan
import Flurry.Proof.PathsBaseKeep
import Common.MLDSA
import Common.Prog
import Common.Oracle
import Common.Basic
/-! # Keeping: what a step of a guarded code can do to the public states and the history -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function Flurry.Paths
variable {G : Setting} {Q σ α β : Type} {R : Q → Type}

/-- The changes that one step of a guarded code can make, whatever its hooks give. -/
inductive Moves (s : Mem G) : Mem G → Prop
  | same : Moves s s
  | name (p) : Moves s { s with named := p }
  | offer (grp i sent) : i ∉ G.C →
      Moves s { s with next := s.next + 1, offers := update s.offers s.next (some ⟨grp, i, sent⟩) }
  | «open» (o e a kid sum) : s.offers o = some a → a.grp = e.grp → a.i ∈ e.D → G.T ≤ #e.D → a.sent.1 = e.ds a.i →
      s.opened.length < G.U → (∀ x ∈ s.opened, x.2.1 = kid → x.2.2 = e ∧ x.1 ≠ a.i) →
      Moves s { s with
        offers := update s.offers o none, opened := (a.i, kid, e) :: s.opened, sums := (a.i, kid, sum) :: s.sums
        keys := update s.keys o
          (some ⟨e, a.i, kid, true, a.sent.2, sum, none, false, fun _ => initial G.T (G.row #e.D).B #e.D, none⟩) }
  | agree (κ k j) : s.keys κ = some k → k.made → Moves s { s with given := (k.kid, k.i, j, .agree k.sum) :: s.given }
  | finish (κ k pk v) : s.keys κ = some k → k.done = none → Moves s { s with
      keys := update s.keys κ (some { k with done := some (pk, v) })
      finished := (k.i, k.grp, k.vouch pk, k.ds) :: s.finished }
  | vouch (κ k d) : s.keys κ = some k → k.done = some d → k.made → k.checked →
      Moves s { s with vouched := (k.i, k.vouch d.1) :: s.vouched }
  | check (κ k d) : s.keys κ = some k → k.done = some d → k.made →
      (∀ j ∈ k.D.erase k.i, j ∉ G.C → (k.kid, j, k.i, .agree k.sum) ∈ s.given) →
      Moves s { s with keys := update s.keys κ (some { k with checked := true }) }
  | commit (κ k cm sw) : s.keys κ = some k →
      Moves s { s with next := s.next + 1, tokens := update s.tokens s.next (some ⟨κ, cm, sw, none⟩) }
  | reveal (κ τ k d a msg) (ct : Request G) : s.keys κ = some k → k.done = some d → s.tokens τ = some a → ct.kid = k.kid →
      k.checked → G.T ≤ #ct.S → ct.S ⊆ k.D → k.i ∈ ct.S → a.key = κ → a.bound = none → a.cm = ct.L k.i →
      (∀ j, charge (G.P * 2 ^ 32) (#ct.S - G.T + 1) ≤ k.budget j) → ¬ s.Bound ct k.i → Moves s { s with
        keys := update s.keys κ (some { k with budget := fun j => k.budget j - charge (G.P * 2 ^ 32) (#ct.S - G.T + 1) })
        tokens := update s.tokens τ (some { a with bound := some ct })
        revealed := (k.i, k.vouch d.1, msg, ct) :: s.revealed
        loose := s.loose ∨ ∃ j ∈ k.D \ G.C, ¬ s.Opened k.kid j }
  | drop (τ) : Moves s { s with tokens := update s.tokens τ none }
  | answer (τ a ct k e) : s.tokens τ = some a → a.bound = some ct → s.keys a.key = some k → Moves s { s with
      keys := update s.keys a.key (some { k with
        budget := fun j => k.budget j + (charge (G.P * 2 ^ 32) (#ct.S - G.T + 1) - charge (G.load e j) (#ct.S - G.T + 1)) })
      tokens := update s.tokens τ none, answered := (k.i, ct) :: s.answered, charged := (k.i, ct, e) :: s.charged }
  | enter (grp i) (r : Vouch G) (ds : Party G → Dig) (v nu) : i ∉ G.C → i ∈ r.D → G.T ≤ #r.D →
      (i, grp, r, ds) ∈ s.finished → nu ∉ s.invited → Moves s { s with
        next := s.next + 1, invited := nu :: s.invited
        keys := update s.keys s.next
          (some ⟨⟨grp, r.D, ds, [], r.terms⟩, i, r.kid, false, 0, 0, some (r.pk, v), true, 0, some nu⟩) }
  | give (κ k j nu γ) : s.keys κ = some k → k.checked → (∀ l, γ ≤ k.budget l) → Moves s { s with
      keys := update s.keys κ (some { k with budget := fun l => k.budget l - γ })
      given := (k.kid, k.i, j, .gift nu γ) :: s.given }
  | take (κ k nu) (J : Finset (Party G)) (γ) : s.keys κ = some k → k.nu = some nu →
      (∀ j ∈ J \ G.C, (k.kid, j, k.i, .gift nu (γ j)) ∈ s.given) →
      Moves s { s with keys := update s.keys κ (some { k with budget := fun l => k.budget l + gain G.T k.i J γ, nu := none }) }

namespace Moving
theorem run_bind (p : Act σ R α) (f : α → Act σ R β) (s : σ) :
    (p >>= f).run s = (p.run s) >>= fun r => r.1.elim (pure (none, r.2)) fun a => (f a).run r.2 := by
  show Prog.bind _ _ = Prog.bind _ _
  congr; funext ⟨a, s⟩; cases a <;> rfl
/-- Each value that the act can give meets P. -/
def Gives (p : Act σ R α) (P : α → Prop) : Prop := ∀ x, Leaves (fun r => ∀ a, r.1 = some a → P a) (p.run x)
theorem gives_true (p : Act σ R α) : Gives p fun _ => True := fun _ => leaves_mono (leaves_true _) fun _ _ _ _ => trivial
theorem gives_pure {a : α} {P : α → Prop} (h : P a) : Gives (pure a : Act σ R α) P := fun _ _ e => by cases e; exact h
theorem gives_need (o : Option α) : Gives (need o : Act σ R α) fun a => o = some a := fun _ _ e => e
theorem gives_test (p : Prop) : Gives (test p : Act σ R Unit) fun _ => p := fun _ _ e => by
  by_contra h; simp [h] at e
theorem Gives.bind {p : Act σ R α} {f : α → Act σ R β} {P : α → Prop} {P' : β → Prop} (h : Gives p P)
    (hf : ∀ a, P a → Gives (f a) P') : Gives (p >>= f) P' := fun x => by
  rw [run_bind]
  refine leaves_bind (h x) ?_
  rintro ⟨_ | a, y⟩ ha
  · exact fun _ e => by cases e
  · exact hf a (ha a rfl) y
theorem gives_each : ∀ (n : ℕ) (f : Fin n → Act σ R α) (P : Fin n → α → Prop), (∀ j, Gives (f j) (P j)) →
    Gives (each n f) fun v => ∀ j, P j (v j)
  | 0, _, _, _ => gives_pure fun j => j.elim0
  | n + 1, f, P, h => (h 0).bind fun _ ha => (gives_each n (fun i => f i.succ) (fun i => P i.succ) fun j => h j.succ).bind
      fun _ hv => gives_pure fun j => Fin.cases ha hv j
/-- From `m`, each path ends in a state that a move from `m0` reaches. -/
def Reaches (m0 m : Mem G) (p : Act (Mem G × σ) R α) : Prop := ∀ x, Leaves (fun r => Moves m0 r.2.1) (p.run (m, x))
variable {m0 m : Mem G}
theorem ends_pure (h : Moves m0 m) (a : α) : Reaches m0 m (pure a : Act (Mem G × σ) R α) := fun _ => h
theorem ends_mem {f : Mem G → Act (Mem G × σ) R β} (h : Reaches m0 m (f m)) : Reaches m0 m (mem >>= f) := h
theorem ends_put {m' : Mem G} {f : Unit → Act (Mem G × σ) R β} (h : Reaches m0 m' (f ())) : Reaches m0 m (put m' >>= f) := h
theorem ends_put' {m' : Mem G} (h : Moves m0 m') : Reaches m0 m (put m' : Act (Mem G × σ) R Unit) := fun _ => h
theorem ends_need (h0 : Moves m0 m) {o : Option α} {f : α → Act (Mem G × σ) R β} (h : ∀ a, o = some a → Reaches m0 m (f a)) :
    Reaches m0 m (need o >>= f) := by
  cases o with
  | none => exact fun _ => h0
  | some a => exact h a rfl
theorem ends_test (h0 : Moves m0 m) {p : Prop} {f : Unit → Act (Mem G × σ) R β} (h : p → Reaches m0 m (f ())) :
    Reaches m0 m (test p >>= f) := ends_need h0 fun _ e => h (by by_contra n; simp [n] at e)
theorem ends_sec (h0 : Moves m0 m) {p : Act σ R α} {P : α → Prop} {f : α → Act (Mem G × σ) R β} (hp : Gives p P)
    (h : ∀ a, P a → Reaches m0 m (f a)) : Reaches m0 m (sec p >>= f) := fun x => by
  rw [run_bind]
  refine leaves_bind (P := fun r => r.2.1 = m ∧ ∀ a, r.1 = some a → P a)
    (leaves_bind (hp x) fun r hr => ⟨rfl, hr⟩) ?_
  rintro ⟨_ | a, m', y⟩ ⟨rfl, ha⟩
  · exact h0
  · exact h a (ha a rfl) y
theorem ends_any (h0 : Moves m0 m) {p : Act σ R α} {f : α → Act (Mem G × σ) R β} (h : ∀ a, Reaches m0 m (f a)) :
    Reaches m0 m (sec p >>= f) := ends_sec h0 (gives_true p) fun a _ => h a
end Moving
open Moving in
/-- Each path of a step of a guarded code makes one move. -/
theorem step_moves (c : Code G σ R) (rho A) (x : Call G) (s : Mem G × σ) :
    Leaves (fun r => Moves s.1 r.2.1) ((step (guard c) rho A x).run s) := by
  obtain ⟨m, y⟩ := s
  revert y
  show Reaches m m _
  have z : Moves m m := .same
  cases x with
  | g x => exact fun _ => leaves_map _ fun _ => z
  | h x => exact fun _ => leaves_map _ fun _ => z
  | name i p => exact ends_mem (ends_put' (.name _))
  | peek => exact fun _ => z
  | offer grp i =>
    exact ends_mem (ends_test z fun h => ends_any z fun out => ends_put (ends_pure (.offer grp i out.1 h) _))
  | «open» o e sum =>
    refine ends_mem (ends_need z fun a ha => ends_test z fun h => ends_any z fun kid => ends_sec z
      ((gives_test _).bind fun _ g => (fun x => leaves_mono (leaves_true _) fun _ _ _ _ => g)) fun sp g => ?_)
    exact ends_put (ends_pure (.open o e a kid sum ha h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 g) _)
  | finish κ sp sum =>
    refine ends_mem (ends_need z fun k hk => ?_)
    cases hd : k.done with
    | some d => exact ends_pure z _
    | none =>
      exact ends_any z fun _ => ends_any z fun _ => ends_any z fun v => ends_put (ends_pure (.finish κ k _ v hk hd) _)
  | agree κ j =>
    exact ends_mem (ends_need z fun k hk => ends_test z fun h => ends_any z fun _ => ends_put (ends_pure (.agree κ k j hk h) _))
  | vouch κ =>
    exact ends_mem (ends_need z fun k hk => ends_need z fun d hd => ends_test z fun h => ends_put' (.vouch κ k d hk hd h.1 h.2))
  | check κ tag =>
    refine ends_mem (ends_need z fun k hk => ends_need z fun d hd => ends_test z fun h => ends_sec z (gives_each _ _
      (fun j (ok : Prop) => ok → j ∈ k.D.erase k.i → j ∉ G.C → (k.kid, j, k.i, .agree k.sum) ∈ m.given) fun j => ?_)
      fun ok g => ends_test z fun a => ends_put' (.check κ k d hk hd h fun j => g j (a j)))
    split_ifs with c
    · exact (gives_true _).bind fun _ _ => gives_pure fun o _ => o.2
    · exact gives_pure fun _ n => (c n).elim
  | commit κ =>
    exact ends_mem (ends_need z fun k hk => ends_any z fun out => ends_put (ends_pure (.commit κ k out.1 out.2 hk) _))
  | reveal κ τ salt S L sum msg =>
    refine ends_mem (ends_need z fun k hk => ends_need z fun d hd => ends_need z fun a ha => ends_test z fun h =>
      ends_any z fun mu => ends_sec z
      ((gives_test _).bind fun _ g => (fun x => leaves_mono (leaves_true _) fun _ _ _ _ => g)) fun sd g => ?_)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    exact ends_put (ends_pure (.reveal κ τ k d a msg ⟨k.kid, mu, salt, S, L, sum⟩ hk hd ha rfl h1 h2 h3 h4 h5 h6 h7 h8 g) _)
  | answer τ sd =>
    refine ends_mem (ends_need z fun a ha => ends_need z fun ct hc => ends_need z fun k hk => ends_put ?_)
    have w : Moves m { m with tokens := update m.tokens τ none } := .drop τ
    exact ends_any w fun _ => ends_any w fun _ => ends_any w fun _ => ends_any w fun _ => ends_any w fun _ =>
      ends_any w fun _ => ends_put (ends_pure (.answer τ a ct k _ ha hc hk) _)
  | enter grp i r ds sum v =>
    refine ends_mem (ends_test z fun h => ends_any z fun g => ends_sec z
      (P := fun nu => (i, grp, r, ds) ∈ m.finished ∧ nu ∉ m.invited)
      ((gives_test _).bind fun _ g1 => (gives_true _).bind fun nu _ => (gives_test _).bind fun _ g2 =>
        gives_pure ⟨g1, g2⟩) fun nu g => ?_)
    exact ends_put (ends_pure (.enter grp i r ds v nu h.1 h.2.1 h.2.2 g.1 g.2) _)
  | give κ j nu γ =>
    exact ends_mem (ends_need z fun k hk => ends_test z fun h => ends_any z fun _ =>
      ends_put (ends_pure (.give κ k j nu γ hk h.1 h.2) _))
  | take κ J γ tag =>
    refine ends_mem (ends_need z fun k hk => ends_need z fun nu hn => ends_sec z (gives_each _ _
      (fun j (ok : Prop) => ok → j ∉ G.C → (k.kid, j, k.i, .gift nu (γ j)) ∈ m.given) fun j => ?_) fun ok g => ?_)
    · split_ifs
      · exact (gives_true _).bind fun _ _ => gives_pure fun o => o.2
      · exact gives_pure False.elim
    · exact ends_put (ends_pure (.take κ k nu _ γ hk hn fun j hj =>
        g j (mem_filter.1 (mem_sdiff.1 hj).1).2 (mem_sdiff.1 hj).2) _)
end Flurry
