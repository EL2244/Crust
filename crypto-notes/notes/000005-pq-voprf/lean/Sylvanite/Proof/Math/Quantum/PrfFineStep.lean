import Sylvanite.Proof.Math.Quantum.PrfTix
/-! Each step of the R4 simulator is never refused. -/
open ENNReal
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Model Function Bridge
open Sylvanite.Comp hiding pure
set_option linter.unusedSectionVars false
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {u : ℕ}
  {M : Reg (Q₂ C N)} {ks : List (Made C N)} {Z zo : Outs (C.suite N) u}
  {H : ∀ q, R₂ C N q} {b : Book} {cs : List ℕ} {α β : Type} {f : Fn}
  {K : Keys (C.suite N) u} {G : Syms (C.suite N) u}
  {Pt : Points (R1 (C.suite N) u) (Grp (C.suite N) u) (C.suite N).P.F}

/-- The points paid for under a key number and tag. -/
def paid (f : Fn) (g : ℕ × Bytes) : ℕ := f.used.countP fun v => (v.1, v.2.1) = g

variable (T) in
noncomputable def encG (g : Grp (C.suite N) u) : ℕ × Bytes := (g.1, T.W.tag g.2)

theorem grants_corrupt {p : Triple} (h : p.1 ∈ b.corrupt) : Grants T b p f f := if_pos (.inl h)

theorem grants_paid {p : Triple} (h : paid f (p.1, p.2.1) < b.cnt p.1 p.2.1 * P.nMain) :
    ∃ f', Grants T b p f f' ∧ ∀ g, paid f' g ≤ paid f g + if g = (p.1, p.2.1) then 1 else 0 := by
  by_cases e : p.1 ∈ b.corrupt ∨ p ∈ f.used
  · exact ⟨f, if_pos e, fun _ => Nat.le_add_right ..⟩
  · refine ⟨{ f with used := p :: f.used }, (if_neg e).trans (if_pos h), fun g => ?_⟩
    simp only [paid, List.countP_cons, decide_eq_true_eq, eq_comm (a := g)]; exact le_rfl

theorem Fine.ite {p : Prop} [Decidable p] {c c' : SP u (RR C N) M α} {Φ}
    (h : p → Fine T ks Z zo H b cs c f Φ) (h' : ¬ p → Fine T ks Z zo H b cs c' f Φ) : Fine T ks Z zo H b cs (if p then c else c') f Φ := by
  split_ifs with e; exacts [h e, h' e]

theorem fine_orc {L} {m : Mix u (RR C N) M}
    (h : ∀ w p, m.rgt w = some (.inr p) → (key? ks p.1).isSome → p.1.1 ∈ cs) :
    Fine T ks Z zo H b cs (orc L m) f fun _ f' => f' = f := ⟨fun w => h w.1, rfl⟩

theorem fine_mix {L} {m : Mix u (RR C N) M}
    (h : ∀ w p, m.rgt w = some (.inr p) → (key? ks p.1).isSome → p.1.1 ∈ cs) :
    Fine T ks Z zo H b cs (mix L m) f fun _ f' => f' = f := by
  unfold mix Mixed.compile
  split_ifs
  · exact fun _ _ _ => rfl
  · exact fun _ => ⟨fun w => h w.1, fun _ => rfl⟩

def CorOk (ks : List (Made C N)) (cs : List ℕ) (s : St (C.suite N) u) : Prop :=
  ∀ j ∈ s.cor, (key? ks j).isSome → j.1 ∈ cs

theorem fine_squery {s t} (hs : CorOk ks cs s) (q : Query (R₂ C N) M) :
    Fine T ks Z zo H b cs (squery K G s t q) f fun _ f' => f' = f := by
  have n : ∀ {g : Q₂ C N → Q₂ C N} {o : Option (Q₂ C N)} {p : Tr C N u},
      o.map (fun c => (.inl (g c) : Q₄ C N u)) ≠ some (.inr p) := by
    intro g o p; cases o <;> simp
  refine .bind ((fine_orc fun _ _ e => (n e).elim).mono ?_); rintro _ _ rfl
  refine .bind ((fine_mix fun w p e k => ?_).mono ?_)
  · obtain ⟨x, -, e⟩ := Option.bind_eq_some_iff.1 e
    split_ifs at e with c; cases e; exact hs _ c k
  rintro _ _ rfl
  refine .bind ((fine_mix fun _ _ e => (n (g := id) e).elim).mono ?_); rintro _ _ rfl
  refine .bind ((fine_orc fun _ _ e => (n (g := id) e).elim).mono ?_); rintro _ _ rfl
  exact fine_orc fun _ _ e => (n e).elim

theorem fine_sread [Nonempty α] {t p} {k : (C.suite N).H.R1 → SP u (RR C N) M α}
    (h : ∀ r, Fine T ks Z zo H b cs (k r) f fun _ f' => f' = f) : Fine T ks Z zo H b cs (sread t p k) f fun _ f' => f' = f := by
  refine .bind (Fine.mono (Φ := fun _ f' => f' = f) ?_ ?_)
  · simp only [AP.compile]
    split
    · rfl
    · split_ifs
      · exact fun _ => rfl
      · exact fun _ => rfl
  · rintro (_ | o) _ rfl
    · rfl
    · exact (h _).map

theorem fine_shash {s t} (hs : CorOk ks cs s) (hc : ∀ i ∈ cs, i ∈ b.corrupt) (q : Q₂ C N) :
    Fine T ks Z zo H b cs (shash (M := M) K G s t q) f fun _ f' => f' = f := by
  unfold shash
  split
  · rfl
  · exact fine_sread fun _ => rfl
  · refine fine_sread fun _ => .bind ?_
    show Fine T ks Z zo H b cs (ite _ _ _) _ _
    split_ifs with c
    · refine ⟨f, ?_, rfl⟩
      split_ifs with k
      · exact grants_corrupt (hc _ (hs _ c k))
      · rfl
    · rfl

/-- Operations and hash calls cost nothing. -/
theorem fine_step {s} (hs : CorOk ks cs s.1) (hc : ∀ i ∈ cs, i ∈ b.corrupt) (x)
    (hx : ∀ q, x ≠ .inr (.inr q)) :
    Fine T ks Z zo H b cs ((sim4 K G M Pt).step x s) f fun o f' => o.2.1 = s.1 ∧ f' = f := by
  rcases x with (I | q) | q | q
  · exact fun _ => ⟨rfl, rfl⟩
  · exact .map (.ite (fun _ => .map ((fine_squery hs q).mono fun _ _ h => ⟨rfl, h⟩))
      fun _ => ⟨rfl, rfl⟩)
  · exact .ite (fun _ => ⟨rfl, rfl⟩) fun _ => .ite
      (fun _ => .map ((fine_shash hs hc q).mono fun _ _ h => ⟨rfl, h⟩)) fun _ => ⟨rfl, rfl⟩
  · exact (hx q rfl).elim

theorem fine_sim {c : Suite.QPrf.Adv (C.suite N) u (RR C N) M α}
    (h : c.Cost (weight 0 (Sum.elim (fun _ => 0) fun _ => 1)) 0) {s} (hs : CorOk ks cs s.1)
    (hc : ∀ i ∈ cs, i ∈ b.corrupt) :
    Fine T ks Z zo H b cs (c.sim (sim4 K G M Pt).step s) f fun o f' => o.2.1 = s.1 ∧ f' = f := by
  induction c generalizing s with
  | pure a => exact ⟨rfl, rfl⟩
  | sample p k ih => exact fun x => ih x (h.of_sample x) hs
  | query x k ih =>
    have := h.of_query
    refine .bind ((fine_step hs hc x ?_).mono ?_)
    · rintro q rfl; simp [weight] at this
    · rintro o _ ⟨e, rfl⟩
      exact (ih _ (by simpa using this.2 o.1) (e ▸ hs)).mono fun _ _ h => ⟨h.1.trans e, h.2⟩

theorem fine_tix (hPt : ∀ p, Pt.grp p = (p.1, p.2.1)) {g} {c : IM (C.suite N) u α} {n Φ}
    (h : Tix (fun g => H (K.htIn g)) g c n Φ)
    (hn : n = 0 ∨ paid f (encG T g) + n ≤ b.cnt g.1 (T.W.tag g.2) * P.nMain) (t) :
    Fine T ks Z zo H b cs (c.sim (sworld (M := M) K G Pt) t) f fun o f' => ∃ m, Φ o.1 m ∧
      ∀ g', paid f' g' + (if g' = encG T g then m else 0) ≤
        paid f g' + if g' = encG T g then n else 0 := by
  induction c generalizing n t f with
  | pure a => exact ⟨n, h, fun _ => le_rfl⟩
  | sample p k ih => exact fun x => ih x (h x) hn t
  | query x k ih =>
    cases x with
    | ht => exact ih _ h hn _
    | sym => exact ih _ (h _) hn _
    | out => exact h.elim
    | hc => exact ih _ (h _) hn _
    | hide => exact fun x => ih _ (h _) hn _
    | unveil => exact ih _ (h _) hn _
    | reveal g' a =>
      obtain ⟨rfl, m, rfl, h⟩ := h
      have hn := hn.resolve_left (by omega)
      have rest : ∀ f' t, (∀ g, paid f' g ≤ paid f g + if g = encG T g' then 1 else 0) →
          Fine T ks Z zo H b cs ((k ()).sim (sworld (M := M) K G Pt) t) f' fun o f'' => ∃ m', Φ o.1 m' ∧
          ∀ g, paid f'' g + (if g = encG T g' then m' else 0) ≤
            paid f g + if g = encG T g' then m + 1 else 0 := fun f' t hf =>
        (ih _ h (.inr (by have := hf (encG T g'); simp at this; omega)) t).mono
          fun _ _ ⟨m', h₁, h₂⟩ => ⟨m', h₁, fun g => by
            have := h₂ g; have := hf g; split_ifs at * <;> omega⟩
      refine .bind (.bind (Fine.mono (Φ := fun _ f' => f' = f) (.map fun j => rfl) ?_))
      rintro o f rfl
      split
      · rename_i p e
        have e := of_decide_eq_true (Option.filter_eq_some_iff.1 e).2
        rw [hPt] at e
        subst e
        by_cases k : (key? ks p.1).isSome
        · obtain ⟨f', h₁, h₂⟩ := grants_paid (T := T) (b := b) (f := f) (p := enc T p)
            (by change paid f (encG T (p.1, p.2.1)) < b.cnt p.1 (T.W.tag p.2.1) * _; dsimp only at hn; omega)
          exact ⟨f', by rwa [if_pos k], rest _ _ h₂⟩
        · exact ⟨f, by rw [if_neg k], rest _ _ fun _ => Nat.le_add_right ..⟩
      · exact rest _ _ fun _ => Nat.le_add_right ..

end Sylvanite.Final.QPrf
