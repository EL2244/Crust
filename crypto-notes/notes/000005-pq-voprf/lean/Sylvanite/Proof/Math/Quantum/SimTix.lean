import Sylvanite.Proof.Math.Quantum.SimFine
/-! Each step of the thin simulator stays within its tickets. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.QPrf.TS
open Quantum Suite Suite.QPrf Seeding Bridge Function Model Scheme
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {u : ℕ}
  {E : (C.suite N).cl.Thin} {M : Reg Bytes} {α β : Type}
  {ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)}
  {Pt : Points (R1 (C.suite N) u) (Grp (C.suite N) u) (C.suite N).P.F} {hT : Tags T}
  {d : (C.suite N).ServerKey} {K₁ : Type} [LinearOrder K₁] {κ : (M.on (inD T u E M)).D ↪ K₁} {n : ℕ}
  {O : Bytes → Block} {Z : Outs (C.suite N) u} {b : Book} {cs : List ℕ} {f : Fn}

variable {K : Keys (C.suite N) u} {G : Syms (C.suite N) u} {s : Kept (N := N) u} {ctx}

/-- Counts superposition queries and reads of outputs. -/
def wFn : MOp (E.Tab ⊕ Option (Tr C N u)) (InR E u) (OutR N u) (M.on (inD T u E M)) (outD T u M) 67 ⊕
    Out C N u → ℕ
  | .inl (.query _) => 1
  | .inr (.inr _) => 1
  | _ => 0

theorem fine_free {c : SimM T u E M α} (h : c.Cost wFn 0) :
    FineM O Z b cs c f fun _ f' => f' = f := by
  induction c with
  | pure a => rfl
  | sample p k ih => exact fun x => ih x (h.of_sample x)
  | query x k ih =>
    obtain ⟨h₀, hk⟩ := h.of_query
    rcases x with (_ | _ | _ | _ | _) | _ | _
    case inl.query => simp [wFn] at h₀
    case inr.inr => simp [wFn] at h₀
    case inr.inl => exact ih _ (hk _)
    all_goals exact fun r => ih r (hk r)

theorem free_strs (c : Comp Bytes (RB Bytes Block) α) : (strs T E c : SimM T u E M α).Cost wFn 0 :=
  Cost.subst (w := fun _ => 0) (w' := wFn) (fun x => Cost.ask (w := wFn) (.inr (.inl x))) (Cost.zero _)

theorem fine_any {c : SimM T u E M α} (h : c.Cost wFn 0) {k : α → SimM T u E M β} {Φ}
    (hk : ∀ a, FineM O Z b cs (k a) f Φ) : FineM O Z b cs (c >>= k) f Φ :=
  .bind ((fine_free h).mono fun a _ e => e ▸ hk a)

theorem fine_strs {c : Comp Bytes (RB Bytes Block) α} {a} (h : c.val O = some a)
    {k : α → SimM T u E M β} {Φ} (hk : FineM O Z b cs (k a) f Φ) :
    FineM O Z b cs (strs T E c >>= k) f Φ := by
  induction c with
  | pure a => cases h; exact hk
  | sample => cases h
  | query q k ih => exact ih _ h

variable (hs : ∀ j ∈ s.st.cor, j.1 ∈ cs) (hc : ∀ i ∈ cs, i ∈ b.corrupt)
include hs hc

theorem fine_hashM (q y) :
    FineM O Z b cs (hashM (M := M) T E K G s ρ q y) f fun _ f' => f' = f := by
  unfold hashM
  split
  · rfl
  · exact fun _ => rfl
  · refine fine_any (Cost.ask _) fun r => ?_
    split_ifs with c
    · exact fine_any (free_strs _) fun _ => ⟨f, grant_corrupt (hc _ (hs _ c)), rfl⟩
    · rfl

theorem fine_readM (q) : FineM O Z b cs (readM (M := M) T E K G s ρ q) f fun _ f' => f' = f := by
  rcases q with x | ((q | q | q) | q)
  · refine fine_any (free_strs _) fun a => ?_
    split
    · exact .map (fine_hashM hs hc _ _)
    · cases (carve T.β E).src x; exacts [rfl, fun _ => rfl]
  · exact .map (fine_any (free_strs _) fun _ => fine_hashM hs hc _ _)
  · refine fine_free ?_
    simp only [readM, ProofSys.Thin.tryRead]
    cases E.src q; exacts [(free_strs _).map _, (Cost.ask _).map _]
  · exact .map (fine_free (free_strs _))
  · exact .map (fine_free (free_strs _))

omit hs hc in
theorem cost_simE₀ {X Y σ : Type} {RX : X → Type} {RY : Y → Type} {w : Y → ℕ}
    {h : ∀ x, σ → Comp Y RY (Option (RX x × σ))} (hh : ∀ x s, (h x s).Cost w 0) (c : Comp X RX α) (t) :
    (c.simE h t).Cost w 0 := by
  induction c generalizing t with
  | pure a => exact .pure ..
  | sample p k ih => exact .sample _ _ _ fun x => ih x t
  | query x k ih => exact (hh x t).bind (m := 0) fun o => by cases o; exacts [.pure .., ih _ _]

/-- Calls of the server. -/
def wSrv : FQ C N u M → ℕ
  | .inr (.inr _) => 1
  | _ => 0

theorem fine_stepM (x : FQ C N u M) (hx : wSrv x = 0) :
    FineM O Z b cs (stepM T E K G ρ Pt hT ctx x s) f fun o f' =>
      f' = f ∧ ∀ r, o = some r → r.2 = s := by
  have out : ∀ k (q : Query (RB Bytes Block) M) j w p, ((layer T E K G s hT k).multi
      (layer_dom T E K G s hT k) q).p j w = some (.inr p) → p.1.1 ∈ cs := fun k q j w p e => by
    obtain ⟨x, -, e⟩ := Option.bind_eq_some_iff.1 e
    simp only [layer, outerOf] at e
    split_ifs at e
    · cases e
    · obtain ⟨y, -, e⟩ := Option.bind_eq_some_iff.1 e
      split_ifs at e with c; cases e; exact hs _ c
    · obtain ⟨y, -, e⟩ := Option.map_eq_some_iff.1 e; cases e
  have keep : ∀ {γ} (o : Option γ) r, Option.map (·, s) o = some r → r.2 = s := fun o r e => by
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; rfl
  rcases x with ((I | q) | q) | v | y
  · exact fun _ => ⟨rfl, by rintro _ ⟨⟩; rfl⟩
  · exact ⟨out _ q, out _ q, out _ q, rfl, by rintro _ ⟨⟩; rfl⟩
  · exact .map ((fine_readM hs hc q).mono fun o _ e => ⟨e, keep o⟩)
  · refine .map ((fine_free ?_).mono fun o _ e => ⟨e, keep o⟩)
    refine (cost_simE₀ (fun q _ => Cost.map ?_ _) _ _).bind (m := 0) ?_
    · simp only [ProofSys.Thin.tryRead]
      cases E.src q; exacts [(free_strs _).map _, (Cost.ask _).map _]
    · rintro (_ | ⟨_ | _, _⟩)
      · exact .pure ..
      · exact .pure ..
      · exact (Cost.subst (w := fun _ => 0) (fun _ => free_strs _) (Cost.zero _)).bind (m := 0)
          fun _ => ((Cost.ask _).map _).map _
  · cases hx

theorem fine_noP {c : FProg C N u M α} (h : c.Cost wSrv 0) :
    FineM O Z b cs (c.simE (stepM T E K G ρ Pt hT ctx) s) f fun o f' =>
      f' = f ∧ ∀ r, o = some r → r.2 = s := by
  induction c with
  | pure a => exact ⟨rfl, by rintro _ ⟨⟩; rfl⟩
  | sample p k ih => exact fun x => ih x (h.of_sample x)
  | query x k ih =>
    obtain ⟨h₀, hk⟩ := h.of_query
    refine FineM.bind ((fine_stepM hs hc x (by omega)).mono ?_)
    rintro (_ | r) _ ⟨rfl, e⟩
    · exact ⟨rfl, nofun⟩
    · obtain ⟨a, _⟩ := r
      cases e _ rfl
      exact ih a (by simpa using hk a)

omit hs hc

/-- No tag hash is programmed. -/
def NoTag (s : Kept (N := N) u) : Prop := HcOnly s.side.1

theorem fine_world {F : ∀ q, (C.seeding N).R q} (hF : ∀ q, (ρ q).val O = some (F q))
    (hPt : ∀ p, Pt.grp p = (p.1, p.2.1)) {g} {c : IM (C.suite N) u α} {m Φ}
    (h : Tix (fun g => F (.inl (.inl (.ht (K.kid g.1) g.2)))) g c m Φ)
    (hm : m = 0 ∨ paid f (encG T g) + m ≤ b.cnt g.1 (T.W.tag g.2) * P.nMain) {t} (ht : NoTag t) :
    FineM O Z b cs (c.sim (worldM (M := M) T E K G ρ Pt) t) f fun o f' => NoTag o.2 ∧ ∃ m', Φ o.1 m' ∧
      ∀ g', paid f' g' + (if g' = encG T g then m' else 0) ≤
        paid f g' + if g' = encG T g then m else 0 := by
  induction c generalizing m t f with
  | pure a => exact ⟨ht, m, h, fun _ => le_rfl⟩
  | sample p k ih => exact fun x => ih x (h x) hm ht
  | query x k ih =>
    cases x with
    | ht => exact .bind (fine_strs (hF _) (ih _ h hm ht))
    | sym => exact ih _ (h _) hm ht
    | out => exact h.elim
    | hc => exact .bind (fine_any (free_strs _) fun _ => ih _ (h _) hm ht)
    | hide => exact fun x => ih _ (h _) hm ht
    | unveil x c =>
      refine ih _ (h _) hm fun q => ?_
      simp only [Side.unveil]
      split
      · by_cases e : q = hcIn K x c
        · exact fun _ => ⟨_, _, _, _, _, e⟩
        · exact fun r => ht q fun z => r ((Log.get_cons_ne e _ _).trans z)
      · exact ht q
    | reveal g' a =>
      obtain ⟨rfl, m, rfl, h⟩ := h
      have hm := hm.resolve_left (by omega)
      have rest : ∀ f' t, NoTag t → (∀ g, paid f' g ≤ paid f g + if g = encG T g' then 1 else 0) →
          FineM O Z b cs ((k ()).sim (worldM (M := M) T E K G ρ Pt) t) f' fun o f'' => NoTag o.2 ∧
          ∃ m', Φ o.1 m' ∧ ∀ g, paid f'' g + (if g = encG T g' then m' else 0) ≤
            paid f g + if g = encG T g' then m + 1 else 0 := fun f' t ht hf =>
        (ih _ h (.inr (by have := hf (encG T g'); simp at this; omega)) ht).mono
          fun _ _ ⟨h₀, m', h₁, h₂⟩ => ⟨h₀, m', h₁, fun g => by
            have := h₂ g; have := hf g; split_ifs at * <;> omega⟩
      refine .bind (fine_any (Cost.ask _) fun o => ?_)
      split
      · rename_i p e
        have e := of_decide_eq_true (Option.filter_eq_some_iff.1 e).2
        rw [hPt] at e
        subst e
        obtain ⟨f', h₁, h₂⟩ := grant_paid (T := T) (b := b) (f := f) (p := enc T p)
          (by change paid f (encG T (p.1, p.2.1)) < b.cnt p.1 (T.W.tag p.2.1) * _; dsimp only at hm; omega)
        exact ⟨f', h₁, rest _ _ ht h₂⟩
      · exact rest _ _ ht fun _ => Nat.le_add_right ..

end Sylvanite.Final.QPrf.TS
