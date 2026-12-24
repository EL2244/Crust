import Common.Hops.Proof.BoxLog
/-! # The layer that sends a game's watched calls to a game on oracles, and the others to private oracles -/
noncomputable section
namespace Common.Hop.Rule
open Classical Function
variable {I Q G Z α β : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type}

/-- A watched call goes to look or ask by its bit, and another call goes aside. -/
def route (watch : Z → Bool) (look ask : (z : Z) → Prog (G ⊕ Z) (Two RG V) (V z)) (c : Z × Bool) : Prog (G ⊕ Z) (Two RG V) (V c.1) :=
  if watch c.1 then (if c.2 then look c.1 else ask c.1) else .ask (.inr c.1) .ret
variable (Γ : Game I R α) (o : Q → Bool) (watch : Γ.Z → Bool) (look ask : (z : Γ.Z) → Prog (G ⊕ Γ.Z) (Two RG Γ.V) (Γ.V z))
def sent (m : Bool) (t : Prog (Empty ⊕ Γ.Z) (Two Nothing Γ.V) β) : Prog (G ⊕ Γ.Z) (Two RG Γ.V) β :=
  (bit m (raise t)).via (route watch look ask)
def spying : Layer I R α Unit RG Bool :=
  ⟨Γ.σ, Γ.Z, Γ.V, Γ.ν, fun _ => sent Γ watch look ask true (Γ.first ()), fun x s => sent Γ watch look ask (!o x) (Γ.host x s),
    fun a s => sent Γ watch look ask true (Γ.last a s)⟩
theorem via_serve {Q' σ : Type} {R' : Q' → Type} (r : (x : Q') → Prog G RG (R' x)) (g : (x : Q) → σ → Prog Q' R' (R x × σ))
    (p : Prog Q R α) (s : σ) : (p.serve g s).via r = p.serve (fun x s => (g x s).via r) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => rw [Prog.serve, Prog.serve, via_bind]; exact congrArg _ (funext fun y => ih _ _)
theorem run_spying (A : I → Prog Q R α) : (spying Γ o watch look ask).run A () = Prod.fst <$> down Γ.ν
    ((marked o (raise (Γ.first ())) (fun x s => raise (Γ.host x s)) (fun a s => raise (Γ.last a s)) A).via (route watch look ask))
    fun _ => none := by
  unfold Layer.run aside
  rw [serve_keeps]
  refine congrArg (fun t => Prod.fst <$> down Γ.ν t fun _ => none) ?_
  refine Eq.trans (congrArg _ (funext fun y => ?_)) (via_bind (route watch look ask) _ _).symm
  exact (congrArg (Prog.bind · _) (via_serve (route watch look ask) _ _ _).symm).trans (via_bind (route watch look ask) _ _).symm
theorem sent_ask (m : Bool) (z : Γ.Z) (k : Γ.V z → Prog (Empty ⊕ Γ.Z) (Two Nothing Γ.V) β) :
    sent Γ watch look ask m (.ask (.inr z) k) = (route watch look ask (z, m)).bind fun y => sent Γ watch look ask m (k y) := rfl
theorem sent_map {γ : Type} (m : Bool) (f : β → γ) (t : Prog (Empty ⊕ Γ.Z) (Two Nothing Γ.V) β) :
    sent Γ watch look ask m (f <$> t) = f <$> sent Γ watch look ask m t := by
  simp only [Law.map_eq, sent, bit, raise, via_bind]; rfl
variable {a c : G → Bool}
theorem plain_sent (one : ∀ z, ∃ g, ∃ e : RG g → Γ.V z, a g ∧ ask z = .ask (.inl g) fun r => .ret (e r)) {j k : ℕ}
    {t : Prog (Empty ⊕ Γ.Z) (Two Nothing Γ.V) β} (h : Weigh (fun _ => false) j t k) :
    Law.Plain (Sum.elim a fun _ => true) (sent Γ watch look ask false t) k := by
  induction t generalizing k with
  | ret b => trivial
  | draw p f ih => exact h
  | ask x f ih =>
    rcases x with e | z
    · exact e.elim
    · rw [sent_ask, route]; split_ifs with w b
      · cases b
      · obtain ⟨g, e, hg, eq⟩ := one z
        rw [eq]; exact ⟨hg, h.1, fun r => ih _ (h.2 _)⟩
      · exact ⟨rfl, h.1, fun r => ih _ (h.2 _)⟩
theorem spends_sent (one : ∀ z, ∃ g, ∃ e : RG g → Γ.V z, look z = .ask (.inl g) fun r => .ret (e r))
    {t : Prog (Empty ⊕ Γ.Z) (Two Nothing Γ.V) β} {n : ℕ} {P : β → ℕ → Prop} (mono : ∀ b i j, i ≤ j → P b i → P b j)
    (h : Law.Spends (onSide watch) t n P) : Law.Spends (onBelow c) (sent Γ watch look ask true t) n P := by
  have up : ∀ (u : Prog (G ⊕ Γ.Z) (Two RG Γ.V) β) i j, i ≤ j → Law.Spends (onBelow c) u i P → Law.Spends (onBelow c) u j P :=
    fun u i j l s => by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
      exact (s.add d).imp fun b m ⟨i, p, e⟩ => mono b i m (by omega) p
  induction t generalizing n with
  | ret b => exact h
  | draw p f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    rcases x with e | z
    · exact e.elim
    · obtain ⟨h1, h2⟩ := h
      rw [sent_ask, route]; split_ifs with w b
      · obtain ⟨g, e, eq⟩ := one z
        simp only [Sum.elim_inr, w, Bool.toNat_true] at h1 h2
        rw [eq]
        exact ⟨(Bool.toNat_le _).trans h1, fun r => up _ _ _ (Nat.sub_le_sub_left (Bool.toNat_le _) _) (ih _ (h2 _))⟩
      · exact absurd rfl b
      · simp only [Sum.elim_inr, w, Bool.toNat_false] at h2
        exact ⟨Nat.zero_le _, fun r => ih _ (h2 r)⟩
theorem mine_mono {I' Q' α' : Type} {R' : Q' → Type} (L : Layer I R α I' R' α') (d : Q' ⊕ L.Z → Bool) (p : Prog Q R α)
    (s : L.σ) (i j : ℕ) (l : i ≤ j) (h : L.Mine o d p s i) : L.Mine o d p s j := by
  induction p generalizing s i j with
  | ret b => exact Law.calls_mono h l
  | draw q k ih => exact fun b hb => ih b s i j l (h b hb)
  | ask x k ih =>
    unfold Layer.Mine at h ⊢; split_ifs at h ⊢
    · exact fun r => ih r s i j l (h r)
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le l
      exact (h.add e).imp fun r m ⟨i, p, e⟩ => ih _ _ i m (by omega) p
theorem fits_spying (oneAsk : ∀ z, ∃ g, ∃ e : RG g → Γ.V z, a g ∧ ask z = .ask (.inl g) fun r => .ret (e r))
    (oneLook : ∀ z, ∃ g, ∃ e : RG g → Γ.V z, look z = .ask (.inl g) fun r => .ret (e r)) {A : I → Prog Q R α} {k n : ℕ}
    (pro : Γ.Profile o (fun _ => false) fun _ => k) (own : Γ.Own o (onSide watch) A n) (s₀ : Γ.σ) :
    (relayOf (spying Γ o watch look ask) s₀).Fits (Frame.mark o) a c (framed A) k n := by
  refine fits_relayOf _ _ (fun x s hx => ?_) fun _ => ?_
  · obtain ⟨f, e, w⟩ := pro x s hx
    refine ⟨sent Γ watch look ask false f, plain_sent Γ watch look ask oneAsk (w 0), ?_⟩
    show sent Γ watch look ask (!o x) (Γ.host x s) = _
    rw [hx, e, sent_map]; rfl
  · have all : ∀ (p : Prog Q R α) s m, Γ.Mine o (onSide watch) p s m → (spying Γ o watch look ask).Mine o (onBelow c) p s m := by
      intro p
      induction p with
      | ret b => exact fun s m h => Law.calls_iff.2 (spends_sent Γ watch look ask oneLook (fun _ _ _ _ h => h) (Law.calls_iff.1 h))
      | draw q f ih => exact fun s m h b hb => ih b s m (h b hb)
      | ask x f ih =>
        intro s m h
        unfold Layer.Mine at h; split_ifs at h with hx
        · exact (if_pos hx).mpr fun r => ih r s m (h r)
        · refine (if_neg hx).mpr ?_
          show Law.Spends _ (sent Γ watch look ask (!o x) (Γ.host x s)) _ _
          rw [Bool.not_eq_true] at hx; rw [hx]
          exact spends_sent Γ watch look ask oneLook (fun r i j => mine_mono o _ _ _ _ i j) (h.imp fun r m => ih _ _ m)
    exact spends_sent Γ watch look ask oneLook (fun r i j => mine_mono o _ _ _ _ i j) ((own ()).imp fun r m => all _ _ m)
end Common.Hop.Rule
