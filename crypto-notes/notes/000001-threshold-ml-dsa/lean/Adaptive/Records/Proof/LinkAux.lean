import Adaptive.Records.Statement.Link
import Adaptive.Records.Proof.Step
/-! # Cards and capsules under logged signatures -/
noncomputable section
namespace Adaptive.Records
open Classical Common Function Tables Net Link
open scoped ENNReal
variable {G I α K S T β γ : Type} {RG : G → Type} {N : Net G RG I α} [Fintype T] [Nonempty T] {L : Link N K S T}
abbrev Keys (L : Link N K S T) := L.box.State × L.Γ.Book L.n
abbrev Setting (L : Link N K S T) := Prog L.Aux (Aux.Reply L)

/-- The answers of own as distributions. -/
def ownLaw : (x : L.Aux) → Keys L → PMF (x.Reply L × Keys L)
  | .sig .keys, s => .pure (fun j => (s.2.key j).1, s)
  | .sig (.sign j m), s => (L.Γ.sign (s.2.key j).2 m).map fun y => (y, s.1, { s.2 with signed := (j, m) :: s.2.signed })
  | .sig (.check j m t), s => .pure (L.Γ.checks (s.2.key j).1 m t ∧ ¬ (True ∧ s.2.Forged j m t), s)
  | .sig (.show j), s => .pure ((s.2.key j).2, s.1, { s.2 with shown := insert j s.2.shown })
  | .coins e, s => .pure (s.1.coins.2 e, { s.1 with seen := insert e s.1.seen }, s.2)
  | .seed e, s => .pure (s.1.coins.1 e, { s.1 with seen := s.1.seen ∪ {e' | e' = e} }, s.2)
theorem mean_own {X τ : Type} {RX : X → Type} (g : (x : X) → τ → PMF (RX x × τ)) (x : L.Aux) (s : Keys L) (t : τ) (F) :
    mean (lawWith g (own x s) t) F = mean (ownLaw x s) fun r => F (r, t) := by
  rcases x with (_ | _ | _ | _) | _ | _ <;>
    simp only [own, ownLaw, Scheme.serve, Scheme.serveBy, mean_lawWith_map, mean_lawWith_pure, mean_pure, mean_map, mean_lawWith_sample]
theorem mean_served {X τ : Type} {RX : X → Type} (g : (x : X) → τ → PMF (RX x × τ)) (p : Setting L β) (s : Keys L) (t : τ) (F) :
    mean (lawWith g (p.serve own s) t) F = mean (lawWith ownLaw p s) fun r => F (r, t) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => simp only [serve_pure, mean_lawWith_pure]
  | hs β l k ih => simp only [serve_seq, serve_sample, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_sample, ih]
  | hc x k ih => simp only [serve_seq, serve_call, mean_lawWith_seq, mean_own, ih, lawWith_call]

/-- Each end of the run of p from s meets P. -/
def Ends (p : Setting L β) (s : Keys L) (P : β → Keys L → Prop) : Prop := ∀ r ∈ (lawWith ownLaw p s).support, P r.1 r.2
variable {s : Keys L} {P : β → Keys L → Prop}
theorem ends_pure {a : β} (h : P a s) : Ends (pure a) s P := fun r m => by rw [mem_lawWith_pure.1 m]; exact h
theorem ends_bind {p : Setting L γ} {f : γ → Setting L β} {P' : γ → Keys L → Prop} (h : Ends p s P')
    (hf : ∀ a s', P' a s' → Ends (f a) s' P) : Ends (p >>= f) s P := fun r m =>
  let ⟨x, a, b⟩ := mem_lawWith_seq.1 m; hf _ _ (h x a) r b
theorem ends_map {p : Setting L γ} {f : γ → β} (h : Ends p s fun a => P (f a)) : Ends (f <$> p) s P := fun r m => by
  obtain ⟨x, a, rfl⟩ := mem_lawWith_map.1 m; exact h x a
theorem ends_aux {x : L.Aux} {P : x.Reply L → Keys L → Prop} (h : ∀ r ∈ (ownLaw x s).support, P r.1 r.2) : Ends (aux x) s P :=
  fun r m => h r (by rwa [aux, lawWith_call] at m)
theorem ends_mono {p : Setting L β} {P' : β → Keys L → Prop} (h : Ends p s P') (i : ∀ a s, P' a s → P a s) : Ends p s P :=
  fun r m => i _ _ (h r m)

/-- An end of the pair has fallen. -/
def Open (fell : N.P → Prop) (e : L.E) : Prop := fell (L.who (L.lo e)) ∨ fell (L.who (L.hi e))
/-- Only secrets of fallen parties have been shown, and only the pair's own key and ciphertext have been signed, unless
its low end fell. -/
structure Safe (fell : N.P → Prop) (pub : L.box.Public) (s : Keys L) : Prop where
  same : s.1.pub = pub
  seen : ∀ e ∈ s.1.seen, Open fell e
  shown : ∀ j ∈ s.2.shown, fell (L.who j)
  cards : ∀ j e ek, (j, L.text (.card e ek)) ∈ s.2.signed → ek = pub.1 e
  caps : ∀ j e ek ct, (j, L.text (.capsule e ek ct)) ∈ s.2.signed → ct = pub.2 e ∨ fell (L.who (L.lo e))
variable {fell fell' : N.P → Prop} {pub : L.box.Public}
theorem Safe.mono (h : Safe fell pub s) (l : ∀ p, fell p → fell' p) : Safe fell' pub s :=
  ⟨h.same, fun e m => (h.seen e m).imp (l _) (l _), fun j m => l _ (h.shown j m), h.cards,
    fun j e ek ct m => (h.caps j e ek ct m).imp_right (l _)⟩
theorem Safe.signs (h : Safe fell pub s) (j) (t : Text L.E L.EK L.CT) (a : ∀ e ek, t = .card e ek → ek = pub.1 e)
    (b : ∀ e ek ct, t = .capsule e ek ct → ct = pub.2 e ∨ fell (L.who (L.lo e))) :
    Ends (aux (.sig (.sign j (L.text t)))) s fun _ s => Safe fell pub s := ends_aux fun r m => by
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  exact ⟨h.same, h.seen, h.shown,
    fun j e ek m => (List.mem_cons.1 m).elim (fun x => a e ek (L.text_inj (congrArg Prod.snd x)).symm) (h.cards j e ek),
    fun j e ek ct m => (List.mem_cons.1 m).elim (fun x => b e ek ct (L.text_inj (congrArg Prod.snd x)).symm) (h.caps j e ek ct)⟩
theorem Safe.seed (h : Safe fell pub s) {e} (o : Open fell e) : Ends (aux (.seed e)) s fun _ s => Safe fell pub s :=
  ends_aux fun r m => by
    rw [(PMF.mem_support_pure_iff ..).1 m]
    exact ⟨h.same, fun e' m => m.elim (h.seen e') fun x => (show e' = e from x) ▸ o, h.shown, h.cards, h.caps⟩
theorem ends_vouched (h : Safe fell pub s) (j t x) :
    Ends (vouched fell j t x) s fun ok s' => s' = s ∧ (ok → fell (L.who j) ∨ (j, L.text t) ∈ s.2.signed) := by
  unfold vouched; split
  · next f => exact ends_pure ⟨rfl, fun _ => .inl f⟩
  · next f =>
    refine ends_aux fun r m => ?_
    rw [(PMF.mem_support_pure_iff ..).1 m]
    exact ⟨rfl, fun ok => .inr (by_contra fun n => ok.2 ⟨trivial, ok.1, fun a => f (h.shown j a), n⟩)⟩
/-- The secret that an end gets is the pair's own, or an end has fallen. -/
def Proper (fell : N.P → Prop) (pub : L.box.Public) (e : L.E) (y : L.CT × L.box.Place) : Prop :=
  (y.1 = pub.2 e ∧ (y.2 = .sent e ∨ y.2 = .got e)) ∨ (Open fell e ∧ ∃ k, y.2 = .str k)
theorem Safe.accept (h : Safe fell pub s) (e u) : Ends (accept fell pub e u) s fun o s => Safe fell pub s ∧
    ∀ y ∈ o, Proper fell pub e y ∧ (u.1.isLeft → y.1 = pub.2 e ∨ fell (L.who (L.lo e))) := by
  rcases u with ⟨⟨ek, c⟩ | ct, x⟩ <;> refine ends_bind (ends_vouched h _ _ _) ?_ <;> rintro ok _ ⟨rfl, v⟩
  · refine ends_pure ⟨h, ?_⟩
    split_ifs with ok ne
    · simp [Proper]
    · have f := (v ok).resolve_right fun m => ne (h.cards _ _ _ m)
      rintro _ ⟨rfl⟩; exact ⟨.inr ⟨.inl f, _, rfl⟩, fun _ => .inr f⟩
    · simp
  · split
    · exact ends_pure ⟨h, by simp⟩
    · next ok =>
      split
      · next eq => exact ends_pure ⟨h, by simp [Proper, eq]⟩
      · next ne =>
        have o : Open fell e := (v (not_not.1 ok)).elim .inr fun m => .inl ((h.caps _ _ _ _ m).resolve_left ne)
        exact ends_map (ends_mono (h.seed o) fun _ _ h => ⟨h, by rintro _ ⟨rfl⟩; exact ⟨.inr ⟨o, _, rfl⟩, by simp⟩⟩)
theorem Safe.admin (h : Safe fell pub s) (x : L.Admin) : Ends (admin fell pub x) s fun _ s => Safe fell pub s := by
  rcases x with e | ⟨e, ek, c, x⟩ | ⟨j, m⟩ | j | e | e
  · exact h.signs _ _ (by rintro _ _ ⟨⟩; rfl) (by rintro _ _ _ ⟨⟩)
  · refine ends_bind (h.accept _ _) ?_
    rintro (_ | y) s ⟨h, a⟩
    · exact ends_pure h
    · exact ends_map (h.signs _ _ (by rintro _ _ ⟨⟩) (by rintro _ _ _ ⟨⟩; exact (a y rfl).2 rfl))
  · exact h.signs _ _ (by rintro _ _ ⟨⟩) (by rintro _ _ _ ⟨⟩)
  · simp only [Link.admin]; split
    · next f =>
      refine ends_map (ends_aux fun r m => ?_)
      rw [(PMF.mem_support_pure_iff ..).1 m]
      exact ⟨h.same, h.seen, fun j' m => m.elim (fun x => x ▸ f) (h.shown j'), h.cards, h.caps⟩
    · exact ends_pure h
  · simp only [Link.admin]; split
    · next f => exact ends_map (h.seed (.inl f))
    · exact ends_pure h
  · simp only [Link.admin]; split
    · next f =>
      refine ends_map (ends_aux fun r m => ?_)
      rw [(PMF.mem_support_pure_iff ..).1 m]
      exact ⟨h.same, fun e' m => m.elim (fun x => x ▸ .inr f) (h.seen e'), h.shown, h.cards, h.caps⟩
    · exact ends_pure h
theorem joins_of {e : L.E} {u : L.Setup} {k : N.Slot S} (h : (k.src = u.mine e ∧ k.dst = u.peer e) ∨ (k.dst = u.mine e ∧ k.src = u.peer e)) :
    L.Joins e k := by
  unfold Setup.mine Setup.peer at h; unfold Joins
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> split <;> first | rfl | exact Sym2.eq_swap
theorem bare_iff {e : L.E} {k : N.Slot S} (h : L.Joins e k) : k.Bare fell ↔ Open fell e := by
  unfold Slot.Bare Open
  rcases Sym2.eq_iff.1 h with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
  exact or_comm
end Adaptive.Records
