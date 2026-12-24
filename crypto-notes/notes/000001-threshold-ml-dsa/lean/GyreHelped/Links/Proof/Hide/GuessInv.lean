import GyreHelped.Links.Proof.Hide.GuessWp
/-! # The invariant of the symbolic service with unmade MACs skipped -/
noncomputable section
namespace GyreHelped.Links.Hide
open Classical Function Common Common.Channels Net
variable [Slots] {N : Net} {κ : Capsule Key} (z : Kem.Seeds κ (N.Pair Slots.n) (N.Link Slots.n))

/-- The ciphertext of the link from `a` to `b`. -/
def lct (r : Fin Slots.n) (f : Bool) (a b : N.P) : Option κ.CT := (N.link r f a b).map (ct z)
/-- The hidden key under which a MAC of step 2 goes, from the ciphertexts that name it. -/
def linkKey (r : N.R) (σ : Fin Slots.n) (a b : N.P) (n : Option (κ.CT × κ.CT)) : GK N :=
  if n.map (·.1) = lct z σ false a b then (if n.map (·.2) = lct z σ false b a then shared r false a b else ((r, false, a, b), true))
  else ((r, false, b, a), true)
/-- The key of an honest pair, or of a party with itself. -/
def pairVal (ρ : Ix N → Key) (k : GK N → Key) (r : N.R) (f : Bool) (a b : N.P) : Key :=
  if a = b then ρ (seedIx r f a) else k (shared r f a b)
/-- The input names a corrupt party. -/
def Foreign : Raw N κ → Prop
  | .pair _ _ a b .. | .link _ _ a b .. | .use _ a b _ | .tag _ a b _ => a ∉ N.honest ∨ b ∉ N.honest
  | .nonce .. => False
/-- The end and pass of a read that an end makes once: the read that forms its key (`false`), and the MAC of step 2 that it
makes in the first pass or tests in the second (`true`); or the number of a nonce. -/
def Read.endOf : Read N κ → Option ((EndIx N × Bool) ⊕ ℕ)
  | .key e .. | .gk e .. => some (.inl (e, false))
  | .pub (.pair f r a b ..) false => some (.inl (if a ∈ N.honest then (r, f, a, b) else (r, f, b, a), false))
  | .link (.endKey e) r a b .. => some (.inl (if e.2.2.1 = a then (r, false, a, b) else (r, true, b, a), true))
  | .nonce _ _ _ n _ => some (.inr n)
  | _ => none
/-- What such a read fixes. -/
def Read.core : Read N κ → Read N κ ⊕ Option (κ.CT × κ.CT) | .link _ _ _ _ n .. => .inr n | x => .inl x
def Read.asked : Read N κ → Bool | .pub _ b => b | _ => false
/-- A well-formed entry of the log. -/
def Good (τ : N.R → Option (Fin Slots.n)) (used : List (N.R × N.P × N.P × (N.Y ⊕ N.Z))) (l : List (N.R × N.P × Key)) : Read N κ × Hd N → Prop
  | (.pub x b, _) => b = true ∨ Foreign x
  | (.key e m t, _) => e.2.2.1 ∈ N.honest ∧ e.2.2.2 ∉ N.honest ∧ (∃ v, m = .val v) ∧ ∃ x, t = .var (.inl x)
  | (.gk e m t h, _) => ∃ σ, τ e.1 = some σ ∧ ∃ x c, N.link σ e.2.1 e.2.2.1 e.2.2.2 = some x ∧ m = secSym z x ∧
      t = openSym z (N.pair σ e.2.1 e.2.2.1) c ∧ h = handle z e.2.1 e.1 σ e.2.2.1 e.2.2.2 (some x) c
  | (.link K r a b n .., h) => a ∈ N.honest ∧ b ∈ N.honest ∧ a ≠ b ∧ ∃ σ, τ r = some σ ∧
      (∀ ρ k, K.eval ρ (h.keys k) = k (linkKey z r σ a b n)) ∧
      (K = .endKey (r, false, a, b) ∧ n.map (·.1) = lct z σ false a b ∨ K = .endKey (r, false, b, a) ∧ n.map (·.2) = lct z σ false b a)
  | (.use K r a b y, h) => a ∈ N.honest ∧ b ∈ N.honest ∧ (r, a, b, .inl y) ∈ used ∧
      ∀ ρ k, K.eval ρ (h.keys k) = pairVal ρ k r (!N.lasting (.inl y)) a b
  | (.tag K r a b y, h) => a ∈ N.honest ∧ b ∈ N.honest ∧ (r, a, b, .inr y) ∈ used ∧
      ∀ ρ k, K.eval ρ (h.keys k) = pairVal ρ k r (!N.lasting (.inr y)) a b
  | (.nonce K a s n _, _) => ∃ r, K = .var (seedIx r false a) ∧ l.reverse[n]? = some (r, a, s)
variable {z}
theorem Good.mono {τ used used' l l'} (hu : ∀ x ∈ used, x ∈ used') (hl : ∀ (n : ℕ) x, l.reverse[n]? = some x → l'.reverse[n]? = some x)
    {x : Read N κ × Hd N} (h : Good z τ used l x) : Good z τ used' l' x := by
  obtain ⟨a, hd⟩ := x
  cases a <;> simp only [Good] at h ⊢
  · exact h
  · exact h
  · exact h
  · exact h
  · exact ⟨h.1, h.2.1, hu _ h.2.2.1, h.2.2.2⟩
  · exact ⟨h.1, h.2.1, hu _ h.2.2.1, h.2.2.2⟩
  · exact h.imp fun r e => ⟨e.1, hl _ _ e.2⟩
theorem Good.later {τ τ' used l} (hτ : ∀ r σ, τ r = some σ → τ' r = some σ) {x : Read N κ × Hd N} (h : Good z τ used l x) :
    Good z τ' used l x := by
  obtain ⟨a, hd⟩ := x
  cases a <;> simp only [Good] at h ⊢ <;> first
    | exact h
    | exact h.imp fun σ c => ⟨hτ _ σ c.1, c.2⟩
    | exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.imp fun σ c => ⟨hτ _ σ c.1, c.2⟩⟩
/-- The numbers under which runs started. -/
abbrev SBook.τ (s : SBook N κ) : N.R → Option (Fin Slots.n) := N.slot Slots.n s.1.started
/-- The end has formed its key of that pass. -/
def pastAt (g : Bool) : End N κ → Prop
  | .idle | .first _ => False
  | .second .. => g = false
  | _ => True
def Past (b : Ends N κ) (e : EndIx N) : Prop := pastAt e.2.1 (b e.1 e.2.2.1)
/-- The read can no longer be made. -/
def Spent (s : SBook N κ) : (EndIx N × Bool) ⊕ ℕ → Prop | .inl e => Past s.1.ends e.1 | .inr n => n < s.2.length
variable (z)
/-- What an end's state says of the ciphertexts and the hidden keys. -/
def EndOk (τ : N.R → Option (Fin Slots.n)) (hd : Hd N) (r : N.R) (a : N.P) : End N κ → Prop
  | .idle => True
  | .first sent => a ∈ N.honest ∧ ∃ σ, τ r = some σ ∧ ∀ p ∈ N.honest, p ≠ a → (sent p).map (·.1) = lct z σ false a p
  | .second _ names .. => a ∈ N.honest ∧ ∃ σ, τ r = some σ ∧ ∀ p ∈ N.honest, p ≠ a → ∃ c, (names p).map (·.1) = lct z σ false a p ∧
      (names p).map (·.2) = some c ∧ hd (r, false, a, p) = some (handle z false r σ a p (N.link σ false a p) c)
  | .linked .. => a ∈ N.honest ∧ ∀ p ∈ N.honest, p ≠ a → ∀ f, hd (r, f, a, p) = some (shared r f a p)
  | .failed => True
/-- What a MAC of step 2 that was made says. -/
def MadeOk (τ : N.R → Option (Fin Slots.n)) : Hidden N κ → Prop
  | .link r a b n e e' c => ∃ σ, τ r = some σ ∧ n.map (·.1) = lct z σ false a b ∧ e = (z.keys (some σ, a)).1 ∧
      (e' = (z.keys (some σ, b)).1 → lct z σ true a b = some c)
  | _ => True
structure Inv (s : SBook N κ) (u : Marks N κ) : Prop where
  ends : ∀ r a, EndOk z s.τ u.1 r a (s.1.ends r a)
  made : ∀ w ∈ s.1.made, MadeOk z s.τ w
  count : s.1.nonces = s.2.length
  good : ∀ x ∈ u.2, Good z s.τ s.1.used s.2 x
  past : ∀ x ∈ u.2, ∀ e ∈ x.1.endOf, Spent s e
  uniq : ∀ x ∈ u.2, ∀ y ∈ u.2, ∀ e ∈ x.1.endOf, y.1.endOf = some e → x.1.core = y.1.core
/-- The count of the adversary's reads. -/
def asks (u : Marks N κ) : ℕ := u.2.countP fun x => x.1.asked
/-- The notes grew by entries in `G` that are not the adversary's, and the keys changed only in `E`. -/
structure Ext (G : Read N κ → Hd N → Prop) (E : EndIx N → Prop) (u u' : Marks N κ) : Prop where
  log : ∀ x ∈ u'.2, x ∈ u.2 ∨ G x.1 x.2
  keys : ∀ e, ¬ E e → u'.1 e = u.1 e
  asks : asks u' = asks u
variable {z} {G : Read N κ → Hd N → Prop} {E : EndIx N → Prop} {u u' : Marks N κ}
theorem Ext.refl : Ext G E u u := ⟨fun _ h => .inl h, fun _ _ => rfl, rfl⟩
theorem Ext.rd (h : Ext G E u u') {a : Read N κ} (ha : G a u'.1) (hq : a.asked = false) (hk : ∀ e m t g, a = .gk e m t g → E e) :
    Ext G E u (note u' (.inl a)) := by
  have e2 : (note u' (.inl a)).2 = (a, u'.1) :: u'.2 := by cases a <;> rfl
  refine ⟨fun x hx => ?_, fun e he => ?_, ?_⟩
  · rw [e2] at hx; rcases List.mem_cons.1 hx with rfl | hx; exacts [.inr ha, h.log x hx]
  · rw [← h.keys e he]
    cases a <;> try rfl
    exact update_of_ne (fun c => he (by rw [c]; exact hk _ _ _ _ rfl)) _ _
  · rw [← h.asks, Hide.asks, e2, List.countP_cons]; simp [hq, Hide.asks]
theorem Ext.skip (h : Ext G E u u') {a : Read N κ} (ha : G a u'.1) (hq : a.asked = false) : Ext G E u (note u' (.inr a)) :=
  ⟨fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exacts [.inr ha, h.log x hx], h.keys, by
    rw [← h.asks]; simp [Hide.asks, note, List.countP_cons, hq]⟩
theorem put_here (b : Ends N κ) (r a e) : b.put r a e r a = e := by simp [Ends.put]
theorem put_other (b : Ends N κ) {r a r' a'} (e) (h : ¬ (r' = r ∧ a' = a)) : b.put r a e r' a' = b r' a' := by
  unfold Ends.put
  by_cases hr : r' = r
  · subst hr; rw [update_self, update_of_ne fun c => h ⟨rfl, c⟩]
  · rw [update_of_ne hr]
theorem EndOk.congr {τ} {hd hd' : Hd N} {r a} {e : End N κ} (h : EndOk z τ hd r a e) (k : ∀ f p, hd' (r, f, a, p) = hd (r, f, a, p)) :
    EndOk z τ hd' r a e := by
  cases e <;> simp only [EndOk, k] at h ⊢ <;> exact h
theorem EndOk.later {τ τ'} {hd : Hd N} {r a} {e : End N κ} (h : EndOk z τ hd r a e) (hτ : ∀ r σ, τ r = some σ → τ' r = some σ) :
    EndOk z τ' hd r a e := by
  cases e <;> first | exact h | exact ⟨h.1, h.2.imp fun σ c => ⟨hτ _ σ c.1, c.2⟩⟩
theorem MadeOk.later {τ τ'} {w : Hidden N κ} (h : MadeOk z τ w) (hτ : ∀ r σ, τ r = some σ → τ' r = some σ) : MadeOk z τ' w := by
  cases w <;> first | exact h | exact h.imp fun σ c => ⟨hτ _ σ c.1, c.2⟩
/-- A step that forms no key and leaves the ends as they are. -/
theorem Inv.quiet {s s' : SBook N κ} (h : Inv z s u) (he : s'.1.ends = s.1.ends) (hm : ∀ w ∈ s'.1.made, w ∈ s.1.made ∨ MadeOk z s.τ w)
    (hc : s'.1.nonces = s'.2.length) (hu : ∀ x ∈ s.1.used, x ∈ s'.1.used)
    (hl : s'.2 = s.2) (hlog : ∀ x ∈ u'.2, x ∈ u.2 ∨ Good z s.τ s'.1.used s'.2 x ∧ x.1.endOf = none) (hk : u'.1 = u.1)
    (hs : s'.τ = s.τ := by rfl) : Inv z s' u' where
  ends := by rw [he, hk, hs]; exact h.ends
  made w hw := hs ▸ (hm w hw).elim (h.made w) id
  count := hc
  good x hx := hs ▸ (hlog x hx).elim (fun m => (h.good x m).mono hu fun _ _ c => hl ▸ c) (·.1)
  past x hx e e1 := by
    rcases hlog x hx with m | m
    · have := h.past x m e e1
      cases e <;> simp only [Spent, he, hl] at this ⊢ <;> exact this
    · rw [m.2] at e1; cases e1
  uniq x hx y hy e e1 e2 := by
    rcases hlog x hx with m | m
    · rcases hlog y hy with m' | m'
      · exact h.uniq x m y m' e e1 e2
      · rw [m'.2] at e2; cases e2
    · rw [m.2] at e1; cases e1
/-- A step of the end of `a` in run `r`, which may form its keys of pass `f` by the reads `kr`. -/
theorem Inv.step {s s' : SBook N κ} (h : Inv z s u) {r a f} {e : End N κ} {kr : N.P → Bool → Read N κ ⊕ Option (κ.CT × κ.CT)} (he : s'.1.ends = s.1.ends.put r a e)
    (hm : ∀ w ∈ s'.1.made, w ∈ s.1.made ∨ MadeOk z s.τ w) (hc : s'.1.nonces = s.1.nonces) (hu : s'.1.used = s.1.used) (hl : s'.2 = s.2)
    (hx : Ext (fun x hd => Good z s.τ s.1.used s.2 (x, hd) ∧ (x.endOf = none ∨ ∃ p t, x.core = kr p t ∧ x.endOf = some (.inl ((r, f, a, p), t))))
      (fun e => e.1 = r ∧ e.2.2.1 = a) u u')
    (hok : EndOk z s.τ u'.1 r a e) (grow : ∀ g p, Past s.1.ends (r, g, a, p) → Past s'.1.ends (r, g, a, p))
    (fresh : ∀ p, ¬ Past s.1.ends (r, f, a, p) ∧ Past s'.1.ends (r, f, a, p)) (hs : s'.τ = s.τ := by rfl) :
    Inv z s' u' := by
  have pg : ∀ e', Past s.1.ends e' → Past s'.1.ends e' := fun ⟨r', g, a', p⟩ hp => by
    by_cases c : r' = r ∧ a' = a
    · obtain ⟨rfl, rfl⟩ := c; exact grow g p hp
    · unfold Past at hp ⊢; rwa [he, put_other _ _ c]
  have new : ∀ x ∈ u'.2, x ∉ u.2 → ∀ e' ∈ x.1.endOf, ∃ p t, x.1.core = kr p t ∧ e' = .inl ((r, f, a, p), t) := fun x m n e' e1 => by
    rcases ((hx.log x m).resolve_left n).2 with c | ⟨p, t, c1, c2⟩
    · rw [c] at e1; cases e1
    · exact ⟨p, t, c1, by rw [c2] at e1; exact (Option.some.inj e1).symm⟩
  refine ⟨fun r' a' => ?_, fun w hw => hs ▸ (hm w hw).elim (h.made w) id, by rw [hc, hl, h.count], fun x m => ?_, fun x m e' e1 => ?_,
    fun x m y m' e' e1 e2 => ?_⟩
  · by_cases c : r' = r ∧ a' = a
    · obtain ⟨rfl, rfl⟩ := c; rw [he, put_here, hs]; exact hok
    · rw [he, put_other _ _ c, hs]; exact (h.ends r' a').congr fun g p => hx.keys _ c
  · rw [hu, hl, hs]; exact (hx.log x m).elim (h.good x) (·.1)
  · by_cases o : x ∈ u.2
    · have := h.past x o e' e1
      cases e'
      · exact pg _ this
      · simpa only [Spent, hl] using this
    · obtain ⟨p, t, -, rfl⟩ := new x m o e' e1; exact (fresh p).2
  · by_cases o : x ∈ u.2 <;> by_cases o' : y ∈ u.2
    · exact h.uniq x o y o' e' e1 e2
    · obtain ⟨p, t, -, rfl⟩ := new y m' o' e' e2; exact ((fresh p).1 (h.past x o _ e1)).elim
    · obtain ⟨p, t, -, rfl⟩ := new x m o e' e1; exact ((fresh p).1 (h.past y o' _ e2)).elim
    · obtain ⟨p, t, c, rfl⟩ := new x m o e' e1
      obtain ⟨p', t', c', e3⟩ := new y m' o' _ e2
      cases e3; rw [c, c']
end GyreHelped.Links.Hide
