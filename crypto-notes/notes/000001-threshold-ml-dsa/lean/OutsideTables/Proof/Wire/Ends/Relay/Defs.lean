import OutsideTables.Proof.Wire.Ends.Inv

/-! # The translator's code on both sides: what it reads, and the true values on the board -/
noncomputable section
namespace OutsideTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Position Fp statistic index)
variable {p : Profile} {R : Rings p}

/-- The host answers the translator's own oracles by the function `o`, and keeps its state. -/
def Owns {Q τ : Type} {A : Q → Type} (o : (z : Own R) → z.Val) (G : (x : Q ⊕ Own R) → τ → PMF (Two A Own.Val x × τ)) : Prop :=
  ∀ z t, G (.inr z) t = .pure (o z, t)
/-- Two desks agree in what the code reads under a label. -/
def Like (W W' : Desk R) (l : Label R) : Prop := W.key = W'.key ∧ (∀ n, n = l.position.attempt ∨ n = l.position.kit →
    (∀ l', l ≠ .list l') → W.book.orders n.unpair.1 = W'.book.orders n.unpair.1 ∧ W.naming n.unpair.1 = W'.naming n.unpair.1) ∧
  W.naming l.listing.coin.unpair.1 = W'.naming l.listing.coin.unpair.1
/-- The message of `j` completes the label. -/
def Last (Cs : Finset p.Holder) (M : Notes R) (j : p.Holder) (l : Label R) : Prop := j ∉ M.who l ∧ (l.listing.signers \ Cs).erase j ⊆ M.who l

/-- **`fake` on two hosts.** The release is asked only at a last Answer on the true number. -/
def FakePair : Prop := ∀ (p : Profile) (R : Rings p) (C : Finset p.Helper) (Cs : Finset p.Holder) (Q Q' τ τ' σ σ' : Type) (A : Q → Type) (A' : Q' → Type)
  (o : (z : Own R) → z.Val) (G : (x : Q ⊕ Own R) → τ → PMF (Two A Own.Val x × τ)) (G' : (x : Q' ⊕ Own R) → τ' → PMF (Two A' Own.Val x × τ'))
  (W W' : Desk R) (M : Notes R) (I : Name → Vec 6 Fq) (j : p.Holder) (l : Label R) (e e' : Seeds p) (v v' : Fp)
  (f : σ → Making R Q A (Option (Vec 5 Fq) × σ)) (f' : σ' → Making R Q' A' (Option (Vec 5 Fq) × σ')) (s : σ) (s' : σ') (t : τ) (t' : τ')
  (Φ : σ × τ → σ' × τ' → Prop), Owns o G → Owns o G' → Like W W' l → (Last Cs M j l → (∃ l', l = .list l') → e = e') →
  (Last Cs M j l → (∃ l' i π, l = .mask l' i π) ∨ (∃ l' i π w y, l = .answer l' i π w y) → v = v') → Φ (s, t) (s', t') →
  (Last Cs M j l → (∃ l' i π y, l = .answer l' i π v' y) →
    Coupled (fun a b => a.1.1 = b.1.1 ∧ Φ (a.1.2, a.2) (b.1.2, b.2)) 1 0 (lawWith G (f s) t) (lawWith G' (f' s') t')) →
  Coupled (fun a b => a.1.1 = b.1.1 ∧ a.1.2.1 = { b.1.2.1 with image := I } ∧ Φ (a.1.2.2, a.2) (b.1.2.2, b.2) ∧
      b.1.2.1 = { M with who := update M.who l (insert j (M.who l)), sent := b.1.2.1.sent, set := b.1.2.1.set }) 1 0
    (lawWith G (fake C Cs W { M with image := I } j l e v f s) t) (lawWith G' (fake C Cs W' M j l e' v' f' s') t')
/-- **`handing` on two hosts.** -/
def HandPair : Prop := ∀ (p : Profile) (R : Rings p) (C : Finset p.Helper) (Cs : Finset p.Holder) (Q Q' τ τ' : Type) (A : Q → Type) (A' : Q' → Type)
  (o : (z : Own R) → z.Val) (G : (x : Q ⊕ Own R) → τ → PMF (Two A Own.Val x × τ)) (G' : (x : Q' ⊕ Own R) → τ' → PMF (Two A' Own.Val x × τ'))
  (W W' : Desk R) (M : Notes R) (I : Name → Vec 6 Fq) (a : p.Helper) (b : Name) (x : Order p) (t : τ) (t' : τ'),
  Owns o G → Owns o G' → W.handed = W'.handed → (∀ i < x.attempts, I (nameOf b i) = M.image (nameOf b i)) →
  Coupled (fun r r' => r.1.1 = r'.1.1 ∧ r.1.2 = { r'.1.2 with image := I } ∧ r.2 = t ∧ r'.2 = t' ∧
      r'.1.2 = { M with terms := r'.1.2.terms, given := update M.given b (update (M.given b) a (some r'.1.1.sealed)) }) 1 0
    (lawWith G (handing C Cs W { M with image := I } a b x) t) (lawWith G' (handing C Cs W' M a b x) t')
/-- **Reads of `G` and of rows are fixed values.** -/
def ReadPair : Prop := ∀ (p : Profile) (R : Rings p) (Q τ : Type) (A : Q → Type) (o : (z : Own R) → z.Val)
  (G : (x : Q ⊕ Own R) → τ → PMF (Two A Own.Val x × τ)) (M : Notes R) (t : τ), Owns o G →
  (∀ z, lawWith G (mine z) t = .pure (o z, t)) ∧ (∀ z, lawWith G (M.read z) t = .pure ((M.set z).getD (o (.oracle z)), t)) ∧
  (∀ z a, lawWith G (rowsOf z a) t = .pure (fun k => if k.group = z.group ∧ a ∈ R.senders z k then o (.rows z) a k else 0, t)) ∧
  (∀ (β : Type) (n : ℕ) (f : Fin n → Making R Q A β) (v : Fin n → β), (∀ i, lawWith G (f i) t = .pure (v i, t)) → lawWith G (each n f) t = .pure (v, t)) ∧
  ∀ (β : Type) (z : Seeds p) (n : Name) (k : (p.Place → Long) → β) (c : p.Place → Long),
    (∀ y, c y = (M.set (.commit n (p.keeper (.coin n) y) (z y))).getD (o (.oracle (.commit n (p.keeper (.coin n) y) (z y))))) →
    lawWith G (M.reads z n k) t = .pure ((k c, { M with log := M.log.notes n (p.keeper (.coin n)) z c (List.finRange _) }), t)
/-- **The true values on the board** are those of the vault, and its desk is like the desk of the caller. -/
def Values : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (ε ε' : ℝ) (key : Key) (s : State R) (B : Board R),
  Fine C C' Cs R ε ε' → Inv C Cs cap key s B →
  (∀ j l, .list l ∈ s.desk.book.called j → Like B.desk s.desk (.list l) ∧ ∀ i < l.positions.length, let x := l.at i
    x.attempt ∈ s.desk.book.committed ∧ (∀ l' : Label R, l'.listing = l → l'.position = x → Like B.desk s.desk l') ∧
    (∀ π, B.number l i π = statistic key.2 (s.vault.items.nonces x.attempt) π.chal + (s.vault.items.kits x.kit).mask) ∧
    (∀ v, B.Passes x.kit v ↔ (s.vault.items.kits x.kit).Passes .three (index p.seeds v)) ∧
    ∀ c, B.response x.attempt c = modq (∑ a, s.noise x.attempt a).1 + modq (scale c key.2.1)) ∧
  ∀ a b x ν, s.desk.book.key ≠ none → B.jobs b = none → ∀ i < x.attempts,
    (B.withJob b (jobOf key s b x ν)).image (nameOf b i) = image key.1.2 (∑ a, s.noise (nameOf b i) a) ∧ (a, b) ∉ s.desk.handed

end OutsideTables.Wire.Ends
