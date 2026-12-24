import NunatakCores.Proof.Reader.Invariant
/-! # Runs beside the functionality with no rule, step by step -/
noncomputable section
namespace NunatakCores.Witness
open Classical Function Common Common.KeyOnly
variable {p : Profile} {Γ : Parties} {α β : Type} (Q : ℕ) (g : Bytes → Out) (key : Key)

/-- Each result of the code meets `Φ` with the last record and secrets. -/
def Ends (Φ : α → Seen p → Vault p → Prop) (c : Adversary p α) (s : Seen p) (V : Vault p) : Prop :=
  ∀ r ∈ (fixed (V := fun _ => Out) g (c.serve (keeper key) (s, V))).support, Φ r.1 r.2.1 r.2.2
/-- The host of `around`. -/
def signers : (x : Bytes ⊕ Call p Γ) → Book p Γ → Adversary p (Two (fun _ => Out) Call.Reply x × Book p Γ)
  | .inl x, B => (·, B) <$> hash x
  | .inr x, B => Book.step Q x B
theorem around_eq (A : Network p Γ α) : around Q A = A.serve (signers Q) {} := by
  unfold around; congr 1
/-- The same for a network with the signers around it. -/
def Net (Φ : α × Book p Γ → Seen p → Vault p → Prop) (A : Network p Γ α) (B : Book p Γ) (s : Seen p) (V : Vault p) : Prop :=
  Ends g key Φ (A.serve (signers Q) B) s V
def ask (x : Call p Γ) : Network p Γ x.Reply := call (R := Two (fun _ => Out) Call.Reply) (.inr x)

variable {Q g key} {s : Seen p} {V : Vault p}
theorem Ends.pure {Φ : α → Seen p → Vault p → Prop} {a : α} (h : Φ a s V) : Ends g key Φ (pure a) s V := fun r hr => by
  rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h
theorem Ends.seq {Φ : β → Seen p → Vault p → Prop} {c : Adversary p α} {f : α → Adversary p β}
    (h : Ends g key (fun a s V => Ends g key Φ (f a) s V) c s V) : Ends g key Φ (c >>= f) s V := fun r hr => by
  rw [serve_seq, fixed_seq] at hr
  obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  exact h b hb r hr
theorem Ends.hash {Φ : Out → Seen p → Vault p → Prop} {x} (h : Φ (g x) s V) : Ends g key Φ (hash x) s V := Ends.pure (g := g) (key := key) h
theorem Ends.vault {x : Ask p} {Φ : x.Reply → Seen p → Vault p → Prop} (hx : ∀ a, x ≠ .release a)
    (h : ∀ r ∈ (truly g key x s V).support, Φ (some r.1) (s.note x r.1) r.2) : Ends g key Φ (vault x) s V := fun r hr => by
  have e : fixed (V := fun _ => Out) g (keeper key (.inr x) (s, V)) =
      (truly g key x s V).map fun r => (some r.1, s.note x r.1, r.2) := by
    cases x with
    | release a => exact absurd rfl (hx a)
    | _ => exact fixed_fmap g _ _
  rw [NunatakCores.vault, serve_call, e] at hr
  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact h b hb
theorem Ends.release {a} {Φ : (Ask.release (p := p) a).Reply → Seen p → Vault p → Prop}
    (h : Φ (some (some (V.draw s a).release)) s V) : Ends g key Φ (NunatakCores.vault (.release a)) s V := Ends.pure (g := g) (key := key) h

variable {Φ : α × Book p Γ → Seen p → Vault p → Prop} {B : Book p Γ}
theorem Net.pure {a : α} (h : Φ (a, B) s V) : Net Q g key Φ (pure a) B s V := Ends.pure h
theorem Net.step {x : Call p Γ} {k : x.Reply → Network p Γ α}
    (h : Ends g key (fun o s V => Net Q g key Φ (k o.1) o.2 s V) (Book.step Q x B) s V) : Net Q g key Φ (ask x >>= k) B s V :=
  Ends.seq h
theorem Net.seq {Ψ : β × Book p Γ → Seen p → Vault p → Prop} {A : Network p Γ α} {k : α → Network p Γ β}
    (h : Net Q g key (fun o s V => Net Q g key Ψ (k o.1) o.2 s V) A B s V) : Net Q g key Ψ (A >>= k) B s V := by
  rw [Net, serve_seq]; exact Ends.seq h
theorem Net.mono {Φ' : α × Book p Γ → Seen p → Vault p → Prop} {A : Network p Γ α} (h : Net Q g key Φ A B s V)
    (i : ∀ o s V, Φ o s V → Φ' o s V) : Net Q g key Φ' A B s V := fun r hr => i _ _ _ (h r hr)
/-- An act in batch `n`. -/
theorem Net.act {n r} {x : Act p Γ} {k : Option x.Shows → Network p Γ α} (hk : B.key = some key.pub) (hr : B.requests[n]? = some r)
    (h : Ends g key (fun o s V => Net Q g key Φ (k o.1) o.2 s V) (B.act Q key.pub.pk n r x) s V) :
    Net Q g key Φ (ask (.act n x) >>= k) B s V := Net.step (by simpa only [Book.step, hk, hr] using h)
/-- An act that calls nothing. -/
theorem Net.quiet {n r} {x : Act p Γ} {k : Option x.Shows → Network p Γ α} (hk : B.key = some key.pub) (hr : B.requests[n]? = some r)
    {o B'} (e : B.act Q key.pub.pk n r x = Pure.pure (o, B')) (h : Net Q g key Φ (k o) B' s V) :
    Net Q g key Φ (ask (.act n x) >>= k) B s V := Net.act hk hr (e ▸ Ends.pure h)
/-- An act that calls the functionality. -/
theorem Net.asks {n r} {x : Act p Γ} {k : Option x.Shows → Network p Γ α} (hk : B.key = some key.pub) (hr : B.requests[n]? = some r)
    {y : Ask p} {f : y.Reply → Option x.Shows × Book p Γ} (e : B.act Q key.pub.pk n r x = f <$> vault y) (hy : ∀ a, y ≠ .release a)
    (h : ∀ z ∈ (truly g key y s V).support, Net Q g key Φ (k (f (some z.1)).1) (f (some z.1)).2 (s.note y z.1) z.2) :
    Net Q g key Φ (ask (.act n x) >>= k) B s V := Net.act hk hr (e ▸ Ends.seq (Ends.vault hy fun z hz => Ends.pure (h z hz)))

/-! ## The acts after the message, case by case -/
section Acts
variable (Q) (pk : PK) {n i : ℕ} (r : Request p Γ) {j : Γ.Party} {st : ℕ} {v : Told}
theorem act_top {ρ u msg} (h : B.phase j (n, i) = some (.ready, v)) (h' : B.rounds (n, i) = some (ρ, u)) :
    let B' : Book p Γ := { B.setPhase j (n, i) (some (.topped, { msg })) with
      tops := update B.tops (n, i) (update (B.tops (n, i)) j (some msg)) }
    B.act Q pk n r (.top i j msg) = if ∀ l ∈ Γ.honest r.crew, update (B.tops (n, i)) j (some msg) l = some msg then
      (·.elim (none, B) fun o => (some (some o.1), { B' with truth := update B.truth (n, i) (o.1, 0, 0), signed := msg :: B.signed })) <$>
        vault (.settle (n, i) msg ρ) else pure (some none, B') := by
  simp only [Book.act, h, h']; rfl
theorem act_hear {w} (h : B.phase j (n, i) = some (.topped, v)) {Ψ : Option Unit × Book p Γ → Seen p → Vault p → Prop}
    (go : Ψ (some (), B.setPhase j (n, i) (some (.before 0, { v with top := w, chal := chalOf g pk v.msg w }))) s V) :
    Ends g key Ψ (B.act Q pk n r (.hear i j w)) s V := by
  simp only [Book.act, h, digest, challengeOf, bind_assoc, pure_bind]
  exact Ends.seq (Ends.hash (Ends.seq (Ends.hash (Ends.seq (Ends.hash (Ends.seq (Ends.hash (Ends.pure go))))))))
theorem act_openBlock {b : p.Slot} (h : B.phase j (n, i) = some (.before b, v))
    (k : B.kept j ((r.plan n i).at b) = some (.bound (n, i))) : let B' := B.calls j (n, i) b v ((r.plan n i).at b)
    B.act Q pk n r (.openBlock i j b) = if ∀ l ∈ Γ.honest r.crew, B'.opens (n, i) b l = some v then
      (·.elim (none, B) fun ψ' => (some (some ψ'), { B' with
        truth := update B.truth (n, i) ((B.truth (n, i)).1, (B.truth (n, i)).2.1 + ψ', (B.truth (n, i)).2.2) })) <$> vault (.low (n, i) b v.chal)
      else pure (some none, B') := by
  rw [Plan.at_slot] at k ⊢
  simp only [Book.act, h, k, and_self, if_true]; rfl
theorem act_tell {ψ' : Vec 6 Fq} (h : B.phase j (n, i) = some (.after st, v)) (hs : st < p.slots) 
    (t : ∀ l, p.slot l = st → p.above' l + 16 * 196 ≤ (ψ' l).val ∧ (ψ' l).val + p.below' l + 16 * 196 < q) :
    B.act Q pk n r (.tell i j ψ') = pure (some (), B.setPhase j (n, i)
      (some (.before (st + 1), { v with low := fun l => if p.slot l = st then ψ' l else v.low l }))) := by
  simp only [Book.act, h, hs, if_true]; rw [if_pos t]
theorem act_openNonce (h : B.phase j (n, i) = some (.before p.slots, v))
    (k : B.kept j ((r.plan n i).at p.slots) = some (.bound (n, i))) : let B' := B.calls j (n, i) p.slots v ((r.plan n i).at p.slots)
    B.act Q pk n r (.openNonce i j) = if ∀ l ∈ Γ.honest r.crew, B'.opens (n, i) p.slots l = some v then
      (·.elim (none, B) fun ψ => (some (some ψ), { B' with
        truth := update B.truth (n, i) ((B.truth (n, i)).1, (B.truth (n, i)).2.1, ψ) })) <$> vault (.resp (n, i) v.chal) else pure (some none, B') := by
  rw [Plan.at_last] at k ⊢
  simp only [Book.act, h, k, and_self, if_true]; rfl
theorem act_finish {ψ : Vec 5 Fq} (h : B.phase j (n, i) = some (.after p.slots, v)) (o : ∀ l ∈ Γ.honest r.crew, B.opens (n, i) p.slots l = some v)
    (e : (v.top, v.low, ψ) = B.truth (n, i)) (t : ∀ l, p.above l + 8 * 196 ≤ (ψ l).val ∧ (ψ l).val + p.below l + 8 * 196 < q) :
    let B' : Book p Γ := { B.close j (n, i) with sent := update B.sent (n, i) (insert j (B.sent (n, i))) }
    B.act Q pk n r (.finish i j ψ) = if ∀ l ∈ Γ.honest r.crew, l ∈ B'.sent (n, i) then
      (·.elim (none, B) fun o => (some o, B')) <$> vault (.release (n, i)) else pure (some none, B') := by
  simp only [Book.act, h]; rw [if_pos ⟨trivial, o, e⟩, if_pos t]
end Acts
end NunatakCores.Witness
