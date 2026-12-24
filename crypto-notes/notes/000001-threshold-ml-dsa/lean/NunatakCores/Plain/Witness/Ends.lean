import NunatakCores.Plain.Proof.Reader.Invariant
/-! # Runs beside the functionality with no rule, step by step -/
noncomputable section
namespace NunatakCores.Plain.Witness
open Classical Function Common Common.KeyOnly
variable {p : Profile} {Γ : Parties} {α β : Type} (ω : Widths) (Q : ℕ) (g : Bytes → Out) (key : Key)

/-- Each result of the code meets `Φ` with the last record and secrets. -/
def Ends (Φ : α → Seen p → Vault p → Prop) (c : Asker p α) (s : Seen p) (V : Vault p) : Prop :=
  ∀ r ∈ (lawWith (keeper ω g key) c (s, V)).support, Φ r.1 r.2.1 r.2.2
variable (p Γ) in
/-- Code that calls the signers. -/
abbrev Calling := Prog (Call p Γ) Call.Reply
/-- The same for such code, with the signers around it. -/
def Net (Φ : α × Book p Γ → Seen p → Vault p → Prop) (A : Calling p Γ α) (B : Book p Γ) (s : Seen p) (V : Vault p) : Prop :=
  Ends ω g key Φ (A.serve (Book.step ω g Q key.pub) B) s V
def ask (x : Call p Γ) : Calling p Γ x.Reply := call x

variable {ω Q g key} {s : Seen p} {V : Vault p}
theorem Ends.pure {Φ : α → Seen p → Vault p → Prop} {a : α} (h : Φ a s V) : Ends ω g key Φ (pure a) s V := fun r hr => by
  rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h
theorem Ends.seq {Φ : β → Seen p → Vault p → Prop} {c : Asker p α} {f : α → Asker p β}
    (h : Ends ω g key (fun a s V => Ends ω g key Φ (f a) s V) c s V) : Ends ω g key Φ (c >>= f) s V := fun r hr => by
  obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
  exact h b hb r hr
theorem keeper_eq {x : Ask p} (hx : ∀ a, x ≠ .release a) :
    keeper ω g key x (s, V) = (truly ω g key x s V).map fun r => (some r.1, s.note x r.1, r.2) := by
  cases x with
  | release a => exact absurd rfl (hx a)
  | _ => rfl
theorem Ends.vault {x : Ask p} {Φ : x.Reply → Seen p → Vault p → Prop} (hx : ∀ a, x ≠ .release a)
    (h : ∀ r ∈ (truly ω g key x s V).support, Φ (some r.1) (s.note x r.1) r.2) : Ends ω g key Φ (vault x) s V := fun r hr => by
  rw [Plain.vault, lawWith_call, keeper_eq hx] at hr
  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact h b hb
theorem Ends.release {a} {Φ : (Ask.release (p := p) a).Reply → Seen p → Vault p → Prop}
    (h : Φ (some (some (s.draw V a).release)) s V) : Ends ω g key Φ (Plain.vault (.release a)) s V := fun r hr => by
  rw [Plain.vault, lawWith_call] at hr
  rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h

variable {Φ : α × Book p Γ → Seen p → Vault p → Prop} {B : Book p Γ}
theorem Net.pure {a : α} (h : Φ (a, B) s V) : Net ω Q g key Φ (pure a) B s V := Ends.pure h
theorem Net.step {x : Call p Γ} {k : x.Reply → Calling p Γ α}
    (h : Ends ω g key (fun o s V => Net ω Q g key Φ (k o.1) o.2 s V) (Book.step ω g Q key.pub x B) s V) : Net ω Q g key Φ (ask x >>= k) B s V :=
  Ends.seq h
theorem Net.seq {Ψ : β × Book p Γ → Seen p → Vault p → Prop} {A : Calling p Γ α} {k : α → Calling p Γ β}
    (h : Net ω Q g key (fun o s V => Net ω Q g key Ψ (k o.1) o.2 s V) A B s V) : Net ω Q g key Ψ (A >>= k) B s V := by
  rw [Net, serve_seq]; exact Ends.seq h
theorem Net.mono {Φ' : α × Book p Γ → Seen p → Vault p → Prop} {A : Calling p Γ α} (h : Net ω Q g key Φ A B s V)
    (i : ∀ o s V, Φ o s V → Φ' o s V) : Net ω Q g key Φ' A B s V := fun r hr => i _ _ _ (h r hr)
/-- An act in batch `n`. -/
theorem Net.act {n r} {x : Act p Γ} {k : Option x.Shows → Calling p Γ α} (hr : B.requests[n]? = some r)
    (h : Ends ω g key (fun o s V => Net ω Q g key Φ (k o.1) o.2 s V) (B.act ω g Q key.pub n r x) s V) :
    Net ω Q g key Φ (ask (.act n x) >>= k) B s V := Net.step (by simpa only [Book.step, hr] using h)
/-- An act that calls nothing. -/
theorem Net.quiet {n r} {x : Act p Γ} {k : Option x.Shows → Calling p Γ α} (hr : B.requests[n]? = some r)
    {o B'} (e : B.act ω g Q key.pub n r x = Pure.pure (o, B')) (h : Net ω Q g key Φ (k o) B' s V) :
    Net ω Q g key Φ (ask (.act n x) >>= k) B s V := Net.act hr (e ▸ Ends.pure h)
/-- An act that calls the functionality. -/
theorem Net.asks {n r} {x : Act p Γ} {k : Option x.Shows → Calling p Γ α} (hr : B.requests[n]? = some r)
    {y : Ask p} {f : y.Reply → Option x.Shows × Book p Γ} (e : B.act ω g Q key.pub n r x = f <$> vault y) (hy : ∀ a, y ≠ .release a)
    (h : ∀ z ∈ (truly ω g key y s V).support, Net ω Q g key Φ (k (f (some z.1)).1) (f (some z.1)).2 (s.note y z.1) z.2) :
    Net ω Q g key Φ (ask (.act n x) >>= k) B s V := Net.act hr (e ▸ Ends.seq (Ends.vault hy fun z hz => Ends.pure (h z hz)))

/-! ## The acts after the message, case by case -/
section Acts
variable (ω Q g) (k : Public) {n i : ℕ} (r : Request p Γ) {j : Γ.Party} {st : ℕ} {v : Told}
theorem act_top {κ msg} (h : B.phase j (n, i) = some (.ready, v)) (h' : B.rounds (n, i) = some κ) :
    let B' : Book p Γ := { B.setPhase j (n, i) (some (.topped, { msg })) with
      tops := update B.tops (n, i) (update (B.tops (n, i)) j (some msg)) }
    B.act ω g Q k n r (.top i j msg) = if ∀ l ∈ Γ.honest r.crew, update (B.tops (n, i)) j (some msg) l = some msg then
      (·.elim (none, B) fun o => (some (some o.1), { B' with truth := update B.truth (n, i) (o.1, 0, 0), signed := msg :: B.signed })) <$>
        vault (.settle (n, i) msg κ.known) else pure (some none, B') := by
  simp only [Book.act, h, h']; rfl
theorem act_hear {w} (h : B.phase j (n, i) = some (.topped, v)) : B.act ω g Q k n r (.hear i j w) =
    pure (some (), B.setPhase j (n, i) (some (.before 0, { v with top := w, chal := chalOf g k.pk v.msg w }))) := by
  simp only [Book.act, h, chalOf]
theorem act_openBlock {b : p.Slot} (h : B.phase j (n, i) = some (.before b, v))
    (e : B.kept j ((r.plan n i).at b) = some (.bound (n, i))) : let B' := B.calls j (n, i) b v ((r.plan n i).at b)
    B.act ω g Q k n r (.openBlock i j b) = if ∀ l ∈ Γ.honest r.crew, B'.opens (n, i) b l = some v then
      (·.elim (none, B) fun ψ' => (some (some ψ'), { B' with
        truth := update B.truth (n, i) ((B.truth (n, i)).1, (B.truth (n, i)).2.1 + ψ', (B.truth (n, i)).2.2) })) <$> vault (.low (n, i) b v.chal)
      else pure (some none, B') := by
  rw [Plan.at_slot] at e ⊢
  simp only [Book.act, h, e, and_self, if_true]; rfl
theorem act_tell {ψ' : Vec 6 Fq} (h : B.phase j (n, i) = some (.after st, v)) (hs : st < p.slots) :
    B.act ω g Q k n r (.tell i j ψ') = pure (some (), B.setPhase j (n, i)
      (some (.before (st + 1), { v with low := fun l => if p.slot l = st then ψ' l else v.low l }))) := by
  simp only [Book.act, h, hs, if_true]
theorem act_openNonce (h : B.phase j (n, i) = some (.before p.slots, v))
    (e : B.kept j ((r.plan n i).at p.slots) = some (.bound (n, i))) : let B' := B.calls j (n, i) p.slots v ((r.plan n i).at p.slots)
    B.act ω g Q k n r (.openNonce i j) = if ∀ l ∈ Γ.honest r.crew, B'.opens (n, i) p.slots l = some v then
      (·.elim (none, B) fun ψ => (some (some ψ), { B' with
        truth := update B.truth (n, i) ((B.truth (n, i)).1, (B.truth (n, i)).2.1, ψ) })) <$> vault (.resp (n, i) v.chal) else pure (some none, B') := by
  rw [Plan.at_last] at e ⊢
  simp only [Book.act, h, e, and_self, if_true]; rfl
theorem act_finish {ψ : Vec 5 Fq} {κ} (h' : B.rounds (n, i) = some κ) (h : B.phase j (n, i) = some (.after p.slots, v))
    (o : ∀ l ∈ Γ.honest r.crew, B.opens (n, i) p.slots l = some v)
    (e : (v.top, v.low, ψ) = B.truth (n, i)) (t : κ.Test ω k.2 v.chal (v.top, v.low, ψ)) :
    let B' : Book p Γ := { B.close j (n, i) with sent := update B.sent (n, i) (insert j (B.sent (n, i))) }
    B.act ω g Q k n r (.finish i j ψ) = if ∀ l ∈ Γ.honest r.crew, l ∈ B'.sent (n, i) then
      (·.elim (none, B) fun o => (some o, B')) <$> vault (.release (n, i)) else pure (some none, B') := by
  simp only [Book.act, h, h']; rw [if_pos ⟨trivial, o, e⟩, if_pos t]
end Acts
end NunatakCores.Plain.Witness
