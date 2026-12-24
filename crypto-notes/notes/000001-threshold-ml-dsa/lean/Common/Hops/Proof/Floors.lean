import Common.Hops.Statement.Floors
/-! # The counts of a reduction, read back -/
noncomputable section
namespace Common.Hop.Floor
open Classical Quantum
variable {I Q α β I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type}

theorem spends_mono {o : Q → Bool} {P P' : α → ℕ → Prop} (h : ∀ a n, P a n → P' a n) : ∀ {p : Prog Q R α} {n}, Law.Spends o p n P → Law.Spends o p n P'
  | .ret _, _, u => h _ _ u
  | .draw .., _, u => fun b hb => spends_mono h (u b hb)
  | .ask .., _, u => ⟨u.1, fun r => spends_mono h (u.2 r)⟩
theorem plain_calls {o : Q → Bool} (f : α → β) : ∀ {p : Prog Q R α} {n}, Law.Plain o p n → Law.Calls o (f <$> p) n
  | .ret _, _, _ => trivial
  | .draw .., _, u => u.elim
  | .ask x _, n, u => ⟨by rw [u.1]; exact u.2.1, fun r => by rw [u.1]; exact plain_calls f (u.2.2 r)⟩
theorem mine {L : Layer I R α I' R' α'} {o m fits ans} {data : L.σ → T} {i} : ∀ {p : Prog Q R α} {s n},
    (L.wrap fits ans data i).Own o m p s n → L.Mine o m p s n
  | .ret _, _, _, u => u.2
  | .draw .., _, _, u => fun b hb => mine (u b hb)
  | .ask x _, _, _, u => by
    by_cases hx : o x
    · exact (if_pos hx).mpr fun r => mine (((if_pos hx).mp u).2 r)
    · exact (if_neg hx).mpr (spends_mono (fun _ _ => mine) ((if_neg hx).mp u))
abbrev bare : Regs := { X := Unit, V := ZMod 2, W := Unit, K := 0 }
theorem shadow_plain (ψ) : ∀ p : Prog Q R α, (after p .ret : Tree bare Q R α).shadow ψ = p
  | .ret _ => rfl
  | .draw l k => congrArg (Prog.draw l) (funext fun b => shadow_plain ψ (k b))
  | .ask x k => congrArg (Prog.ask x) (funext fun r => shadow_plain ψ (k r))
theorem caps_plain {o ok} : ∀ {p : Prog Q R α} {h}, Law.Calls o p h → (after p .ret : Tree bare Q R α).Caps o ok 0 0 h
  | .ret _, _, _ => trivial
  | .draw .., _, u => fun b hb => caps_plain (u b hb)
  | .ask .., _, u => ⟨u.1, fun r => caps_plain (u.2 r)⟩
theorem floors : Floors := fun I Q α I' Q' α' T R R' L o o' F data fits ans kinds k w c H => by
  refine ⟨fun x s hx => H.2.1 s x hx ▸ plain_calls _ (H.2.2.1 _ x hx), fun p h N u v i => ?_⟩
  let A : Quantum.Attacker I Q R α := ⟨bare, fun _ => 1, fun i => after (p i) .ret⟩
  have e : A.shadow = p := funext fun i => shadow_plain _ (p i)
  have := (((H.2.2.2.2.2.2 A 0 0 h N (e ▸ v)).1 ⟨by simp [A, Quantum.mass], fun i => caps_plain (u i)⟩).1 i).2.2.1
  rw [e] at this
  exact spends_mono (fun _ _ => mine) this
end Common.Hop.Floor
