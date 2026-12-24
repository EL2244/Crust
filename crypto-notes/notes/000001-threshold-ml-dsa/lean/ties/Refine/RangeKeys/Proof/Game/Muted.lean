import Refine.RangeKeys.Proof.Game.Solvers
/-! # Guesses, signing calls and the quantum instance -/
noncomputable section
namespace Refine.RangeKeys.Code
open Common Common.Hop Bridge Classical
open _root_.RangeKeys (Party)
variable {Y : Setting} {S : Quantum.Regs} {α β : Type}

theorem mute_caps {ok} : ∀ (t : Quantum.Tree S (Move Y) Move.Reply α) q d h, t.Caps Move.isPoint ok q d h →
    (mute t).Caps Move.isPoint ok q d h
  | .ret _, _, _, _, _ => trivial
  | .draw _ k, _, _, _, c => fun b hb => mute_caps (k b) _ _ _ (c b hb)
  | .ask (.guess _) k, _, _, _, c => mute_caps (k none) _ _ _ (c.2 none)
  | .ask (.point _) k, _, _, _, c => ⟨c.1, fun r => mute_caps (k r) _ _ _ (c.2 r)⟩
  | .ask (.ask ..) k, _, _, _, c => ⟨c.1, fun r => mute_caps (k r) _ _ _ (c.2 r)⟩
  | .ask (.sign ..) k, _, _, _, c => ⟨c.1, fun r => mute_caps (k r) _ _ _ (c.2 r)⟩
  | .act _ _ k, _, _, _, c => ⟨c.1, fun i => mute_caps (k i) _ _ _ (c.2 i)⟩
  | .layer _ _ k, _, _, _, c => ⟨c.1, c.2.1, c.2.2.1, mute_caps k _ _ _ c.2.2.2⟩
theorem mute_serve (a pub) : ∀ (t : Quantum.Tree S (Move Y) Move.Reply α) ψ L,
    ((mute t).shadow ψ).serve (relay a pub) L = (t.shadow ψ).serve (relay a pub) L
  | .ret _, _, _ => rfl
  | .draw p k, ψ, L => congrArg (Prog.draw p) (funext fun b => mute_serve a pub (k b) ψ L)
  | .ask (.guess _) k, ψ, L => mute_serve a pub (k none) ψ L
  | .ask (.point z) k, ψ, L => congrArg (relay a pub (.point z) L).bind (funext fun r => mute_serve a pub (k r.1) ψ r.2)
  | .ask (.ask κ l c) k, ψ, L => congrArg (relay a pub (.ask κ l c) L).bind (funext fun r => mute_serve a pub (k r.1) ψ r.2)
  | .ask (.sign i m) k, ψ, L => congrArg (relay a pub (.sign i m) L).bind (funext fun r => mute_serve a pub (k r.1) ψ r.2)
  | .act _ op k, ψ, L => congrArg (Prog.draw _) (funext fun o => mute_serve a pub (k o) _ L)
  | .layer l f k, ψ, L => by
    show (Prog.bind _ _).serve _ _ = (Prog.bind _ _).serve _ _
    rw [Law.serve_bind, Law.serve_bind]
    exact congrArg _ (funext fun r => mute_serve a pub k _ r.2)
/-- A program that calls tables alone leaves the count of requests to what follows it. -/
theorem past_points {p : Prog (Move Y) Move.Reply β} {k k' : β → Prog (Move Y) Move.Reply α} {n : ℕ}
    (hp : Law.Calls (!Move.isPoint ·) p 0) (h : (p.bind k).Calls Move.isSent n)
    (hk : ∀ v, (k v).Calls Move.isSent n → Law.Calls (!Move.isPoint ·) (k' v) n) : Law.Calls (!Move.isPoint ·) (p.bind k') n := by
  induction p with
  | ret v => exact hk v h
  | draw l f ih => exact fun b hb => ih b (hp b hb) (h b)
  | ask x f ih =>
    cases x with
    | point z => exact ⟨Nat.zero_le _, fun r => ih r (hp.2 r) (h.2 r)⟩
    | _ => exact absurd hp.1 (by simp [Move.isPoint])
theorem plain_quiet : ∀ {p : Prog (Move Y) Move.Reply β} {j}, Law.Plain Move.isPoint p j → Law.Calls (!Move.isPoint ·) p 0
  | .ret _, _, _ => trivial
  | .draw .., _, h => h.elim
  | .ask _ _, _, h => ⟨by simp [h.1], fun r => by simpa using plain_quiet (h.2.2 r)⟩
theorem mute_sends : ∀ (t : Quantum.Tree S (Move Y) Move.Reply α) ψ q d h n, t.Caps Move.isPoint (Law.Plain Move.isPoint · 1) q d h →
    (t.shadow ψ).Calls Move.isSent n → Law.Calls (!Move.isPoint ·) ((mute t).shadow ψ) n
  | .ret _, _, _, _, _, _, _, _ => trivial
  | .draw _ k, ψ, _, _, _, _, c, s => fun b hb => mute_sends (k b) ψ _ _ _ _ (c b hb) (s b)
  | .ask (.guess _) k, ψ, _, _, _, _, c, s => mute_sends (k none) ψ _ _ _ _ (c.2 none) (s.2 none)
  | .ask (.point _) k, ψ, _, _, _, _, c, s => ⟨s.1, fun r => mute_sends (k r) ψ _ _ _ _ (c.2 r) (s.2 r)⟩
  | .ask (.ask ..) k, ψ, _, _, _, _, c, s => ⟨s.1, fun r => mute_sends (k r) ψ _ _ _ _ (c.2 r) (s.2 r)⟩
  | .ask (.sign ..) k, ψ, _, _, _, _, c, s => ⟨s.1, fun r => mute_sends (k r) ψ _ _ _ _ (c.2 r) (s.2 r)⟩
  | .act _ _ k, _, _, _, _, _, c, s => fun o _ => mute_sends (k o) _ _ _ _ _ (c.2 o) (s o)
  | .layer _ f k, _, _, _, _, _, c, s =>
    past_points (Law.calls_map.2 (by simpa using calls_each fun i => plain_quiet (c.1 _))) s
      fun _ hv => mute_sends k _ _ _ _ _ c.2.2.2 hv
theorem muted : Muted := fun _ _ _ _ _ _ _ hA hS =>
  ⟨⟨hA.1, fun i => mute_caps _ _ _ _ (hA.2 i)⟩, funext fun _ => congrArg _ (mute_serve _ _ _ _ _),
    fun i => mute_sends _ _ _ _ _ _ (hA.2 i) (hS i), fun _ hU => ⟨hU.1, fun i => mute_caps _ _ _ _ (hU.2 i)⟩⟩

theorem unmarked {Q : Type} {R : Q → Type} : ∀ p : Prog Q R α, p.Calls (fun _ => false) 0
  | .ret _ => trivial
  | .draw _ k => fun b => unmarked (k b)
  | .ask _ k => ⟨le_rfl, fun r => unmarked (k r)⟩
theorem quiet_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {o : Q' → Bool} (p : Prog Q R α) {r : (x : Q) → Prog Q' R' (R x)}
    (hr : ∀ x, (r x).Calls o 0) : (p.via r).Calls o 0 := Prog.Calls.via (k := 0) (fun x => by simpa using hr x) (unmarked p)
open _root_.RangeKeys in
theorem euf_signs {G : _root_.RangeKeys.Setting} {𝒜 : _root_.RangeKeys.Adversary G} {n : ℕ}
    (h : Common.Sends _root_.RangeKeys.Move.isHash 𝒜 n) (i pk) : Law.Calls Sum.isRight (toEuf 𝒜 i pk) n := by
  have ap {γ : Type} (p : O G γ) : (p.via (apart fun x => (call (Sum.inl x) :
      Prog _ (Two (fun _ => Out) fun _ : Bytes => Option G.Γ.Sig) Out))).Calls (Sum.elim Sum.isRight fun _ => false) 0 :=
    quiet_via p fun z => by
      cases z with
      | h x => exact ⟨le_rfl, fun _ => trivial⟩
      | _ => exact .call_zero rfl 0
  refine Full.calls_map' _ (Full.calls_serve (o := Sum.elim Sum.isRight fun _ => false) (fun y T => ?_) ?_ _)
  · rcases y with x | z
    · exact .map (.call _)
    · simp only [keeps]; split; exacts [trivial, fun _ => trivial]
  refine calls_le (n := 0) (m := n) (fun _ _ => trivial) (fun a => calls_le (n := 0) (m := n) (ap _).law
    (fun k => calls_le (n := n) (m := 0) ?_ (fun _ => trivial) le_rfl) (by omega)) (by omega)
  refine Law.calls_mono (calls_via (k := 1) (n := n) (c := Sum.isRight) (Full.calls_serve (fun x s => ?_) (h _) _) ?_) (by omega)
  · cases x with
    | hash x => exact .map (.call_zero rfl _)
    | commit e op => exact .map (.call_zero rfl _)
    | ask κ l x => exact .ite trivial ((quiet_via _ fun _ => .call_zero rfl 0).mono (Nat.zero_le _))
    | sign j m => exact .ite (.map (.call_one _)) trivial
  · rintro (y | ⟨j, m⟩)
    · exact (ap _).law
    · exact calls_ite (Prog.Calls.call_one _).law (Law.calls_mono (ap _).law (Nat.zero_le _))
theorem signs : Signs := fun _ E' E A _ _ _ hA i pk =>
  euf_signs (_root_.RangeKeys.Full.toBase_asks E (asks E' A hA)).1 i pk

theorem secureQuantum : SecureQuantum := fun Y E' A E W eS μ u n m k d h hY hE hW hS hA =>
  secureRules Y E' A.shadow E W eS μ u n m _ hY hE hW hS ((Common.Hop.rulesMeet _ _ _ _ _).2 A k d h hA)

end Refine.RangeKeys.Code
