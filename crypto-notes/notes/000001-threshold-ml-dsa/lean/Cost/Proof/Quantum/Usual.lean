import Cost.Statement.QuantumUsual
import Cost.Proof.Quantum.Row
import Quantum.Proof.UnrollSkel
/-! # The proof of Usual

The program around the adversary is cut at the first layer with a call outside c, and before the classical call n + 1.
On live branches the cut changes nothing, and Unroll applies to what is left. -/
noncomputable section
namespace Cost.Superposed
open Classical Common Quantum Matrix
open Data (code)
variable {I Q α I' Q' α' β γ σ : Type} {R : Q → Type} {R' : Q' → Type} [∀ x, Data (R' x)] {S : Regs}
  {E : Library} {ρ n J : ℕ} {c : Q' ⊕ ℕ × Val → Bool}

/-! ## Programs on replies that fit -/
variable (E ρ) in
def narrow : Low R' β → Prog _ (Fit R' E ρ) β
  | .ret a => .ret a | .draw l k => .draw l fun b => narrow (k b) | .ask z k => .ask z fun r => narrow (k r.1)
theorem narrow_bind (f : β → Low R' γ) : ∀ p : Low R' β, narrow E ρ (p.bind f) = (narrow E ρ p).bind fun a => narrow E ρ (f a)
  | .ret _ => rfl
  | .draw l _ => congrArg (Prog.draw l) (funext fun _ => narrow_bind f _)
  | .ask z _ => congrArg (Prog.ask z) (funext fun _ => narrow_bind f _)
theorem narrow_each {m : ℕ} (F : Fin m → Low R' β) : narrow E ρ (each m F) = each m fun i => narrow E ρ (F i) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [each]
    exact (narrow_bind ..).trans (congrArg _ (funext fun a => (narrow_bind ..).trans (congrArg (Prog.bind · _) (ih _))))
theorem narrow_every (f : S.X → Low R' S.V) : narrow E ρ (every f) = every fun x => narrow E ρ (f x) :=
  (narrow_bind ..).trans (congrArg (Prog.bind · _) (narrow_each _))
theorem leaves_narrow {P : β → Prop} : ∀ {p : Low R' β}, Leaves P p → Leaves P (narrow E ρ p)
  | .ret _, h => h | .draw .., h => fun b => leaves_narrow (h b) | .ask .., h => fun r => leaves_narrow (h r.1)
theorem law_narrow (host : ∀ z, σ → PMF (Fit R' E ρ z × σ)) : ∀ (p : Low R' β) t,
    lawWith host (narrow E ρ p) t = lawWith (fun z t => (host z t).map fun r => (r.1.1, r.2)) p t
  | .ret _, _ => rfl
  | .draw l _, t => congrArg l.bind (funext fun _ => law_narrow host _ t)
  | .ask z k, t => by
    refine (congrArg (host z t).bind (funext fun _ => law_narrow host _ _)).trans ?_
    simp only [lawWith, PMF.bind_map]; rfl
theorem narrow_via {a : (x : Q) → Low R' (R x)} : ∀ f : Prog Q R β, narrow E ρ (f.via a) = f.via fun x => narrow E ρ (a x)
  | .ret _ => rfl
  | .draw l _ => congrArg (Prog.draw l) (funext fun _ => narrow_via _)
  | .ask _ _ => (narrow_bind ..).trans (congrArg _ (funext fun _ => narrow_via _))
theorem alike_leaves {P : β → Prop} {f g : β → Prog Q R α} (H : ∀ b, P b → Alike (f b) (g b)) :
    ∀ {p : Prog Q R β}, Leaves P p → Alike (p.bind f) (p.bind g)
  | .ret b, h => H b h
  | .draw l _, h => Alike.draw l fun b _ => alike_leaves H (h b)
  | .ask x _, h => Alike.ask x fun r => alike_leaves H (h r)

/-! ## Where each call has a reply that fits, each path goes on to its end -/
section
variable (some : ∀ z, Nonempty (Fit R' E ρ z))
include some
theorem along_le : ∀ {p : Low R' β} {m}, Along E ρ c p m (fun _ m => m ≤ n) → m ≤ n
  | .ret _, _, h => h
  | .draw l _, _, h => let ⟨b, hb⟩ := l.support_nonempty; along_le (h b hb)
  | .ask z _, _, h => let ⟨r⟩ := some z; le_of_add_le_left (along_le (h r.1 r.2))
theorem plain_narrow {a : Q' ⊕ ℕ × Val → Bool} : ∀ {p : Low R' β} {k}, Law.Plain a p k →
    Along E ρ (!c ·) p 0 (fun _ m => m = 0) → Law.Plain c (narrow E ρ p) k
  | .ret _, _, _, _ => trivial
  | .draw .., _, h, _ => h.elim
  | .ask z _, _, h, u => by
    obtain ⟨r⟩ := some z
    have := along_le some ((u r.1 r.2).imp fun _ _ => Eq.le)
    have hc : c z = true := by cases e : c z <;> simp_all
    exact ⟨hc, h.2.1, fun r => plain_narrow (h.2.2 r.1) (by simpa [hc] using u r.1 r.2)⟩
variable [∀ x, Nonempty (R x)] {ok : σ → Prop} {h : (x : Q) → σ → Low R' (R x × σ)} {fin : α → σ → Low R' β}
omit some in
theorem leaf {P : β → Prop} : ∀ {p : Prog Q R β}, Leaves P p → ∃ b, P b
  | .ret b, h => ⟨b, h⟩
  | .draw l _, h => let ⟨b, _⟩ := l.support_nonempty; leaf (h b)
  | .ask _ _, h => leaf (h (Classical.arbitrary _))
theorem live_le {t : Tree S Q R α} : ∀ {ψ s m}, Live E ρ c ok n h fin t ψ s m → m ≤ n := by
  induction t with intro ψ s m u
  | ret a => exact along_le some u.2
  | draw p k ih => exact let ⟨b, hb⟩ := p.support_nonempty; ih b (u.2 b hb)
  | ask x k ih => exact along_le some (Along.imp (fun _ _ => ih _) u.2)
  | act _ op k ih => exact let ⟨b, hb⟩ := (born op ψ).support_nonempty; ih b (u.2 b hb)
  | layer l f k ih => exact let ⟨_, hv⟩ := leaf u.2; ih hv
end

/-! ## The cut -/
variable (E ρ c n J) (a₀ : β)
def upTo (k : γ → ℕ → Tree S _ (Fit R' E ρ) β) : Low R' γ → ℕ → Tree S _ (Fit R' E ρ) β
  | .ret a, m => k a m
  | .draw l f, m => .draw l fun b => upTo k (f b) m
  | .ask z f, m => if m + (c z).toNat ≤ n then .ask z fun r => upTo k (f r.1) (m + (c z).toNat) else .ret a₀
def prune (h : (x : Q) → σ → Low R' (R x × σ)) (fin : α → σ → Low R' β) : Tree S Q R α → σ → ℕ → Tree S _ (Fit R' E ρ) β
  | .ret a, s, m => upTo E ρ n c a₀ (fun b _ => .ret b) (fin a s) m
  | .draw p k, s, m => .draw p fun b => prune h fin (k b) s m
  | .ask x k, s, m => upTo E ρ n c a₀ (fun r m => prune h fin (k r.1) r.2 m) (h x s) m
  | .act j op k, s, m => .act j op fun i => prune h fin (k i) s m
  | .layer l f k, s, m => if ∀ x, Law.Plain c (narrow E ρ (Prod.fst <$> (f x).serve h s)) J then
      .layer l (fun x => narrow E ρ (Prod.fst <$> (f x).serve h s)) (prune h fin k s m) else .ret a₀
variable {E ρ c n J a₀} {h : (x : Q) → σ → Low R' (R x × σ)} {fin : α → σ → Low R' β}
theorem caps_upTo {k : γ → ℕ → Tree S _ (Fit R' E ρ) β} {P q d} (H : ∀ a m, (k a m).Caps c P q d (n - m)) :
    ∀ (p : Low R' γ) m, (upTo E ρ n c a₀ k p m).Caps c P q d (n - m)
  | .ret a, m => H a m
  | .draw .., m => fun _ _ => caps_upTo H _ m
  | .ask z f, m => by
    unfold upTo; split
    · exact ⟨by omega, fun r => Nat.sub_sub .. ▸ caps_upTo H _ _⟩
    · trivial
theorem caps_prune {o P} {t : Tree S Q R α} : ∀ {q d e}, t.Caps o P q d e → ∀ s m,
    (prune E ρ n J c a₀ h fin t s m).Caps c (Law.Plain c · J) q d (n - m) := by
  induction t with intro q d e ht s m
  | ret a => exact caps_upTo (k := fun b _ => .ret b) (fun _ _ => trivial) _ m
  | draw p k ih => exact fun b hb => ih b (ht b hb) s m
  | ask x k ih => exact caps_upTo (fun (r : R x × σ) m => ih r.1 (ht.2 r.1) r.2 m) _ m
  | act _ op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i) s m⟩
  | layer l f k ih =>
    unfold prune; split
    · exact ⟨‹_›, ht.2.1, ht.2.2.1, ih ht.2.2.2 s m⟩
    · trivial
variable (some : ∀ z, Nonempty (Fit R' E ρ z))
include some
theorem alike_upTo {k : γ → ℕ → Tree S _ (Fit R' E ρ) β} {k' : γ → Tree S _ (Two R' fun _ => Val) β} {ψ} :
    ∀ {p : Low R' γ} {m}, Along E ρ c p m (fun a m => m ≤ n ∧ Alike ((k a m).shadow ψ) (narrow E ρ ((k' a).shadow ψ))) →
    Alike ((upTo E ρ n c a₀ k p m).shadow ψ) (narrow E ρ ((after p k').shadow ψ))
  | .ret _, _, u => u.2
  | .draw l _, _, u => Alike.draw l fun b hb => alike_upTo (u b hb)
  | .ask z f, m, u => by
    obtain ⟨r⟩ := some z
    unfold upTo; rw [if_pos (along_le some ((u r.1 r.2).imp fun _ _ => And.left))]
    exact Alike.ask z fun r => alike_upTo (u r.1 r.2)
theorem alike_prune [∀ x, Nonempty (R x)] {ok : σ → Prop} {o P} (st : ∀ f, P f → Stays h f)
    (pl : ∀ f s, P f → ok s → Law.Plain c (narrow E ρ (Prod.fst <$> f.serve h s)) J) {t : Tree S Q R α} :
    ∀ {q d e ψ s m}, t.Caps o P q d e → Live E ρ c ok n h fin t ψ s m →
    Alike ((prune E ρ n J c a₀ h fin t s m).shadow ψ) (narrow E ρ ((t.serve h fin s).shadow ψ)) := by
  induction t with intro q d e ψ s m ht u
  | ret a => exact alike_upTo some (Along.imp (fun _ _ l => ⟨l, .refl _⟩) u.2)
  | draw p k ih => exact Alike.draw p fun b hb => ih b (ht b hb) (u.2 b hb)
  | ask x k ih => exact alike_upTo some (Along.imp (fun r _ l => ⟨live_le some l, ih r.1 (ht.2 r.1) l⟩) u.2)
  | act _ op k ih => exact Alike.draw _ fun i hi => ih i (ht.2 i) (u.2 i hi)
  | layer l f k ih =>
    unfold prune; rw [if_pos fun x => pl _ s (ht.1 x) u.1]
    have v := Quantum.Live.serve u.2 h s
    rw [serve_every fun x => st _ (ht.1 x)] at v
    refine (congrArg₂ Alike (congrArg (Prog.bind · _) (narrow_every _).symm) (narrow_bind ..)).mpr ?_
    exact alike_leaves (fun _ hv => ih ht.2.2.2 hv) (leaves_narrow (Quantum.Live.bind_iff.1 v))
omit some

/-! ## Usual -/
theorem usual : Usual := by
  intro I Q α I' Q' α' R R' _ _ _ _ _ _ _ _ _ _ _ E M o below k i A j q d e ρ c n hA hL hV V _ _ enc hi
  let w := wrap I α α' R R' E M o i
  let a₀ : α' := Classical.arbitrary _
  let B : Attacker Unit _ (Fit R' E ρ) α' := ⟨A.S, A.start, fun _ =>
    upTo E ρ n c a₀ (fun y m => prune E ρ n (j * k) c a₀ w.host w.last (A.tree y.1) y.2 m) w.first 0⟩
  obtain ⟨U, u, h1, h2, -, h3⟩ := unroll Unit _ α' V _ B c c (j * k) q d n enc hi hA.1 fun _ =>
    caps_upTo (fun y m => caps_prune (hA.2 y.1) y.2 m) w.first 0
  refine ⟨U, u, ⟨h1, h2⟩, fun σ host t hs => (h3 () σ host t hs).trans (.trans (Alike.lawWith_eq ?_ host t) (law_narrow host _ t))⟩
  have some (z) : Nonempty (Fit R' E ρ z) := ⟨(host z t).support_nonempty.some.1⟩
  refine alike_upTo some (Along.imp (fun y m l => ⟨live_le some l, alike_prune some ?_ ?_ (hA.2 y.1) l⟩) hV)
  · exact fun _ => stays_plain hL.2.2.2.1.pointwise
  · intro f s hf hs
    let u (x : Q) (v : Unit) := (·, v) <$> narrow E ρ ((keeps R R' E M).ans s x)
    have e := ((congrArg (narrow E ρ) (hL.2.2.2.2 s f hf)).trans (narrow_via f)).trans
      (serve_via (u := u) (s := ()) (fun _ _ => rfl) hf).symm
    exact (congrArg (Law.Plain c · (j * k)) e).mpr
      (plain_served (h := u) (fun x _ hx => ⟨_, plain_narrow some (hL.2.2.2.1 s x hx).2 (hs x hx), rfl⟩) hf ())
end Cost.Superposed
