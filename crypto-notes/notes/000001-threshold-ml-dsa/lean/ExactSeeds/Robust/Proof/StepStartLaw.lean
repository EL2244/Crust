import ExactSeeds.Robust.Proof.StepStartOrder
import ExactSeeds.Robust.Proof.StepPlain
/-! The distributions of the start of a run and of an audit, under any host and in the two middle games. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Start
open Classical Finset Function Common Engine Setup

section Couplings
variable {α β α' β' : Type} {Rel : α → β → Prop} {p : PMF α} {p' : PMF β}
theorem coupled_bind {f : α → PMF α'} {f' : β → PMF β'} {Rel₂ : α' → β' → Prop} (c : Coupled Rel 1 0 p p')
    (c₂ : ∀ a ∈ p.support, ∀ b, Rel a b → Coupled Rel₂ 1 0 (f a) (f' b)) : Coupled Rel₂ 1 0 (p.bind f) (p'.bind f') := by
  have c' : Coupled (fun a b => a ∈ p.support ∧ Rel a b) 1 0 p p' := fun F F' h1 h =>
    le_trans (mean_mono p fun a k => (if_pos k).ge)
      (c (fun a => if a ∈ p.support then F a else 0) F' (fun a => by split_ifs; exacts [h1 a, zero_le]) fun a b k => by
        split_ifs with s; exacts [h a b ⟨s, k⟩, zero_le])
  simpa using c'.bind fun a b k => c₂ a k.1 b k.2
theorem coupled_left (h : ∀ a ∈ p.support, ∀ b, Rel a b) : Coupled Rel 1 0 p p' := fun F F' _ hF => by
  rw [one_mul, add_zero]
  exact le_mean _ fun b _ => mean_le p fun a k => hF a b (h a k b)
end Couplings

section Front
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {Q₀ Q τ σ : Type} {R₀ : Q₀ → Type} {R : Q → Type} {up : (y : Q₀) → Prog Q R (R₀ y)}
  {oracle : (z : G.Hash) → Prog Q R z.Ans} {hash : Bytes → Prog Q R Out} {pk : Online.Key} {side : G.Side ρ Q R τ}
  {h : (x : Q) → σ → PMF (R x × σ)} {m : G.Mem ρ} {x x' : τ} {s s' : σ} {i : G.H} {r : Request Γ} {pl : List G.Lay} {l : List Name}
  {z : Refusal Γ × G.Dg × G.Seen} {zs : List (Refusal Γ × G.Dg × G.Seen)}
/-- The caps on a request. -/
abbrev Caps (G : Engine Γ) (r : Request Γ) : Prop :=
  r.attempts.length ≤ G.most ∧ r.gates.length ≤ G.most ∧ ∀ y ∈ r.attempts ++ r.gates, y.2 < 2 ^ 16
/-- The refused attempts that a list of names picks. -/
abbrev picks (m : G.Mem ρ) (i : G.H) (l : List Name) : Option (List (Refusal Γ × G.Dg × G.Seen)) :=
  l.mapM fun a => (m.ended i).find? (·.1.name = a)
theorem law_start (c : Caps G r) (e : lawWith h (side.rules (.start i r) x) s = .pure ((.done, x'), s')) :
    lawWith h (front up oracle hash pk side (.inr (.start i r pl)) (m, x)) s =
      (lawWith h (oracle (.name (m.naming r pl))) s').bind fun y =>
        lawWith h (speaks pk side (m.add false i) i (m.tasks false i).length (m.first r pl y.1) .done y.1 x') y.2 := by
  simp only [front, if_pos c]
  rw [lawWith_seq, e, PMF.pure_bind]
  exact lawWith_seq ..
theorem law_start_no (e : Caps G r → lawWith h (side.rules (.start i r) x) s = .pure ((.refused, x), s)) :
    lawWith h (front up oracle hash pk side (.inr (.start i r pl)) (m, x)) s = .pure ((.refused, m, x), s) := by
  by_cases c : Caps G r
  · simp only [front, if_pos c]
    rw [lawWith_seq, e c, PMF.pure_bind]; rfl
  · simp only [front, if_neg c]; rfl
theorem law_audit (c : picks m i l = some (z :: zs))
    (e : lawWith h (side.rules (.audit i ((z :: zs).map (·.1))) x) s = .pure ((.done, x'), s')) :
    lawWith h (front up oracle hash pk side (.inr (.audit i l)) (m, x)) s =
      (lawWith h (oracle (.audit ((z :: zs).map fun z => (z.2.2.tag, z.2.1)))) s').bind fun y =>
        lawWith h (speaks pk side (m.add true i) i (m.tasks true i).length (auditing pk.2 z zs y.1) .done y.1.1 x') y.2 := by
  simp only [front, c]
  rw [lawWith_seq, e, PMF.pure_bind]
  exact lawWith_seq ..
theorem law_audit_no (e : ∀ z zs, picks m i l = some (z :: zs) →
      lawWith h (side.rules (.audit i ((z :: zs).map (·.1))) x) s = .pure ((.refused, x), s)) :
    lawWith h (front up oracle hash pk side (.inr (.audit i l)) (m, x)) s = .pure ((.refused, m, x), s) := by
  simp only [front]
  split
  · rw [lawWith_seq, e _ _ ‹_›, PMF.pure_bind]; rfl
  · rfl
end Front

variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {y : X.Party} {st st' : X.St} {L : X.BoxLog} {T : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G}
theorem law_memory {z a tl d s} (e : memory (G := X.G) (R := Left.Ans X) X.ρ X.cap (fun y => pure (X.H y)) X.a X.s z st = pure (a, st')) :
    lawWith X.leftHost ((X.boxed μ).rules z ((st, tl), d)) s = .pure ((a, (st', tl), d), s) :=
  congrArg (fun p : Prog X.Left (Left.Ans X) (Robust.Answer X.ρ × X.St) => lawWith X.leftHost
    ((fun r : Robust.Answer X.ρ × X.St × X.G.tallies.State => (r.1, r.2, d)) <$>
      ((fun r : Robust.Answer X.ρ × X.St => (r.1, r.2, tl)) <$> p)) s) e
theorem law_rules {z a} (e : X.engine z st = .pure (a, st')) :
    lawWith (X.rightHost μ) (X.revealer.rules z x) ((st, W), T) = .pure ((a, x), (st', W), T) := by
  refine (lawWith_map ..).trans ?_
  rw [asks, lawWith_call]
  simp only [SlotRuns.Proof.beside, Setup.inner, e, PMF.pure_map]
theorem law_hashL (z : X.G.Hash) : lawWith X.leftHost (X.leftCall z) (L, T) = (ro X.G.uniform z T).map fun r => (r.1, L, r.2) :=
  lawWith_call ..
theorem law_hashR (z : X.G.Hash) {s} : lawWith (X.rightHost μ) (X.rightCall z) (s, T) = (ro X.G.uniform z T).map fun r => (r.1, s, r.2) :=
  lawWith_call ..
/-- A call of the oracle breaks, or keeps the invariant. -/
theorem hash_keeps (v : Inv μ none ((m, y), L, T) ((m, x), (st', W), T)) (z : X.G.Hash) :
    Coupled (fun a b => X.Break m T none m a.2 (X.vals μ m y.1.1) ∨ (a = b ∧ Inv μ none ((m, y), L, a.2) ((m, x), (st', W), a.2))) 1 0
      (ro X.G.uniform z T) (ro X.G.uniform z T) := by
  have c := step_hash X μ z _ _ v
  have e : X.mid μ (.inl (.inr z)) ((m, y), L, T) = (ro X.G.uniform z T).map fun r => (r.1, (m, y), L, r.2) := by
    refine (congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg (PMF.map _) (law_hashL z)))).trans ?_
    rw [PMF.map_comp, PMF.map_comp]; rfl
  have e' : X.shown μ (.inl (.inr z)) ((m, x), (st', W), T) = (ro X.G.uniform z T).map fun r => (r.1, (m, x), (st', W), r.2) := by
    refine (congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg (PMF.map _) (law_hashR z)))).trans ?_
    rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [e, e'] at c
  refine c.of_map.mono (fun a b k => k.imp_right fun k => ?_) le_rfl le_rfl
  obtain rfl : a = b := Prod.ext k.1 k.2.table.symm
  exact ⟨rfl, k.2⟩

/-! ## What the act of sending leaves alone -/

/-- The code of tallies adds calls on tallies only. -/
theorem mem_code {α : Type} (p : X.G.tallies.Code α) {s r} (h : r ∈ (lawWith X.leftHost (p.via fun z => X.leftCall (.tally z)) s).support) :
    Aside s.2 r.2.2 := by
  rw [lawWith_via] at h
  refine lawWith_inv (Inv := fun t : X.BoxLog × X.Tb => Aside s.2 t.2) (fun z t k r' h' => k.trans ?_) p (.refl _) r h
  rw [law_hashL] at h'
  obtain ⟨a, h₁, e₁⟩ := (PMF.mem_support_map_iff ..).1 h'
  obtain ⟨e, o⟩ := mem_ro _ h₁
  rw [← e₁]
  show Aside t.2 a.2
  rw [e]
  exact .call rfl o
theorem mem_box {c s r} (h : r ∈ (lawWith X.leftHost (call (R := Left.Ans X) (.inl c)) s).support) : r.2.2 = s.2 := by
  rw [lawWith_call] at h
  obtain ⟨a, -, e⟩ := (PMF.mem_support_map_iff ..).1 h
  rw [← e]
theorem mem_sends {i u last s r} (h : r ∈ (lawWith X.leftHost ((X.boxed μ).sends m i u last y) s).support) : r.2.2 = s.2 ∧ r.1.2 = y := by
  obtain ⟨a, h₁, e₁⟩ := mem_lawWith_map.1 h
  obtain ⟨b, h₂, h₃⟩ := mem_lawWith_seq.1 h₁
  have e₃ := mem_lawWith_pure.1 h₃
  rw [← e₁, e₃]
  exact ⟨mem_box h₂, rfl⟩
theorem mem_commits {i u z s r} (h : r ∈ (lawWith X.leftHost ((X.boxed μ).commits m i u z y) s).support) :
    Aside s.2 r.2.2 ∧ r.1.2.1.1 = y.1.1 := by
  obtain ⟨a, h₁, e₁⟩ := mem_lawWith_map.1 h
  rw [← e₁]
  by_cases o : y.1.2.Open u.g i (u.frame z)
  · obtain ⟨b, h₂, h₃⟩ := mem_lawWith_seq.1 ((congrArg (fun p => a ∈ (lawWith X.leftHost p s).support) (if_pos o)).mp h₁)
    obtain ⟨c, h₄, e₄⟩ := mem_lawWith_map.1 h₃
    rw [← e₄]
    have k : Aside b.2.2 c.2.2 := mem_code (r := c) _ h₄
    exact ⟨mem_box h₂ ▸ k, rfl⟩
  · rw [mem_lawWith_pure.1 ((congrArg (fun p => a ∈ (lawWith X.leftHost p s).support) (if_neg o)).mp h₁)]
    exact ⟨.refl _, rfl⟩
theorem mem_check {i u s r} {o : Option X.G.Test}
    (h : r ∈ (lawWith X.leftHost (o.elim (pure (none, y)) ((X.boxed μ).commits m i u · y)) s).support) :
    Aside s.2 r.2.2 ∧ r.1.2.1.1 = y.1.1 := by
  cases o
  · rw [mem_lawWith_pure.1 h]; exact ⟨.refl _, rfl⟩
  · exact mem_commits h
/-- Outside a reveal, the act of sending adds calls on tallies only, keeps items and runs, and changes tasks and rounds only. -/
theorem mem_speaks {i n u last root r} (q : ¬ u.Reveals X.t)
    (h : r ∈ (lawWith X.leftHost (speaks X.pk (X.boxed μ) m i n u last root y) (L, T)).support) :
    Aside T r.2.2 ∧ r.1.2.2.1.1 = y.1.1 ∧ ∃ a b, r.1.2.1 = { m with tasks := a, trail := b } := by
  obtain ⟨⟨⟨msg, y₁⟩, s⟩, h₁, h₂⟩ := mem_lawWith_seq.1 h
  obtain ⟨e, e'⟩ : s.2 = T ∧ y₁ = y := mem_sends h₁
  obtain ⟨⟨⟨c, y₂⟩, s'⟩, h₃, h₄⟩ := mem_lawWith_seq.1 ((congrArg (fun p => r ∈ (lawWith X.leftHost p s).support) (if_neg q)).mp h₂)
  obtain ⟨a, b⟩ : Aside s.2 s'.2 ∧ y₂.1.1 = y₁.1.1 := mem_check h₃
  rw [mem_lawWith_pure.1 h₄]
  exact ⟨e ▸ a, e' ▸ b, _, _, rfl⟩
end ExactSeeds.Robust.Proof.Start
