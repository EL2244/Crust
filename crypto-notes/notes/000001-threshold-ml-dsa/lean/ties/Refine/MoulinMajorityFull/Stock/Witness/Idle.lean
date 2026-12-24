import Refine.MoulinMajorityFull.Stock.Witness.Wide
/-! # The solvers over an attacker that makes no call

Each layer under such an attacker makes no call that reaches a challenge. So the two worlds of each decision problem run
alike, and the solver of SelfTargetMSIS returns an empty answer. -/
noncomputable section
namespace Refine.MoulinMajorityFull.Stock
open Classical Function Common Shared.Games Moulin.Proof MoulinMajority
variable {I Q α I' Q' α' β σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- The program makes only calls that ok admits, and each result meets P. -/
def Only (ok : Q → Prop) (P : α → Prop) : Common.Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Only ok P (k b)
  | .ask x k => ok x ∧ ∀ r, Only ok P (k r)
theorem Only.bind {ok : Q → Prop} {P : α → Prop} {P' : β → Prop} {f : α → Common.Prog Q R β} (hf : ∀ a, P a → Only ok P' (f a)) :
    ∀ {p : Common.Prog Q R α}, Only ok P p → Only ok P' (p.bind f)
  | .ret a, h => hf a h
  | .draw _ _, h => fun b => Only.bind hf (h b)
  | .ask _ _, h => ⟨h.1, fun r => Only.bind hf (h.2 r)⟩
theorem Only.mono {ok ok' : Q → Prop} {P P' : α → Prop} (h1 : ∀ x, ok x → ok' x) (h2 : ∀ a, P a → P' a) :
    ∀ {p : Common.Prog Q R α}, Only ok P p → Only ok' P' p
  | .ret a, h => h2 a h
  | .draw _ _, h => fun b => Only.mono h1 h2 (h b)
  | .ask x _, h => ⟨h1 x h.1, fun r => Only.mono h1 h2 (h.2 r)⟩
theorem Only.any : ∀ p : Common.Prog Q R α, Only (fun _ => True) (fun _ => True) p
  | .ret _ => trivial
  | .draw _ k => fun b => Only.any (k b)
  | .ask _ k => ⟨trivial, fun r => Only.any (k r)⟩
theorem Only.serve {ok : Q → Prop} {ok' : Q' → Prop} {P : α → Prop} {h : (x : Q) → σ → Common.Prog Q' R' (R x × σ)} {Inv : σ → Prop}
    (hh : ∀ x s, ok x → Inv s → Only ok' (fun r => Inv r.2) (h x s)) :
    ∀ {p : Common.Prog Q R α} {s : σ}, Only ok P p → Inv s → Only ok' (fun r => P r.1 ∧ Inv r.2) (p.serve h s)
  | .ret _, _, hp, hs => ⟨hp, hs⟩
  | .draw _ _, _, hp, hs => fun b => Only.serve hh (hp b) hs
  | .ask x _, s, hp, hs => Only.bind (fun r hr => Only.serve hh (hp.2 r.1) hr) (hh x s hp.1 hs)
theorem Only.via {ok : Q → Prop} {ok' : Q' → Prop} {P : α → Prop} {τ : (x : Q) → Common.Prog Q' R' (R x)}
    (hτ : ∀ x, ok x → Only ok' (fun _ => True) (τ x)) : ∀ {p : Common.Prog Q R α}, Only ok P p → Only ok' P (p.via τ)
  | .ret _, h => h
  | .draw _ _, h => fun b => Only.via hτ (h b)
  | .ask x _, h => Only.bind (fun r _ => Only.via hτ (h.2 r)) (hτ x h.1)
/-- A layer whose steps make only admitted calls below, beside calls of its own oracles. -/
theorem Only.run (L : Common.Layer I R α I' R' α') {ok : Q → Prop} {ok' : Q' → Prop} {PA : α → Prop} {P : α' → Prop}
    (Inv : L.σ → Prop) {A : I → Common.Prog Q R α} (hA : ∀ i, Only ok PA (A i)) (i : I')
    (first : Only (Sum.elim ok' fun _ => True) (fun y => Inv y.2) (L.first i))
    (host : ∀ x s, ok x → Inv s → Only (Sum.elim ok' fun _ => True) (fun r => Inv r.2) (L.host x s))
    (last : ∀ a s, PA a → Inv s → Only (Sum.elim ok' fun _ => True) P (L.last a s)) : Only ok' P (L.run A i) := by
  have body := Only.bind (fun y hy => Only.bind (fun r hr => last r.1 r.2 hr.1 hr.2) (Only.serve host (hA y.1) hy)) first
  have keep := Only.serve (ok' := ok') (h := Common.keeps L.ν) (Inv := fun _ => True) (s := fun _ => none) (by
    rintro (x | z) T hx -
    · exact ⟨hx, fun _ => trivial⟩
    · simp only [Common.keeps]
      split
      · trivial
      · exact fun _ => trivial) body trivial
  exact Only.bind (f := fun r => .ret r.1) (fun r hr => hr.1) keep
theorem Only.comp {I'' Q'' α'' : Type} {R'' : Q'' → Type} {L : Common.Layer I R α I' R' α'} {L' : Common.Layer I' R' α' I'' R'' α''}
    {A : I → Common.Prog Q R α} {i : I''} {ok : Q'' → Prop} {P : α'' → Prop} (h : Only ok P (L'.run (L.run A) i)) :
    Only ok P ((L.comp L').run A i) := by rwa [Hop.run_comp]
/-- No call at all. -/
abbrev none' : Q → Prop := fun _ => False
theorem serve_quiet {P : α → Prop} (h h' : (x : Q) → σ → Common.Prog Q' R' (R x × σ)) :
    ∀ {p : Common.Prog Q R α} (s : σ), Only none' P p → p.serve h s = p.serve h' s
  | .ret _, _, _ => rfl
  | .draw _ _, s, hp => congrArg _ (funext fun b => serve_quiet h h' s (hp b))
  | .ask _ _, _, hp => hp.1.elim
theorem odds_false : ∀ {p : Common.Prog Empty Common.Nothing Bool}, Only none' (· = false) p → Common.fixed (fun _ => ()) p true = 0
  | .ret a, h => by rw [show a = false from h]; exact PMF.pure_apply_of_ne _ _ (by decide)
  | .draw q k, h => by
    show (q.bind _) true = 0
    simp only [PMF.bind_apply, fun b => odds_false (h b), mul_zero, tsum_zero]
  | .ask _ _, h => h.1.elim
theorem law_false : ∀ {p : P Prop} (T), Only (fun _ => True) (¬ ·) p → law p T True = 0
  | .ret a, _, h => PMF.pure_apply_of_ne _ _ fun e => h (e ▸ trivial)
  | .draw q k, T, h => by
    show (q.bind _) True = 0
    simp only [PMF.bind_apply, fun b => law_false T (h b), mul_zero, tsum_zero]
  | .ask x k, T, h => by
    unfold law
    split
    · exact law_false T (h.2 _)
    · simp only [PMF.bind_apply, fun b T => law_false T (h.2 b), mul_zero, tsum_zero]

variable {G : Setup} (k : Kit G) (N : ℕ) (o : Forgery G)
/-- The front over the idle attacker makes no call and names a forgery. -/
theorem front_idle (i : Party G → Bytes) :
    Only none' (fun t => ∃ no m σ, t.2.1.2 = .forged no m σ) (OnBytes.front k 0 (adversary k N (reading (idle o))) i) := by
  refine Only.run (Approvals.approvalLayer k fun o : OnBytes.End G => OnBytes.tested o.1) (ok := none')
    (PA := fun e => ∃ no m σ, e.1 = .inl (.forged no m σ)) (fun _ => True) (fun pk => ?_) i trivial (fun _ _ h => h.elim) ?_
  · rw [met_adversary]
    exact ⟨_, _, _, rfl⟩
  · rintro ⟨_, e⟩ s ⟨no, m, σ, rfl⟩ -
    exact ⟨no, m, σ, rfl⟩
theorem probe_quiet (s : Wires G) (hs : s.stored = []) (ok) : Only ok (fun _ => True) (ByteMove.probe s) := by
  unfold ByteMove.probe
  rw [hs]
  exact fun _ => trivial
theorem cca_quiet {ι : Type} [Fintype ι] (K : Kem) (m : ℕ) {D : (ι → Bytes) → Common.Prog (ManyKeys.Ask ι) ManyKeys.Ask.Reply Bool}
    (h : ∀ i, Only none' (fun _ => True) (D i)) : ManyKeys.cca K ι m D = 0 := by
  have e : (ManyKeys.game K ι m true).run D () = (ManyKeys.game K ι m false).run D () := by
    unfold Common.Layer.run
    refine congrArg _ (congrArg _ (funext fun y => ?_))
    exact congrArg (Common.Prog.bind · _) (serve_quiet _ _ _ (h _))
  rw [ManyKeys.cca, Common.Game.chance, Common.Game.chance, e, sub_self, abs_zero]
theorem key_quiet (C : Box.Caps) {D : Reduction.Inner} (h : ∀ i, Only none' (fun _ => True) (D i)) :
    Chain.mlwe ((Reduction.toMLWE C).run D) = 0 := by
  have h5 (i) : Only none' (· = false) ((Reduction.toMLWE C).run D i) := by
    refine Only.run (Reduction.toMLWE C) (fun s : Chain.State => s.named = none) h i ?_ (fun _ _ h => h.elim)
      fun a s _ hs => ?_
    · exact rfl
    show Only _ _ (Hop.lower (Chain.ending a s))
    unfold Chain.ending
    rw [show Chain.State.named s = none from hs]
    exact rfl
  generalize (Reduction.toMLWE C).run D = E at h5
  unfold Chain.mlwe Common.odds
  rw [odds_false, odds_false]
  · simp
  · exact fun _ => h5 _
  · exact fun _ _ => h5 _
theorem sis_quiet (C : Box.Caps) {D : Reduction.Inner} (h : ∀ i, Only none' (fun _ => True) (D i)) :
    Shared.Gauss.selfTarget ((Reduction.toSelfTarget C).run D) = 0 := by
  have h6 (i) : Only (fun _ => True) (fun x => x.1 = []) ((Reduction.toSelfTarget C).run D i) := by
    refine Only.run (Reduction.toSelfTarget C) (fun s : Chain.State => s.named = none) h i ?_ (fun _ _ h => h.elim) ?_
    · exact rfl
    rintro a ⟨_, _, _, _, _⟩ - rfl
    exact rfl
  generalize (Reduction.toSelfTarget C).run D = E at h6
  unfold Shared.Gauss.selfTarget Pr
  rw [law_false]
  · rfl
  · rintro ⟨A, t⟩
    show Only _ _ (Common.Prog.bind (E (A, t)) _)
    refine Only.bind ?_ (h6 (A, t))
    rintro ⟨mu, w1, z⟩ (rfl : mu = [])
    exact ⟨trivial, fun _ => ⟨trivial, fun _ e => absurd e.1 (by decide)⟩⟩
section
variable {B : ByteAdversary G (Approvals.LayerOutput G (OnBytes.End G))} (hB : ∀ i, Only none' (fun t => ∃ no m σ, t.2.1.2 = .forged no m σ) (B i))
include hB
theorem probed_quiet (i : Party G → Bytes) : Only none' (fun _ => True) ((OnBytes.probed k 0).run B i) := by
  refine Only.comp (Only.comp ?_)
  refine Only.run _ (ok := fun x => ∃ y, x = .inl y) (PA := fun _ => True) (fun _ => True) (fun i => ?_) i ?_ ?_ ?_
  · refine Only.run _ (ok := fun x => x = .look) (PA := fun _ => True) (fun _ => True) (fun i => ?_) i ?_ ?_ ?_
    · refine Only.run _ (fun s : Wires G => s.stored = []) hB i ?_ (fun _ _ h => h.elim) fun a s _ hs => ?_
      · exact rfl
      refine ⟨rfl, fun y => Only.bind (fun _ _ => ?_) (probe_quiet s hs _)⟩
      trivial
    · trivial
    · rintro _ s rfl -
      exact ⟨⟨_, rfl⟩, fun _ => trivial⟩
    · exact fun _ _ _ _ => trivial
  · trivial
  · rintro _ s ⟨y, rfl⟩ -
    refine Only.via (fun _ _ => ?_) (Only.any _)
    exact ⟨trivial, fun _ => trivial⟩
  · intro a s _ _
    refine Only.via (fun _ _ => ?_) (Only.any _)
    exact ⟨trivial, fun _ => trivial⟩
theorem kem_idle : ManyKeys.advantage k ((safe k false).run ((OnBytes.probed k 0).run B)) = 0 := by
  have h1 := probed_quiet k hB
  generalize (OnBytes.probed k 0).run B = D at h1
  have h2 (i) : Only none' (fun _ => True) ((safe k false).run D i) :=
    Only.run _ (fun _ => True) h1 i trivial (fun _ _ h => h.elim) fun _ _ _ _ => trivial
  generalize (safe k false).run D = D' at h2
  unfold ManyKeys.advantage
  refine cca_quiet k.K k.m fun i => ?_
  exact Only.run (ManyKeys.toMany k) (fun _ => True) h2 i (fun _ => trivial) (fun _ _ h => h.elim) fun _ _ _ _ => trivial
theorem reduced_quiet (i : Unit) : Only none' (fun w => ∃ no m σ, w = .forged no m σ) (MoulinMajority.reduced (k := k) (fun i => (·.2.1.2) <$> B i) i) := by
  let W : Win → Prop := fun w => ∃ no m σ, w = .forged no m σ
  have h0 (i) : Only none' W ((·.2.1.2) <$> B i) := Only.bind (fun _ h => h) (hB i)
  refine Only.comp (Only.comp ?_)
  have a (i) := Only.run (wire k Win) (ok' := none') (P := W) (fun _ => True) h0 i trivial (fun _ _ h => h.elim) fun _ _ h _ => h
  have b (i) := Only.run (vault true _ Win) (ok' := none') (P := W) (fun _ => True) a i trivial (fun _ _ h => h.elim)
    fun _ _ h _ => h
  exact Only.run (MoulinMajority.relay k Win) (fun _ => True) b i (fun _ => trivial) (fun _ _ h => h.elim) fun _ _ h _ => h
theorem core_quiet (κ : ℕ) (i : Mat) : Only none' (fun _ => True) ((Reduction.keyFree G.caps).run ((Reduction.oneKey G.caps κ).run
    ((simulator G).run (MoulinMajority.reduced (k := k) fun i => (·.2.1.2) <$> B i))) i) := by
  have h1 := reduced_quiet k hB
  generalize MoulinMajority.reduced (k := k) (fun i => (·.2.1.2) <$> B i) = D at h1
  have h2 (i) : Only none' (fun _ => True) ((simulator G).run D i) :=
    Only.run _ (fun _ => True) h1 i trivial (fun _ _ h => h.elim) (by rintro _ s ⟨no, m, σ, rfl⟩ -; trivial)
  have h3 (i) : Only none' (fun _ => True) ((Reduction.oneKey G.caps κ).run ((simulator G).run D) i) :=
    Only.run _ (fun _ => True) h2 i trivial (fun _ _ h => h.elim) fun _ _ _ _ => trivial
  exact Only.run _ (fun _ => True) h3 i (fun _ => trivial) (fun _ _ h => h.elim) fun _ _ _ _ => trivial
end
theorem solved_idle : Solved k N (reading (idle o)) 0 0 := by
  have hB := front_idle k N o
  unfold Solved
  generalize OnBytes.front k 0 (adversary k N (reading (idle o))) = B at hB
  refine ⟨(kem_idle k hB).le, fun κ _ => ?_⟩
  have h := @core_quiet G k B hB κ
  generalize (Reduction.keyFree G.caps).run _ = D at h
  exact ((congrArg₂ (· + ·) (key_quiet G.caps (D := D) h) (sis_quiet G.caps (D := D) h)).trans (add_zero 0)).le

theorem idle_met : IdleMet := fun N o => by
  have caps : OnBytes.Caps wideKit (sent (2 ^ 40)) :=
    let ⟨a, b, c, d, _, e⟩ := wide_met.2.2.2.1; ⟨a, b, c, d, by simp [sent], e⟩
  have reach : Reach wideKit (2 ^ 40) := by simp only [Reach, sent, wide]; norm_num
  exact ⟨fun _ => trivial, fun _ => trivial, caps, reach, solved_idle _ N o,
    (sizes.calls64 _ _ _ 0 0 0 0 0 caps reach (wide_clash.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl
      (by positivity) (by positivity)).2.1⟩
end Refine.MoulinMajorityFull.Stock
