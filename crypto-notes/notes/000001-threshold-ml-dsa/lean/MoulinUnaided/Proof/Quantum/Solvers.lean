import MoulinUnaided.Proof.Quantum.Lift
import Common.Tools.Same
/-! # The solvers around the circuit -/
noncomputable section
namespace MoulinUnaided.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum _root_.Quantum.Lifting
open IdealSigner (Oracle Instance Output State Table)
section
variable {Q G Z α β σ : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type} {S : Regs}

/-- A host that answers each call by one call keeps the count of classical calls on live branches. -/
theorem live_passed {o : Q → Bool} {a : G → Bool} {host : (x : Q) → σ → Prog G RG (R x × σ)} {last : α → σ → Prog G RG β} {m}
    (all : ∀ x, o x) (pw : Law.Pointwise o a 1 host) (hl : ∀ r s, Law.Calls a (last r s) m) {t : Tree S Q R α} {c j q d h ψ s n}
    (ht : t.Caps c (Law.Plain o · j) q d h) (u : t.Live o ψ n) : (t.serve host last s).Live a ψ (n + m) := by
  induction t generalizing q d h ψ n with
  | ret b =>
    have : (after (last b s) (.ret : β → Tree S G RG β)).Live a ψ (m + 0) :=
      live_after ((Law.calls_iff.1 (hl b s)).imp fun _ _ _ => trivial)
    exact this.mono (by omega)
  | draw p f ih => exact fun b hb => ih b (ht b hb) (u b hb)
  | ask x f ih =>
    have h1 : 1 ≤ n := by simpa [all x] using u.1
    obtain ⟨g, hg, eq⟩ := pw x s (all x)
    rw [show n + m = 1 + (n - (o x).toNat + m) by simp [all x]; omega]
    refine live_after ?_
    rw [eq]
    exact Law.spends_map.2 ((Law.calls_iff.1 hg.calls).imp fun r _ _ => (ih r (ht.2 r) (u.2 r)).mono (Nat.le_add_left ..))
  | act m op f ih => exact fun i hi => ih i (ht.2 i) (u i hi)
  | layer l f t ih =>
    have v := Live.serve (Live.imp u fun v hv => ih ht.2.2.2 hv) host s
    rw [serve_every fun x => stays_plain pw (ht.1 x)] at v
    exact Live.imp (Live.bind_iff.1 v) fun _ y => y
theorem keeps_up (ν : (z : Z) → PMF (V z)) (p : Prog Q R α) (T) :
    (p.via fun y => Prog.ask (R := Two R V) (.inl y) .ret).serve (keeps ν) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem calls_up {c : Q ⊕ Z → Bool} {p : Prog Q R α} {n : ℕ} (h : p.Calls (fun y => c (.inl y)) n) :
    Law.Calls c (p.via fun y => Prog.ask (R := Two R V) (.inl y) .ret) n := by
  induction p generalizing n with
  | ret => trivial
  | draw q k ih => exact fun x _ => ih x (h x)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
/-- The host that makes room for a further family of calls. -/
def widen : (x : Q ⊕ Z) → σ → Prog ((Q ⊕ G) ⊕ Z) (Two (Two R RG) V) (Two R V x × σ)
  | .inl y, k => .ask (.inl (.inl y)) (.ret ⟨·, k⟩)
  | .inr z, k => .ask (.inr z) (.ret ⟨·, k⟩)
theorem widen_keeps (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) α) (k : σ) (T) :
    (p.serve (widen (RG := RG)) k).serve (keeps ν) T =
      (fun r => ((r.1, k), r.2)) <$> (p.serve (keeps ν) T).via fun y => call (R := Two R RG) (.inl y) := by
  induction p generalizing T with
  | ret a => rfl
  | draw q f ih => exact congrArg (Prog.draw q) (funext fun b => ih b T)
  | ask x f ih =>
    rcases x with y | z
    · exact congrArg (Prog.ask _) (funext fun b => ih b T)
    · show Prog.bind (keeps ν (.inr z) T) _ = _ <$> Prog.via _ (Prog.bind (keeps ν (.inr z) T) _)
      simp only [keeps]
      cases T z with
      | some v => exact ih v T
      | none => exact congrArg (Prog.draw _) (funext fun b => ih b _)
theorem widen_run {γ δ : Type} (ν : (z : Z) → PMF (V z)) (pre : Prog (Q ⊕ G) (Two R RG) γ) (g : γ → σ)
    (D : σ → Prog (Q ⊕ Z) (Two R V) β) (post : β → σ → Prog Q R δ) :
    aside ν (((fun x => (g x, g x)) <$> pre.via fun y => Prog.ask (.inl y) .ret) >>= fun y => (D y.1).serve widen y.2 >>= fun r =>
      (post r.1 r.2).via fun y => Prog.ask (.inl (.inl y)) .ret) =
    pre >>= fun x => (aside ν (D (g x)) >>= fun b => post b (g x)).via fun y => call (R := Two R RG) (.inl y) := by
  have up (p : Prog Q R δ) (T) : (p.via fun y => Prog.ask (R := Two (Two R RG) V) (.inl (.inl y)) .ret).serve (keeps ν) T =
      (·, T) <$> p.via fun y => call (R := Two R RG) (.inl y) := by
    rw [← keeps_up, via_via]; rfl
  simp only [aside, serve_seq, widen_keeps, keeps_up, up, _root_.map_bind, bind_map_left, Functor.map_map, id_map', via_bind]
end

variable {β : Type} {last : Output → Instance → State × Table → IdealSigner.Code β}
theorem solves (l : ∀ C, IdealSigner.Light C last) : Solves last := fun Q C 𝒜 q d h M u => by
  have r := (l Q.signer).2.2.2.2.2.2 _ q d (h + 462 * M) _ (circuit_sends C u)
  have a := (r.1 (circuit_caps C u)).1
  have e : calls h M = 64 * (96 * M + 2) + 1 * (h + 462 * M) := by unfold calls; omega
  refine ⟨fun i => (a i).1, ⟨⟨u.1.1, fun i => (a i).2.1.2 ()⟩, fun i => e ▸ (a i).2.2.2⟩, fun i => (a i).2.2.1, fun enc c v => ?_⟩
  obtain ⟨G, _, _, enc', side, -, z⟩ := r.2 enc (fun y hy => by cases y <;> first | exact c (.oracle _) rfl | cases hy)
    (((lifted Q C).2.2 𝒜 q d h M u).2.2.2 enc v)
  rw [one_mul q, one_mul d, ← e] at z
  exact ⟨G, _, _, enc', side, z⟩

variable {pre S N} {F : (Instance → World.rom.Prog β) → Instance → World.rom.Prog (Bytes × Sig)}
theorem carry_host : (carry pre S N F).host = widen := funext fun | .inl _ => rfl | .inr _ => rfl
theorem carry_pointwise : Law.Pointwise (Sum.elim (fun _ => true) fun _ => true) (Sum.elim Sum.isLeft fun _ => true) 1
    (carry pre S N F).host
  | .inl y, _, _ => ⟨.ask (.inl (.inl y)) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  | .inr z, _, _ => ⟨.ask (.inr z) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
theorem carry_run (hF : ∀ D k, F D k = D k >>= fun b => F (fun _ => pure b) k) (D : Instance → IdealSigner.Code β) (k) :
    aside Oracle.law ((carry pre S N F).run D k) =
      LowBits.reduce .rom pre S N (LowBits.silent .rom (F fun i => aside Oracle.law (D i))) k := by
  unfold Code.run
  rw [carry_host]
  refine (widen_run Oracle.law (each N fun _ => LowBits.probe .rom pre k) _ D fun b k => F (fun _ => pure b) k).trans ?_
  exact congrArg (Prog.bind _) (funext fun rows => congrArg (Prog.via _) (hF (fun i => aside Oracle.law (D i)) _).symm)
theorem carries {w} (l : ∀ C, IdealSigner.Light C last) (hF : ∀ D k, F D k = D k >>= fun b => F (fun _ => pure b) k)
    (hw : ∀ b k, (F (fun _ => pure b) k).Calls (fun _ => true) w) : Carries last pre S N F w := fun Q C 𝒜 q d h M u => by
  obtain ⟨a, ⟨m, live⟩, -⟩ := solves l Q C 𝒜 q d h M u
  refine ⟨fun k => ?_, ⟨m.1, fun k => caps_after_none fun y => caps_serve _ (m.2 y.1)
    (fun f s v => plain_served carry_pointwise v s) _⟩, fun k => ?_⟩
  · have b : Alike ((carry pre S N F).run (solver Q C 𝒜 last h M).shadow k) (((solver Q C 𝒜 last h M).inside (carry pre S N F)).shadow k) := by
      refine (congrArg (Alike _) (shadow_after _ _ _)).mpr ?_
      exact Alike.bind_right _ fun y => shadow_serve _ (m.2 y.1) (fun f v => stays_plain carry_pointwise v) _ _
    refine Prog.Same.trans ?_ (.of_alike (Alike.fmap (Alike.serve_left b _ _) _))
    refine Prog.Same.trans ?_ (.of_eq (carry_run hF _ k).symm)
    refine Prog.Same.right _ fun rows => Prog.Same.via ?_ _
    exact (Prog.Same.of_eq (hF _ _)).trans ((Prog.Same.left (a _) _).trans (.of_eq (hF (fun i => aside Oracle.law
      ((solver Q C 𝒜 last h M).shadow i)) _).symm))
  · rw [add_assoc]
    refine live_after (Law.spends_map.2 ((Law.calls_iff.1 (calls_up ?_)).imp fun _ _ _ => (live_passed (by rintro (_ | _) <;> rfl)
      carry_pointwise (fun b k => ?_) (m.2 _) (live _)).mono (Nat.le_add_left ..)))
    · refine (Prog.Calls.each (a := 1) fun _ => ?_).mono (by omega)
      refine fun m => ⟨Nat.zero_le _, ?_⟩
      rintro (_ | s)
      exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
    · refine law_mono (Prog.Calls.via (k := 1) (fun y => ?_) (hw b k)).law (by omega)
      exact ⟨le_rfl, fun _ => trivial⟩
theorem solvers : Solvers := fun c =>
  ⟨⟨solves fun C => (c C).1, solves fun C => (c C).2.1, solves fun C => (c C).2.2.1, solves fun C => (c C).2.2.2⟩, fun pre S N L =>
    ⟨carries (fun C => (c C).1) (fun D k => (bind_pure _).symm) fun _ _ => trivial,
      carries (fun C => (c C).2.1) (fun _ _ => rfl) fun b k => Prog.Calls.sample_bind fun m => Prog.Calls.bind_le
        (Prog.Calls.sign (k := 1) (fun _ => Prog.Calls.call_one _) 55 L k.1 b m) (fun _ => Prog.Calls.pure _ 0) (by omega)⟩⟩
end MoulinUnaided.Quantum
