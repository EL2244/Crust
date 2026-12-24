import RobustTools.Proof.CertificatesInv
import Adaptive.Records.Proof.Signing
/-! A certificate names an honest party, or a guard falls, only beside a forgery or a clash. -/
noncomputable section
namespace RobustTools.Proof
open Finset Function Classical Common Judging Polynomial
open Adaptive.Records (Scheme)
namespace Signed
variable {N f : ℕ} {J : Judging N f} {Γ : Scheme} {G : Type} {RG : G → Type} {E : Env G RG}

theorem lawWith_each {Q σ β : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {n : ℕ} {F : Fin n → Prog Q R β} {v : Fin n → β}
    {s : σ} (hF : ∀ i, lawWith h (F i) s = .pure (v i, s)) : lawWith h (each n F) s = .pure (v, s) := by
  induction n with
  | zero => exact congrArg (fun w => PMF.pure (w, s)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each, lawWith_seq, hF, PMF.pure_bind, lawWith_seq, ih fun i => hF i.succ, PMF.pure_bind, lawWith_pure]
    exact congrArg (fun w => PMF.pure (w, s)) (Fin.cons_self_tail v)

/-- The answer to a test of a signature. -/
def Passes (logs : Prop) (b : Γ.Book N) (l : Fin N) (x : J.Said) (σ : Γ.Sig) : Prop :=
  Γ.checks (b.key l).1 (J.code x) σ ∧ ¬ (logs ∧ b.Forged l (J.code x) σ)
theorem law_checks (logs : Prop) (l x σ) (u : Γ.Book N × E.σ) :
    lawWith (host Γ N logs E) (checks (J := J) (RG := RG) l x σ) u = .pure (Passes logs u.1 l x σ, u) :=
  (lawWith_call (h := host Γ N logs E) (.inr (.check l (J.code x) σ)) u).trans (PMF.pure_map _ _)

variable (ok : J.Ok) (hash : J.Item → Prog G RG J.Dg) {s : J.State} {b : Γ.Book N}
include ok in
theorem Inv.truthful (i : Inv s b) {l : Fin N} {x : J.Said} {σ} (hl : l ∉ J.corrupt) (h : Passes True b l x σ) : Truthful s x :=
  i.passes ok hl fun no => by_contra fun c => h.2 ⟨trivial, h.1, no, c⟩

include ok in
/-- The judge names an honest party only beside a clash. -/
theorem judge_clash (x : J.Cert Γ) (u : Γ.Book N × E.σ) (i : Inv s u.1) (so : s.Sound x.kid) :
    ∀ r ∈ (lawWith (logged Γ N E) (judge hash x) u).support, (∃ j ∈ r.1.1, j ∉ J.corrupt) → Clash (r.1.2 ++ s.seen) := by
  rintro r hr ⟨named, hn, honest⟩
  by_contra no
  rcases x with ⟨κ, j, sm, σ, v, σs, c, T, g, who⟩ | ⟨κ, d, a, y, σs, T, g, who⟩
  · rw [judge, lawWith_seq, law_checks, PMF.pure_bind, lawWith_seq, lawWith_each fun l => law_checks True l _ _ u, PMF.pure_bind] at hr
    obtain rfl := mem_lawWith_pure.1 hr
    simp only [Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at hn
    obtain ⟨⟨hT, hg, fit, names⟩, rfl⟩ := hn
    have key {x ω} (t : Stands s (.inl x) κ sm ω) (l) (hl : l ∉ J.corrupt) : g.eval ((J.pts c).x l) = ω.value x sm l c := by
      have one {x' ω'} (t' : Stands s (.inl x') κ sm ω') : x' = x ∧ ω' = ω :=
        ⟨Sum.inl.inj (same no t'.1 t.1), Option.some.inj (t'.2.symm.trans t.2)⟩
      obtain ⟨g₀, h1, h2⟩ := (so ω t.2).1 x sm c
      rw [fit_eq (J.pts c) ok.1 hT hg h1 fun l' hl' k => ?_, h2 l (mem_compl.2 hl)]
      rw [(fit l' hl').2, h2 l' (mem_compl.2 k)]
      rcases (fit l' hl').1 with p | ⟨rfl, p, z⟩
      · obtain ⟨x', ω', t', e⟩ := i.truthful ok k p
        obtain ⟨rfl, rfl⟩ := one t'
        exact congrFun e c
      · obtain ⟨x', ω', t', -, e⟩ := i.truthful ok k p
        obtain ⟨rfl, rfl⟩ := one t'
        exact z.trans (congrFun e c).symm
    rcases names with ⟨rfl, p, ne⟩ | ⟨p, ne⟩
    · obtain ⟨x, ω, t, -, e⟩ := i.truthful ok honest p
      exact ne ((key t _ honest).trans (congrFun e c))
    · obtain ⟨x, ω, t, e⟩ := i.truthful ok honest p
      exact ne ((key t _ honest).trans (congrFun e c).symm)
  · obtain ⟨⟨D, u'⟩, hD, hr⟩ := mem_lawWith_seq.1 hr
    replace i : Inv s u'.1 := (mem_digest hash hD).symm ▸ i
    rw [lawWith_seq, law_checks, PMF.pure_bind, lawWith_seq, lawWith_each fun l => law_checks True l _ _ u', PMF.pure_bind] at hr
    obtain rfl := mem_lawWith_pure.1 hr
    simp only [Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at hn
    obtain ⟨⟨hT, hg, fit, names⟩, rfl⟩ := hn
    have one {d' ω'} (t' : Stands s (.inr d') κ D ω') : d' = d := Sum.inr.inj (same no (List.mem_cons_of_mem _ t'.1) List.mem_cons_self)
    have key {ω} (t : s.store κ = some ω) : (∀ l ∉ J.corrupt, g.eval ((J.pts _).x l) = ω.point d l) ∧
        ∀ m ∈ J.members d \ J.corrupt, ω.key d m = g.eval J.slot := by
      obtain ⟨k, ⟨g₀, h1, h0, h2⟩, hk⟩ := (so ω t).2 d
      obtain rfl : g = g₀ := fit_eq (J.pts _) ok.1 hT hg h1 fun l hl k => by
        obtain ⟨d', ω', t', e⟩ := i.truthful ok k (fit l hl).1
        obtain rfl := one t'
        obtain rfl := Option.some.inj (t'.2.symm.trans t)
        rw [(fit l hl).2, h2 l (mem_compl.2 k), e]
      exact ⟨fun l hl => h2 l (mem_compl.2 hl), fun m hm => (hk m hm).trans h0.symm⟩
    rcases names with ⟨rfl, p, ne⟩ | ⟨p, ne⟩
    · obtain ⟨d', ω, t, hm, e⟩ := i.truthful ok honest p
      obtain rfl := one t
      exact ne (by rw [e, (key t.2).2 _ (mem_sdiff.2 ⟨hm, honest⟩)])
    · obtain ⟨d', ω, t, e⟩ := i.truthful ok honest p
      obtain rfl := one t
      exact ne (((key t.2).1 _ honest).trans e.symm)

include ok in
/-- In a logged run a false name and a fallen guard each come with a clash. -/
theorem play_clash (B : J.Adversary Γ RG) : ∀ y ∈ ((Γ.beside N True E).law (play hash B)).support,
    ((∃ z ∈ y.1, z.1 ∉ J.corrupt ∧ y.2.1.Sound z.2) ∨ ∃ κ, y.2.1.fallen κ ∧ y.2.1.Sound κ) → Clash y.2.2 := by
  intro y hy bad
  obtain ⟨u, hu, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  obtain ⟨b, hb, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
  obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
  obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
  obtain ⟨z, hz, hr⟩ := mem_lawWith_seq.1 hr
  have i₀ : Inv (⟨fun _ => none, [], [], fun _ => False⟩ : J.State) (⟨k, [], ∅⟩ : Γ.Book N) :=
    ⟨fun _ h => absurd h (Set.notMem_empty _), fun _ h => (nomatch h), fun _ _ h => h.elim⟩
  have i : Inv z.1.2 z.2.1 := lawWith_serve_inv (Inv := fun s (u : Γ.Book N × E.σ) => Inv s u.1) (step ok hash) B (t := (_, e)) i₀ z hz
  obtain ⟨w, hw, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  rcases bad with ⟨a, ha, honest, so⟩ | ⟨κ, k, so⟩
  · obtain ⟨j, hj, rfl⟩ := Option.mem_map.1 ha
    exact judge_clash ok hash _ _ i so w hw ⟨j, hj, honest⟩
  · exact (i.fallen κ so k).mono (List.subset_append_right ..)

/-- A forger does not read the result of the game that it runs. -/
theorem forger_map {α : Type} (p : Code Γ N RG α) (φ ψ : α → Prop) (j : Fin N) : Scheme.forger (φ <$> p) j = Scheme.forger (ψ <$> p) j := by
  funext vk
  simp only [Scheme.forger, serve_map, bind_map_left]

include ok in
theorem bounded (B : J.Adversary Γ RG) (φ : Option (Fin N × J.Kid) × J.State × List (J.Kid × J.Item × J.Dg) → Prop)
    (h : ∀ y, φ y → (∃ z ∈ y.1, z.1 ∉ J.corrupt ∧ y.2.1.Sound z.2) ∨ ∃ κ, y.2.1.fallen κ ∧ y.2.1.Sound κ) :
    (Γ.beside N False E).Pr (φ <$> play hash B) ≤ bound hash B E := by
  refine ((Adaptive.Records.logged G RG Γ N E).1 _).trans ?_
  rw [bound, add_comm, sum_congr rfl fun j _ => congrArg _ (forger_map _ φ (fun _ => True) j)]
  exact add_le_add_right (Env.pr_mono_map _ _ fun y hy k => play_clash ok hash B y hy (h y k)) _

/-! ## The count of signatures -/

/-- The acts that ask the holder to sign, and the calls that sign under its key. -/
abbrev asking (j : Fin N) : G ⊕ J.Act Γ → Bool := fun
  | .inr (.vouch _ s) => J.prover s = j
  | .inr (.value _ l ..) | .inr (.claim _ l _) | .inr (.point _ l ..) | .inr (.other _ l _) => l = j
  | _ => false
abbrev signing (j : Fin N) : G ⊕ Γ.Call N → Bool := fun | .inr (.sign l _) => l = j | _ => false

theorem digest_calls (j : Fin N) (x : J.Item) : (Judging.digest (Γ := Γ) hash x).Calls (signing j) 0 := by
  unfold Judging.digest
  generalize hash x = p
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask y k ih => exact ⟨Nat.zero_le _, ih⟩
theorem checks_calls (j l : Fin N) (x : J.Said) (σ) : (checks (RG := RG) l x σ : Code Γ N RG _).Calls (signing j) 0 :=
  ⟨Nat.zero_le _, fun _ => trivial⟩
theorem signs_calls (j l : Fin N) (x : J.Said) : (signs (RG := RG) l x : Code Γ N RG _).Calls (signing j) (decide (l = j)).toNat :=
  ⟨le_rfl, fun _ => trivial⟩

theorem parties_calls (j : Fin N) (x : G ⊕ J.Act Γ) (s : J.State) : (parties hash x s).Calls (signing j) (asking j x).toNat := by
  have z {α β : Type} {p : Code Γ N RG α} {k : α → Code Γ N RG β} {n} (hp : p.Calls (signing j) 0) (hk : ∀ a, (k a).Calls (signing j) n) :
      (p >>= k).Calls (signing j) n := by simpa using hp.bind hk
  rcases x with y | _ | l | ⟨κ, ω⟩ | ⟨κ, x⟩ | ⟨κ, l, x, σ⟩ | ⟨κ, m, d⟩ | ⟨κ, l, d, a, a'⟩ | ⟨κ, l, x⟩ <;> simp only [parties]
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · split_ifs
    · exact ⟨Nat.zero_le _, fun _ => trivial⟩
    · trivial
  · trivial
  · refine z (digest_calls hash j _) fun g => ?_
    split_ifs
    · exact (signs_calls j _ _).map
    · trivial
  · cases s.store κ with
    | none => trivial
    | some ω =>
      refine z (digest_calls hash j _) fun g => z (checks_calls j ..) fun _ => ?_
      split_ifs
      · exact (signs_calls j _ _).map
      · trivial
  · cases s.store κ with
    | none => trivial
    | some ω =>
      refine z (digest_calls hash j _) fun g => ?_
      split_ifs
      · exact (signs_calls j _ _).map
      · trivial
  · cases s.store κ with
    | none => trivial
    | some ω =>
      refine z (digest_calls hash j _) fun g => z (checks_calls j ..) fun _ => z (checks_calls j ..) fun _ => ?_
      split_ifs
      · exact (signs_calls j _ _).map
      · trivial
  · exact (signs_calls j _ _).map

theorem each_calls {Q β : Type} {R : Q → Type} {o : Q → Bool} {n : ℕ} {F : Fin n → Prog Q R β} (hF : ∀ i, (F i).Calls o 0) :
    (each n F).Calls o 0 := by
  induction n with
  | zero => trivial
  | succ n ih => exact (hF 0).bind (a := 0) (b := 0) fun _ => (ih fun i => hF i.succ).bind (a := 0) (b := 0) fun _ => trivial

theorem judge_calls (j : Fin N) (x : J.Cert Γ) : (judge hash x).Calls (signing j) 0 := by
  cases x
  · exact (checks_calls j ..).bind (a := 0) (b := 0) fun _ => (each_calls fun _ => checks_calls j ..).bind (a := 0) (b := 0) fun _ => trivial
  · exact (digest_calls hash j _).bind (a := 0) (b := 0) fun _ => (checks_calls j ..).bind (a := 0) (b := 0) fun _ =>
      (each_calls fun _ => checks_calls j ..).bind (a := 0) (b := 0) fun _ => trivial
end Signed

theorem certificates : Certificates := fun _ _ _ _ ok _ _ _ hash B => Signed.bounded ok hash B _ fun _ h => .inl h
theorem guards : Guards := fun _ _ _ _ ok _ _ _ hash B => Signed.bounded ok hash B _ fun _ h => .inr h
theorem signCounts : SignCounts := fun N _ J Γ G RG hash B j q hq => by
  have hq' : B.Calls (Signed.asking j) q := Prog.Calls.of_le (fun x => by rcases x with _ | x <;> [skip; cases x] <;> exact id) hq
  have one : (B.serve (parties hash) ⟨fun _ => none, [], [], fun _ => False⟩).Calls (Signed.signing j) (1 * q) :=
    Prog.Calls.serve (fun x s => by rw [one_mul]; exact Signed.parties_calls hash j x s) hq' _
  rw [one_mul] at one
  have all : (play hash B).Calls (Signed.signing j) (q + 0) :=
    one.bind fun y => (Signed.judge_calls hash j y.1).bind (a := 0) (b := 0) fun _ => trivial
  exact Prog.Calls.of_le (fun x => by rcases x with _ | x <;> [skip; cases x] <;> exact id) all

end RobustTools.Proof
