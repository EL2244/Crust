import MoulinMajority.Proof.LinkKept
import MoulinMajority.Proof.RealYCount
import MoulinMajority.Proof.RealYMates
import MoulinMajority.Proof.RealYTag
open Common.Hop MoulinMajority.Linking.Mch
noncomputable section
namespace MoulinMajority.ByteMove.YKept
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch MoulinMajority.Linking.Keep.Act
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (val play lower raise)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type}

def probeV (w : Wires G) : Prog (Vault G) Vault.Reply Bool := do
  let u ← fresh 64
  (·.any id) <$> ((w.stored ×ˢ w.stored).filter fun p => SameKey p.1 p.2).mapM fun p => do
    let τ ← (Prog.ask (Vault.sec (.tag (p.1.2.2.2 p.2.1) [text "keyed", u]) rfl) .ret : Prog (Vault G) Vault.Reply Bytes)
    (!·) <$> (Prog.ask (Vault.sec (.check (p.2.2.2.2 p.1.1) [text "keyed", u] τ) rfl) .ret : Prog (Vault G) Vault.Reply Bool)
theorem via_mapM {Q Q' ι β : Type} {R : Q → Type} {R' : Q' → Type} (r : (x : Q) → Prog Q' R' (R x))
    (f : ι → Prog Q R β) (l : List ι) : (l.mapM f).via r = l.mapM fun i => (f i).via r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mapM_cons]
    rw [Hop.via_bind]
    congr 1
    funext b
    rw [Hop.via_bind, ih]
    rfl
theorem probe_via (w : Wires G) :
    probe w = (probeV w).via fun y => (.ask (.inl y) .ret : Prog (Vault G ⊕ Empty) (Two Vault.Reply Nothing) _) := by
  unfold probe probeV
  simp only [Hop.via_bind, Hop.via_map, via_mapM]
  rfl
theorem keyed_run (k : Kit G) (A : ByteAdversary G α) (pk) :
    (wireKeyed k α).run A pk = (A pk).serve (Wires.answer k) { pk := pk } >>= fun r => probeV r.2 := by
  refine Eq.trans (congrArg (aside _) ?_) (aside_via _ _)
  rw [Hop.via_bind, Hop.via_serve]
  exact congrArg (Prog.bind _) (funext fun (r : α × Wires G) => probe_via r.2)

variable (k : Kit G) (g : Fix')
theorem inv_steps (ok : k.Ok) : (∀ pk x, Keep.Inv k g { pk := pk } ((.init, { seeds := x }, {}), {})) ∧
    (∀ s σ, Keep.Inv k g s σ → Calm σ) ∧
    ∀ x s σ, Keep.Inv k g s σ → ¬ Excused σ → Runs k g (fun y σ' => Keep.Inv k g y.2 σ') (Wires.answer k x s) σ := by
  have fa := Keep.facts
  refine ⟨fun _ _ => inv_init, fun _ _ i => i.1.calm, fun x s σ i e => ?_⟩
  cases x with
  | ora z => exact runs_idle i trivial fun _ _ i => i
  | fn f =>
    cases f with
    | g w y =>
      refine Runs.bind (runs_idle i trivial fun z σ' i' => ?_)
      split_ifs
      exacts [runs_idle i' trivial fun _ _ i => i, i']
    | hash y => exact runs_idle i trivial fun _ _ i => i
    | prf key w y => exact runs_idle i trivial fun _ _ i => i
  | committee ρ data => exact runs_of (ok_roster ok i ρ data) e
  | outside h ct y a b lo hi => exact runs_of (ok_outsideAct fa ok i h ct y a b lo hi) e
  | start j data => exact runs_of (ok_opening fa ok i j data) e
  | reply c common private' => exact runs_of (ok_replyAct fa ok i c common private') e
  | abort c => exact runs_of (ok_stop i c) e
  | sign c data => exact runs_of (ok_wave fa ok i c data) e
  | hedge y n => exact runs_of (ok_hedge i y n) e
  | refused c o => exact runs_of (ok_refused i c o) e

def Fine (s : Wires G) (σ : Mach G) : Prop := Mch.Out (view σ) ∨ Keep.Inv k g s (view σ) ∧ ¬ Excused (view σ)
theorem walk_fine (ok : k.Ok) (p : Prog (ByteMove G) Reply α) : ∀ s σ, Fine k g s σ →
    At g (fun r => Fine k g r.1.2 r.2) ((p.serve (Wires.answer k) s).serve (hostM k) σ) := by
  obtain ⟨-, -, step⟩ := inv_steps k g ok
  induction p with
  | ret a => exact fun s σ h => at_pure h
  | draw p f ih => exact fun s σ h => at_draw fun b => ih b s σ h
  | ask x f ih =>
    intro s σ h
    refine (serve_bind' ..) ▸ at_bind (P := fun r => Fine k g r.1.2 r.2) ?_ fun r h => ih r.1.1 r.1.2 r.2 h
    rcases h with h | h
    exacts [(at_out k g ok _ _ h).mono fun _ => .inl, at_runs k g ok _ _ h.2 (step x s _ h.1 h.2)]

open MoulinMajority.ByteMove.YTag in
theorem pair_at (n1 n2 : ℕ) (y : List Bytes) (σ : Mach G)
    (e : σ.1.2.1.pairs.getD n1 (.inr []) = σ.1.2.1.pairs.getD n2 (.inr [])) :
    At g (fun r : Bool × Mach G => r.1 = false ∧ YTag.Same σ r.2)
      ((do let τ ← (Prog.ask (Vault.sec (.tag n1 y) rfl) .ret : Prog (Vault G) Vault.Reply Bytes)
           (!·) <$> (Prog.ask (Vault.sec (.check n2 y τ) rfl) .ret : Prog (Vault G) Vault.Reply Bool)).serve (hostM k) σ) := by
  rw [serve_bind', serve_one]
  refine at_bind (tag_at k g n1 y rfl σ) fun r ⟨hτ, S, T⟩ => ?_
  rw [Mch.serve_map, serve_one]
  refine at_map ((check_at k g n2 y r.1 rfl r.2).mono fun r' ⟨hc, S'⟩ => ⟨?_, S.trans S'⟩)
  have e2 : r.2.1.2.1.pairs.getD n2 (.inr []) = σ.1.2.1.pairs.getD n1 (.inr []) := by rw [S.1, e]
  rw [hc (fun c hc' => T c (e2 ▸ hc')), e2, hτ]
  simp
open MoulinMajority.ByteMove.YTag in
theorem pairs_at (u : Bytes) (L : List ((Party G × Bytes × KeyInfo × (Party G → ℕ)) × (Party G × Bytes × KeyInfo × (Party G → ℕ))))
    (σ : Mach G) (hL : ∀ p ∈ L, σ.1.2.1.pairs.getD (p.1.2.2.2 p.2.1) (.inr []) = σ.1.2.1.pairs.getD (p.2.2.2.2 p.1.1) (.inr [])) :
    At g (fun r : List Bool × Mach G => (∀ b ∈ r.1, b = false) ∧ YTag.Same σ r.2) ((L.mapM fun (p : (Party G × Bytes × KeyInfo × (Party G → ℕ)) × (Party G × Bytes × KeyInfo × (Party G → ℕ))) => do
      let τ ← (Prog.ask (Vault.sec (.tag (p.1.2.2.2 p.2.1) [text "keyed", u]) rfl) .ret : Prog (Vault G) Vault.Reply Bytes)
      (!·) <$> (Prog.ask (Vault.sec (.check (p.2.2.2.2 p.1.1) [text "keyed", u] τ) rfl) .ret :
        Prog (Vault G) Vault.Reply Bool)).serve (hostM k) σ) := by
  induction L generalizing σ with
  | nil => exact at_pure ⟨by simp, YTag.Same.refl σ⟩
  | cons p L ih =>
    rw [List.mapM_cons, serve_bind']
    refine at_bind (pair_at k g _ _ _ σ (hL p (by simp))) fun r ⟨h1, S⟩ => ?_
    rw [serve_bind']
    refine at_bind (ih r.2 fun q hq => by rw [S.1]; exact hL q (by simp [hq])) fun r' ⟨h2, S'⟩ => ?_
    exact at_pure ⟨by simpa [h1] using h2, S.trans S'⟩
theorem probe_end (ok : k.Ok) (s : Wires G) (σ : Mach G) (h : Fine k g s σ) :
    At g (fun r : Bool × Mach G => ¬ (Log.verdict r.1 r.2.1.2 ∧ ¬ r.2.1.2.2.Clash ∧ ¬ r.2.2.hit))
      ((probeV s).serve (hostM k) σ) := by
  rcases h with h | ⟨i, ne⟩
  · refine (at_out k g ok _ _ h).mono fun r u v => ?_
    rcases u with u | u | u
    · exact v.2.1 u
    · exact v.2.2 u
    · have b : r.2.1.2.2.bad = false := u.2
      simp [Log.verdict, b] at v
      exact u.1 v.1.2
  · have calm := (inv_steps k g ok).2.1 s _ i
    have hL : ∀ x ∈ s.stored, ∀ y ∈ s.stored, SameKey x y →
        σ.1.2.1.pairs.getD (x.2.2.2 y.1) (.inr []) = σ.1.2.1.pairs.getD (y.2.2.2 x.1) (.inr []) := fun x hx y hy m => by
      have := YMates.mates_pairs ok i.1 ne hx hy m
      simp only [List.getD_eq_getElem?_getD]
      exact congrArg (fun o : Option (ℕ ⊕ Bytes) => o.getD (.inr [])) this
    unfold probeV
    rw [serve_bind']
    refine at_bind (P := fun r => r.2 = σ) ?_ fun r hr => ?_
    · unfold fresh
      rw [Mch.serve_map]
      exact at_map (at_draw fun _ => at_pure rfl)
    · rw [Mch.serve_map]
      subst hr
      refine at_map ((pairs_at k g r.1 _ r.2 fun p hp => ?_).mono fun r' ⟨hb, S⟩ => ?_)
      · obtain ⟨a, b⟩ := p
        simp only [List.mem_filter, List.mem_product, decide_eq_true_eq] at hp
        exact hL _ hp.1.1 _ hp.1.2 hp.2
      · have any : (r'.1.any id) = false := by simpa using hb
        have bad : r'.2.1.2.2.bad = false := by rw [S.2.2.1]; exact calm.1
        simp [Log.verdict, any, bad]
end MoulinMajority.ByteMove.YKept
namespace MoulinMajority.ByteMove
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch MoulinMajority.ByteMove.YKept
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (val play lower raise)
open Moulin.Proof.Box (Ora X)
def KeptKeyed : Prop := ∀ (G : Setup) (k : Kit G) (α : Type), k.Ok → ∀ A : ByteAdversary G α,
  (mach k lastB fun b σ => Log.verdict b σ.1.2 ∧ ¬ σ.1.2.2.Clash ∧ ¬ σ.2.hit).chance ((wireKeyed k α).run A) = 0
theorem keptKeyed : KeptKeyed := fun G k α ok A => by
  rw [mach_eq, chance_on, chance_zero _ _ fun g => ?_]; · rfl
  obtain ⟨start, -, -⟩ := inv_steps k g ok
  refine at_bind (P := fun y => Fine k g { pk := y.1 } y.2) (at_map (at_map (at_map (at_any fun x => .inr ⟨start _ x, ?_⟩))))
    fun y h => ?_
  · simp [Excused, view, cl, clean, Log.Clash]
  rw [keyed_run, serve_bind']
  refine at_bind (at_bind (walk_fine k g ok _ _ _ h) fun r hr => probe_end k g ok _ _ hr) fun r u => ?_
  exact at_map (at_pure (Bool.eq_false_iff.2 fun hd => u (by simpa using hd)))
end MoulinMajority.ByteMove
