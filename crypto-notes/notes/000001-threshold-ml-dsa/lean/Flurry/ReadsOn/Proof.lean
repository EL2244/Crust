import Flurry.ReadsOn.Statement
import Flurry.Proof.LawCalls
import Flurry.Proof.SetupBase
import ShortLived.ReadsOn.Proof
import Common.Hops.Proof.ExpandA.Exact
noncomputable section
open Common
namespace Flurry.ReadsOn
open Setup _root_.ReadsOn

theorem calls_game {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} (S : Strings G K) {qI w q qS qD v : ℕ}
    {𝒜 : Adversary G I K w} (N0 : 0 < G.N) (bd : Bounded I K qI) (mv : Setup.Moves 𝒜 qS qD v) (hq : ∀ i, Law.Calls Setup.Move.isHash (𝒜 i) q) :
    Law.Calls (fun _ => true) (game S 𝒜) (calls G qI w q qS) := by
  have l := Nat.mul_le_mul_right qI (Nat.le_self_pow two_ne_zero G.N)
  exact Law.calls_mono (Hop.calls_add (Prog.Calls.each fun _ => bd.1).law fun _ => Hop.calls_add (Prog.Calls.each fun _ => bd.2.2.2.1).law fun _ =>
    Hop.calls_add (n := 0) (Hop.calls_sample _) fun _ => run_calls_law Hop.calls_one (fun y => (keyed_calls bd _ _ y).law) bd N0 S _ _ _ _ hq (fun i => (mv i).1) _)
    (by unfold calls; nlinarith)
theorem step : Step := fun _ _ _ S _ _ _ _ _ _ _ N0 bd mv hq => ⟨rfl, within_pr (calls_game S N0 bd mv hq) le_rfl⟩
theorem lead_of (h : Unforgeable) : Lead := fun G eS a1 a2 fit keeps I _ K S qI ap bd w 𝒜 qS qD v q mv hq =>
  (step G I K S qI w q qS qD v 𝒜 (by have := fit.few; omega) bd mv hq).2.mono
    (add_le_add (h G eS a1 a2 fit keeps I K S qI ap bd w 𝒜 qS qD v _ mv ((Hop.rulesMeet _ _ _ _ _).1 𝒜 q hq)) le_rfl)

variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {w qI : ℕ}
theorem run_eq (id kem own) (p) (out : _ → Prop → Mem G → Prop) :
    Setup.run (I := I) (K := K) (w := w) call (keyed (fun i => (id i).2) fun i => (kem i).2) p out = aside GIn.law (do
      let a ← sample (unif (Rho × Mat))
      let y ← (p a).serve (parties (a, id, kem, own)) (.empty, ⟨Mem.named, 0, 0, 0⟩)
      let r ← Strong.readingAll (real a.2) a.2 (fun _ ok _ m _ => out y.1 ok m) a.1 y.1.1 y.2.2
      pure (r.1 y.2.1 r.2)) := by
  have low {β : Type} {l : (x : Bytes ⊕ GIn G) → Prog (Bytes ⊕ GIn G) (Low G) (Low G x)} (h : ∀ x, l x = call x) (p : Prog (Bytes ⊕ GIn G) (Low G) β) :
      p.via l = p := (congrArg p.via (funext h)).trans (via_self p)
  refine congrArg _ (congrArg _ (funext fun a => congrArg₂ _ (congrArg (Prog.serve · _ _) (funext fun x => funext fun s => ?_))
    (funext fun y => congrArg (· >>= _) (low (fun z => by cases z <;> rfl) _))))
  cases x
  exacts [low (fun z => by cases z <;> rfl) _, rfl]
theorem same (S : Strings G K) (𝒜 : Adversary G I K w) : (parts S w).chance 𝒜 = Setup.chance S 𝒜 := by
  have drawn {β γ : Type} (p : PMF β) (f : β → Prog (Bytes ⊕ GIn G) (Low G) γ) :
      (sample p >>= fun a => aside GIn.law (f a)) = aside GIn.law (sample p >>= f) := rfl
  have e (id kem own) := run_eq (I := I) (K := K) (w := w) id kem own (front S False (fun i => (kem i).1) own (fun i => (id i).1) 𝒜) Wins
  rw [parts, Hop.chance_on, Setup.chance]
  simp only [e, drawn, ← aside_front]
  rw [Pr, Ladder.law_eq_lazy, ExpandA.Swap.lazy_aside, ← KeyOnly.ReadsOn.lazy_decide]
  congr 3
  · funext z; cases z <;> rfl
  simp only [Hop.play, onH, _root_.map_bind, map_pure, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, front, serve_seq, serve_serve_pair, bind_map_left,
    serve_pure]
  refine congrArg _ (funext fun id => congrArg _ (funext fun kem => congrArg _ (funext fun own => congrArg _ (funext fun a => ?_))))
  have := KeyOnly.ReadsOn.serve_const (fun (k : Drawn G I K) x (u : Desk G I K × Mem G × Secrets G) =>
      (fun r => (r.1.1, r.1.2, r.2)) <$> ((host S False (fun i => (k.2.2.1 i).1) k.2.2.2 x).run u.1).serve (parties k) u.2) (a, id, kem, own)
    (𝒜 (a, fun i => (id i).1, fun i => (kem i).1)) (⟨none, fun i => (id i).1, fun _ _ => none, ∅, [], []⟩, .empty, ⟨Mem.named, 0, 0, 0⟩)
  simp only [Functor.map_map] at this
  rw [this, bind_map_left]
theorem counts (S : Strings G K) {qS qD u : ℕ} {𝒜 : Adversary G I K w} (N0 : 0 < G.N) (bd : Bounded I K qI) (mv : Setup.Moves 𝒜 qS qD u) :
    (parts S w).chance 𝒜 = Setup.chance S 𝒜 ∧
    (parts (I := I) S w).Profile Setup.Move.isHash (fun _ => false) (fun _ => 1) ∧ (parts S w).Own Setup.Move.isHash (onSide (hash (G := G)).isH) 𝒜 (calls G qI w 0 qS) := by
  have l := Nat.mul_le_mul_right qI (Nat.le_self_pow two_ne_zero G.N)
  have on {β : Type} {p : P β} {n} (h : p.Calls (fun _ => true) n) : Law.Calls hash.isH (onH (G := G) p) n := on_left h
  have m : (hash (G := G)).isH = onH' true := funext fun z => by cases z <;> rfl
  have h1 (k : Drawn G I K) (x s) : Law.Calls hash.isH (parties k (.inl x) s) (if x.isHash then 1 else 2 * 1) := m ▸ (real_parts true _).step _ _ x s
  have h2 (k : Drawn G I K) (x s) : Law.Calls hash.isH (parties k (.inr x) s) qI :=
    Law.calls_map.2 (Hop.calls_add (m := 0) (on (keyed_calls bd _ _ x)) (calls_hashed (fun _ _ _ _ => by exact ⟨le_rfl, fun _ => trivial⟩) x))
  have he : 1 * qI ≤ qI := by omega
  refine ⟨same S 𝒜, ShortLived.ReadsOn.counts_moves hash (P := fun _ => True) (w := 4 * 1 + 2 * G.N ^ 2 * qI) (t := G.N * qI + 7 * w)
    (k := G.N * qI + G.N * qI) (fun x hx => ?_)
    (Hop.calls_add (on (.each fun _ => bd.1)) fun _ => Hop.calls_add (m := 0) (on (.each fun _ => bd.2.2.2.1)) fun _ _ _ _ _ => trivial)
    (fun x s hx => Law.calls_map.2 (Law.calls_mono (pays_host (h1 _) (h2 _) bd he S False _ _ N0 x _ _) (by simp [hx])))
    (fun o s _ => Hop.calls_add ?_ fun _ => Hop.calls_add (m := 0) (m ▸ reading_all (real_parts true _) ..) fun _ => trivial) (fun i => (mv i).1.law)
    (fun _ => Hop.leaves_true _) (by unfold calls; nlinarith)⟩
  · rcases x with x | _ | _ | _ | _ <;> try cases hx
    cases x <;> try cases hx
    · rename_i y; refine ⟨.inr y, some, fun s => ?_⟩
      simp only [host, below, act_run_bind, get_run, test_run, up_run, pure_bind, if_true, need_run, bind_map_left]; rfl
    · rename_i y; refine ⟨.inl y, some, fun s => ?_⟩
      simp only [host, below, act_run_bind, get_run, test_run, up_run, pure_bind, if_true, need_run, bind_map_left]; rfl
  · have P := graded_pays (o := hash.isH) (H := parties s.1)
    exact (P.front pays_get fun _ => P.front (P.need _ _) fun _ => P.front (P.need _ _) fun _ => P.back
      (P.each fun _ => Graded.ite _ (pays_passes (h1 _) bd he _ _ _) (P.mono _ _ _ _ (P.pure _) (Nat.zero_le _))) _ :
        Pays hash.isH (parties s.1) (G.N * qI) _ (certified S o)) _ _
theorem quantum_of (h : Unforgeable) : Quantum := by
  refine (fun u => ⟨u, fun G eS a1 a2 fit keeps I _ K S qI ap bd w 𝒜 qS qD v r mv hr =>
    (u G I K S qI w qS qD v 𝒜 _ (by have := fit.few; omega) bd mv hr.1).2.mono
      (add_le_add (h G eS a1 a2 fit keeps I K S qI ap bd w 𝒜 qS qD v r mv hr) le_rfl)⟩) fun G I K S qI w qS qD u 𝒜 v N0 bd mv hv => ?_
  have c := counts S N0 bd mv
  exact ⟨c.1, within_gains _ c.2.1 hv c.2.2 c.1.le⟩
end Flurry.ReadsOn
