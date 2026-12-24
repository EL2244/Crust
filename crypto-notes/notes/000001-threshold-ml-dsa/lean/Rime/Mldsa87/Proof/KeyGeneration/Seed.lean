import Rime.Mldsa87.Proof.KeyGeneration.CountGame
import Rime.Mldsa87.Proof.KeyGeneration.NameTool
import Rime.Mldsa87.Proof.KeyGeneration.SeedPar
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Mldsa87.Keygen.Seed
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β : Type}

def party (g : Party G → Key) (s : State T) : State T := { s with seed := g }
theorem put_held (k : Key) (a : Held G) (x : Ask G T.P) : (a.answer x).via (put k) = a.answer x := by cases x <;> rfl
theorem put_ite {γ : Type} {k : Key} {c : Prop} {d : Decidable c} {p p' : X T α} {q q' : X T γ} {F : α → γ}
    (h : q = F <$> p.via (put k)) (h' : q' = F <$> p'.via (put k)) : @ite _ c d q q' = F <$> (@ite _ c d p p').via (put k) := by
  split_ifs <;> assumption
theorem put_map' {γ δ : Type} {k : Key} {p q : X T α} (h : p.via (put k) = q) {f : α → γ} {f' : α → δ} {F : δ → γ}
    (e : ∀ a, f a = F (f' a)) : f <$> q = F <$> (f' <$> p).via (put k) := by
  rw [Hop.via_map, Functor.map_map, h]; exact congrArg (· <$> q) (funext e)
theorem put_map {γ δ : Type} {k : Key} {p q : Y T α} (h : Par k p q) {f : Option α → γ} {f' : Option α → δ} {F : δ → γ}
    (e : ∀ a, f a = F (f' a)) : f <$> q.run = F <$> (f' <$> p.run).via (put k) := put_map' h e
theorem answer_put (g : Party G → Key) (x : Call T) (s : State T) (z : s.seed = 0) (o : ¬ x.isOra) :
    Mldsa87.answer x (party g s) = (fun r => (r.1, party g r.2)) <$> (Mldsa87.answer x s).via (put (g (partyOf s x))) := by
  obtain ⟨seed, vk, params, away, insts, signers, links, log⟩ := s
  obtain rfl : seed = 0 := z
  cases x with
  | ora => exact (o rfl).elim
  | name p =>
    refine congrArg (fun s => (pure ((), s) : X T (Unit × State T))) ?_
    show _ = party g (ite _ _ _)
    rw [apply_ite (party g)]; rfl
  | start i =>
    cases params
    · rfl
    · exact put_ite (put_map (par_start ..) fun _ => rfl) rfl
  | step m r =>
    cases params
    · rfl
    rcases e : insts[m]? with _ | ⟨i, _ | a⟩
    all_goals simp only [Mldsa87.answer, party, partyOf, e]
    exacts [rfl, rfl, put_then (par_inst ..) (fun | none => par_spill .. | some _ => rfl) fun _ _ => rfl]
  | recover i r =>
    cases params
    · rfl
    · exact put_ite (put_then (par_recover ..) (fun | none => par_opened .. | some _ => rfl) fun _ _ => rfl) rfl
  | request n l x =>
    rcases e : signers[n]? with _ | ⟨g, a⟩
    all_goals simp only [Mldsa87.answer, party, e]
    · rfl
    · exact put_map' (by rw [via_via]; simp only [put_held]) fun _ => rfl
  | away i x => exact put_ite (put_map (par_away ..) fun _ => rfl) rfl
theorem answer_keeps (x : Call T) (s : State T) : Leaves (fun r => r.2.seed = s.seed) (Mldsa87.answer x s) := by
  cases x <;> simp only [Mldsa87.answer] <;> repeat' split
  all_goals first | exact leaves_map _ fun _ => rfl | exact leaves_bind (leaves_true _) (fun _ _ => leaves_map _ fun _ => rfl) | exact rfl
theorem serve_rel {Q Z σ τ : Type} {R : Q → Type} {V : Z → Type} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {h' : (x : Q) → τ → Prog Z V (R x × τ)} (φ : τ → σ) (J : τ → Prop)
    (step : ∀ x t, J t → h x (φ t) = (fun r => (r.1, φ r.2)) <$> h' x t ∧ Leaves (fun r => J r.2) (h' x t))
    {f : α × σ → Prog Z V β} {f' : α × τ → Prog Z V β} (last : ∀ a t, f (a, φ t) = f' (a, t))
    (p : Prog Q R α) (t : τ) (j : J t) : p.serve h (φ t) >>= f = p.serve h' t >>= f' := by
  induction p generalizing t with
  | ret a => exact last a t
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b t j)
  | ask x k ih =>
    show (h x (φ t) >>= fun r => (k r.1).serve h r.2) >>= f = (h' x t >>= fun r => (k r.1).serve h' r.2) >>= f'
    rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, (step x t j).1, bind_map_left]
    exact bind_congr_leaves (step x t j).2 fun r hr => ih r.1 r.2 hr

def played {Z : Type} {V : Z → Type} (c : Win) (att : (z : Ora T) → Prog Z V z.Ans) (hon : Party G → (z : Ora T) → Prog Z V z.Ans)
    (A : Attacker T) : Prog Z V Bool :=
  play (do let xi ← each G.n fun i => if Honest i then some <$> hon i (.h (.identity 0)) else pure none
           let vk := fun i => (xi i).map fun x : Key => (G.W.identity.gen x).1
           pure (vk, (⟨0, vk, none, [], [], [], fun _ => T.empty, []⟩ : State T)))
    (fun x s => (Mldsa87.answer x s).via (if x.isOra then att else hon (partyOf s x))) (fun f s => (ending T c f s).via att) A
theorem played_via {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (r : (z : Z) → Prog Z' V' (V z)) (c : Win) att hon (A : Attacker T) :
    (played c att hon A).via r = played c (fun z => (att z).via r) (fun i z => (hon i z).via r) A := by
  unfold played; rw [via_play]; congr 1
  · simp only [Hop.via_bind, via_each, via_ite, Hop.via_map, Hop.via_pure]
  · funext x s; rw [via_via]; split_ifs <;> rfl
  · funext f s; rw [via_via]
theorem seeded_played (c : Win) (A : Attacker T) :
    (seeded T c).chance A = (lazy (laws Ora.law Cell.law) (played c base priv A) (fun _ => none) true).toReal := by
  rw [seeded, chance_on]
  exact congrArg (fun l => (lazy _ (play _ _ l A) _ true).toReal) (funext₂ fun f s => congrArg (Prog.via base) (raise_lower _))
theorem via_self {Z : Type} {V : Z → Type} (p : Prog Z V α) : p.via call = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
theorem game_played (c : Win) (A : Attacker T) : (game T c).play A =
    sample (unif (Party G → Key)) >>= fun g => played c call (fun i => put (g i)) A := by
  unfold Game.play game
  simp only [raise_lower]
  refine congrArg (Prog.draw _) (funext fun g => ?_)
  show (each G.n _ >>= _) >>= _ = played c call _ A
  unfold played play
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  refine congrArg₂ _ rfl (funext fun xi => ?_)
  refine serve_rel (party g) (fun s => s.seed = 0) (fun x s z => ⟨?_, leaves_via _ ?_⟩) (fun a s => (via_self _).symm) _
    ⟨0, _, none, [], [], [], _, []⟩ rfl
  · by_cases o : x.isOra
    · cases x <;> first | rfl | cases o
    · rw [if_neg o]; exact answer_put g x s z o
  · exact leaves_mono (answer_keeps x s) fun _ h => h.trans z
end Rime.Mldsa87.Keygen.Seed
