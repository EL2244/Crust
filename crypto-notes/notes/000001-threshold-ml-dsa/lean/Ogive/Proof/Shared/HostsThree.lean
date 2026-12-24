import Ogive.Proof.Shared.HostsThreeClerk
import Ogive.Proof.Shared.CallsThree
import Ogive.Statement.Three.Bound
/-! # The calls of the hash of FIPS 204 by the front of three signers -/
noncomputable section
namespace Ogive
open Classical Finset Function Common Common.Hop Logic
namespace Three
variable {Γ : Setting} {α : Type}
namespace Front
/-- The count of these calls in the vault, and in honest code. -/
abbrev inVault : Logic (Code Γ) := prog (onBelow Core.Call.isHash)
abbrev inCode : Logic (Three.Code Γ) := onCode Sum.isLeft
theorem pays_core (c : Core.Call (model Γ)) (h : c.isHash = false) : inVault.U (core c) 0 := of_calls (Prog.Calls.call_zero (x := Sum.inl c) h _)
theorem pays_cell (z : Cell Γ) : inVault.U (cell z) 0 := of_calls (Prog.Calls.call_zero rfl _)
theorem pays_sample (p : PMF α) : (inVault (Γ := Γ)).U (sample p) 0 := onSample p
variable (w : Written Γ)
theorem pays_pub (z : Ora .three Γ) : (pub w z).Calls (onBelow Core.Call.isHash) (1 * z.isLeft.toNat) := by
  rcases z with y | x | x
  · exact Prog.Calls.call_one _
  · exact (onElim (L := inVault) (o := w x) (pays_cell (.side (.inl x))) fun _ _ => ret).1
  · exact (pays_cell _).1
theorem pays_look (z : Ora .three Γ) : (look w z).Calls (onBelow Core.Call.isHash) (1 * z.isLeft.toNat) := by
  unfold look; split
  · exact (pays_pub w _).ite (pays_cell _).1
  · exact Prog.Calls.ite (pays_cell _).1 trivial
  · exact pays_pub w _
theorem pays_run {p : Three.Code Γ α} {m m' : ℕ} (h : inCode.U p m) (l : m ≤ m' := by omega) : inVault.U (run w p) m' :=
  of_calls ((Prog.Calls.via (pays_look w) h.1).mono (by omega))
theorem free_H (x : Point .three Γ) : inCode.U (H x) 0 := uses_H weighs_fips x
theorem free_F (x : Keyed Γ) : inCode.U (F x) 0 := uses_F weighs_fips x
theorem free_stream (pid S g x) : inCode.U (stream (f := .three) (Γ := Γ) pid S g x) 0 := uses_stream weighs_fips pid S g x
theorem pays_naming (pk r places) : inCode.U (naming (Γ := Γ) pk r places) 2 := next (uses_digest _ _) fun _ => Logic.last (free_H _) fun _ => trivial
variable (A : Mat) (β : Books Γ) (i : Γ.Party) (P : Pool Γ) (pid : Hash) (a K : ℕ)
theorem pays_toss (S J named) : inVault.U (toss w β pid S J named) 0 := by
  refine next (b := 0) (pays_cell _) fun _ => next (a := 0) (b := 0) (T.le (onEach (a := 0) fun _ => ?_) (by omega)) fun _ =>
    Logic.last (onEach (a := 0) fun _ => onIte (fun _ => ret) fun _ => pays_run w (free_F _)) fun _ => trivial
  split; exacts [pays_core _ rfl, ret]
theorem pays_drawn (S toss j g) : inVault.U (run w (drawn A pid S toss j g).run) 0 := pays_run w (onRun (uses_drawn weighs_fips _ _ _ _ _ _))
theorem pays_commit : inVault.U (commit w A β i P pid a K) 0 :=
  next (b := 0) (pays_sample _) fun _ => onElim ret fun _ _ => Logic.last (onEach (a := 0) fun _ => onEach (a := 0) fun _ =>
    onIte (fun _ => onIte (fun _ => pays_cell _) fun _ => umap (pays_drawn _ _ _ _ _ _ _)) fun _ => ret) fun _ => trivial
theorem pays_complete (cm sum) : inVault.U (complete w A β P pid a K cm sum) 0 :=
  next (b := 0) (onEach (a := 0) fun _ => onIte (fun _ => next (b := 0) (pays_core _ rfl) fun _ => onEach (a := 0) fun _ =>
    onIte (fun _ => ret) fun _ => umap (pays_drawn _ _ _ _ _ _ _)) fun _ => ret) fun _ =>
    Logic.last (onEach (a := 0) fun _ => onIte (fun _ => ret) fun _ => pays_run w (uses_sdOf weighs_fips _ _ _ _)) fun _ => trivial
theorem free_gated (ct) : inCode.U (gated i P pid a K ct) 0 :=
  next (b := 0) (onEach (a := 0) fun _ => onIte (fun _ => ret) fun _ => free_F _) fun _ => next (b := 0) (uses_sdOf weighs_fips _ _ _ _) fun _ =>
    Logic.last (onEach (a := 0) fun _ => onIte (fun _ => ret) fun _ => free_F _) fun _ => trivial
theorem pays_open (cm sum) : inVault.U («open» w A β i P pid a K cm sum) 0 :=
  onIte (fun _ => next (a := 0) (b := 0) (pays_run w (free_H _)) fun _ => next (a := 0) (b := 0) (pays_run w (free_gated _ _ _ _ _ _)) fun _ =>
    onIte (fun _ => Logic.last (pays_complete _ _ _ _ _ _ _ _ _) fun _ => trivial) fun _ => ret) fun _ => ret
theorem pays_take (o sd) : inVault.U (take w β P pid a K o sd) 0 := Logic.last (onEach (a := 0) fun _ => pays_run w (free_H _)) fun _ => trivial
theorem pays_place (mu) (l : List Attempt) (live : Bool) : inVault.U (place β mu l live) 0 := by
  induction l generalizing live with
  | nil => exact ret
  | cons x l ih => exact onIte (fun _ => next (b := 0) (umap (pays_core _ rfl)) fun _ => umap (ih _)) fun _ => next (b := 0) (umap (pays_sample _)) fun _ => umap (ih _)
theorem pays_list (pk r places) : inVault.U (list w β i P pk r places) 2 := by
  refine next (b := 0) (pays_run w (pays_naming _ _ _)) ?_
  rintro ⟨mu, d₁⟩
  exact next (a := 0) (b := 0) (pays_run w (uses_own fun _ => uses_halfOf weighs_fips _ _ _ _ _)) fun _ => onIte (fun _ =>
    next (a := 0) (b := 0) (pays_run w (onEach fun _ => uses_halves weighs_fips _ _ _ _)) fun _ => Logic.last (pays_place _ _ _ _) fun _ => trivial) fun _ => ret
variable (r : Γ.Party → Pair) (t : Vec 6 Fq) (d₁ : Hash) (l : Listed (Ask .three Γ))
theorem free_counts (kit places) : inCode.U (counts A P pid r kit places) 0 := onEach (a := 0) fun _ =>
  onIte (fun _ => onIte (fun _ => uses_staged (a := 0) fun _ _ => free_F _) fun _ => ret) fun _ =>
    uses_staged (a := 0) fun _ _ => Logic.last (uses_count weighs_fips _ _ _ _ _ _) fun _ => trivial
theorem free_close (n d₂ st first T) : inCode.U (close β P pid d₁ n d₂ st first T) 0 :=
  next (a := 0) (b := 0) (onElim ret fun _ _ => free_H _) fun _ => next (b := 0) (free_H _) fun _ => Logic.last (onEach (a := 0) fun _ =>
    onIte (fun _ => next (a := 0) (b := 0) (uses_pieces weighs_fips _ _ _) fun _ => Logic.last (uses_own (a := 0) fun _ => free_stream _ _ _ _) fun _ => trivial)
      fun _ => ret) fun _ => trivial
theorem free_begin (before rq) : inCode.U (begin (Γ := Γ) d₁ before rq) 0 := by
  cases rq; exacts [umap (free_H _), ret, ret]
theorem pays_score (rq : Request Γ) (h : rq.sizes.1 ≤ 64) : inVault.U (score w A β i P r t d₁ l rq) 1024 := by
  unfold score
  generalize rq.sizes = y at h
  obtain ⟨n, kit⟩ := y
  refine free (pays_run w (free_begin _ _ _)) ?_
  rintro ⟨coin, d₂, done, pb⟩ -
  have v (places g) : inVault.U (run w (veils l.pid P d₂ places kit g)) 0 := pays_run w (uses_veils weighs_fips _ _ _ _ _ _)
  refine free (pays_run w (free_H _)) fun _ _ => next (a := 1024) (b := 0) (pays_run w (uses_picks weighs_fips _ _ _ _ _ _ h).any) fun _ =>
    free (pays_run w (free_counts _ _ _ _ _ _)) fun _ _ => free (pays_sample _) fun _ _ => onIte (fun _ => ?_) fun _ => ?_
  · refine free (pays_run w (free_close _ _ _ _ _ _ _ _ _)) ?_
    rintro ⟨d, T⟩ -
    exact free ret fun ⟨_, _⟩ _ => free (v _ _) fun _ _ => Logic.last (v _ _) fun _ => trivial
  · exact free ret fun ⟨_, _⟩ _ => free (v _ _) fun _ _ => Logic.last (v _ _) fun _ => trivial
theorem free_lastKeys (lb keys) : inCode.U (lastKeys β P d₁ lb keys) 0 :=
  onEach (a := 0) fun _ => onIte (fun _ => umap (uses_sealOf weighs_fips _ _ _)) fun _ => ret
theorem free_seals (lb) : inCode.U (seals β P pid d₁ lb) 0 := onEach (a := 0) fun _ => umap <|
  onIte (fun _ => next (b := 0) (free_stream _ _ _ _) fun _ => Logic.last (free_F _) fun _ => trivial) fun _ => ret
theorem pays_trueHalves (x c lb z) : inVault.U (trueHalves A P pid r (run w) x c lb z) 0 :=
  next (b := 0) (onEach (a := 0) fun _ => onIte (fun _ => ret) fun _ => pays_run w (umap (uses_nonce weighs_fips _ _ _ _ _ _))) fun _ =>
    onIte (fun _ => Logic.last (pays_run w (next (b := 0) (free_F _) fun _ => free_H _)) fun _ => trivial) fun _ => Logic.last (pays_sample _) fun _ => trivial
theorem pays_release (n told) : inVault.U (release w A β i P r d₁ l n told) 0 := by
  refine free (pays_run w (free_H _)) fun _ _ => free (pays_sample _) fun _ _ => onElim ret ?_
  rintro ⟨c, x, pk⟩ -
  exact free (pays_run w (next (b := 0) (free_H _) fun _ => free_H _)) fun _ _ => free (pays_run w (free_lastKeys _ _ _ _ _)) fun _ _ =>
    free (pays_run w (free_seals _ _ _ _ _)) fun _ _ => free (pays_core _ rfl) fun _ _ => free (pays_trueHalves _ _ _ _ _ _ _ _ _) fun _ _ =>
    Logic.last (pays_run w (free_H _)) fun _ => trivial
theorem pays_ora (a : Rho × Mat) (z) (s) : inVault.U (answer (Γ := Γ) a (.ora z) s) 1 :=
  umap (of_calls ((Prog.Calls.via (pays_pub s.2) (uses_answer weighs_fips z).1).mono (by omega)))
/-- A call of the clerk costs at most 1,024 calls. -/
theorem pays_answer (a : Rho × Mat) (x : Op Γ) (s) (h : Clerk.Small x) : inVault.U (answer a x s) 1024 := by
  obtain ⟨β, w⟩ := s
  cases x with
  | ora z => exact (pays_ora a z _).le (by omega)
  | deal rest => exact T.le (umap (pays_core _ rfl)) (by omega)
  | toss pid S J named => exact (pays_toss _ _ _ _ _ _).le (by omega)
  | commit i pid b K => exact onElim ret fun _ _ => (pays_commit _ _ _ _ _ _ _ _).le (by omega)
  | «open» i pid b K cm sum => exact onElim ret fun _ _ => (pays_open _ _ _ _ _ _ _ _ _ _).le (by omega)
  | take i pid b K sd => simp only [answer]; split; exacts [(pays_take _ _ _ _ _ _ _ _).le (by omega), ret]
  | name r places => exact umap (onElim ret fun _ _ => pays_run w (pays_naming _ _ _))
  | list i r places => simp only [answer]; split; exacts [(pays_list _ _ _ _ _ _ _).le (by omega), ret]
  | coin i d₁ coin => exact onElim ret fun ⟨_, _⟩ _ => umap (pays_run w (uses_own fun _ => uses_halves weighs_fips _ _ _ _))
  | score i d₁ rq => simp only [answer]; split; exacts [pays_score _ _ _ _ _ _ _ _ _ _ h, ret]
  | release i d₁ n told => simp only [answer]; split; exacts [(pays_release _ _ _ _ _ _ _ _ _ _).le (by omega), ret]
  | shows i d₁ value => exact ret
end Front
end Three
theorem calls_aside {Q Z α : Type} {R : Q → Type} {V : Z → Type} {c : Q → Bool} (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} {n : ℕ}
    (u : Law.Calls (onBelow c) p n) : Law.Calls c (aside ν p) n := by
  refine Law.calls_map.2 ?_
  generalize (fun _ => none : (z : Z) → Option (V z)) = T
  induction p generalizing n T with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (u b hb) T
  | ask x f ih =>
    refine calls_le (p := keeps ν x T) (n := (onBelow c x).toNat) ?_ (fun r => ih r.1 (u.2 r.1) r.2) (Nat.add_sub_cancel' u.1).le
    rcases x with x | z
    · exact ⟨le_rfl, fun _ => trivial⟩
    · unfold keeps; dsimp only; split; exacts [trivial, fun _ _ => trivial]
/-- The first part of Three.Hosts. -/
theorem Three.hosts_front (Γ : Setting) (𝒜 : Three.Adversary Γ) (q n : ℕ) (c : Counted 𝒜 q n) (a : Rho × Mat) :
    Law.Calls Core.Call.isHash (Three.front 𝒜 a) (hashes q n) := by
  refine calls_aside _ ?_
  show Law.Calls _ ((Three.clerk 𝒜 a).serve (Three.vault Γ).host (a, .start, fun _ => none) >>= fun r => pure r.1) _
  exact calls_le (m := 0) (Three.Clerk.calls_served (W := 1024) (v := (Three.vault Γ).host) (fun z s => (umap (Three.Front.pays_ora s.1 z s.2)).1)
    (fun x s k => (umap (Three.Front.pays_answer s.1 x s.2 k)).1) c a _) (fun _ => trivial) (by unfold hashes; omega)
end Ogive
