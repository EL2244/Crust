import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Proof.CallFlowBlind
import MoulinMajority.Witness.PackedOnBytes.ReachZScriptTight
open MoulinMajority.ByteBlame MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.R5.Script
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Core MoulinMajority.ByteBlame.Road.Sight
open Moulin.Engine (nth)
variable {G : Setup} {O Q α β : Type} {R : Q → Type}

def Blind : PartySteps G O Q R β → Prop
  | .send _ k => (∀ r r' l, r'.sum = r.sum → k r' l = k r l) ∧ ∀ r l, Blind (k r l)
  | .ask _ k => ∀ y, Blind (k y)
  | _ => True
theorem Blind.bind {p : PartySteps G O Q R α} {f : α → PartySteps G O Q R β} (h : Blind p) (h' : ∀ a, Blind (f a)) : Blind (p >>= f) := by
  show Blind (p.bind f)
  induction p with
  | done a => exact h' a
  | fail => trivial
  | send m k ih => exact ⟨fun r r' l e => by simp only [h.1 r r' l e], fun r l => ih r l (h.2 r l)⟩
  | ask x k ih => exact fun y => ih y (h y)
theorem Blind.after {p : PartySteps G O Q R β} (h : Blind p) {γ : List (Got G)} {m k} (e : p.after γ = .send m k) (r r' l) (u : r'.sum = r.sum) :
    k r' l = k r l := by
  induction γ generalizing p with
  | nil => rw [PartySteps.after_nil] at e; subst e; exact h.1 r r' l u
  | cons g γ ih => obtain ⟨s', f', rfl⟩ := PartySteps.eq_fly_of_after _ e; exact ih (h.2 g.1 g.2) e
theorem blind_require (c : Prop) : Blind (require c : PartySteps G O Q R Unit) := by unfold require; split_ifs <;> trivial
theorem blind_fitted (s f l) : Blind (fitted s f l : PartySteps G O Q R _) := by unfold fitted; cases fit G.point s f l <;> trivial
theorem blind_listing (i s e x step) : Blind (listing i s e x step : PartySteps G O Q R _) := ⟨fun _ _ _ _ => rfl, fun _ _ => trivial⟩
theorem blind_coin (t : Task G) (i x) : Blind (openCoin t i x) := (blind_listing ..).bind fun _ => (blind_fitted ..).bind fun _ => trivial
theorem blind_summing (t : Task G) (i n R x) : Blind (foldRound t i n R x) :=
  ⟨fun r r' _ e => by show PartySteps.done _ = PartySteps.done _; rw [e], fun _ _ => trivial⟩
theorem blind_shows (P : Plan) (t : Task G) (i) (p : Program Affine β) : ∀ a seen n x, Blind (P.openings t i p a seen n x) := by
  induction p with
  | done b => exact fun _ _ _ _ => trivial
  | fail => exact fun _ _ _ _ => trivial
  | step c k ih => exact fun _ _ _ _ => ⟨fun r r' _ e => by simp only [e], fun _ _ => ih _ _ _ _ _⟩
theorem blind_check (P : Plan) (t : Task G) (i l n) : Blind (P.check t i l n) := by
  unfold Plan.check
  exact (blind_coin ..).bind fun _ => (blind_summing ..).bind fun _ => (blind_coin ..).bind fun _ => (blind_summing ..).bind fun _ =>
    (blind_coin ..).bind fun _ => (blind_require _).bind fun _ => (blind_listing ..).bind fun _ => (blind_fitted ..).bind fun _ =>
    (blind_require _).bind fun _ => (blind_fitted ..).bind fun _ => trivial
theorem engine_cont (P : Plan) (t : Task G) (i) : ∃ m k, P.engine t i = .send m k ∧ (∀ r l, Blind (k r l)) ∧
    ∀ r r' l, r'.sum = r.sum → r'.audited = r.audited → (t.attempts = 0 ∨ r'.rows = r.rows) → k r' l = k r l := by
  refine ⟨_, _, rfl, fun r l => (blind_require _).bind fun _ => (blind_shows ..).bind fun _ => (blind_check ..).bind fun _ =>
    ⟨fun _ _ _ _ => rfl, fun _ _ => trivial⟩, fun r r' l a b c => ?_⟩
  have lv : candidateOf t r' = candidateOf t r := by funext k; simp only [candidateOf, b]
  have au : (fun o => if t.attempts = 0 then ({} : Message G) else P.audit t i o r') = fun o => if t.attempts = 0 then {} else P.audit t i o r := by
    rcases c with c | c
    · simp only [c, if_true]
    · simp only [Plan.audit, b, c]
  show PartySteps.bind (require _) _ = PartySteps.bind (require _) _
  simp only [a, b, lv, au]
variable {t : Task Tri} {j : Sit}
theorem next_eq (k : Kind t) {γ : List (Got Tri)} {m f} (e : (t.plan.party t j).after γ = .send m f) (r r' l) (a : r'.sum = r.sum)
    (b : γ.length = 2 → r'.audited = r.audited ∧ (t.attempts = 0 ∨ r'.rows = r.rows)) : f r' l = f r l := by
  obtain ⟨m₂, k₂, e₂, bl, eq⟩ := engine_cont t.plan t j
  have u : t.plan.party t j = .send {} fun _ _ => .send { body := fun o => { deal := fun b => t.plan.entry t j o b } } fun _ _ => .send m₂ k₂ := by
    rw [← e₂]; unfold Plan.party; rw [if_neg (fun h => h k.k), if_pos k.new]; rfl
  rw [u] at e
  rcases γ with _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, γ⟩⟩⟩
  · cases e; rfl
  · cases e; rfl
  · cases e; exact eq r r' l a (b rfl).1 (b rfl).2
  · exact (bl g₃.1 g₃.2).after e r r' l a
theorem reads_done {G : Setup} {t : Task G} {i} {p : PreCommit G β} {fin : β → Prop} (h : Reads t i fin p) {γ : List (Got G)} {b}
    (e : p.after γ = .done b) : fin b := by
  induction γ generalizing p with
  | nil => rw [PartySteps.after_nil] at e; subst e; exact h
  | cons g γ ih => cases p with
    | send m k => exact ih (h.2 g.1 g.2) e
    | done a => cases e; exact h
    | _ => cases e

def plainOf (T : Table Tri) : Table Tri := fun i j u k => if i = j ∨ (3 ≤ i.val ∧ 3 ≤ j.val ∧ u ≠ .online) then 0 else
  match u with | .opening _ => ((T i j u k).1, 0) | _ => T i j u k
theorem plain_of (T : Table Tri) : Plain (plainOf T) :=
  ⟨fun j => by funext u k; simp [plainOf], fun i j n k => by simp only [plainOf]; split_ifs <;> rfl⟩
theorem mute_of (T : Table Tri) (i j : Sit) (u : Use) (hu : u ≠ .online) (hi : 3 ≤ i.val) (hj : 3 ≤ j.val) : plainOf T i j u = 0 := by
  funext n; simp [plainOf, hi, hj, hu]
theorem partner_low (k : Kind t) {i j : Sit} (p : i ∈ t.partners j) : i.val < 3 ∨ j.val < 3 := by
  have low (x : Sit) (m : x ∈ t.dealers) : x.val < 3 := by
    rw [k.dealers_eq, Task.partyList, k.old] at m
    simp only [Task.receiverList, k.new, Finset.sort_empty, List.append_nil, Fin.sort_univ] at m
    obtain ⟨idx, hidx, e⟩ := List.mem_iff_getElem.1 m
    rw [← e, List.getElem_take, List.getElem_finRange]
    simp only [List.length_take, List.length_finRange] at hidx
    simp only [Fin.val_cast, Fin.val_mk]; omega
  unfold Task.partners at p
  split_ifs at p with h
  · rcases h with h | h
    · exact .inr (low j h)
    · exact absurd k.k h
  · exact .inl (low i (List.mem_of_mem_erase p))
theorem keys_alike (k : Kind t) (T : Table Tri) (j : Sit) : KeysAlike t j (fun i => (plainOf T j i, plainOf T i j)) fun i => (T j i, T i j) := fun i m => by
  have ne : i ≠ j := by rintro rfl; exact (List.Nodup.not_mem_erase (by simp [Task.receiverList, k.new, Task.partyList])) m
  constructor <;> refine fun p => ⟨fun b => ⟨?_, ?_⟩, ?_, fun f n => ?_⟩ <;> (try funext n) <;>
    rcases partner_low k p with h | h <;> simp [plainOf, ne, ne.symm, Nat.not_le.2 h]
variable (t) (T : Table Tri) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast Tri)
def earlyB (n : ℕ) (j : Sit) : Message Tri := nextBody t (own' t T δ) (L t T δ r n) j
variable {t T δ r} {B : ℕ → Sit → Message Tri}
theorem hand_deal (k : Kind t) (hB : B 1 = earlyB t T δ r 1) (j : Sit) : handOf t (at' t 1) (B 1) j = (own' t T δ j).received := by
  have u (i : Sit) : B 1 i = { deal := fun b => t.plan.entry t i (own' t T δ i) b } := by
    rw [hB]; unfold earlyB nextBody Witness.after Plan.party; rw [if_neg (fun h => h k.k)]; rfl
  funext d i
  show _ = t.plan.entry t i (own' t T δ i) d j
  unfold handOf
  split_ifs with c
  · subst c; rw [u]; exact (if_neg fun h => h.2.2.1 rfl).symm
  have src (b : Bool) : i ∈ (Field.deal b).sources t j ↔ t.Unseeded b i j := by
    simp only [Field.sources, Field.senders, Field.targets, List.mem_filter, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h => h.2.2, fun h => ⟨h.1, h.2.1, h⟩⟩
  rw [show List.find? _ (at' t 1) = if t.Unseeded d i j then some (.deal d) else none from ?_]
  swap; · rcases k with rfl | ⟨_, _, rfl⟩ <;> cases d <;> split_ifs with w <;> simp [at', Task.rounds, src, w]
  split_ifs with w
  · simp only [Option.elim, if_true, u, Plan.entry, if_pos w]
    exact ((van_cut _ _).mono (by simp [Field.piece, dealForm, Form.span, span]) (by simp [Field.piece, dealForm, Form.span, span])).cut.symm
  · exact (if_neg w).symm
theorem alike_own (k : Kind t) (hB : B 1 = earlyB t T δ r 1) (j : Sit) :
    Road.Sight.Alike t j (ownOf t (plainOf T) (dithOf t δ) B j) (own' t T δ j) := ⟨keys_alike k T j, hand_deal k hB j, fun _ _ => rfl⟩
theorem early_of (k : Kind t) {N κ} (hδ : ∀ row : Row, δ row ∈ (nth <$> each 64 fun _ => dither row).support)
    (calm : Calm t T δ r N) (done : ∀ j, Witness.after t j (L t T δ r N) = .done (κ j))
    (aud : (r 2).audited = range t.attempts ∧ (t.attempts = 0 ∨ (r 2).rows = fun _ _ => false)) (hB : ∀ n < passAt t, B n = earlyB t T δ r n) :
    N = passAt t ∧ Early' t (plainOf T) (dithOf t δ) B κ := by
  have s₀ : Sit := ⟨0, by decide⟩
  have len (n) : ((L t T δ r n).map fun r => (r, r.list)).length = n := by rw [List.length_map, L_length]
  have three : 3 ≤ passAt t := by cases t <;> simp [passAt] <;> split_ifs <;> omega
  have hN : N = passAt t := by
    have a := done_at k (done s₀); rw [len] at a
    obtain ⟨m, f, e, -⟩ := calm.fly (N - 1) (by omega) s₀ (k.old ▸ mem_univ _)
    have b := (tight_at k e ⟨0, 0, 0⟩).1; rw [len] at b; omega
  subst hN
  have fly (n) (u : n < passAt t) (j) := calm.fly n u j (k.old ▸ mem_univ j)
  have body (n) (u : n < passAt t) (j m f) (e : Witness.after t j (L t T δ r n) = .send m f) : B n j = m.body (own' t T δ j) := by
    rw [hB n u]; simp only [earlyB, nextBody, e]
  have tight (n) (u : n < passAt t) (j) : SumTight (at' t n) (B n j) ∧ ListTight t j (at' t n) (B n j) ∧ ∀ i, (B n j).entry i = (B n j).entry j := by
    obtain ⟨m, f, e, -⟩ := fly n u j
    have := (tight_at k e (own' t T δ j)).2.2; rw [len] at this; rwa [body n u j m f e]
  refine ⟨rfl, plain_of T, fun j => ?_, fun n j => Witness.after t j (L t T δ r n),
    fun n => match Witness.after t s₀ (L t T δ r n) with | .send m _ => m.echo | _ => ∅, fun j => PartySteps.after_nil _, done, fun n u j => ?_⟩
  · unfold dithOf; split_ifs; exacts [hδ _, rfl]
  obtain ⟨m, f, e, sp, -⟩ := fly n u j
  obtain ⟨m₀, f₀, e₀, -⟩ := fly n u s₀
  have ls (i) : listOf t (at' t n) (B n) i = (B n i).entry i := listOf_eq (tight n u i).2.1
  refine ⟨m, f, e, sp, fun o ho => ?_, ⟨?_, fun _ => ls j, fun i _ => ((tight n u i).2.2 j).trans (ls i).symm⟩, fun r' fit => ?_⟩
  · rw [body n u j m f e]
    rcases n with _ | _ | n
    · rw [first_flight t T δ r e]
    · obtain rfl : m = { body := fun o => { deal := fun b => t.plan.entry t j o b } } := by
        have := e; unfold Witness.after Plan.party at this; rw [if_neg (fun h => h k.k)] at this; exact (PartySteps.send.inj this).1.symm
      have a : Road.Sight.Alike t j ⟨o.streams, 0, 0⟩ ⟨(own' t T δ j).streams, 0, 0⟩ := ⟨ho.1 le_rfl ▸ keys_alike k T j, rfl, fun _ _ => rfl⟩
      exact congrArg (fun x => ({ deal := x } : Message Tri)) (funext (entry_eq tri_ok k.ok a t.plan))
    · rw [ho.2 (by omega)]
      exact (reads_member tri_ok k.ok t.plan).after e (alike_own k (hB 1 (by omega)) j)
  · simp only [e₀]; exact calm.echo n u j (k.old ▸ mem_univ _) s₀ (k.old ▸ mem_univ _) _ _ _ _ e e₀
  · have bs : nextBody t (own' t T δ) (L t T δ r n) = B n := (hB n u).symm
    have s1 : r'.sum = (V t T δ r n).broadcast.sum := by
      rw [fit.1, sumOf_eq fun i => (tight n u i).1]
      simp only [V, honest, formReply, bs]
      rcases h : sumForm (at' t n) with _ | x
      · refine (Finset.sum_eq_zero fun i _ => ?_).symm
        have := (tight n u i).1; unfold SumTight at this; rw [h] at this; exact this
      · rfl
    have s2 : r'.list = (V t T δ r n).broadcast.list := by
      rw [fit.2.1]; funext i; simp [ls, V, honest, formReply, k.old, bs]
    show _ = Witness.after t j (L t T δ r (n + 1))
    rw [after_succ, e, s2, PartySteps.after_fly_cons, PartySteps.after_nil]
    refine next_eq k e _ _ _ s1 fun c => ?_
    rw [len] at c; subst c
    exact ⟨fit.2.2.1.trans aud.1.symm, aud.2.imp_right fun w => fit.2.2.2.1.trans w.symm⟩
theorem out_eq (k : Kind t) (hB : B 1 = earlyB t T δ r 1) {γ κ} (e : (t.plan.party t j).after γ = .done (κ j)) :
    outOf t (plainOf T) (dithOf t δ) B κ j =
      (κ j).out j (own' t T δ j) + Pi.single .pad (padOver j t.parties (own' t T δ j).streams .online) := by
  unfold outOf
  rw [reads_done (reads_member tri_ok k.ok t.plan) e _ _ (alike_own k hB j)]
  congr 2
  unfold padOver; split_ifs
  · refine sum_congr rfl fun i m => ?_
    have ne := ne_of_mem_erase m
    have a : plainOf T j i .online = T j i .online := by funext n; simp [plainOf, ne.symm]
    have b : plainOf T i j .online = T i j .online := by funext n; simp [plainOf, ne]
    simp only [ownOf, a, b]; rfl
  · rfl
end MoulinMajority.ByteMove.PkWit.R5.Script
