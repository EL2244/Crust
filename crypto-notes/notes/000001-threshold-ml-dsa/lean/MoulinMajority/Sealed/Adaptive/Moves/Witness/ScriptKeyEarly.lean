import MoulinMajority.Sealed.Adaptive.Moves.Witness.ScriptKeyTight
import MoulinMajority.Witness.OnBytes.RunScriptEarly
/-! # The steps of a key generation before the commit point, on each reply that fits -/
open MoulinMajority.ByteBlame
noncomputable section
namespace MoulinMajority.Witness.KeyRuns.Born
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Core MoulinMajority.ByteBlame.Road.Sight
open MoulinMajority.ByteMove.Run.Script (engine_cont reads_done)
variable {G : Setup} {t : Task G} {j : Party G}

theorem next_eq (k : Kind t) {γ : List (Got G)} {m f} (e : (t.plan.party t j).after γ = .send m f) (r r' l) (a : r'.sum = r.sum)
    (b : γ.length = 2 → r'.audited = r.audited) : f r' l = f r l := by
  obtain ⟨m₂, k₂, e₂, bl, eq⟩ := engine_cont t.plan t j
  have u : t.plan.party t j = .send {} fun _ _ => .send { body := fun o => { deal := fun b => t.plan.entry t j o b } } fun _ _ => .send m₂ k₂ := by
    rw [← e₂]; unfold Plan.party; rw [if_neg (fun h => h k.k), if_pos k.new]; rfl
  rw [u] at e
  rcases γ with _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, γ⟩⟩⟩
  · cases e; rfl
  · cases e; rfl
  · cases e; exact eq r r' l a (b rfl) (.inl k.tries)
  · exact (bl g₃.1 g₃.2).after e r r' l a
variable {T T' : Table G}
theorem keys_alike (k : Kind t) (h : KeyRuns.Alike T T') (hj : j ∈ t.parties) : KeysAlike t j (fun i => (T' j i, T' i j)) fun i => (T j i, T i j) := fun i m => by
  have m' : i ∈ (t.partyList ++ t.receiverList) := List.mem_of_mem_erase m
  have ne : i ≠ j := by rintro rfl; exact (List.Nodup.not_mem_erase (by simp [Task.receiverList, k.new, Task.partyList])) m
  have hi : i ∈ t.parties := by simpa [Task.receiverList, k.new, olds] using m'
  subst k
  have a := h j hj i (mem_erase.2 ⟨ne, hi⟩)
  have b := h i hi j (mem_erase.2 ⟨ne.symm, hj⟩)
  exact ⟨fun _ => ⟨a.1, a.2.1, a.2.2.2⟩, fun _ => ⟨b.1, b.2.1, b.2.2.2⟩⟩
variable (t) (T) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)
def earlyB (n : ℕ) (j : Party G) : Message G := nextBody t (own' t T δ) (L t T δ r n) j
variable {t T δ r} {B : ℕ → Party G → Message G}
theorem hand_deal (k : Kind t) (hB : B 1 = earlyB t T δ r 1) (j : Party G) : handOf t (at' t 1) (B 1) j = (own' t T δ j).received := by
  have u (i : Party G) : B 1 i = { deal := fun b => t.plan.entry t i (own' t T δ i) b } := by
    rw [hB]; exact nextBody_one t T δ r _ i k.k
  funext d i
  show _ = t.plan.entry t i (own' t T δ i) d j
  unfold handOf
  split_ifs with c
  · subst c; rw [u]; exact (if_neg fun h => h.2.2.1 rfl).symm
  have src (b : Bool) : i ∈ (Field.deal b).sources t j ↔ t.Unseeded b i j := by
    simp only [Field.sources, Field.senders, Field.targets, List.mem_filter, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h => h.2.2, fun h => ⟨h.1, h.2.1, h⟩⟩
  rw [show List.find? _ (at' t 1) = if t.Unseeded d i j then some (.deal d) else none from ?_]
  swap; · subst k; cases d <;> split_ifs with w <;> simp [at', Task.rounds, src, w]
  split_ifs with w
  · simp only [Option.elim, if_true, u, Plan.entry, if_pos w]
    exact ((van_cut _ _).mono (by simp [Field.piece, dealForm, Form.span, span]) (by simp [Field.piece, dealForm, Form.span, span])).cut.symm
  · exact (if_neg w).symm
theorem alike_own (k : Kind t) (h : KeyRuns.Alike T T') (hB : B 1 = earlyB t T δ r 1) (hj : j ∈ t.parties) : Road.Sight.Alike t j (KeyRuns.ownOf t T' B j) (own' t T δ j) :=
  ⟨keys_alike k h hj, hand_deal k hB j, fun _ _ => (congrFun (show dithOf t δ j = 0 from if_neg fun u => u.2 k.tries) _).symm⟩
theorem early_of (hG : G.Ok) (k : Kind t) (ok : t.Ok) (h : KeyRuns.Alike T T') (calm : Calm t T δ r 23) (aud : ∀ n, (V t T δ r n).broadcast.audited = ∅ ∨ n = 0) (hB : ∀ n < 23, B n = earlyB t T δ r n) :
    ∀ n < 23, ∀ j ∈ t.parties, ∃ m f, Witness.after t j (L t T δ r n) = .send m f ∧ m.spread = false ∧ (∀ o, Has t T' B n j o → m.body o = B n j) ∧
      (m.lists → listOf t (at' t n) (B n) j = (B n j).entry j) ∧ ∀ r', Fits t (at' t n) (B n) r' → f r' r'.list = Witness.after t j (L t T δ r (n + 1)) := by
  have len (n) : ((L t T δ r n).map fun r => (r, r.list)).length = n := by rw [List.length_map, L_length]
  have body (n) (u : n < 23) (j m f) (e : Witness.after t j (L t T δ r n) = .send m f) : B n j = m.body (own' t T δ j) := by
    rw [hB n u]; simp only [earlyB, nextBody, e]
  have tight (n) (u : n < 23) (j) (hj : j ∈ t.parties) : SumTight t j (at' t n) (B n j) ∧ ListTight t j (at' t n) (B n j) := by
    obtain ⟨m, f, e, -⟩ := calm.fly n u j hj
    have := (tight_at k hj e (own' t T δ j)).2; rw [len] at this; rwa [body n u j m f e]
  intro n u j hj
  obtain ⟨m, f, e, sp, -⟩ := calm.fly n u j hj
  have ls (i) (hi : i ∈ t.parties) : listOf t (at' t n) (B n) i = (B n i).entry i := listOf_eq (tight n u i hi).2
  refine ⟨m, f, e, sp, fun o ho => ?_, fun _ => ls j hj, fun r' fit => ?_⟩
  · rw [body n u j m f e]
    rcases n with _ | _ | n
    · rw [first_flight t T δ r e]
    · obtain ⟨_, e'⟩ := after_one t T δ r j k.k
      cases e.symm.trans e'
      have a : Road.Sight.Alike t j ⟨o.streams, 0, 0⟩ ⟨(own' t T δ j).streams, 0, 0⟩ := ⟨ho.1 le_rfl ▸ keys_alike k h hj, rfl, fun _ _ => rfl⟩
      exact congrArg (fun x => ({ deal := x } : Message G)) (funext (entry_eq hG ok a t.plan))
    · rw [ho.2 (by omega)]
      exact (reads_member hG ok t.plan).after e (alike_own k h (hB 1 (by omega)) hj)
  · have bs : nextBody t (own' t T δ) (L t T δ r n) = B n := (hB n u).symm
    have s1 : r'.sum = (V t T δ r n).broadcast.sum := by
      rw [fit.1, sumOf_eq ok.2.1 fun i hi => (tight n u i hi).1]; simp only [V, honest, formReply, bs, k.k, ↓reduceIte]
    have s2 : r'.list = (V t T δ r n).broadcast.list := by
      rw [fit.2.1]; funext i
      by_cases hi : i ∈ t.parties
      · simp [ls i hi, V, honest, formReply, hi, bs]
      · rw [listOf_out k n hi]; simp [V, honest, formReply, hi]
    rw [after_succ, e, s2, PartySteps.after_fly_cons, PartySteps.after_nil]
    exact next_eq k e _ _ _ s1 fun c => fit.2.2.trans ((aud n).resolve_right fun v => by rw [len] at c; omega).symm
theorem out_eq (hG : G.Ok) (k : Kind t) (ok : t.Ok) (h : KeyRuns.Alike T T') (hB : B 1 = earlyB t T δ r 1) (hj : j ∈ t.parties) {γ κ} (e : (t.plan.party t j).after γ = .done κ) :
    κ.out j (KeyRuns.ownOf t T' B j) + Pi.single .pad (padOver j t.parties (KeyRuns.ownOf t T' B j).streams .online) =
      κ.out j (own' t T δ j) + Pi.single .pad (padOver j t.parties (own' t T δ j).streams .online) := by
  rw [reads_done (reads_member hG ok t.plan) e _ _ (alike_own k h hB hj)]
  congr 2
  rw [padOver, padOver, if_pos hj, if_pos hj]
  refine sum_congr rfl fun i m => ?_
  subst k
  have a : T' j i .online = T j i .online := (h j hj i m).2.2.1
  have b : T' i j .online = T i j .online := (h i (mem_of_mem_erase m) j (mem_erase.2 ⟨(ne_of_mem_erase m).symm, hj⟩)).2.2.1
  simp only [KeyRuns.ownOf, a, b]; rfl
end MoulinMajority.Witness.KeyRuns.Born
