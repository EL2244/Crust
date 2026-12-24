import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Beside.ScriptTight
/-! # The move beside a corrupt member: ScriptEarly -/
open MoulinHelped.ByteBlame
open MoulinHelped.Witness hiding keyReplies2 keyReplies2_nonce make_ok_trio2 th trio trio2_card trio2_inj trio2_le trio2_union trio_ok
open MoulinHelped.Moved.Witness
open MoulinMajority
noncomputable section
namespace MoulinHelped.Moved.ByteMove.Hand.Script
open MoulinHelped.ByteMove
open MoulinHelped.ByteMove.Hand hiding Early' Fits Has KeyRun Kind Late' Plain Sc Sit Tri act all_rounds at' commonOf handB handB_entry handD handKey handOf handOwn handP handSc handW hand_blank hand_ok heard keyRun_zero listOf list_blank listed lvl lvl_next lvl_other lvl_out lvl_self member_hand outOf out_zero ownOf privateOf rosterOf sumOf tH tK
open MoulinHelped.ByteMove.Hand.Script hiding At Kind ListTight Local S0 SumTight Tight Wk alike_own at_succ check_at depthOf done_at earlyB early_of entry_out fit_congr fitted_local hand_deal keys_alike lateB late_congr late_of listOf_eq listOf_out list_one list_zero next_eq on0 out_eq plainOf plain_of stage_at sumForm sumOf_eq tight_at van_padded walk_at wholeB whole_early whole_late widths wk_bind wk_fitted wk_keying wk_listing wk_require wk_spread wk_tagList
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Core MoulinHelped.ByteBlame.Road.Sight
open Moulin.Engine (nth)
open MoulinHelped.ByteMove.Run.Script (Blind blind_require blind_fitted blind_listing blind_coin blind_summing blind_shows blind_check engine_cont reads_done)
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
def plainOf (T : Table Tri) : Table Tri := fun i j u k => if i = j ∨ i ∉ Tri.members 0 ∨ j ∉ Tri.members 0 then 0 else match u with
  | .opening _ => ((T i j u k).1, 0) | _ => T i j u k
theorem plain_of (k : Kind t) (T : Table Tri) : Plain t (plainOf T) :=
  ⟨fun i j u => by rw [k.act] at u; funext x y; simp only [plainOf, if_pos u]; rfl, fun i j n k => by simp only [plainOf]; split_ifs <;> rfl⟩
theorem keys_alike (k : Kind t) (T : Table Tri) (hj : j ∈ Tri.members 0) :
    KeysAlike t j (fun i => (plainOf T j i, plainOf T i j)) fun i => (T j i, T i j) := fun i m => by
  have m' : i ∈ (t.partyList ++ t.receiverList) := List.mem_of_mem_erase m
  have ne : i ≠ j := by rintro rfl; exact (List.Nodup.not_mem_erase (by simp [Task.receiverList, k.new, Task.partyList])) m
  have hi : i ∈ Tri.members 0 := by simpa [Task.receiverList, k.new, k.olds] using m'
  constructor <;> refine fun _ => ⟨fun b => ⟨?_, ?_⟩, ?_, fun f n => ?_⟩ <;> (try funext n) <;> simp [plainOf, ne, ne.symm, hi, hj]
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
  swap; · subst k; cases d <;> split_ifs with w <;> simp [at', Task.rounds, src, w]
  split_ifs with w
  · simp only [Option.elim, if_true, u, Plan.entry, if_pos w]
    exact ((van_cut _ _).mono (by simp [Field.piece, dealForm, Form.span, span]) (by simp [Field.piece, dealForm, Form.span, span])).cut.symm
  · exact (if_neg w).symm
theorem alike_own (k : Kind t) (hB : B 1 = earlyB t T δ r 1) (j : Sit) (hj : j ∈ Tri.members 0) :
    Road.Sight.Alike t j (ownOf t (plainOf T) (dithOf t δ) B j) (own' t T δ j) := ⟨keys_alike k T hj, hand_deal k hB j, fun _ _ => rfl⟩
theorem listOf_out (k : Kind t) {b : Sit → Message Tri} (n : ℕ) {i : Sit} (hi : i ∉ Tri.members 0) : listOf t (at' t n) b i = 0 := by
  unfold listOf listed
  rw [List.find?_eq_none.2 fun f m => ?_]; · rfl
  subst k
  simp only [at', List.getD_eq_getElem?_getD] at m
  rcases e : (Task.rounds (.keygen 0 : Task Tri))[n]? with _ | F
  · rw [e] at m; cases m
  rw [e, Option.getD_some] at m
  have mf := List.mem_flatten.2 ⟨F, List.mem_of_getElem? e, m⟩
  have ho : i ∉ (Task.keygen 0 : Task Tri).partyList := fun u => hi (by simpa [Task.partyList, Task.parties] using u)
  have hd : i ∉ (Task.keygen 0 : Task Tri).dealers := fun u => hi ((Kind.dealers (t := .keygen 0) rfl i).1 u)
  have all : ∀ f ∈ (Task.keygen 0 : Task Tri).rounds.flatten, (f matches .list _ ∨ f matches .echo ..) → i ∉ f.senders (Task.keygen 0) := by
    simp [Task.rounds, checkRounds, tagTestRounds, Field.senders, ho, hd]
  exact fun u => all f mf (of_decide_eq_true u).1 (of_decide_eq_true u).2
theorem early_of (k : Kind t) {N κ} (hδ : ∀ row : Row, δ row ∈ (nth <$> each 64 fun _ => dither row).support)
    (calm : Calm t T δ r N) (done : ∀ j ∈ Tri.members 0, Witness.after t j (L t T δ r N) = .done (κ j))
    (aud : (r 2).audited = range t.attempts ∧ (t.attempts = 0 ∨ (r 2).rows = fun _ _ => false)) (hB : ∀ n < passAt t, B n = earlyB t T δ r n) :
    N = passAt t ∧ Early' t (plainOf T) (dithOf t δ) B κ := by
  have h₀ : (⟨0, by decide⟩ : Sit) ∈ Tri.members 0 := (on0 _).2 (by decide)
  have len (n) : ((L t T δ r n).map fun r => (r, r.list)).length = n := by rw [List.length_map, L_length]
  have three : 3 ≤ passAt t := by subst k; decide
  have hN : N = passAt t := by
    have a := done_at k (done _ h₀); rw [len] at a
    obtain ⟨m, f, e, -⟩ := calm.fly (N - 1) (by omega) ⟨0, by decide⟩ (k.old ▸ h₀)
    have b := (tight_at k h₀ e ⟨0, 0, 0⟩).1; rw [len] at b; omega
  subst hN
  have fly (n) (u : n < passAt t) (j) (hj : j ∈ Tri.members 0) := calm.fly n u j (k.old ▸ hj)
  have body (n) (u : n < passAt t) (j m f) (e : Witness.after t j (L t T δ r n) = .send m f) : B n j = m.body (own' t T δ j) := by
    rw [hB n u]; simp only [earlyB, nextBody, e]
  have tight (n) (u : n < passAt t) (j) (hj : j ∈ Tri.members 0) : SumTight (at' t n) (B n j) ∧ ListTight t j (at' t n) (B n j) ∧
      ∀ i, (B n j).entry i = (B n j).entry j := by
    obtain ⟨m, f, e, -⟩ := fly n u j hj
    have := (tight_at k hj e (own' t T δ j)).2.2; rw [len] at this; rwa [body n u j m f e]
  refine ⟨rfl, plain_of k T, fun n j => Witness.after t j (L t T δ r n), fun j => PartySteps.after_nil _, fun j hj => done j (k.act ▸ hj), fun n u j hj => ?_⟩
  rw [k.act] at hj
  obtain ⟨m, f, e, sp, -⟩ := fly n u j hj
  have ls (i) (hi : i ∈ Tri.members 0) : listOf t (at' t n) (B n) i = (B n i).entry i := listOf_eq (tight n u i hi).2.1
  refine ⟨m, f, e, sp, fun o ho => ?_, fun _ => ls j hj, fun r' fit => ?_⟩
  · rw [body n u j m f e]
    rcases n with _ | _ | n
    · rw [first_flight t T δ r e]
    · obtain rfl : m = { body := fun o => { deal := fun b => t.plan.entry t j o b } } := by
        have := e; unfold Witness.after Plan.party at this; rw [if_neg (fun h => h k.k)] at this; exact (PartySteps.send.inj this).1.symm
      have a : Road.Sight.Alike t j ⟨o.streams, 0, 0⟩ ⟨(own' t T δ j).streams, 0, 0⟩ := ⟨ho.1 le_rfl ▸ keys_alike k T hj, rfl, fun _ _ => rfl⟩
      exact congrArg (fun x => ({ deal := x } : Message Tri)) (funext (entry_eq (trio_ok 2) k.ok a t.plan))
    · rw [ho.2 (by omega)]
      exact (reads_member (trio_ok 2) k.ok t.plan).after e (alike_own k (hB 1 (by omega)) j hj)
  · have bs : nextBody t (own' t T δ) (L t T δ r n) = B n := (hB n u).symm
    have s1 : r'.sum = (V t T δ r n).broadcast.sum := by
      rw [fit.1, sumOf_eq fun i hi => (tight n u i hi).1]; simp only [V, honest, formReply, k.all, bs, k.k, ↓reduceIte]
    have s2 : r'.list = (V t T δ r n).broadcast.list := by
      rw [fit.2.1]; funext i
      by_cases hi : i ∈ Tri.members 0
      · simp [ls i hi, V, honest, formReply, k.old, hi, bs]
      · rw [listOf_out k n hi]; simp [V, honest, formReply, k.old, hi]
    show _ = Witness.after t j (L t T δ r (n + 1))
    rw [after_succ, e, s2, PartySteps.after_fly_cons, PartySteps.after_nil]
    refine next_eq k e _ _ _ s1 fun c => ?_
    rw [len] at c; subst c
    exact ⟨fit.2.2.1.trans aud.1.symm, aud.2.imp_right fun w => fit.2.2.2.1.trans w.symm⟩
theorem out_eq (k : Kind t) (hB : B 1 = earlyB t T δ r 1) (hj : j ∈ Tri.members 0) {γ κ} (e : (t.plan.party t j).after γ = .done (κ j)) :
    outOf t (plainOf T) (dithOf t δ) B κ j =
      (κ j).out j (own' t T δ j) + Pi.single .pad (padOver j t.parties (own' t T δ j).streams .online) := by
  unfold outOf
  rw [reads_done (reads_member (trio_ok 2) k.ok t.plan) e _ _ (alike_own k hB j hj)]
  congr 2
  unfold padOver; split_ifs
  · refine sum_congr rfl fun i m => ?_
    have ne := ne_of_mem_erase m
    have hi : i ∈ Tri.members 0 := k.old ▸ mem_of_mem_erase m
    have a : plainOf T j i .online = T j i .online := by funext n; simp [plainOf, ne.symm, hi, hj]
    have b : plainOf T i j .online = T i j .online := by funext n; simp [plainOf, ne, hi, hj]
    simp only [ownOf, a, b]; rfl
  · rfl
end MoulinHelped.Moved.ByteMove.Hand.Script
