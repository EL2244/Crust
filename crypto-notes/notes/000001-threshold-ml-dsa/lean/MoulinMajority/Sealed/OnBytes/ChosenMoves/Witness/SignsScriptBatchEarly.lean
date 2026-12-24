import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.SignsPlan
import MoulinMajority.Witness.ResharingOnBytes.ScriptLate
import MoulinMajority.Witness.ResharingOnBytes.ScriptEarly
/-! # The rounds of the batch at the new committee up to the commit point -/
open MoulinMajority.ByteBlame MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.ByteMove.Hand.Third
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Core MoulinMajority.Linking.Empty MoulinMajority.ByteBlame.Road.Sight
open MoulinMajority.ByteBlame.Road (reach_deep)
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Run.Script (Blind engine_cont reads_done)
open MoulinMajority.ByteMove.Hand.Script (sumForm ListTight listOf_eq list_zero list_one At check_at depthOf van_padded van_narrow0 earlyB)
variable {t : Task Tri} {i j : Sit} {γ : List (Got Tri)} {F : List (Field Tri)}

def Kind (t : Task Tri) : Prop := ∃ key : KeyInfo, key.committee = 1 ∧ t = .batch (Tri.members 1) key 4
theorem three : #(Tri.members 1) = 3 := by decide
theorem first : (⟨3, by decide⟩ : Sit) ∈ Tri.members 1 := by decide
theorem Kind.old (k : Kind t) : t.parties = Tri.members 1 := by obtain ⟨_, _, rfl⟩ := k; rfl
theorem Kind.new (k : Kind t) : t.receivers = ∅ := by obtain ⟨_, _, rfl⟩ := k; rfl
theorem Kind.k (k : Kind t) : t.slots = 0 := by obtain ⟨_, _, rfl⟩ := k; rfl
theorem Kind.f (k : Kind t) : t.f = 1 := by obtain ⟨_, _, rfl⟩ := k; simp [Task.f, Setup.f, trio]
theorem Kind.olds (k : Kind t) (j : Sit) : j ∈ t.partyList ↔ j ∈ Tri.members 1 := by simp [Task.partyList, k.old]
theorem Kind.dealers_eq (k : Kind t) : t.dealers = t.partyList := by
  have : t.dealers = t.partyList.take (2 * t.f + 1) := by obtain ⟨_, _, rfl⟩ := k; rfl
  rw [this, k.f]; exact List.take_of_length_le (by obtain ⟨_, _, rfl⟩ := k; simp only [Task.partyList, Task.parties]; rw [length_sort]; decide)
theorem Kind.dealers (k : Kind t) (j : Sit) : j ∈ t.dealers ↔ j ∈ Tri.members 1 := k.dealers_eq ▸ k.olds j
theorem Kind.all (k : Kind t) : t.dealers.toFinset = Tri.members 1 := by ext j; rw [List.mem_toFinset, k.dealers]
theorem Kind.act (k : Kind t) : Hand.act t = Tri.members 1 := by rw [Hand.act, k.old, k.new, union_empty]
theorem Kind.ok (k : Kind t) : t.Ok := by 
  obtain ⟨key, h, rfl⟩ := k
  exact ⟨by show Tri.members 1 ⊆ Tri.members key.committee; rw [h], ⟨_, first⟩, three.ge, le_rfl, by decide, dvd_rfl, Or.inl ⟨rfl, rfl⟩⟩

def SumTight (F : List (Field Tri)) (b : Message Tri) : Prop := (sumForm F).elim (b.sum = 0) fun x => x.1.toFinset = Tri.members 1 ∧ Van (Form.span x.2) b.sum
theorem sumOf_eq {b : Sit → Message Tri} (h : ∀ j ∈ Tri.members 1, SumTight F (b j)) : sumOf F b = ∑ j ∈ Tri.members 1, (b j).sum := by
  have e : sumOf F b = (sumForm F).elim 0 fun x => cut (Form.span x.2) (∑ j ∈ x.1.toFinset, (b j).sum) := by
    unfold sumOf sumForm; clear h
    induction F with
    | nil => rfl
    | cons f F ih => cases f <;> first | rfl | exact ih
  rw [e]; unfold SumTight at h
  rcases u : sumForm F with _ | x <;> simp only [Option.elim]
  · rw [Finset.sum_eq_zero fun j m => by have := h j m; simp only [u, Option.elim] at this; exact this]
  · have h0 := h _ first
    simp only [u, Option.elim] at h0
    rw [h0.1]
    exact (Van.cut fun n => ⟨fun a => by rw [Finset.sum_apply, Prod.fst_sum]; exact sum_eq_zero fun j m => by have := h j m; simp only [u, Option.elim] at this; exact (this.2 n).1 a,
      fun a => by rw [Finset.sum_apply, Prod.snd_sum]; exact sum_eq_zero fun j m => by have := h j m; simp only [u, Option.elim] at this; exact (this.2 n).2 a⟩).symm
def widths (_ : Task Tri) (j : ℕ) : ℕ := sizes j * 4
theorem stage_at (k : Kind t) {σ} (st : t.plan.stage t γ = some (.inl σ)) : At (depthOf t) (widths t) σ γ.length := by
  have deep : ∀ e live, Deep Short (t.plan.program e live) (depthOf t) ∧ Wide (t.plan.program e live) (widths t) := by
    obtain ⟨_, _, rfl⟩ := k; exact fun _ _ => ⟨deep_batching _ _ _ le_rfl _, wide_batching _ _ _ le_rfl _⟩
  rcases γ with _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, γ⟩⟩⟩
  · cases st; rfl
  · cases st; rfl
  · simp only [Plan.stage, k.new, if_true, Plan.engineStage] at st; cases st; rfl
  simp only [Plan.stage, k.new, if_true, Plan.engineStage] at st
  split_ifs at st
  split at st
  · cases st
  · rename_i c cur _ e'
    cases st
    obtain ⟨a, a'⟩ := reach_wide (deep _ _).1 (deep _ _).2 e'
    exact ⟨by simp, by simp; omega, a⟩
  · rename_i out seen γ' e'
    have := reach_deep (deep _ _).1 e'
    rw [show (g₁ :: g₂ :: g₃ :: γ).length = depthOf t + 3 + γ'.length by simp; omega]
    exact check_at st
theorem tight_at (k : Kind t) (hj : j ∈ Tri.members 1) {m f} (e : (t.plan.party t j).after γ = .send m f) (o) : γ.length < passAt t ∧ m.spread = false ∧
    SumTight (at' t γ.length) (m.body o) ∧ ListTight t j (at' t γ.length) (m.body o) ∧ ∀ i, (m.body o).entry i = (m.body o).entry j := by
  obtain ⟨σ, st, rfl⟩ := (member_fly k.k).1 ⟨f, e⟩
  have a := stage_at k st
  have all := k.all; have d := (k.dealers j).2 hj; have d' : j ∈ t.dealers.toFinset := List.mem_toFinset.2 d
  have pa : passAt t = depthOf t + 10 := by obtain ⟨_, _, rfl⟩ := k; rfl
  have ck (n) (u : n < 7) : at' t (depthOf t + 3 + n) = (checkRounds t).getD n [] := by
    obtain ⟨_, _, rfl⟩ := k; interval_cases n <;> rfl
  refine ⟨by cases σ <;> simp only [At] at a <;> omega, sentAt_spread .., ?_⟩
  cases σ with
  | first => rw [show γ.length = 0 from a]; exact ⟨by obtain ⟨_, _, rfl⟩ := k; rfl, list_zero rfl, fun _ => rfl⟩
  | deal => rw [show γ.length = 1 from a]; exact ⟨by obtain ⟨_, _, rfl⟩ := k; rfl, list_zero rfl, fun _ => rfl⟩
  | squares =>
    rw [show γ.length = 2 from a]
    exact ⟨by obtain ⟨_, _, rfl⟩ := k; exact ⟨all, van_padded o _ _ _ _ le_rfl⟩, list_zero rfl, fun _ => rfl⟩
  | shows r first c cur =>
    obtain ⟨a1, a2, a3⟩ := a
    have z (i) : ((t.plan.sentAt t j (γ.length + 1) (.shows r first c cur)).body o).entry i = 0 := by
      simp only [Plan.sentAt]; split_ifs <;> rfl
    refine ⟨?_, list_zero (z j), fun i => (z i).trans (z j).symm⟩
    have len : (List.zipWith (fun c r => (c.pairs, c.v - r)) c (assign c cur).1 : List (List (Affine × Affine) × Affine)).length ≤
        widths t (γ.length - 3) := (List.length_zipWith.trans_le (min_le_left ..)).trans a3
    generalize γ.length = n at *
    obtain ⟨_, _, rfl⟩ := k
    have a2 : n < 10 := a2
    interval_cases n <;> exact ⟨all, van_padded o _ _ _ _ len⟩
  | c1 =>
    rw [show γ.length = depthOf t + 3 + 0 from a, ck 0 (by omega)]
    exact ⟨rfl, list_one (f := .list _) (.inl rfl) rfl d (by show Van _ (if _ then _ else _); rw [if_pos d']; exact van_narrow _), fun _ => rfl⟩
  | c3 =>
    rw [show γ.length = depthOf t + 3 + 2 from a, ck 2 (by omega)]
    exact ⟨rfl, list_one (f := .list _) (.inl rfl) rfl d (by show Van _ (if _ then _ else _); rw [if_pos d']; exact van_narrow0 _), fun _ => rfl⟩
  | c5 =>
    rw [show γ.length = depthOf t + 3 + 4 from a, ck 4 (by omega)]
    exact ⟨rfl, list_one (f := .list _) (.inl rfl) rfl d (by show Van _ (if _ then _ else _); rw [if_pos d']; exact van_narrow0 _), fun _ => rfl⟩
  | c2 =>
    rw [show γ.length = depthOf t + 3 + 1 from a, ck 1 (by omega)]
    exact ⟨⟨all, van_padded o _ _ _ _ (by show 16 * (_ : ℕ) - 16 ≤ 16 * _ - 16; exact le_rfl)⟩, list_zero rfl, fun _ => rfl⟩
  | c4 =>
    rw [show γ.length = depthOf t + 3 + 3 from a, ck 3 (by omega)]
    exact ⟨⟨all, van_padded o _ _ _ _ (by show 16 * (Plan.k2 _ + 1) - 16 ≤ 16 * Plan.k2 _; omega)⟩, list_zero rfl, fun _ => rfl⟩
  | c6 =>
    rw [show γ.length = depthOf t + 3 + 5 from a, ck 5 (by omega)]
    refine ⟨rfl, list_one (f := .echo _ _ _ _ _) (.inr rfl) rfl ((k.olds j).2 hj) ?_, fun _ => rfl⟩
    show Van (Form.span (_ ++ if j ∈ (if t.slots = 0 then t.dealers else Packed.holders t true) then _ else _))
      (if j ∈ t.parties then cat _ _ (if _ then _ else _) else _)
    rw [if_pos k.k, if_pos d, if_pos (k.old ▸ hj), if_pos d']
    exact van_cat (n := (8, 16)) (van_cut (32, 0) _)
  | lock =>
    rw [show γ.length = depthOf t + 3 + 6 from a, ck 6 (by omega)]
    exact ⟨rfl, list_zero rfl, fun _ => rfl⟩
theorem done_at (k : Kind t) {κ} (e : (t.plan.party t j).after γ = .done κ) : passAt t ≤ γ.length := by
  obtain ⟨n, echo, lt, st⟩ := stage_done ((member_done k.k).1 e)
  have a : (γ.take n).length = depthOf t + 9 := stage_at k st
  have pa : passAt t = depthOf t + 10 := by obtain ⟨_, _, rfl⟩ := k; rfl
  rw [List.length_take] at a; omega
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
def plainOf (T : Table Tri) : Table Tri := fun i j u k => if i = j ∨ i ∉ Tri.members 1 ∨ j ∉ Tri.members 1 then 0 else match u with
  | .opening _ => ((T i j u k).1, 0) | _ => T i j u k
theorem plain_of (k : Kind t) (T : Table Tri) : Plain t (plainOf T) :=
  ⟨fun i j u => by rw [k.act] at u; funext x y; simp only [plainOf, if_pos u]; rfl, fun i j n k => by simp only [plainOf]; split_ifs <;> rfl⟩
theorem keys_alike (k : Kind t) (T : Table Tri) (hj : j ∈ Tri.members 1) :
    KeysAlike t j (fun i => (plainOf T j i, plainOf T i j)) fun i => (T j i, T i j) := fun i m => by
  have m' : i ∈ (t.partyList ++ t.receiverList) := List.mem_of_mem_erase m
  have ne : i ≠ j := by rintro rfl; exact (List.Nodup.not_mem_erase (by simp [Task.receiverList, k.new, Task.partyList])) m
  have hi : i ∈ Tri.members 1 := by simpa [Task.receiverList, k.new, k.olds] using m'
  constructor <;> refine fun _ => ⟨fun b => ⟨?_, ?_⟩, ?_, fun f n => ?_⟩ <;> (try funext n) <;> simp [plainOf, ne, ne.symm, hi, hj]
variable {T : Table Tri} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast Tri} {B : ℕ → Sit → Message Tri}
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
  swap; · obtain ⟨_, _, rfl⟩ := k; cases d <;> split_ifs with w <;> simp [at', Task.rounds, src, w]
  split_ifs with w
  · simp only [Option.elim, if_true, u, Plan.entry, if_pos w]
    exact ((van_cut _ _).mono (by simp [Field.piece, dealForm, Form.span, span]) (by simp [Field.piece, dealForm, Form.span, span])).cut.symm
  · exact (if_neg w).symm
theorem alike_own (k : Kind t) (hB : B 1 = earlyB t T δ r 1) (j : Sit) (hj : j ∈ Tri.members 1) :
    Road.Sight.Alike t j (ownOf t (plainOf T) (dithOf t δ) B j) (own' t T δ j) := ⟨keys_alike k T hj, hand_deal k hB j, fun _ _ => rfl⟩
theorem listOf_out (k : Kind t) {b : Sit → Message Tri} (n : ℕ) {i : Sit} (hi : i ∉ Tri.members 1) : listOf t (at' t n) b i = 0 := by
  unfold listOf listed
  rw [List.find?_eq_none.2 fun f m => ?_]; · rfl
  have ho : i ∉ t.partyList := fun u => hi ((k.olds i).1 u)
  have hd : i ∉ t.dealers := fun u => hi ((k.dealers i).1 u)
  simp only [at', List.getD_eq_getElem?_getD] at m
  rcases e : t.rounds[n]? with _ | F
  · rw [e] at m; cases m
  rw [e, Option.getD_some] at m
  have mf := List.mem_flatten.2 ⟨F, List.mem_of_getElem? e, m⟩
  have all : ∀ f ∈ t.rounds.flatten, (f matches .list _ ∨ f matches .echo ..) → i ∉ f.senders t := by
    obtain ⟨_, _, rfl⟩ := k
    simp [Task.rounds, checkRounds, Field.senders, ho, hd]
  exact fun u => all f mf (of_decide_eq_true u).1 (of_decide_eq_true u).2
theorem early_of (k : Kind t) {N} {κ : Sit → PrepResult Tri} (calm : Calm t T δ r N) (done : ∀ j ∈ Tri.members 1, Witness.after t j (L t T δ r N) = .done (κ j))
    (aud : (r 2).audited = range t.attempts ∧ (t.attempts = 0 ∨ (r 2).rows = fun _ _ => false)) (hB : ∀ n < passAt t, B n = earlyB t T δ r n) :
    N = passAt t ∧ ∀ n < passAt t, ∀ j ∈ Tri.members 1, ∃ m f, Witness.after t j (L t T δ r n) = .send m f ∧ m.spread = false ∧
      (∀ o, Has t (plainOf T) (dithOf t δ) B n j o → m.body o = B n j) ∧ (m.lists → listOf t (at' t n) (B n) j = (B n j).entry j) ∧
      ∀ r', Fits t (at' t n) (B n) r' → f r' r'.list = Witness.after t j (L t T δ r (n + 1)) := by
  have h₀ := first
  have len (n) : ((L t T δ r n).map fun r => (r, r.list)).length = n := by rw [List.length_map, L_length]
  have three : 3 ≤ passAt t := by obtain ⟨_, _, rfl⟩ := k; show 3 ≤ 17; decide
  have hN : N = passAt t := by
    have a := done_at k (done _ h₀); rw [len] at a
    obtain ⟨m, f, e, -⟩ := calm.fly (N - 1) (by omega) _ (k.old ▸ h₀)
    have b := (tight_at k h₀ e ⟨0, 0, 0⟩).1; rw [len] at b; omega
  subst hN
  have fly (n) (u : n < passAt t) (j) (hj : j ∈ Tri.members 1) := calm.fly n u j (k.old ▸ hj)
  have body (n) (u : n < passAt t) (j m f) (e : Witness.after t j (L t T δ r n) = .send m f) : B n j = m.body (own' t T δ j) := by
    rw [hB n u]; simp only [earlyB, nextBody, e]
  have tight (n) (u : n < passAt t) (j) (hj : j ∈ Tri.members 1) : SumTight (at' t n) (B n j) ∧ ListTight t j (at' t n) (B n j) ∧
      ∀ i, (B n j).entry i = (B n j).entry j := by
    obtain ⟨m, f, e, -⟩ := fly n u j hj
    have := (tight_at k hj e (own' t T δ j)).2.2; rw [len] at this; rwa [body n u j m f e]
  refine ⟨rfl, fun n u j hj => ?_⟩
  obtain ⟨m, f, e, sp, -⟩ := fly n u j hj
  have ls (i) (hi : i ∈ Tri.members 1) : listOf t (at' t n) (B n) i = (B n i).entry i := listOf_eq (tight n u i hi).2.1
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
      by_cases hi : i ∈ Tri.members 1
      · simp [ls i hi, V, honest, formReply, k.old, hi, bs]
      · rw [listOf_out k n hi]; simp [V, honest, formReply, k.old, hi]
    show _ = Witness.after t j (L t T δ r (n + 1))
    rw [after_succ, e, s2, PartySteps.after_fly_cons, PartySteps.after_nil]
    refine next_eq k e _ _ _ s1 fun c => ?_
    rw [len] at c; subst c
    exact ⟨fit.2.2.1.trans aud.1.symm, aud.2.imp_right fun w => fit.2.2.2.1.trans w.symm⟩
theorem out_eq (k : Kind t) (hB : B 1 = earlyB t T δ r 1) (hj : j ∈ Tri.members 1) {γ κ} (e : (t.plan.party t j).after γ = .done (κ j)) :
    outOf t (plainOf T) (dithOf t δ) B κ j =
      (κ j).out j (own' t T δ j) + Pi.single .pad (padOver j t.parties (own' t T δ j).streams .online) := by
  unfold outOf
  rw [reads_done (reads_member (trio_ok 2) k.ok t.plan) e _ _ (alike_own k hB j hj)]
  congr 2
  unfold padOver; split_ifs
  · refine sum_congr rfl fun i m => ?_
    have ne := ne_of_mem_erase m
    have hi : i ∈ Tri.members 1 := k.old ▸ mem_of_mem_erase m
    have a : plainOf T j i .online = T j i .online := by funext n; simp [plainOf, ne.symm, hi, hj]
    have b : plainOf T i j .online = T i j .online := by funext n; simp [plainOf, ne, hi, hj]
    simp only [ownOf, a, b]; rfl
  · rfl
end MoulinMajority.ByteMove.Hand.Third
