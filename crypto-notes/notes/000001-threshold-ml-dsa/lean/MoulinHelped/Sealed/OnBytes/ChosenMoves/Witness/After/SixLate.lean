import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.After.SixTight
import MoulinHelped.Witness.Runs.ReadyAll
/-! # The two rounds that load the key -/
open MoulinMajority MoulinMajority.Check MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.ByteMove.Six.Script
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Core
variable {α β : Type}

theorem fit_congr {s : Finset Sit} {f : ℕ} {l l' : Sit → Vals} (h : ∀ j ∈ s, l j = l' j) : fit Tri.point s f l = fit Tri.point s f l' := by
  have e : (fun c => ∀ j ∈ s, l j = curve f c (Tri.point j)) = (fun c => ∀ j ∈ s, l' j = curve f c (Tri.point j)) :=
    funext fun c => propext ⟨fun u j m => (h j m).symm.trans (u j m), fun u j m => (h j m).trans (u j m)⟩
  unfold fit; simp only [e]
def Local {β : Type} (k : Broadcast Tri → (Sit → Vals) → β) : Prop := ∀ r l l', (∀ i ∈ S1, l i = l' i) → k r l = k r l'
inductive Wk (ok : ℕ → Outgoing Tri OutputShares → Prop) (s : ℕ) (fin : β → ℕ → Prop) : PostCommit Tri β → ℕ → Prop
  | done {b n} : fin b n → Wk ok s fin (.done b) n
  | fail {n} : Wk ok s fin .fail n
  | fly {m k n} : ok n m → (∀ r r' l, r'.sum = r.sum → k r' l = k r l) → Local k → (∀ r l, Wk ok s fin (k r l) (n + 1)) → Wk ok s fin (.send m k) n
  | store {key sh m k} : ok s m → (∀ r r' l, r'.sum = r.sum → k r' l = k r l) → Local k → (∀ r l, Wk ok s fin (k r l) (s + 1)) →
      Wk ok s fin (.ask (.store key sh) fun _ => .send m k) s
  | ask {x k n} : (∀ key sh, x ≠ .store key sh) → (∀ y, Wk ok s fin (k y) n) → Wk ok s fin (.ask x k) n
variable {ok : ℕ → Outgoing Tri OutputShares → Prop} {s n : ℕ} {fin : β → ℕ → Prop}
theorem wk_bind {p : PostCommit Tri α} {f : α → PostCommit Tri β} (h : Wk ok s (fun a n => Wk ok s fin (f a) n) p n) : Wk ok s fin (p >>= f) n := by
  show Wk ok s fin (p.bind f) n
  induction h with
  | done u => exact u
  | fail => exact .fail
  | fly u b c _ ih => exact .fly u (fun r r' l e => by simp only [b r r' l e]) (fun r l l' e => by simp only [c r l l' e]) ih
  | store u b c _ ih => exact .store u (fun r r' l e => by simp only [b r r' l e]) (fun r l l' e => by simp only [c r l l' e]) ih
  | ask u _ ih => exact .ask u ih
theorem wk_require {c : Prop} {f : Unit → PostCommit Tri β} (h : Wk ok s fin (f ()) n) : Wk ok s fin (require c >>= f) n := by
  unfold require; split_ifs
  exacts [h, .fail]
theorem wk_fitted {S d l} {f : (ℕ → Vals) → PostCommit Tri β} (h : ∀ v, Wk ok s fin (f v) n) : Wk ok s fin (fitted S d l >>= f) n := by
  unfold fitted; cases fit Tri.point S d l
  exacts [.fail, h _]
theorem wk_listing {i S e x step} {f : (Sit → Vals) → PostCommit Tri β} (u : ok n (Core.listed i S e x step)) (c : ∀ l l', (∀ i ∈ S1, l i = l' i) → f l = f l')
    (h : ∀ l, Wk ok s fin (f l) (n + 1)) : Wk ok s fin (listing i S e x step >>= f) n := .fly u (fun _ _ _ _ => rfl) (fun _ l l' e => c l l' e) fun _ l => h l
theorem Wk.served (g : Oracles) {p : PostCommit Tri β} (h : Wk ok s fin p n) : Wk ok s fin (servedLog g p).2 n ∧
    (stores (servedLog g p).1 = [] ∨ n = s ∧ ∃ x m k, stores (servedLog g p).1 = [x] ∧ (servedLog g p).2 = .send m k) := by
  induction h with
  | done u => exact ⟨.done u, .inl rfl⟩
  | fail => exact ⟨.fail, .inl rfl⟩
  | fly u b c h _ => exact ⟨.fly u b c h, .inl rfl⟩
  | store u b c h _ => exact ⟨.fly u b c h, .inr ⟨rfl, _, _, _, rfl, rfl⟩⟩
  | @ask x k n u h ih => cases x with
    | store key sh => exact (u _ _ rfl).elim
    | spend => exact ⟨.ask u h, .inl rfl⟩
    | offsets => exact ⟨.ask u h, .inl rfl⟩
    | matrix => exact ih _
    | weights => exact ih _
    | report => exact ih _

variable {t : Task Tri} {j : Sit} {o : OutputShares}
def Tight (t : Task Tri) (j : Sit) (o : OutputShares) (n : ℕ) (m : Outgoing Tri OutputShares) : Prop := let F := at' t (passAt t + n)
  SumTight F (m.body o) ∧ if m.spread then ∃ name x, F = [.batched name x] ∧ ∀ i, Van (Form.span [(x.1, t.groups x.2)]) ((m.body o).entry i)
    else ListTight t j F (m.body o)
theorem fitted_local (k : Kind t) {γ : Type} {g : (ℕ → Vals) → PostCommit Tri γ} : ∀ l l' : Sit → Vals, (∀ i ∈ S1, l i = l' i) →
    (fitted t.parties t.f l >>= g) = (fitted t.parties t.f l' >>= g) := fun l l' e => by
  unfold fitted; rw [fit_congr (s := t.parties) fun i m => e i (k.old ▸ m)]
theorem wk_spread (k : Kind t) (hj : j ∈ S1) {c : ℕ} {x more} {f : Vals × Vals → PostCommit Tri β} {name name' form}
    (e1 : at' t (passAt t + n) = [.batched name (false, c)]) (e2 : at' t (passAt t + (n + 1)) = [.echo name' t.partyList t.partyList form []])
    (v2 : ∀ own, Van (Form.span form) (cat (ceilDiv c (t.f + 1), ceilDiv 0 (t.f + 1)) own (more o))) (h : ∀ v, Wk (Tight t j o) s fin (f v) (n + 2)) :
    Wk (Tight t j o) s fin (openBatched t j (c, 0) x more >>= f) n := by
  refine wk_bind (.fly ⟨by rw [e1]; rfl, ?_⟩ (fun _ _ _ _ => rfl) (fun _ l l' e => fitted_local k l l' e) fun _ l => wk_fitted fun own => wk_listing ⟨by rw [e2]; rfl, ?_⟩
    (fun l l' e => fitted_local k l l' e) fun _ => wk_fitted fun _ => .done (h _))
  · refine (if_pos rfl).mpr ⟨_, _, e1, fun i => ?_⟩
    show Van _ (if i ∈ t.parties then _ else 0)
    split_ifs
    · exact (van_symbols _ _ _ _).mono (by simp [Form.span, span, Task.groups]) (by simp [ceilDiv, k.f])
    · exact van_zero _
  · refine (if_neg (by simp)).mpr (list_one (f := .echo _ _ _ _ _) (.inr rfl) e2 ((k.olds j).2 hj) ?_)
    show Van (Form.span (form ++ if _ then [] else [])) (if j ∈ t.parties then _ else 0)
    rw [ite_self, if_pos (k.old ▸ hj), List.append_nil]; exact v2 _
theorem wk_loading {key : KeyInfo} (h : key.committee = 1) (hj : j ∈ S1) (word told) : Wk (Tight (tb key) j o) 9 (fun p _ => ∀ q ∈ p, q.key = key)
    (some <$> openMaskedKey (tb key) j key word told) 0 := by
  refine wk_bind ?_
  unfold openMaskedKey
  refine wk_spread ⟨key, h, rfl⟩ hj rfl rfl (fun own => ?_) fun v => .ask nofun fun _ => .done (.done fun q e => by cases e; rfl)
  exact (van_cat (van_zero (0, 0))).mono (by simp [Form.span, span, Task.groups]) (by simp [Form.span, span, ceilDiv])

variable {g : Oracles} {own : Sit → OutputShares} {q₀ : Sit → PostCommit Tri (Option ReadyBatch)} {M : ℕ} {fin' : Option ReadyBatch → ℕ → Prop}
theorem at_succ {m k} (e : lq g t S1 own q₀ n j = .send m k) : lateAt g t S1 own q₀ (n + 1) j = servedLog g
    (k (lateView t S1 own (lq g t S1 own q₀ n)).broadcast (lateGot t S1 own (lq g t S1 own q₀ n) j)) := by
  rw [lateAt]; unfold lq at e; rw [e]; rfl
theorem walk_at (calm : LCalm g t S1 own q₀ M) (hj : j ∈ S1) (w : Wk ok s fin' (q₀ j) 0) : ∀ n ≤ M, Wk ok s fin' (lq g t S1 own q₀ n j) n ∧
    (stores (lateAt g t S1 own q₀ n j).1 = [] ∨ n = s ∧ ∃ x m k, stores (lateAt g t S1 own q₀ n j).1 = [x] ∧
      lq g t S1 own q₀ n j = .send m k)
  | 0, _ => w.served g
  | n + 1, u => by
    obtain ⟨m, k, e, -⟩ := calm.fly n u j hj
    have := (walk_at calm hj w n (by omega)).1
    rw [e] at this; cases this with | fly _ _ _ h => unfold lq; rw [at_succ e]; exact (h _ _).served g
def lateB (g : Oracles) (t : Task Tri) (own : Sit → OutputShares) (q₀ : Sit → PostCommit Tri (Option ReadyBatch)) (n : ℕ) (j : Sit) : Message Tri :=
  match lq g t S1 own q₀ n j with | .send m _ => m.body (own j) | _ => {}
theorem late_of (k : Kind t) {B : ℕ → Sit → Message Tri} {N : ℕ} (calm : LCalm g t S1 own q₀ M) (le : N ≤ M)
    (w : ∀ j ∈ S1, Wk (Tight t j (own j)) s fin' (q₀ j) 0) (hB : ∀ n, B (passAt t + n) = lateB g t own q₀ n) :
    Late' t g B own q₀ N (fun n j => (lateAt g t S1 own q₀ n j).1) (lq g t S1 own q₀) := by
  refine ⟨fun _ _ => rfl, fun n => match lq g t S1 own q₀ n j₀ with | .send m _ => m.echo | _ => ∅, fun n u j hj => ?_⟩
  have u' : n < M := by omega
  choose m f e sub sp using fun i (hi : i ∈ S1) => calm.fly n u' i hi
  have body (i) (hi) : B (passAt t + n) i = (m i hi).body (own i) := by rw [hB]; simp only [lateB, e i hi]
  have wk (i) (hi) : Tight t i (own i) n (m i hi) ∧ (∀ r r' l, r'.sum = r.sum → f i hi r' l = f i hi r l) ∧ Local (f i hi) := by
    have := (walk_at calm hi (w i hi) n u'.le).1
    rw [e i hi] at this; cases this with | fly a b c _ => exact ⟨a, b, c⟩
  have ent (i hi j hj) := calm.entry n u' i hi _ _ (e i hi) j hj
  have got : ∀ i ∈ S1, (if (m j hj).spread then handOf t (at' t (passAt t + n)) (B (passAt t + n)) j false else listOf t (at' t (passAt t + n)) (B (passAt t + n))) i =
      lateGot t S1 own (lq g t S1 own q₀ n) j i := by
    intro i hi
    rw [← ent i hi j hj, ← body i hi]
    have ti := (wk i hi).1.2
    split_ifs with c
    · rw [if_pos ((sp i hi).2 ((sp j hj).1 c))] at ti
      obtain ⟨name, x, e1, v⟩ := ti
      unfold handOf
      split_ifs with c'
      · rw [c']
      · rw [e1, List.find?_cons_of_pos (by simp [Field.sources, Field.senders, Field.targets, Task.partyList, k.old, Ne.symm c', hj, hi])]
        simp only [Option.elim, reduceCtorEq, if_false]
        rw [body]; exact (v j).cut.symm
    · have c' : ¬ (m i hi).spread := fun w => c ((sp j hj).2 ((sp i hi).1 w))
      rw [if_neg c'] at ti
      rw [listOf_eq (body i hi ▸ ti), body i hi, ent i hi i hi, ent i hi j hj]
      simp only [lateGot, if_neg (mt (sp j hj).2 c)]
  refine ⟨m j hj, f j hj, e j hj, (body j hj).symm, ?_⟩
  dsimp only
  refine ⟨⟨?_, fun _ => (got j hj).trans (by rw [← ent j hj j hj, ← body]), fun i hi => ?_⟩, fun r fit => ?_⟩
  · simp only [e j₀ mem₀]; exact calm.echo n u' j hj j₀ mem₀ _ _ _ _ (e j hj) (e j₀ mem₀)
  · simp only [e j₀ mem₀] at hi
    have hi : i ∈ S1 := sub j₀ mem₀ hi
    rw [got i hi, body i hi, ent i hi j hj]
  show _ = lateAt g t S1 own q₀ (n + 1) j
  rw [at_succ (e j hj), (wk j hj).2.2 _ _ _ got, (wk j hj).2.1 (lateView t S1 own (lq g t S1 own q₀ n)).broadcast r]
  rw [fit.1, sumOf_eq fun i hi => body i hi ▸ (wk i hi).1.1]
  simp only [lateView, honest, formReply, k.all, k.k, ↓reduceIte]
  exact sum_congr rfl fun i hi => by simp only [e i hi, body i hi]
end MoulinHelped.ByteMove.Six.Script
