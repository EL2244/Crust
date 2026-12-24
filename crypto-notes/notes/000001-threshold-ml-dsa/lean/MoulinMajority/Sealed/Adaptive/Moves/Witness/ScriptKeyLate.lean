import MoulinMajority.Sealed.Adaptive.Moves.Witness.ScriptKeyTight
import MoulinMajority.Witness.Runs.LateHalf
/-! # The steps of a key generation after the commit point, on each reply that fits -/
open MoulinMajority.Check
noncomputable section
namespace MoulinMajority.Witness.KeyRuns.Born
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Core
variable {G : Setup} {α β : Type}

theorem fit_congr {s : Finset (Party G)} {f : ℕ} {l l' : Party G → Vals} (h : ∀ j ∈ s, l j = l' j) : fit G.point s f l = fit G.point s f l' := by
  have e : (fun c => ∀ j ∈ s, l j = curve f c (G.point j)) = (fun c => ∀ j ∈ s, l' j = curve f c (G.point j)) :=
    funext fun c => propext ⟨fun u j m => (h j m).symm.trans (u j m), fun u j m => (h j m).trans (u j m)⟩
  unfold fit; simp only [e]
def Local (S : Finset (Party G)) (k : Broadcast G → (Party G → Vals) → β) : Prop := ∀ r l l', (∀ i ∈ S, l i = l' i) → k r l = k r l'
/-- The messages meet ok, the steps read the sum and the entries of S alone, and a share is stored before message s alone. -/
inductive Wk (S : Finset (Party G)) (ok : ℕ → Outgoing G OutputShares → Prop) (s : ℕ) (fin : β → ℕ → Prop) : PostCommit G β → ℕ → Prop
  | done {b n} : fin b n → Wk S ok s fin (.done b) n
  | fail {n} : Wk S ok s fin .fail n
  | fly {m k n} : ok n m → (∀ r r' l, r'.sum = r.sum → k r' l = k r l) → Local S k → (∀ r l, Wk S ok s fin (k r l) (n + 1)) → Wk S ok s fin (.send m k) n
  | store {key sh m k} : ok s m → (∀ r r' l, r'.sum = r.sum → k r' l = k r l) → Local S k → (∀ r l, Wk S ok s fin (k r l) (s + 1)) →
      Wk S ok s fin (.ask (.store key sh) fun _ => .send m k) s
  | ask {x k n} : (∀ key sh, x ≠ .store key sh) → (∀ y, Wk S ok s fin (k y) n) → Wk S ok s fin (.ask x k) n
variable {S : Finset (Party G)} {ok : ℕ → Outgoing G OutputShares → Prop} {s n : ℕ} {fin : β → ℕ → Prop}
theorem wk_bind {p : PostCommit G α} {f : α → PostCommit G β} (h : Wk S ok s (fun a n => Wk S ok s fin (f a) n) p n) : Wk S ok s fin (p >>= f) n := by
  show Wk S ok s fin (p.bind f) n
  induction h with
  | done u => exact u
  | fail => exact .fail
  | fly u b c _ ih => exact .fly u (fun r r' l e => by simp only [b r r' l e]) (fun r l l' e => by simp only [c r l l' e]) ih
  | store u b c _ ih => exact .store u (fun r r' l e => by simp only [b r r' l e]) (fun r l l' e => by simp only [c r l l' e]) ih
  | ask u _ ih => exact .ask u ih
theorem wk_require {c : Prop} {f : Unit → PostCommit G β} (h : Wk S ok s fin (f ()) n) : Wk S ok s fin (require c >>= f) n := by
  unfold require; split_ifs
  exacts [h, .fail]
theorem wk_fitted {S' d l} {f : (ℕ → Vals) → PostCommit G β} (h : ∀ v, Wk S ok s fin (f v) n) : Wk S ok s fin (fitted S' d l >>= f) n := by
  unfold fitted; cases fit G.point S' d l
  exacts [.fail, h _]
theorem wk_listing {i S' e x step} {f : (Party G → Vals) → PostCommit G β} (u : ok n (Core.listed i S' e x step)) (c : ∀ l l', (∀ i ∈ S, l i = l' i) → f l = f l')
    (h : ∀ l, Wk S ok s fin (f l) (n + 1)) : Wk S ok s fin (listing i S' e x step >>= f) n := .fly u (fun _ _ _ _ => rfl) (fun _ l l' e => c l l' e) fun _ l => h l
theorem Wk.served (g : Oracles) {p : PostCommit G β} (h : Wk S ok s fin p n) : Wk S ok s fin (servedLog g p).2 n ∧
    (stores (servedLog g p).1 = [] ∨ n = s ∧ ∃ x, stores (servedLog g p).1 = [x]) := by
  induction h with
  | done u => exact ⟨.done u, .inl rfl⟩
  | fail => exact ⟨.fail, .inl rfl⟩
  | fly u b c h _ => exact ⟨.fly u b c h, .inl rfl⟩
  | store u b c h _ => exact ⟨.fly u b c h, .inr ⟨rfl, _, rfl⟩⟩
  | @ask x k n u h ih => cases x with
    | store key sh => exact (u _ _ rfl).elim
    | spend => exact ⟨.ask u h, .inl rfl⟩
    | offsets => exact ⟨.ask u h, .inl rfl⟩
    | matrix => exact ih _
    | weights => exact ih _
    | report => exact ih _

/-! ## What follows the store -/
def Next (P : PostCommit G β → Prop) : PostCommit G β → Prop
  | .ask x k => (∀ key sh, x = .store key sh → ∀ y, P (k y)) ∧ ((∀ key sh, x ≠ .store key sh) → ∀ y, Next P (k y))
  | .send _ k => ∀ r l, Next P (k r l)
  | _ => True
theorem Next.bind {P : PostCommit G α → Prop} {P' : PostCommit G β → Prop} {p : PostCommit G α} {f : α → PostCommit G β} (h : Next P p) (u : ∀ q, P q → P' (q.bind f))
    (v : ∀ a, Next P' (f a)) : Next P' (p >>= f) := by
  show Next P' (p.bind f)
  induction p with
  | done a => exact v a
  | fail => trivial
  | send m k ih => exact fun r l => ih r l (h r l)
  | ask x k ih => exact ⟨fun key sh e y => u _ (h.1 key sh e y), fun e y => ih y (h.2 e y)⟩
theorem Next.first {P' : PostCommit G β → Prop} {p : PostCommit G α} {f : α → PostCommit G β} (h : Next (fun _ => False) p) (v : ∀ a, Next P' (f a)) : Next P' (p >>= f) :=
  h.bind (fun _ u => u.elim) v
theorem next_fitted (P) (s : Finset (Party G)) (f l) : Next P (fitted s f l : PostCommit G _) := by unfold fitted; cases fit G.point s f l <;> trivial
theorem next_require (P) (c : Prop) : Next P (require c : PostCommit G _) := by unfold require; split_ifs <;> trivial
/-- The echo of the store, the report and the end. -/
def Tail (b : β) (q : PostCommit G β) : Prop := ∃ s x, q = .send { echo := s } fun _ _ => .ask (.report x) fun _ => .done b
theorem next_keying (t : Task G) (j rid) : Next (Tail none) ((fun _ => (none : Option ReadyBatch)) <$> keygenFinish t j rid 0 0) := by
  refine Next.bind (P := Tail ()) ?_ (fun q ⟨s, x, e⟩ => ⟨s, x, e ▸ rfl⟩) fun _ => trivial
  unfold keygenFinish
  refine fun r _ => Next.first (p := openChecked t j (· .seedCoin)) (fun _ _ => (next_fitted ..).first fun _ => trivial) fun _ => ⟨nofun, fun _ A => ⟨nofun, fun _ w => ?_⟩⟩
  refine Next.first (p := openBatched t j _ _ _) (fun _ _ => (next_fitted ..).first fun _ => fun _ _ => (next_fitted ..).first fun _ => trivial) fun _ => ?_
  exact (next_require ..).first fun _ => (next_require ..).first fun _ => ⟨fun _ _ _ _ => ⟨_, _, rfl⟩, fun u => (u _ _ rfl).elim⟩
theorem Next.served (g : Oracles) {b : β} {p : PostCommit G β} (h : Next (Tail b) p) :
    if stores (servedLog g p).1 = [] then Next (Tail b) (servedLog g p).2 else Tail b (servedLog g p).2 := by
  induction p with
  | ask x k ih => cases x with
    | store key sh =>
      obtain ⟨s, x, e⟩ := h.1 _ _ rfl ()
      have : servedLog g (.ask (.store key sh) k) = ([.store key sh], k ()) := by simp only [servedLog, e]
      rw [this, if_neg (by simp [stores])]; exact ⟨s, x, e⟩
    | spend => exact (if_pos rfl).mpr h
    | offsets => exact (if_pos rfl).mpr h
    | matrix => exact ih _ (h.2 nofun _)
    | weights => exact ih _ (h.2 nofun _)
    | report => exact ih _ (h.2 nofun _)
  | _ => exact (if_pos rfl).mpr h

/-! ## The messages fit their forms -/
variable {t : Task G} {j : Party G} {o : OutputShares}
def Tight (t : Task G) (j : Party G) (o : OutputShares) (n : ℕ) (m : Outgoing G OutputShares) : Prop := let F := at' t (23 + n)
  SumTight t j F (m.body o) ∧ if m.spread then ∃ name x, F = [.batched name x] ∧ (∀ i, Van (Form.span [(x.1, t.groups x.2)]) ((m.body o).entry i)) ∧
      ∀ i ∈ t.parties, (m.body o).entry i = codeword t.f (cut (Form.span [x]) (m.body o).toCoordinator) (G.point i)
    else ListTight t j F (m.body o) ∧ n ≠ 2
theorem fitted_local {γ : Type} {g : (ℕ → Vals) → PostCommit G γ} : ∀ l l' : Party G → Vals, (∀ i ∈ t.parties, l i = l' i) →
    (fitted t.parties t.f l >>= g) = (fitted t.parties t.f l' >>= g) := fun l l' e => by
  unfold fitted; rw [fit_congr e]
theorem wk_spread (hj : j ∈ t.parties) {c : ℕ} {x more} {f : Vals × Vals → PostCommit G β} {name name' form}
    (e1 : at' t (23 + 2) = [.batched name (false, c)]) (e2 : at' t (23 + 3) = [.echo name' t.partyList t.partyList form []])
    (v2 : ∀ own, Van (Form.span form) (cat (ceilDiv c (t.f + 1), ceilDiv 0 (t.f + 1)) own (more o))) (h : ∀ v, Wk t.parties (Tight t j o) s fin (f v) 4) :
    Wk t.parties (Tight t j o) s fin (openBatched t j (c, 0) x more >>= f) 2 := by
  refine wk_bind (.fly ⟨by rw [e1]; rfl, ?_⟩ (fun _ _ _ _ => rfl) (fun _ l l' e => fitted_local l l' e) fun _ l => wk_fitted fun own => wk_listing ⟨by rw [e2]; rfl, ?_⟩
    (fun l l' e => fitted_local l l' e) fun _ => wk_fitted fun _ => .done (h _))
  · refine (if_pos rfl).mpr ⟨_, _, e1, fun i => ?_, fun i m => ?_⟩
    · show Van _ (if i ∈ t.parties then _ else 0)
      split_ifs
      · exact (van_symbols _ _ _ _).mono (by simp [Form.span, span, Task.groups]) (by simp [per_zero])
      · exact van_zero _
    · show (if i ∈ t.parties then _ else 0) = codeword _ (cut _ (cut (c, 0) _)) _
      rw [if_pos m, ← ((van_cut (c, 0) (x o)).mono (m := Form.span [(false, c)]) (by simp [Form.span, span]) (Nat.zero_le _)).cut]
  · refine (if_neg (by simp)).mpr ⟨list_one (f := .echo _ _ _ _ _) (.inr rfl) e2 ((olds j).2 hj) ?_, by decide⟩
    show Van (Form.span (form ++ if _ then [] else [])) (if j ∈ t.parties then _ else 0)
    rw [ite_self, if_pos hj, List.append_nil]; exact v2 _
theorem wk_keying (hj : j ∈ (Task.keygen 0 : Task G).parties) (tidy : Van (12, 0) (o .seedCoin)) (flat : o .wideMask = 0 ∧ o .pad = 0) (rid) :
    Wk (Task.keygen 0 : Task G).parties (Tight (.keygen 0) j o) 4 (fun _ _ => True) ((fun _ => (none : Option ReadyBatch)) <$> keygenFinish (.keygen 0) j rid 0 0) 0 := by
  refine wk_bind ?_
  unfold keygenFinish
  refine .fly ⟨⟨⟨fun i m => List.mem_toFinset.2 ((olds i).2 (dealers_subset _ m)), fun i m => (olds i).1 (List.mem_toFinset.1 m), fun _ v => ?_⟩, fun i => ⟨fun u => ?_, fun u => ?_⟩⟩,
    list_zero rfl, by decide⟩ (fun r r' _ e => by simp only [PartySteps.bind, e]) (fun _ _ _ _ => rfl) fun r _ => ?_
  · show cut _ _ = 0
    rw [weightIn, if_neg v, flat.1, flat.2]; funext i; simp [cut]
  · have u : 1301 ≤ i := u
    simp [cut, u]
  · have u : 1301 ≤ i := u
    simp [cut, u]
  refine wk_bind (p := openChecked (.keygen 0) j (· .seedCoin)) (wk_listing ?_ (fun l l' e => fitted_local l l' e) fun _ => wk_fitted fun _ => Wk.done ?_)
  · refine ⟨rfl, list_one (f := .echo _ _ _ _ _) (.inr rfl) rfl ((olds j).2 hj) ?_, by decide⟩
    show Van (Form.span (_ ++ if _ then [] else [])) (if j ∈ (Task.keygen 0).parties then _ else 0)
    rw [ite_self, if_pos hj]; exact tidy
  refine .ask nofun fun A => .ask nofun fun w => wk_spread hj rfl rfl (fun own => ?_) fun v => wk_require (wk_require ?_)
  · exact (van_cat (van_cat (van_cut _ _))).mono (by simp [Form.span, span, Task.groups]) (by simp [Form.span, span, per_zero])
  exact .store ⟨rfl, list_zero rfl, by decide⟩ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => .ask nofun fun _ => .done (.done trivial)

/-! ## The rounds -/
variable {g : Oracles} {own : Party G → OutputShares} {q₀ : Party G → PostCommit G (Option ReadyBatch)} {M : ℕ} {fin' : Option ReadyBatch → ℕ → Prop}
theorem at_succ {m k} (e : lq g t S own q₀ n j = .send m k) : lateAt g t S own q₀ (n + 1) j = servedLog g
    (k (lateView t S own (lq g t S own q₀ n)).broadcast (lateGot t S own (lq g t S own q₀ n) j)) := by
  rw [lateAt]; unfold lq at e; rw [e]; rfl
theorem walk_at (calm : LCalm g t S own q₀ M) (hj : j ∈ S) (w : Wk S ok s fin' (q₀ j) 0) : ∀ n ≤ M, Wk S ok s fin' (lq g t S own q₀ n j) n ∧
    (stores (lateAt g t S own q₀ n j).1 = [] ∨ n = s ∧ ∃ x, stores (lateAt g t S own q₀ n j).1 = [x])
  | 0, _ => w.served g
  | n + 1, u => by
    obtain ⟨m, k, e, -⟩ := calm.fly n u j hj
    have := (walk_at calm hj w n (by omega)).1
    rw [e] at this; cases this with | fly _ _ _ h => unfold lq; rw [at_succ e]; exact (h _ _).served g
theorem tail_at (calm : LCalm g t S own q₀ M) (hj : j ∈ S) (w : Next (Tail none) (q₀ j)) : ∀ n ≤ M, (∀ k < n, stores (lateAt g t S own q₀ k j).1 = []) →
    if stores (lateAt g t S own q₀ n j).1 = [] then Next (Tail none) (lq g t S own q₀ n j) else Tail none (lq g t S own q₀ n j)
  | 0, _, _ => w.served g
  | n + 1, u, v => by
    obtain ⟨m, k, e, -⟩ := calm.fly n u j hj
    have := tail_at calm hj w n (by omega) fun k c => v k (by omega)
    rw [if_pos (v n (by omega)), e] at this
    unfold lq; rw [at_succ e]; exact (this _ _).served g
def lateB (g : Oracles) (t : Task G) (own : Party G → OutputShares) (q₀ : Party G → PostCommit G (Option ReadyBatch)) (n : ℕ) (j : Party G) : Message G :=
  match lq g t t.parties own q₀ n j with | .send m _ => m.body (own j) | _ => {}
theorem tight_late (calm : LCalm g t t.parties own q₀ M) (hj : j ∈ t.parties) (w : Wk t.parties (Tight t j (own j)) s fin' (q₀ j) 0) (u : n < M) :
    ∃ m f, lq g t t.parties own q₀ n j = .send m f ∧ lateB g t own q₀ n j = m.body (own j) ∧ Tight t j (own j) n m ∧ (∀ r r' l, r'.sum = r.sum → f r' l = f r l) ∧ Local t.parties f := by
  obtain ⟨m, f, e, -⟩ := calm.fly n u j hj
  have := (walk_at calm hj w n u.le).1
  rw [e] at this; cases this with | fly a b c _ => exact ⟨m, f, e, by simp only [lateB, e], a, b, c⟩
theorem late_of (k : Kind t) (calm : LCalm g t t.parties own q₀ M) (w : ∀ j ∈ t.parties, Wk t.parties (Tight t j (own j)) s fin' (q₀ j) 0) (u : n < M) (hj : j ∈ t.parties) :
    let b := lateB g t own q₀ n; let F := at' t (23 + n)
    ∃ m f, lq g t t.parties own q₀ n j = .send m f ∧ m.body (own j) = b j ∧ let got := if m.spread then handOf t F b j false else listOf t F b
      (m.lists → got j = (b j).entry j) ∧ ∀ r, Fits t F b r → servedLog g (f r got) = (lateAt g t t.parties own q₀ (n + 1) j) := by
  intro b F
  choose m f e body wk bl lc using fun i (hi : i ∈ t.parties) => tight_late calm hi (w i hi) u
  have sp (i hi) : (m i hi).spread = true ↔ lateSpread t.parties (lq g t t.parties own q₀ n) := by
    obtain ⟨_, _, e', -, v⟩ := calm.fly n u i hi
    cases (e i hi).symm.trans e'; exact v
  have ent (i hi j hj) := calm.entry n u i hi _ _ (e i hi) j hj
  have got : ∀ i ∈ t.parties, (if (m j hj).spread then handOf t F b j false else listOf t F b) i = lateGot t t.parties own (lq g t t.parties own q₀ n) j i := by
    intro i hi
    have bi : b i = (m i hi).body (own i) := body i hi
    rw [← ent i hi j hj, ← bi]
    have ti := (wk i hi).2
    split_ifs with c
    · rw [if_pos ((sp i hi).2 ((sp j hj).1 c))] at ti
      obtain ⟨name, x, e1, v, -⟩ := ti
      unfold handOf
      split_ifs with c'
      · rw [c']
      · rw [show F = _ from e1, List.find?_cons_of_pos (by simp [Field.sources, Field.senders, Field.targets, Task.partyList, Ne.symm c', hj, hi])]
        simp only [Option.elim, reduceCtorEq, if_false]
        rw [bi]; exact (v j).cut.symm
    · have c' : ¬ (m i hi).spread := fun w => c ((sp j hj).2 ((sp i hi).1 w))
      rw [if_neg c'] at ti
      rw [listOf_eq (bi ▸ ti.1), bi, ent i hi i hi, ent i hi j hj]
      simp only [lateGot, if_neg (mt (sp j hj).2 c)]
  refine ⟨m j hj, f j hj, e j hj, (body j hj).symm, fun _ => (got j hj).trans (by rw [← ent j hj j hj, ← body]), fun r fit => ?_⟩
  rw [at_succ (e j hj), lc j hj _ _ _ got, bl j hj (lateView t t.parties own (lq g t t.parties own q₀ n)).broadcast r]
  rw [fit.1, sumOf_eq ⟨j, hj⟩ fun i hi => (show b i = _ from body i hi) ▸ (wk i hi).1]
  simp only [lateView, honest, formReply, k.k, ↓reduceIte]
  rfl
end MoulinMajority.Witness.KeyRuns.Born
