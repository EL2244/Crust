import Rime.OpenForm.Proof.Step
import Rime.Proof.Game.Caps
import Rime.Proof.Game.SessKeep
/-! # The relation between the outer game, the layer and the inner game -/
noncomputable section
namespace Rime.Tie.OpenTie.Outer
open Classical Finset Shared.Games Shared.GamesRime Common Common.Hop Rime.Model.Caps
open Function (update update_self update_of_ne)
open Rime.Open (setting signer Link Req)
open Model (Counts Links)
open scoped ENNReal
variable {ℓ : Line} {W : World ℓ.n} {O β : Type} {Rep : O → Type}

abbrev Table (ℓ : Line) (W : World ℓ.n) := (z : Ora (signer ℓ W)) → z.Ans
abbrev Low (ℓ : Line) (W : World ℓ.n) := Rime.State (signer ℓ W)
inductive Kind | offered | committed | revealed
/-- The link to which the layer points for a state, and the state as a link. -/
def point (L : Links) : Kind × ℕ × Dig → Option ℕ
  | (.offered, y) => L.offered y | (.committed, y) => L.committed y | (.revealed, y) => L.revealed y
def Store.link (s : Store ℓ W) (u : Dig) : Kind → Link ℓ W
  | .offered => ⟨(s.offered u).map (·, u), none⟩ | .committed => ⟨none, (s.committed u).map (·, none)⟩
  | .revealed => ⟨none, (s.revealed u).map fun y => (y.1, some y.2)⟩
def Shows (j : Kind) (x : Link ℓ W) : Option (Link ℓ W) → Prop
  | none => x = ⟨none, none⟩
  | some y => (j = .offered → y.offer = x.offer) ∧ y.other = x.other
variable (g : Table ℓ W)
def hostKey (seed : Key) : W.identity.VK := (W.identity.gen (g (.h (.identity seed)))).1
def Signed (seed : Key) (i : Fin ℓ.n) : Run (setting ℓ W) → Prop
  | .two _ _ vw₁ _ mine => W.identity.verify (hostKey g seed) (context "round")
      (g (.h (.round vw₁ 2 (number (G := setting ℓ W) i) (g (.h (.entry (.two mine.1))))))).bytes mine.2
  | _ => True
abbrev offered (l : Log ℓ W) : ℕ := l.countP (·.2.2 matches .offer)
structure Logs (l l' : Log ℓ W) : Prop where
  same : quiet (G := setting ℓ W) l = quiet l'
  twice : offered l' ≤ 2 * offered l
structure Rel (s : State ℓ W) (L : Links) (b : Low ℓ W) : Prop where
  seed : b.seed = s.seed
  vk : b.vk = s.vk
  params : b.description = s.description
  away : b.away = []
  runs : b.runs = s.runs
  procs : b.signers = s.processes
  hosts : ∀ j ∉ W.C, s.vk j = some (hostKey g (s.seed j))
  named : ∀ p ∈ s.description, ∀ j ∉ W.C, s.vk j = some (p.keys j)
  seats : ∀ y ∈ s.runs, y.1 ∉ W.C
  signed : ∀ y ∈ s.runs, ∀ a ∈ y.2, Signed g (s.seed y.1) y.1 a
  free : ∀ m l, L.next ≤ l → b.links (m, l) = ⟨none, none⟩
  used : ∀ x l, point L x = some l → l < L.next
  apart : ∀ x x' l, point L x = some l → point L x' = some l → x = x'
  kept : ∀ j m u, Shows j ((s.kept m).link u j) ((point L (j, m, u)).map fun l => b.links (m, l))
  logs : Logs s.log b.log
def Over (k : Counts) (s : State ℓ W) : Prop := ¬ Within k False s
def low (γ : (o : O) → Rep o) : (c : (O ⊕ Send ℓ W) ⊕ _root_.Empty) → Low ℓ W → PMF (Two (Lower ℓ W Rep) Nothing c × Low ℓ W)
  | .inl (.inl o), b => .pure (γ o, b)
  | .inl (.inr y), b => fixed g (Rime.answer y.call b)
  | .inr e, _ => e.elim
def Moves (k : Counts) (y : Move ℓ W) : Prop := ∀ (O : Type) (Rep : O → Type) (γ : (o : O) → Rep o) s L b
    (F : y.Reply × State ℓ W → ℝ≥0∞) (F' : (y.Reply × Links) × Low ℓ W → ℝ≥0∞), Rel g s L b →
  (∀ r s L b, Rel g s L b → F (r, s) ≤ F' ((r, L), b)) → (∀ r s, Over k s → F (r, s) = 0) →
  avg (fixed g (answer true y s)) F ≤ avg (lawWith (low g γ) (relay y L) b) F'

/-! ## Counts -/
def Grows (s s' : State ℓ W) : Prop := s.runs.map (·.1) <+: s'.runs.map (·.1) ∧ s.log <:+ s'.log
theorem count_party {n : ℕ} {β : Type} (l : List (Fin n × β)) (j : Fin n) : l.countP (·.1 = j) = (l.map (·.1)).countP (· = j) := by
  rw [List.countP_map]; rfl
theorem Grows.within {s s' : State ℓ W} {k : Counts} {least : Prop} (h : Grows s s') (w : Within k least s') : Within k least s := by
  obtain ⟨⟨r, hr⟩, l, hl⟩ := h
  obtain ⟨a, ⟨j, hj, b, c⟩, d, e⟩ := w
  refine ⟨?_, ⟨j, hj, b, ?_⟩, ?_, fun gid => ?_⟩
  · have := congrArg List.length hr; simp at this; omega
  · rw [count_party] at c ⊢; rw [← hr, List.countP_append] at c; omega
  · rw [← hl, List.countP_append] at d; omega
  · obtain ⟨e₁, e₂⟩ := e gid
    rw [← hl, under_append] at e₁ e₂
    rw [List.countP_append] at e₁; rw [contents_append] at e₂
    exact ⟨by omega, (card_le_card subset_union_right).trans e₂⟩
theorem parties_set {n : ℕ} {β : Type} (l : List (Fin n × β)) {m : ℕ} {j : Fin n} {a : β} (b : β) (h : l[m]? = some (j, a)) :
    (l.set m (j, b)).map (·.1) = l.map (·.1) := by
  rw [List.map_set]
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_set]
  split
  · next e =>
    subst e
    obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 h
    simp [lt, e]
  · rfl
theorem answer_grows (x : Bool) (y : Move ℓ W) (s : State ℓ W) : Leaves (fun r => Grows s r.2) (answer x y s) := by
  have same : Grows s s := ⟨List.prefix_refl _, List.suffix_refl _⟩
  cases y with
  | name p => show Grows s _; split <;> exact same
  | drop => exact same
  | start j =>
    simp only [answer]
    split
    · split
      · exact leaves_bind (leaves_true _) fun o _ => ⟨by simp, List.suffix_refl _⟩
      · exact same
    · exact same
  | deliver m r =>
    simp only [answer]
    split
    · next h => exact leaves_bind (leaves_true _) fun o _ => ⟨by rw [parties_set _ _ h], List.suffix_refl _⟩
    · exact same
  | recover j r =>
    simp only [answer]
    split
    · split
      · exact leaves_bind (leaves_true _) fun o _ => same
      · exact same
    · exact same
  | ack j gid =>
    simp only [answer]
    split
    · exact leaves_bind (leaves_true _) fun o _ => leaves_map _ fun _ => same
    · exact same
  | request m y =>
    simp only [answer]
    split
    · exact leaves_map _ fun _ => ⟨List.prefix_refl _, List.suffix_append _ _⟩
    · exact same
theorem stays (x k y) {s : State ℓ W} (h : Over k s) : ∀ r ∈ (fixed g (answer x y s)).support, Over k r.2 :=
  fun r hr w => h ((fixed_leaves g (answer_grows x y s) r hr).within w)
theorem loses (k c f) {s : State ℓ W} (h : Over k s) : fixed g (final k False c f s) true = 0 := by
  by_contra e
  refine Bool.noConfusion (fixed_leaves g (P := (· = false)) ?_ true e)
  unfold final
  cases s.description with
  | none => exact rfl
  | some p =>
    refine leaves_bind (leaves_true _) fun o _ => ?_
    cases o with
    | none => exact rfl
    | some _ => exact leaves_map _ fun a => by rw [decide_eq_false h, Bool.and_false]
variable {g}
def Fits (k : Counts) (l : Log ℓ W) : Prop := offered l ≤ k.qOff ∧ ∀ gid,
  (under (G := setting ℓ W) l gid).countP (·.2 matches .commit) ≤ k.qC ∧ #(sessionIds (under (G := setting ℓ W) l gid)) ≤ k.qS
theorem fits {k : Counts} {s : State ℓ W} (h : ¬ Over k s) : Fits k s.log := (not_not.1 h).2.2
theorem offered_append (l l' : Log ℓ W) : offered (l ++ l') = offered l + offered l' := List.countP_append
theorem Logs.append {l l' : Log ℓ W} (h : Logs l l') (n : Log ℓ W) : Logs (n ++ l) (n ++ l') := by
  have a := h.same; have b := h.twice
  refine ⟨?_, by rw [offered_append, offered_append]; omega⟩
  unfold quiet at a ⊢; rw [List.filter_append, List.filter_append, a]
theorem Logs.again {l l' : Log ℓ W} (h : Logs l l') (n : Log ℓ W) (gid j) (o : 1 ≤ offered n) :
    Logs (n ++ l) ((gid, j, .offer) :: (n ++ l')) := by
  have b := h.twice
  refine ⟨(h.append n).same.trans (List.filter_cons_of_neg (by simp)).symm, ?_⟩
  rw [show offered ((gid, j, .offer) :: (n ++ l')) = offered (n ++ l') + 1 from List.countP_cons_of_pos rfl,
    offered_append, offered_append]; omega
section
variable {k : Counts} (u : Covers W k) {l l' : Log ℓ W} (h : Logs l l') (gid : Dig)
include u h
theorem has_offer (n : Log ℓ W) (w : Fits k (n ++ l)) : (room (G := setting ℓ W) l' gid).offer := by
  have a := w.1; have b := h.twice; have c := u.2.2.1
  rw [offered_append] at a
  refine decide_eq_true (lt_of_eq_of_lt (b := offered l') ?_ (show _ < W.qOff by omega))
  exact List.countP_congr fun ⟨_, _, n⟩ _ => by cases n <;> rfl
theorem has_commit (n : Log ℓ W) (j) (m : (gid, j, Note.commit) ∈ n) (w : Fits k (n ++ l)) : (room (G := setting ℓ W) l' gid).commit := by
  refine room_commit h.same u.2.2.2.1 (le_trans ?_ ((List.countP_mono_left (p := (·.2 = .commit))
    fun y _ e => by rw [of_decide_eq_true e]).trans (w.2 gid).1))
  rw [under_append, List.countP_append, add_comm]
  refine Nat.add_le_add (List.countP_pos_iff.2 ⟨(j, .commit), mem_under.2 m, by simp⟩) ?_
  exact List.countP_mono_left fun ⟨_, n⟩ _ => by cases n <;> simp
theorem has_bind (j S c msg) (w : Fits k ((gid, j, .bind S c msg) :: l)) : (room (G := setting ℓ W) l' gid).bind c :=
  room_bind h.same u.2.2.2.2 (contents_bind l gid j S c msg ▸ (w.2 gid).2)
end
theorem has_run {k : Counts} (u : Covers W k) {s : State ℓ W} {j o} (h : ¬ Over k { s with runs := s.runs ++ [(j, o)] }) :
    s.runs.length < W.qRun ∧ (j = W.h → s.runs.countP (·.1 = j) < W.qG) := by
  obtain ⟨a, ⟨i, -, b, c⟩, -⟩ := not_not.1 h
  have u₁ := u.1; have u₂ := u.2.1
  refine ⟨by simp at a; omega, ?_⟩
  rintro rfl
  obtain rfl := b.resolve_left id
  simp only [List.countP_append, List.countP_singleton, decide_true, if_true] at c
  omega

/-! ## A step on one link -/
abbrev upper (s : State ℓ W) (m : ℕ) (st : Store ℓ W) (n : Log ℓ W) : State ℓ W := { s with kept := update s.kept m st, log := n ++ s.log }
abbrev beneath (b : Low ℓ W) (m l : ℕ) (x : Link ℓ W) (n : Log ℓ W) : Low ℓ W := { b with links := update b.links (m, l) x, log := n ++ b.log }
/-- The link l, to which only (j, u) pointed, takes the value x, and (j', u') points to it now. -/
theorem Rel.change {s : State ℓ W} {L L' b m l j u j' u' st x n n'} (h : Rel g s L b)
    (own : ∀ y, point L y = some l → y = (j, m, u))
    (rest : ∀ y, y ≠ (j, m, u) → y ≠ (j', m, u') → point L' y = point L y)
    (old : (j, u) ≠ (j', u') → point L' (j, m, u) = none ∧ st.link u j = ⟨none, none⟩) (new : point L' (j', m, u') = some l)
    (same : ∀ i v, (i, v) ≠ (j, u) → (i, v) ≠ (j', u') → st.link v i = (s.kept m).link v i) (shows : Shows j' (st.link u' j') (some x))
    (next : L.next ≤ L'.next ∧ l < L'.next) (logs : Logs (n ++ s.log) (n' ++ b.log)) : Rel g (upper s m st n) L' (beneath b m l x n') := by
  have sort (y) : y = (j', m, u') ∨ point L' y = none ∧ y = (j, m, u) ∧ (j, u) ≠ (j', u') ∨
      y ≠ (j, m, u) ∧ y ≠ (j', m, u') ∧ point L' y = point L y ∧ point L y ≠ some l := by
    by_cases a : y = (j', m, u')
    · exact .inl a
    by_cases c : y = (j, m, u)
    · have d : (j, u) ≠ (j', u') := fun e => a (by cases e; exact c)
      exact .inr (.inl ⟨c ▸ (old d).1, c, d⟩)
    · exact .inr (.inr ⟨c, a, rest y c a, fun e => c (own y e)⟩)
  refine { h with free := fun m' l' hl => ?_, used := fun y l' e => ?_, apart := fun y y' l' e e' => ?_, kept := fun i m' v => ?_, logs := logs }
  · refine (update_of_ne ?_ ..).trans (h.free m' l' (next.1.trans hl))
    rintro ⟨⟩; omega
  · rcases sort y with rfl | ⟨a, -⟩ | ⟨-, -, a, -⟩
    · cases new.symm.trans e; exact next.2
    · cases a.symm.trans e
    · exact (h.used y l' (a ▸ e)).trans_le next.1
  · rcases sort y with rfl | ⟨a, -⟩ | ⟨-, -, a, c⟩
    · cases new.symm.trans e
      rcases sort y' with rfl | ⟨a', -⟩ | ⟨-, -, a', c'⟩
      exacts [rfl, (nomatch a'.symm.trans e'), (c' (a'.symm.trans e')).elim]
    · cases a.symm.trans e
    · rcases sort y' with rfl | ⟨a', -⟩ | ⟨-, -, a', c'⟩
      · cases new.symm.trans e'; exact (c (a.symm.trans e)).elim
      · cases a'.symm.trans e'
      · exact h.apart y y' l' (a.symm.trans e) (a'.symm.trans e')
  show Shows i ((update s.kept m st m').link v i) ((point L' (i, m', v)).map fun l' => update b.links (m, l) x (m', l'))
  rcases sort (i, m', v) with e | ⟨a, e, d⟩ | ⟨c, d, a, e⟩
  · cases e; rw [new, Option.map_some, update_self, update_self]; exact shows
  · cases e; rw [a, update_self]; exact (old d).2
  · have k := h.kept i m' v
    have e1 : (update s.kept m st m').link v i = (s.kept m').link v i := by
      by_cases hm : m' = m
      · subst hm; rw [update_self]; exact same i v (fun e => c (by cases e; rfl)) fun e => d (by cases e; rfl)
      · rw [update_of_ne hm]
    rw [e1, a]
    cases hp : point L (i, m', v) with
    | none => rwa [hp] at k
    | some l' => rw [hp] at k; rwa [Option.map_some, update_of_ne (by rintro ⟨⟩; exact e hp)]
end Rime.Tie.OpenTie.Outer
