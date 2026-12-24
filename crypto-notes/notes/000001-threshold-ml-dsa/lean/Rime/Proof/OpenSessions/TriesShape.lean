import Rime.Proof.Functions
import Rime.Proof.OpenSessions.Own
import Rime.Proof.OpenSessions.TriesCost
open Common Common.Hop
noncomputable section
namespace Rime.Sess
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} {Q α ι : Type} {R : Q → Type}

def Kept.size (K : Kept ℓ W) : ℕ∞ := {p | K.cells p ≠ none}.encard
def Link.owed (s : Link ℓ W) : ℕ := match s.other with | none => 0 | some (_, none) => ℓ.K + 5 | some (_, some _) => ℓ.K
def State.Slim (s : State ℓ W) : Prop :=
  ∀ L : Finset (Parties ℓ × ℕ × ℕ), s.kept.size + (∑ l ∈ L, (s.links l).owed : ℕ) ≤ ((ℓ.K + 5) * commits s : ℕ)
structure Sim.Thin (m : Sim ℓ W R) : Prop where
  seeds : ∀ g i n, Post (·.size ≤ n) (m.seeds g i) fun _ K => K.size ≤ n
  close : ∀ st x j n, Post (·.size ≤ n) (m.close st x j) fun _ K => K.size ≤ n
  «show» : ∀ st j v n, Post (·.size ≤ n) (m.show st j v) fun _ K => K.size ≤ n + 1
  renew : ∀ g i k c n, Post (·.size ≤ n) (m.renew g i k c) fun _ K => K.size ≤ n
theorem Post.eachOne {k : ℕ} {f : Fin k → M ℓ W R α} (h : ∀ i n, Post (·.size ≤ n) (f i) fun _ K => K.size ≤ n + 1) (n : ℕ∞) :
    Post (·.size ≤ n) (Common.each (M := M ℓ W R) k f) fun _ K => K.size ≤ n + k := by
  induction k generalizing n with
  | zero => exact Post.pure fun _ h => h.trans le_self_add
  | succ k ih =>
    rw [each_succ]
    exact Post.bind (h 0 n) fun _ => Post.bind (ih (fun i => h i.succ) (n + 1)) fun _ => Post.pure fun _ h =>
      h.trans (le_of_eq (by push_cast; ring))
theorem Post.mapMOne {l : List ι} {f : ι → M ℓ W R α} (h : ∀ i n, Post (·.size ≤ n) (f i) fun _ K => K.size ≤ n + 1) (n : ℕ∞) :
    Post (·.size ≤ n) (l.mapM f) fun _ K => K.size ≤ n + l.length := by
  induction l generalizing n with
  | nil => exact Post.pure fun _ h => h.trans le_self_add
  | cons a l ih =>
    rw [List.mapM_cons]
    exact Post.bind (h a n) fun _ => Post.bind (ih (n + 1)) fun _ => Post.pure fun _ h =>
      h.trans (le_of_eq (by rw [List.length_cons]; push_cast; ring))
section Steps
variable {m : Sim ℓ W R} (hm : m.Thin) (C' : PieceSet (setting ℓ W)) (g : Group (setting ℓ W)) (a : Share (setting ℓ W)) (n : ℕ∞)
include hm
theorem offer_size : Post (·.size ≤ n) (offer m g a) fun _ K => K.size ≤ n :=
  Post.bind (hm.seeds _ _ n) fun _ => Post.bind (P' := fun _ K => K.size ≤ n) (fun _ h => h) fun _ =>
    Post.bind (Post.each fun _ => Post.bind (hm.close _ _ _ n) fun _ => Post.bind (hm.close _ _ _ n) fun _ => Post.pure fun _ h => h)
      fun _ => Post.bind (Post.look _ _ fun _ _ _ h => h) fun _ => Post.pure fun _ h => h
theorem commit_size (o salt S) : Post (·.size ≤ n) (commit m C' g a o salt S) fun _ K => K.size ≤ n := by
  refine Post.bind (Post.look _ _ fun _ _ _ h => h) fun _ => Post.bind (Post.each fun _ => Post.ask _ _) fun _ =>
    Post.bind (Post.up _) fun _ => Post.ite (fun _ => Post.bind (P' := fun _ K => K.size ≤ n) (fun _ h => h) fun _ => ?_)
      fun _ => Post.pure fun _ h => h
  exact Post.ite (fun _ => Post.bind (hm.close _ _ _ n) fun _ => Post.pure fun _ h => h)
    fun _ => Post.bind (Post.look _ _ fun _ _ _ h => h) fun _ => Post.pure fun _ h => h
theorem shows_size (k pick) : Post (·.size ≤ n) (shows m C' g a k pick) fun _ K => K.size ≤ n + 5 := by
  have e : ((List.finRange (ℓ.K + 4)).filter (· ∈ audited ℓ.K pick)).length = 4 := by
    exact (congrArg List.length (List.filter_congr fun j _ => by simp [audited])).trans (length_audited ℓ.K pick)
  have rest (sd : Seed) : Post (·.size ≤ n + 1) (do pure (sd, ← ((List.finRange _).filter (· ∈ audited ℓ.K pick)).mapM fun j : Index ℓ =>
      m.show (.ns g.gid a.i j) (k.o.no + 2 * j) ((k.o.cell j).1.1, xorPair (k.pair j) (k.mask j))) : M ℓ W R _)
      fun _ K => K.size ≤ n + 5 :=
    Post.bind (Post.mapMOne (fun _ => hm.show _ _ _) (n + 1)) fun _ => Post.pure fun _ h => h.trans (le_of_eq (by rw [e, add_assoc]; rfl))
  exact Post.ite (fun _ => Post.bind (hm.show _ _ _ n) rest) fun _ => Post.bind (Post.pure fun _ h => h.trans le_self_add) rest
theorem outcomes_size (k c fl r) : Post (·.size ≤ n) (outcomes m g a k c fl r) fun _ K => K.size ≤ n + ℓ.K := by
  refine Post.eachOne (fun j n => ?_) n
  dsimp only; split
  · exact Post.pure fun _ h => h.trans le_self_add
  · exact Post.pure fun _ h => h.trans le_self_add
  · exact Post.map (hm.show _ _ _ n)
  · exact Post.pure fun _ h => h.trans le_self_add
theorem step_size (room x) (s : Link ℓ W) : Post (·.size ≤ n) (step m C' g a room x s) fun r K =>
    K.size + r.1.2.1.owed ≤ n + s.owed + ((ℓ.K + 5) * r.1.2.2.countP (· matches .commit) : ℕ) := by
  have same {b : Bool} {y : Option x.Rep} {o} {l : List (Note (setting ℓ W))} : Post (·.size ≤ n) (pure ((y, { s with offer := o }, l), b) : M ℓ W R _) fun r K =>
      K.size + r.1.2.1.owed ≤ n + s.owed + ((ℓ.K + 5) * r.1.2.2.countP (· matches .commit) : ℕ) :=
    Post.pure fun _ h => (add_le_add h le_rfl).trans le_self_add
  have gone {b : Bool} {y : Option x.Rep} {l : List (Note (setting ℓ W))} (j : ℕ) (hj : j ≤ s.owed) :
      Post (·.size ≤ n + j) (pure ((y, ({ s with other := none } : Link ℓ W), l), b) : M ℓ W R _) fun r K =>
      K.size + (r.1.2.1.owed : ℕ∞) ≤ n + s.owed + ((ℓ.K + 5) * r.1.2.2.countP (· matches .commit) : ℕ) :=
    by exact Post.pure fun K h => (add_zero K.size).le.trans (h.trans ((add_le_add le_rfl (Nat.cast_le.2 hj)).trans le_self_add))
  have gone' {b : Bool} {y : Option x.Rep} {l} := (gone (b := b) (y := y) (l := l) 0 (Nat.zero_le _)).mono
    (P₀ := (·.size ≤ n)) (fun _ h => h.trans le_self_add) fun _ _ h => h
  obtain ⟨so, st⟩ := s
  cases x with
  | offer => exact Post.ite (fun _ => Post.bind (offer_size hm g a n) fun _ => same) fun _ => same
  | commit u salt S =>
    rcases so with _ | o
    · exact same
    refine Post.ite (fun _ => Post.bind (commit_size hm C' g a n o salt S) fun r => ?_) fun _ => same
    rcases r with _ | k
    · exact same
    · exact Post.bind (offer_size hm g a n) fun _ => Post.pure fun _ h => add_le_add (h.trans le_self_add) (by simp [Link.owed])
  | reveal u pick cms sealed ctx M' =>
    rcases st with _ | ⟨k, _ | c⟩ <;> [exact same; skip; exact same]
    refine Post.ite (fun _ => Post.ite (fun _ => Post.bind (Post.muOf _ _ _ fun _ _ _ h => h) fun mu =>
      Post.bind (Post.look _ _ fun _ _ _ h => h) fun ct => Post.ite (fun _ => Post.bind (Post.up _) fun sig => ?_)
        fun _ => gone') fun _ => gone') fun _ => same
    rcases sig with _ | sig
    · exact gone'
    refine Post.ite (fun _ => Post.bind (hm.renew _ _ _ _ n) fun r => ?_) fun _ =>
      Post.bind (P' := fun _ K => K.size ≤ n) (Post.pure fun _ h => h) fun r => ?_ <;>
      rcases r with _ | k'
    any_goals exact gone'
    all_goals
      refine Post.bind (shows_size hm C' g a n k' pick) fun _ => Post.pure fun _ h => (add_le_add h le_rfl).trans (le_of_eq ?_)
      simp [Link.owed]; ring
  | sign u sd sig =>
    rcases st with _ | ⟨k, _ | c⟩ <;> [exact same; exact same; skip]
    exact Post.ite (fun _ => Post.bind (Post.each fun _ => Post.ite (fun _ => Post.look _ _ fun _ _ _ h => h)
      fun _ => Post.pure fun _ h => h) fun o => Post.ite (fun _ => Post.bind (P' := fun _ K => K.size ≤ n) (fun _ h => h) fun _ =>
        Post.bind (Post.each fun _ => Post.ask _ _) fun _ => Post.bind (Post.up _) fun _ => Post.ite
          (fun _ => Post.bind (outcomes_size hm g a n _ _ _ _) fun _ => gone ℓ.K le_rfl) fun _ => gone') fun _ => gone') fun _ => same
theorem slim_answer (x) {s : State ℓ W} (h : s.Slim) : Leaves (·.2.Slim) (answer m C' x s) := by
  cases x with
  | s x => exact leaves_map _ fun _ => h
  | f y => exact leaves_map _ fun _ => h
  | tries => simp only [answer]; split <;> [exact leaves_map _ fun _ => h; exact h]
  | deal img => simp only [answer]; split <;> [exact leaves_map _ fun _ => h; exact h]
  | load i E k =>
    simp only [answer]; split <;> [skip; exact h]
    split_ifs <;> first
      | exact h
      | (refine leaves_bind (leaves_true _) fun _ _ => ?_
         show State.Slim (Prod.snd (ite _ _ _)); split <;> exact h)
  | name gid vs =>
    show State.Slim _; simp only; split <;> [skip; exact h]
    split <;> exact h
  | request i l free x =>
    simp only [answer]; split <;> [skip; exact h]
    refine leaves_fmap (leaves_mono (step_size hm C' _ _ _ _ x _ _ le_rfl) fun r mv L => ?_)
    have cc : commits { s with log := r.1.1.2.2.map (i, ·) ++ s.log } = r.1.1.2.2.countP (· matches .commit) + commits s := by
      simp only [commits, List.countP_append, List.countP_map]; rfl
    have old := h (insert (i, l) (L.erase (i, l)))
    rw [sum_insert (notMem_erase _ _)] at old
    have new : ∑ y ∈ L, (update s.links (i, l) r.1.1.2.1 y).owed ≤ r.1.1.2.1.owed + ∑ y ∈ L.erase (i, l), (s.links y).owed := by
      refine (sum_le_sum_of_subset (t := insert (i, l) (L.erase (i, l))) (subset_insert_iff.2 (by simp))).trans (le_of_eq ?_)
      rw [sum_insert (notMem_erase _ _), update_self]
      exact congrArg _ (sum_congr rfl fun y hy => by rw [update_of_ne (ne_of_mem_erase hy)])
    refine le_trans ?_ (le_of_eq (congrArg (fun k => (((ℓ.K + 5) * k : ℕ) : ℕ∞)) cc).symm)
    refine (add_le_add le_rfl (Nat.cast_le.2 new)).trans ?_
    rw [Nat.cast_add, ← add_assoc, Nat.mul_add, Nat.cast_add]
    refine (add_le_add mv le_rfl).trans ?_
    rw [add_right_comm, add_comm]; refine add_le_add le_rfl ?_
    rwa [Nat.cast_add, ← add_assoc] at old
end Steps

abbrev CallerProg (ℓ : Line) (W : World ℓ.n) := Prog (Tries.Call ℓ ⊕ Own ℓ W) (Common.Two (Tries.Call.Reply (ℓ := ℓ)) Own.Ans)
theorem caller_tame : (caller (ℓ := ℓ) (W := W)).Tame where
  seeds _ _ _ := leaves_map _ fun _ => rfl
  close _ _ _ _ := leaves_map _ fun _ => rfl
  «show» _ _ _ _ := leaves_map _ fun _ => rfl
  renew _ _ _ _ _ := by
    refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
      leaves_bind (leaves_true _) fun r _ => ?_
    cases r
    · exact ⟨rfl, fun _ h => nomatch h⟩
    · exact ⟨rfl, by rintro _ ⟨⟩; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
theorem caller_thin : (caller (ℓ := ℓ) (W := W)).Thin where
  seeds _ _ _ := Post.up _
  close _ _ _ _ := Post.up _
  «show» st _ v n K h := leaves_map _ fun x => by
    refine le_trans (Set.encard_le_encard (t := insert (st, x) {p | K.cells p ≠ none}) fun p hp => ?_)
      ((Set.encard_insert_le _ _).trans (add_le_add h le_rfl))
    by_cases e : p = (st, x)
    · exact .inl e
    · exact .inr (by simpa [update_of_ne e] using hp)
  renew _ _ _ _ _ _ h := by
    refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
      leaves_bind (leaves_true _) fun r _ => ?_
    cases r <;> exact h
theorem weigh_h (t : Cells ℓ W) (x : Pt ℓ W) (k : ℕ) :
    Weigh Tries.Call.isOra k (overlaid (base true) x { Kept.empty with cells := t } : CallerProg ℓ W _) 2 := by
  cases x <;> simp only [overlaid, split] <;> first
    | exact weigh_side _ one_le_two
    | (rcases t _ with _ | v <;> first | trivial | exact weigh_side _ one_le_two | exact ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩)
theorem calls_h {c : Tries.Call ℓ ⊕ Own ℓ W → Bool} {a : ℕ} (ha : ∀ z, (c (.inr z)).toNat ≤ a) (x : Pt ℓ W) (K : Kept ℓ W) :
    Law.Calls c (overlaid (base true) x K : CallerProg ℓ W _) (a + a) := by
  have one (z) : Law.Calls c (own z : CallerProg ℓ W _) (a + a) := calls_call _ ((ha z).trans (Nat.le_add_right _ _))
  cases x <;> simp only [overlaid, split] <;> first
    | exact one _
    | (rcases K.cells _ with _ | v <;> first
        | trivial | exact one _ | exact calls_add (calls_call _ (ha _)) fun _ => calls_add (m := 0) (calls_call _ (ha _)) fun _ => trivial)
theorem caller_costs {c : Tries.Call ℓ ⊕ Own ℓ W → Bool} {a b e : ℕ} (ha : ∀ z, (c (.inr z)).toNat ≤ a)
    (hb : ∀ y, (c (.inl (.f y))).toNat ≤ b) (he : ∀ x : Tries.Call ℓ, ¬ x.isOra → (c (.inl x)).toNat ≤ e) :
    (caller (ℓ := ℓ) (W := W)).Priced c (a + a) b 0 0 e (ℓ.n * a + e) where
  h := calls_h ha
  f y := calls_call _ (hb y)
  seeds _ _ := Cost.up (calls_sample _)
  coins _ _ := calls_sample _
  close _ _ _ := Cost.up (calls_sample _)
  «show» _ _ _ _ := Law.calls_map.2 (calls_sample _)
  sign _ _ _ _ := trivial
  tries := Law.calls_map.2 (calls_call _ (he _ (by simp [Tries.Call.isOra])))
  deal _ _ _ := Law.calls_map.2 (calls_call _ (he _ (by simp [Tries.Call.isOra])))
  check _ _ _ := calls_call _ (he _ (by simp [Tries.Call.isOra]))
  renew _ _ _ _ _ := calls_add (calls_each fun _ => calls_ite (calls_call _ (ha _)) trivial) fun _ =>
    calls_le (n := 0) (calls_sample _) (fun _ => calls_add (m := 0) (calls_call _ (he _ (by simp [Tries.Call.isOra]))) fun _ => trivial)
      (Nat.zero_add _).le
  results _ _ _ _ _ _ := Law.calls_map.2 (calls_call _ ((he _ (by simp [Tries.Call.isOra])).trans (le_max_left _ _)))
theorem triesShape : TriesShape := by
  intro ℓ W C'
  have steps {c a b e w} (h : (caller (ℓ := ℓ) (W := W)).Priced c (a + a) b 0 0 e (ℓ.n * a + e))
      (h1 : (ℓ.K + 8) * (a + a) ≤ w) (h2 : 2 * b + (a + a) + 0 + (ℓ.n * a + e) ≤ w)
      (h3 : ℓ.n * (a + a) + ℓ.K * (a + a) + max e (ℓ.K * (16 * b)) ≤ w) (h4 : 2 ^ ℓ.n * e ≤ w) :
      (toTries C').Steps isOra c (fun s => s.Owns ∧ s.Slim) w :=
    ⟨fun _ => spends_of (Law.calls_map.2 (calls_sample _)) (leaves_map _ fun _ => ⟨owns_start .., fun L => by
        simp [State.start, Kept.size, Kept.empty, Link.owed]⟩),
      fun x s hx hs => spends_of (h.answer C' x hx s (by rw [Nat.add_mul] at h1 ⊢; omega) h2 h3 h4)
        (leaves_and (owns_answer caller_tame C' x hs.1) (slim_answer caller_thin C' x hs.2)), fun _ _ _ => trivial⟩
  refine ⟨⟨fun s x hx => ?_, fun t x k hx => ?_⟩, fun s => s.Owns ∧ s.Slim, fun s hs => ?_, ?_, ?_, ?_⟩
  · cases x <;> first | rfl | exact absurd hx (by simp [Dealt.Call.isOra])
  · cases x <;> first
      | exact weigh_mono (weigh_h ..) (le_max_right _ _) | exact weigh_below rfl (le_max_left _ _)
      | exact absurd hx (by simp [Dealt.Call.isOra])
  · exact le_self_add.trans ((hs.2 ∅).trans (Nat.cast_le.2 (Nat.mul_le_mul_left _ hs.1.commits)))
  · exact steps (a := 1) (b := 1) (e := 0) (caller_costs (fun _ => le_rfl) (fun _ => le_rfl) fun x hx => (congrArg Bool.toNat (Bool.eq_false_iff.2 hx)).le)
      (by unfold work; omega) (by unfold work; omega) (by unfold work; omega) (by simp)
  · exact steps (a := 1) (b := 1) (e := 0) (caller_costs (fun _ => zero_le_one) (fun _ => le_rfl) fun x hx => (congrArg Bool.toNat (Bool.eq_false_iff.2 hx)).le)
      (by unfold work; omega) (by unfold work; omega) (by unfold work; omega) (by simp)
  · have : 1 ≤ 2 ^ ℓ.n := Nat.one_le_two_pow
    exact steps (a := 0) (b := 0) (e := 1) (caller_costs (fun _ => le_rfl) (fun _ => le_rfl) fun x _ => Bool.toNat_le _)
      (by simp) (by simpa) (by simpa) (by simp)
end Rime.Sess
