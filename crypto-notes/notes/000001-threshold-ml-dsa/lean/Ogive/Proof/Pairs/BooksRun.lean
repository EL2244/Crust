import Ogive.Proof.Pairs.BooksPair
import Ogive.Proof.Pairs.BooksSum
import Ogive.Proof.Pairs.BooksSumPeak
/-! # Books for two pairs: one call of the box, and the making of handles -/
noncomputable section
namespace Ogive.Pairs.Sym.Ledger
open Classical Finset Function Common
open Ogive.Pairs.Front (InB)
open scoped ENNReal
variable {slots : Bool} {Γ : Setting} {ℓ : Trace slots Γ} {A : Mat} {s : Pair} {G : (terms slots Γ A s).Table} {τ : (terms slots Γ A s).State}

/-- The state of the box fits the trace. -/
structure Link (G : (terms slots Γ A s).Table) (ℓ : Trace slots Γ) (τ : (terms slots Γ A s).State) : Prop where
  sound : Sound ℓ
  proper : ∀ h ∈ τ.made, Proper ℓ G.pub h
  shut : ∀ h ∈ τ.shut, ¬ Hd.Open h ∧ Hidden ℓ h
  allowed : ∀ φ ∈ τ.facts, Allowed ℓ A s G.pub φ
  told : ∀ h ∈ τ.made, Told slots Γ A s G.pub τ.facts h
  toks : ∀ pid a K i, Hd.tok pid a K i ∈ τ.made → Told slots Γ A s G.pub τ.facts (.tag pid a K i)
  askable : ∀ z ∈ τ.asked, Askable z
theorem Link.ctx (h : Link G ℓ τ) : Ctx ℓ A s G.pub τ.facts := ⟨h.sound, h.allowed⟩
/-- What holds on all states. -/
structure Kept (G : (terms slots Γ A s).Table) (τ : (terms slots Γ A s).State) : Prop where
  calm : τ.Calm false G
  paid : τ.Paid (tariff A s)
  le : τ.charge ≤ owed (τ.count + τ.tried.length)
def Mid (G : (terms slots Γ A s).Table) (ℓ : Trace slots Γ) (τ : (terms slots Γ A s).State) : Prop := Kept G τ ∧ (¬ τ.hit → Link G ℓ τ)
theorem owed_mono {m n : ℕ} (h : m ≤ n) : owed m ≤ owed n := by unfold owed; gcongr
theorem owed_ne_top (m : ℕ) : owed m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (owed_le m 0)
theorem Kept.sound (k : Kept G τ) (n : ¬ τ.hit) : τ.Sound false G := k.calm fun r => r.elim n fun e => owed_ne_top _ (top_le_iff.1 (e ▸ k.le))
theorem Kept.next (k : Kept G τ) {y} (f : ¬ τ.hit → (tariff A s).Fair τ y ∧ Sound ℓ ∧ ∀ h ∈ (Terms.step false G y τ).2.made, Proper ℓ G.pub h) :
    Kept G (Terms.step false G y τ).2 := by
  have p := k.paid.next (Terms.val false G) (fun n => (f n).1) (Terms.step false G y τ).1
  refine ⟨k.calm.next y, p, ?_⟩
  by_cases n : τ.hit
  · refine ((Terms.State.Stop.next (.inl n) _ y _).2.trans_le k.le).trans (owed_mono ?_)
    have a := (τ.asked_suffix (Terms.val false G) y (Terms.step false G y τ).1).length_le
    have b := (τ.made_suffix (Terms.val false G) y (Terms.step false G y τ).1).length_le
    have c := τ.noted_next (Terms.val false G) y (Terms.step false G y τ).1
    have d := τ.tried_next (Terms.val false G) y (Terms.step false G y τ).1
    simp only [Terms.State.count, Terms.step] at *; omega
  · exact p.le.trans (totals G.pub ℓ _ (f n).2.1 p.tidy (f n).2.2)
theorem Mid.next (m : Mid G ℓ τ) {y} (f : ¬ τ.hit → Link G ℓ τ → (tariff A s).Fair τ y ∧ Link G ℓ (Terms.step false G y τ).2) :
    Mid G ℓ (Terms.step false G y τ).2 :=
  ⟨m.1.next (ℓ := ℓ) fun n => have := f n (m.2 n); ⟨this.1, this.2.sound, this.2.proper⟩,
    fun n => have n' : ¬ τ.hit := fun k => n (.inl k); (f n' (m.2 n')).2⟩
theorem told_mono {f f' : List (terms slots Γ A s).Fact} (e : ∀ φ ∈ f, φ ∈ f') {h} (t : Told slots Γ A s G.pub f h) : Told slots Γ A s G.pub f' h := by
  cases h <;> first | trivial | exact e _ t
theorem open_not_own {h : Hd slots Γ} (o : h.Open) : ¬ h.own := by cases h <;> first | exact o.elim | simp [Hd.own]
theorem val_tok (pid a K i) : Terms.val false G (Hd.tok pid a K i) = G.pub (onH (.token pid a K i)) :=
  Terms.val_kept (𝒯 := terms slots Γ A s) G (h := Hd.tok pid a K i) (by simp [terms, Hd.own])

/-- The call that makes one handle. -/
def callOf (h : Hd slots Γ) : (terms slots Γ A s).Call := if h.Open then .bind h else .make h
theorem call_cases (h : Hd slots Γ) : h.Open ∧ callOf (A := A) (s := s) h = .bind h ∨ ¬ h.Open ∧ callOf (A := A) (s := s) h = .make h := by
  by_cases o : h.Open
  exacts [.inl ⟨o, if_pos o⟩, .inr ⟨o, if_neg o⟩]
theorem Mid.one (m : Mid G ℓ τ) {h : Hd slots Γ} (f : ¬ τ.hit → Proper ℓ G.pub h ∧ (h ∉ τ.made → Hidden ℓ h) ∧ ∀ d ∈ h.needs, d ∈ τ.made) :
    Mid G ℓ (Terms.step false G (callOf h) τ).2 := by
  refine m.next fun n k => ?_
  obtain ⟨pr, hid, nd⟩ := f n
  by_cases old : h ∈ τ.made
  · rcases call_cases (A := A) (s := s) h with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    · exact ⟨fun r => (r old).elim, (congrArg (Link G ℓ) (Terms.State.next_bind_old (Terms.val false G) () old)).mpr k⟩
    · exact ⟨fun r => (r old).elim, (congrArg (Link G ℓ) (Terms.State.next_make_old (Terms.val false G) () old)).mpr k⟩
  have tl : Told slots Γ A s G.pub τ.facts h := by
    cases h <;> first | trivial | exact k.toks _ _ _ _ (nd _ (List.mem_singleton_self _))
  have ne h' (r : h' ∈ τ.made) : h ≠ h' := fun e => old (e ▸ r)
  rcases call_cases (A := A) (s := s) h with ⟨o, e⟩ | ⟨o, e⟩ <;> rw [e]
  · refine ⟨fun _ => ⟨open_not_own o, nd, fun h' r u => pricePair _ _ _ k.ctx h h' (ne h' r) pr (k.proper h' r)
      (.inr (u.elim (fun u => (k.shut h' u).1) fun u o => open_not_own o u)) tl (k.told h' r), peaks.2 h⟩, ?_⟩
    have e₁ : (Terms.step false G (.bind h) τ).2.made = h :: τ.made := (Terms.State.made_bind ..).trans (if_neg old)
    have e₂ : (Terms.step false G (.bind h) τ).2.shut = τ.shut := Terms.State.shut_bind ..
    have e₃ : (Terms.step false G (.bind h) τ).2.facts = .has h _ :: .at h _ :: τ.facts := (Terms.State.facts_bind ..).trans (if_neg old)
    have e₄ : (Terms.step false G (.bind h) τ).2.asked = τ.asked := Terms.State.asked_bind ..
    have sub : ∀ φ ∈ τ.facts, φ ∈ (Terms.step false G (.bind h) τ).2.facts := τ.facts_subset _ _ _
    refine ⟨k.sound, e₁ ▸ List.forall_mem_cons.2 ⟨pr, k.proper⟩, e₂ ▸ k.shut,
      e₃ ▸ List.forall_mem_cons.2 ⟨.inl o, List.forall_mem_cons.2 ⟨⟨pr, .inl o⟩, k.allowed⟩⟩,
      fun d r => (List.mem_cons.1 (e₁ ▸ r)).elim (fun e : d = h => e ▸ told_mono sub tl) fun r => told_mono sub (k.told d r), fun pid a K i r => ?_, e₄ ▸ k.askable⟩
    rcases List.mem_cons.1 (e₁ ▸ r) with r | r
    · subst r; rw [e₃, val_tok]; exact List.mem_cons_self ..
    · exact told_mono sub (k.toks _ _ _ _ r)
  · refine ⟨fun _ => ⟨nd, fun z r => priceAsk _ _ _ k.ctx h z pr o (hid old) (k.askable z r),
      fun h' r => pricePair _ _ _ k.ctx h h' (ne h' r) pr (k.proper h' r) (.inl o) tl (k.told h' r), peaks.2 h⟩, ?_⟩
    have e₁ : (Terms.step false G (.make h) τ).2.made = h :: τ.made := (Terms.State.made_make ..).trans (if_neg old)
    have e₂ : (Terms.step false G (.make h) τ).2.shut = h :: τ.shut := (Terms.State.shut_make ..).trans (if_neg old)
    have e₃ : (Terms.step false G (.make h) τ).2.facts = τ.facts := Terms.State.facts_make ..
    have e₄ : (Terms.step false G (.make h) τ).2.asked = τ.asked := Terms.State.asked_make ..
    refine ⟨k.sound, e₁ ▸ List.forall_mem_cons.2 ⟨pr, k.proper⟩, e₂ ▸ List.forall_mem_cons.2 ⟨⟨o, hid old⟩, k.shut⟩, e₃ ▸ k.allowed,
      fun d r => e₃ ▸ (List.mem_cons.1 (e₁ ▸ r)).elim (fun e : d = h => e ▸ tl) (k.told d), fun pid a K i r => ?_, e₄ ▸ k.askable⟩
    rcases List.mem_cons.1 (e₁ ▸ r) with r | r
    · subst r; exact (o trivial).elim
    · exact e₃ ▸ k.toks _ _ _ _ r
/-- Each handle of the list needs only what meets P or stands before it. -/
def Ready (P : Hd slots Γ → Prop) : List (Hd slots Γ) → Prop | [] => True | h :: l => (∀ d ∈ h.needs, P d) ∧ Ready (fun d => d = h ∨ P d) l
theorem Ready.mono {P P' : Hd slots Γ → Prop} {l} (r : Ready P l) (e : ∀ d, P d → P' d) : Ready P' l := by
  induction l generalizing P P' with
  | nil => trivial
  | cons h l ih => exact ⟨fun d m => e d (r.1 d m), ih r.2 fun d => Or.imp_right (e d)⟩
theorem Ready.append {P : Hd slots Γ → Prop} {l l'} (r : Ready P l) (r' : Ready P l') : Ready P (l ++ l') := by
  induction l generalizing P with
  | nil => exact r'
  | cons h l ih => exact ⟨r.1, ih r.2 (r'.mono fun _ => .inr)⟩
def makes (G : (terms slots Γ A s).Table) (l : List (Hd slots Γ)) (τ : (terms slots Γ A s).State) : (terms slots Γ A s).State :=
  l.foldl (fun τ h => (Terms.step false G (callOf h) τ).2) τ
theorem runs_use (l : List (Hd slots Γ)) : Terms.runs false G (use A s l) τ = ((), makes G (l.flatMap fun h => h.before ++ [h]) τ) := by
  unfold use; generalize (l.flatMap fun h => h.before ++ [h]) = L
  induction L generalizing τ with
  | nil => rfl
  | cons h L ih =>
    have e : (Terms.runs false G (if h.Open then Common.call (Terms.Call.bind (𝒯 := terms slots Γ A s) h) else
        Common.call (Terms.Call.make (𝒯 := terms slots Γ A s) h) : Boxed slots Γ A s Unit) τ).2 = (Terms.step false G (callOf h) τ).2 := by
      rcases call_cases (A := A) (s := s) h with ⟨o, e⟩ | ⟨o, e⟩ <;> rw [e]
      · rw [if_pos o]; exact congrArg Prod.snd (Terms.runs_call ..)
      · rw [if_neg o]; exact congrArg Prod.snd (Terms.runs_call ..)
    exact (Terms.runs_bind G _ _).trans (ih.trans (congrArg (fun t => ((), makes G L t)) e))
def madeOf (τ : (terms slots Γ A s).State) : List (Hd slots Γ) := τ.made
def shutOf (τ : (terms slots Γ A s).State) : List (Hd slots Γ) := τ.shut
/-- What making handles changes. -/
structure Grown (l : List (Hd slots Γ)) (τ τ' : (terms slots Γ A s).State) : Prop where
  made : ∀ h, h ∈ madeOf τ' ↔ h ∈ madeOf τ ∨ h ∈ l
  shut : ∀ h, h ∈ shutOf τ' ↔ h ∈ shutOf τ ∨ h ∈ l ∧ h ∉ madeOf τ ∧ ¬ h.Open
  asked : τ'.asked = τ.asked
  noted : τ'.noted = τ.noted
  hit : τ.hit → τ'.hit
theorem grown_one (h : Hd slots Γ) : Grown [h] τ (Terms.step false G (callOf h) τ).2 := by
  rcases call_cases (A := A) (s := s) h with ⟨o, e⟩ | ⟨o, e⟩ <;> rw [e] <;> by_cases m : h ∈ madeOf τ
  · have e₁ : madeOf (Terms.step false G (.bind h) τ).2 = madeOf τ := (Terms.State.made_bind ..).trans (if_pos m)
    have e₂ : shutOf (Terms.step false G (.bind h) τ).2 = shutOf τ := Terms.State.shut_bind ..
    exact ⟨fun d => by rw [e₁]; grind, fun d => by rw [e₂]; grind, Terms.State.asked_bind .., Terms.State.noted_bind .., .inl⟩
  · have e₁ : madeOf (Terms.step false G (.bind h) τ).2 = h :: madeOf τ := (Terms.State.made_bind ..).trans (if_neg m)
    have e₂ : shutOf (Terms.step false G (.bind h) τ).2 = shutOf τ := Terms.State.shut_bind ..
    exact ⟨fun d => by rw [e₁]; grind, fun d => by rw [e₂]; grind, Terms.State.asked_bind .., Terms.State.noted_bind .., .inl⟩
  · have e₁ : madeOf (Terms.step false G (.make h) τ).2 = madeOf τ := (Terms.State.made_make ..).trans (if_pos m)
    have e₂ : shutOf (Terms.step false G (.make h) τ).2 = shutOf τ := (Terms.State.shut_make ..).trans (if_pos m)
    exact ⟨fun d => by rw [e₁]; grind, fun d => by rw [e₂]; grind, Terms.State.asked_make .., Terms.State.noted_make .., .inl⟩
  · have e₁ : madeOf (Terms.step false G (.make h) τ).2 = h :: madeOf τ := (Terms.State.made_make ..).trans (if_neg m)
    have e₂ : shutOf (Terms.step false G (.make h) τ).2 = h :: shutOf τ := (Terms.State.shut_make ..).trans (if_neg m)
    exact ⟨fun d => by rw [e₁]; grind, fun d => by rw [e₂]; grind, Terms.State.asked_make .., Terms.State.noted_make .., .inl⟩
theorem grown_makes (l : List (Hd slots Γ)) : Grown l τ (makes G l τ) := by
  induction l generalizing τ with
  | nil => exact ⟨by simp [makes], by simp [makes], rfl, rfl, id⟩
  | cons h l ih =>
    have a := grown_one (G := G) (τ := τ) h
    have b := ih (τ := (Terms.step false G (callOf h) τ).2)
    refine ⟨fun d => (b.made d).trans ?_, fun d => (b.shut d).trans ?_, b.asked.trans a.asked, b.noted.trans a.noted, fun k => b.hit (a.hit k)⟩
    · rw [a.made]; simp [or_assoc]
    · rw [a.shut, a.made]; simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
theorem Mid.makes (m : Mid G ℓ τ) {l : List (Hd slots Γ)}
    (f : ¬ τ.hit → (∀ h ∈ l, Proper ℓ G.pub h ∧ (h ∉ τ.made → Hidden ℓ h)) ∧ Ready (· ∈ τ.made) l) : Mid G ℓ (makes G l τ) := by
  induction l generalizing τ with
  | nil => exact m
  | cons h l ih =>
    have a := grown_one (G := G) (τ := τ) h
    refine ih (m.one fun n => ⟨((f n).1 h (List.mem_cons_self ..)).1, ((f n).1 h (List.mem_cons_self ..)).2, (f n).2.1⟩) fun n => ?_
    obtain ⟨p, r⟩ := f fun k => n (a.hit k)
    exact ⟨fun d e => ⟨(p d (List.mem_cons_of_mem _ e)).1, fun u => (p d (List.mem_cons_of_mem _ e)).2 fun w => u ((a.made d).2 (.inl w))⟩,
      r.2.mono fun d e => (a.made d).2 (e.symm.imp_right List.mem_singleton.2)⟩

/-! ## What stands before a handle -/
theorem before_early {h d : Hd slots Γ} (m : d ∈ h.before) : ¬ d.late := by
  rcases h with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _ | ⟨_, _ | _, _⟩⟩ | _ | _ | _ <;>
    simp only [Hd.before, Hd.linked, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at m <;>
    (try rcases m with (rfl | rfl | rfl | rfl | rfl) | rfl | rfl) <;> (try rcases m with rfl | rfl | rfl | rfl | rfl) <;> exact id
theorem hidden_early {d : Hd slots Γ} (n : ¬ d.late) : Hidden ℓ d := by cases d <;> first | trivial | exact (n trivial).elim
theorem proper_linked {g : Table slots Γ} (sd : Sound ℓ) {pid S} {x : Under} (m : .mark (.home x.digest pid S) ∈ ℓ) : ∀ d ∈ Hd.linked pid S x, Proper ℓ g d := by
  have st := home_seat sd m
  simp only [Hd.linked, List.forall_mem_cons]
  exact ⟨group_inB (seated sd st), st, ⟨groupOf_inA 0, m, .inl rfl⟩, st, ⟨groupOf_inA 1, m, .inl rfl⟩, nofun⟩
theorem proper_before {g : Table slots Γ} (sd : Sound ℓ) {h : Hd slots Γ} (p : Proper ℓ g h) : ∀ d ∈ h.before, Proper ℓ g d := by
  rcases h with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _ | ⟨_, _ | _, _⟩⟩ | _ | _ | _ <;>
    simp only [Hd.before, List.forall_mem_append, List.forall_mem_cons] <;> try exact fun _ m => (List.not_mem_nil m).elim
  · exact ⟨trivial, nofun⟩
  · exact ⟨group_inB (seated sd p), nofun⟩
  · exact ⟨group_inB (seated sd (home_seat sd p.2.1)), home_seat sd p.2.1, nofun⟩
  · exact ⟨trivial, ⟨(inB_iff (seated sd p.2.1) _).2 p.1, p.2.2⟩, nofun⟩
  · exact ⟨proper_linked sd p.1, home_seat sd p.1, home_seat sd p.1, nofun⟩
  · exact ⟨proper_linked sd p.1, home_seat sd p.1, home_seat sd p.1, nofun⟩
  · exact proper_linked sd p.1
  · exact proper_linked sd p.1
  · exact proper_linked sd p.1
  · exact ⟨proper_linked sd p.1, p, nofun⟩
theorem ready_before {g : Table slots Γ} {P : Hd slots Γ → Prop} (e : ∀ d, .make d ∈ ℓ → P d) {h : Hd slots Γ} (p : Proper ℓ g h) : Ready P (h.before ++ [h]) := by
  rcases h with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _ | ⟨_, _ | _, _⟩⟩ | ⟨_, _, _, _ | _, _⟩ | _ | ⟨_, _, _, _ | _, _⟩ <;>
    simp [Ready, Hd.before, Hd.linked, Hd.needs, Hd.pieces, Hd.starts, Hd.keys, Hd.prior] <;> first | exact e _ p.2.2 | exact e _ p.2
/-- All that is made for a list of handles. -/
abbrev spread (l : List (Hd slots Γ)) : List (Hd slots Γ) := l.flatMap fun h => h.before ++ [h]
theorem mem_spread {l : List (Hd slots Γ)} {h} (m : h ∈ l) : h ∈ spread l := List.mem_flatMap.2 ⟨h, m, by simp⟩
theorem late_spread {l : List (Hd slots Γ)} {h} (m : h ∈ spread l) (t : h.late) : h ∈ l := by
  obtain ⟨d, r, m⟩ := List.mem_flatMap.1 m
  exact (List.mem_append.1 m).elim (fun m => (before_early m t).elim) fun m => List.mem_singleton.1 m ▸ r
theorem Mid.use (m : Mid G ℓ τ) {ℓ₀ : Trace slots Γ} (sub : ∀ z ∈ ℓ₀, z ∈ ℓ) {l : List (Hd slots Γ)} (f : ¬ τ.hit → (∀ d, .make d ∈ ℓ₀ → d ∈ τ.made) ∧
    ∀ h ∈ l, Proper ℓ₀ G.pub h ∧ (h ∉ τ.made → Hidden ℓ h)) : Mid G ℓ (Ledger.makes G (spread l) τ) := by
  refine m.makes fun n => ?_
  obtain ⟨e, p⟩ := f n
  refine ⟨fun h r => ?_, ?_⟩
  · obtain ⟨d, r, u⟩ := List.mem_flatMap.1 r
    rcases List.mem_append.1 u with u | u
    · exact ⟨proper_before (m.2 n).sound (proper_mono sub (p d r).1) h u, fun _ => hidden_early (before_early u)⟩
    · obtain rfl := List.mem_singleton.1 u; exact ⟨proper_mono sub (p h r).1, (p h r).2⟩
  · clear f
    induction l with
    | nil => trivial
    | cons h l ih => exact (ready_before e (p h (List.mem_cons_self ..)).1).append (ih fun d r => p d (List.mem_cons_of_mem _ r))
end Ogive.Pairs.Sym.Ledger
