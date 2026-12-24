-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.GameLMore`.
import MoulinHelped.Adaptive.Counted.Proof.Code.GameLLate
open Cost MoulinMajority
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {β π : ℕ} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n : ℕ}

theorem recAt_made (G : Setup) : Made (2 ^ 8) fun c => ∀ E b (l : List (Party G × KeyInfo × Vals)) (i : ℕ) wl wi,
    recorded l wl → sized b i wi → l.length < 2 ^ 300 → Ev E (pair wl wi) l[i]? (maybe stored) c (2 ^ 12 + 4 * b) :=
  ⟨_, fun E b l i wl wi ⟨h₀, h₁, _⟩ hi lt => by
    have f₁ : Ev E (pair wl wi) () (same wl) .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    have f₂ : Ev E (pair wl wi) l.length cnt _ _ := part 0 (h₀ ▸ cnt_of lt) f₁
    have f₃ := ev_snd (E := E) (v := wl) hi
    exact ((ev (i < l.length)).branch (fun _ => test_zero) (fun e => (table.get (f := fun i : ℕ => l.reverse[i]?) (part 1 h₁ f₁)
      (x := l.length - 1 - i) (b := 301) Ev.want).as fun _ p => by
        rwa [List.getElem?_reverse (by omega), show l.length - 1 - (l.length - 1 - i) = i by omega] at p)
      fun e => evNone.as fun _ p => by rwa [List.getElem?_eq_none (by omega)]).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem recPush_made (G : Setup) : Made (2 ^ 8) fun c => ∀ E (l : List (Party G × KeyInfo × Vals)) x wl wx,
    recorded l wl → stored x wx → l.length < 2 ^ 300 → Ev E (pair wl wx) (x :: l) recorded c (2 ^ 18) :=
  ⟨_, fun E l x wl wx ⟨h₀, h₁, h₂, h₃, h₄⟩ hx lt => by
    have f₁ : Ev E (pair wl wx) () (same wl) .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    have f₂ : Ev E (pair wl wx) l.length cnt _ _ := part 0 (h₀ ▸ cnt_of lt) f₁
    have f₃ := ev_snd (E := E) (v := wl) hx
    have f₄ : Ev E (pair wl wx) x.2 (_root_.Cost.both record vals) _ _ := inferInstance
    have f₅ : Ev E (pair wl wx) x.2.1 record _ _ := inferInstance
    have f₆ := codePair (h := ev (v := pair wl wx) (E := E) x.1) (h' := f₅.as fun _ p => p.1)
    refine (ev_five (x₁ := l.length + 1) (inferInstance : Ev E _ _ (sized _) _ _)
      (table.put (f' := fun i : ℕ => (x :: l).reverse[i]?) (part 1 h₁ f₁) f₂ f₃.some (by simp) fun z g => by
        rw [List.reverse_cons, push_else (by simpa using g)])
      (table.put (f' := shareAt (x :: l)) (x := (x.1, x.2.1)) (part 2 h₂ f₁) f₆ (ev x.2.2).some (by simp [shareAt]) fun z g => by
          rw [shareAt, List.find?_cons_of_neg (fun e => g (by obtain ⟨e, e'⟩ := of_decide_eq_true e; exact Prod.ext e.symm e'.symm))]; rfl)
      (f₆.two (part (r := same (place 3 wl)) (x := ()) 3 rfl f₁))
      (table.push (f' := fun j => (x :: l).filter (·.1 = j)) (part 4 h₄ f₁) (ev x.1) f₃ (by simp) fun z g => by simp [g.symm])
      fun _ _ _ _ _ g₀ g₁ g₂ ⟨_, _, e, g₃, g₃'⟩ g₄ => ⟨g₀.1.trans (by simp [code]), g₁, g₂, ?_, g₄⟩).le (by omega)
    subst e; obtain rfl : _ = place 3 wl := g₃'
    exact ⟨show pair _ _ = _ by rw [g₃.1, h₃.1]; rfl, show Val.size (pair _ _) ≤ _ by
      have := g₃.2; have := h₃.2; simp only [Val.size, List.length_cons]; omega⟩, Sized.out.trans (by decide +kernel)⟩
theorem share_eq (s : State G) (t : Task G) (j : Party G) :
    s.share t j = (keyOf t).elim (some 0) fun key => if j ∈ t.parties then shareAt s.stored (j, key) else some 0 := by
  cases t <;> simp [State.share, keyOf, shareAt]
theorem recShare_made (k : Kit G) : Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] [Bad] n (s : State G) t (j : Party G) ws wt,
    state β n s ws → task t wt → Ev E (tuple [ws, wt, code j]) (s.share t j) (maybe vals) c (2 ^ 24 + 2 ^ 4 * π) :=
  ⟨_, fun E β π _ _ n s t j ws wt hs ht => by
    have : Has (state β n) s ws := ⟨hs⟩; have : Has task t wt := ⟨ht⟩; have : Has seat j (code j) := ⟨⟨rfl, seat_size j⟩⟩
    rw [share_eq, tuple3]
    exact (Ev.caseOption (fun o : Option KeyInfo => o.elim (some 0) fun key => if j ∈ t.parties then shareAt s.stored (j, key) else some 0)
      (ev (keyOf t)) ev_vals0.some fun z => (ev (j ∈ t.parties)).branch (fun _ => test_zero)
        (fun e => (table.get (f := shareAt s.stored) ((ev s.stored).place 2 fun _ u => u.2.2.1)
          (codePair (h := ev j) (h' := ev_snd z.ok.1))).as fun _ p => by simp only [Option.elim, if_pos e]; exact p)
        fun e => ev_vals0.some.as fun _ p => by simp only [Option.elim, if_neg e]; exact p).le (by omega),
  Sized.out.trans (by decide +kernel)⟩

theorem earlySet_made (G : Setup) : Made (2 ^ 8) fun c => ∀ E β (l : List (PrepRun G)) (i : ℕ) a wl wi wa,
    earlies β l wl → cnt i wi → earlyRun β a wa → (∃ a₀ ∈ l[i]?, a.party = a₀.party) →
    Ev E (tuple [wl, wi, wa]) (l.set i a) (earlies β) c (2 ^ 12) :=
  ⟨_, fun E β l i a wl wi wa ⟨h₀, h₁, h₂⟩ hi ha ⟨a₀, e₀, e₁⟩ => by
    have f₁ : Ev E (tuple [wl, wi, wa]) () (same wl) .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    have f₂ : Ev E (tuple [wl, wi, wa]) i cnt (placeCode 1) 3 := ⟨_, _, run_place 1 _, hi, le_rfl⟩
    have f₃ : Ev E (tuple [wl, wi, wa]) a (earlyRun β) (placeCode 2) 5 := ⟨_, _, run_place 2 _, ha, le_rfl⟩
    refine (use3 (g := .id) (n := 1) (part (r := fun _ u => u = num l.length) (x := ()) 0 h₀ f₁)
      (table.put (f' := fun c : ℕ => (l.set i a)[c]?) (part 1 h₁ f₁) f₂ f₃.some (by simp [(List.getElem?_eq_some_iff.1 e₀).1]) fun z g => by
        rw [List.getElem?_set_ne g.symm]) (part 2 h₂ f₁)
      fun _ _ _ g₀ g₁ g₂ => ev_id ⟨g₀.trans (by simp), g₁, indexed.congr (·.party) (map_set_same _ e₀ e₁) g₂⟩).le (by omega),
  Sized.out.trans (by decide +kernel)⟩
theorem earlyPush_made (G : Setup) : Made (2 ^ 8) fun c => ∀ E β (l : List (PrepRun G)) a wl wa,
    earlies β l wl → earlyRun β a wa → l.length < 2 ^ 300 → Ev E (pair wl wa) (l ++ [a]) (earlies β) c (2 ^ 12) :=
  ⟨_, fun E β l a wl wa ⟨h₀, h₁, h₂⟩ ha lt => by
    have f₁ : Ev E (pair wl wa) () (same wl) .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    have f₂ : Ev E (pair wl wa) l.length cnt _ _ := part 0 (h₀ ▸ cnt_of lt) f₁
    have : Has (earlyRun β) a wa := ⟨ha⟩
    refine (use3 (g := .id) (n := 1) (x := l.length + 1) (inferInstance : Ev E _ _ (sized _) _ _)
      (table.put (f' := fun c : ℕ => (l ++ [a])[c]?) (part 1 h₁ f₁) f₂ (ev_snd ha).some (by simp) fun z g => push_else g)
      (indexed.push (·.party) (part 2 h₂ f₁) (ev a.party) f₂)
      fun _ _ _ g₀ g₁ g₂ => ev_id ⟨g₀.1.trans (by simp [code]), g₁, g₂⟩).le (by omega), Sized.out.trans (by decide +kernel)⟩

theorem spine_inj : ∀ {l l' : List Val}, spine l = spine l' → l = l'
  | [], [], _ => rfl | [], _ :: _, h => Val.noConfusion h | _ :: _, [], h => Val.noConfusion h
  | _ :: _, _ :: _, h => by rw [(Val.pair.inj h).1, spine_inj (Val.pair.inj h).2]
theorem rkey_one {I I' : SessionId G} (h : Seated I) (h' : Seated I') (e : rkey I = rkey I') : I = I' := by
  obtain ⟨t, f, y⟩ := I; obtain ⟨t', f', y'⟩ := I'
  obtain ⟨e₁, e₂⟩ := Val.pair.inj e; obtain ⟨e₂, e₃⟩ := Val.pair.inj e₂
  obtain rfl : t = t' := Inj.out e₁
  obtain rfl : y = y' := Inj.out e₂
  have e₄ := List.map_inj_left.1 (spine_inj e₃)
  refine Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)
  have g := h j; have g' := h' j; have g'' := e₄ j
  revert g g' g''; dsimp only
  rcases f j with _ | x | x <;> rcases f' j with _ | x' | x' <;> simp +contextual [ncode]
theorem passedAt_push {l : List (SessionId G × (Party G → OutputShares))} {I x} (e : l.lookup I = none) (J : SessionId G) :
    passedAt (l ++ [(I, x)]) J = if J = I then some (l.length, makes l, x) else passedAt l J := by
  have g : ∀ J : SessionId G, l.lookup J = none ↔ J ∉ l.map (·.1) := fun J => by
    simp only [List.lookup_eq_none_iff, List.mem_map, not_exists, not_and, bne_iff_ne]
    exact ⟨fun h y u e => h y u e.symm, fun h y u e => h y u e.symm⟩
  simp only [passedAt, List.lookup_append, List.map_append, List.map_cons, List.map_nil]
  split_ifs with u
  · subst u
    rw [List.idxOf_append_of_notMem ((g J).1 e), e]; simp
  · by_cases u' : J ∈ l.map (·.1)
    · have := List.idxOf_lt_length_of_mem u'
      rw [List.idxOf_append_of_mem u', List.take_append_of_le_length (by simpa using this.le)]
      cases l.lookup J <;> simp [List.lookup, beq_false_of_ne u]
    · simp [(g J).2 u', List.lookup, beq_false_of_ne u]
theorem due_push (l : List (SessionId G × (Party G → OutputShares))) (I x) (ρ : ℕ) : Stored.due (l ++ [(I, x)]) ρ =
    Stored.due l ρ ++ if I.1.committee = ρ ∧ I.1.receivers = ∅ then [(l.length, I)] else [] := by
  simp only [Stored.due, List.zipIdx_append, List.filter_append, List.map_append]; split_ifs with e <;> simp [e]
theorem passPush_made (k : Kit G) : Made (2 ^ 12) fun c => ∀ E β π [Lends E G k β π] (l : List (SessionId G × (Party G → OutputShares))) I x wl wI wx,
    passes l wl → rid I wI → atSeats I.1 keep x wx → l.lookup I = none → l.length < 2 ^ 300 →
    Ev E (tuple [wl, wI, wx]) (l ++ [(I, x)]) passes c (2 ^ 33 + π) :=
  ⟨_, fun E β π _ l I x wl wI wx ⟨h₀, h₁, h₂, h₃, h₄⟩ hI hx e lt => by
    have f₁ : Ev E (tuple [wl, wI, wx]) () (same wl) .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    have le : makes l ≤ l.length := List.countP_le_length
    have f₂ : Ev E (tuple [wl, wI, wx]) l.length cnt _ _ := part 0 (h₀ ▸ cnt_of lt) f₁
    have f₃ : Ev E (tuple [wl, wI, wx]) (makes l) cnt _ _ := part 1 (h₁ ▸ cnt_of (by omega)) f₁
    have f₄ : Ev E (tuple [wl, wI, wx]) I rid (placeCode 1) 3 := ⟨_, _, run_place 1 _, hI, le_rfl⟩
    have f₅ : Ev E (tuple [wl, wI, wx]) x (atSeats I.1 keep) (placeCode 2) 5 := ⟨_, _, run_place 2 _, hx, le_rfl⟩
    have f₆ : Ev E (tuple [wl, wI, wx]) I.1 task _ _ := f₄.place 0 fun _ p => p.2.2
    have f₇ : Ev E (tuple [wl, wI, wx]) (makes (l ++ [(I, x)])) (fun x u => u = num x) _ _ := (ev I.1.cap.1 (r := upto 2)).branch
      (p := I.1.cap.1 ≠ 0) (fun _ p => by simp [p.1])
      (fun e => f₃.as fun _ p => by rw [p.1]; obtain ⟨_ | _ | _, _⟩ := I <;> simp [makes, code, Task.cap] at e ⊢)
      fun e => (ev (makes l + 1) (r := sized _)).as fun _ p => by rw [p.1]; obtain ⟨_ | _ | _, _⟩ := I <;> simp [makes, code, Task.cap] at e ⊢
    have f₈ : Ev E (tuple [wl, wI, wx]) (fun ρ => (Stored.due (l ++ [(I, x)]) ρ).reverse) (table (many (_root_.Cost.both cnt rid) (l.length + 1))) _ _ :=
      (Ev.want (e := I.1.receivers = ∅) (r := sized 2)).branch (fun _ => test_zero)
        (fun e => table.push (part 3 h₃ f₁) (ev I.1.committee) (ev_pair f₂ f₄) (by simp [due_push, e]) fun z g => by simp [due_push, g.symm])
        fun e => (part 3 h₃ f₁).as fun _ p z => by simpa [due_push, e] using (p z).le ((p z).1.trans (Nat.le_succ _))
    refine (ev_five (x₁ := l.length + 1) (inferInstance : Ev E _ _ (sized _) _ _) f₇
      (keyedBy.put (f' := passedAt (l ++ [(I, x)])) (part 2 h₂ f₁) (f₄.as fun _ p => p.2.1) (ev_pair f₂ (ev_pair f₃ f₅)).some
        (fun z p => rkey_one p hI.1) (by rw [passedAt_push e, if_pos rfl]) fun z _ g => by rw [passedAt_push e, if_neg g]) f₈
      (table.put (f' := fun no : ℕ => (l ++ [(I, x)])[no]?.map (·.1)) (part 4 h₄ f₁) f₂ f₄.some (by simp) fun z g => by rw [push_else g])
      fun _ _ _ _ _ g₀ g₁ g₂ g₃ g₄ => ⟨g₀.1.trans (by simp [code]), g₁, g₂, by rw [List.length_append]; exact g₃, g₄⟩).le (by omega), Sized.out.trans (by decide +kernel)⟩

def blankCommon : Val := tuple [num 0, num 0, num 0, num 0, code (0 : Dig), num 0, num 0, pair (num 0) (num 1), num 1, num 0]
theorem sparse_zero {γ : Type} {x : γ} {r : _root_.Cost.Rep γ} (h : r x (num 0)) : sparse x r (fun _ : Party G => x) (num 0) :=
  ⟨by decide, ∅, ⟨by simp [code, Val.fst], by simp⟩, fun _ => (get_zero _).symm ▸ h, fun _ _ => rfl⟩
theorem common_blank (e : 2 ≤ β) : common β ({} : Broadcast G) blankCommon :=
  ⟨_, _, _, _, _, _, _, _, _, rfl, vals_zero, vals_zero, sparse_zero vals_zero, sparse_zero ⟨rfl, by decide⟩, rfl, ⟨by simp [code], by simp⟩,
    ⟨by decide, 0, by decide, rfl, fun _ => (get_zero _).symm ▸ ⟨rfl, by decide⟩, fun _ _ => rfl, fun _ _ => rfl⟩,
    ⟨⟨rfl, le_add_left (by decide)⟩, by simp, by simp, le_trans (show (code ([] : Bytes)).size ≤ 2 by decide) e⟩, [], rfl,
    rfl, le_trans (show (num 1).size ≤ 2 by decide) e⟩
theorem size_blank : blankCommon.size ≤ 600 := by decide +kernel
theorem ev_common0 (e : 2 ≤ β) : Ev E v ({} : Broadcast G) (common β) (quote blankCommon) 600 :=
  ⟨_, _, run_quote .., common_blank e, size_blank⟩
instance : Sized (quote blankCommon) 600 := ⟨(size_quote _).trans_le size_blank⟩
theorem reply_made (G : Setup) : Made (2 ^ 10) fun c => ∀ E β (d : Transcript G) (n : ℕ) wd wn, 2 ≤ β → digest β d wd → upto 128 n wn →
    Ev E (pair wd wn) (d.reply n) (common β) c (2 ^ 16) :=
  ⟨_, fun E β d n wd wn e hd hn => by
    have : Has (digest β) d wd := ⟨hd⟩; have : Has (upto 128) n wn := ⟨hn⟩; have := ev_common0 (G := G) (E := E) (v := pair wd wn) e
    exact (ev (d.past.reverse.getD (n - 1) {}) (r := common β)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem pastAt_made (G : Setup) : Made (2 ^ 10) fun c => ∀ E β (d : Transcript G) (n : ℕ) wd wn, 2 ≤ β → digest β d wd → upto 128 n wn →
    Ev E (pair wd wn) (d.past.getD n {}) (common β) c (2 ^ 16) :=
  ⟨_, fun E β d n wd wn e hd hn => by
    have : Has (digest β) d wd := ⟨hd⟩; have : Has (upto 128) n wn := ⟨hn⟩; have := ev_common0 (G := G) (E := E) (v := pair wd wn) e
    exact (ev (d.past.getD n {}) (r := common β)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code
