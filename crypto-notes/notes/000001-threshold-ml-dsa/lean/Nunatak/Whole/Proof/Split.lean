import Nunatak.Whole.Proof.Guess
/-! # One run at a time

A win is a win on one named run. Until the forger opens that run, the honest parties of all runs are those of the other runs,
played by the adversary for one run, beside that run in key generation's real game. -/
noncomputable section
namespace Nunatak.Whole
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

/-- A chance splits over the values of an index of the first part's result. -/
theorem pr_split {Q α : Type} {R : Q → Type} (E : Env Q R) (p : Prog Q R α) (g : Set ℕ → α → Prog Q R Prop) (idx : α → ℕ)
    (J : Finset ℕ) (h : ∀ a, g J a = pure False ∨ idx a ∈ J ∧ g J a = g {idx a} a) :
    E.Pr (p >>= g J) ≤ ∑ j ∈ J, E.Pr (p >>= g {j}) := by
  simp only [Wire.pr_val]
  rw [← ENNReal.toReal_sum fun j _ => mean_ne_top _ fun _ => Wire.val_le_one _ _ ind_le_one]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun j _ => mean_ne_top _ fun _ => Wire.val_le_one _ _ ind_le_one) ?_
  rw [← mean_sum]
  refine mean_mono _ fun u _ => ?_
  simp only [Wire.val_seq]
  rw [← mean_sum]
  refine mean_mono _ fun r _ => ?_
  rcases h r.1 with h | ⟨h, h'⟩
  · rw [h, Wire.val_pure, ind_false]; exact zero_le
  · rw [h']
    exact Finset.single_le_sum (f := fun j => Wire.val E.answer (g {j} r.1) r.2 ind) (fun _ _ => zero_le) h

variable {G : FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L : ℕ} {X : Runs L} [EarlyRule] (c : Party)
  (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw : PairKey → Sid → Wire.Record F M L) (H : Bytes → Out) (expandA : Rho → Mat)
  (C : Wire.Code F M L) (strong : Bool)
section General
variable {Q σ τ : Type} {R : Q → Type} (B : Forger X F M (.plain H expandA))
/-- What follows the first stage. -/
def restOf (J : Set ℕ) (r : (ℕ × B.σ) × List ℕ) : Prog X.O X.RO Prop :=
  if r.1.1 ∈ J ∧ r.1.1 ∉ r.2 then after c e e' Fw H expandA C strong r.1.1 (B.two r.1.1 r.1.2) else pure False
theorem outer_eq (J : Set ℕ) : outer c e e' Fw H expandA C strong J B = B.one >>= restOf c e e' Fw H expandA C strong B J := rfl
theorem outer_serve (J : Set ℕ) (h : (x : X.O) → σ → Prog Q R (X.RO x × σ)) (s : σ) :
    Prod.fst <$> (outer c e e' Fw H expandA C strong J B).serve h s =
      B.one.serve h s >>= fun r => Prod.fst <$> (restOf c e e' Fw H expandA C strong B J r.1).serve h r.2 := by
  rw [outer_eq, serve_seq, map_bind]
/-- A win on a run in `J` is a win on one run, under any host. -/
theorem sum_runs (E : Env Q R) (J : Finset ℕ) (h : (x : X.O) → σ → Prog Q R (X.RO x × σ)) (s : σ) :
    E.Pr (Prod.fst <$> (outer c e e' Fw H expandA C strong J B).serve h s) ≤
      ∑ j ∈ J, E.Pr (Prod.fst <$> (outer c e e' Fw H expandA C strong {j} B).serve h s) := by
  have := pr_split E (B.one.serve h s) (fun J r => Prod.fst <$> (restOf c e e' Fw H expandA C strong B J r.1).serve h r.2)
    (fun r => r.1.1.1) J fun r => ?_
  · rw [outer_serve]
    exact this.trans_eq (Finset.sum_congr rfl fun j _ => by rw [outer_serve])
  by_cases i : r.1.1.1 ∈ (J : Set ℕ) ∧ r.1.1.1 ∉ r.1.2
  · exact .inr ⟨i.1, by rw [restOf, if_pos i, restOf, if_pos ⟨rfl, i.2⟩]⟩
  · exact .inl (by rw [restOf, if_neg i]; rfl)
variable (X) in
/-- The calls that open run `j`. -/
def opensAt (j : ℕ) (x : X.O) : Bool := decide (X.opens x = some j)
/-- **Two hosts that agree until run `j` is opened** give one chance of a win on that run, or the second gives more. -/
theorem split_of {j : ℕ} {h : (x : X.O) → σ → Prog Q R (X.RO x × σ)} {h' : (x : X.O) → τ → Prog Q R (X.RO x × τ)} (abs : τ → σ)
    {Inv : τ → Prop} (hg : Guarded X (opensAt X j)) (hs : ∀ x, (X.guard (· = j) x).Calls (opensAt X j) 0)
    (hu : Unread X (opensAt X j))
    (step : ∀ x t, opensAt X j x = false → Inv t → (fun r => (r.1, abs r.2)) <$> h' x t = h x (abs t))
    (keep : ∀ x t, opensAt X j x = false → Inv t → Leaves (fun r => Inv r.2) (h' x t)) {t : τ} (ht : Inv t) :
    (Prod.fst <$> (outer c e e' Fw H expandA C strong {j} B).serve h (abs t)).Below
      (Prod.fst <$> (outer c e e' Fw H expandA C strong {j} B).serve h' t) := by
  let note : (x : X.O) → List ℕ → Prog X.O X.RO (X.RO x × List ℕ) :=
    fun x opened => (·, (X.opens x).toList ++ opened) <$> X.guard (fun _ => False) x
  let rest := restOf c e e' Fw H expandA C strong B {j}
  have kept : ∀ {α : Type} {p : Prog X.O X.RO α}, p.Calls (opensAt X j) 0 → ∀ t, Inv t → Leaves (fun r => Inv r.2) (p.serve h' t) :=
    fun hp t ht => leaves_mono (leaves_serve_calls (Inv := fun m t => m = 0 ∧ Inv t) (fun x t m hm hi =>
      leaves_mono (keep x t (by simpa [hi.1] using hm) hi.2) fun r hr => ⟨by rw [hi.1, Nat.zero_sub], hr⟩) hp ⟨rfl, ht⟩)
      fun r ⟨_, hr⟩ => hr.2
  have dead : ∀ (p : Prog X.O X.RO (ℕ × B.σ)) S, j ∈ S → Leaves Not (p.serve note S >>= rest) := fun p S hS =>
    leaves_bind (leaves_serve (Inv := (j ∈ ·)) (fun x S hS => leaves_map _
      (leaves_all (P := fun _ => j ∈ (X.opens x).toList ++ S) (fun _ => List.mem_append_right _ hS) _)) p hS)
      fun r hr => by
        simp only [rest]
        rw [restOf, if_neg fun h => h.2 (h.1 ▸ hr)]
        exact not_false
  suffices ∀ (p : Prog X.O X.RO (ℕ × B.σ)) S t, Inv t → (Prod.fst <$> (p.serve note S >>= rest).serve h (abs t)).Below
      (Prod.fst <$> (p.serve note S >>= rest).serve h' t) from this B.first [] t ht
  intro p
  induction p using Prog.induction_do with
  | hp a =>
    intro S t ht
    have : (rest (a, S)).Calls (opensAt X j) 0 := by
      simp only [rest, restOf]
      split
      · next hk =>
        obtain rfl : a.1 = j := hk.1
        exact after_calls c e e' Fw H expandA C hu strong _ fun pk b =>
          two_calls B _ _ pk b (o := fun _ => false) hs (Prog.Calls.of_le (by rintro (_ | _) h <;> exact h) (.none _ _))
      · trivial
    refine .of_same (.of_eq ?_)
    rw [serve_pure, pure_bind, ← serve_abs_clear abs step keep this ht, Functor.map_map]
  | hs β l k ih =>
    intro S t ht
    simp only [serve_seq, serve_sample, bind_map_left, bind_assoc, map_bind] at ih ⊢
    exact .right _ fun b => ih b S t ht
  | hc x k ih =>
    intro S t ht
    by_cases hx : X.opens x = some j
    · refine (below_of_leaves.2 (leaves_map _ (leaves_served ?_ _ _))).trans (false_below _)
      rw [serve_seq, serve_call, bind_assoc]
      exact leaves_bind (leaves_map _ (leaves_all (P := fun r => j ∈ (X.opens x).toList ++ S) (fun _ => by simp [hx]) _))
        fun r hr => dead _ _ hr
    · have h0 : (X.guard (fun _ => False) x).Calls (opensAt X j) 0 := (hg _ x).mono (by simp [opensAt, hx])
      simp only [note, serve_seq, serve_call, bind_map_left, bind_assoc, map_bind] at ih ⊢
      rw [← serve_abs_clear abs step keep h0 ht, bind_map_left]
      exact below_leaves (kept h0 t ht) fun r hr => ih r.1 _ r.2 hr
end General

variable (prf : PairKey → Name → Raw L × KRec G) (B : Forger (linked G κ L) F M (.plain H expandA))
/-- The list of all runs from the other runs and the runs of the game below. -/
def joinRuns (j : ℕ) (t : List (Keygen.Run G κ (Raw L)) × List (Keygen.Run G κ (Raw L))) : List (Keygen.Run G κ (Raw L)) :=
  match t.2 with
  | [] => t.1
  | r :: _ => t.1.set j r
/-- Run `j` has not started, or it is the one run of the game below. -/
def Joined (j : ℕ) (t : List (Keygen.Run G κ (Raw L)) × List (Keygen.Run G κ (Raw L))) : Prop :=
  (t.2 = [] ∧ t.1.length ≤ j) ∨ ∃ r, t.2 = [r] ∧ j < t.1.length
omit [EarlyRule] in
theorem own_serve {α : Type} (p : Prog (Keygen.Call G κ) Keygen.Call.Reply α) (s) :
    (p.via fun y => call (R := KeyReply G κ (Raw L)) (.inl y)).serve (fun y => realRuns c prf expandA (.inl y)) s = (·, s) <$> p := by
  rw [serve_via]
  exact (serve_still call p s).trans (by rw [via_self])
omit [EarlyRule] in
theorem others_step (j : ℕ) (x : RunCall G κ L) (t) (hx : opensAt (linked G κ L) j x = false) (ht : Joined j t) :
    let p := (fun r => (r.1.1, r.1.2, r.2)) <$> (others c prf expandA j x t.1).serve (fun y => realRuns c prf expandA (.inl y)) t.2
    (fun r => (r.1, joinRuns j r.2)) <$> p = realRuns c prf expandA x (joinRuns j t) ∧ Leaves (fun r => Joined j r.2) p := by
  obtain ⟨s, s'⟩ := t
  have len : (joinRuns j (s, s')).length = s.length := by
    unfold joinRuns; dsimp only; split
    exacts [rfl, List.length_set]
  have get : ∀ {k : ℕ}, k ≠ j → (joinRuns j (s, s'))[k]? = s[k]? := fun hk => by
    unfold joinRuns; dsimp only; split
    exacts [rfl, List.getElem?_set_ne (Ne.symm hk)]
  have put : ∀ {k : ℕ} r, k ≠ j → joinRuns j (s.set k r, s') = (joinRuns j (s, s')).set k r := fun r hk => by
    unfold joinRuns; dsimp only; split
    exacts [rfl, List.set_comm _ _ hk]
  have here : (joinRuns j (s, s'))[j]? = s'[0]? := by
    rcases ht with ⟨rfl, h⟩ | ⟨r, rfl, h⟩
    exacts [List.getElem?_eq_none h, List.getElem?_set_self h]
  have putHere : ∀ r r', s'[0]? = some r → joinRuns j (s, s'.set 0 r') = (joinRuns j (s, s')).set j r' := fun r r' hr => by
    rcases ht with ⟨rfl, h⟩ | ⟨r, rfl, h⟩
    · cases hr
    · exact (List.set_set ..).symm
  have own : ∀ x : RunCall G κ L, (isStart x → s.length ≠ j) → Leaves (fun r => Joined j r.2) ((fun r => (r.1.1, r.1.2, r.2)) <$>
      ((realRuns c prf expandA x s).via fun y => call (R := KeyReply G κ (Raw L)) (.inl y)).serve
        (fun y => realRuns c prf expandA (.inl y)) s') := fun x hx => by
    rw [own_serve, Functor.map_map]
    refine leaves_map _ (leaves_mono (real_length c expandA prf x s) fun r hr => ht.imp (fun h => ⟨h.1, ?_⟩)
      fun ⟨r', h⟩ => ⟨r', h.1, ?_⟩)
    · have := h.2
      cases e : isStart x
      · simp only [e, Bool.toNat_false] at hr; dsimp only at this ⊢; omega
      · have := hx e; simp only [e, Bool.toNat_true] at hr; dsimp only at *; omega
    · have := h.2; dsimp only at this ⊢; omega
  have below : ∀ y : Keygen.Ask G κ (Raw L), isStart (.inl (.inr y)) = false → Leaves (fun r => Joined j (s, r.2))
      (realRuns c prf expandA (.inl (.inr y)) s') := fun y hy =>
    leaves_mono (real_length c expandA prf _ s') fun r hr => by
      rw [hy] at hr
      rcases ht with ⟨rfl, h⟩ | ⟨r', rfl, h⟩
      · exact .inl ⟨List.length_eq_zero_iff.1 hr, h⟩
      · exact .inr ((List.length_eq_one_iff.1 hr).imp fun _ e => ⟨e, h⟩)
  rcases x with (x | roles | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩) | k
  · exact ⟨rfl, own _ (by simp)⟩
  · simp only [others]
    split
    · next h =>
      obtain ⟨rfl, -⟩ : s' = [] ∧ s.length ≤ j := ht.resolve_right fun ⟨_, _, h'⟩ => by dsimp only at h'; omega
      simp only [askKey, serve_map, serve_call, realRuns, host, via_bind, via_pure, Functor.map_map, map_bind, map_pure]
      refine ⟨congrArg _ (funext fun r => ?_), leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun r _ =>
        .inr ⟨r, rfl, by simp [h]⟩⟩
      simp [joinRuns, ← h]
    · next h =>
      refine ⟨?_, own _ fun _ => h⟩
      rw [own_serve]
      simp only [realRuns, host, via_bind, via_pure, Functor.map_map, map_bind, map_pure]
      congr 1; funext r
      rcases ht with ⟨rfl, -⟩ | ⟨r', rfl, h'⟩
      · rfl
      · simp only [joinRuns, List.set_append_left _ _ h']
  · by_cases h : k = j
    · simp only [others, if_pos h, askKey, serve_map, serve_call, Functor.map_map]
      refine ⟨?_, leaves_map _ (below (.deliver 0 i bad honest) rfl)⟩
      simp only [h, realRuns, host, here]
      rcases hr : s'[0]? with _ | r
      · rfl
      · dsimp only
        split_ifs
        · rfl
        · simp only [via_bind, via_pure, map_bind, map_pure, putHere _ _ hr]
    · simp only [others, if_neg h]
      refine ⟨?_, own _ (by simp)⟩
      rw [own_serve]
      simp only [Functor.map_map, realRuns, host, get h]
      rcases s[k]? with _ | r
      · rfl
      · dsimp only
        split_ifs
        · rfl
        · simp only [via_bind, via_pure, map_bind, map_pure, put _ h]
  · by_cases h : k = j
    · simp only [others, if_pos h, askKey, serve_map, serve_call, Functor.map_map]
      refine ⟨?_, leaves_map _ (below (.share 0 i) rfl)⟩
      simp only [h, realRuns, host, here]
      rfl
    · simp only [others, if_neg h]
      refine ⟨?_, own _ (by simp)⟩
      rw [own_serve]
      simp only [Functor.map_map, realRuns, host, get h]
      rfl
  · by_cases h : k = j
    · simp only [others, if_pos h, askKey, serve_map, serve_call, Functor.map_map]
      refine ⟨?_, leaves_map _ (below (.batch 0 i p x) rfl)⟩
      simp only [h, realRuns, host, here]
      rcases hr : s'[0]? with _ | r
      · rfl
      · dsimp only
        split_ifs
        · rfl
        · simp only [via_bind, via_pure, map_bind, map_pure, putHere _ _ hr]
        · rfl
    · simp only [others, if_neg h]
      refine ⟨?_, own _ (by simp)⟩
      rw [own_serve]
      simp only [Functor.map_map, realRuns, host, get h]
      rcases s[k]? with _ | r
      · rfl
      · dsimp only
        split_ifs
        · rfl
        · simp only [via_bind, via_pure, map_bind, map_pure, put _ h]
        · rfl
  · by_cases h : k = j
    · simp only [others, if_pos h, askKey, serve_map, serve_call, Functor.map_map]
      refine ⟨?_, leaves_map _ (below (.link 0 i) rfl)⟩
      simp only [h, realRuns, host, here]
      rfl
    · simp only [others, if_neg h]
      refine ⟨?_, own _ (by simp)⟩
      rw [own_serve]
      simp only [Functor.map_map, realRuns, host, get h]
      rfl
  · have h : k ≠ j := by simpa [opensAt] using hx
    simp only [others, if_neg h]
    refine ⟨?_, own _ (by simp)⟩
    simp only [realRuns, get h]
    rfl
theorem one_le (j : ℕ) : chance c e e' Fw prf H expandA C strong {j} B ≤
    Keygen.realPr prf c expandA (oneRun c e e' Fw prf expandA H C strong j B) := by
  have := split_of c e e' Fw H expandA C strong B (joinRuns j) (Inv := Joined j) (guarded_linked _) (fun x => ?_)
    (unread_linked (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl) (fun x t hx ht => (others_step c expandA prf j x t hx ht).1)
    (fun x t hx ht => (others_step c expandA prf j x t hx ht).2) (t := ([], [])) (.inl ⟨rfl, Nat.zero_le _⟩)
  · refine (this.pr _).trans_eq (congrArg _ ?_)
    rw [realGame, playWith, via_map, via_serve, oneRun, serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
    rfl
  · rcases x with (x | roles | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩) | k
    case inr =>
      by_cases h : k = j
      · simp only [guard, if_pos h]; trivial
      · simp only [guard, if_neg h]; exact .call_zero (by simp [opensAt, h]) 0
    all_goals first | trivial | exact .call_zero rfl 0
omit [EarlyRule] in
theorem splits : Splits := by
  intro _ H expandA G κ F M e e' L C Fw prf c strong B J
  exact (sum_runs c e e' Fw H expandA C strong B _ J _ _).trans
    (Finset.sum_le_sum fun j _ => one_le c e e' Fw H expandA C strong prf B j)
omit [EarlyRule] in
theorem started : Started := by
  intro _ H expandA G κ F M e e' L C Fw prf c strong B n hn
  rw [chance, chance, Whole.realPr, Whole.realPr]
  refine le_of_eq (congrArg _ ((outer_serve c e e' Fw H expandA C strong B _ _ _).trans
    (Eq.trans ?_ (outer_serve c e e' Fw H expandA C strong B _ _ _).symm)))
  have h1 : B.one.Calls isStart n := by
    have := first_calls (W := .plain H expandA) (F := F) (M := M) (guarded_linked isStart) (ι := Unit) B.first [] (f := fun _ => pure)
      (g := pure) (fun _ _ _ => trivial) fun _ => by rw [bind_pure]; exact calls_inl hn
    rwa [bind_pure] at this
  refine bind_congr_leaves (leaves_serve_calls (Inv := fun m s => s.length + m ≤ n) (fun x s m hm hs =>
    leaves_mono (real_length c expandA prf x s) fun r hr => by omega) h1 (by simp)) fun r ⟨m, hm⟩ => ?_
  unfold restOf
  by_cases hk : r.1.1.1 < n
  · simp [hk]
  · have e1 : ∀ i, ((linked G κ L).share r.1.1.1 i).serve (realRuns c prf expandA) r.2 = pure (none, r.2) := fun i => by
      simp only [askRun, serve_call, realRuns, host, List.getElem?_eq_none (show r.2.length ≤ r.1.1.1 by omega), Option.bind_none,
        ite_self, via_pure]
    rw [if_neg (c := _ ∈ ((Finset.range n : Finset ℕ) : Set ℕ) ∧ _) (by simp [hk])]
    split
    · simp only [after_eq, serve_seq, e1, pure_bind, serve_pure]
    · rfl
end Nunatak.Whole
