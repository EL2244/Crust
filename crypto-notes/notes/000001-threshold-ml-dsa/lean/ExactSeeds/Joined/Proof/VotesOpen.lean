import ExactSeeds.Joined.Proof.Votes
/-! # Approvals come from asks to approve, and attempts from starts of batches -/
noncomputable section
namespace ExactSeeds.Joined.Proof
open Classical Finset Function Common Suite
open Shares (Engine)
open Shares.Engine (memory front)
open Protocol (Local settle)
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map leaves_settle act_approves Alike)

namespace Votes
variable {Γ : Profile} {G : Engine Γ} {H : Bytes → Out} {C : Finset G.H} {Q : Type} {R : Q → Type} {msg : Bytes}
theorem serve_both {Q' σ α : Type} {R' : Q' → Type} {o o' : Q → Bool} {I : ℕ → σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s r, (o x).toNat ≤ r → o' x = false → I r s → Leaves (fun y => I (r - (o x).toNat) y.2) (h x s)) {p : Prog Q R α} {r}
    (c : p.Calls o r) (c' : p.Calls o' 0) {s} (i : I r s) : Leaves (fun y => ∃ r, I r y.2) (p.serve h s) := by
  induction p generalizing s r with
  | ret a => exact ⟨r, i⟩
  | draw l k ih => exact fun b => ih b (c b) (c' b) i
  | ask x k ih => exact leaves_bind (hh x s r c.1 (by simpa using c'.1) i) fun y j => ih y.1 (c.2 y.1) (by simpa using c'.2 y.1) j
/-- The rules add an approval only on an ask to approve. -/
theorem mute_memory {ρ : Rule} {cap : ℕ} (hash : Bytes → Prog Q R Out) (a : Rho × Mat) (s : Pair) (x) (hx : ∀ i, x ≠ .approve i msg)
    (st : Protocol.State Γ.N (Held ρ)) {j} (h : msg ∉ (st.party j).approves) :
    Leaves (fun y => msg ∉ (y.2.party j).approves) (memory (G := G) ρ C cap hash a s x st) := by
  have put {i} {p : Local Γ.N} {st' : Protocol.State Γ.N (Held ρ)} (e : st'.party = update st.party i p)
      (f : msg ∈ p.approves → msg ∈ (st.party i).approves) : msg ∉ (st'.party j).approves := by
    rw [e]
    by_cases k : j = i
    · subst k; rw [update_self]; exact mt f h
    · rwa [update_of_ne k]
  have settles {r test} {_ : Decidable test} {st : Protocol.State Γ.N (Held ρ)} (h : msg ∉ (st.party j).approves) :
      Leaves (fun y : Protocol.Answer ρ × Protocol.State Γ.N (Held ρ) => msg ∉ (y.2.party j).approves)
        (if test then (.done, ·) <$> settle (Q := Q) (R := R) Γ ρ (trueValues Γ.N ρ Γ.σ a.2 s) r st else pure (.done, st)) := by
    split_ifs
    · refine leaves_map (leaves_settle Γ _ r st) ?_
      rintro s ⟨l, z, -, rfl⟩
      exact h
    · exact h
  cases x
  case start i r =>
    simp only [memory]
    exact (Classical.em _).elim (fun c => (congrArg _ (if_pos c)).mpr (settles (put rfl id))) fun c => (congrArg _ (if_neg c)).mpr h
  case approved => simp only [memory]; split; exacts [settles (put rfl id), h]
  case reply =>
    simp only [memory]; split
    · refine leaves_then fun c => ?_
      split
      exacts [leaves_then fun _ => put rfl fun k => by rwa [act_approves] at k, put rfl fun k => by rwa [act_approves] at k]
    · exact h
  case approve i m => exact put rfl fun k => (List.mem_cons.1 k).resolve_left fun e => hx i (e ▸ rfl)
  case name => exact h
  case restart => exact put rfl id
  case look =>
    simp only [memory, Protocol.host]
    refine (Classical.em _).elim (fun c => (congrArg _ (if_pos c)).mpr ?_) fun c => (congrArg _ (if_neg c)).mpr h
    refine leaves_then fun c => ?_
    split <;> (try split_ifs) <;> exact h
  all_goals
    simp only [memory, Protocol.host]
    repeat' split
    all_goals first | exact h | exact put rfl id | exact leaves_then fun _ => h
/-- So does the order of acts. -/
theorem mute_front {Q₀ τ : Type} {R₀ : Q₀ → Type} {ρ : Rule} {I : τ → Prop} {side : G.Side ρ Q R τ} (up : (y : Q₀) → Prog Q R (R₀ y))
    (oracle hash pk) (rules : ∀ y x, (∀ i, y ≠ .approve i msg) → I x → Leaves (fun r => I r.2) (side.rules y x))
    (K : Shares.Proof.Approval.Keeps I { side with rules := fun _ x => pure (.refused, x) }) (y : G.Ask ρ)
    (hy : ∀ i, y ≠ .plain (.approve i msg)) (s) (h : I s.2) : Leaves (fun r => I r.2.2) (front up oracle hash pk side (.inr y) s) := by
  let side' : G.Side ρ Q R τ := { side with rules := fun | .approve .., x => pure (.refused, x) | y, x => side.rules y x }
  have K' : Shares.Proof.Approval.Keeps I side' :=
    ⟨fun y x i => by cases y <;> first | exact i | exact rules _ _ nofun i, K.macs, K.admits, K.passes, K.sends⟩
  have all := K'.front up oracle hash pk (.inr y) s h
  cases y
  case plain y =>
    cases y
    case approve i m => exact leaves_map (rules _ _ (fun j e => hy j (congrArg _ e)) h) fun _ => id
    all_goals exact all
  all_goals exact all

variable {J : Setup Γ G}
/-- The inputs in the books of the parties. -/
def inputs (st : J.State) : Finset J.E.Name := univ.biUnion fun j => ((st.party j).books.map (·.x)).toFinset
variable (msg) in
/-- No party approves the message, and at most `n` inputs stand in books. -/
def Quiet (n : ℕ) (st : J.State) : Prop := (∀ j, msg ∉ (st.party j).mind.approves) ∧ #(inputs st) ≤ n
theorem Quiet.put {n} {st : J.State} (h : Quiet msg n st) {i} {p : J.Party} (l : List J.E.Name) (f : msg ∉ p.mind.approves)
    (b : p.books.map (·.x) ⊆ (st.party i).books.map (·.x) ++ l) : Quiet msg (n + l.length) (st.put i p) := by
  refine ⟨fun j => ?_, (card_le_card (t := inputs st ∪ l.toFinset) fun x hx => ?_).trans
    ((card_union_le ..).trans (Nat.add_le_add h.2 (List.toFinset_card_le l)))⟩
  · by_cases k : j = i
    · subst k; simpa only [Setup.State.put, update_self] using f
    · simpa only [Setup.State.put, update_of_ne k] using h.1 j
  obtain ⟨j, -, hj⟩ := mem_biUnion.1 hx
  rw [List.mem_toFinset] at hj
  by_cases k : j = i
  · subst k
    simp only [Setup.State.put, update_self] at hj
    exact mem_union.2 ((List.mem_append.1 (b hj)).imp (fun e => mem_biUnion.2 ⟨j, mem_univ _, List.mem_toFinset.2 e⟩) List.mem_toFinset.2)
  · simp only [Setup.State.put, update_of_ne k] at hj
    exact mem_union_left _ (mem_biUnion.2 ⟨j, mem_univ _, List.mem_toFinset.2 hj⟩)
theorem mute_rules {a s i reqs} (y) (p : Local Γ.N) (hy : ∀ i, y ≠ .approve i msg) (h : msg ∉ p.approves) :
    Leaves (fun r => msg ∉ r.2.approves) (Setup.rules (J := J) H C a s i reqs y p) :=
  leaves_map (mute_memory (j := i) _ a s y hy _ h) fun _ => id
/-- A start of a batch, and an ask to approve the message. -/
def starts : J.Calls → Bool | .inr (.start ..) => true | _ => false
variable (msg) in
def votes : J.Calls → Bool | .inr (.approve _ m) => m = msg | _ => false
theorem quiet_host {a s streams n} (x : J.Calls) (hx : votes msg x = false) {st : J.State} (h : Quiet msg n st) :
    Leaves (fun y => Quiet msg (n + (starts x).toNat) y.2) (Setup.host H C a s streams x st) := by
  have acts (i y) (hy : ∀ j, y ≠ .plain (.approve j msg)) : Leaves (fun y => Quiet msg n y.2) (Setup.acts H C a s streams st i y) :=
    leaves_map (mute_front (I := fun p : Local Γ.N => msg ∉ p.approves) _ _ _ _ mute_rules
      ⟨fun _ _ => id, fun _ _ _ _ => id, fun _ _ _ _ _ => id, fun _ _ _ _ _ => id, fun _ _ _ _ _ => id⟩ y hy _ (h.1 i))
      fun _ f => h.put [] f (by simp)
  have ends (i b B out) (hB : (st.party i).books[b]? = some B) : Leaves (fun y => Quiet msg n y.2) (Setup.ends H C a s st i b B out) := by
    have fold (reqs) (l : List (Protocol.Ask Γ.N noRule)) (hl : ∀ y ∈ l, ∀ j, y ≠ .approve j msg) (p : Local Γ.N) (f : msg ∉ p.approves) :
        Leaves (msg ∉ ·.approves) (l.foldlM (fun m x => Prod.snd <$> Setup.rules (J := J) H C a s i reqs x m) p) := by
      induction l generalizing p with
      | nil => exact f
      | cons x l ih =>
        rw [List.foldlM_cons]
        exact leaves_bind (leaves_map (mute_rules x p (hl x List.mem_cons_self) f) fun _ => id) (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))
    refine leaves_bind (fold _ _ (fun y hy j e => ?_) _ (h.1 i)) fun _ f => h.put [] f fun x hx => ?_
    · subst e
      cases out <;> simp [Setup.unused] at hy
    · obtain ⟨B', hB', rfl⟩ := List.mem_map.1 hx
      rw [List.append_nil]
      rcases List.mem_or_eq_of_mem_set hB' with k | rfl
      exacts [List.mem_map_of_mem k, List.mem_map_of_mem (f := (·.x)) (List.mem_of_getElem? hB)]
  have wait {i} {b : ℕ} {c : Prop} [Decidable c] {k : J.Book → J.Code (J.Answer × J.State)}
      (hk : ∀ B, (st.party i).books[b]? = some B → Leaves (fun y => Quiet msg n y.2) (k B)) :
      Leaves (fun y => Quiet msg n y.2) (if c then (st.party i).books[b]?.elim (pure (.refused, st)) k else pure (.refused, st)) := by
    split
    · cases e : (st.party i).books[b]?; exacts [h, hk _ e]
    · exact h
  rcases x with (z | z) | x
  · exact leaves_then fun _ => h
  · exact leaves_then fun _ => h
  cases x <;> simp only [Setup.host]
  case fix => split; exacts [leaves_then fun _ => h, h]
  case draw i => exact leaves_then fun _ => by split; exacts [h.put [] (h.1 i) (by simp), h]
  case start i x =>
    have more : Quiet msg (n + 1) st := ⟨h.1, h.2.trans (Nat.le_succ n)⟩
    cases J.request x _ _
    · exact more
    · refine leaves_bind (mute_rules _ _ nofun (h.1 i)) fun _ f => ?_
      split
      · exact leaves_then fun _ => by split; exacts [h.put [x] f (by simp), more]
      · exact more
  case join => exact wait fun B e => leaves_then fun _ => by split; exacts [ends _ _ _ _ e, h]
  case round => exact wait fun B e => leaves_then fun _ => by split; exacts [ends _ _ _ _ e, h]
  case verdict => exact wait fun B e => leaves_then fun _ => leaves_then fun _ => ends _ _ _ _ e
  case fail => exact wait fun B e => ends _ _ _ _ e
  case approve i m => exact acts _ _ fun j e => by cases e; simp [votes] at hx
  case run i r => cases Setup.own _ r; exacts [h, acts _ _ nofun]
  case closeAttempt i x => cases Setup.item _ x; exacts [h, acts _ _ nofun]
  case drop i k x => cases Setup.item _ x; exacts [h, acts _ _ nofun]
  all_goals exact acts _ _ nofun
theorem quiet_on {pk key n} (lift) (read : J.State → G.H → G.Sight → Prog Q R G.Streams) (x : J.Calls) (hx : votes msg x = false)
    {st : J.State} (h : Quiet msg n st) : Leaves (fun y => Quiet msg (n + (starts x).toNat) y.2) (Setup.hostOn lift H C pk key read x st) := by
  have acts (i y) (hy : ∀ j, y ≠ .plain (.approve j msg)) := mute_front (I := fun p : Local Γ.N => msg ∉ p.approves)
    (side := Setup.sideOn lift H C pk key read st i) (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) (fun z => lift (.inr z)) (fun z => pure (H z)) pk
    (fun y p hy f => Keys.leaves_via _ (mute_rules y p hy f)) ⟨fun _ _ => id, fun _ _ _ _ f => leaves_then fun _ => f,
      fun _ _ _ _ _ f => leaves_then fun _ => f, fun _ _ _ _ _ f => leaves_then fun _ => f, fun _ _ _ _ _ f => leaves_then fun _ => f⟩
    y hy ((st.party i).mem, (st.party i).mind) (h.1 i)
  rcases x with x | x
  · exact Keys.leaves_via _ (quiet_host _ hx h)
  cases x
  case run i r =>
    simp only [Setup.hostOn]
    cases Setup.own _ r
    exacts [h, leaves_map (acts i _ nofun) fun _ f => h.put [] f (by simp)]
  case approved i n z => exact leaves_map (acts i _ nofun) fun _ f => h.put [] f (by simp)
  case reply i n e z => exact leaves_map (acts i _ nofun) fun _ f => h.put [] f (by simp)
  all_goals exact Keys.leaves_via _ (quiet_host _ hx h)
theorem Quiet.attempts {n k} {st : J.State} (h : Quiet msg n st) (few : ∀ x, ∀ y ∈ J.order x, y.r.attempts.length ≤ k) :
    st.attempts C ≤ n * k := by
  refine (sum_le_card_nsmul _ _ k fun x _ => ?_).trans (Nat.mul_le_mul_right k h.2)
  cases e : J.order x
  · exact Nat.zero_le _
  · have := few x _ e
    rw [Option.elim_some]
    split_ifs <;> omega
end Votes
open Votes

theorem votesOpen : VotesOpen := by
  intro H Γ G S Y P T F W C n k msg B few c c'
  refine wired_le (Alike.aside (Alike.map (Alike.serve (Alike.serve (r := (· → ·)) ?_ _ _) _ _) fun _ _ => id))
  refine Alike.after (serve_both (I := fun r (s : S.Memory × S.Stores) => r ≤ n ∧ ∀ kid, Quiet msg (n - r) (s.2 kid).1)
    (fun x s r hr hx i => ?_) c c' ⟨le_rfl, fun _ => ⟨fun _ => List.not_mem_nil, (card_eq_zero.2 (eq_empty_of_forall_notMem fun _ h => by simp [inputs, Stores.start, Setup.State.start] at h)).le.trans (Nat.zero_le _)⟩⟩)
    fun y ⟨r, _, f⟩ => .ret fun w => ⟨w.2.1, w.2.2, ((f _).attempts (few _)).trans (Nat.mul_le_mul_right k (Nat.sub_le ..)),
      Nat.lt_one_iff.2 (card_eq_zero.2 (filter_false_of_mem fun j _ h => (f _).1 j (w.1 ▸ h.2)))⟩
  rcases x with (x | ⟨j, m⟩) | x
  · exact Label.leaves_map.2 (Label.leaves_all (fun _ => i) _)
  · exact Label.leaves_map.2 (Label.leaves_all (fun _ => i) _)
  have same := host_keeps (C := C) (I := fun w : S.Stores => r ≤ n ∧ ∀ kid, Quiet msg (n - r) (w kid).1)
    (engine := fun c => call (R := Above.Ans Y W) (.inr (.run c)))
    (below := fun kid key x w => (fun y => (y.1, w)) <$> onStore Y H C kid (streamed Y W kid) key x w)
    (fun _ _ _ _ i => Label.leaves_map.2 (Label.leaves_all (fun _ => i) _)) x i
  rcases x with z | x
  · exact same
  cases x
  case under kid x =>
    change (starts x).toNat ≤ r at hr
    change votes msg x = false at hx
    have more (kid') : Quiet msg (n - (r - (starts x).toNat)) (s.2 kid').1 := ⟨(i.2 _).1, (i.2 _).2.trans (by omega)⟩
    have le : r - (starts x).toNat ≤ n := (Nat.sub_le ..).trans i.1
    simp only [parties, host]
    split
    · refine Label.leaves_map.2 (leaves_map (Label.leaves_serve_result
        (P := fun y => Quiet msg (n - r + (starts x).toNat) y.2) ?_ _ _) fun y f => ⟨le, fun kid' => ?_⟩)
      · have step (x : kid.J.Calls) (hx) := quiet_on (H := H) (C := C) (pk := kid.pk) (key := fun i => (s.1.keys i kid).getD 0)
          (fun c => call (R := Needs.Ans kid) (.inl c)) (gathers kid) x hx (i.2 kid)
        rcases x with x | y
        · exact step _ hx
        cases y
        case fix => exact step (.inr (.fix (fun _ => Classical.arbitrary _) (Classical.arbitrary _) 0)) rfl
        all_goals exact step _ hx
      · change Quiet msg (n - (r - (starts x).toNat)) (update s.2 kid (y.1.2, y.2) kid').1
        by_cases e : kid' = kid
        · subst e
          rw [update_self]
          exact ⟨f.1, f.2.trans (by have := i.1; omega)⟩
        · rw [update_of_ne e]; exact more _
    · exact ⟨le, more⟩
  all_goals exact same
end ExactSeeds.Joined.Proof
